use super::*;
use sha2::{Digest, Sha256};

pub(super) fn olean(name: &str) -> PathBuf {
    Path::new(".lake/build/lib/lean").join(name.replace('.', "/")).with_extension("olean")
}

// Lake resolves an arbitrary number of shards under one user-owned root.
// The generator uses flat filenames, so qualify imports and move only the
// modules in its validated manifest. Declaration names stay unchanged.
fn qualify_shards() -> Result<()> {
    let names = artifact_names(true)?;
    let qualify = |name: &str| match name.strip_prefix("Artifact") {
        Some(tail) if !tail.is_empty() => format!("Artifact.{tail}"),
        _ => name.to_owned(),
    };
    let mut manifest = String::new();
    for name in names {
        let source = format!("{name}.lean");
        let mut text = String::new();
        for line in fs::read_to_string(&source)?.lines() {
            match line.strip_prefix("import Artifact") {
                Some(rest) if !rest.is_empty() => text.push_str(&format!("import Artifact.{rest}")),
                _ => text.push_str(line),
            }
            text.push('\n');
        }
        let qualified = qualify(&name);
        write_changed(&format!("{}.lean", qualified.replace('.', "/")), &text)?;
        if name != qualified { fs::remove_file(source)?; }
        manifest += &format!("{qualified}\n");
    }
    write_changed("Artifact.modules", &manifest)?;
    Ok(())
}

fn artifact_names(split: bool) -> Result<Vec<String>> {
    if !split {
        return Ok(vec!["Artifact".into()]);
    }
    let text = fs::read_to_string("Artifact.modules")?;
    let mut names = vec![];
    for name in text.lines() {
        if !name.starts_with("Artifact") || !name.trim_start_matches("Artifact.").bytes().all(|b| b.is_ascii_alphanumeric()) {
            return Err("invalid proof module name".into());
        }
        names.push(name.to_owned());
    }
    if names.last().map(String::as_str) != Some("Artifact") {
        return Err("incomplete proof manifest".into());
    }
    Ok(names)
}

// GenTree schedules independent checks and transport proofs separately.
// Its 256 KiB data parts can include several entire clone maps. Preserve
// each part's public name as the end of a chain of smaller data modules.
// A private subtree and its root form one blank-line-delimited group.
fn split_tree_data() -> Result<()> {
    const LIMIT: usize = 86_016;
    const START: &str = "Tarn.Kernel.aden\n\n";
    const END: &str = "end\nend Artifact\n";
    let names = artifact_names(true)?;
    let mut next = names.len();
    let mut manifest = String::new();
    for name in names {
        let path = format!("{name}.lean");
        let source = fs::read_to_string(&path)?;
        if name.starts_with("ArtifactPart") && source.len() > LIMIT {
            let (header, body) = source.split_once(START).ok_or("missing tree header")?;
            let data = body.strip_suffix(END).ok_or("missing tree trailer")?;
            let mut group = String::new();
            let mut import = String::new();
            for decl in data.split_inclusive("\n\n") {
                if !group.is_empty() && group.len() + decl.len() > LIMIT {
                    let part = format!("ArtifactPart{next}");
                    next += 1;
                    write_changed(
                        &format!("{part}.lean"),
                        &format!("{import}{header}{START}{group}{END}"),
                    )?;
                    manifest += &format!("{part}\n");
                    import = format!("import {part}\n");
                    group.clear();
                }
                group += decl;
            }
            if !import.is_empty() {
                write_changed(&path, &format!("{import}{header}{START}{group}{END}"))?;
            }
        }
        manifest += &format!("{name}\n");
    }
    write_changed("Artifact.modules", &manifest)?;
    Ok(())
}

fn generated(mut key: cache::Key, module: &str, split: bool) -> Result<cache::Key> {
    key.file(format!("{module}.spec"))?;
    if split {
        key.file("Artifact.modules")?;
    }
    // The manifest must also cover every artifact import. Never let a
    // shortened list turn an imported proof into an unreplayed dependency.
    let mut seen = std::collections::BTreeSet::new();
    for name in artifact_names(split)? {
        let text = fs::read_to_string(format!("{}.lean", name.replace('.', "/")))?;
        for import in text.lines().filter_map(|s| s.strip_prefix("import ")) {
            if import.starts_with("Artifact") && !seen.contains(import) {
                return Err(format!("missing proof dependency {import}").into());
            }
        }
        key.add(&name);
        key.add(text);
        if !seen.insert(name) {
            return Err("duplicate proof module".into());
        }
    }
    Ok(key)
}

// Lake owns the compiled proofs and validates the full import graph on
// every +Statements build. These keys only avoid launching redundant
// pre-build waves for unchanged siblings. Never restore an olean by hand.
fn build_shards(
    names: &[String],
    project: &Project,
    module: &str,
) -> Result<Vec<(PathBuf, cache::Key)>> {
    let jobs = project.jobs;
    let common = cache::Key::library(project)?;
    let mut entry = cache::Key::default();
    entry.file(olean(module))?;
    let entry = entry.digest();
    let mut keys = std::collections::BTreeMap::<String, String>::new();
    let mut pending = vec![];
    let mut groups = Vec::<(String, Vec<String>)>::new();
    for name in names {
        let source = fs::read_to_string(format!("{}.lean", name.replace('.', "/")))?;
        let mut key = common.clone();
        key.add(name);
        key.add(&source);
        let mut parents = vec![];
        for import in source.lines().filter_map(|s| s.strip_prefix("import ")) {
            if let Some(digest) = keys.get(import) {
                key.add(digest);
                parents.push(import);
            } else if import == module {
                key.add(&entry);
            }
        }
        keys.insert(name.clone(), key.digest());
        let stamp = Path::new("cache/shards").join(name);
        if !project.no_cache && olean(name).is_file() && key.matches(&stamp) {
            continue;
        }
        pending.push((stamp, key));
        if let [one] = parents.as_slice() {
            if groups.last().is_none_or(|(prev, _)| prev != one) {
                groups.push((one.to_string(), vec![]));
            }
            groups.last_mut().unwrap().1.push(format!("+{name}"));
        }
    }
    for (_, group) in groups {
        if group.len() > jobs {
            for chunk in group.chunks(jobs) {
                run_command(lake_command().arg("build").args(chunk))?;
            }
        }
    }
    Ok(pending)
}

fn prune_parts(names: &[String]) -> Result<()> {
    if !Path::new("Artifact").is_dir() { return Ok(()); }
    for item in fs::read_dir("Artifact")? {
        let path = item?.path();
        let Some(name) = path.file_stem().and_then(|n| n.to_str()) else {
            continue;
        };
        let tail = name;
        let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
        let numbered = tail.strip_prefix("Part").is_some_and(digits)
            || tail.strip_prefix("Sat").is_some_and(|s| {
                digits(s)
                    || s.split_once("Part")
                        .is_some_and(|(sat, part)| digits(sat) && digits(part))
            });
        if numbered
            && matches!(
                path.extension().and_then(|s| s.to_str()),
                Some("lean" | "modules")
            )
            && !names.iter().any(|n| n.strip_prefix("Artifact.") == Some(name))
        {
            fs::remove_file(path)?;
        }
    }
    Ok(())
}

/// Whether a proof may depend on the file of a build, by its name. What only
/// deploys, describes or prices the bytes is no part of one.
pub(super) fn proof_reads(name: &str) -> bool {
    ![".sol", ".abi.json", ".creation.hex", ".spans", ".unverified", ".costs.json"].iter().any(|ext| name.ends_with(ext))
}

impl Project {
    pub(super) fn proof_limit(&self) -> usize {
        self.proof_split_segments.unwrap_or(24).saturating_mul(2048).clamp(8192, 65536)
    }

    /// Check the proof of the bytes in `out/`, or build where there are none.
    pub(super) fn verify(&self, runs: u64) -> Result<Vec<u8>> {
        let out = Path::new("../out");
        if out.join(&self.name).with_extension("hex").is_file() {
            self.check_proof(false, out)
        } else {
            self.build_proved(false, runs)
        }
    }

    /// Generate the proof of the bytes in `dir` and have the kernel check it.
    /// The proof modules are those of the project whichever `dir` it is.
    pub(super) fn check_proof(&self, audit: bool, dir: &Path) -> Result<Vec<u8>> {
        let dir = dir.to_str().ok_or("invalid build directory")?;
        let base = format!("{dir}/{}", self.name);
        let has = |ext: &str| Path::new(&format!("{base}.{ext}")).is_file();
        let code = bytes(fs::read_to_string(format!("{base}.hex"))?.trim())?;
        let len = code.len();
        if len == 0 {
            return Err("invalid runtime size 0 B".into());
        }
        // An audit and a deployment never have the flag.
        if !self.allow_oversize {
            deployable(len)?;
        }
        // The frames are those of the bytes, whatever the manifest says now.
        let record = plan::Record::load(Path::new(&base))?;
        let module = self.export(&record.plan)?;
        if plan::Record::of(&record.plan, module)? != record {
            eprintln!("note: the source gives another graph than the one of these bytes. If the proof is refused, run tarn build");
        }
        let _phase = crate::Phase::start("Lean proof");
        let threshold = self.proof_split_segments.unwrap_or(24);
        let segments = if has("plan") {
            fs::read_to_string(format!("{base}.plan"))?
                .lines()
                .filter(|s| s.contains(" :"))
                .count()
        } else {
            0
        };
        let bundle = split::Bundle::load(dir, &code)?;
        let rom = self.rom(dir)?;
        if rom.is_some() && (bundle.is_some() || !has("low")) {
            return Err("external ROM requires a single structured array program".into());
        }
        // Keep the existing proof text and module schedule for ordinary projects.
        let tree = bundle.is_none() && !has("low") && (segments > 200 || len > 8192);
        let split = tree || bundle.is_some() || segments >= threshold || len >= 4096;
        let (generator, mode, files) = match (has("wit"), has("plan"), has("low")) {
            (true, false, false) => ("Tarn.Gen", "artifact", "hex ir facts wit"),
            (false, true, false) => ("Tarn.Gen", "structured", "hex ir facts plan"),
            (false, true, true) => (
                "Tarn.Kernel.GenArr",
                if split { "modules" } else { "structured" },
                "hex facts plan low",
            ),
            _ => return Err("missing or inconsistent proof files. Run tarn build".into()),
        };
        let entry = &self.lean_entry(module)?;
        let inputs = files
            .split_whitespace()
            .map(|ext| format!("\"{base}.{ext}\""))
            .collect::<Vec<_>>()
            .join(", ");
        let lib = if bundle.is_some() {
            "Tarn.Gen.GenBundle"
        } else if tree {
            "Tarn.Gen.GenTree"
        } else if has("low") || split {
            "Tarn.Gen.GenArr"
        } else {
            "Tarn.Gen.Gen"
        };
        // GenArr takes a soft source-byte limit instead of an output path
        // in modules mode. It splits only at declaration boundaries.
        let limit = self.proof_limit();
        let limit_arg = limit.to_string();
        let output = if mode == "modules" {
            &limit_arg
        } else if split {
            "Artifact.unsplit"
        } else {
            "Artifact.lean"
        };
        // Scalar generators emit the same header and declaration boundaries.
        // Share GenArr's splitter while retaining Gen's witness/rewrite handling.
        let post = if tree {
            format!("  Tarn.Kernel.Gen.writeTreeModules \"Artifact\" (← IO.FS.readFile \"Artifact.unsplit\") {limit}")
        } else if split && !has("low") {
            format!("  Tarn.Kernel.GenArr.writeModules \"Artifact\" (← IO.FS.readFile \"Artifact.unsplit\") {limit}")
        } else {
            String::new()
        };
        let rom_arg = rom.as_ref().map(|r| format!(
            r#" (rom := some (0x{}, Tarn.Kernel.Gen.fromHex (← IO.FS.readFile "{base}.rom.hex")))"#,
            r.address()
        )).unwrap_or_default();
        let gen = include_str!("Gen.lean")
            .replace("@CLAIM@", &include_str!("Claim.lean").replace("@SOURCE@", "`@ENTRY@"))
            .replace(RAW_TYPE.0, RAW_TYPE.1)
            .replace("@MODULE@", module)
            .replace("@ENTRY@", entry)
            .replace("@LIB@", lib)
            .replace("@ROM@", if tree { " (tree := true)" } else { &rom_arg })
            .replace("@GEN@", generator)
            .replace("@MODE@", mode)
            .replace("@OUTPUT@", output)
            .replace("@SPLIT@", &post)
            .replace("@INPUTS@", &inputs);
        let gen = if let Some(b) = &bundle {
            let header = gen.split_once("#eval do").unwrap().0;
            format!("{header}#eval Tarn.Kernel.Gen.bundle {entry}.kernel \"{entry}.kernel\" \"{base}\" {} {limit} \"{module}\"\n", b.lean())
        } else {
            gen
        };
        write_changed("Gen.lean", &gen)?;
        let mut library = vec!["build".to_owned(), format!("+{lib}")];
        if has("rewrite") && fs::read_to_string(format!("{base}.rewrite"))?.starts_with("EDIT ") {
            library.push("+Tarn.Proof.PrefixMul".into());
        }
        capacity::without(|| lake(&library.iter().map(String::as_str).collect::<Vec<_>>()))?;
        // The generator reads the kernel, and no comment or position of its
        // source. Lake still checks its proof against the export of now.
        let mut inputs = reuse::settings(self)?;
        inputs.add(reuse::text()?);
        // The proof is the same wherever the bytes lie.
        inputs.add(gen.replace(&base, &self.name));
        for file in cache::files(Path::new(dir))? {
            let name = file.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if proof_reads(name) {
                inputs.add(name);
                inputs.add(fs::read(file)?);
            }
        }
        inputs.file(
            self.formal(Path::new(".."))?
                .join(".lake/build/lib/lean")
                .join(lib.replace('.', "/"))
                .with_extension("olean"),
        )?;
        let stamp = Path::new("cache/generation");
        let hit = !self.no_cache
            && generated(inputs.clone(), module, split).is_ok_and(|key| key.matches(stamp));
        if hit {
            println!("Proof generation cache hit");
        } else {
            if let Some(pool) = &self.workers {
                let mode = if bundle.is_some() {
                    "bundle"
                } else if mode == "structured" && has("low") {
                    "array"
                } else {
                    mode
                };
                worker::Request {
                    module, entry, base: &base, bundle: bundle.as_ref(), limit,
                    mode, split, tree, rom: rom.as_ref(),
                }
                .generate(pool, Path::new("."), Path::new("."))
                .map_err(|e| format!("proof generation failed\n{e}"))?;
            } else {
                lake(&["env", "lean", "Gen.lean"])
                    .map_err(|e| spans::resolve(module, entry, Some(Path::new(&base)), &e.to_string()))?;
            }
            if tree {
                split_tree_data()?;
            }
            if split && !has("low") && bundle.is_none() {
                fs::remove_file("Artifact.unsplit")?;
            }
            if split { qualify_shards()?; }
            generated(inputs, module, split)?.save(stamp)?;
        }
        let artifacts = artifact_names(split)?;
        if split {
            println!("Checking {} proof modules", artifacts.len());
        } else if Path::new("Artifact.modules").exists() {
            fs::remove_file("Artifact.modules")?;
        }
        prune_parts(&artifacts)?;


        let spec = fs::read_to_string(format!("{module}.spec"))?;
        let dispatch = spec.strip_prefix("Dispatch ");
        let spec = dispatch.unwrap_or(&spec);
        // The value names the call `cd`, as the stock theorem does. In the
        // unified theorem that is the data and chain of a frame's call.
        let (claim, value) = spec.split_once(' ').ok_or("missing Lean statement")?;
        // `Raw n` returns the first `n` bytes of what its kernel means.
        let raw = (claim == "Raw").then(|| value.split_once(' ')).flatten();
        let result = raw.map(|(n, _)| format!("_root_.Tarn.Kernel.RawReturn.result {n}"));
        let of_raw = raw.map(|(_, value)| format!("({} {value})", result.as_deref().unwrap_or_default()));
        let value = of_raw.as_deref().unwrap_or(value);
        let paired = claim == "Pair";
        let dynamic = paired || claim == "Dynamic";
        let claim = if dynamic || raw.is_some() { "Runs" } else { claim };
        let (meaning, link) = match claim {
            "Runs" => ("outcome", "runs"),
            "Returns" => ("denote", "returns"),
            _ => return Err("unknown Lean statement".into()),
        };
        let lemma = if has("wit") { "returns" } else { link };
        let hex = evmrun::to_hex(&code);
        let (pins, instance) = if let Some(r) = &rom {
            (
                format!(
                    " (pinRom : cd.chain.codeAt 0x{} = _root_.Tarn.bytesOf {} 0x{})",
                    r.address(),
                    r.code.len(),
                    evmrun::to_hex(&r.code)
                ),
                "  letI : _root_.Artifact.Pins cd.chain := ⟨pinRom⟩\n".to_owned(),
            )
        } else {
            bundle.as_ref().map(split::Bundle::pins).unwrap_or_default()
        };
        let outcome = if claim == "Returns" {
            format!("(_root_.Tarn.Outcome.returns {value})")
        } else {
            value.to_owned()
        };
        let framed = with_call(&outcome, "cd.toCall");
        let accounts = rom
            .iter()
            .map(|r| {
                format!("(0x{}, _root_.Tarn.bytesOf {} 0x{})", r.address(), r.code.len(), evmrun::to_hex(&r.code))
            })
            .chain(bundle.iter().flat_map(|b| {
                b.runtimes().enumerate().map(|(i, (addr, _))| format!("(0x{addr}, _root_.ArtifactSat{i}.code)"))
            }))
            .collect::<Vec<_>>();
        let names: Vec<_> = if rom.is_some() {
            vec!["pinRom".to_owned()]
        } else {
            (0..accounts.len()).map(|i| format!("pin{i}")).collect()
        };
        // One pass a code, each a theorem of its own: the kernel keeps what
        // it computes until the theorem ends.
        let passes = accounts
            .iter()
            .enumerate()
            .map(|(i, a)| {
                format!("theorem copies{i} : _root_.Tarn.EVM.copiesKnown pinned.has {a}.2 = true := by decide +kernel\n")
            })
            .collect::<String>();
        let each = |f: &dyn Fn(usize) -> String| {
            (0..accounts.len()).rev().fold("nofun".to_owned(), |rest, i| {
                format!("(_root_.List.forall_mem_cons.mpr ⟨{}, {rest}⟩)", f(i))
            })
        };
        let copied = each(&|i| if rom.is_some() {
            "(.inr (by decide +kernel))".into()
        } else {
            format!("(.inl copies{i})")
        });
        let given = each(&|i| names[i].clone());
        // A ROM cannot run, so there the scan of its own bytes is not needed.
        let passes = if rom.is_some() { String::new() } else { passes };
        let held = (0..accounts.len())
            .map(|i| format!(" (held _ {}(.head _){})", "(.tail _ ".repeat(i), ")".repeat(i)))
            .collect::<String>();
        let lift = format!("_root_.Tarn.EVM.runs_of_bundle (F := fun cd => {outcome}) pinned copies {copied}\n    (fun cd held => stock cd{held}) cd {given} own");
        let accounts = accounts.join(", ");
        let kernel = format!("(_root_.{entry}.kernel.{meaning} cd)");
        let kernel = if paired {
            format!("(_root_.Tarn.Kernel.DynamicReturn.Pair.result cd {kernel})")
        } else if dynamic {
            format!("(_root_.Tarn.Kernel.DynamicReturn.result cd {kernel})")
        } else if let Some(result) = &result {
            format!("({result} {kernel})")
        } else {
            kernel
        };
        // Specialize the shared theorem to this table. ROM and satellite
        // hypotheses are exactly the ones required by bytecode on this chain.
        let (import, encoded) = if dispatch.is_some() {
            let enc = if paired {
                "pair"
            } else if dynamic {
                "slice"
            } else {
                "words"
            };
            let encoded = format!(
                r#"
example : _root_.Tarn.ABI.layoutsOK _root_.{entry}.methods = true := by decide +kernel

open _root_.Tarn.ABI in
seal _root_.Tarn.EVM.Runs in
theorem perMethod (cd : _root_.Tarn.Tx.TxCall) (own : _root_.Tarn.Tx.Own){pins} :
    _root_.Tarn.EVM.Runs cd own code (_root_.Tarn.EVM.ended own
      (ReturnEncoding.apply cd.toCall (dispatch _root_.{entry}.methods cd.toCall (.perMethod (.error []))) .{enc})) := by
  have unpaid : ∀ m ∈ _root_.{entry}.methods, m.payable = false := by
    simp [_root_.{entry}.methods]
  rw [← dispatch_nonpayable _ _ unpaid]
  apply bytecode
  all_goals assumption

open _root_.Tarn.ABI in
seal _root_.Tarn.EVM.Runs in
theorem encodedCall (m : Method) (mem : m ∈ _root_.{entry}.methods)
    (vs : List _root_.SolidityABI.AbiValue) (ok : Canonical m vs)
    (cd : _root_.Tarn.Tx.TxCall) (own : _root_.Tarn.Tx.Own) (sent : cd.toCall = m.input cd.chain vs){pins} :
    _root_.Tarn.EVM.Runs cd own code (_root_.Tarn.EVM.ended own
      (ReturnEncoding.apply cd.toCall (m.handler cd.toCall (decodeArgs m.params vs)) .{enc})) := by
  have distinct : Distinct _root_.{entry}.methods :=
    List.pairwise_map.mp (show (_root_.{entry}.methods.map Method.selector).Nodup by decide +kernel)
  have handled : dispatch _root_.{entry}.methods cd.toCall = m.handler cd.toCall (decodeArgs m.params vs) := by
    rw [sent]
    exact dispatch_encodeCall distinct mem ok _
  rw [← handled]
  apply bytecode
  all_goals assumption

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms encodedCall
"#
            );
            ("import Tarn.Proof.AbiDispatch\nimport Tarn.Proof.Policy\n", encoded)
        } else {
            ("", String::new())
        };
        let pin_args = names.iter().map(|n| format!(" {n}")).collect::<String>();
        // Word-returning regions use the same View lift as contract methods.
        // Raw byte outcomes already have their final Run via ended.
        let (ordered, prove) = if let Some(words) = outcome
            .strip_prefix("(_root_.Tarn.Outcome.of ").and_then(|s| s.strip_suffix(')'))
        {
            let source = format!("(fun cd : _root_.Tarn.Call => {words})");
            let viewed = with_call(words, "cd.toCall");
            (format!("(_root_.Tarn.Tx.View.toTx (fun cd _ => {viewed}) cd own)"),
             format!("_root_.Tarn.EVM.Runs.closedRegion {source}"))
        } else {
            (format!("(_root_.Tarn.EVM.ended own {framed})"), "_root_.Tarn.EVM.Runs.bundle".into())
        };
        let statements = format!(
            r#"import Artifact
import Tarn.Proof.Machine
import Tarn.Tx.Facet
{import}
-- Review src/Main.lean and its imports, Prelude/Surface, Types, Cursor, ABI routing
-- and DynamicReturn (slice length n % 2^248), plus Lang, Plain, Tx/Tree and Machine.
-- The codeAt hypotheses pin external runtimes for the duration of each call.
-- This model does not bound gas or physical memory. Chain supplies hashes and precompiles.
namespace Verified

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

@[irreducible] def code : _root_.List _root_.Nat := _root_.Tarn.bytesOf {len} 0x{hex}

/-- What the checker proves, on the stock machine of Evm.lean. A step on the way to `bytecode`. -/
theorem stock (cd : _root_.Tarn.Call){pins} : _root_.Tarn.{claim} cd code {value} := by
{instance}  have h : _root_.Tarn.{claim} cd _root_.Artifact.code {kernel} := _root_.Artifact.{lemma} cd
  have same : _root_.Artifact.code = code := by
    unfold _root_.Artifact.code code
    rfl
  rw [_root_.{entry}.{meaning}, same] at h
  exact h

/-- The accounts whose code the theorem assumes. -/
noncomputable def pinned : _root_.Tarn.EVM.Pins := [{accounts}]

-- Each code copies no other account. Data of a table can look like such a
-- copy, and then this fails: put the table in a ROM of its own.
theorem copies : _root_.Tarn.EVM.copiesKnown pinned.has code = true := by decide +kernel
{passes}
-- Without the seal the elaborator runs the source to see what `Runs` says.
seal _root_.Tarn.EVM.Runs in
theorem bytecode (cd : _root_.Tarn.Tx.TxCall) (own : _root_.Tarn.Tx.Own){pins} : _root_.Tarn.EVM.Runs cd own code (_root_.Tarn.EVM.ended own {framed}) := by
  exact {lift}

/- The same entry in the ordered bundle semantics. A closed call or a
    table copy needs only its code pin. It never delegates the account. -/
seal _root_.Tarn.EVM.RunsBundle in
theorem bundle (cd : _root_.Tarn.Tx.TxCall) (own : _root_.Tarn.Tx.Own){pins} :
    _root_.Tarn.EVM.RunsBundle cd own code {ordered} := by
  exact {prove} (bytecode cd own{pin_args})

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bytecode
{encoded}
-- The instruction table used in the proof must refuse both a truncated
-- runtime and one whose first opcode has been replaced by INVALID.
example : _root_.Tarn.Kernel.tableOk _root_.Artifact.ctx.table _root_.Artifact.ctx.stop [] 0 0 = false := by
  decide +kernel
example : _root_.Tarn.Kernel.tableOk _root_.Artifact.ctx.table _root_.Artifact.ctx.stop (0xfe :: code.tail) 0 0 = false := by
  decide +kernel

end Verified
"#
        );
        if fs::read_to_string("Statements.lean").is_ok_and(|s| !s.starts_with("import Artifact\n")) {
            return Err("src/Statements.lean contains a user statement. Move it before generating a contract proof".into());
        }
        if audit
            && Path::new("Statements.lean").exists()
            && fs::read_to_string("Statements.lean")? != statements
        {
            return Err("Statements.lean differs from the generated proof. Inspect the changes and run tarn build --proof-only to regenerate it".into());
        }
        write_changed("Statements.lean", &statements)?;
        let pending = if split && (!hit || artifacts.iter().any(|name| !olean(name).is_file())) {
            build_shards(&artifacts, self, module)?
        } else {
            vec![]
        };
        lake(&["build", "+Statements"])?;
        for (stamp, key) in pending {
            key.save(&stamp)?;
        }
        if plan::Record::load(Path::new(&base))? != record {
            return Err("export plan changed during verification".into());
        }
        if self.rom(dir)? != rom {
            return Err("ROM changed during verification".into());
        }
        if split::Bundle::load(dir, &code)? != bundle {
            return Err("bundle changed during verification".into());
        }
        if bytes(fs::read_to_string(format!("{base}.hex"))?.trim())? != code {
            return Err("runtime changed during verification".into());
        }
        let unverified = Path::new(&base).with_extension(optimize::UNVERIFIED);
        if unverified.exists() {
            fs::remove_file(unverified)?;
        }
        if audit {
            // Re-elaborate all checks even when Statements.olean is cached.
            lake(&["env", "lean", "Statements.lean"])?;
            if artifacts != artifact_names(split)? {
                return Err("proof manifest changed during verification".into());
            }
            audit::check_type(module, &self.entry, &code, rom.as_ref(), bundle.as_ref())?;
            audit::replay(
                module,
                &artifacts,
                self.reuse_lib,
                self.checker,
                self.jobs,
                &self.theorems,
            )?;
            if plan::Record::load(Path::new(&base))? != record {
                return Err("export plan changed during audit".into());
            }
            if self.rom(dir)? != rom {
                return Err("ROM changed during verification".into());
            }
            if split::Bundle::load(dir, &code)? != bundle {
                return Err("bundle changed during verification".into());
            }
            if bytes(fs::read_to_string(format!("{base}.hex"))?.trim())? != code {
                return Err("runtime changed during audit".into());
            }
            if fs::read_to_string("Statements.lean")? != statements {
                return Err("Statements.lean changed during audit".into());
            }
            return Ok(code);
        }
        if bundle.is_some() {
            println!("Verified {} · Tarn.Gen.GenBundle (compositional)", self.name);
        } else {
            println!("Verified {} · {generator} ({mode})", self.name);
        }
        let pins = pins.replace("_root_.", "");
        let framed = framed.replace("_root_.", "");
        println!("  ∀ cd own{pins}, Tarn.EVM.Runs cd own Verified.code (Tarn.EVM.ended own {framed})");
        println!("  Axioms [propext, Quot.sound] · 2 tamper checks passed");
        println!("  Runtime SHA-256 {:x}", Sha256::digest(&code));
        println!("  src/Statements.lean");
        Ok(code)
    }
}

/// The statement's value with another name for the call: `cd` stands in it as
/// a word of its own, never inside a name.
fn with_call(value: &str, call: &str) -> String {
    let name = |c: char| c.is_alphanumeric() || matches!(c, '_' | '.' | '\'');
    let mut out = String::new();
    let mut rest = value;
    while let Some(i) = rest.find("cd") {
        let (head, tail) = rest.split_at(i);
        let whole = !head.ends_with(name) && !tail[2..].starts_with(name);
        out += head;
        out += if whole { call } else { "cd" };
        rest = &tail[2..];
    }
    out + rest
}

#[cfg(test)]
mod tests {
    #[test]
    fn only_the_call_itself_is_renamed() {
        let value = "(_root_.cd.abcd cd (cd 4) cd' x.cd [cd])";
        let framed = super::with_call(value, "cd.toCall");
        assert_eq!(framed, "(_root_.cd.abcd cd.toCall (cd.toCall 4) cd' x.cd [cd.toCall])");
    }
}
