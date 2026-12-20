use super::*;
use sha2::{Digest, Sha256};

pub(super) fn olean(name: &str) -> PathBuf {
    Path::new(".lake/build/lib/lean").join(format!("{name}.olean"))
}

fn artifact_names(split: bool) -> Result<Vec<String>> {
    if !split {
        return Ok(vec!["Artifact".into()]);
    }
    let text = fs::read_to_string("Artifact.modules")?;
    let mut names = vec![];
    for name in text.lines() {
        if !name.starts_with("Artifact") || !name.bytes().all(|b| b.is_ascii_alphanumeric()) {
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
        let text = fs::read_to_string(format!("{name}.lean"))?;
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
        let source = fs::read_to_string(format!("{name}.lean"))?;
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
                run_command(Command::new("lake").arg("build").args(chunk))?;
            }
        }
    }
    Ok(pending)
}

fn prune_parts(names: &[String]) -> Result<()> {
    for item in fs::read_dir(".")? {
        let path = item?.path();
        let Some(name) = path.file_stem().and_then(|n| n.to_str()) else {
            continue;
        };
        let Some(tail) = name.strip_prefix("Artifact") else {
            continue;
        };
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
            && !names.iter().any(|n| n == name)
        {
            fs::remove_file(path)?;
        }
    }
    Ok(())
}

impl Project {
    pub(super) fn proof_limit(&self) -> usize {
        self.proof_split_segments.unwrap_or(24).saturating_mul(2048).clamp(8192, 65536)
    }

    pub(super) fn verify(&self, runs: u64) -> Result<Vec<u8>> {
        self.check_proof(runs, false)
    }

    pub(super) fn check_proof(&self, runs: u64, audit: bool) -> Result<Vec<u8>> {
        let base = format!("out/{}", self.name);
        let has = |ext: &str| Path::new(&format!("{base}.{ext}")).is_file();
        if !has("hex") {
            self.build(false, runs, "out")?;
        }
        let code = bytes(fs::read_to_string(format!("{base}.hex"))?.trim())?;
        let len = code.len();
        if !(1..=CODE_LIMIT).contains(&len) {
            return Err(
                format!("invalid runtime size {len} B (EIP-170 limit {CODE_LIMIT} B)").into(),
            );
        }
        let plan = ExportPlan::load(Path::new(&base))?;
        let module = self.export(&plan)?;
        let threshold = self.proof_split_segments.unwrap_or(24);
        let segments = if has("plan") {
            fs::read_to_string(format!("{base}.plan"))?
                .lines()
                .filter(|s| s.contains(" :"))
                .count()
        } else {
            0
        };
        let bundle = split::Bundle::load("out", &code)?;
        let rom = self.rom("out")?;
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
        if has("rewrite") && fs::read_to_string(format!("{base}.rewrite"))?.starts_with("EDIT ") {
            lake(&["build", &format!("+{lib}"), "+Tarn.Proof.PrefixMul"])?;
        } else {
            lake(&["build", &format!("+{lib}")])?;
        }
        let mut inputs = cache::Key::project(self)?;
        inputs.file("Gen.lean")?;
        inputs.directory(Path::new("out"))?;
        inputs.file(format!("{module}.lean"))?;
        inputs.file(olean(module))?;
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
                lake(&["env", "lean", "Gen.lean"])?;
            }
            if tree {
                split_tree_data()?;
            }
            if split && !has("low") && bundle.is_none() {
                fs::remove_file("Artifact.unsplit")?;
            }
            generated(inputs, module, split)?.save(stamp)?;
        }
        let artifacts = artifact_names(split)?;
        if split {
            println!("Checking {} proof modules", artifacts.len());
        } else if Path::new("Artifact.modules").exists() {
            fs::remove_file("Artifact.modules")?;
        }
        prune_parts(&artifacts)?;
        self.configure()?;

        let spec = fs::read_to_string(format!("{module}.spec"))?;
        let dispatch = spec.strip_prefix("Dispatch ");
        let spec = dispatch.unwrap_or(&spec);
        let (claim, value) = spec.split_once(' ').ok_or("missing Lean statement")?;
        let paired = claim == "Pair";
        let dynamic = paired || claim == "Dynamic";
        let claim = if dynamic { "Runs" } else { claim };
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
        let kernel = format!("(_root_.{entry}.kernel.{meaning} cd)");
        let kernel = if paired {
            format!("(_root_.Tarn.Kernel.DynamicReturn.Pair.result cd {kernel})")
        } else if dynamic {
            format!("(_root_.Tarn.Kernel.DynamicReturn.result cd {kernel})")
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
            let assumptions = pins.replace("cd.chain", "chain");
            let encoded = format!(
                r#"
example : _root_.Tarn.ABI.layoutsOK _root_.{entry}.methods = true := by decide +kernel

open _root_.Tarn.ABI in
theorem encodedCall (m : Method) (mem : m ∈ _root_.{entry}.methods)
    (vs : List _root_.SolidityABI.AbiValue) (ok : Canonical m vs)
    (chain : _root_.Tarn.Chain){assumptions} :
    _root_.Tarn.Runs (m.input chain vs) code
      (ReturnEncoding.apply (m.input chain vs)
        (m.handler (m.input chain vs) (decodeArgs m.params vs)) .{enc}) := by
  have distinct : Distinct _root_.{entry}.methods :=
    List.pairwise_map.mp (show (_root_.{entry}.methods.map Method.selector).Nodup by decide +kernel)
  apply runs_encodeCall (enc := .{enc}) distinct mem ok chain
  apply bytecode
  all_goals assumption

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms encodedCall
"#
            );
            ("import Tarn.Proof.AbiDispatch\n", encoded)
        } else {
            ("", String::new())
        };
        let statements = format!(
            r#"import Artifact
{import}
-- Review src/Main.lean and its imports, Prelude/Surface, Types, Cursor, ABI routing
-- and DynamicReturn (slice length n % 2^248), plus Lang, Plain and Evm.
-- The codeAt hypotheses pin external runtimes for the duration of each call.
-- This model does not bound gas or physical memory. Chain supplies hashes and precompiles.
namespace Verified

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

@[irreducible] def code : _root_.List _root_.Nat := _root_.Tarn.bytesOf {len} 0x{hex}

theorem bytecode (cd : _root_.Tarn.Call){pins} : _root_.Tarn.{claim} cd code {value} := by
{instance}  have h : _root_.Tarn.{claim} cd _root_.Artifact.code {kernel} := _root_.Artifact.{lemma} cd
  have same : _root_.Artifact.code = code := by
    unfold _root_.Artifact.code code
    rfl
  rw [_root_.{entry}.{meaning}, same] at h
  exact h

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
        if audit
            && Path::new("Statements.lean").exists()
            && fs::read_to_string("Statements.lean")? != statements
        {
            return Err("Statements.lean differs from the generated proof. Inspect the changes and run tarn verify to regenerate it".into());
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
        if ExportPlan::load(Path::new(&base))? != plan {
            return Err("export plan changed during verification".into());
        }
        if self.rom("out")? != rom {
            return Err("ROM changed during verification".into());
        }
        if split::Bundle::load("out", &code)? != bundle {
            return Err("bundle changed during verification".into());
        }
        if bytes(fs::read_to_string(format!("{base}.hex"))?.trim())? != code {
            return Err("runtime changed during verification".into());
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
            if ExportPlan::load(Path::new(&base))? != plan {
                return Err("export plan changed during audit".into());
            }
            if self.rom("out")? != rom {
                return Err("ROM changed during verification".into());
            }
            if split::Bundle::load("out", &code)? != bundle {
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
        let value = value.replace("_root_.", "");
        println!("  ∀ cd{pins}, Tarn.{claim} cd Verified.code {value}");
        println!("  Axioms [propext, Quot.sound] · 2 tamper checks passed");
        println!("  Runtime SHA-256 {:x}", Sha256::digest(&code));
        println!("  .tarn/Statements.lean");
        Ok(code)
    }
}
