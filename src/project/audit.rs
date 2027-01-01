//! Audit decoded runtime bytes. Neither an ABI, a span file, nor a hash
//! reported by the compiler is evidence for the theorem's code literal.
use super::pins::{Pin, Role};
use super::source::scan;
use super::*;
use sha2::{Digest, Sha256};
pub(super) fn input(arg: &str) -> Result<Vec<u8>> {
    if arg.starts_with("0x") {
        bytes(arg)
    } else {
        let text =
            fs::read_to_string(arg).map_err(|e| format!("cannot read runtime {arg}: {e}"))?;
        bytes(text.trim())
    }
}

fn literal(statement: &str) -> Result<Vec<u8>> {
    literal_after("@[irreducible] def code : _root_.List _root_.Nat := _root_.Tarn.bytesOf ", statement)
}

/// The bytes of the one definition in `statement` that begins like this.
fn literal_after(definition: &str, statement: &str) -> Result<Vec<u8>> {
    let mut defs = statement.lines().filter_map(|line| line.strip_prefix(definition));
    let (len, hex) = defs
        .next()
        .and_then(|s| s.split_once(" 0x"))
        .ok_or("missing Verified.code literal in Statements.lean")?;
    let code = bytes(hex)?;
    if defs.next().is_some() || len.parse::<usize>()? != code.len() {
        return Err("ambiguous or incorrectly sized Verified.code literal".into());
    }
    Ok(code)
}

pub(super) fn compare(deployed: &[u8], proved: &[u8]) -> Result<()> {
    let actual = Sha256::digest(deployed);
    let expected = Sha256::digest(proved);
    if deployed != proved || actual != expected {
        let offset = deployed
            .iter()
            .zip(proved)
            .position(|(x, y)| x != y)
            .unwrap_or(deployed.len().min(proved.len()));
        let show = |code: &[u8]| {
            code.get(offset)
                .map_or("end".to_owned(), |b| format!("0x{b:02x}"))
        };
        return Err(format!(
            "runtime mismatch at byte {offset} (zero-based): supplied {} ({} B), Verified.code {} ({} B)\n  Supplied SHA-256 {actual:x}\n  Literal  SHA-256 {expected:x}",
            show(deployed), deployed.len(), show(proved), proved.len()).into());
    }
    Ok(())
}

/// The unified import root is checked byte for byte in full and claim audits.
pub(super) const TARN_ROOT: &[u8] = include_bytes!("../../formal/Tarn.lean");

fn library_hashes(core: &Path, extra: &'static [Pin]) -> Result<Vec<(String, String, Role)>> {
    let mut hashes = Vec::new();
    for &(stem, expected, role) in pins::all().chain(extra) {
        let name = format!("{stem}.lean");
        let source = fs::read(core.join(&name))?;
        let actual = format!("{:x}", Sha256::digest(&source));
        if actual != expected {
            return Err(format!(
                "core hash mismatch for {name}: expected {expected}, got {actual}"
            )
            .into());
        }
        match role {
            Role::Semantic => source::semantic(&name, std::str::from_utf8(&source)?)?,
            Role::Optional => source::optional(&name, std::str::from_utf8(&source)?)?,
            Role::Proved => source::library(&name, std::str::from_utf8(&source)?)?,
            Role::Plain => source::plain(&name, std::str::from_utf8(&source)?)?,
            Role::HashOnly => {}
        }
        hashes.push((name, actual, role));
    }
    Ok(hashes)
}

/// What the report of an audit calls the pinned files, in the order to read them.
pub(super) const GROUPS: [(&[Role], &str); 4] = [
    (&[Role::Semantic], "Tier 1: core compiler semantics"),
    (&[Role::Optional, Role::Plain], "Tier 2: typed surface, ABI, spec and library definitions"),
    (&[Role::Proved], "Supply-chain integrity only (Proved): checker and lemmas"),
    (&[Role::HashOnly], "Supply-chain integrity only (HashOnly): frontend and proof production"),
];

/// The pinned files below what each is to a theorem. Each is in one group.
fn library_report(hashes: &[(String, String, Role)]) -> Vec<String> {
    let mut lines = vec![];
    for (roles, title) in GROUPS {
        let files: Vec<_> = hashes.iter().filter(|(.., role)| roles.contains(role)).collect();
        let scan = if roles.contains(&Role::HashOnly) { "hash alone" } else { "hash and token scan" };
        lines.push(format!("  {title} · {} files · {scan}", files.len()));
        lines.extend(files.iter().map(|(name, digest, _)| format!("    {name} SHA-256 {digest}")));
    }
    lines
}

/// Each pinned file has to be what its module is compiled from.
fn library_origins(core: &Path, extra: &'static [Pin]) -> Result<()> {
    let core = core.canonicalize()?;
    lakefile::library(core.parent().ok_or("missing Tarn package root")?)?;
    let files = pins::all().chain(extra)
        .map(|(stem, ..)| (format!("Tarn.{}", stem.replace('/', ".")), core.join(format!("{stem}.lean"))));
    origin::check(Path::new("."), &files.collect::<Vec<_>>())
}

fn scan_tx() -> Result<Vec<PathBuf>> {
    let paths = lean_sources(Path::new("."))?;
    for path in &paths {
        scan(path, &fs::read_to_string(path)?)?;
    }
    Ok(paths)
}

// What the statements of a project rest on. A module of Tarn there is pinned
// or adds nothing to the frontend.
fn tx_imports(root: &str, text: &str, core: &Path, sources: &[PathBuf]) -> Result<Vec<(String, PathBuf)>> {
    imports(root, text, core, sources, true, &[])
}

/// The Spec that `--invariant` names, before a module that imports it is
/// written: a macro or a delaborator of another package could change what that
/// module says or how it is shown. `others` is as for `reached`.
pub(super) fn spec_imports(module: &str, library: &Path, others: &[Other]) -> Result<()> {
    imports::check(&[module], library, others, Path::new("."))?;
    let report = tx::probe(&[&format!("+{module}")], &reach(module))?;
    reached(module, &report, library, others, Path::new("."))
}

/// The step of TxProbe.lean that reports what `module` reaches.
pub(super) fn reach(module: &str) -> String {
    format!("TxProbe.reach \"{module}\".toName")
}

/// Modules of another package that an audit allows: the first part of their
/// names, the package that has their objects and the directory of their sources.
#[derive(Clone)]
pub(super) struct Other {
    pub(super) first: &'static str,
    pub(super) package: PathBuf,
    pub(super) sources: PathBuf,
}

/// Check that `root` reaches only scanned files of the project, the Tarn
/// checkout, the toolchain and `others`, and that Lake compiles those very files
/// in the package `dir`, where `root` was built. The proof modules of Tarn,
/// which a Spec imports, may define tactics and rules.
pub(super) fn reached(root: &str, report: &str, library: &Path, others: &[Other], dir: &Path) -> Result<()> {
    origin::check(dir, &imports(root, report, &library.join("Tarn"), &scan_tx()?, false, others)?)
}

// The module name alone does not establish provenance. In particular, a
// dependency can share a name with a scanned (but unused) project file.
// Returns the file that each module has to be compiled from.
fn imports(root: &str, text: &str, core: &Path, sources: &[PathBuf], frontend: bool, others: &[Other]) -> Result<Vec<(String, PathBuf)>> {
    let prefix = format!("Tx imports {root} ");
    let line = text
        .lines()
        .rev()
        .find_map(|s| s.strip_prefix(&prefix))
        .ok_or_else(|| format!("missing {root} import closure"))?;
    let modules: Vec<(String, PathBuf)> = serde_json::from_str(line)?;
    let project = env::current_dir()?;
    let library = core.canonicalize()?;
    let package = library.parent().ok_or("missing Tarn package root")?;
    if !modules.iter().any(|(name, _)| name == root) {
        return Err(format!("{root} absent from import closure").into());
    }
    let mut files = vec![];
    for (name, loaded) in &modules {
        if !name.split('.').all(valid_name) {
            return Err(format!("invalid Tx module name {name}").into());
        }
        let stem = name.replace('.', "/");
        let (package_root, base) = if let Some(other) = others.iter().find(|o| name.split('.').next() == Some(o.first)) {
            (&*other.package, &*other.sources)
        } else if name == "Tarn" {
            if fs::read(package.join("Tarn.lean"))? != TARN_ROOT {
                return Err("unexpected imports in Tarn.lean".into());
            }
            (package, package)
        } else if let Some(rel) = stem.strip_prefix("Tarn/") {
            let path = library.join(format!("{rel}.lean"));
            if path.canonicalize()? != path {
                return Err(format!("unexpected Tarn source path for {name}").into());
            }
            if frontend && !pins::all().chain(pins::TX).any(|&(n, ..)| n == rel) {
                source::unpinned(&path, &fs::read_to_string(&path)?)
                    .map_err(|e| format!("unpinned import {name}: {e}"))?;
            }
            (package, package)
        } else {
            let path = Path::new(".").join(format!("{stem}.lean"));
            if !sources.contains(&path) || path.canonicalize()? != project.join(&path) {
                return Err(format!("unscanned external import {name} in {root}").into());
            }
            (&*project, &*project)
        };
        if *loaded
            != package_root
                .join(".lake/build/lib/lean")
                .join(format!("{stem}.olean"))
        {
            return Err(format!("unexpected import path for {name}: {}", loaded.display()).into());
        }
        files.push((name.clone(), base.join(format!("{stem}.lean"))));
    }
    println!(
        "  {root} import closure checked · {} non-core modules",
        modules.len()
    );
    Ok(files)
}

/// `Tarn/` of the library that Lake in the package here takes.
fn tx_core() -> Result<PathBuf> {
    let paths = run_command(lake_command().args(["env", "printenv", "LEAN_SRC_PATH"]))?;
    Ok(env::split_paths(String::from_utf8(paths)?.trim())
        .map(|p| p.join("Tarn"))
        .find(|p| p.join("Machine.lean").is_file())
        .ok_or("cannot locate Tx in the Lake source path")?)
}

/// Before what only prints builds `modules`: whether they lead to files of the
/// project, of the library and of the toolchain alone.
pub(super) fn look_imports(modules: &[&str]) -> Result<()> {
    let core = tx_core()?;
    let library = core.parent().ok_or("missing Tarn package root")?;
    imports::check(modules, library, &[], Path::new(".")).map(drop)
}

// Include the optional relay proof. A first audit may build it before
// Statements can name the newly generated page siblings.
const DISCOVERY: [&str; 3] = ["Tarn.Tx.PageSegments", "Tarn.Tx.Flat", "Tarn.Tx.PageRelay"];
const INPUTS: [&str; 3] = ["Witness.Source", "Witness.Code", "Witness.PageCode"];

fn scan_imports(core: &Path, modules: &[String]) -> Result<()> {
    for module in modules {
        if module == "Tarn" { continue; }
        if let Some(rel) = module.strip_prefix("Tarn.") {
            let stem = rel.replace('.', "/");
            if !pins::all().chain(pins::TX).any(|&(name, ..)| name == stem) {
                let path = core.join(format!("{stem}.lean"));
                source::unpinned(&path, &fs::read_to_string(&path)?)
                    .map_err(|e| format!("unpinned import {module}: {e}"))?;
            }
            continue;
        }
        let path = module_path(&module);
        scan(&path, &fs::read_to_string(&path)?)?;
    }
    Ok(())
}

// Reject edits to installed discovery dependencies even before calling
// Lean to parse headers. This pass follows simple library imports only.
// No success here authorizes execution: imports::check below uses Lean's
// parser and verifies every resolved path, including indirect imports.
pub(super) fn preflight_discovery(core: &Path) -> Result<()> {
    let mut todo = DISCOVERY.map(str::to_owned).to_vec();
    let mut visited = std::collections::BTreeSet::new();
    while let Some(module) = todo.pop() {
        if !visited.insert(module.clone()) { continue; }
        let Some(rel) = module.strip_prefix("Tarn.") else { continue };
        if !rel.split('.').all(valid_name) { continue; }
        let path = core.join(rel.replace('.', "/")).with_extension("lean");
        let text = fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        scan_imports(core, std::slice::from_ref(&module))?;
        todo.extend(text.lines().filter_map(|s| s.trim().strip_prefix("import "))
            .flat_map(str::split_whitespace).filter(|name| name.starts_with("Tarn.")).map(str::to_owned));
    }
    Ok(())
}

/// The entry probe imports Main. Check every project file it will load
/// and discard project objects before running the first elaborator.
pub(super) fn before_entry(may_pack: bool) -> Result<()> {
    // A first audit can create Witness.packed after inspecting Main.
    if may_pack { lakefile::check_packages(Path::new("."), true)?; }
    scan_tx()?;
    objects::clear(Path::new("."), &tx::kept("Witness", vec![], &["Main"])?)?;
    clone::renew(Path::new("."), false)?;
    let core = tx_core()?;
    library_hashes(&core, pins::TX)?;
    library_origins(&core, pins::TX)?;
    let library = core.parent().ok_or("missing Tarn package root")?;
    if fs::read(library.join("Tarn.lean"))? != TARN_ROOT {
        return Err("unexpected imports in Tarn.lean".into());
    }
    let mut roots = vec!["Main", "Tarn"];
    if may_pack { roots.extend(DISCOVERY); }
    scan_imports(&core, &imports::check(&roots, library, &[], Path::new("."))?)
}

// Scan the project, check the pins and where Lake finds `roots` and the
// pinned files before it builds anything. For an audit, `fresh`, also check
// every module that the build would load, and return their names.
fn tx_sources(entry: &str, roots: &[&str], fresh: bool) -> Result<(PathBuf, Vec<String>)> {
    if !entry.split('.').all(valid_name) {
        return Err("invalid Tx entry name".into());
    }
    lakefile::check(Path::new("."))?;
    scan_tx()?;
    let core = tx_core()?;
    library_hashes(&core, pins::TX)?;
    library_origins(&core, pins::TX)?;
    origin::check_own(roots.iter().copied())?;
    let library = core.parent().ok_or("missing Tarn package root")?;
    if !fresh { return Ok((core, vec![])); }
    let mut all = roots.to_vec();
    if packed::built() && roots.contains(&"Statements") { all.extend(INPUTS); }
    let discovery = all.contains(&"Witness.Code");
    if discovery { all.extend(DISCOVERY); }
    let loaded = imports::check(&all, library, &[], Path::new("."))?;
    if discovery { scan_imports(&core, &loaded)?; }
    Ok((core, loaded))
}

/// Before a first audit has any Flat or Page proofs, only their inputs
/// exist. Check those roots directly, including split literal modules.
pub(super) fn discovery_inputs(entry: &str) -> Result<()> {
    tx_sources(entry, &INPUTS, true)?;
    Ok(())
}

/// A constructor in Main and the code that runs it before the runtime.
pub(super) struct Creation {
    pub(super) entry: String,
    pub(super) prologue: Vec<u8>,
}

/// What a compiled project claims: its code, the initcode that its creations
/// run and the immutable words, both after it in the account, and the
/// constructor that puts all of it there.
#[derive(Clone, Copy)]
pub(super) struct Claim<'a> {
    pub(super) code: &'a [u8],
    pub(super) embedded: &'a [u8],
    pub(super) immutables: usize,
    pub(super) creation: Option<&'a Creation>,
    /// The modules that hold the generated code and prologue.
    pub(super) files: &'a [String; 2],
    /// The modules that have the checks of a large code.
    pub(super) parts: Option<&'a parts::Parts>,
    /// The facets, where `code` is their router's.
    pub(super) bundle: Option<&'a Bundle>,
    /// Whether the report has to say what a Solidity interface declares.
    pub(super) export: bool,
}

/// The facets that a router calls, each at the address that CREATE2 gives its
/// code, and the modules of the proof.
pub(super) struct Bundle {
    /// The namespace of the theorem, and the module that imports all others.
    pub(super) space: String,
    pub(super) facets: Vec<Vec<u8>>,
    /// Whether the build wrote a constructor that looks for the facets.
    pub(super) guarded: bool,
    /// Closed STATICCALL pages and ROM, as opposed to DELEGATECALL facets.
    pub(super) packed: bool,
    /// The generated layout selects a single decoder. Reject a malformed
    /// call without retrying the other calling convention.
    prefix: fn(&[u8], &[Vec<u8>]) -> std::result::Result<usize, String>,
}

impl Bundle {
    /// `named` has the address that the build says and the code of each facet.
    pub(super) fn new(space: String, named: Vec<(String, Vec<u8>)>, guarded: bool) -> Result<Self> {
        if named.is_empty() {
            return Err("a router without facets".into());
        }
        Self::checked(space, named, guarded, false)
    }

    // A compact page may own all of its tables and need no other accounts.
    pub(super) fn pages(named: Vec<(String, Vec<u8>)>) -> Result<Self> {
        Self::checked("Verified".into(), named, false, true)
    }

    fn checked(space: String, named: Vec<(String, Vec<u8>)>, guarded: bool, packed: bool) -> Result<Self> {
        let mut seen: Vec<String> = vec![];
        for (i, (said, code)) in named.iter().enumerate() {
            deployable(code.len()).map_err(|e| format!("facet {i}: {e}"))?;
            let address = Self::address(code)?;
            if !said.eq_ignore_ascii_case(&address) {
                return Err(format!("the code of facet {i} belongs at {address}, and the build has it at {said}. Its file changed after the build").into());
            }
            // Two codes for one account are a premise that nothing meets.
            if seen.contains(&address) {
                return Err(format!("two facets at {address}").into());
            }
            seen.push(address);
        }
        Ok(Self { space, facets: named.into_iter().map(|(_, code)| code).collect(), guarded, packed,
            prefix: tarn::codegen::Accounts::largest_prefix })
    }

    pub(super) fn procedures(named: Vec<(String, Vec<u8>)>) -> Result<Self> {
        let mut bundle = Self::new("Verified".into(), named, false)?;
        bundle.packed = true;
        bundle.prefix = tarn::codegen::Placement::largest_prefix;
        Ok(bundle)
    }

    /// Where the proxy of every chain deploys `code`.
    pub(super) fn address(code: &[u8]) -> Result<String> {
        Ok(format!("0x{}", evmrun::to_hex(evmrun::create2_address(evmrun::PROXY, &[0; 32], &tarn::pack::init_code(code)?).as_slice())))
    }

    fn facet(&self, i: usize) -> String {
        format!("{}.Facet{i}", self.space)
    }

    /// The modules, each after those it imports.
    pub(super) fn modules(&self) -> Vec<String> {
        if self.packed { return vec![]; }
        let facets = (0..self.facets.len()).flat_map(|i| ["Code", "Runs", ""].map(|part| self.facet(i) + part));
        let parts = facets.chain(["Router", "RouterRuns", "Theorem"].map(|part| format!("{}.{part}", self.space)));
        parts.chain(self.guarded.then(|| format!("{}.Constructor", self.space))).chain([self.space.clone()]).collect()
    }

    /// Compare each generated module with the code, before Lean does.
    fn compared(&self) -> Result<()> {
        if self.packed { return Ok(()); } // Layout::bundle checks the deployed files.
        for (i, code) in self.facets.iter().enumerate() {
            let text = fs::read_to_string(module_path(&self.facet(i)))?;
            compare(code, &literal_after("@[irreducible] def runtime : List Nat := Tarn.bytesOf ", &text)?).map_err(|e| format!("facet {i}: {e}"))?;
        }
        Ok(())
    }

    /// What the probe takes: the namespace, and of each facet its address, the
    /// hash that its account has and its code.
    fn term(&self, root: &[u8]) -> Result<String> {
        let bound = if self.packed {
            let n = (self.prefix)(root, &self.facets)?;
            println!("  Packed calls require cd.size + {n} < 2^256");
            format!("some {n}")
        } else {
            "none".to_owned()
        };
        let facets = self.facets.iter().map(|code| {
            Ok(format!("({}, 0x{}, {}, 0x0{})", Self::address(code)?, evmrun::to_hex(&evmrun::keccak(code)), code.len(), evmrun::to_hex(code)))
        }).collect::<Result<Vec<_>>>()?;
        Ok(format!("(some (\"{}\".toName, [{}], {bound}))", self.space, facets.join(", ")))
    }
}

/// Where a generated module stands, below the project's `src/`.
pub(super) fn module_path(module: &str) -> PathBuf {
    Path::new(&module.replace('.', "/")).with_extension("lean")
}

// One Lean process checks Main and, when a runtime is supplied, the compiled
// claim. Main's own checks come first in both the probe and the report. The
// objects of the modules `loaded` are hashed before that process reads them.
fn tx_probe(entry: &str, raw: bool, core: &Path, supplied: Option<Claim>, locked: bool, loaded: &[String]) -> Result<(String, replay::Seal)> {
    let mut modules = vec!["+Main"];
    let mut root = "Main";
    let mut claim = "none".to_owned();
    let mut export = false;
    if let Some(c) = supplied {
        root = "Statements";
        modules.push("+Statements");
        let bytes = |code: &[u8]| format!("{}, 0x0{}", code.len(), evmrun::to_hex(code));
        let creation = c.creation.map_or("none".into(), |c|
            format!("(some (\"{}\".toName, {}))", c.entry, bytes(&c.prologue)));
        let bundle = c.bundle.map_or(Ok("none".into()), |bundle| bundle.term(c.code))?;
        claim = format!("(some ({}, {}, ({}), {creation}, {bundle}))", bytes(c.code), c.immutables, bytes(c.embedded));
        export = c.export;
    }
    let (report, seal) = tx::probe_after(
        &modules,
        &format!("TxProbe.main `{root} \"{entry}\".toName {claim} {export} {locked} {}", tx::returning()),
        || replay::Seal::of(loaded, core.parent().ok_or("missing Tarn package root")?),
    )?;
    // A build can run a dependency's code and fetch it, so check and scan
    // what is there now.
    lakefile::check(Path::new("."))?;
    let sources = scan_tx()?;
    let mut files = tx_imports("Tarn.Tx.Dispatch", &report, core, &sources)?;
    let abi = inspect::tx_abi("Main", &report)?;
    files.extend(tx_imports("Main", &report, core, &sources)?);
    if !abi.registered {
        if abi.uses_abi || !raw {
            return Err(format!("entry {entry} requires a registered contract table").into());
        }
        println!("  {entry}: selectors not checked (direct entry)");
    }
    if supplied.is_some() {
        files.extend(tx_imports("Statements", &report, core, &sources)?);
    }
    files.sort();
    files.dedup();
    origin::check(Path::new("."), &files)?;
    Ok((report, seal))
}

// On a clean checkout there is no witness yet. Check Main before one is
// generated or imported.
pub(super) fn tx_main(entry: &str, raw: bool, fresh: bool) -> Result<()> {
    let (core, _) = tx_sources(entry, &["Main"], fresh)?;
    tx_probe(entry, raw, &core, None, false, &[]).map(|_| ())
}

// Check the entry, the generated runtime, the compiled claim and fresh replay.
// The report is what the probe said of them.
pub(super) fn tx(entry: &str, raw: bool, claimed: Claim, fresh: bool) -> Result<String> {
    let Claim { code: supplied, embedded, immutables, creation, files, parts, bundle, .. } = claimed;
    if fresh {
        deployable(supplied.len() + embedded.len() + 32 * immutables)?;
    }
    // Before anything else reads them: an audit takes the parts as they are,
    // and a build writes them again.
    let mut checks = match parts {
        Some(_) if fresh && packed::built() => vec![],
        Some(parts) if fresh => parts.checked(true)?,
        Some(parts) => { parts.restore()?; vec![] }
        None => vec![],
    };
    let (core, loaded) = tx_sources(entry, &["Main", "Statements"], fresh)?;
    let witness = fs::read_to_string(module_path(&parts::data(&files[0])))?;
    compare(supplied, &literal(&witness)?)?;
    if let Some(c) = creation {
        if !c.entry.split('.').all(valid_name) {
            return Err("invalid Tx constructor name".into());
        }
        compare(&c.prologue, &literal(&fs::read_to_string(module_path(&files[1]))?)?)?;
    }
    bundle.map_or(Ok(()), Bundle::compared)?;
    if let Some(parts) = parts.filter(|_| !fresh) {
        parts.make(false)?;
        checks = parts.checked(false)?;
    }
    let files = tx::written(&files[0], bundle.map(Bundle::modules).unwrap_or_default());
    tx::nothing_else(&claimed.files[0], &files)?;
    let mut locked = None;
    if fresh {
        // Statements may read the lock, and the generated modules no file.
        locked = layout::stated(&fs::read_to_string("Statements.lean")?, Path::new(layout::LOCK))?;
        for file in files.iter().map(|name| module_path(name)).filter(|path| path.exists()) {
            layout::reads_nothing(&file, &fs::read_to_string(&file)?)?;
        }
        // Packed discovery imports Source and Code. Scan before regenerating
        // its canonical proofs, and never run against retained input objects.
        if packed::built() {
            checks = parts.ok_or("missing packed checks")?.checked(true)?;
        }
        let kept = [&["Statements".to_owned()], &files[..]].concat();
        objects::settle(&kept, &tx::apart(loaded.clone(), &kept)?)?;
    }
    checks.extend(bundle.map(Bundle::modules).unwrap_or_default());
    parts::build_modules(&checks)?;
    let (report, seal) = tx_probe(entry, raw, &core, Some(claimed), locked.is_some(), &loaded)?;
    let lock = locked.map(|name| layout::check(&name, &report)).transpose()?;
    let named = bundle.map_or("Verified".to_owned(), |b| b.space.clone());
    let claim = report.lines().find(|s| s.starts_with(&format!("{named}.bytecode Tx kernel type checked ")))
        .ok_or("missing Tx kernel type check")?;
    let created = report.lines().find(|s| s.starts_with("Created.bytecode Tx kernel type checked "));
    if creation.is_some() != created.is_some() {
        return Err("missing constructor kernel type check".into());
    }
    if !fresh {
        println!("  {claim}");
        created.iter().for_each(|line| println!("  {line}"));
        return Ok(report);
    }
    eprintln!("Replaying every proof in a fresh kernel. This may take a minute or more.");
    replay::every(&report, &seal)?;
    let hashes = library_hashes(&core, pins::TX)?;
    println!("  Pin inventory. Integrity pins protect the supply chain and add no soundness assumptions.");
    println!("  Use --claim to see which definitions the statement uses, including those in integrity-only files.");
    library_report(&hashes).iter().for_each(|line| println!("{line}"));
    println!("  {claim}");
    created.iter().for_each(|line| println!("  {line}"));
    lock.iter().for_each(|line| println!("  {line}"));
    if let Some(c) = creation {
        let initcode = [&c.prologue, supplied, embedded].concat();
        println!("  constructor {} B, initcode {} B · SHA-256 {:x}",
            c.prologue.len(), initcode.len(), Sha256::digest(&initcode));
    }
    if !embedded.is_empty() {
        println!("  {} B of initcode follow {} B of checked code · SHA-256 {:x}",
            embedded.len(), supplied.len(), Sha256::digest(embedded));
    }
    if immutables > 0 {
        println!("  {immutables} immutable words follow the code, as the theorem's premise on codeAt says");
    }
    let kind = if bundle.is_some_and(|b| b.packed) { "packed account" } else { "facet" };
    for code in bundle.iter().flat_map(|b| &b.facets) {
        println!("  {kind} {} · {} B · SHA-256 {:x}", Bundle::address(code)?, code.len(), Sha256::digest(code));
    }
    if bundle.is_some() {
        println!("  The theorem assumes the code of each {kind} at its address{}", if creation.is_some() { ", and the constructor reverts unless EXTCODEHASH says so" } else { "" });
    }
    println!("  {}", objects::premise(core.parent().ok_or("missing Tarn package root")?)?);
    println!("  {} B · SHA-256 {:x} · {} library pins · fresh Tx replay passed",
        supplied.len() + embedded.len(), Sha256::digest([supplied, embedded].concat()), hashes.len());
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn single_page_has_a_zero_prefix_and_no_dependencies() {
        let page = Bundle::pages(vec![]).unwrap();
        assert!(page.term(&[0x5f, 0x5f, 0xf3]).unwrap().ends_with("[], some 0))"));
        assert!(Bundle::new("Bundled".into(), vec![], false).is_err());
        assert!(Bundle::procedures(vec![]).is_err());
    }

    #[test]
    fn every_byte_and_truncation_is_compared() {
        let proved: Vec<_> = (0..=255).collect();
        for i in 0..proved.len() {
            let mut altered = proved.clone();
            altered[i] ^= 1;
            assert!(compare(&altered, &proved).is_err());
            assert!(compare(&proved[..i], &proved).is_err());
        }
    }

    /// A module is known by where it is, not by its name: a package may have
    /// one that is called as a module of the bridge, of Tarn or of the project.
    #[test]
    fn a_spec_reaches_no_other_package() {
        let library = Path::new("formal").canonicalize().unwrap();
        let bridge = PathBuf::from("/checkout/bridges/ethlib");
        let others = [("Bridge", "."), ("EthLib", ".upstream")]
            .map(|(first, dir)| Other { first, package: bridge.clone(), sources: bridge.join(dir) });
        let olean = |package: &Path, name: &str| package.join(".lake/build/lib/lean").join(format!("{}.olean", name.replace('.', "/")));
        let refusal = |name: &str, at: &Path, frontend: bool| {
            let modules = [(name, olean(at, name)), ("Bridge", olean(&bridge, "Bridge"))];
            let report = format!("Tx imports Bridge {}", serde_json::to_string(&modules).unwrap());
            imports("Bridge", &report, &library.join("Tarn"), &[], frontend, &others).err().map(|e| e.to_string()).unwrap_or_default()
        };
        let foreign = Path::new("/checkout/fault");

        for (name, at) in [("Bridge.Upheld", &bridge), ("EthLib.Base", &bridge), ("Tarn.Tx.Spec.Upholds", &library),
            ("Tarn.Tx.Spec.Auto", &library)] {
            assert_eq!(refusal(name, at, false), "");
            assert!(refusal(name, foreign, false).starts_with(&format!("unexpected import path for {name}")));
        }
        let report = format!("Tx imports Bridge {}", serde_json::to_string(&[("Bridge", olean(&bridge, "Bridge")), ("EthLib", olean(&bridge, "EthLib"))]).unwrap());
        let files = imports("Bridge", &report, &library.join("Tarn"), &[], false, &others).unwrap();
        assert_eq!(files[1], ("EthLib".to_owned(), bridge.join(".upstream/EthLib.lean")));
        assert_eq!(refusal("Fault", foreign, false), "unscanned external import Fault in Bridge");
        assert_eq!(refusal("BridgeExtra", &bridge, false), "unscanned external import BridgeExtra in Bridge");
        // What the statements rest on may not have the tactics that a Spec uses.
        for name in ["Tarn.Tx.Spec.Upholds", "Tarn.Tx.Spec.Auto"] {
            assert!(refusal(name, &library, true).starts_with(&format!("unpinned import {name}")));
        }
    }

    #[test]
    fn the_returning_bundle_checks_the_actual_call_and_only_the_copied_prefix() {
        use tarn::codegen::RemoteProcedure;
        let words = RemoteProcedure::from_frame(&[0x5b, 0x91, 0x01, 0x90, 0x56], 0, 2, 1).unwrap();
        let size = RemoteProcedure::from_frame(&[0x5b, 0x36, 0x90, 0x56], 0, 1, 2).unwrap();
        let named = |p: &RemoteProcedure| (Bundle::address(&p.code).unwrap(), p.code.clone());
        let mut root = words.stub(0, 128).unwrap();
        let local = Bundle::procedures(vec![named(&words)]).unwrap();
        assert!(local.term(&root).unwrap().contains("some 0"));
        root.extend(size.stub(root.len(), 128).unwrap());
        let bundle = Bundle::procedures(vec![named(&words), named(&size)]).unwrap();
        assert!(bundle.term(&root).unwrap().contains("some 32"));
        assert!(local.term(&root).is_err());
        let copy = root.iter().rposition(|&b| b == 0x37).unwrap();
        root[copy] = 0x50;
        assert!(bundle.term(&root).is_err());
        assert!(Bundle::procedures(vec![named(&size), named(&size)]).is_err());

        let table = RemoteProcedure::from_array(&[0x5b, 0x36, 0x5f, 0x52, 0x56], 0, 0, 3).unwrap();
        let mut root = size.stub(0, 128).unwrap();
        let entry = root.len();
        root.extend(table.stub(entry, 64).unwrap());
        let bundle = Bundle::procedures(vec![named(&size), named(&table)]).unwrap();
        assert!(bundle.term(&root).unwrap().contains("some 96"));
        // The copied calldata must start immediately beyond the table.
        root[entry + 4] -= 32;
        assert!(bundle.term(&root).is_err());
    }

    #[test]
    fn a_facet_is_where_create2_puts_its_code_and_nowhere_twice() {
        let (one, two) = (vec![0x5f, 0x5f, 0xfd], vec![0x00]);
        let at = |code: &[u8]| Bundle::address(code).unwrap();
        let make = |named: &[(String, &Vec<u8>)]| Bundle::new("Bundled".into(), named.iter().map(|(at, code)| (at.clone(), code.to_vec())).collect(), true);
        let why = |named: &[(String, &Vec<u8>)]| make(named).err().unwrap().to_string();

        let bundle = make(&[(at(&one).to_uppercase().replace("0X", "0x"), &one), (at(&two), &two)]).unwrap();
        assert_eq!(bundle.modules(), [
            "Bundled.Facet0Code", "Bundled.Facet0Runs", "Bundled.Facet0", "Bundled.Facet1Code", "Bundled.Facet1Runs", "Bundled.Facet1",
            "Bundled.Router", "Bundled.RouterRuns", "Bundled.Theorem", "Bundled.Constructor", "Bundled",
        ]);
        assert!(bundle.term(&[]).unwrap().contains(&format!("({}, 0x{}, 3, 0x05f5ffd)", at(&one), evmrun::to_hex(&evmrun::keccak(&one)))));
        assert!(why(&[(at(&two), &one)]).contains("the code of facet 0 belongs at"));
        assert!(why(&[(at(&one), &one), (at(&one), &one)]).starts_with("two facets at 0x"));
        assert!(why(&[]).contains("without facets"));
        assert!(why(&[(at(&one), &vec![0; CODE_LIMIT + 1])]).starts_with("facet 0: "));
    }



    fn tx(role: Role) -> Vec<&'static str> {
        pins::TX.iter().filter(|p| p.2 == role).map(|p| p.0).collect()
    }

    /// The names are written out here, so that a changed role is seen twice.
    #[test]
    fn each_role_has_the_files_it_is_meant_to_have() {
        let sorted = |mut names: Vec<&'static str>| {
            names.sort_unstable();
            names
        };
        let semantic = vec![
            "Tx/Actions", "Tx/Calls", "Tx/Run",
            "Tx/ImageDef", "Tx/Precompiles", "Tx/Query", "Tx/Bundle",
        ];
        let plain = vec!["Tx/Encode", "Tx/Field", "Tx/Place", "Tx/Std", "Tx/Std/Ownable", "Tx/Std/ReentrancyGuard", "Tx/Std/SafeERC20"];
        assert_eq!(sorted(tx(Role::Semantic)), sorted(semantic));
        assert_eq!(sorted(tx(Role::Optional)), ["Tx/Answers", "Tx/Claims", "Tx/External", "Tx/Ghost", "Tx/Invariants", "Tx/Signed", "Tx/Typed"]);
        assert_eq!(pins::all().filter(|p| p.2 == Role::Optional).map(|p| p.0).collect::<Vec<_>>(),
            ["Bn254", "Surface/Return", "Surface/Types", "Surface/CheckedDef", "Surface/Dispatch"]);
        assert_eq!(pins::all().filter(|p| p.2 == Role::Plain).map(|p| p.0).collect::<Vec<_>>(),
            ["Surface/Word", "Surface/AbiRead", "SolidityABI"]);
        assert_eq!(sorted(tx(Role::Plain)), sorted(plain));
        let core = |role: Role| pins::CORE.iter().filter(|p| p.2 == role).map(|p| p.0).collect::<Vec<_>>();
        assert_eq!(core(Role::Semantic), ["Lang", "Plain", "Tx/Tree", "Machine", "Core"]);
        assert_eq!(core(Role::Proved), ["Check", "Proof/WordBounds"]);
        assert_eq!(pins::all().filter(|p| p.2 == Role::Proved).map(|p| p.0).collect::<Vec<_>>(),
            ["Check", "Proof/WordBounds", "Proof/TypedBounds"]);
        assert_eq!(tx(Role::Proved), ["Proof/TxBounds"]);
        assert!(pins::SURFACE.iter().all(|p| p.2 == Role::HashOnly));
        let names = sorted(pins::all().chain(pins::TX).map(|p| p.0).collect());
        assert!(names.windows(2).all(|w| w[0] != w[1]), "a file has two pins");
    }

    /// Check every edge, including the shared pins. The Lean header parser
    /// independently checks the transitive closure in security.rs.
    #[test]
    fn tier_one_imports_only_tier_one() {
        let modules: std::collections::BTreeSet<_> = pins::all().chain(pins::TX)
            .filter(|p| p.2 == Role::Semantic)
            .map(|p| format!("Tarn.{}", p.0.replace('/', ".")))
            .collect();
        let mut pending = ["Tarn.Tx.Bundle", "Tarn.Tx.Query", "Tarn.Tx.Precompiles"].map(str::to_owned).to_vec();
        let mut reached = std::collections::BTreeSet::new();
        while let Some(module) = pending.pop() {
            if !reached.insert(module.clone()) {
                continue;
            }
            let path = format!("formal/{}.lean", module.replace('.', "/"));
            let text = fs::read_to_string(&path).unwrap();
            source::semantic(&path, &text).unwrap();
            for line in text.lines() {
                let mut words = line.split_whitespace();
                if words.next() == Some("import") {
                    let target = words.next().expect("missing import name");
                    assert!(modules.contains(target), "{module} imports {target}");
                    pending.push(target.to_owned());
                }
            }
        }
        assert_eq!(reached, modules);
    }

    /// Every edge from Tier 2, including through the bounds lemmas, stays
    /// within this set. The Lean header test also checks implicit imports.
    #[test]
    fn tier_two_imports_only_definitions_and_word_bounds() {
        let allowed = pins::all().chain(pins::TX)
            .filter(|&&(name, _, role)| matches!(role, Role::Semantic | Role::Optional | Role::Plain)
                || matches!(name, "Proof/WordBounds" | "Proof/TypedBounds" | "Proof/TxBounds"))
            .map(|&(name, _, role)| (format!("Tarn.{}", name.replace('/', ".")), role))
            .collect::<std::collections::BTreeMap<_, _>>();
        for (module, role) in &allowed {
            let path = format!("formal/{}.lean", module.replace('.', "/"));
            let text = fs::read_to_string(&path).unwrap();
            match role {
                Role::Optional => source::optional(&path, &text).unwrap(),
                Role::Plain => source::plain(&path, &text).unwrap(),
                _ => {}
            }
            for line in text.lines() {
                let mut words = line.split_whitespace();
                if words.next() == Some("import") {
                    let target = words.next().expect("missing import name");
                    assert!(target == "Init" || allowed.contains_key(target), "{module} imports {target}");
                }
            }
        }
    }

    fn lemmas_only(text: &str) -> bool {
        // Scan every declaration, even on lines that look like proof steps.
        if source::bounds("bounds", text).is_err() {
            return false;
        }
        let mut theorem = false;
        for line in text.lines() {
            match line.split_whitespace().next() {
                Some("theorem") => theorem = true,
                None | Some("import" | "namespace" | "end" | "/-" | "/--") => {}
                _ if line.starts_with(char::is_whitespace) => {}
                _ => return false,
            }
        }
        theorem
    }

    #[test]
    fn bounds_reject_indented_definitions() {
        let proof = "namespace Bounds\n  theorem ok : True := by\n    exact True.intro";
        assert!(lemmas_only(&format!("{proof}\nend Bounds")));
        for indent in ["", "  ", "\t", "  \t"] {
            for decl in ["def hidden := 1", "private def hidden := 1", "abbrev Hidden := Nat", "/- ok -/ def hidden := 1"] {
                let text = format!("{proof}\n{indent}{decl}\nend Bounds");
                assert!(!lemmas_only(&text), "{text}");
            }
        }
    }

    /// A file of lemmas has no definition, and the soundness of the checker is a
    /// theorem over the machine that Proof/Machine relates to `Runs`.
    #[test]
    fn what_is_called_proved_is_no_definition_or_has_a_soundness_proof() {
        let read = |stem: &str| fs::read_to_string(format!("formal/Tarn/{stem}.lean")).unwrap();
        for stem in ["Proof/WordBounds", "Proof/TypedBounds", "Proof/TxBounds"] {
            assert!(lemmas_only(&read(stem)), "{stem}");
        }
        assert!(read("Proof/Sound").contains("import Tarn.Check\n"));
        // No file of definitions reads the checker.
        for &(stem, _, role) in pins::all().chain(pins::TX) {
            if matches!(role, Role::Semantic | Role::Optional | Role::Plain) {
                assert!(!read(stem).lines().any(|l| l == "import Tarn.Check"), "{stem}");
            }
        }
    }

    #[test]
    fn the_report_has_each_pin_once_below_what_it_is() {
        for (extra, counts) in [(&[][..], [5, 8, 3, 20]), (pins::TX, [12, 22, 4, 77])] {
            let hashes = library_hashes(Path::new("formal/Tarn"), extra).unwrap();
            let report = library_report(&hashes);
            let (titles, files): (Vec<_>, Vec<_>) = report.iter().partition(|line| !line.starts_with("    "));
            assert_eq!(files.len(), hashes.len());
            for (name, digest, _) in &hashes {
                assert_eq!(files.iter().filter(|l| ***l == format!("    {name} SHA-256 {digest}")).count(), 1, "{name}");
            }
            assert_eq!(titles.len(), counts.len());
            for (i, (title, count)) in titles.iter().zip(counts).enumerate() {
                let scan = if i == 3 { "hash alone" } else { "hash and token scan" };
                assert_eq!(**title, format!("  {} · {count} files · {scan}", GROUPS[i].1));
            }
            let at = |line: &str| report.iter().position(|l| l.trim_start().starts_with(line)).unwrap();
            let order = ["Tier 1", "Machine.lean", "Tier 2", "Surface/Return.lean", GROUPS[2].1, "Check.lean", GROUPS[3].1, "Prelude.lean"];
            assert!(order.windows(2).all(|pair| at(pair[0]) < at(pair[1])));
        }
    }

    /// The pin is of the edited file, as after an edit that updates both.
    #[test]
    fn a_token_in_a_stateful_statement_file_is_refused_under_its_own_pin() {
        let tmp = tempfile::tempdir().unwrap();
        for &(stem, ..) in pins::all() {
            let to = tmp.path().join(format!("{stem}.lean"));
            fs::create_dir_all(to.parent().unwrap()).unwrap();
            fs::copy(format!("formal/Tarn/{stem}.lean"), to).unwrap();
        }
        let audited = |stem: &'static str, role: Role, text: &str| {
            let to = tmp.path().join(format!("{stem}.lean"));
            fs::create_dir_all(to.parent().unwrap()).unwrap();
            fs::write(to, text).unwrap();
            let digest = format!("{:x}", Sha256::digest(text)).leak();
            library_hashes(tmp.path(), vec![(stem, &*digest, role)].leak()).map(drop).map_err(|e| e.to_string())
        };
        for &(stem, _, role) in pins::TX.iter().filter(|p| p.2 != Role::HashOnly) {
            let text = fs::read_to_string(format!("formal/Tarn/{stem}.lean")).unwrap();
            audited(stem, role, &text).unwrap();
            let hole = format!("{text}\ntheorem hole : False := by {}\n", concat!("sor", "ry"));
            let error = audited(stem, role, &hole).unwrap_err();
            assert!(error.contains(&format!("{stem}.lean:")) && error.contains("prohibited Lean token"), "{error}");
        }
        for &(stem, _, role) in pins::TX.iter().filter(|p| matches!(p.2, Role::Semantic | Role::Optional | Role::Plain)) {
            let text = fs::read_to_string(format!("formal/Tarn/{stem}.lean")).unwrap();
            let ok = format!("{text}\n/- by /- lemma -/ theorem -/\ndef label := \"by\" -- lemma\n");
            audited(stem, role, &ok).unwrap();
            for (added, token) in [
                ("theorem t : True := True.intro", "theorem"),
                ("lemma t : True := True.intro", "lemma"),
                ("def x : Nat := by exact 0", "by"),
            ] {
                let error = audited(stem, role, &format!("{text}\n{added}\n")).unwrap_err();
                assert!(error.contains(&format!("prohibited Lean token {token}")), "{error}");
            }
        }
        for stem in tx(Role::Plain) {
            let text = fs::read_to_string(format!("formal/Tarn/{stem}.lean")).unwrap();
            for token in ["instance", "attribute"] {
                let error = audited(stem, Role::Plain, &format!("{text}\n{token} x\n")).unwrap_err();
                assert!(error.contains(&format!("prohibited Lean token {token}")), "{error}");
            }
        }
    }

    /// The signature and the selector beside it in the text of each standard
    /// module, with no Lean between.
    #[test]
    fn the_standard_modules_have_the_selectors_of_their_signatures() {
        let mut found = vec![];
        for stem in tx(Role::Plain) {
            let text = fs::read_to_string(format!("formal/Tarn/{stem}.lean")).unwrap();
            let value = |name: &str, kind: &str| {
                let line = format!("abbrev {name} : {kind} := ");
                text.lines().find_map(|l| l.strip_prefix(&line)).unwrap_or_else(|| panic!("no {name} in {stem}")).to_owned()
            };
            for line in text.lines().filter(|l| l.contains(".selector : ")) {
                let name = line.strip_prefix("abbrev ").unwrap().split_once(".selector : ").unwrap().0;
                let signature = value(&format!("{name}.signature"), "String");
                let hash = evmrun::keccak(signature.trim_matches('"').as_bytes());
                assert_eq!(value(&format!("{name}.selector"), "Nat"), format!("0x{}", evmrun::to_hex(&hash[..4])), "{signature}");
                found.push(name.to_owned());
            }
        }
        assert_eq!(found, ["unauthorized", "invalid", "reentered", "failed", "transfer", "transferFrom", "approve"]);
    }

    /// `Field` and the standard modules are made of nothing but these commands.
    #[test]
    fn the_standard_modules_are_ordinary_definitions() {
        let commands = [
            "import", "open", "namespace", "end", "variable", "def", "abbrev", "structure",
        ];
        for stem in tx(Role::Plain) {
            let text = fs::read_to_string(format!("formal/Tarn/{stem}.lean")).unwrap();
            let mut comment = false;
            for (at, line) in text.lines().enumerate() {
                let inside = comment || line.starts_with("/-");
                comment = inside && !line.contains("-/");
                let word = line.split_whitespace().next().unwrap_or_default();
                if inside || line.starts_with(' ') || word.is_empty() || word.starts_with("--") {
                    continue;
                }
                let encoder = stem == "Tx/Encode" && matches!(word, "protected" | "inductive");
                assert!(encoder || commands.contains(&word), "{stem}.lean:{}: {line}", at + 1);
                assert!(!line.contains(" extends "), "{stem}.lean:{}: {line}", at + 1);
            }
        }
        // Every module below `Std` is in the list, or has the proofs of one.
        let read = |stem: &str| fs::read_to_string(format!("formal/Tarn/Tx/{stem}.lean")).unwrap();
        for file in fs::read_dir("formal/Tarn/Tx/Std").unwrap() {
            let name = file.unwrap().path().file_stem().unwrap().to_str().unwrap().to_owned();
            let stem = format!("Tx/Std/{name}");
            let proofs = name.ends_with("Proof");
            assert_eq!(tx(Role::Plain).contains(&&*stem), !proofs, "{name}");
            assert_eq!(pins::TX.iter().any(|&(pin, ..)| pin == stem), !proofs, "{name}");
            source::unpinned(Path::new(&name), &read(&format!("Std/{name}"))).unwrap();
            assert!(read(if proofs { "StdProof" } else { "Std" }).contains(&format!("import Tarn.Tx.Std.{name}\n")), "{name}");
        }
    }

    /// The table of CLAUDE.md says how long each file of macros may be.
    #[test]
    fn the_macro_files_stay_under_their_caps() {
        let rows = include_str!("../../CLAUDE.md").split_once("| File under `formal/Tarn/` | Lines at most |").unwrap().1;
        let caps: Vec<(&str, usize)> = rows.lines().skip(2).map_while(|row| {
            let (file, cap) = row.trim().strip_prefix("| `")?.split_once("` | ")?;
            Some((file, cap.trim_end_matches(" |").parse().unwrap()))
        }).collect();
        let files: Vec<&str> = caps.iter().map(|c| c.0).collect();
        assert_eq!(files, ["Tx/Schema.lean", "Tx/Interface.lean", "Tx/Dispatch.lean", "Surface/StdDo.lean", "Surface/Forward.lean"]);
        for (file, cap) in caps {
            let lines = fs::read_to_string(format!("formal/Tarn/{file}")).unwrap().lines().count();
            assert!(lines <= cap, "{file} has {lines} lines, more than the {cap} of CLAUDE.md");
        }
    }

    #[test]
    fn a_project_declares_no_operator_and_enables_no_instance() {
        let check = |s: &str| scan(Path::new("Main.lean"), s).map_err(|e| e.to_string());
        for (text, token) in [
            ("local infixl:65 \" + \" => evil", "infixl"),
            ("infix:50 \" < \" => evil", "infix"),
            ("local prefix:75 \"-\" => evil", "prefix"),
            ("postfix:75 \"!\" => evil", "postfix"),
            ("attribute [local instance] wrapping", "instance"),
            ("attribute [\n  -instance] checked", "instance"),
            ("attribute [default_instance] wrapping", "default_instance"),
        ] {
            assert!(check(text).unwrap_err().contains(&format!("prohibited Lean token {token}")), "{text}");
        }
        check("attribute [local irreducible] total in\ninstance : Add Price := ⟨Price.add⟩").unwrap();
    }

    #[test]
    fn scan_source_tokens() {
        let check = |s: &str| scan(Path::new("src/X.lean"), s);
        check("-- sorry\n/- axiom /- sorry -/ -/\ndef sorryText := \"native_decide\"").unwrap();
        check("/- \" /- a -/\n -- /- b -/ -/\ndef x := '\"'").unwrap();
        assert!(check("/- unclosed").is_err());
        check("def eval := 1\n#check eval -- #eval").unwrap();
        // Apart from a word, `#` begins no command of Lean.
        check("#\n eval 1").unwrap();
        check("#   eval 1").unwrap();
        assert!(check("#eval 1").is_err());
        for token in [
            "sorry",
            "axiom",
            "native_decide",
            "admit",
            "unsafe",
            "delab",
            "app_delab",
            "app_unexpander",
            "formatter",
            "parenthesizer",
            "category_parenthesizer",
            "combinator_formatter",
            "combinator_parenthesizer",
        ] {
            let e = check(&format!("/- note -/\nby {token}")).unwrap_err();
            assert!(e.to_string().contains("src/X.lean:2"));
            check(&format!(
                r#"def text := "escaped \" /- {token} -/ \\" -- {token}"#
            ))
            .unwrap();
            assert!(check(&format!("def q := '\"'\nexample : False := by {token}")).is_err());
            assert!(check(&format!("def q := \"\n{token}\n\"")).is_err());
        }
        for token in [
            "#eval",
            "term_elab",
            "tactic",
            "declare_syntax_cat",
            "syntax_cat",
            "local_macro",
            "sorryAx",
            "macro_rules",
            "elab",
            "elab_rules",
            "notation",
            "syntax",
            "run_cmd",
            "run_meta",
            "run_elab",
            "by_elab",
            concat!("debug.skip", "KernelTC"),
            "ofReduceBool",
            concat!("implemented", "_by"),
            "extern",
            "opaque",
            "csimp",
        ] {
            let e = check(&format!("/- note -/\nby {token}")).unwrap_err();
            assert!(e.to_string().contains("src/X.lean:2"));
        }
    }

    fn accepts(text: &str) {
        scan(Path::new("X.lean"), text).unwrap_or_else(|e| panic!("{text}\n{e}"));
    }

    fn refuses(text: &str, why: &str) {
        let error = scan(Path::new("X.lean"), text).expect_err(text).to_string();
        assert!(error.contains(why), "{text}\n{error}");
    }

    #[test]
    fn the_terms_of_an_interpolated_string_are_code() {
        for word in ["s!", "m!", "f!"] {
            for text in [
                r#""plain sorry""#,
                r#""{x} sorry {y}""#,
                r#""\{sorry} {x}""#,
                r#""{f "sorry"}""#,
                r#""{f "}"} sorry""#,
                r#""{({ a := 1 } : A)} sorry""#,
                r#""{f '"'} sorry {f '}'}""#,
                r#""{x /- } sorry -/} -- /- ""#,
                r#""{s!"{x} sorry"} sorry""#,
                "\"{f\n  x} sorry\"",
            ] {
                accepts(&format!("def t := {word}{text}\ndef u := 1"));
            }
            for text in [
                r#""{sorry}""#,
                r#""a {x} b {by sorry}""#,
                r#""\\{sorry}""#,
                r#""{f "}" sorry}""#,
                r#""{({ a := sorry } : A)}""#,
                r#""{f '"' sorry}""#,
                r#""{x /- } -/ sorry}""#,
                r#""{s!"{sorry}"}""#,
                r#""{"{"}" sorry"#,
                "\"{\n  sorry}\"",
            ] {
                refuses(&format!("def t := {word}{text}"), "prohibited Lean token sorry");
                refuses(&format!("def t := {word} /- a -/ {text}"), "prohibited Lean token sorry");
            }
            refuses(&format!("def t := {word}\"{{x\""), "unterminated");
            refuses(&format!("def t := {word}\"a\nb\""), "unterminated or multiline string");
        }
        refuses("def t := s!\"{x}\"\n\ndef u := s!\"{\n sorry}\"", "X.lean:4: prohibited");
    }

    /// Where the parser decides whether a string is interpolated.
    #[test]
    fn a_string_that_reads_in_two_ways_is_refused() {
        for before in ["panic! ", "println! ", "throwError ", "throwErrorAt x ", "trace[a.b] ", "(a).s!", "a.s!", "`s!"] {
            accepts(&format!("def t := {before}\"a sorry\""));
            accepts(&format!("def t := {before}\"a {{x}} sorry\""));
            refuses(&format!("def t := {before}\"{{sorry}}\""), "prohibited Lean token sorry");
            refuses(&format!("def t := {before}\"{{f \"}}\"}}\""), "two ways");
        }
        accepts(r#"def t := f "{sorry}""#);
    }

    #[test]
    fn a_raw_string_ends_at_its_own_hashes() {
        for text in [
            r###"r"\" ++ x"###,
            r###"r"{sorry}""###,
            r###"r#"a "sorry" \"#"###,
            r###"r##"a "# sorry "##"###,
            "r#\"a\n sorry -- /- \"#",
            r###"s!"{r#"}" sorry"#}""###,
        ] {
            accepts(&format!("def t := {text}\ndef u := 1"));
        }
        for text in [
            r###"r"\" sorry"###,
            r###"r#"a"# sorry"###,
            r###"r##"a "# b"## sorry"###,
            r###"bar"a" sorry"###,
            r###"s!"{r#"}"# sorry}""###,
        ] {
            refuses(&format!("def t := {text}"), "prohibited Lean token sorry");
        }
        refuses("def t := r#\"a\"", "unterminated raw string");
        refuses("def t := (a).r\"a\"", "two ways");
    }

    /// Tokens after which a comment, a string or a word starts elsewhere than
    /// a reader of single characters would think.
    #[test]
    fn tokens_are_cut_where_lean_cuts_them() {
        for text in [
            "def f (a' : A) := a'.b xs[0]'h '\\'' '\\\\' '\\x41' '\\u0041' 'λ' '-'",
            "def n := 0xFF + 0b10 + 0o17 + 1_000 + 1.5e3 + 2e-3 + x.1.2",
            "def «a \" b» := x₁ /\\ y \\/ z <-> w -- sorry",
            "/-- a -/ def a := 1 /-! sorry -/",
        ] {
            accepts(text);
        }
        for text in [
            "def f := '\\\"' sorry -- '\"'",
            "def f := a'\"' \" sorry",
            "def «\"» := sorry",
            "def f := λsorry",
            "def f := x <--y sorry",
            "def f := x //- 1 sorry",
            "def f := x <<<-- \"\n sorry",
            "def f := x <=<-- /-\n sorry",
            "def f := x =<<-- /-\n sorry",
            "def f := x /\\- 1 sorry",
            "/--/ \" -/ sorry",
        ] {
            refuses(text, "prohibited Lean token sorry");
        }
        accepts("evaluate");
        accepts("eval");
        accepts("def f := xs[i+1]'h + xs[i+1]'h' + xs[i+1]");
        refuses("def f := xs[i+1]'-'", "a quote that can be read in two ways");
        refuses("def n := 1sorry", "a number runs into a word");
        refuses("def n := 0xg", "a number runs into a word");
        refuses("def c := 'ab", "a quote that begins no character");
        refuses("def s := \"\\q\"", "invalid escape");
        refuses("def «a", "unterminated name");
    }

    #[test]
    fn a_word_touches_a_symbol_from_a_closed_list_alone() {
        accepts("#check x\n#print axioms x\n#guard_msgs(drop info) in\n#guard x\n#measure_tx x\ndef v := #v[1] ++ #[x] ~ m");
        accepts("def f := a ~m b\ndef g := 5#8 + 0#(w)");
        for word in ["eval", "eval!", "eval1", "checks", "print_x", "guards", "w", "V"] {
            refuses(&format!("#{word} x"), &format!("prohibited Lean token #{word}"));
        }
        refuses("#check.r\"a\"", "two ways");
        refuses("def f := x #'h'", "a quote that can be read in two ways");
        accepts("def f := x #'h");
        refuses("def f := 0#w", "prohibited Lean token #w");
        refuses("def f := a ~mb", "prohibited Lean token ~m before a word");
        accepts("def f := ~~~mask");
    }

    #[test]
    fn a_source_does_not_change_how_it_is_read() {
        for token in ["term_parser", "leading_parser", "binder_predicate", "declare_simp_like_tactic"] {
            refuses(token, &format!("prohibited Lean token {token}"));
        }
        refuses("set_option doc.verso true", "prohibited Lean token verso");
        accepts("def parser := 1\ndef parser_state := 2");
    }

    /// The scan assumes the tokens of Init. Only a header can leave them out.
    #[test]
    fn a_source_has_init() {
        for text in ["prelude\nimport Init.Core", "/- a -/ prelude", "module\n-- a\nprelude\nimport Init.Core"] {
            refuses(text, "prohibited Lean token prelude");
        }
        accepts("import Tarn.Prelude\ndef prelude := 1\ndef f := s!\"{prelude}\"");
        accepts("module\nimport Tarn.Prelude\ndef module := prelude");
    }

    /// `init` and its kind are ordinary names outside a list of attributes.
    #[test]
    fn an_attribute_that_runs_its_declaration_is_refused_in_a_list_alone() {
        for text in [
            "@[init] def f := g",
            "@[init g] opaque_ f",
            "@[simp, init] def f := g",
            "@[local init] def f := g",
            "@[«init»] def f := g",
            "@[/- a -/ init] def f := g",
            "@[a [1], init] def f := g",
            "@[a @[b], init] def f := g",
            "attribute [init] f",
            "attribute [local simp, init] f",
            "attribute /- a -/ [\n init] f",
        ] {
            refuses(text, "prohibited Lean token init");
        }
        for name in ["builtin_init", "doc_role", "cpass", "simprocAttr", "unused_variables_ignore_fn"] {
            refuses(&format!("@[{name}] def f := g"), &format!("prohibited Lean token {name}"));
            accepts(&format!("def {name} := [{name}]"));
        }
        for text in [
            "def init := xs.foldl (init := init) f",
            "def f (init : List Nat) := [init, init]",
            "@[simp] def init := [init]",
            "def init := x\ncontract [init \"init(address)\"]",
            "@[deprecated List.init] def f := [init]",
            "attribute [simp] init\ndef f := [init]",
            "def f := s!\"[init] {[init]}\"",
            "def f := x.attribute [init]",
        ] {
            accepts(text);
        }
        refuses("attribute [simp [a], instance] f", "prohibited Lean token instance");
        accepts("attribute [simp] f\ninstance : A := b");
    }

    #[test]
    fn a_command_that_runs_code_is_refused() {
        for token in ["simproc", "dsimproc_decl", "register_option", "register_simp_attr", "register_error_explanation",
            "declare_config_elab", "postprocess_traces", "docs_to_verso", "idbg", "#widget"] {
            refuses(&format!("{token} x"), &format!("prohibited Lean token {token}"));
        }
        refuses("simproc_pattern% x => y", "prohibited Lean token simproc_pattern");
        refuses("set_option sat.solver \"a\"", "prohibited Lean token sat.solver");
        refuses("set_option «sat».solver \"a\"", "prohibited Lean token sat.solver");
        accepts("def register_name := declare_winner widget\n#guard f simprocs sat solver");
    }

    #[test]
    fn literal_includes_leading_zeroes_and_exact_size() {
        let prefix = "@[irreducible] def code : _root_.List _root_.Nat := _root_.Tarn.bytesOf ";
        assert_eq!(literal(&format!("{prefix}2 0x0001")).unwrap(), [0, 1]);
        assert!(literal(&format!("{prefix}1 0x0001")).is_err());
        assert!(compare(&[0, 1], &[0, 1, 0])
            .unwrap_err()
            .to_string()
            .contains("byte 2"));
    }
}
