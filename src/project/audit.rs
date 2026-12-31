//! Audit decoded runtime bytes. Neither an ABI, a span file, nor a hash
//! reported by the compiler is evidence for the theorem's code literal.
use super::pins::{Pin, Role};
use super::source::scan;
use super::*;
use sha2::{Digest, Sha256};
use std::io::Write;
use std::process::Stdio;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Checker {
    #[default]
    Leanchecker,
    Leap,
    Both,
}

impl Checker {
    pub(super) fn parse(value: &str) -> Result<Self> {
        match value {
            "leanchecker" => Ok(Self::Leanchecker),
            "leap" => Ok(Self::Leap),
            "both" => Ok(Self::Both),
            _ => Err("--checker expects leanchecker, leap or both".into()),
        }
    }

    fn uses_leanchecker(self) -> bool {
        matches!(self, Self::Leanchecker | Self::Both)
    }

    fn uses_leap(self) -> bool {
        matches!(self, Self::Leap | Self::Both)
    }
}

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

// Check the compiled theorem with explicit kernel constants and freshly
// decoded bytes, independently of the generated .spec and statement text.
pub(super) fn check_type(
    module: &str,
    entry: &str,
    code: &[u8],
    rom: Option<&Rom>,
    bundle: Option<&split::Bundle>,
) -> Result<()> {
    let mut pins = Vec::new();
    if let Some(r) = rom {
        pins.push((r.address(), r.code.as_slice()));
    }
    if let Some(b) = bundle {
        pins.extend(b.runtimes());
    }
    let literals = pins
        .iter()
        .map(|(addr, bytes)| format!("(0x{addr}, {}, 0x{})", bytes.len(), evmrun::to_hex(bytes)))
        .collect::<Vec<_>>()
        .join(", ");
    let check = include_str!("Audit.lean")
        .replace("-- @INSTANCES@\n", include_str!("Instances.lean"))
        .replace(RAW_TYPE.0, RAW_TYPE.1)
        .replace("@MODULE@", module)
        .replace("@ENTRY@", entry)
        .replace("@LENGTH@", &code.len().to_string())
        .replace("@HEX@", &evmrun::to_hex(code))
        .replace("@PINS@", &literals);
    write_changed("Audit.lean", &check)?;
    let log = run_command(lake_command().args(["env", "lean", "Audit.lean"]))?;
    if !String::from_utf8(log)?
        .lines()
        .any(|s| s == "Verified.bytecode kernel type checked")
    {
        return Err("kernel type check did not run".into());
    }
    for (addr, bytes) in pins {
        println!(
            "  Checked pin 0x{addr} · {} B · SHA-256 {:x}",
            bytes.len(),
            Sha256::digest(bytes)
        );
    }
    Ok(())
}

/// Pass the targets to Lake in the given order so it can schedule independent
/// modules together. An empty `lake build` would build the package defaults.
fn build_modules(modules: &[String], build: impl FnOnce(&[&str]) -> Result<()>) -> Result<()> {
    if modules.is_empty() {
        return Ok(());
    }
    let targets: Vec<_> = modules.iter().map(|name| format!("+{name}")).collect();
    build(&targets.iter().map(String::as_str).collect::<Vec<_>>())
}

// Lean 4.36 accepts one --fresh target and replays its entire import
// closure in an empty environment. Include even unreferenced src modules.
// Main.lean is embedded in Export, Planned or Refined by export_source.
pub(super) fn replay(
    module: &str,
    artifacts: &[String],
    reuse_lib: bool,
    checker: Checker,
    jobs: usize,
    theorems: &[String],
) -> Result<()> {
    let mut imports = format!("import {module}\nimport Statements\n");
    for name in artifacts {
        imports += &format!("import {name}\n");
    }
    let mut extra = Vec::new();
    for file in sources()? {
        let path = file.strip_prefix("../src")?.with_extension("");
        if path == Path::new("Main") {
            continue;
        }
        let name = path
            .to_str()
            .ok_or("invalid module path")?
            .replace('/', ".");
        if !name.split('.').all(|s| {
            !s.is_empty()
                && s.chars()
                    .all(|c| c.is_alphanumeric() || matches!(c, '_' | '\''))
        }) {
            return Err(format!("invalid source module {name}").into());
        }
        imports += &format!("import {name}\n");
        extra.push(name);
    }
    build_modules(&extra, |targets| run_command(lake_command().arg("build").args(targets)).map(drop))?;
    // Query the same declarations that leanchecker will replay. Main is
    // embedded in the selected export, so importing Main here would duplicate it.
    let mut source = format!("{imports}#print axioms _root_.Verified.bytecode\n");
    for name in theorems {
        // Project::open validates every component before interpolation.
        source += &format!(
            r#"open Lean in
run_cmd do
  unless (← getConstInfo `{name}) matches .thmInfo _ do
    throwError "{name} is not a theorem"
#print axioms _root_.{name}
"#
        );
    }
    write_changed("AuditReplay.lean", &source)?;
    let report = String::from_utf8(run_command(lake_command().args([
        "env",
        "lean",
        "-o",
        ".lake/build/lib/lean/AuditReplay.olean",
        "AuditReplay.lean",
    ]))?)?;
    let axioms = bytecode_axioms(&report)?;
    if checker.uses_leanchecker() {
        if reuse_lib {
            // Without --fresh, leanchecker replays only named modules. Give
            // it the complete project list, including unused source modules.
            let mut args = vec!["env", "leanchecker"];
            args.extend(
                imports
                    .lines()
                    .map(|line| line.strip_prefix("import ").unwrap()),
            );
            lake(&args)?;
        } else {
            lake(&["env", "leanchecker", "--fresh", "AuditReplay"])?;
        }
    }
    let leap_note = if checker.uses_leap() {
        Some(replay_leap(jobs, theorems)?)
    } else {
        None
    };
    match checker {
        Checker::Leanchecker => {
            println!("  Axioms {axioms} · 2 tamper checks passed · kernel replay passed");
        }
        Checker::Leap => {
            println!(
                "  Axioms {axioms} · 2 tamper checks passed · leap-kernel replay passed ({})",
                leap_note.as_deref().unwrap_or("ok")
            );
        }
        Checker::Both => {
            println!(
                "  Axioms {axioms} · 2 tamper checks passed · dual-kernel replay passed (leanchecker + leap-kernel: {})",
                leap_note.as_deref().unwrap_or("ok")
            );
        }
    }
    if !theorems.is_empty() {
        println!("  User theorems");
        for line in report
            .lines()
            .filter(|s| !s.starts_with("'Verified.bytecode' "))
        {
            println!("{line}");
        }
    }
    Ok(())
}

fn leap_kernel_bin() -> String {
    env::var("TARN_LEAP_KERNEL")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .unwrap_or_else(|| "leap-kernel".to_owned())
}

fn validate_ndjson_export(ndjson: &[u8], stderr: &str, targets: &[String]) -> Result<()> {
    if stderr.contains("PANIC") {
        return Err(format!("leanexport reported a panic:\n{stderr}").into());
    }
    if ndjson.is_empty() {
        return Err("leanexport produced an empty export".into());
    }
    let text = std::str::from_utf8(ndjson)
        .map_err(|e| format!("leanexport output is not valid UTF-8: {e}"))?;
    let mut lines = text.lines();
    let Some(header) = lines.next() else {
        return Err("leanexport produced no header line".into());
    };
    if !header.contains("\"meta\"") {
        return Err(format!("unexpected leanexport header: {header}").into());
    }
    if !text.contains("\"thm\"") {
        return Err("leanexport output contains no theorem declarations".into());
    }
    for target in targets {
        for part in target.split('.') {
            let needle = format!("\"str\":\"{part}\"");
            if !text.contains(&needle) {
                return Err(format!(
                    "leanexport output is missing declaration component '{part}' for '{target}'"
                )
                .into());
            }
        }
    }
    Ok(())
}

fn run_leap_kernel_file(bin: &str, export_path: &Path, jobs: usize) -> Result<String> {
    let file = fs::File::open(export_path)?;
    let mut cmd = Command::new(bin);
    cmd.stdin(Stdio::from(file))
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if env::var_os("KERNEL_THREADS").is_none() {
        cmd.env("KERNEL_THREADS", jobs.max(1).to_string());
    }
    let output = cmd.output().map_err(|e| {
        format!(
            "cannot run leap-kernel ({bin}): {e}. Build leap-kernel from https://github.com/zksecurity/leap (kernel/) and add it to PATH, or set TARN_LEAP_KERNEL"
        )
    })?;
    let stderr = String::from_utf8_lossy(&output.stderr).trim().to_owned();
    let stdout = String::from_utf8_lossy(&output.stdout).trim().to_owned();
    let detail = if !stderr.is_empty() {
        stderr.clone()
    } else {
        stdout
    };
    match output.status.code() {
        Some(0) => {
            let summary = stderr
                .lines()
                .last()
                .filter(|l| !l.trim().is_empty())
                .unwrap_or("accepted")
                .to_owned();
            Ok(summary)
        }
        Some(1) => Err(format!("leap-kernel rejected AuditReplay:\n{detail}").into()),
        Some(2) => {
            Err(format!("leap-kernel declined AuditReplay (unsupported construct):\n{detail}").into())
        }
        code => Err(format!(
            "leap-kernel failed (exit {}):\n{detail}",
            code.map_or_else(|| "signal".to_owned(), |c| c.to_string())
        )
        .into()),
    }
}

fn replay_leap(jobs: usize, theorems: &[String]) -> Result<String> {
    let bin = leap_kernel_bin();
    let mut targets = vec!["Verified.bytecode".to_owned()];
    targets.extend(theorems.iter().cloned());

    let mut args = vec!["env", "leanexport", "AuditReplay", "--"];
    args.extend(targets.iter().map(String::as_str));
    let export = lake_command().args(&args).output().map_err(|e| {
        format!("cannot run `lake env leanexport`: {e}")
    })?;
    let stderr = String::from_utf8_lossy(&export.stderr);
    if !export.status.success() {
        return Err(format!("lake env leanexport failed:\n{stderr}").into());
    }
    validate_ndjson_export(&export.stdout, &stderr, &targets)?;

    let export_path = Path::new("AuditReplay.ndjson");
    {
        let mut f = fs::File::create(export_path)?;
        f.write_all(&export.stdout)?;
    }
    let result = run_leap_kernel_file(&bin, export_path, jobs);
    let _ = fs::remove_file(export_path);
    result
}

fn bytecode_axioms(report: &str) -> Result<&str> {
    let mut claims = report
        .lines()
        .filter_map(|s| s.strip_prefix("'Verified.bytecode' "));
    let axioms = claims
        .next()
        .and_then(|s| s.strip_prefix("depends on axioms: "));
    match axioms {
        Some(list @ "[propext, Quot.sound]") if claims.next().is_none() => Ok(list),
        _ => Err(format!("missing or unexpected Verified.bytecode axiom report:\n{report}").into()),
    }
}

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
            Role::Semantic | Role::Proved => source::library(&name, std::str::from_utf8(&source)?)?,
            Role::Plain => source::unpinned(Path::new(&name), std::str::from_utf8(&source)?)?,
            Role::HashOnly => {}
        }
        hashes.push((name, actual, role));
    }
    Ok(hashes)
}

/// What the report of an audit calls the pinned files, in the order to read them.
const GROUPS: [(&[Role], &str); 3] = [
    (&[Role::Semantic, Role::Plain], "Semantic definitions, trusted · hash and token scan"),
    (&[Role::Proved], "Checker and lemmas, proved and not trusted · hash and token scan"),
    (&[Role::HashOnly], "Syntax, macros, proof production and the definitions beside them · hash alone. Trust and read those that --claim lists"),
];

/// The pinned files below what each is to a theorem. Each is in one group.
fn library_report(hashes: &[(String, String, Role)]) -> Vec<String> {
    let mut lines = vec![];
    for (roles, title) in GROUPS {
        let files: Vec<_> = hashes.iter().filter(|(.., role)| roles.contains(role)).collect();
        lines.push(format!("  {title} · {} files", files.len()));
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
            if fs::read_to_string(package.join("Tarn.lean"))? != include_str!("../../formal/Tarn.lean") {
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

/// A module outside the statement's reading list can still change how a
/// declaration elaborates. Accept plain definitions under the unpinned
/// source policy. Extensions must match the reviewed implementation.
fn frontend_only(stem: &str, text: &str) -> Result<()> {
    let name = format!("{stem}.lean");
    if let Err(reason) = source::unpinned(Path::new(&name), text) {
        let Some((_, expected, _)) = pins::TX.iter().find(|&&(n, ..)| n == stem) else {
            return Err(reason.into());
        };
        if format!("{:x}", Sha256::digest(text)) != *expected {
            return Err(format!("core hash mismatch for {name}: imported frontend extension").into());
        }
    }
    Ok(())
}

/// The entry probe imports Main. Check every project file it will load
/// and discard project objects before running the first elaborator.
pub(super) fn before_grade() -> Result<()> {
    objects::clear(Path::new("."), &[])?;
    clone::renew(Path::new("."), false)?;
    let core = tx_core()?;
    // Only the common pins are required before the entry grade is known.
    // tx_sources checks the full inventory for ordered bytecode proofs.
    library_hashes(&core, &[])?;
    library_origins(&core, &[])?;
    let library = core.parent().ok_or("missing Tarn package root")?;
    if fs::read_to_string(library.join("Tarn.lean"))? != include_str!("../../formal/Tarn.lean") {
        return Err("unexpected imports in Tarn.lean".into());
    }
    for module in imports::check(&["Main", "Tarn"], library, &[], Path::new("."))? {
        if module == "Tarn" { continue; }
        if let Some(rel) = module.strip_prefix("Tarn.") {
            let stem = rel.replace('.', "/");
            if !pins::all().any(|&(name, ..)| name == stem) {
                frontend_only(&stem, &fs::read_to_string(core.join(format!("{stem}.lean")))?)?;
            }
            continue;
        }
        let path = module_path(&module);
        scan(&path, &fs::read_to_string(&path)?)?;
    }
    Ok(())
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
    let loaded = if fresh { imports::check(roots, library, &[], Path::new("."))? } else { vec![] };
    Ok((core, loaded))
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
}

impl Bundle {
    /// `named` has the address that the build says and the code of each facet.
    pub(super) fn new(space: String, named: Vec<(String, Vec<u8>)>, guarded: bool) -> Result<Self> {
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
        if named.is_empty() {
            return Err("a router without facets".into());
        }
        Ok(Self { space, facets: named.into_iter().map(|(_, code)| code).collect(), guarded, packed: false })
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
            let n = tarn::codegen::Accounts::largest_prefix(root, &self.facets)?;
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
        &format!("TxProbe.main `{root} \"{entry}\".toName {claim} {export} {locked}"),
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
        Some(parts) if fresh => parts.checked()?,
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
        parts.make()?;
        checks = parts.checked()?;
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
        let kept = [&["Statements".to_owned()], &files[..]].concat();
        objects::settle(&kept, &tx::apart(loaded.clone(), &kept)?)?;
    }
    checks.extend(bundle.map(Bundle::modules).unwrap_or_default());
    build_modules(&checks, |targets| progress::lake_build(targets).map(drop))?;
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

impl Project {
    pub(super) fn audit(
        &mut self,
        supplied: Option<Vec<u8>>,
        supplied_rom: Option<Vec<u8>>,
    ) -> Result<()> {
        let core = self.formal(Path::new(".."))?.join("Tarn");
        let files = sources()?;
        for file in &files {
            scan(file.strip_prefix("..")?, &fs::read_to_string(file)?)?;
        }
        let hashes = library_hashes(&core, &[])?;
        self.ensure_formal()?;
        if self.workers.is_none() {
            self.workers = worker::Pool::discover(self)?;
        }
        let runs = self.optimizer_runs.unwrap_or(200);
        let runtime = format!("../out/{}.hex", self.name);
        if !Path::new(&runtime).is_file() {
            self.build_proved(false, runs)?;
        }
        let rom = self.rom("../out")?;
        match (&rom, supplied_rom) {
            (Some(r), Some(data)) => {
                compare(&data, &r.code).map_err(|e| format!("ROM mismatch: {e}"))?
            }
            (Some(_), None) if supplied.is_some() => {
                return Err("supply the pinned ROM runtime after the main runtime".into())
            }
            (None, Some(_)) => return Err("unexpected ROM runtime".into()),
            _ => {}
        }
        let deployed = match supplied {
            Some(bytes) => bytes,
            None => input(&runtime)?,
        };
        deployable(deployed.len())?;
        // Catch mutation of either side before verify regenerates the file.
        if Path::new("Statements.lean").exists() {
            compare(
                &deployed,
                &literal(&fs::read_to_string("Statements.lean")?)?,
            )
            .map_err(|e| {
                format!(
                    "{e}\nIf you rebuilt the project, run tarn build --proof-only to refresh Statements.lean."
                )
            })?;
        }
        let code = self.check_proof(true, Path::new("../out"))?;
        library_hashes(&core, &[])?;
        library_origins(&core, &[])?;
        if self.rom("../out")? != rom {
            return Err("ROM changed during audit".into());
        }
        if let Some(r) = rom {
            println!(
                "  Pinned ROM 0x{} · {} B · SHA-256 {:x}",
                r.address(),
                r.code.len(),
                Sha256::digest(&r.code)
            );
        }
        let statements = fs::read_to_string("Statements.lean")?;
        let proved = literal(&statements)?;
        compare(&code, &proved)?;
        compare(&deployed, &proved)?;
        let claim = statements
            .lines()
            .find_map(|line| {
                line.strip_prefix("theorem bytecode ")
                    .and_then(|s| s.strip_suffix(" := by"))
            })
            .ok_or("missing Verified.bytecode statement")?;
        println!(
            "Audit passed · {} · {} B identical to Verified.code",
            self.name,
            proved.len()
        );
        println!(
            "  Supplied & proved runtime SHA-256 {:x}",
            Sha256::digest(&proved)
        );
        println!("  Verified.bytecode {}", claim.replace("_root_.", ""));
        match (self.checker, self.reuse_lib) {
            (Checker::Leanchecker, true) => {
                println!("  Compiled kernel type checked · test replay of project modules only (library reused)");
            }
            (Checker::Leanchecker, false) => {
                println!("  Compiled kernel type checked · fresh replay of all modules");
            }
            (Checker::Leap, _) => {
                println!("  Compiled kernel type checked · leap-kernel replay of Verified.bytecode export");
            }
            (Checker::Both, true) => {
                println!("  Compiled kernel type checked · leanchecker (library reused) + leap-kernel dual replay");
            }
            (Checker::Both, false) => {
                println!("  Compiled kernel type checked · fresh leanchecker + leap-kernel dual replay");
            }
        }
        println!(
            "  Statement SHA-256 {:x}",
            Sha256::digest(format!("theorem bytecode {claim}").as_bytes())
        );
        println!(
            "  Clean source scan · {} project files + {} core files · {} library pins checked",
            files.len(),
            pins::CORE.len(),
            hashes.len()
        );
        library_report(&hashes).iter().for_each(|line| println!("{line}"));
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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

    #[test]
    fn unrelated_definitions_need_no_transaction_digest_but_extensions_do() {
        frontend_only("Tx/Calls", "def extra := 1").unwrap();
        assert!(frontend_only("Tx/Calls", "instance : Inhabited Nat := ⟨0⟩").is_err());
        let dispatch = include_str!("../../formal/Tarn/Tx/Dispatch.lean");
        frontend_only("Tx/Dispatch", dispatch).unwrap();
        assert!(frontend_only("Tx/Dispatch", &format!("{dispatch}\n")).is_err());
    }

    #[test]
    fn replay_requires_the_exact_bytecode_axioms() {
        let ok = "'Verified.bytecode' depends on axioms: [propext, Quot.sound]";
        assert_eq!(bytecode_axioms(ok).unwrap(), "[propext, Quot.sound]");
        assert!(bytecode_axioms(&ok.replace("Verified.bytecode", "Other")).is_err());
        assert!(bytecode_axioms(&ok.replace("]", ", extra]")).is_err());
        assert!(bytecode_axioms(&format!("{ok}\n{ok}")).is_err());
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
            "Tx/Actions", "Tx/External", "Tx/Calls", "Tx/Answers", "Tx/Run", "Tx/ImageDef", "Tx/Recover", "Tx/Query",
            "Tx/Signed", "Tx/Claims", "Tx/Ghost", "Tx/Bundle",
        ];
        let plain = vec!["Tx/Field", "Tx/Place", "Tx/Std", "Tx/Std/Ownable", "Tx/Std/ReentrancyGuard", "Tx/Std/SafeERC20"];
        assert_eq!(sorted(tx(Role::Semantic)), sorted(semantic));
        assert_eq!(sorted(tx(Role::Plain)), sorted(plain));
        let core = |role: Role| pins::CORE.iter().filter(|p| p.2 == role).map(|p| p.0).collect::<Vec<_>>();
        assert_eq!(core(Role::Semantic), ["Lang", "Plain", "Tx/Tree", "Machine", "Core", "DynamicReturnDef", "IR"]);
        assert_eq!(core(Role::Proved), ["Check", "Proof/WordBounds"]);
        assert_eq!(tx(Role::Proved), [""; 0]);
        assert!(pins::SURFACE.iter().all(|p| p.2 == Role::HashOnly));
        let names = sorted(pins::all().chain(pins::TX).map(|p| p.0).collect());
        assert!(names.windows(2).all(|w| w[0] != w[1]), "a file has two pins");
    }

    /// A stateful statement is read without a proof between its definitions. The
    /// four that stay are bounds that a definition needs for the word it makes.
    /// Of the files of `Tx` that have their hash alone, such a file imports none
    /// but `Schema`, for a standard module.
    #[test]
    fn the_definitions_of_a_stateful_statement_stand_without_their_proofs() {
        let mut lemmas = vec![];
        for stem in [tx(Role::Semantic), tx(Role::Plain)].concat() {
            for line in fs::read_to_string(format!("formal/Tarn/{stem}.lean")).unwrap().lines() {
                if let Some((_, rest)) = line.split_once("theorem ").filter(|(before, _)| ["", "private "].contains(before)) {
                    lemmas.push(rest.split_whitespace().next().unwrap().to_owned());
                }
                if let Some(module) = line.strip_prefix("import Tarn.Tx.") {
                    let read = format!("Tx/{}", module.replace('.', "/"));
                    let alone = pins::TX.iter().all(|&(pin, _, role)| pin != read || role == Role::HashOnly) && read != "Tx/Tree";
                    assert!(!alone || stem.starts_with("Tx/Std/") && read == "Tx/Schema", "{stem} imports {read}");
                }
            }
        }
        lemmas.sort_unstable();
        assert_eq!(lemmas, ["codeWord_lt", "replyAt_lt", "shl_lt", "signExtend_lt"]);
    }

    /// A file of lemmas has no definition, and the soundness of the checker is a
    /// theorem over the machine that Proof/Machine relates to `Runs`.
    #[test]
    fn what_is_called_proved_is_no_definition_or_has_a_soundness_proof() {
        let read = |stem: &str| fs::read_to_string(format!("formal/Tarn/{stem}.lean")).unwrap();
        let commands = |stem: &str| read(stem).lines().filter_map(|l| l.split_whitespace().next().filter(|_| !l.starts_with(' ')).map(str::to_owned)).collect::<Vec<_>>();
        let bounds = commands("Proof/WordBounds");
        assert!(bounds.iter().any(|c| c == "theorem"));
        assert!(["def", "abbrev", "structure", "inductive", "class", "instance", "opaque"].iter().all(|c| !bounds.contains(&c.to_string())));
        assert!(read("Proof/Sound").contains("import Tarn.Check\n"));
        // No file of definitions reads the checker.
        for &(stem, _, role) in pins::all().chain(pins::TX) {
            if matches!(role, Role::Semantic | Role::Plain) {
                assert!(!read(stem).lines().any(|l| l == "import Tarn.Check"), "{stem}");
            }
        }
    }

    #[test]
    fn the_report_has_each_pin_once_below_what_it_is() {
        for (extra, counts) in [(&[][..], [7, 2, 20]), (pins::TX, [25, 2, 70])] {
            let hashes = library_hashes(Path::new("formal/Tarn"), extra).unwrap();
            let report = library_report(&hashes);
            let (titles, files): (Vec<_>, Vec<_>) = report.iter().partition(|line| !line.starts_with("    "));
            assert_eq!(files.len(), hashes.len());
            for (name, digest, _) in &hashes {
                assert_eq!(files.iter().filter(|l| ***l == format!("    {name} SHA-256 {digest}")).count(), 1, "{name}");
            }
            for ((title, (_, begin)), count) in titles.iter().zip(GROUPS).zip(counts) {
                assert_eq!(**title, format!("  {begin} · {count} files"));
            }
            let at = |line: &str| report.iter().position(|l| l.trim_start().starts_with(line)).unwrap();
            assert!(at("Machine.lean") < at("Checker and lemmas") && at("Checker and lemmas") < at("Check.lean"));
            assert!(at("Check.lean") < at("Syntax, macros") && at("Syntax, macros") < at("Prelude.lean"));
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
            "import", "open", "namespace", "end", "variable", "def", "abbrev", "structure", "tx_inline",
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
                assert!(commands.contains(&word), "{stem}.lean:{}: {line}", at + 1);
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

    #[test]
    fn lake_gets_one_ordered_batch_and_no_default_targets() {
        build_modules(&[], |_| panic!("no modules to build")).unwrap();
        let modules = ["Witness.Code", "Witness.Part1", "Witness", "Bundled.Router"];
        let result = build_modules(&modules.map(String::from), |targets| {
            assert_eq!(targets, ["+Witness.Code", "+Witness.Part1", "+Witness", "+Bundled.Router"]);
            Err("failed Witness.Part1".into())
        });
        assert_eq!(result.unwrap_err().to_string(), "failed Witness.Part1");
    }

    #[test]
    fn checker_option_parses_all_variants() {
        assert_eq!(Checker::parse("leanchecker").unwrap(), Checker::Leanchecker);
        assert_eq!(Checker::parse("leap").unwrap(), Checker::Leap);
        assert_eq!(Checker::parse("both").unwrap(), Checker::Both);
        assert!(Checker::parse("unknown").is_err());
    }

    #[test]
    fn ndjson_export_validation_catches_panics_and_missing_targets() {
        let targets = vec!["Verified.bytecode".to_owned()];
        let valid = concat!(
            "{\"meta\":{\"exporter\":{\"name\":\"lean4export\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Verified\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"bytecode\"}}\n",
            "{\"thm\":{\"name\":2,\"type\":0,\"value\":0,\"levelParams\":[]}}\n"
        );
        validate_ndjson_export(valid.as_bytes(), "", &targets).unwrap();
        assert!(validate_ndjson_export(valid.as_bytes(), "PANIC at LeanExport", &targets).is_err());
        assert!(validate_ndjson_export(b"", "", &targets).is_err());
        assert!(validate_ndjson_export(b"{\"in\":1}\n", "", &targets).is_err());
        assert!(validate_ndjson_export(
            valid.replace("\"thm\"", "\"def\"").as_bytes(),
            "",
            &targets
        )
        .is_err());
        assert!(validate_ndjson_export(
            valid.as_bytes(),
            "",
            &["Verified.bytecode".to_owned(), "Missing.spec".to_owned()]
        )
        .is_err());
    }

    #[cfg(unix)]
    #[test]
    fn leap_kernel_runner_handles_verdicts_and_missing_binary() {
        use std::os::unix::fs::PermissionsExt;

        let dir = tempfile::tempdir().unwrap();
        let export = dir.path().join("AuditReplay.ndjson");
        fs::write(&export, "{\"meta\":{}}\n").unwrap();

        let make_script = |name: &str, body: &str| {
            let path = dir.path().join(name);
            fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
            fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
            path.to_str().unwrap().to_owned()
        };

        let ok_bin = make_script(
            "ok-leap",
            "cat >/dev/null; echo 'checked 42 declaration groups (2 threads configured)' >&2; exit 0",
        );
        let summary = run_leap_kernel_file(&ok_bin, &export, 2).unwrap();
        assert!(summary.contains("checked 42 declaration groups"), "{summary}");

        let reject_bin = make_script("reject-leap", "echo 'bad proof' >&2; exit 1");
        let err = run_leap_kernel_file(&reject_bin, &export, 2)
            .unwrap_err()
            .to_string();
        assert!(err.contains("rejected") && err.contains("bad proof"), "{err}");

        let decline_bin = make_script("decline-leap", "echo 'unsupported' >&2; exit 2");
        let err = run_leap_kernel_file(&decline_bin, &export, 2)
            .unwrap_err()
            .to_string();
        assert!(err.contains("declined") && err.contains("unsupported"), "{err}");

        let missing = dir.path().join("does-not-exist").to_str().unwrap().to_owned();
        let err = run_leap_kernel_file(&missing, &export, 2)
            .unwrap_err()
            .to_string();
        assert!(err.contains("TARN_LEAP_KERNEL"), "{err}");
    }
}
