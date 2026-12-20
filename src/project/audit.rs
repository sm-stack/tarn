//! Audit decoded runtime bytes. Neither an ABI, a span file, nor a hash
//! reported by the compiler is evidence for the theorem's code literal.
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

pub(super) fn parse_sha256(flag: &str, value: &str) -> Result<String> {
    let hex = value.strip_prefix("0x").unwrap_or(value);
    if hex.len() != 64 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(format!("{flag} expects a 64-character hex SHA-256 digest").into());
    }
    Ok(hex.to_ascii_lowercase())
}

fn verify_statement_pin(expanded: &[u8], expected: Option<&str>, out_path: &str) -> Result<String> {
    if expanded.is_empty() {
        return Err("Audit.lean produced an empty expanded statement".into());
    }
    let actual = format!("{:x}", Sha256::digest(expanded));
    if let Some(pin) = expected {
        let pin = parse_sha256("statement_sha256", pin)?;
        if actual != pin {
            return Err(format!(
                "expanded statement SHA-256 mismatch ({out_path}): expected {pin}, got {actual}"
            )
            .into());
        }
    }
    Ok(actual)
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
    let mut defs = statement.lines().filter_map(|line| {
        line.strip_prefix(
            "@[irreducible] def code : _root_.List _root_.Nat := _root_.Tarn.bytesOf ",
        )
    });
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

fn compare(deployed: &[u8], proved: &[u8]) -> Result<()> {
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

// Keep new prohibited spellings out of source diffs, including test data.
// These patterns are exact, compile-time strings.
const SKIP_KERNEL_TC: &str = concat!("skip", "KernelTC");
const IMPLEMENTED_BY: &str = concat!("implemented", "_by");

// This is an extra source hygiene check, independent of Lean's transitive
// axiom check. Ignore ordinary string literals, line and nested block comments.
fn scan(file: &Path, source: &str) -> Result<()> {
    let mut depth = 0;
    let mut after_hash = false;
    for (line, text) in source.lines().enumerate() {
        let mut quoted = false;
        let mut chars = text.chars().peekable();
        while let Some(ch) = chars.next() {
            if quoted {
                match ch {
                    '\\' => {
                        chars.next();
                    }
                    '"' => quoted = false,
                    _ => {}
                }
            } else if ch == '/' && chars.next_if_eq(&'-').is_some() {
                depth += 1;
            } else if depth > 0 {
                if ch == '-' && chars.next_if_eq(&'/').is_some() {
                    depth -= 1;
                }
            } else if ch == '-' && chars.next_if_eq(&'-').is_some() {
                break;
            } else if ch == '\'' && chars.clone().take(2).eq(['"', '\'']) {
                after_hash = false;
                chars.nth(1); // the character literal '"'
            } else if ch == '"' {
                after_hash = false;
                quoted = true;
            } else if ch.is_alphanumeric() || ch == '_' {
                let mut token = ch.to_string();
                while let Some(c) =
                    chars.next_if(|c| c.is_alphanumeric() || matches!(c, '_' | '\''))
                {
                    token.push(c);
                }
                if after_hash && token == "eval" {
                    token.insert(0, '#');
                }
                after_hash = false;
                if matches!(
                    token.as_str(),
                    "sorry" | "sorryAx" | "admit" | "axiom" | "native_decide" | "unsafe"
                ) || matches!(
                    token.as_str(),
                    "macro_rules"
                        | "macro"
                        | "elab"
                        | "elab_rules"
                        | "notation"
                        | "syntax"
                        | "run_cmd"
                        | "run_meta"
                        | SKIP_KERNEL_TC
                        | "ofReduceBool"
                        | IMPLEMENTED_BY
                        | "extern"
                        | "opaque"
                        | "csimp"
                        | "initialize"
                        | "builtin_initialize"
                        | "run_tac"
                        | "command_elab"
                        | "#eval"
                        | "term_elab"
                        | "tactic"
                        | "declare_syntax_cat"
                        | "syntax_cat"
                        | "local_macro"
                        | "delab"
                        | "app_delab"
                        | "app_unexpander"
                        | "formatter"
                        | "parenthesizer"
                        | "category_parenthesizer"
                        | "combinator_formatter"
                        | "combinator_parenthesizer"
                ) {
                    return Err(format!(
                        "{}:{}: prohibited Lean token {token}",
                        file.display(),
                        line + 1
                    )
                    .into());
                }
            } else if !ch.is_whitespace() {
                after_hash = ch == '#';
            }
        }
        if quoted {
            return Err(format!(
                "{}:{}: unterminated or multiline string",
                file.display(),
                line + 1
            )
            .into());
        }
    }
    if depth != 0 {
        return Err(format!("{}: unterminated block comment", file.display()).into());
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
        .replace("@MODULE@", module)
        .replace("@ENTRY@", entry)
        .replace("@LENGTH@", &code.len().to_string())
        .replace("@HEX@", &evmrun::to_hex(code))
        .replace("@PINS@", &literals);
    write_changed("Audit.lean", &check)?;
    let log = run_command(Command::new("lake").args(["env", "lean", "Audit.lean"]))?;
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
        lake(&["build", &format!("+{name}")])?;
        imports += &format!("import {name}\n");
    }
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
    let report = String::from_utf8(run_command(Command::new("lake").args([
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
    let export = Command::new("lake").args(&args).output().map_err(|e| {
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

fn core_hashes(core: &Path) -> Result<Vec<(&'static str, String)>> {
    let mut hashes = Vec::new();
    for (name, expected) in [
        ("Lang.lean", env!("TARN_CORE_Lang")),
        ("Plain.lean", env!("TARN_CORE_Plain")),
        ("Evm.lean", env!("TARN_CORE_Evm")),
        ("Check.lean", env!("TARN_CORE_Check")),
        ("Core.lean", env!("TARN_CORE_Core")),
        ("DynamicReturnDef.lean", env!("TARN_CORE_DynamicReturnDef")),
        ("IR.lean", env!("TARN_CORE_IR")),
    ] {
        let source = fs::read(core.join(name))?;
        let actual = format!("{:x}", Sha256::digest(&source));
        if actual != expected {
            return Err(format!(
                "core hash mismatch for {name}: expected {expected}, got {actual}"
            )
            .into());
        }
        scan(Path::new(name), std::str::from_utf8(&source)?)?;
        hashes.push((name, actual));
    }
    Ok(hashes)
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
        let hashes = core_hashes(&core)?;
        self.ensure_formal()?;
        if self.workers.is_none() {
            self.workers = worker::Pool::discover(self)?;
        }
        let runs = self.optimizer_runs.unwrap_or(200);
        let runtime = format!("out/{}.hex", self.name);
        if !Path::new(&runtime).is_file() {
            self.build(false, runs, "out")?;
        }
        let rom = self.rom("out")?;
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
        // Catch mutation of either side before verify regenerates the file.
        if Path::new("Statements.lean").exists() {
            compare(
                &deployed,
                &literal(&fs::read_to_string("Statements.lean")?)?,
            )
            .map_err(|e| {
                format!(
                    "{e}\nIf you rebuilt the project, run tarn verify to refresh Statements.lean."
                )
            })?;
        }
        let code = self.check_proof(runs, true)?;
        core_hashes(&core)?;
        if self.rom("out")? != rom {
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
        let expanded = fs::read("AuditStatement.txt")
            .map_err(|e| format!("missing expanded audit statement AuditStatement.txt: {e}"))?;
        let _ = fs::remove_file("AuditStatement.txt");
        let statement_path = format!("out/{}.statement.txt", self.name);
        write_changed(&statement_path, std::str::from_utf8(&expanded)?)?;
        let expanded_sha = verify_statement_pin(
            &expanded,
            self.statement_sha256.as_deref(),
            &statement_path,
        )?;
        let pin_status = if self.statement_sha256.is_some() {
            "pinned"
        } else {
            "not pinned"
        };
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
            "  Expanded statement SHA-256 {expanded_sha} ({statement_path}, {pin_status})"
        );
        println!(
            "  Clean source scan · {} project files + {} core files",
            files.len(),
            hashes.len()
        );
        for (name, hash) in hashes {
            println!("  {name} SHA-256 {hash}");
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn statement_pin_validates_format_and_digest() {
        let body = b"theorem Verified.bytecode : True\n";
        let digest = verify_statement_pin(body, None, "out/x.statement.txt").unwrap();
        assert_eq!(digest.len(), 64);
        assert_eq!(
            verify_statement_pin(body, Some(&digest.to_uppercase()), "out/x.statement.txt").unwrap(),
            digest
        );
        assert_eq!(
            verify_statement_pin(body, Some(&format!("0x{digest}")), "out/x.statement.txt").unwrap(),
            digest
        );
        let wrong = "0".repeat(64);
        assert!(verify_statement_pin(body, Some(&wrong), "out/x.statement.txt").is_err());
        assert!(verify_statement_pin(b"", None, "out/x.statement.txt").is_err());
        assert!(parse_sha256("--statement-sha256", "abcd").is_err());
        assert!(parse_sha256("--statement-sha256", &"z".repeat(64)).is_err());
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

    #[test]
    fn replay_requires_the_exact_bytecode_axioms() {
        let ok = "'Verified.bytecode' depends on axioms: [propext, Quot.sound]";
        assert_eq!(bytecode_axioms(ok).unwrap(), "[propext, Quot.sound]");
        assert!(bytecode_axioms(&ok.replace("Verified.bytecode", "Other")).is_err());
        assert!(bytecode_axioms(&ok.replace("]", ", extra]")).is_err());
        assert!(bytecode_axioms(&format!("{ok}\n{ok}")).is_err());
    }

    #[test]
    fn scan_source_tokens() {
        let check = |s: &str| scan(Path::new("src/X.lean"), s);
        check("-- sorry\n/- axiom /- sorry -/ -/\ndef sorryText := \"native_decide\"").unwrap();
        check("/- \" /- a -/\n -- /- b -/ -/\ndef x := '\"'").unwrap();
        assert!(check("/- unclosed").is_err());
        check("def eval := 1\n#check eval\n#evaluate eval -- #eval").unwrap();
        assert!(check("#\n eval 1").is_err());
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
            "#   eval",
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
