//! Audit decoded runtime bytes. Neither an ABI, a span file, nor a hash
//! reported by the compiler is evidence for the theorem's code literal.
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
    let mut defs = statement.lines().filter_map(|line| {
        line.strip_prefix(
            "@[irreducible] def code : _root_.List _root_.Nat := _root_.Adder.bytesOf ",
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
    println!("  Axioms {axioms} · 2 tamper checks passed · kernel replay passed");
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
        ("Lang.lean", env!("ADDER_CORE_Lang")),
        ("Plain.lean", env!("ADDER_CORE_Plain")),
        ("Evm.lean", env!("ADDER_CORE_Evm")),
        ("Check.lean", env!("ADDER_CORE_Check")),
        ("Core.lean", env!("ADDER_CORE_Core")),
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
        let core = self.formal(Path::new(".."))?.join("Adder");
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
                    "{e}\nIf you rebuilt the project, run adder verify to refresh Statements.lean."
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
        if self.reuse_lib {
            println!("  Compiled kernel type checked · test replay of project modules only (library reused)");
        } else {
            println!("  Compiled kernel type checked · fresh replay of all modules");
        }
        println!(
            "  Statement SHA-256 {:x}",
            Sha256::digest(format!("theorem bytecode {claim}").as_bytes())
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
        for token in ["sorry", "axiom", "native_decide", "admit", "unsafe"] {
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
        let prefix = "@[irreducible] def code : _root_.List _root_.Nat := _root_.Adder.bytesOf ";
        assert_eq!(literal(&format!("{prefix}2 0x0001")).unwrap(), [0, 1]);
        assert!(literal(&format!("{prefix}1 0x0001")).is_err());
        assert!(compare(&[0, 1], &[0, 1, 0])
            .unwrap_err()
            .to_string()
            .contains("byte 2"));
    }
}
