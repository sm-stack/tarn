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
        line.strip_prefix("@[irreducible] def code : List Nat := Adder.bytesOf ")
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

// This is an extra source hygiene check, independent of Lean's transitive
// axiom check. Ignore ordinary string literals, line and nested block comments.
fn scan(file: &Path, source: &str) -> Result<()> {
    let mut depth = 0;
    let mut quoted = false;
    for (line, text) in source.lines().enumerate() {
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
            } else if ch == '"' {
                quoted = true;
            } else if ch.is_alphanumeric() || ch == '_' {
                let mut token = ch.to_string();
                while let Some(c) =
                    chars.next_if(|c| c.is_alphanumeric() || matches!(c, '_' | '\''))
                {
                    token.push(c);
                }
                if matches!(
                    token.as_str(),
                    "sorry" | "sorryAx" | "admit" | "axiom" | "native_decide" | "unsafe"
                ) {
                    return Err(format!(
                        "{}:{}: prohibited Lean token {token}",
                        file.display(),
                        line + 1
                    )
                    .into());
                }
            }
        }
    }
    Ok(())
}

impl Project {
    pub(super) fn audit(
        &self,
        supplied: Option<Vec<u8>>,
        supplied_rom: Option<Vec<u8>>,
    ) -> Result<()> {
        let core = self.formal(Path::new(".."))?.join("Adder");
        let files = sources()?;
        for file in &files {
            scan(file.strip_prefix("..")?, &fs::read_to_string(file)?)?;
        }
        let mut hashes = vec![];
        for name in ["Lang.lean", "Plain.lean", "Evm.lean", "Check.lean"] {
            let source = fs::read_to_string(core.join(name))?;
            scan(Path::new(name), &source)?;
            hashes.push((name, Sha256::digest(source.as_bytes())));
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
        println!("  Verified.bytecode {claim}");
        println!("  Axioms [propext, Quot.sound] · 2 tamper checks passed · kernel replay passed");
        println!(
            "  Statement SHA-256 {:x}",
            Sha256::digest(format!("theorem bytecode {claim}").as_bytes())
        );
        println!(
            "  Clean source scan · {} project files + 4 core files",
            files.len()
        );
        for (name, hash) in hashes {
            println!("  {name} SHA-256 {hash:x}");
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scan_source_tokens() {
        let check = |s: &str| scan(Path::new("src/X.lean"), s);
        check("-- sorry\n/- axiom /- sorry -/ -/\ndef sorryText := \"native_decide\"").unwrap();
        for token in ["sorry", "axiom", "native_decide", "admit", "unsafe"] {
            let e = check(&format!("/- note -/\nby {token}")).unwrap_err();
            assert!(e.to_string().contains("src/X.lean:2"));
        }
    }

    #[test]
    fn literal_includes_leading_zeroes_and_exact_size() {
        let prefix = "@[irreducible] def code : List Nat := Adder.bytesOf ";
        assert_eq!(literal(&format!("{prefix}2 0x0001")).unwrap(), [0, 1]);
        assert!(literal(&format!("{prefix}1 0x0001")).is_err());
        assert!(compare(&[0, 1], &[0, 1, 0])
            .unwrap_err()
            .to_string()
            .contains("byte 2"));
    }
}
