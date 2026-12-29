//! A proof over several modules, for a contract that is small: `tarn build`
//! writes them, and `tarn audit` takes them as they were written alone and
//! replays each. benchmarks/safe has a proof that needs them.
use super::{lake, LAKE};
use std::{fs, path::Path, process::Command};

/// `tarn` where every proof has parts, of three theorems each.
fn tarn(dir: &Path, args: &[&str], success: bool) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir).args(args).env("TARN_PARTS", "0,3").output().unwrap();
    let log = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert_eq!(out.status.success(), success, "{args:?}\n{log}");
    log
}

/// tests/batch in a directory of its own.
fn project() -> tempfile::TempDir {
    let from = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/batch");
    let tmp = tempfile::tempdir().unwrap();
    fs::create_dir(tmp.path().join("formal")).unwrap();
    for file in ["Tarn.toml", "formal/Main.lean", "formal/Statements.lean", "formal/lean-toolchain", "storage.lock.json"] {
        if from.join(file).exists() { fs::copy(from.join(file), tmp.path().join(file)).unwrap(); }
    }
    let library = format!("path = {:?}", Path::new(env!("CARGO_MANIFEST_DIR")).join("formal"));
    let lakefile = fs::read_to_string(from.join("formal/lakefile.toml")).unwrap();
    let moved = lakefile.replace("path = \"../../../formal\"", &library);
    assert_ne!(lakefile, moved);
    fs::write(tmp.path().join("formal/lakefile.toml"), moved).unwrap();
    tmp
}

#[test]
fn a_build_divides_a_proof_and_an_audit_refuses_every_other_part() {
    // Arrange
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = project();
    let root = tmp.path();
    let formal = root.join("formal");
    let read = |file: &str| fs::read_to_string(formal.join(file)).unwrap();
    let statements = read("Statements.lean");
    assert!(!statements.contains("Part"), "no source says anything of it");
    tarn(root, &["build"], true);
    let parts: Vec<_> = (1..).map(|i| format!("Witness/Part{i}.lean")).take_while(|file| formal.join(file).exists()).collect();
    let last = parts.len();
    assert!(last >= 2 && read("Witness.lean").contains(&format!("\nimport Witness.Part{last}\n")), "{parts:?}");
    let objects = || ["Witness/Part1", "Witness/Code", "Statements"].map(|m| fs::metadata(formal.join(format!(".lake/build/lib/lean/{m}.olean"))).unwrap().modified().unwrap());
    let before = objects();

    // Act and assert: what was written passes and is not compiled again.
    let log = tarn(root, &["audit"], true);
    assert!(log.contains("fresh Tx replay passed") && !log.contains("In one process"), "{log}");
    assert_eq!(objects(), before);
    // So it does by the name of the entry alone.
    let raw = ["audit", "--tx", "dispatch", "../out/Witness.hex"];
    let log = tarn(&formal, &raw, true);
    assert!(log.contains("fresh Tx replay passed"), "{log}");
    assert_eq!(objects(), before);

    // A text that no build writes, before anything is compiled.
    let refused = |file: &str, text: Option<&str>, why: &str| {
        let path = formal.join(file);
        let own = fs::read(&path).ok();
        match text {
            Some(text) => fs::write(&path, text).unwrap(),
            None => fs::remove_file(&path).unwrap(),
        }
        let log = tarn(root, &["audit"], false);
        assert!(log.contains(why) && !log.contains("fresh Tx replay passed"), "{file}: no {why} in\n{log}");
        match own {
            Some(own) => fs::write(&path, own).unwrap(),
            None => fs::remove_file(&path).unwrap(),
        }
    };
    let (first, second, hub) = (read(&parts[0]), read(&parts[1]), read("Witness.lean"));
    let other = "is not what tarn build writes for formal/Statements.lean";
    let line = first.lines().find(|line| line.starts_with("tx_segments ")).unwrap();
    for text in [
        first.replace("set_option", "axiom free : False\nset_option"),
        first.replace(line, &format!("theorem upperCheck (h : False) : False := h\n{line}")),
        first.replace(" code witness", " (Tarn.bytesOf 1 0x00) witness"),
        first.replace("checks 3", "checks 2"),
        first.replace("import Main\n", "import Main\nimport Lean\n"),
    ] {
        assert_ne!(text, first);
        refused(&parts[0], Some(&text), &format!("Part1.lean {other}"));
    }
    refused(&parts[1], Some(&second.replace("import Witness.Part1", "import Witness.Code")), &format!("Part2.lean {other}"));
    refused("Witness/Code.lean", None, "Code.lean is not there");
    refused(&parts[0], None, "Part1.lean is not there");
    refused(&parts[last - 1], None, &format!("Part{last}.lean is not there"));
    refused("Witness.lean", Some(&hub.replace(&format!("Part{last}"), "Part1")), "formal/Witness/Part2.lean is no module of the last build");
    refused("Witness.lean", Some(&hub.replace(&format!("Part{last}"), "Code")), "imports no part of the proof");
    refused("Witness/Other.lean", Some("def harmless := 1\n"), "formal/Witness/Other.lean is no module of the last build");
    // The names are those of Statements.
    let named = statements.replacen("code witness cuts states", "code witness cuts states [other]", 1);
    assert_ne!(named, statements);
    refused("Statements.lean", Some(&named), &format!("Part1.lean {other}"));
    // Other bytes than the proved ones.
    let data = read("Witness/Code.lean");
    let (head, code) = data.split_once(" 0x").unwrap();
    let flipped = if code.starts_with('0') { "1" } else { "0" };
    refused("Witness/Code.lean", Some(&format!("{head} 0x{flipped}{}", &code[1..])), "runtime mismatch at byte 0");

    // An object that Lake takes, with a proof that no kernel saw, or none. An
    // audit above removed the objects of parts that had no source.
    tarn(root, &["build", "--proof-only"], true);
    let olean = |module: &str| formal.join(format!(".lake/build/lib/lean/{}.olean", module.replace('.', "/")));
    let changed = |to: &str| format!("constants := data.constants.map fun c => match c with\n    \
        | .thmInfo t => if some t.name == first then {to} else c\n    | c => c");
    for (module, fields, whys) in [
        ("Witness.Part2", changed(".thmInfo { t with value := mkConst ``True.intro }"), &["leanchecker found a problem in Witness.Part2"]),
        ("Witness.Part1", changed(".axiomInfo { t with isUnsafe := false }"), &["unexpected Tx proof dependencies #[propext, Quot.sound, Verified."]),
    ] {
        let honest = fs::read(olean(module)).unwrap();
        fs::write(formal.join(".lake/Forge.lean"), format!("import Lean\nopen Lean\n#eval show IO Unit from do\n  \
            let (data,_) ← readModuleData {path:?}\n  \
            let first := data.constants.findSome? fun | .thmInfo t => some t.name | _ => none\n  \
            saveModuleData {path:?} `{module} {{ data with {fields} }}\n", path = olean(module).display().to_string())).unwrap();
        let out = lake(&formal).args(["env", "lean", ".lake/Forge.lean"]).output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
        assert_ne!(fs::read(olean(module)).unwrap(), honest);
        let log = tarn(root, &["audit"], false);
        assert!(whys.iter().all(|why| log.contains(why)) && !log.contains("fresh Tx replay passed"), "{module}: {whys:?}\n{log}");
        fs::write(olean(module), honest).unwrap();
    }

    // A module that no build writes, however deep, with its object.
    let extra = || {
        fs::create_dir_all(formal.join("Witness/Sub")).unwrap();
        fs::write(formal.join("Witness/Sub/Extra.lean"), "def extra := 1\n").unwrap();
        let out = lake(&formal).args(["build", "+Witness.Sub.Extra"]).output().unwrap();
        assert!(out.status.success() && olean("Witness.Sub.Extra").exists(), "{}", String::from_utf8_lossy(&out.stdout));
    };
    let stray = "formal/Witness/Sub/Extra.lean is no module of the last build";
    for (dir, args) in [(root, &["audit"][..]), (&formal, &raw)] {
        extra();
        let log = tarn(dir, args, false);
        assert!(log.contains(stray) && !log.contains("fresh Tx replay passed"), "{args:?}\n{log}");
        assert!(!olean("Witness.Sub.Extra").exists(), "{args:?} kept its object");
    }
    fs::remove_dir_all(formal.join("Witness/Sub")).unwrap();

    // A build puts back what it wrote, and one of a small code has no parts.
    fs::write(formal.join(&parts[0]), "axiom free : False\n").unwrap();
    tarn(root, &["build", "--proof-only"], true);
    assert_eq!(read(&parts[0]), first);
    super::tarn_command(root, &["build", "--no-verify"], true);
    assert!(!formal.join("Witness").exists() && read("Witness.lean").contains("def code"));

    // Nor may such a module be beside a proof that has no parts.
    for (dir, args) in [(root, &["audit"][..]), (&formal, &raw)] {
        extra();
        let log = tarn(dir, args, false);
        assert!(log.contains(stray) && !log.contains("fresh Tx replay passed"), "{args:?}\n{log}");
        assert!(!olean("Witness.Sub.Extra").exists(), "{args:?} kept its object");
    }
}
