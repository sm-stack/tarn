//! A proof over several modules, for a contract that is small: `tarn build`
//! writes them, and `tarn audit` takes them as they were written alone and
//! replays each. benchmarks/safe has a proof that needs them.
use super::{lake, LAKE};
use std::{fs, path::Path, process::Command};

/// `tarn` with a test budget of three weight units per bin.
fn tarn(dir: &Path, args: &[&str], success: bool) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir).args(args).env("TARN_PARTS", "0,3").output().unwrap();
    let log = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert_eq!(out.status.success(), success, "{args:?}\n{log}");
    log
}

/// A clean contract directory without generated modules or Lake results.
fn project(name: &str) -> tempfile::TempDir {
    let from = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests").join(name);
    let tmp = tempfile::tempdir().unwrap();
    fs::create_dir(tmp.path().join("src")).unwrap();
    for file in ["Tarn.toml", "src/Main.lean", "src/Statements.lean", "src/lean-toolchain", "storage.lock.json"] {
        if from.join(file).exists() { fs::copy(from.join(file), tmp.path().join(file)).unwrap(); }
    }
    let library = format!("path = {:?}", Path::new(env!("CARGO_MANIFEST_DIR")).join("formal"));
    let lakefile = fs::read_to_string(from.join("src/lakefile.toml")).unwrap();
    let moved = lakefile.replace("path = \"../../../formal\"", &library);
    assert_ne!(lakefile, moved);
    fs::write(tmp.path().join("src/lakefile.toml"), moved).unwrap();
    tmp
}

fn built() -> (tempfile::TempDir, Vec<String>) {
    let tmp = project("batch");
    let src = tmp.path().join("src");
    assert!(!fs::read_to_string(src.join("Statements.lean")).unwrap().contains("Part"));
    tarn(tmp.path(), &["build"], true);
    let parts: Vec<_> = (1..).map(|i| format!("Witness/Part{i}.lean")).take_while(|file| src.join(file).exists()).collect();
    let last = parts.len();
    let hub = fs::read_to_string(src.join("Witness.lean")).unwrap();
    assert!(last >= 2 && hub.contains(&format!("\nimport Witness.Part{last}\n")), "{parts:?}");
    (tmp, parts)
}

// Give the fixture 8 GiB of available memory and normal pressure.
// Lake, the process sampler and the host lane cap stay real.
#[cfg(target_os = "macos")]
fn proof_probes(dir: &Path) -> std::ffi::OsString {
    use std::{env, os::unix::fs::PermissionsExt};
    for (name, script) in [
        ("sysctl", r#"#!/bin/sh
if [ "$*" = "-n kern.memorystatus_vm_pressure_level" ]; then
    echo 1
else
    exec /usr/sbin/sysctl "$@"
fi
"#),
        ("vm_stat", r#"#!/bin/sh
echo 'Mach Virtual Memory Statistics: (page size of 16384 bytes)
Pages free: 524288.
Pages inactive: 0.
Pages speculative: 0.'
"#),
    ] {
        let file = dir.join(name);
        fs::write(&file, script).unwrap();
        fs::set_permissions(file, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let paths = env::var_os("PATH").unwrap();
    env::join_paths([dir.to_owned()].into_iter().chain(env::split_paths(&paths))).unwrap()
}

#[test]
fn dx1_forced_erc20_shards_preserve_modules_and_output() {
    use std::path::PathBuf;
    fn files(root: &Path, dir: &Path, paths: &mut Vec<PathBuf>) {
        for entry in fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                files(root, &path, paths);
            } else if path.starts_with(root.join("out"))
                || path.extension().is_some_and(|ext| ext == "lean" || ext == "olean") {
                paths.push(path.strip_prefix(root).unwrap().to_owned());
            }
        }
    }

    let _guard = super::lake_guard();
    // Below the scheduler's 12 GiB threshold even the static cap is one.
    if tarn::codegen::slots::host_ram_bytes().is_none_or(|bytes| bytes < 12 << 30) {
        eprintln!("Skipping the two-lane ERC-20 comparison: requires at least 12 GiB of host RAM");
        return;
    }
    #[cfg(target_os = "macos")]
    let probes = tempfile::tempdir().unwrap();
    #[cfg(target_os = "macos")]
    let path = proof_probes(probes.path());
    let [(serial, left), (parallel, right)] = [1, 2].map(|cap| {
        let tmp = project("erc20");
        let dir = tmp.path();
        let mut build = Command::new(env!("CARGO_BIN_EXE_tarn"));
        #[cfg(target_os = "macos")]
        build.env("PATH", &path);
        let out = build.current_dir(dir).arg("build").env("TARN_PARTS", "0,3")
            .env("LEAN_NUM_THREADS", cap.to_string()).output().unwrap();
        let log = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success() && !log.contains('\x1b'), "{log}");
        for claim in ["Verified", "Created"] {
            assert!(log.contains(&format!("{claim}.bytecode Tx kernel type checked [propext, Quot.sound]")), "{log}");
        }
        // Check the actual cold proof window, before any cached replay.
        let summary = log.lines().find(|line| line.starts_with("proof: ") && line.contains("lanes 1 to ")).unwrap();
        println!("cap {cap}: {summary}");
        let peak_lanes = summary.rsplit_once("lanes 1 to ").unwrap().1.parse::<usize>().unwrap();
        assert_eq!(peak_lanes, cap, "{summary}");

        let mut paths = vec![PathBuf::from("src/Witness.lean"), PathBuf::from("src/Creation.lean")];
        for tree in ["out", "src/Witness", "src/.lake/build/lib/lean/Witness"] {
            files(dir, &dir.join(tree), &mut paths);
        }
        paths.sort();
        for file in ["out/Witness.hex", "src/Witness/Part2.lean", "src/.lake/build/lib/lean/Witness/Part2.olean"] {
            assert!(paths.iter().any(|p| p == Path::new(file)), "missing {file}");
        }
        (tmp, paths)
    });
    assert_eq!(left, right);
    for path in left {
        assert!(fs::read(serial.path().join(&path)).unwrap() == fs::read(parallel.path().join(&path)).unwrap(),
            "different bytes in {}", path.display());
    }
}

const RAW: [&str; 4] = ["audit", "--entry", "dispatch", "../out/Witness.hex"];

#[test]
fn a_build_divides_a_proof_and_an_audit_replays_every_sibling() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let (tmp, _) = built();
    let root = tmp.path();
    let formal = root.join("src");
    let objects = || ["Witness/Part1", "Witness/Code", "Statements"].map(|m| fs::metadata(formal.join(format!(".lake/build/lib/lean/{m}.olean"))).unwrap().modified().unwrap());
    let before = objects();

    // Act and assert: what was written passes and is not compiled again.
    let log = tarn(root, &["audit"], true);
    assert!(log.contains("fresh Tx replay passed") && !log.contains("In one process"), "{log}");
    assert_eq!(objects(), before);
    // So it does by the name of the entry alone.
    let log = tarn(&formal, &RAW, true);
    assert!(log.contains("fresh Tx replay passed"), "{log}");
    assert_eq!(objects(), before);

    // A full audit can rebuild every sibling with only the sources left.
    fs::remove_dir_all(formal.join(".lake/build")).unwrap();
    let log = tarn(root, &["audit"], true);
    assert!(log.contains("fresh Tx replay passed"), "{log}");
    assert!(objects().into_iter().zip(before).all(|(now, old)| now > old));
}

#[test]
fn an_audit_refuses_replaced_or_missing_siblings() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let (tmp, parts) = built();
    let root = tmp.path();
    let formal = root.join("src");
    let read = |file: &str| fs::read_to_string(formal.join(file)).unwrap();
    let statements = read("Statements.lean");
    let last = parts.len();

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
    let other = "is not what tarn build writes for src/Statements.lean";
    let line = first.lines().find(|line| line.starts_with("tx_segments ")).unwrap();
    let forbidden = concat!("axi", "om");
    refused(&parts[0], Some(&first.replace("set_option", &format!("{forbidden} free : False\nset_option"))), &format!("token {forbidden}"));
    for text in [
        first.replace("tarn.shard 1 in", "tarn.shard 2 in"),
        first.replace(line, &format!("theorem upperCheck (h : False) : False := h\n{line}")),
        first.replace(" code witness", " (Tarn.bytesOf 1 0x00) witness"),
        first.replace("tarn.shardWeight 3", "tarn.shardWeight 2"),
        first.replace("import Witness.Data\n", "import Witness.Data\nimport Lean\n"),
    ] {
        assert_ne!(text, first);
        refused(&parts[0], Some(&text), &format!("Part1.lean {other}"));
    }
    refused(&parts[1], Some(&second.replace("import Witness.Data", "import Witness.Code")), &format!("Part2.lean {other}"));
    refused("Witness/Code.lean", None, "unscanned external import Witness.Code");
    refused(&parts[0], None, "Part1.lean is not there");
    refused(&parts[last - 1], None, &format!("Part{last}.lean is not there"));
    refused("Witness.lean", Some(&hub.replace(&format!("Part{last}"), "Part1")), "imports no part of the proof");
    let shorter = hub.replace(&format!("import Witness.Part{last}\n"), "");
    refused("Witness.lean", Some(&shorter), &format!("src/Witness/Part{last}.lean is no module of the last build"));
    refused("Witness.lean", Some(&hub.replace(&format!("Part{last}"), "Code")), "imports no part of the proof");
    refused("Witness/Other.lean", Some("def harmless := 1\n"), "src/Witness/Other.lean is no module of the last build");
    // The names are those of Statements.
    let named = statements.replacen("code witness cuts states", "code witness cuts states [other]", 1);
    assert_ne!(named, statements);
    refused("Statements.lean", Some(&named), &format!("Data.lean {other}"));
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
    let stray = "src/Witness/Sub/Extra.lean is no module of the last build";
    for (dir, args) in [(root, &["audit"][..]), (&formal, &RAW)] {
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
    for (dir, args) in [(root, &["audit"][..]), (&formal, &RAW)] {
        extra();
        let log = tarn(dir, args, false);
        assert!(log.contains(stray) && !log.contains("fresh Tx replay passed"), "{args:?}\n{log}");
        assert!(!olean("Witness.Sub.Extra").exists(), "{args:?} kept its object");
    }
}

#[test]
fn a_record_is_bound_to_its_entry_and_its_proofs_are_checked_again() {
    let _guard = super::lake_guard();
    let (tmp, _) = built();
    let src = tmp.path().join("src");
    let check = |source: &str, why: &str| {
        fs::write(src.join(".lake/Join.lean"), source).unwrap();
        let output = lake(&src).args(["env", "lean", ".lake/Join.lean"]).output().unwrap();
        let log = format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
        assert!(!output.status.success() && log.contains(why), "{log}");
    };
    let statements = fs::read_to_string(src.join("Statements.lean")).unwrap();
    let line = statements.lines().find(|s| s.starts_with("tx_segments ")).unwrap();
    let imports = "import Main\nimport Witness\nimport Tarn.Tx.Segments\nnamespace Verified\n";
    for other in [line.replace("dispatch", "other"), line.replace("balanceOf", "otherName")] {
        assert_ne!(line, other);
        check(&format!("{imports}def other := dispatch\n{other}\n"), "run tarn build again");
    }

    // The command goes through the same record and join as a real block.
    // The other check exists but proves a different proposition.
    check(r#"import Tarn.Tx.Segments
open Lean Elab Command Tarn.Tx.DAG
namespace Broken
theorem otherCheck : (2 : Nat) = 2 := rfl
set_option tarn.shard 0 in
run_cmd do
  Resume.glue (← `(theorem localCheck : (1 : Nat) = 1 := otherCheck))
  Resume.finish #[] false (← `(True.intro))
run_cmd do
  discard <| Resume.joinProof #[]
"#, "Type mismatch");
}
