//! The life of a stateful project outside this repository: `init --tx`,
//! `check`, `ship`, `export --sol` and `forge test`, with the library as a path
//! and as a git dependency.
use super::{tarn_command as tarn, LAKE};
use std::{fs, path::Path, process::Command};

fn run(dir: &Path, program: &str, args: &[&str]) -> String {
    let output = Command::new(program).current_dir(dir).args(args).output().unwrap();
    let log = format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
    assert!(output.status.success(), "{program} {args:?}\n{log}");
    log
}

fn stages(log: &str) -> Vec<&str> {
    log.lines().filter_map(|line| line.strip_prefix("==> ")).collect()
}

fn copy_tree(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let path = entry.unwrap().path();
        let target = to.join(path.file_name().unwrap());
        if path.is_dir() {
            copy_tree(&path, &target);
        } else {
            fs::copy(&path, target).unwrap();
        }
    }
}

/// A git repository with the library as it stands here. Returns its commit.
fn library_repository(dir: &Path) -> String {
    let formal = Path::new(env!("CARGO_MANIFEST_DIR")).join("formal");
    copy_tree(&formal.join("Tarn"), &dir.join("formal/Tarn"));
    for file in ["lakefile.toml", "lake-manifest.json", "lean-toolchain", "Tarn.lean"] {
        fs::copy(formal.join(file), dir.join("formal").join(file)).unwrap();
    }
    run(dir, "git", &["init", "-q"]);
    run(dir, "git", &["add", "-f", "."]);
    let identity = ["-c", "user.name=test", "-c", "user.email=test@example.org", "-c", "commit.gpgsign=false"];
    run(dir, "git", &[&identity[..], &["commit", "-q", "--no-verify", "-m", "Library"]].concat());
    run(dir, "git", &["rev-parse", "HEAD"]).trim().to_owned()
}

#[test]
fn a_new_tx_project_ships_and_passes_forge_test_as_it_is() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let project = tmp.path().join("mycounter");

    tarn(tmp.path(), &["init", "--tx", "mycounter"], true);
    let log = tarn(&project, &["doctor"], true);
    assert!(log.contains("OK  Tarn library ") && !log.contains("FAIL"), "{log}");
    let log = tarn(&project, &["ship"], true);

    assert_eq!(stages(&log), ["check", "build", "inspect", "verify", "audit"], "{log}");
    assert!(log.contains("fresh Tx replay passed"), "{log}");
    assert!(log.contains("Building the contract for the first time."), "{log}");
    assert!(log.contains("takes 2 names in states [..], as many as formal/Statements.lean has"), "{log}");
    tarn(&project, &["export", "--sol"], true);
    let log = run(&project, "forge", &["test"]);
    assert!(log.contains("[PASS] testIncrement()"), "{log}");
    run(&project, "forge", &["clean"]);
    assert!(!project.join("forge-out").exists());
    for file in ["Witness.hex", "Creation.hex", "MycounterDeploy.sol"] {
        assert!(project.join("out").join(file).is_file(), "forge clean removed {file}");
    }
    let log = tarn(&project, &["test"], false);
    assert!(log.contains("run 'tarn export --sol && forge test'"), "{log}");
    let log = tarn(tmp.path(), &["init", "--tx", "mycounter"], false);
    assert!(log.contains("Tarn.toml already exists"), "{log}");

    // The first stage that fails is the last, and names what to write.
    let main = project.join("formal/Main.lean");
    let counter = fs::read_to_string(&main).unwrap();
    let product = counter.replace("old + (1 : U256)", "old * (2 : U256)");
    assert_ne!(product, counter);
    fs::write(&main, product).unwrap();
    let log = tarn(&project, &["ship"], false);
    assert_eq!(stages(&log), ["check"], "{log}");
    assert!(log.contains("[E019] formal/Main.lean:") && log.contains("wmul"), "{log}");
}

/// Lake clones a git dependency below the project. The source path has to
/// lead `tarn` there, and the pins are compared with the files of the clone.
#[test]
fn tx_sources_finds_a_git_dependency() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let project = tmp.path().join("mycounter");
    let formal = project.join("formal");
    tarn(tmp.path(), &["init", "--tx", "mycounter"], true);
    let library = tmp.path().join("library");
    let rev = library_repository(&library);
    let lakefile = fs::read_to_string(formal.join("lakefile.toml")).unwrap();
    let path = lakefile.lines().find(|l| l.starts_with("path = ")).unwrap();
    let git = format!("git = \"file://{}\"\nrev = \"{rev}\"\nsubDir = \"formal\"", library.display());
    fs::write(formal.join("lakefile.toml"), lakefile.replace(path, &git)).unwrap();
    run(&formal, "lake", &["update"]);

    // Copies of the objects built here save the minutes of building them
    // again: `--no-build` fails if one does not fit the sources of the clone.
    // They are no links, since an audit refuses objects outside the clone.
    let clone = formal.join(".lake/packages/tarn/formal");
    let built = Path::new(env!("CARGO_MANIFEST_DIR")).join("formal/.lake/build");
    for dir in ["lib/lean/Tarn", "ir/Tarn"] {
        copy_tree(&built.join(dir), &clone.join(".lake/build").join(dir));
    }
    run(&formal, "lake", &["build", "--no-build", "+Tarn.Tx.Segments", "+Tarn.Tx.Constructor", "+Tarn.Tx.Generate"]);
    tarn(&project, &["verify"], true);

    let pinned = clone.join("Tarn/Tx/Run.lean");
    let text = fs::read_to_string(&pinned).unwrap();
    fs::write(&pinned, text + "\n-- edited\n").unwrap();
    let log = tarn(&project, &["verify"], false);
    assert!(log.contains("core hash mismatch for") && log.contains("Run"), "{log}");
}
