//! The life of a stateful project outside this repository: `init --tx`,
//! `check`, `ship`, `export --sol` and `forge test`, with the library as a path
//! and as a git dependency, and the hints for a first contract's mistakes.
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
    // The stages above have built all of the library that a project needs.
    let log = tarn(tmp.path(), &["init", "--tx", "second"], true);
    assert!(log.contains("The Tarn library is built already") && !log.contains("minutes"), "{log}");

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

/// Each is a mistake in the Main.lean that `init --tx` wrote, with the code
/// that the hint asks for in its place where that is short.
#[test]
fn mistakes_in_a_first_contract_get_a_hint_that_works() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let project = tmp.path().join("mycounter");
    tarn(tmp.path(), &["init", "--tx", "mycounter"], true);
    let main = project.join("formal/Main.lean");
    let counter = fs::read_to_string(&main).unwrap();
    let edit = |from: &str, to: &str| {
        assert_eq!(counter.matches(from).count(), 1, "{from}");
        fs::write(&main, counter.replace(from, to)).unwrap();
    };
    let refused = |hint: &str| {
        let log = tarn(&project, &["check"], false);
        assert!(log.contains("[E019] formal/Main.lean:") && log.contains(hint), "{hint}\n{log}");
        assert!(!log.contains("LEAN_PATH=") && !log.contains("cannot evaluate code"), "{hint}\n{log}");
        log
    };
    let sum = "  let new ← old + (1 : U256)\n";
    let method = "/-- Adds one and returns";

    edit(sum, "  let two : U256 := 2\n  let new ← old * two\n");
    let log = refused("Core.req (decide (a.val = 0 ∨ wdiv p a.val = b.val)) []");
    let lines: Vec<_> = log.lines().skip_while(|l| !l.contains("let p := wmul")).take(3).map(|l| l.trim()).collect();
    let product = lines.join("\n  ").replace("a.val", "old.val").replace("b.val", "two.val").replace("let c ", "let new ");
    edit(sum, &format!("  let two : U256 := 2\n  {product}\n"));
    tarn(&project, &["check"], true);

    let helper = "def next (old : U256) : Tx U256 := tarn_do\n  let new ← old + (1 : U256)\n  return new\n";
    let called = counter.replace(sum, "  let new ← next old\n");
    fs::write(&main, called.replace(method, &format!("{helper}\n{method}"))).unwrap();
    refused("tx_inline <helper>");
    fs::write(&main, called.replace(method, &format!("{helper}tx_inline next\n\n{method}"))).unwrap();
    tarn(&project, &["check"], true);

    edit(sum, &format!("  Core.req (old.val % 2 = 0) []\n{sum}"));
    refused("wmod x.val 2 in place of x.val % 2");
    edit(sum, &format!("  Core.req (wmod old.val 2 = 0) []\n{sum}"));
    tarn(&project, &["check"], true);

    edit("storage! Counter { value : U256 }", "storage! Counter { value : Nat }");
    refused("Storage fields are Bool, Address, U8 to U256");

    edit("def count : View U256 := Counter.value.get", "def count : View U256 := tarn_do\n  let x ← Counter.value.get\n  Core.req (x.val ≠ 0) []\n  return x");
    refused("is a Query");
    edit("def count : View U256 := Counter.value.get", "def count : Query U256 := tarn_do\n  let x ← Counter.value.get\n  Core.req (x.val ≠ 0) []\n  return x");
    tarn(&project, &["check"], true);

    edit(sum, "  let new ← old + 1\n");
    refused("`let c ← old + (1 : U256)`");
    edit(sum, "  let new := old + (1 : U256)\n");
    refused("`let c ← old + x`, not `let c := old + x`");

    edit(sum, &format!("  if old.val >= 100 then throw []\n{sum}"));
    refused("`Core.req (old.val < 100) []` in place of `if old.val >= 100 then throw []`");
    edit(sum, &format!("  Core.req (old < 100) []\n{sum}"));
    refused("`old.val < 100`, not `old < 100`");
    edit(sum, &format!("  Core.req (old.val < 100) []\n{sum}"));
    tarn(&project, &["check"], true);

    // An ordinary error of Lean has no hint. What the reader says of the
    // sorry in its place is left out, and a second error is not.
    edit(sum, "  let new ← oldd + (1 : U256)\n  let two := newer\n");
    let log = tarn(&project, &["check"], false);
    assert!(log.contains("Unknown identifier `oldd`") && log.contains("Unknown identifier `newer`"), "{log}");
    assert!(!log.contains("sorry"), "{log}");
    // One that the author wrote is not left out with them.
    let own = format!("theorem todo : 1 = 1 := sorry\n\n{method}");
    fs::write(&main, counter.replace(sum, "  let new ← oldd + (1 : U256)\n").replace(method, &own)).unwrap();
    let log = tarn(&project, &["check"], false);
    assert!(log.contains("Unknown identifier `oldd`") && log.matches("declaration uses `sorry`").count() == 1, "{log}");

    // Zero seconds are too few for any equation.
    edit("tx_dispatch dispatch", "set_option tarn.kernelSeconds 0\ntx_dispatch dispatch");
    refused("set_option tarn.kernelSeconds 300");
}

#[test]
fn verify_says_when_the_proof_is_of_another_source() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let project = tmp.path().join("mycounter");
    tarn(tmp.path(), &["init", "--tx", "mycounter"], true);
    let log = tarn(&project, &["build"], true);
    // Below the traces of both builds, where it is seen.
    let arms = log.find("\ntx_segments takes 2 names in states [..], as many as formal/Statements.lean has\n");
    assert!(arms.is_some() && arms > log.rfind(" built out/Creation.hex"), "{log}");

    let main = project.join("formal/Main.lean");
    let counter = fs::read_to_string(&main).unwrap();
    let edited = counter.replace("(1 : U256)", "(2 : U256)");
    assert_ne!(edited, counter);
    fs::write(&main, edited).unwrap();
    let log = tarn(&project, &["verify"], false);
    assert!(log.contains("[E016] formal/Statements.lean:") && log.contains("Run tarn build, then tarn verify."), "{log}");
    assert!(log.contains("DAG.upper tidied.nodes witness = true") && !log.contains("sorryAx"), "{log}");

    tarn(&project, &["build"], true);
    tarn(&project, &["verify"], true);
}

/// The last search of a build has the price of the project's fork, and so far
/// it finds nothing that Osaka's price did not.
#[test]
fn the_price_of_a_byte_under_either_fork_gives_one_code() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let (from, project) = (root.join("tests/erc20"), tmp.path().join("erc20"));
    fs::create_dir_all(project.join("formal")).unwrap();
    for file in ["formal/lean-toolchain", "formal/Main.lean"] {
        fs::copy(from.join(file), project.join(file)).unwrap();
    }
    let lakefile = fs::read_to_string(from.join("formal/lakefile.toml")).unwrap();
    let library = format!("path = \"{}\"", root.join("formal").display());
    assert!(lakefile.contains("path = \"../../../formal\""), "{lakefile}");
    fs::write(project.join("formal/lakefile.toml"), lakefile.replace("path = \"../../../formal\"", &library)).unwrap();
    let manifest = fs::read_to_string(from.join("Tarn.toml")).unwrap();

    let [osaka, glamsterdam] = ["osaka", "glamsterdam"].map(|fork| {
        fs::write(project.join("Tarn.toml"), format!("fork = \"{fork}\"\n{manifest}")).unwrap();
        tarn(&project, &["build"], true);
        let read = |file: &str| fs::read_to_string(project.join("out").join(file)).unwrap();
        (read("Witness.hex"), read("Creation.hex"), read("Witness.trace").matches("each method by its own schedule").count())
    });

    // The price reached the optimizer, which searched once more for it.
    assert!(glamsterdam.2 > osaka.2 && osaka.2 > 0, "{} {}", glamsterdam.2, osaka.2);
    assert!(!osaka.0.is_empty());
    assert_eq!((osaka.0, osaka.1), (glamsterdam.0, glamsterdam.1));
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
