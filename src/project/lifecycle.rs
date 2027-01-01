//! The life of a stateful project outside this repository: `init`,
//! `check`, `build`, `audit`, `test` and `deploy`, with the library as a path
//! and as a git dependency, and the hints for a first contract's mistakes.
use super::{tarn_command as tarn, LAKE};
use std::{fs, path::Path, process::Command};

fn run(dir: &Path, program: &str, args: &[&str]) -> String {
    let output = Command::new(program).current_dir(dir).args(args).output().unwrap();
    let log = format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
    assert!(output.status.success(), "{program} {args:?}\n{log}");
    log
}

pub(super) fn copy_tree(from: &Path, to: &Path) {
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
    run(dir, "git", &["init", "-q", "-b", "main"]);
    run(dir, "git", &["add", "-f", "."]);
    let identity = ["-c", "user.name=test", "-c", "user.email=test@example.org", "-c", "commit.gpgsign=false"];
    run(dir, "git", &[&identity[..], &["commit", "-q", "--no-verify", "-m", "Library"]].concat());
    run(dir, "git", &["rev-parse", "HEAD"]).trim().to_owned()
}

#[test]
#[ignore = "requires make lean"]
fn cold_proof_only_loads_file_profiles_without_declared_answers() {
    let _guard = super::lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    super::fixture::package(root, "fixed", "dispatch", include_str!("../../tests/tx/fixed/src/Main.lean"));
    // Keep the loop trial enabled even though only mix has a profile.
    fs::write(root.join("Tarn.toml"), r#"name = "fixed"
entry = "dispatch"
optimizer_runs = 10000
[weights]
mix = 1
[[profile]]
name = "mix"
calldata_file = "mix.bin"
"#).unwrap();
    let proof = ["build", "--proof-only"];
    let missing = tarn(root, &proof, false);
    assert!(missing.contains("calldata_file mix.bin"), "{missing}");

    // The selector and argument must reach both layouts. Empty calldata
    // would revert, and this profile requires a successful return.
    let mut data = [0u8; 36];
    data[..4].copy_from_slice(&evmrun::keccak(b"mix(uint256)")[..4]);
    data[35] = 7;
    fs::write(root.join("mix.bin"), data).unwrap();
    let log = tarn(root, &proof, true);
    assert!(log.contains("Verified fixed") && root.join("out/Witness.turns").is_file(), "{log}");

    // Rechecking an existing proof needs no optimizer inputs.
    fs::remove_file(root.join("mix.bin")).unwrap();
    tarn(root, &proof, true);
}

#[test]
fn a_fast_tx_export_is_for_testing_only() {
    // Arrange: an earlier build already has a deployable stamp.
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let project = tmp.path().join("mycounter");
    tarn(tmp.path(), &["init", "mycounter", "--local"], true);
    tarn(&project, &["build"], true);
    let refused = || {
        let log = tarn(&project, &["deploy", "41"], false);
        assert!(log.contains("--fast") && log.contains("Run 'tarn build' first"), "{log}");
    };

    // Act and assert: neither proof-only nor a successful Forge test
    // promotes a development layout to a deployable one.
    assert!(tarn(&project, &["build", "--fast"], true).contains("First layout:"));
    refused();
    fs::remove_dir_all(project.join("src/.lake")).unwrap();
    tarn(&project, &["build", "--proof-only"], true);
    refused();
    assert!(!project.join("src/.lake/exported").exists());
    let log = tarn(&project, &["test", "--fast"], true);
    assert!(log.contains("Tested the first layout"), "{log}");
    assert!(log.contains("[PASS] testIncrement()"), "{log}");
    refused();

    // A proof cannot establish how an unmarked layout was built.
    fs::remove_file(project.join("out/Witness.mode")).unwrap();
    tarn(&project, &["build", "--proof-only"], true);
    assert!(!project.join("src/.lake/exported").exists());
    let log = tarn(&project, &["deploy", "41"], false);
    assert!(log.contains("Run 'tarn build'"), "{log}");

    // A regular search followed by its proof restores deployment.
    tarn(&project, &["build", "--no-verify"], true);
    fs::remove_dir_all(project.join("src/.lake")).unwrap();
    tarn(&project, &["build", "--proof-only"], true);
    let log = tarn(&project, &["deploy", "41"], true);
    assert!(log.contains("Script ran successfully"), "{log}");
}

#[test]
fn a_new_tx_project_passes_every_command_and_forge_test_as_it_is() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let project = tmp.path().join("mycounter");

    tarn(tmp.path(), &["init", "mycounter", "--local"], true);
    let log = tarn(&project, &["doctor"], true);
    assert!(log.contains("OK  Tarn library ") && !log.contains("FAIL"), "{log}");
    let log = tarn(&project, &["check"], true);
    assert!(log.contains("Building the contract for the first time."), "{log}");
    let exported = || project.join("out/MycounterDeploy.sol").is_file();
    let log = tarn(&project, &["build", "--no-verify"], true);
    assert!(log.contains("Not proved.") && !log.contains("Verified mycounter") && !exported(), "{log}");
    let log = tarn(&project, &["build"], true);
    assert!(log.contains("Verified mycounter") && log.contains("out/MycounterDeploy.sol") && exported(), "{log}");
    assert!(!log.contains("states ["), "a build asks for names only where a list is wrong: {log}");
    let log = tarn(&project, &["audit"], true);
    assert!(log.contains("fresh Tx replay passed"), "{log}");
    let log = run(&project, "forge", &["test"]);
    assert!(log.contains("[PASS] testIncrement()") && log.contains("[PASS] testLimit()"), "{log}");
    run(&project, "forge", &["clean"]);
    assert!(!project.join("forge-out").exists());
    for file in ["Witness.hex", "Creation.hex", "MycounterDeploy.sol"] {
        assert!(project.join("out").join(file).is_file(), "forge clean removed {file}");
    }
    // A Spec is no part of what was built.
    let spec = project.join("src/Spec.lean");
    fs::write(&spec, "import Statements\n").unwrap();
    let log = tarn(&project, &["test"], true);
    assert!(log.contains("[PASS] testLimit()") && !log.contains("Building mycounter first"), "{log}");
    fs::remove_file(spec).unwrap();
    a_failed_forge_test_names_the_lean_line(&project);
    let log = tarn(&project, &["deploy"], false);
    assert!(log.contains("the constructor of Mycounter takes uint256, and 0 were given"), "{log}");
    let log = tarn(&project, &["deploy", "41"], true);
    assert!(log.contains("Wrote out/Deploy.s.sol") && log.contains("Script ran successfully"), "{log}");
    let log = tarn(tmp.path(), &["init", "mycounter", "--local"], false);
    assert!(log.contains("Tarn.toml already exists"), "{log}");
    // The commands above have built all of the library that a project needs.
    let log = tarn(tmp.path(), &["init", "second", "--local"], true);
    assert!(log.contains("The Tarn library is built already") && !log.contains("minutes"), "{log}");

    // What Lean refuses is not compiled, and the error says what to write.
    let main = project.join("src/Main.lean");
    let counter = fs::read_to_string(&main).unwrap();
    let untyped = counter.replace("old + (1 : U256)", "old * 2");
    assert_ne!(untyped, counter);
    fs::write(&main, untyped).unwrap();
    let log = tarn(&project, &["build"], false);
    assert!(!log.contains("built out/Witness.hex") && !exported(), "{log}");
    assert!(!project.join("src/.lake/exported").exists());
    assert!(log.contains("[E019] src/Main.lean:") && log.contains("Give a literal its type"), "{log}");
}

/// `increment` at the limit, called by a test that does not expect the revert.
fn a_failed_forge_test_names_the_lean_line(project: &Path) {
    let file = project.join("test/Bad.t.sol");
    let test = fs::read_to_string(project.join("test/Mycounter.t.sol")).unwrap();
    let head = test.split_once("contract ").unwrap().0;
    fs::write(&file, format!("{head}contract BadTest {{\n    function testOver() external {{\n        MycounterDeploy.deploy(100).increment();\n    }}\n}}\n")).unwrap();

    let log = tarn(project, &["test", "--", "--match-contract", "BadTest"], false);

    for line in [
        "  testOver() of test/Bad.t.sol:BadTest",
        "    increment() → revert with LimitReached(value=100)",
        "    at increment (src/Main.lean:23:24)",
        "       | Core.req (old < 100) (LimitReached old)",
    ] {
        assert!(log.lines().any(|l| l == line), "{line}\n{log}");
    }
    fs::remove_file(file).unwrap();
}

/// A U256 that a signature narrows: its type for Solidity, the largest that
/// fits and a revert for one more.
#[test]
fn a_narrow_answer_is_tested_and_has_its_type() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let project = tmp.path().join("narrow");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/narrow-answers");
    tarn(tmp.path(), &["init", "narrow", "--local"], true);
    fs::remove_file(project.join("test/Narrow.t.sol")).unwrap();
    fs::copy(fixture.join("Main.lean"), project.join("src/Main.lean")).unwrap();
    fs::copy(fixture.join("Narrow.t.sol"), project.join("test/Narrow.t.sol")).unwrap();

    let log = tarn(&project, &["test"], true);

    assert!(log.contains("2 passed; 0 failed"), "{log}");
    let interface = fs::read_to_string(project.join("out/INarrow.sol")).unwrap();
    for line in ["returns (uint128);", "returns (uint24);", "returns (uint160);", "returns (uint256);"] {
        assert_eq!(interface.matches(line).count(), 1, "{interface}");
    }
}

/// Check each failure against its own source expression. The numeric
/// suffixes in the Solidity fixture predate the current Lean imports.
#[test]
fn each_failed_forge_test_names_its_line() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let project = tmp.path().join("lines");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/forge-lines");
    tarn(tmp.path(), &["init", "lines", "--local"], true);
    fs::copy(fixture.join("Main.lean"), project.join("src/Main.lean")).unwrap();
    fs::copy(fixture.join("Lines.t.sol"), project.join("test/Lines.t.sol")).unwrap();

    let log = tarn(&project, &["test"], false);
    let one = tarn(&project, &["test", "--", "--match-test", "testDiv22"], false);

    let said = |log: &str| -> Vec<String> {
        let failed = log.split_once("The last call of lines that failed").expect(log).1;
        failed.split("\n  test").skip(1).map(str::to_owned).collect()
    };
    let calls = said(&log);
    assert_eq!(calls.len(), fs::read_to_string(fixture.join("Lines.t.sol")).unwrap().matches("function test").count(), "{log}");
    for call in &calls {
        let name = call.split_once("()").unwrap().0;
        let line = match name {
            "Div22" => 20, "Mod23" => 21, "Ratio17" => 16,
            "Low30" => 27, "Low33" => 30, "High35" => 32, "Add36" => 33, "Req37" => 34,
            "LoopDiv45" => 41, "LoopHigh46" => 42, "Bounds48" => 44, "Sub49" => 45,
            "Pay55" => 51, "Relayed62" => 57, "PassedOn" => 60,
            "Receive73" => 67, "Fallback77" => 71,
            "Early82" => 75, "Early84" => 77, "Early87" => 80,
            "Narrow92" => 84, "AnswerSum90" => 108, "Least100" => 91,
            "AnswerX98" | "AnswerY98" => 108, "Bounded109" => 99,
            "AnswerPick112" => 109, "PickItem114" => 103, "AnswerNever117" => 109,
            "FallbackValue" => {
                assert!(call.lines().nth(2).unwrap().contains("fallback() takes no ether, and the call sends 1 wei."), "{call}");
                assert!(!call.contains("likely"), "{call}");
                continue;
            }
            _ => panic!("unclassified failure: {call}"),
        };
        let at = format!("src/Main.lean:{line}:");
        // An early return leaves the order of three alike open.
        let wanted = match name {
            "PassedOn" => format!("at passed (somewhere in {at}4)"),
            // A single guard can combine several consecutive divisors.
            "Div22" | "Mod23" | "Ratio17" if call.contains("one of") => {
                for n in [16, 20, 21] { assert!(call.contains(&format!("src/Main.lean:{n}:")), "{call}"); }
                at
            }
            _ if name.starts_with("Early") => at,
            _ if name.starts_with("Answer") => format!("(signature at {at}"),
            _ => format!("({at}"),
        };
        let first = call.lines().nth(2).unwrap();
        assert!(first.contains(&wanted) || name == "PassedOn" && call.contains(&wanted), "{name}: {wanted}\n{log}");
        assert!(!call.contains("likely"), "{call}");
    }
    assert!(log.contains("    the answer of narrow does not fit uint128 (signature at src/Main.lean:108:286)\n"), "{log}");
    assert!(said(&one).len() == 1 && !one.contains("Building lines first"), "{one}");
}

/// A method with an `if` before its end is laid out in one way with
/// `join_after = 0` and in another without the key. The comment after the key
/// has an equals sign, by which Lean once missed the number that Rust read.
#[test]
fn a_change_of_join_after_asks_for_a_build() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let project = tmp.path().join("joined");
    tarn(tmp.path(), &["init", "joined", "--local"], true);
    let main = project.join("src/Main.lean");
    let counter = fs::read_to_string(&main).unwrap();
    let step = counter.replace("← caller\n", "← caller\n  if sender < 9 then sstore 7 1 else sstore 8 1\n");
    assert_ne!(step, counter);
    fs::write(&main, step).unwrap();
    tarn(&project, &["build", "--no-verify"], true);
    tarn(&project, &["build", "--proof-only"], true);
    let twice = fs::read_to_string(project.join("out/Witness.hex")).unwrap();
    let manifest = fs::read_to_string(project.join("Tarn.toml")).unwrap();

    fs::write(project.join("Tarn.toml"), format!("{manifest}join_after = 0 # threshold = always join\n")).unwrap();
    let refused = tarn(&project, &["build", "--proof-only"], false);
    tarn(&project, &["build", "--no-verify"], true);
    tarn(&project, &["build", "--proof-only"], true);

    let code = || fs::read_to_string(project.join("out/Witness.hex")).unwrap();
    let joined = code();
    // The same from nothing, and then with the option beside the key.
    fs::remove_dir_all(project.join("src/.lake")).unwrap();
    tarn(&project, &["build", "--no-verify"], true);
    let clean = code();
    let text = fs::read_to_string(&main).unwrap();
    fs::write(&main, text.replace("\ncontract ", "\nset_option tarn.joins 256 in\ncontract ")).unwrap();
    tarn(&project, &["build", "--no-verify"], true);

    assert!(refused.contains("another `join_after` than at the last build. Run `tarn build` again."), "{refused}");
    assert_ne!(joined, twice);
    assert_eq!((clean, code()), (joined, twice), "the key from nothing, and the option before it");
}

/// The guide on style: what it calls idiomatic builds and is proved, with the
/// claims of its Spec, and what its table calls refused is refused in the
/// words that the table gives.
#[test]
fn the_style_guide_says_what_tarn_does() {
    // Arrange
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let guide = fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/idiomatic-tarn.md")).unwrap();
    let blocks: Vec<_> = guide.split("\n```").skip(1).step_by(2).filter_map(|b| b.strip_prefix("lean\n")).collect();
    let [before, after, pure, storage, main, spec] = blocks[..] else { panic!("{blocks:#?}") };
    let tmp = tempfile::tempdir().unwrap();
    let project = tmp.path().join("till");
    tarn(tmp.path(), &["init", "till", "--local"], true);
    let source = project.join("src/Main.lean");
    let (rest, table) = main.split_once("\ncontract ").unwrap();
    let upto = |text: &str, start: &str| text.split_once(start).unwrap().0.to_owned();
    let withdraw = "def withdraw";

    // Act and assert: the pieces are those of the whole, and the one before
    // compiles as well.
    for piece in after.split_once("\ncontract ").unwrap().0.split("\n\n").chain(storage.split("\n\n")) {
        assert!(main.contains(piece.trim_end()), "not in the contract:\n{piece}");
    }
    fs::write(&source, format!("{}{}\ncontract {table}", upto(rest, withdraw), before.split_once("\ncontract ").unwrap().0)).unwrap();
    tarn(&project, &["check"], true);

    // Each row of the table, in place of the body of `feeBps`.
    let rows = guide.split_once("### Lean that Tarn refuses\n").unwrap().1;
    let rows: Vec<_> = rows.lines().filter(|l| l.starts_with("| ") && !l.contains("---")).skip(1)
        .map(|l| l.split(" | ").nth(1).unwrap().trim_matches('`')).collect();
    let refused = [
        ("", "let new := Word256.ofNat (old.val + 1)"),
        ("", "let i : Int := (old.val : Int) + 1\n  let new := Word256.ofNat i.toNat"),
        ("def sum : List Nat → Nat\n  | [] => 0\n  | x :: xs => wadd x (sum xs)\n", "let new := Word256.ofNat (sum [old.val, 2])"),
        ("", "let mut new := old\n  while new < 9 do\n    new ← new + (1 : U256)"),
        ("", "for i in [0:3] do\n    if old = 7 then return old\n  let new := old"),
        ("", "let new ← try old + (1 : U256) catch _ => pure 0"),
        ("", "let o : Option U256 := if old = 3 then some 1 else none\n  let new ← match o with\n    | some x => pure x\n    | none => throw []"),
        ("def ping : IO Unit := pure ()\n", "ping\n  let new := old"),
        ("class Rate (α : Type) where\n  rate : U256\nstructure Low\ninstance : Rate Low := ⟨1⟩\n\
          def rateOf (α : Type) [Rate α] : U256 := Rate.rate α\n", "let new ← old + rateOf Low"),
    ];
    assert_eq!(rows.len(), refused.len(), "{rows:?}");
    for (says, (helper, body)) in rows.into_iter().zip(refused) {
        fs::write(&source, format!("{}{helper}def probe : Tx U256 := tarn_do\n  \
            let old ← Till.feeBps.get\n  {body}\n  return new\n\ncontract dispatch [probe \"probe()(uint256)\"]\n", upto(rest, "/-! ### The shell -/"))).unwrap();
        let log = tarn(&project, &["check"], false);
        assert!(log.contains(says), "{says}\n{log}");
    }

    // The contract, its proof and its Spec.
    fs::write(&source, main).unwrap();
    fs::write(project.join("src/Spec.lean"), spec).unwrap();
    let lakefile = project.join("src/lakefile.toml");
    let text = fs::read_to_string(&lakefile).unwrap();
    fs::write(&lakefile, text.replace("\"Creation\"]", "\"Creation\", \"Spec\"]")).unwrap();
    tarn(&project, &["build"], true);
    let log = tarn(&project, &["audit", "--claim", "Spec.deployed_setFee"], true);
    assert!(log.contains("  Tarn.EVM.Runs  Tarn/Machine.lean:") && log.contains("Classical.choice is not used"), "{log}");

    tarn(tmp.path(), &["init", "plain", "--local"], true);
    fs::write(tmp.path().join("plain/Tarn.toml"), "name = 'plain'\n").unwrap();
    fs::write(tmp.path().join("plain/src/Main.lean"), pure).unwrap();
    tarn(&tmp.path().join("plain"), &["check"], true);
}

/// The tutorial of the guide as its reader follows it: each command as it
/// stands there, and each piece of code put where the text says. Of the vault
/// at its end only the first command runs here. `make -C examples/vault check`
/// runs all of them.
#[test]
#[ignore = "takes minutes. `make check-tutorial` runs it"]
fn the_tutorial_works_to_the_letter() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let tmp = tempfile::tempdir().unwrap();
    let guide = fs::read_to_string(root.join("docs/user-guide.md")).unwrap();
    let tutorial = guide.split_once("\n## Tutorial: your first stateful contract\n").unwrap().1;
    let tutorial = tutorial.split_once("\n## ").unwrap().0;
    let blocks: Vec<_> = tutorial.split("\n```").skip(1).step_by(2).map(|b| b.split_once('\n').unwrap()).collect();
    let [("sh", create), ("solidity", _), ("lean", method), ("solidity", test), ("sh", again), ("lean", spec),
        ("toml", roots), ("sh", claim), ("sh", vault)] = blocks[..] else { panic!("{blocks:#?}") };
    let bin = Path::new(env!("CARGO_BIN_EXE_tarn")).parent().unwrap();
    let path = format!("{}:{}", bin.display(), std::env::var("PATH").unwrap());
    let shell = |dir: &Path, commands: &str| {
        let started = std::time::Instant::now();
        let log = run(dir, "env", &[&format!("PATH={path}"), "sh", "-euc", commands]);
        eprintln!("{:.0?} for\n{commands}\n", started.elapsed());
        log
    };
    let edit = |file: &Path, change: &dyn Fn(&str) -> Option<String>| {
        let text = fs::read_to_string(file).unwrap();
        fs::write(file, change(&text).unwrap_or_else(|| panic!("{}\n{text}", file.display()))).unwrap();
    };
    let line = |start: &'static str, new: String| move |text: &str| {
        let old = text.lines().find(|l| l.starts_with(start))?;
        Some(text.replace(old, &new))
    };
    let audited = |log: &str| log.contains("fresh Tx replay passed") && !log.contains("[FAIL");

    // 1. Create and build it.
    let log = shell(tmp.path(), create);
    assert!(audited(&log) && log.contains("2 tests passed, 0 failed"), "{log}");

    // 3. Add a method.
    let project = tmp.path().join("mycounter");
    edit(&project.join("src/Main.lean"), &line("contract", method.to_owned()));
    edit(&project.join("test/Mycounter.t.sol"), &|text| Some(format!("{}\n{test}\n}}\n", text.trim_end().strip_suffix('}')?)));
    let log = shell(&project, again);
    assert!(log.contains("Tested unproved bytes") && log.contains("[PASS] testIncrease()") && !log.contains("[FAIL"), "{log}");

    // 4. Prove something about it.
    fs::write(project.join("src/Spec.lean"), format!("{spec}\n")).unwrap();
    edit(&project.join("src/lakefile.toml"), &line("roots", roots.to_owned()));
    let log = shell(&project, claim);
    assert!(log.contains("Classical.choice is not used"), "{log}");

    // 5. Read a vault. The copy names the library as `init` does.
    let (enter, rest) = vault.split_once("\ntarn check\n").unwrap();
    let makefile = fs::read_to_string(root.join("examples/vault/Makefile")).unwrap();
    let recipe = format!("commands:\n\ttarn check\n\t{}\n", rest.replace('\n', "\n\t"));
    assert!(makefile.contains(&recipe), "{recipe}\n{makefile}");
    let copy = tmp.path().join("examples/vault");
    fs::create_dir_all(copy.join("src")).unwrap();
    for file in ["Tarn.toml", "src/lean-toolchain", "src/lakefile.toml", "src/Main.lean"] {
        fs::copy(root.join("examples/vault").join(file), copy.join(file)).unwrap();
    }
    edit(&copy.join("src/lakefile.toml"), &line("path", format!("path = \"{}\"", root.join("formal").display())));
    let log = shell(tmp.path(), &format!("{enter}\ntarn check"));
    assert!(log.contains("Checked vault"), "{log}");
}

/// Each is a mistake in the Main.lean that `init` wrote, with the code
/// that the hint asks for in its place where that is short.
#[test]
fn mistakes_in_a_first_contract_get_a_hint_that_works() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let project = tmp.path().join("mycounter");
    tarn(tmp.path(), &["init", "mycounter", "--local"], true);
    let main = project.join("src/Main.lean");
    let counter = fs::read_to_string(&main).unwrap();
    let edit = |from: &str, to: &str| {
        assert_eq!(counter.matches(from).count(), 1, "{from}");
        fs::write(&main, counter.replace(from, to)).unwrap();
    };
    let refused = |hint: &str| {
        let log = tarn(&project, &["check"], false);
        assert!(log.contains("[E019] src/Main.lean:") && log.contains(hint), "{hint}\n{log}");
        assert!(!log.contains("LEAN_PATH=") && !log.contains("cannot evaluate code"), "{hint}\n{log}");
        log
    };
    let sum = "  let new ← old + (1 : U256)\n";
    let method = "/-- Adds one and returns";

    // What a first contract writes without being told.
    for line in ["  let new ← old * (2 : U256)\n", "  let half ← old / (2 : U256)\n  let new ← half % (7 : U256)\n",
        "  let new ← (← old * (2 : U256)) + (1 : U256)\n"] {
        edit(sum, line);
        tarn(&project, &["check"], true);
    }
    edit(sum, "  let new ← old * 2\n");
    refused("`let c ← old + (1 : U256)`");

    let owned = |test: &str| edit(sum, &format!("  let owner : Address := 5\n  Core.req ({test}) []\n{sum}"));
    owned("sender = owner");
    refused("`owner = Address.ofWord sender`");
    owned("owner = Address.ofWord sender");
    tarn(&project, &["check"], true);

    // Check local and imported helpers, including explicit inlining.
    let helper = "def next (old : U256) : Tx U256 := tarn_do\n  let new ← old + (1 : U256)\n  return new\n";
    let called = counter.replace(sum, "  let new ← next old\n");
    fs::write(&main, called.replace(method, &format!("{helper}\n{method}"))).unwrap();
    tarn(&project, &["check"], true);
    let head = "import Tarn\n";
    fs::create_dir(project.join("src/Main")).unwrap();
    fs::write(project.join("src/Main/Helpers.lean"), format!("{head}open Tarn Tarn.Tx\n{helper}")).unwrap();
    let imported = called.replace(head, &format!("{head}import Main.Helpers\n"));
    assert_ne!(imported, called);
    fs::write(&main, &imported).unwrap();
    tarn(&project, &["check"], true);
    fs::write(&main, imported.replace("contract dispatch", "tx_inline next\ncontract dispatch")).unwrap();
    tarn(&project, &["check"], true);
    let again = "def again : Nat → U256 → Tx U256\n  | 0, x => pure x\n  | n+1, x => again n x\n";
    fs::write(&main, counter.replace(sum, "  let new ← again 3 old\n").replace(method, &format!("{again}\n{method}"))).unwrap();
    refused("calls itself, and an action cannot. Write it as a loop");

    edit(sum, &format!("  Core.req (old.val % 2 = 0) []\n{sum}"));
    refused("`let r ← x % (2 : U256)` in place of x.val % 2");
    edit(sum, &format!("  let r ← old % (2 : U256)\n  Core.req (r = 0) []\n{sum}"));
    tarn(&project, &["check"], true);

    edit("storage! Counter { value : U256 }", "storage! Counter { value : Nat }");
    refused("Storage fields are Bool, Address, Bytes32, U8 to U256");

    edit("def count : View U256 := Counter.value.get", "def count : View U256 := tarn_do\n  let x ← Counter.value.get\n  Core.req (x.val ≠ 0) []\n  return x");
    refused("is a Query");
    edit("def count : View U256 := Counter.value.get", "def count : Query U256 := tarn_do\n  let x ← Counter.value.get\n  Core.req (x.val ≠ 0) []\n  return x");
    tarn(&project, &["check"], true);

    edit(sum, "  let new ← old + 1\n");
    refused("`let c ← old + (1 : U256)`");
    edit(sum, "  let new := old + (1 : U256)\n");
    refused("`let c ← old + x`, not `let c := old + x`");

    edit(sum, &format!("  if old >= 50 then throw []\n{sum}"));
    tarn(&project, &["check"], true);
    edit(sum, &format!("  if old >= 50 then throw [1]\n{sum}"));
    refused("is `[]` or an error of error!");
    edit(sum, &format!("  Core.req (old < 50) [1]\n{sum}"));
    refused("`if old >= 100 then throw (MyError old)`");
    edit(sum, &format!("  if old >= 50 then throw (LimitReached old)\n  Core.req (old ≠ 7 && sender != 0) []\n  Core.req (old.val < 40) []\n{sum}"));
    tarn(&project, &["check"], true);
    edit("indexed who : Address) (value", "indexed value : Address) (value");
    refused("Give each its own");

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

    // One in a proof that nothing here uses does not stop a check.
    edit(method, &format!("theorem todo : 1 = 1 := sorry\n\n{method}"));
    for _ in 0..2 {
        let log = tarn(&project, &["check"], true);
        assert_eq!(log.matches("warning: declaration uses `sorry` at Main.lean:").count(), 1, "{log}");
    }
    fs::write(&main, &counter).unwrap();
    let log = tarn(&project, &["check"], true);
    assert!(!log.contains("sorry"), "{log}");

    // Ten thousand allocations are too few for the equations of this entry.
    edit("contract dispatch", "set_option tarn.kernelHeartbeats 10\ncontract dispatch");
    refused("set_option tarn.kernelHeartbeats 2000000");
}

#[test]
fn a_proof_of_another_source_is_refused() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let project = tmp.path().join("mycounter");
    tarn(tmp.path(), &["init", "mycounter", "--local"], true);
    let log = tarn(&project, &["build", "--no-verify"], true);
    assert!(!log.contains("states"), "{log}");

    let main = project.join("src/Main.lean");
    let counter = fs::read_to_string(&main).unwrap();
    let edited = counter.replace("(1 : U256)", "(2 : U256)");
    assert_ne!(edited, counter);
    fs::write(&main, edited).unwrap();
    let log = tarn(&project, &["build", "--proof-only"], false);
    assert!(log.contains("[E016] src/Witness.lean:") && log.contains("Run tarn build."), "{log}");
    assert!(log.contains("upper tidied.nodes witness = true") && !log.contains("sorryAx"), "{log}");

    // A list of names is allowed, and one with another number is refused.
    let statements = project.join("src/Statements.lean");
    let unnamed = fs::read_to_string(&statements).unwrap();
    let named = |names: &str| fs::write(&statements, unnamed.replace("cuts states\n", &format!("cuts states [{names}]\n"))).unwrap();
    named("one");
    let log = tarn(&project, &["build", "--no-verify"], true);
    // Below the traces of both builds, where it is seen.
    let said = log.find("\nThe code has 2 blocks to name, and src/Statements.lean names 1 after `states`.");
    assert!(said.is_some() && said > log.rfind(" built out/Creation.hex"), "{log}");
    let log = tarn(&project, &["build", "--proof-only"], false);
    assert!(log.contains("[E019] src/Witness.lean:") && log.contains("has 2 blocks to name and 1 names"), "{log}");
    named("one, two");
    tarn(&project, &["build", "--proof-only"], true);
}

/// The last search of a build has the price of the project's fork, and so far
/// it finds nothing that Osaka's price did not.
#[test]
fn the_price_of_a_byte_under_either_fork_gives_one_code() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let (from, project) = (root.join("tests/erc20"), tmp.path().join("erc20"));
    fs::create_dir_all(project.join("src")).unwrap();
    for file in ["src/lean-toolchain", "src/Main.lean"] {
        fs::copy(from.join(file), project.join(file)).unwrap();
    }
    let lakefile = fs::read_to_string(from.join("src/lakefile.toml")).unwrap();
    let library = format!("path = \"{}\"", root.join("formal").display());
    assert!(lakefile.contains("path = \"../../../formal\""), "{lakefile}");
    fs::write(project.join("src/lakefile.toml"), lakefile.replace("path = \"../../../formal\"", &library)).unwrap();
    let manifest = fs::read_to_string(from.join("Tarn.toml")).unwrap();

    let [osaka, glamsterdam] = ["osaka", "glamsterdam"].map(|fork| {
        fs::write(project.join("Tarn.toml"), format!("fork = \"{fork}\"\n{manifest}")).unwrap();
        tarn(&project, &["build", "--no-verify"], true);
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
    let formal = project.join("src");
    tarn(tmp.path(), &["init", "mycounter", "--local"], true);
    let library = tmp.path().join("library");
    let rev = library_repository(&library);
    let lakefile = fs::read_to_string(formal.join("lakefile.toml")).unwrap();
    let path = lakefile.lines().find(|l| l.starts_with("path = ")).unwrap();
    let url = "https://github.com/sm-stack/tarn";
    let git = format!("git = \"{url}\"\nrev = \"{rev}\"\nsubDir = \"formal\"");
    // No other URL is allowed. git reads this one from the copy.
    let offline = |program: &str, dir: &Path, args: &[&str]| {
        let out = Command::new(program).current_dir(dir).args(args)
            .env("GIT_CONFIG_COUNT", "1").env("GIT_CONFIG_VALUE_0", url)
            .env("GIT_CONFIG_KEY_0", format!("url.file://{}.insteadOf", library.display()))
            .env("TARN_STORE", tmp.path().join("store"))
            .output().unwrap();
        (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    };
    let passes = |program: &str, dir: &Path, args: &[&str]| {
        let (ok, log) = offline(program, dir, args);
        assert!(ok, "{program} {args:?}\n{log}");
    };
    fs::write(formal.join("lakefile.toml"), lakefile.replace(path, &git)).unwrap();
    passes("lake", &formal, &["update"]);

    // Copies of the objects built here save the minutes of building them
    // again: `--no-build` fails if one does not fit the sources of the clone.
    // They are no links, since an audit refuses objects outside the clone.
    let clone = formal.join(".lake/packages/tarn/formal");
    let built = Path::new(env!("CARGO_MANIFEST_DIR")).join("formal/.lake/build");
    for dir in ["lib/lean", "ir"] {
        let from = built.join(dir);
        let to = clone.join(".lake/build").join(dir);
        copy_tree(&from.join("Tarn"), &to.join("Tarn"));
        // The unified import root lives alongside the Tarn directory.
        for entry in fs::read_dir(from).unwrap() {
            let file = entry.unwrap();
            if file.file_name().to_string_lossy().starts_with("Tarn.") && file.path().is_file() {
                fs::copy(file.path(), to.join(file.file_name())).unwrap();
            }
        }
    }
    passes("lake", &formal, &["build", "--no-build", "+Tarn", "+Tarn.Tx.Segments", "+Tarn.Tx.Constructor", "+Tarn.Tx.Generate"]);
    let tarn = env!("CARGO_BIN_EXE_tarn");
    passes(tarn, &project, &["build", "--proof-only"]);

    let pinned = clone.join("Tarn/Tx/Run.lean");
    let text = fs::read_to_string(&pinned).unwrap();
    fs::write(&pinned, text + "\n-- edited\n").unwrap();
    let (ok, log) = offline(tarn, &project, &["build", "--proof-only"]);
    assert!(!ok && log.contains("core hash mismatch for") && log.contains("Run"), "{log}");

    // An audit does not take the clone as it is, down to a file of no pin.
    let refused = |expected: &str| {
        let (ok, log) = offline(tarn, &project, &["audit"]);
        assert!(!ok && log.contains(expected), "{log}");
    };
    refused("formal/Tarn/Tx/Run.lean differs");
    run(&clone, "git", &["checkout", "-q", "--", "."]);
    fs::write(clone.join("Tarn/Tx/Added.lean"), "").unwrap();
    refused("formal/Tarn/Tx/Added.lean differs");
    fs::remove_file(clone.join("Tarn/Tx/Added.lean")).unwrap();
    assert!(clone.join(".lake/build").exists());

    // A commit that the repository has, and its main has not.
    let identity = ["-c", "user.name=test", "-c", "user.email=test@example.org", "-c", "commit.gpgsign=false"];
    run(&library, "git", &["checkout", "-q", "--detach"]);
    run(&library, "git", &[&identity[..], &["commit", "-q", "--no-verify", "--allow-empty", "-m", "Fork"]].concat());
    let fork = run(&library, "git", &["rev-parse", "HEAD"]).trim().to_owned();
    fs::remove_dir_all(formal.join(".lake/packages")).unwrap();
    for file in ["lakefile.toml", "lake-manifest.json"] {
        let text = fs::read_to_string(formal.join(file)).unwrap();
        fs::write(formal.join(file), text.replace(&rev, &fork)).unwrap();
    }
    refused(&format!("{fork} is not in the history of main or of a release"));
    assert!(!formal.join(".lake/packages").exists());
}

#[test]
fn a_test_export_is_refused_by_deploy() {
    let _guard = super::lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    tarn(tmp.path(), &["init", "counter", "--local"], true);
    let project = tmp.path().join("counter");
    let files = ["ICounter.sol", "CounterDeploy.sol"].map(|f| project.join("out").join(f));
    let marked = |p: &std::path::PathBuf| fs::read_to_string(p).unwrap().starts_with("// UNPROVED: written by tarn test.");
    let stamp = project.join("src/.lake/exported");

    let log = tarn(&project, &["test"], true);
    assert!(log.contains("Tested unproved bytes of the full search") && !log.contains("Verified counter"), "{log}");
    assert!(!stamp.exists() && project.join("src/.lake/tested").exists());
    assert!(files.iter().all(marked));
    assert!(tarn(&project, &["deploy", "41"], false).contains("Run 'tarn build'"));
    let graph = project.join("out/Witness.graph");
    fs::remove_file(&graph).unwrap();
    let again = tarn(&project, &["test"], true);
    assert!(!graph.exists() && !again.contains("Building counter first"), "{again}");

    let log = tarn(&project, &["test", "--verified"], true);
    assert!(log.contains("Verified counter") && stamp.is_file(), "{log}");
    assert!(!files.iter().any(marked));
    assert!(tarn(&project, &["test"], true).contains("Testing the proved build"));
    assert!(tarn(&project, &["deploy", "41"], true).contains("Script ran successfully"));
}

#[test]
fn manifest_calls_get_a_fresh_abi_without_forge() {
    let _guard = super::lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    // Keep the manifest's two successful calls and bounds revert. The
    // current table reader needs bounded words on every loop edge.
    super::fixture::package(root, "ForwardArray", "contract", r#"import Tarn
open Tarn.Tx Tarn.Surface

def lane (index : U256) : Tx U256 := tarn_do
  let mut a : Array U256 := Array.replicate 4 0
  a ← Checked.set a 2 42
  a ← Checked.set a 3 3
  Checked.get a index.val

contract [lane]
"#);
    let cases = include_str!("../../tests/array/forward/Tarn.toml")
        .replacen("fn =", "call =", 1);
    fs::write(root.join("Tarn.toml"), cases).unwrap();

    for cold in [true, false] {
        let log = tarn(root, &["test"], true);
        assert_eq!(log.contains("Building ForwardArray first"), cold, "{log}");
        for case in ["replaced middle lane", "ordinary lane", "out of bounds"] {
            assert!(log.contains(&format!("{case}: passed")), "{log}");
        }
    }
    assert!(root.join("out/ForwardArray.abi.json").is_file());
    assert!(!root.join("out/ForwardArrayDeploy.sol").exists());
    assert!(!root.join("src/.lake/exported").exists());
}
