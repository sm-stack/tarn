//! What a Tx build does when the optimizer or the checker fails halfway.
//! `TxExport.lean` takes the optimizer's command as an argument, so a script
//! stands for it here. The script runs the real one, but for the one call that
//! a case names.
use super::{lake, lake_guard, tarn};
use std::{fs, os::unix::fs::PermissionsExt, path::Path};

/// `FAILS` runs before the call `AT`, and `SPOILS` after it. The calls are
/// `order`, `lean1`, `lean2` and so on, and `region`.
const OPTIMIZER: &str = r#"#!/bin/sh
case "$*" in
  __ask*) at=order ;;
  *--region*) at=region ;;
  *) echo >> "$CALLS"; at=lean$(($(wc -l < "$CALLS"))) ;;
esac
if [ "$at" = "$AT" ]; then
  eval "$FAILS"
  "$TARN" "$@" || exit
  eval "$SPOILS"
  exit 0
fi
if [ "$at" = region ] && [ -n "$NO_REGION" ]; then exit 1; fi
exec "$TARN" "$@"
"#;

/// Three methods that begin alike, which makes a region, and one that the
/// weight puts first in the dispatch.
const MAIN: &str = r#"import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

storage! Book {
  stamp : Mapping U256 U256,
  by_ : Mapping U256 Address,
  total : U256
}

def touch (id : U256) : Tx Unit := tarn_do
  let who ← caller
  let stamp ← Book.stamp.get id
  if stamp ≠ id then
    let time ← id - stamp
    Book.stamp.set id time
    Book.by_.set id (Address.ofWord who)

@[external "sync(uint256)"]
def sync (id : U256) : Tx Unit := tarn_do
  touch id

@[external "save(uint256)"]
def save (id : U256) : Tx Unit := tarn_do
  touch id
  Book.total.set id

@[external "take(uint256)(uint256)"]
def take (id : U256) : Tx U256 := tarn_do
  touch id
  return id

@[external "total()(uint256)"]
def total : Tx U256 := tarn_do
  let all ← Book.total.get
  return all

tx_dispatch dispatch [sync, save, take, total]
"#;

const MANIFEST: &str = r#"
kind = "tx"
name = "small"
entry = "dispatch"
opt = "size"

[weights]
total = 20
"#;

/// The selector of `total` with its weight.
const WEIGHT: &str = "0x2ddbd13a=20";

/// The project, built once so that the script and the objects are there.
fn built(tmp: &Path) -> std::path::PathBuf {
    tarn(tmp, &["init", "--tx", "small", "--local"], true);
    let project = tmp.join("small");
    fs::write(project.join("formal/Main.lean"), MAIN).unwrap();
    fs::remove_file(project.join("formal/Statements.lean")).unwrap();
    fs::write(project.join("Tarn.toml"), MANIFEST).unwrap();
    let log = tarn(&project, &["build", "--no-verify", "--strict-trials"], true);
    assert!(log.contains("[dispatch] 4 methods by weight") && log.contains("[region] kept"), "{log}");
    let script = project.join("optimizer");
    fs::write(&script, OPTIMIZER).unwrap();
    fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).unwrap();
    project
}

/// Whether the export of `project` ends well with these variables, and all
/// that it says.
fn export(project: &Path, goal: &[&str], vars: &[(&str, &str)]) -> (bool, String) {
    let calls = project.join("calls");
    fs::write(&calls, "").unwrap();
    let out = lake(&project.join("formal"))
        .args(["env", "lean", "--run", ".lake/TxExport.lean"])
        .arg(project.join("optimizer"))
        .args(["lean", "../out/Witness.graph", "../out", "Witness", "--runs", "200", "--byte-gas", "1530"])
        .args(goal)
        .args(["--weight", WEIGHT])
        .env_remove("TARN_STRICT_TRIALS")
        .env("TARN", env!("CARGO_BIN_EXE_tarn"))
        .env("CALLS", &calls)
        .envs(vars.iter().copied())
        .output()
        .unwrap();
    let said = [&out.stdout, &out.stderr].map(|text| String::from_utf8_lossy(text)).concat();
    (out.status.success(), said)
}

#[test]
#[ignore = "requires Lake"]
fn only_a_refusal_of_the_optimizer_gives_way_to_another_code() {
    // Arrange
    let _guard = lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    let project = built(tmp.path());
    let small = |at, fails| export(&project, &["--small", "1"], &[("AT", at), ("FAILS", fails)]);

    // Act and assert: exit code 1 is a layout less.
    for (at, line) in [
        ("lean1", "[dispatch] in the order of the source, the other one was not followed: the optimizer exited with 1\n"),
        ("region", "[region] not used: the optimizer exited with 1\n"),
    ] {
        let (ends, said) = small(at, "exit 1");
        assert!(ends && said.contains(line), "{at}: {said}");
    }
    // A bug is one too where a build without some bodies would be next.
    let (ends, said) = small("region", "echo 1 > ../out/Shared.unified; exit 101");
    assert!(!ends && said.contains("uncaught exception: the optimizer exited with 101") && !said.contains("[region] again"), "{said}");
    // Any other is a bug, a crash or a process that was stopped.
    for (at, fails, code) in [
        ("order", "exit 101", 101),
        ("order", "exit 1", 1),
        ("lean1", "exit 101", 101),
        ("region", "exit 2", 2),
        ("region", "kill -9 $$", 137),
        ("region", "kill -6 $$", 134),
    ] {
        let (ends, said) = small(at, fails);
        assert!(!ends && said.contains(&format!("uncaught exception: the optimizer exited with {code}")), "{at}, {fails}: {said}");
    }
    // An order that nobody can read is none that was refused.
    let (ends, said) = small("order", "echo nonsense; exit 0");
    assert!(!ends && said.contains("uncaught exception: ") && said.contains("nonsense"), "{said}");
}

#[test]
#[ignore = "requires Lake"]
fn a_code_that_the_checker_does_not_follow_gives_way_unless_the_build_is_strict() {
    // Arrange: a witness that says nothing.
    let _guard = lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    let project = built(tmp.path());
    let spoiled = "echo nonsense > ../out/Witness.ir";

    for (what, goal, vars, line) in [
        ("the region", "1", [("AT", "region"), ("SPOILS", "echo nonsense > ../out/Shared.ir"), ("NO_REGION", "")], "[region] not used: "),
        ("the region", "1", [("AT", "region"), ("SPOILS", "echo nonsense > ../out/Shared.ir; echo 1 > ../out/Shared.unified"), ("NO_REGION", "")], "[region] again without bodies "),
        ("the shared code", "1", [("AT", "lean1"), ("SPOILS", spoiled), ("NO_REGION", "1")], "[outline] not used, this is the build for gas. "),
        ("the order of the methods", "0", [("AT", "lean1"), ("SPOILS", spoiled), ("NO_REGION", "")], "[dispatch] in the order of the source, the other one was not followed: "),
    ] {
        // Act
        let (ends, said) = export(&project, &["--small", goal], &vars);
        let (strictly, why) = export(&project, &["--small", goal], &[&vars[..], &[("TARN_STRICT_TRIALS", "1")]].concat());

        // Assert
        assert!(ends && said.contains(line), "{what}: {said}");
        assert!(!strictly && why.contains(&format!("uncaught exception: the checker did not follow {what}")), "{what}: {why}");
    }
}

#[test]
#[ignore = "requires Lake"]
fn a_region_that_was_not_looked_for_to_the_end_leaves_the_code_to_the_full_search() {
    // Arrange: a limit that every layout is far over, and a search for a region
    // that ends with an error.
    let _guard = lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    let project = built(tmp.path());
    let script = project.join("formal/.lake/TxExport.lean");
    let found = fs::read_to_string(&script).unwrap();
    let find = "pure (Tarn.Tx.DAG.Sharing.find start.entry start.graph.nodes.toArray under)";
    assert_eq!(found.matches(find).count(), 1);
    let with = |find_with: &str| {
        fs::write(&script, found.replace(find, find_with)).unwrap();
        for file in ["Witness.hex", "Witness.scout"] { let _ = fs::remove_file(project.join("out").join(file)); }
        let (ends, said) = export(&project, &["--small", "1", "--scout", "1"], &[("AT", "")]);
        assert!(ends, "{said}");
        (said, ["Witness.hex", "Witness.scout"].map(|file| project.join("out").join(file).exists()))
    };

    // Act
    let (split, left) = with(find);
    let (whole, made) = with("pure (.error \"no order\")");

    // Assert
    assert!(split.contains("\n  [split] scout ") && left == [false, true], "{left:?}: {split}");
    assert!(whole.contains("searched in full: no order\n") && !whole.contains("[split] scout "), "{whole}");
    assert!(whole.contains("\nblocks ") && made == [true, false], "{made:?}: {whole}");
}
