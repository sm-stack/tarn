//! What a Tx build does when the optimizer or the checker fails halfway.
//! `TxExport.lean` takes the optimizer's command as an argument, so a script
//! stands for it here. The script runs the real one, but for the one call that
//! a case names.
use super::{lake, lake_guard, tarn};
use std::{fs, os::unix::fs::PermissionsExt, path::Path};

/// Stand in for Lake and select the native exporter with a large Main.
fn fake_exporter(script: &str) -> (tempfile::TempDir, std::process::Command) {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let src = root.join("src");
    fs::create_dir_all(src.join(".lake/build/lib/lean")).unwrap();
    fs::File::create(src.join(".lake/build/lib/lean/Main.olean")).unwrap().set_len(16 << 20).unwrap();
    fs::write(root.join("Tarn.toml"), "name = 'sample'\nentry = 'dispatch'\n").unwrap();
    fs::write(src.join("lakefile.toml"), "name = 'sample'\n").unwrap();
    fs::write(src.join("lean-toolchain"), include_str!("../../formal/lean-toolchain")).unwrap();
    let lake = root.join("lake");
    fs::write(&lake, script).unwrap();
    fs::set_permissions(lake, fs::Permissions::from_mode(0o755)).unwrap();
    let paths = std::env::var_os("PATH").unwrap();
    let path = std::env::join_paths([root.to_owned()].into_iter().chain(std::env::split_paths(&paths))).unwrap();
    let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_tarn"));
    command.current_dir(root).env("PATH", path);
    (tmp, command)
}

#[test]
fn refused_scout_split_retries_the_monolith_once() {
    // Force an overestimate. A failed router leaves bytes that the
    // unscouted export must replace before installing a witness.
    let run = |mode: &str, failure: &str, success: bool| {
        let (tmp, mut command) = fake_exporter(r#"#!/bin/sh
case "$*" in
  *Entry.lean) echo 'Tarn entry table' ;;
  *'build +Main'*|*'build TxExport'|*'build +Tarn.Tx.Splitting'*) ;;
  *'env .lake/build/bin/TxExport '*)
    : > ../out/Embedded.hex
    echo graph > ../out/Witness.graph
    : > ../out/Witness.lean
    case "$*" in
      *'--small 1'*)
        echo "size ${TARN_FULL_SEARCH:-0}" >> ../exports
        echo 000000000000000000 > ../out/Witness.hex
        echo 'size layout'
        echo 'blocks 1' ;;
      *'--scout '*)
        echo scout >> ../exports
        if test "$MODE" = region; then
          echo 000000000000000000000000 > ../out/Witness.hex
          echo '  [region] not kept: scout 12 B over 10 B'
        else
          echo '12 10 12' > ../out/Witness.scout
          echo '  [split] scout 12 B over 10 B'
        fi ;;
      *)
        test "$TARN_FULL_SEARCH" = 1 && test ! -e ../out/Witness.scout || exit 2
        test "$MODE" = size || test ! -e ../out/Witness.hex || exit 2
        echo full >> ../exports
        if test "$MODE" = over; then echo 000000000000000000000000; else echo 00; fi > ../out/Witness.hex
        echo recovered
        echo 'blocks 1' ;;
    esac ;;
  *'--run .lake/TxSplit.lean '*)
    echo "split ${TARN_FULL_SEARCH:-0}" >> ../exports
    echo ff > ../out/Witness.hex
    echo "uncaught exception: $FAILURE" >&2
    exit 1 ;;
  *) echo "unexpected Lake command $*" >&2; exit 2 ;;
esac
"#);
        command.env_remove("TARN_FULL_SEARCH").env("TARN_SPLIT_LIMIT", "8").env("MODE", mode).env("FAILURE", failure)
            .args(["build", "--no-verify"]);
        if mode == "size" { command.args(["--opt", "size"]); }
        let output = command.output().unwrap();
        let log = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), success, "{mode}: {log}");
        let bytes = tmp.path().join("out/Witness.hex");
        if success {
            assert_eq!(fs::read_to_string(bytes).unwrap().trim(), "00");
            let trace = fs::read_to_string(tmp.path().join("out/Witness.trace")).unwrap();
            assert!(trace.ends_with("recovered\nblocks 1\n") && !trace.contains("scout"), "{trace}");
            assert!(!tmp.path().join("out/facets.json").exists());
        } else {
            assert!(!bytes.exists() && log.contains(failure), "{log}");
        }
        fs::read_to_string(tmp.path().join("exports")).unwrap()
    };

    // Both early exits get a second chance. A real failure gets none.
    assert_eq!(run("witness", "tarn: the router has 12 B with no method left to move, and a code may have 8", true), "scout\nsplit 0\nfull\n");
    assert_eq!(run("region", "a facet of one method has 15 B, and a code may have 8", true), "scout\nsplit 0\nfull\n");
    // Size misses by one byte both times. Gas only fits after the refused split.
    assert_eq!(run("size", "no router within the limit", true), "size 0\nscout\nsplit 0\nsize 1\nfull\n");
    assert_eq!(run("over", "no router within the limit", false), "scout\nsplit 0\nfull\nsplit 1\n");
    for why in ["the optimizer exited with 2, asked for Witness", "the optimizer exited with 101, asked for Facet0",
            "the optimizer exited with 137, asked for Witness", "cannot open Witness.price"] {
        assert_eq!(run("witness", why, false), "scout\nsplit 0\n");
    }
}

#[test]
fn bounded_turns_only_retry_a_layout_refusal() {
    // Stand in for Lake so the failure occurs only on the second export.
    let run = |failure: &str, strict: bool, success: bool| {
        let (tmp, mut command) = fake_exporter(r#"#!/bin/sh
case "$*" in
  *Entry.lean) echo 'Tarn entry table' ;;
  *'build +Main'*) echo '[turns] linked dispatch' ;;
  *'build TxExport')
    if test -s .lake/turns && test "$FAILURE" = build; then
      echo trial >> ../exports
      echo 'native build failed' >&2
      exit 1
    fi ;;
  *'env .lake/build/bin/TxExport '*)
    if test -s .lake/turns; then
      echo trial >> ../exports
      case "$FAILURE" in
        missing) rm ../out/Witness.hex; exit 0 ;;
        exporter) echo 'native exporter failed' >&2; exit 1 ;;
        signal) kill -9 $$ ;;
        *) echo "uncaught exception: the optimizer exited with $FAILURE" >&2; exit 1 ;;
      esac
    fi
    echo original >> ../exports
    echo 'effect Head loop' > ../out/Witness.graph
    : > ../out/Witness.lean
    : > ../out/Embedded.hex
    echo 00 > ../out/Witness.hex
    echo layout
    echo 'blocks 1' ;;
  *) echo "unexpected Lake command $*" >&2; exit 2 ;;
esac
"#);
        let root = tmp.path();
        let out = command.env("FAILURE", failure).env("TARN_STRICT_TRIALS", if strict { "1" } else { "0" })
            .args(["build", "--no-verify"]).output().unwrap();
        let log = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.success(), success, "{failure}: {log}");
        let exports = fs::read_to_string(root.join("exports")).expect(&log);
        assert_eq!(exports, if success { "original\ntrial\noriginal\n" } else { "original\ntrial\n" }, "{log}");
        log.into_owned()
    };
    run("1", false, true);
    assert!(run("1", true, false).contains("optimizer exited with 1"));
    for code in ["2", "101", "130", "137", "143", "1, asked for the order of the methods"] {
        assert!(run(code, false, false).contains(&format!("optimizer exited with {code}")));
    }
    assert!(run("missing", false, false).contains("cannot read runtime"));
    assert!(run("build", false, false).contains("native build failed"));
    assert!(run("exporter", false, false).contains("native exporter failed"));
    assert!(run("signal", false, false).contains("was ended by signal"));
}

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
const MAIN: &str = r#"import Tarn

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

def sync (id : U256) : Tx Unit := tarn_do
  touch id

def save (id : U256) : Tx Unit := tarn_do
  touch id
  Book.total.set id

def take (id : U256) : Tx U256 := tarn_do
  touch id
  return id

def total : Tx U256 := tarn_do
  let all ← Book.total.get
  return all

contract dispatch [sync "sync(uint256)", save "save(uint256)", take "take(uint256)(uint256)", total "total()(uint256)"]
"#;

const MANIFEST: &str = r#"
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
    tarn(tmp, &["init", "small", "--local"], true);
    let project = tmp.join("small");
    fs::write(project.join("src/Main.lean"), MAIN).unwrap();
    fs::remove_file(project.join("src/Statements.lean")).unwrap();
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
    let out = lake(&project.join("src"))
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
    let script = project.join("src/.lake/TxExport.lean");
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
