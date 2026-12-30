//! Which tests of one word against another bound the count of a loop that writes
//! a list. Each source is built with no proof: tests/counts has some of them
//! with theirs.
use super::{lake_guard, tarn};
use std::{fs, path::Path};

const NO_BOUND: &str = "a loop that writes a list ends at a count the path knows nothing of";

/// A project whose one method has `body`, where `supplied` is below 2^32 and
/// nothing is known of `total` and of `c`.
fn method(project: &Path, body: &str) {
    let source = format!(
        "import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

@[external \"m(uint256,uint256,uint256)(bytes32)\"]
def m (a b c : U256) : Tx (List Nat) := tarn_do
  let supplied := wand a.val 0xffffffff
  let total := b.val
{body}
tx_dispatch dispatch [m]
"
    );
    fs::write(project.join("formal/Main.lean"), source).unwrap();
}

/// The guards, one a line, and a list with `count` elements.
fn list(guards: &[&str], count: &str) -> String {
    let guards: String = guards.iter().map(|g| format!("  Core.req (decide ({g})) []\n")).collect();
    format!(
        "{guards}  let mut out : List Nat := []
  for i in [0:{count}] do
    out := out ++ [i]
  return [← hashBytes (wordsBytes out)]
"
    )
}

/// The list in the turns of two other loops, after `guard`.
fn enclosed(guard: &str) -> String {
    format!(
        "{guard}  let mut sum : U256 := 0
  for u in [0:3] do
    for j in [0:wand c.val 255] do
      let mut out : List Nat := []
      for i in [0:total] do
        out := out ++ [wadd i j]
      let h ← hashBytes (wordsBytes out)
      sum := Word256.ofNat (wadd sum.val (wadd u h))
  return [sum.val]
"
    )
}

fn project(tmp: &Path) -> std::path::PathBuf {
    tarn(tmp, &["init", "--tx", "small", "--local"], true);
    let project = tmp.join("small");
    fs::remove_file(project.join("formal/Statements.lean")).unwrap();
    fs::write(project.join("Tarn.toml"), "kind = \"tx\"\nname = \"small\"\nentry = \"dispatch\"\n").unwrap();
    project
}

#[test]
#[ignore = "requires Lake"]
fn a_test_against_a_bounded_word_bounds_the_count() {
    // Arrange
    let _guard = lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    let project = project(tmp.path());
    // Sums that do not wrap: each test compares `total` with a word made from it.
    let sums: Vec<_> = (0..10).map(|i| format!("total ≤ wadd total (wshr {i} c.val)")).collect();
    let mut guards: Vec<&str> = sums.iter().map(|g| g.as_str()).collect();
    guards.push("supplied ≥ total");

    for body in [
        list(&guards, "total"),
        list(&["supplied ≥ total"], "wand total 0xffffffff"),
        list(&["supplied ≥ total"], "total"),
        list(&["total < supplied"], "total"),
        list(&["supplied ≥ total"], "wdiv (wadd total 2) 3"),
        list(&["total ≤ c.val", "c.val < supplied"], "total"),
        list(&["c.val < supplied", "total ≤ c.val"], "total"),
        enclosed("  Core.req (decide (total ≤ supplied)) []\n"),
    ] {
        method(&project, &body);

        // Act and assert
        tarn(&project, &["build", "--no-verify"], true);
    }
}

#[test]
#[ignore = "requires Lake"]
fn a_count_that_no_test_bounds_is_named() {
    // Arrange
    let _guard = lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    let project = project(tmp.path());

    for (what, body) in [
        ("no test", list(&[], "total")),
        ("the other way around", list(&["supplied ≤ total"], "total")),
        ("a word with no bound", list(&["total ≤ c.val"], "total")),
        ("a circle", list(&["total ≤ c.val", "c.val ≤ total"], "total")),
        ("other loops around it", enclosed("")),
    ] {
        method(&project, &body);

        // Act
        let log = tarn(&project, &["build", "--no-verify"], false);

        // Assert
        assert!(log.contains(NO_BOUND), "{what}: {log}");
    }
}
