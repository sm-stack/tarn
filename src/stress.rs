//! Cross control flow, heap lifetimes and shared selectors under both layout objectives.
use std::{env, fs, path::Path, process::Command};

fn contract(seed: u64) -> String {
    let branch = [
        "y := if x < i then wadd y 1 else wmul y 3",
        "if x == i then throw StressFailure else y := wadd y i",
        "if y == i then a ← Checked.set a i left else a ← Checked.set a i (Word256.ofNat y)",
    ][seed as usize % 3];
    let body = [
        "y := wadd y i",
        "if i == x then break\n    y := wadd y i",
        "Core.req (decide (y ≠ i)) StressFailure\n    y := wadd y i",
        "for j in [0:2] do\n      y := wadd y (wadd j i)",
    ][seed as usize % 4];
    // The native break edge supports a conditional store with a scalar
    // alternative. Two competing writes followed by another use of the
    // joined array require a schedule the backend does not support.
    let branch = if seed % 12 == 5 {
        "if y == i then a ← Checked.set a i left else y := wadd y x".to_owned()
    } else {
        format!("{branch}\n    a ← Checked.set a 8 (Word256.ofNat (wadd y (← Checked.get a i).val))")
    };
    let n = 2 + seed % 3;
    let k = seed.wrapping_mul(17) % 127 + 1;
    format!(
        r#"import Tarn
open Tarn hiding dispatch
open Tarn.Surface Tarn.Tx

error! StressFailure

def makeTable (x : Nat) : Tx (Array U256) := do
  let mut a : Array U256 := #[]
  for i in [0:4] do
    a := a.push (Word256.ofNat (wadd x (wmul {k} i)))
  return a

def stress (left right : U256) : Tx (List Nat) := do
  let x := left.val
  let z := right.val
  let first ← makeTable x
  let second ← makeTable z
  let mut a : Array U256 := #[]
  for _ in [0:9] do a := a.push 0
  let mut y := (← Checked.get first 1).val
  for i in [0:{n}] do
    {body}
    {branch}
  let p1 ← Checked.get first 2
  let p2 ← Checked.get second 1
  let q1 ← Checked.get a 8
  let q2 ← Checked.get first 0
  let p := if x < z then p1.val else p2.val
  let q := if x < z then q1.val else q2.val
  returnBytes (wordsBytes [p, q, y, (← Checked.get a 0).val, (← Checked.get second 3).val])

contract dispatch [stress "stress(uint256,uint256)(uint256,uint256,uint256,uint256,uint256)"]
"#
    )
}

#[path = "project/fixture.rs"]
mod fixture;

fn build(dir: &Path, goal: &str) -> Vec<u8> {
    let args = ["build", "--strict-trials", "--opt", goal];
    let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir).args(args).output().unwrap();
    let log = String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned();
    assert!(out.status.success() && log.contains("Verified stress"), "{args:?}\n{log}");
    evmrun::from_hex(fs::read_to_string(dir.join("out/Witness.hex")).unwrap().trim())
}

fn check(seed: u64) {
    let tmp = tempfile::tempdir().unwrap();
    eprintln!("Reproduce with make stress SEEDS={seed}");
    fixture::package(tmp.path(), "stress", "dispatch", &contract(seed));
    let gas = build(tmp.path(), "gas");
    let size = build(tmp.path(), "size");
    for x in [0u64, 1, 2, 3, 5, 11, u64::MAX] {
        for z in [0u64, 1, 7, u64::MAX] {
            let mut data = evmrun::keccak(b"stress(uint256,uint256)")[..4].to_vec();
            for word in [x, z] {
                data.extend([0; 24]);
                data.extend(word.to_be_bytes());
            }
            let call = |code: &[u8]| {
                let out = evmrun::World::new(code).call(&data);
                assert!(out.error.is_none() || out.reverted, "{seed} {x} {z} {:?}", out.error);
                (out.reverted, out.output)
            };
            assert_eq!(call(&gas), call(&size), "{seed} {x} {z}");
        }
    }
}

#[test]
#[ignore = "requires the pinned Lean toolchain"]
fn combinations() {
    let seeds = env::var("TARN_STRESS_SEEDS").unwrap_or_default();
    let seeds = if seeds.is_empty() {
        "0,1,2,3,5,10"
    } else {
        &seeds
    };
    if let Some((start, end)) = seeds.split_once("..") {
        let range = start.parse().unwrap()..=end.parse().unwrap();
        assert!(!range.is_empty());
        range.for_each(check);
    } else {
        for seed in seeds.split(',') {
            check(seed.parse().unwrap());
        }
    }
}
