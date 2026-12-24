//! Cross control flow, heap lifetimes and shared selectors with forced backend edits.
use std::{env, fs, path::Path, process::Command};

fn contract(seed: u64) -> String {
    let branch = [
        "y := if x < i then wadd y 1 else wmul y 3",
        "if x == i then revert! [42] else y := wadd y i",
        "if y == i then a := a.set! i x else a := a.set! i y",
    ][seed as usize % 3];
    let body = [
        "y := wadd y i",
        "if i == x then break\n    y := wadd y i",
        "require! y != i, [7]\n    y := wadd y i",
        "for j in [0:2] do\n      y := wadd y (wadd j i)",
    ][seed as usize % 4];
    // The native break edge supports a conditional store with a scalar
    // alternative. Two competing writes followed by another use of the
    // joined array require a schedule the backend does not support.
    let branch = if seed % 12 == 5 {
        "if y == i then a := a.set! i x else y := wadd y x".to_owned()
    } else {
        format!("{branch}\n    a := a.set! 8 (wadd y a[i]!)")
    };
    let array = if (seed / 3) % 2 == 0 {
        "Array.replicate 9 0"
    } else {
        "Scratch.zeros"
    };
    let n = 2 + seed % 3;
    let k = seed.wrapping_mul(17) % 127 + 1;
    format!(
        r#"import Tarn.Prelude
open Tarn Tarn.Surface

buffer! Scratch [cells : 8, last : 1]

@[internal] def makeTable (x : Nat) : Array Nat := Id.run kernel_do
  let mut a := {array}
  for i in [0:4] do
    a := a.set! i (wadd x (wmul {k} i))
  return a

def contract (x z : Nat) : May (List Nat) := kernel_do
  let first := makeTable x
  let mut a := {array}
  let second := makeTable z
  let mut y := first[1]!
  for i in [0:{n}] do
    {body}
    {branch}
  let (p, q) := (if x < z then first[2]! else second[1]!,
                 if x < z then a[8]! else first[0]!)
  return [p, q, y, a[0]!, second[3]!]
"#
    )
}

fn run_with_worker(dir: &Path, args: &[&str], worker: &str) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_tarn"))
        .env("TARN_GEN_WORKER", worker)
        .env("TARN_BUILD_TRACE", "1")
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(out.status.success(), "{args:?}\n{log}");
    log
}

fn check(seed: u64) {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let run = |dir: &Path, args: &[&str]| run_with_worker(dir, args, "1");
    let flags = [
        "--hot 1 --lanes 1 --lazy-mod 1 --cascade 1",
        "--hot 1 --forward 1 --static-entries 1 --read-schedule 1",
        "--hot 1 --stride-bounds 1 --word-bounds 1 --hot-body 0 --expand 1",
        "--hot 1 --lanes 1 --forward 1 --lazy-mod 1 --static-entries 1 --cascade 1 --read-schedule 1",
    ][((seed % 4 + seed / 4 + 2) % 4) as usize];
    let source = contract(seed);
    eprintln!("Reproduce with make stress SEEDS={seed} ({flags})");
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(dir.join("src/Main.lean"), source).unwrap();
    fs::write(
        dir.join("Tarn.toml"),
        format!(
            r#"name = "stress"
tarn_path = "{}"
{}[build]
inline = "never"
"#,
            env!("CARGO_MANIFEST_DIR"),
            if seed % 4 == 3 || (seed % 3 == 1 && flags.contains("--expand")) {
                "proof_split_segments = 4\n"
            } else {
                ""
            }
        ),
    )
    .unwrap();
    let build = run(
        dir,
        &["build", "--no-verify", "--strict-trials", "--opt-jobs", "2", "-j", "2"],
    );
    assert!(build.contains("· 0 internal errors"), "{build}");
    let verify = || {
        let log = run(dir, &["build", "--proof-only", "--no-cache", "-j", "2"]);
        assert!(
            log.contains("tarn-gen-worker pid=") && log.contains("Verified stress"),
            "{log}"
        );
    };
    verify();
    // Force a second layout even if it lost the gas competition. Verify
    // against the same original kernel, with just this layout's witnesses.
    let work = dir.join(".tarn");
    if seed == 0 {
        // A standalone parity check with no prebuilt benchmark dependency.
        let proof = work.join("Artifact.lean");
        let native = fs::read(&proof).unwrap();
        let log = run_with_worker(dir, &["build", "--proof-only", "--no-cache", "-j", "2"], "0");
        assert!(
            log.contains("Verified stress") && !log.contains("tarn-gen-worker pid="),
            "{log}"
        );
        assert!(
            fs::read(proof).unwrap() == native,
            "native and #eval proofs differ"
        );
    }
    let mut args = vec![
        "__candidate",
        "Export.graph",
        "forced",
        "--runs",
        "200",
        "--turns",
        "8",
        "--beam",
        "3",
        "--moves",
        "3",
        "--swap",
        "6",
        "--again",
        "0",
    ];
    args.extend(flags.split_whitespace());
    let log = run(&work, &args);
    assert!(work.join("forced/code.hex").is_file(), "{log}");
    if seed == 0 {
        let rewrite = fs::read_to_string(work.join("forced/code.rewrite")).unwrap();
        assert!(
            rewrite.lines().any(|s| s.starts_with("SITE ")),
            "missing loop expansion"
        );
    }
    for ext in ["hex", "ir", "facts", "gas", "low", "rewrite", "plan", "wit"] {
        let from = work.join("forced/code").with_extension(ext);
        let to = work.join("out/stress").with_extension(ext);
        if from.exists() {
            fs::copy(from, to).unwrap();
        } else if to.exists() {
            fs::remove_file(to).unwrap();
        }
    }
    verify();
    println!("seed {seed} passed · 0 internal errors · 2 verified layouts");
}

#[test]
#[ignore = "requires the pinned Lean toolchain and native generator"]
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
