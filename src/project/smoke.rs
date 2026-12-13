//! Run with cargo test --release --test project -- --ignored --nocapture.
//! One test keeps concurrent Lake writes out of the shared adder package.
use sha2::{Digest, Sha256};
use std::{fs, path::Path, process::Command};

fn adder(dir: &Path, args: &[&str], success: bool) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_adder"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.success(), success, "{args:?}\n{log}");
    if success {
        print!("{log}");
    }
    log
}

const PURE: &str = r#"import Adder.Prelude
open Adder.Prelude

def add (cd : Call) : Outcome :=
  let a := arg0 cd
  let b := arg1 cd
  ensure (matchSelector cd 0x771602f7 2)
    (if a < b then .returns [a + b] else .returns [a - b])
"#;

const ARRAY: &str = r#"import Adder.Prelude
open Adder.Prelude

@[plain_fn] def squarePlus (x y : Word) := x * x + x + y

def add (cd : Call) : May (List Word) := do
  require! matchSelector cd 0x771602f7 2
  let n := arg0 cd
  if n ≥ 8 then throw []
  let mut a := Array.replicate n 0
  for i in [0:n] do
    a := a.set! i (squarePlus i (argWord cd 1))
  return [a[1]!]
"#;

const FIELD: &str = r#"import Adder.Prelude
open Adder.Prelude
def Field.sum (a b : U256) : Word := Adder.fadd a b
plain_kernel Field.sum
"#;

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn projects() {
    let temp = tempfile::tempdir().unwrap();
    for (name, source, proof) in [
        ("starter", "", "plan"),
        ("branch", PURE, "plan"),
        ("array", ARRAY, "low"),
        ("field", FIELD, "wit"),
    ] {
        adder(temp.path(), &["init", name], true);
        let dir = temp.path().join(name);
        let run = |args: &[&str]| adder(&dir, args, true);
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 2);
        adder(temp.path(), &["init", name], false);
        let manifest = dir.join("Adder.toml");
        let mut cases = fs::read_to_string(&manifest).unwrap();
        if !source.is_empty() {
            fs::write(dir.join("src/Main.lean"), source).unwrap();
        }
        if name == "field" {
            cases = cases
                .replace("entry = \"add\"", "entry = \"Field.sum\"")
                .replace("optimizer_runs = 200", "optimizer_runs = 500")
                .replace("revert = \"\"", "returns = [0]");
        } else {
            cases.push_str(
                r#"
[[test]]
name = "wrong selector"
selector = "771602f6"
args = [2, 3]
revert = ""

[[test]]
name = "nonpayable"
selector = "771602f7"
args = [2, 3]
value = 1
revert = ""
"#,
            );
        }
        if name == "starter" {
            cases.push_str(
                r#"
[[test]]
name = "wraps at 256 bits"
selector = "771602f7"
args = ["0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff", 1]
returns = [0]
"#,
            );
        }
        if name == "branch" {
            cases.push_str(
                r#"
[[test]]
name = "else branch"
selector = "771602f7"
args = [9, 3]
returns = [6]
"#,
            );
        }
        fs::write(&manifest, &cases).unwrap();
        run(&["build", "--fast"]);
        let expected = if name == "field" {
            "500 runs"
        } else {
            "200 runs"
        };
        assert!(run(&["build"]).contains(expected));
        let base = dir.join(".adder/out").join(name);
        assert!(base.with_extension(proof).exists());
        if name == "array" {
            let frames = fs::read_to_string(base.with_extension("frames")).unwrap();
            assert_eq!(frames, "squarePlus@1");
            let graph = fs::read_to_string(dir.join(".adder/Planned.graph")).unwrap();
            assert!(!graph.contains("wcall"));
        }
        let hex = base.with_extension("hex");
        let runtime = fs::read_to_string(&hex).unwrap();
        let tests = run(&["test"]);
        assert!(tests.contains("PASS") && tests.contains(" gas)"));
        assert_eq!(fs::read_to_string(&hex).unwrap(), runtime);
        let certificate = run(&["verify"]);
        let digest = Sha256::digest(evmrun::from_hex(&runtime));
        assert!(certificate.contains(&format!("{digest:x}")));
        assert!(certificate.contains("[propext, Quot.sound]"));
        assert!(certificate.contains("2 tamper checks passed"));
        if name == "starter" {
            let mut corrupt = runtime.clone();
            corrupt.replace_range(..2, "fe");
            fs::write(&hex, corrupt).unwrap();
            assert!(!adder(&dir, &["verify"], false).contains("Verified starter"));
            assert!(run(&["build", "--runs", "0"]).contains("0 runs"));
            fs::write(&manifest, cases.replace("returns = [5]", "returns = [6]")).unwrap();
            assert!(adder(&dir, &["test"], false).contains("FAIL"));
            fs::write(
                dir.join("src/Main.lean"),
                "import Adder.Prelude\ndef add := missingWord\n",
            )
            .unwrap();
            assert!(adder(&dir, &["build", "--fast"], false).contains("src/Main.lean:2:"));
        }
    }
}
