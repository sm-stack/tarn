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

const ROUTER: &str = r#"import Adder.Prelude
open Adder.Prelude

def add (cd : Call) : Outcome :=
  dispatch! cd [
    (0x771602f7, 2, [arg0 cd + arg1 cd]),
    (0xc8a4ac9c, 2, [arg0 cd * arg1 cd])]
"#;

const FILL: &str = r#"import Adder.Prelude
open Adder.Prelude

def add (cd : Call) : May (List Word) := do
  require! matchSelector cd 0x771602f7 2
  let n := arg0 cd
  require! n < 8
  let a := Array.fill n 5
  if n == 0 then return [7]
  return [a[1]!]
"#;

const GUARDED: &str = r#"import Adder.Prelude
open Adder.Prelude

def add (cd : Call) : May (List Word) := do
  require! matchSelector cd 0x771602f7 2
  let n := arg1 cd
  let i := arg0 cd
  require! n < 8
  let a := Array.replicate n 0
  let b := a.set! i 5
  return [b[i]!]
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
        ("router", ROUTER, "plan"),
        ("fill", FILL, "low"),
        ("guard", GUARDED, "low"),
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
        match name {
            "array" => cases.insert_str(0, "proof_split_segments = 2\n"),
            "router" => cases.push_str(
                r#"
[[test]]
name = "multiply"
selector = "c8a4ac9c"
args = [2, 3]
returns = [6]

[[test]]
name = "short multiply"
selector = "c8a4ac9c"
args = [2]
revert = ""

[[test]]
name = "nonpayable multiply"
selector = "c8a4ac9c"
args = [2, 3]
value = 1
revert = ""
"#,
            ),
            "fill" => cases.push_str(
                r#"
[[test]]
name = "early return"
selector = "771602f7"
args = [0, 3]
returns = [7]
"#,
            ),
            _ => {}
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
        let report = run(&["profile"]);
        assert!(!report.contains("Transaction adjustment"), "{report}");
        for label in [
            "Total gas",
            "Compute",
            "Copies",
            "Control",
            "Memory",
            "Calls",
            "Hash",
            "Top hotspots",
        ] {
            assert!(report.contains(label));
        }
        if name == "array" {
            assert!(report.contains("src/Main.lean:13  guarded array read"));
            assert!(
                report.contains("src/Main.lean:11  loop")
                    && report.contains("2 completed iterations"),
                "{report}"
            );
            assert!(report.contains("require! i < n"));
            assert!(!report.contains("guarded array write"));
        }
        let certificate = run(&["verify"]);
        let digest = Sha256::digest(evmrun::from_hex(&runtime));
        assert!(certificate.contains(&format!("{digest:x}")));
        assert!(certificate.contains("[propext, Quot.sound]"));
        assert!(certificate.contains("2 tamper checks passed"));
        if name == "array" {
            assert!(certificate.contains("GenArr (modules)"));
            let parts = fs::read_to_string(dir.join(".adder/Artifact.modules")).unwrap();
            assert!(parts.lines().count() > 1);
            for part in parts.lines() {
                assert!(dir
                    .join(format!(".adder/.lake/build/lib/lean/{part}.olean"))
                    .exists());
            }
            fs::write(
                dir.join("src/Main.lean"),
                ARRAY.replace("  if n ≥ 8 then throw []\n", ""),
            )
            .unwrap();
            assert!(adder(&dir, &["profile"], false).contains("source or runtime changed"));
            let diagnostic = adder(&dir, &["build", "--fast"], false);
            assert!(
                diagnostic.contains("src/Main.lean:9")
                    && diagnostic.contains("require! n < 4294967296"),
                "{diagnostic}"
            );
        }
        if name == "fill" {
            assert!(certificate.contains("GenArr (structured)"));
        }
        if name == "guard" {
            let main = dir.join("src/Main.lean");
            run(&["build", "--fast"]);
            let report = run(&["profile"]);
            assert!(report.contains("src/Main.lean:10  guarded array write"));
            assert!(report.contains("src/Main.lean:11  guarded array read"));
            let bounded = GUARDED.replace("  let a :=", "  require! i < n\n  let a :=");
            fs::write(&main, bounded).unwrap();
            run(&["build", "--fast"]);
            let report = run(&["profile"]);
            assert!(!report.contains("guarded array"), "{report}");
        }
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
