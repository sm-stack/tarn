//! Run with make check-smoke.
//! Smoke workers own their project directories and import the prebuilt Lean library.
use ruint::aliases::U256;
use sha2::{Digest, Sha256};
use std::{env, fs, path::Path, process::{Command, Stdio}};

#[path = "costs.rs"]
#[allow(dead_code)] // The build compares, and this only reads.
mod costs;
#[path = "../regression/budget.rs"]
mod budget;
mod bundled;
mod count;
mod divided;
mod faults;
mod lifecycle;
mod security;

// The fast-build ratchet in make test intentionally skips PGO.
fn optimized_budget(name: &str, dir: &Path) {
    let budgets: serde_json::Value =
        serde_json::from_str(include_str!("../regression/gas.json")).unwrap();
    budget::check(
        name,
        &budget::load(&budget::base(dir)).unwrap(),
        serde_json::from_value(budgets["optimized"][name].clone()).unwrap(),
    );
}

// The non-ignored tests (including security.rs) also run without make lean.
static LAKE: std::sync::Mutex<()> = std::sync::Mutex::new(());

// A failed assertion must not turn every subsequent test into a lock error.
fn lake_guard() -> std::sync::MutexGuard<'static, ()> {
    LAKE.lock().unwrap_or_else(|e| e.into_inner())
}

fn tarn(dir: &Path, args: &[&str], success: bool) -> String {
    let looks = args.iter().any(|a| matches!(*a, "--summary" | "--expanded" | "--claim"));
    if success && args.first() == Some(&"audit") && !looks {
        let mut args = args.to_vec();
        args.push("--test-reuse-lib");
        return tarn_command(dir, &args, success);
    }
    tarn_command(dir, args, success)
}

/// Lake in the package `dir` with the flag that `tarn` gives it.
fn lake(dir: &Path) -> Command {
    let mut cmd = Command::new("lake");
    cmd.arg("--keep-toolchain").current_dir(dir);
    cmd
}

fn tarn_command(dir: &Path, args: &[&str], success: bool) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_tarn"))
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

#[test]
#[ignore = "requires make lean"]
fn imported_contracts_check_signatures_and_export_only_the_selected_table() {
    let _guard = lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    tarn(tmp.path(), &["init", "sample", "--local"], true);
    let dir = tmp.path().join("sample");
    let src = dir.join("src");
    for file in ["Statements.lean", "Spec.lean"] {
        fs::remove_file(src.join(file)).unwrap();
    }
    fs::write(dir.join("Tarn.toml"), "name = 'sample'\nentry = 'Selected'\n").unwrap();
    let lakefile = src.join("lakefile.toml");
    let package = fs::read_to_string(&lakefile).unwrap();
    fs::write(lakefile, package.replace("roots = [", "roots = ['Shared', 'Left', 'Right', ")).unwrap();
    fs::write(src.join("Shared.lean"), r#"import Tarn
open Tarn.Surface
def sharedWord (x : U256) := x
def helperWord (x : U256) := x
def visibleWord (x : U256) := helperWord x
def twoWords (x : U256) := (x, x)
"#).unwrap();
    fs::write(src.join("Left.lean"), r#"import Shared
contract Other [sharedWord "foo(uint256)(uint256)", helperWord, twoWords]
"#).unwrap();
    let right = r#"import Shared
contract Selected [visibleWord, sharedWord "bar(uint256)(uint256)"]
"#;
    fs::write(src.join("Right.lean"), right).unwrap();
    // Neither sibling can see the other. Main declares no methods of its own.
    for imports in ["import Right\nimport Left\n", "import Left\nimport Right\n"] {
        fs::write(src.join("Main.lean"), imports).unwrap();
        let log = tarn(&dir, &["check"], false);
        for expected in ["conflicting ABI signature for sharedWord", "foo(uint256)", "bar(uint256)"] {
            assert!(log.contains(expected), "{log}");
        }
    }

    // The selected table shares foo, calls helperWord, and has only single-word returns.
    fs::write(src.join("Right.lean"), right.replace("bar(", "foo(")).unwrap();
    tarn(&dir, &["build"], true);
    let abi: Vec<serde_json::Value> =
        serde_json::from_slice(&fs::read(dir.join("out/sample.abi.json")).unwrap()).unwrap();
    assert_eq!(abi.iter().map(|f| f["name"].as_str().unwrap()).collect::<Vec<_>>(), ["visibleWord", "foo"]);
    assert!(!fs::read_to_string(src.join("Export.graph")).unwrap().starts_with("DYNAMIC_RETURN"));
    let summary = tarn(&dir, &["audit", "--summary"], true);
    let routes = summary.split("Safety notes").next().unwrap();
    assert!(routes.contains("visibleWord(uint256)") && routes.contains("foo(uint256)"), "{routes}");
    assert!(!routes.contains("helperWord(") && !routes.contains("twoWords("), "{routes}");
}

#[test]
#[ignore = "requires make lean"]
fn ordered_summary_selects_the_manifest_entry() {
    let _guard = lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    tarn(tmp.path(), &["init", "counter", "--local"], true);
    let dir = tmp.path().join("counter");
    let main = dir.join("src/Main.lean");
    let source = fs::read_to_string(&main).unwrap();
    fs::write(main, source + "\ndef otherCount : View U256 := Counter.value.get\ncontract Other [otherCount]\n").unwrap();
    let selected = tarn(&dir, &["audit", "--summary"], true);
    assert!(selected.contains("count()") && !selected.contains("otherCount()"), "{selected}");
    let all = tarn(&dir, &["audit", "--summary", "Main"], true);
    assert!(all.contains("count()") && all.contains("otherCount()"), "{all}");
}

#[test]
#[ignore = "requires make lean"]
fn pure_call_bytes_keeps_the_common_reading_list() {
    let _guard = lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    tarn(tmp.path(), &["init", "sample", "--local"], true);
    let dir = tmp.path().join("sample");
    // Keep the Lake package and replace the entire starter counter, including its proofs.
    for file in ["src/Statements.lean", "src/Spec.lean"] {
        fs::remove_file(dir.join(file)).unwrap();
    }
    fs::write(dir.join("Tarn.toml"), "name = 'sample'\n").unwrap();
    fs::write(dir.join("src/Main.lean"), r#"import Tarn
open Tarn.Surface

def byteCount (data : CallBytes) : Pure U256 := pure (Checked.Operand.pack data.len)
contract [byteCount]
"#).unwrap();
    tarn(&dir, &["build"], true);
    let log = tarn(&dir, &["audit", "--claim", "Statements.Verified.bytecode", "--claim", "Statements.Verified.perMethod"], true);
    assert_eq!(log.matches("29 pinned modules have the pinned bytes").count(), 2, "{log}");
    assert!(!log.contains("Tarn.Tx.Calls"), "{log}");
}

#[test]
#[ignore = "requires make lean"]
fn grade_probe_refreshes_join_after_before_elaborating_main() {
    let _guard = lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    tarn(tmp.path(), &["init", "counter", "--local"], true);
    let dir = tmp.path().join("counter");
    let manifest = dir.join("Tarn.toml");
    let initial = fs::read_to_string(&manifest).unwrap();
    let stamp = dir.join("src/.lake/join_after");
    fs::create_dir_all(stamp.parent().unwrap()).unwrap();
    // The reader rejects a stale nonnumeric stamp if the probe builds Main first.
    fs::write(&stamp, "stale").unwrap();
    for key in ["17", "0", ""] {
        let extra = if key.is_empty() { String::new() } else { format!("join_after = {key}\n") };
        fs::write(&manifest, format!("{initial}{extra}")).unwrap();
        tarn(&dir, &["check"], true);
        assert_eq!(fs::read_to_string(&stamp).unwrap(), key);
    }
}

#[test]
fn unknown_subcommand_is_a_usage_error() {
    let output = Command::new(env!("CARGO_BIN_EXE_tarn"))
        .arg("nonexistent-subcommand")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        "tarn: unknown command \"nonexistent-subcommand\"\nRun 'tarn --help' for usage.\n"
    );
}

/// The code and the output of a command that must not panic.
fn refused(dir: &Path, args: &[&str]) -> (Option<i32>, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir).env_remove("SOLC").args(args).output().unwrap();
    let log = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(!log.contains("panicked at"), "{args:?}\n{log}");
    (out.status.code(), log)
}

#[test]
fn low_level_commands_refuse_bad_arguments_without_a_panic() {
    // Arrange
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("g"), "W 4\nU 1\nwadd 0 1\nO 2\n").unwrap();
    fs::write(dir.join("many"), "X 1\n").unwrap();
    fs::write(dir.join("odd.hex"), "0x123").unwrap();
    fs::write(dir.join("empty.hex"), "").unwrap();
    fs::write(dir.join("file"), "").unwrap();

    for (args, why) in [
        // An option without its value, in each of the parsers.
        ("lean g out k --hot", "--hot is without a value"),
        ("lean g out k --hot 1 --placed", "--placed is without a value"),
        ("lean g out k --form", "--form is without a value"),
        ("evm g out k --beam", "--beam is without a value"),
        ("frame-plan g file 100 --hot", "--hot is without a value"),
        // A value or a name of the wrong kind.
        ("lean g out k --beam x", "--beam expects a nonnegative integer"),
        ("lean g out k --beam -1", "--beam expects a nonnegative integer"),
        ("lean g out k --nope 1", "unknown option --nope"),
        ("lean g out k stray 1", "expected an option, got \"stray\""),
        ("lean g out k --form label", "--form expects <label>=<graph>"),
        ("frame-plan g file 100 --beam 1", "frame-plan requires --hot 1"),
        ("frame-plan g file many --hot 1", "expected a number, got \"many\""),
        ("inject g x out", "expected a number, got \"x\""),
        // Too few arguments.
        ("lean g out", "expected tarn lean <graph> <output directory> <name>"),
        ("evm", "expected tarn evm <graph>"),
        ("mutants g", "expected tarn mutants"),
        ("pack g", "expected tarn pack"),
        // Files.
        ("lean none out k", "cannot read none"),
        ("evm none out k", "cannot read none"),
        ("evm many out k", "only `tarn lean` compiles"),
        ("lean g out k --placed none", "cannot read none"),
        ("cascade-plan none g 1", "cannot read none"),
        ("mutants g none 1 out", "cannot read none"),
        ("mutants g odd.hex 1 out", "even number of hexadecimal digits"),
        ("mutants g empty.hex 1 out", "holds no code"),
        ("inline none p g out", "cannot read none"),
        ("yul none out", "set SOLC"),
        ("lean g file/out k", "cannot create file/out"),
    ] {
        // Act
        let (code, log) = refused(dir, &args.split(' ').collect::<Vec<_>>());

        // Assert
        assert_eq!(code, Some(2), "{args}\n{log}");
        assert!(log.contains(why), "{args}\n{log}");
    }
}

#[test]
fn low_level_outputs_make_their_directory() {
    let temp = tempfile::tempdir().unwrap();
    fs::write(temp.path().join("g"), "W 4\nU 1\nwadd 0 1\nO 2\n").unwrap();
    let args = "lean g new/deep k --hot 1";
    let (code, log) = refused(temp.path(), &args.split(' ').collect::<Vec<_>>());
    assert_eq!(code, Some(0), "{log}");
    assert!(temp.path().join("new/deep/k.hex").exists() || temp.path().join("new/deep/k-loop.hex").exists());
}

/// Neither Lean nor the network is asked.
#[test]
fn init_says_which_library_the_project_takes() {
    let temp = tempfile::tempdir().unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).canonicalize().unwrap();
    let tag = format!("v{}", env!("CARGO_PKG_VERSION"));
    for (tx, file, path) in [(None, "Tarn.toml", root.clone()), (Some("--tx"), "src/lakefile.toml", root.join("src"))] {
        for (name, flags, kept, said) in [
            ("release", &[][..], format!("rev = \"{tag}\"\n"), format!("Tarn library: {tag} of https://github.com/sm-stack/tarn\n")),
            ("other", &["--rev", "v9.9.9"], "rev = \"v9.9.9\"\n".into(), "Tarn library: v9.9.9 of https://github.com/sm-stack/tarn\n".into()),
            ("local", &["--local"], format!("path = \"{}\"\n", path.display()), format!("Tarn library: the checkout {} (--local)", root.display())),
        ] {
            let dir = format!("{name}{}", tx.unwrap_or_default());
            let args: Vec<_> = ["init", dir.as_str()].into_iter().chain(tx).chain(flags.iter().copied()).collect();

            let log = tarn(temp.path(), &args, true);

            let text = fs::read_to_string(temp.path().join(&dir).join(file)).unwrap();
            assert!(text.contains(&kept) && log.contains(&said), "{args:?}\n{log}\n{text}");
            assert_eq!(text.contains(root.to_str().unwrap()), name == "local", "{text}");
            // Only where nobody chose is there something to say of the checkout.
            assert_eq!(log.contains("This tarn was built in the checkout"), name == "release", "{log}");
            assert_eq!(log.contains("unreleased dev version"), name == "release" && tag == "v0.0.0", "{log}");
        }
    }
}

#[test]
fn usage_errors_exit_with_two_and_manifest_errors_with_one() {
    // Arrange
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(dir.join("src/Main.lean"), "").unwrap();
    let manifest = |test: &str| fs::write(dir.join("Tarn.toml"),
        format!("name = 'p'\ntarn_path = {:?}\n[[test]]\nname = 'case'\n{test}\n", env!("CARGO_MANIFEST_DIR"))).unwrap();
    manifest("returns = []");

    // Act and assert: the command line.
    for args in [&["build", "--no-verify", "--runs", "x"][..], &["build", "--no-verify", "--runs"], &["build", "--no-verify", "--keep-failed", "--keep-failed"],
        &["test", "--fuzz", "0"], &["audit", "--keep-failed"], &["init"], &["audit", "--claim"]] {
        let (code, log) = refused(dir, args);
        assert_eq!(code, Some(2), "{args:?}\n{log}");
        assert!(!log.contains("error ·"), "{args:?}\n{log}");
    }
    // The manifest, before Lake or a trial runs.
    for (test, why) in [
        ("returns = ['nine']", "case: returns in Tarn.toml"),
        ("revert = '0x1'", "case: revert in Tarn.toml"),
        ("returns = []\ncalldata_file = 'none.bin'", "calldata_file none.bin"),
        ("", "set exactly one of returns or revert"),
        ("returns = []\n[build]\nframes = ['no name']", "build.frames must contain Lean names"),
    ] {
        manifest(test);
        let (code, log) = refused(dir, &["build", "--no-verify"]);
        assert_eq!(code, Some(1), "{test}\n{log}");
        assert!(log.starts_with("tarn: config error · [E012]") && log.contains(why), "{test}\n{log}");
    }
}

#[test]
fn optimizer_jobs_must_be_positive_and_unique() {
    let temp = tempfile::tempdir().unwrap();
    for command in ["build", "audit"] {
        for value in ["0", "-1", "invalid"] {
            let log = tarn(temp.path(), &[command, "--opt-jobs", value], false);
            assert!(
                log.contains("--opt-jobs expects a positive integer"),
                "{log}"
            );
        }
        let log = tarn(
            temp.path(),
            &[command, "--opt-jobs", "1", "--opt-jobs", "2"],
            false,
        );
        assert!(log.contains("duplicate --opt-jobs"), "{log}");
    }
}

#[test]
#[ignore = "requires Lake"]
fn precompile_failure_policy_is_local_to_each_call() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    let source = dir.join("src/Main.lean");
    let selector = evmrun::to_hex(&evmrun::keccak(b"pair(bytes)")[..4]);
    let manifest = format!(
        r#"name = "pairing"
tarn_path = "{}"

[[test]]
name = "empty pairing succeeds"
selector = "{selector}"
args = [32, 0]
returns = [1]

[[test]]
name = "invalid pairing length"
selector = "{selector}"
args = [32, 1, 0]
revert = ""
"#,
        env!("CARGO_MANIFEST_DIR")
    );
    let config = dir.join("Tarn.toml");
    fs::write(&config, &manifest).unwrap();
    let header = r#"import Tarn.Precompiles
import Tarn.Surface.Forward
open Tarn
@[external "pair(bytes)(uint256)"]
def pair (cd : Call) (s : Prelude.CallBytes) : May Nat := kernel_do
"#;
    let standard = "  Precompiles.slice cd .bn254Pairing s.off s.len\n";
    let raw = r#"  match precompileWord cd .bn254Pairing (dataBytes cd s.off s.len) with
  | none => return 0
  | some w => return w
"#;
    let opted_in = raw.replace("precompileWord", "Precompiles.tryWord");
    let verify = || {
        tarn(dir, &["build", "--no-verify"], true);
        tarn(dir, &["test"], true);
        tarn(dir, &["build", "--proof-only"], true);
    };
    fs::write(&source, format!("{header}{standard}")).unwrap();
    verify();

    fs::write(&source, format!("{header}{raw}")).unwrap();
    let log = tarn(dir, &["build", "--no-verify"], false);
    for part in ["[E004]", "63/64", "OOG", "throw []", "Precompiles.tryWord"] {
        assert!(log.contains(part), "{log}");
    }

    fs::write(&source, format!("{header}{opted_in}")).unwrap();
    fs::write(&config, manifest.replace("revert = \"\"", "returns = [0]")).unwrap();
    verify();
}

#[test]
#[ignore = "requires Lake"]
fn precompiles_run_only_in_the_selected_method() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(
        dir.join("src/Main.lean"),
        r#"import Tarn.Prelude
import Tarn.Precompiles
open Tarn.Surface

@[external]
def power [CallCtx] (x y m : U256) : May G1 :=
  modexpBytes #[32, 32, 32, x, y, m] 192

@[external]
def pairCheck [CallCtx] (x : U256) : May Bool :=
  bls12PairingWords #[x, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

@[external]
def digest [CallCtx] (x n : U256) : May Bytes32 :=
  sha256Bytes #[x] n.val
"#,
    )
    .unwrap();
    let root = std::env::current_dir().unwrap();
    fs::write(
        dir.join("Tarn.toml"),
        format!(
            r#"name = "methods"
tarn_path = "{}"

[[test]]
name = "sha abc"
selector = "0x2d17d96c"
args = ["0x6162630000000000000000000000000000000000000000000000000000000000", 3]
returns = ["0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"]

[[test]]
name = "modexp"
selector = "0x38caf90b"
args = [2, 5, 7]
returns = [4, 0]

[[test]]
name = "infinity"
selector = "0xb8f86574"
args = [0]
returns = [1]
"#,
            root.display()
        ),
    )
    .unwrap();
    tarn(dir, &["build", "--no-verify", "-j", "1", "--opt-jobs", "2"], true);
    tarn(dir, &["test"], true);
    tarn(dir, &["build", "--proof-only", "-j", "1", "--opt-jobs", "2"], true);

    // "abc" is an invalid pairing coordinate. A speculative call can
    // consume nearly all forwarded gas even if digest still returns.
    let mut data = evmrun::from_hex("2d17d96c616263");
    data.resize(68, 0);
    data[67] = 3;
    for mode in ["test", "out"] {
        let hex = fs::read_to_string(dir.join(format!(".tarn/{mode}/methods.hex"))).unwrap();
        let world = evmrun::World::new(&evmrun::from_hex(hex.trim()));
        let (out, trace) = world.profile(&data);
        assert_eq!(out.error, None);
        assert_eq!(out.output, Sha256::digest(b"abc").to_vec());
        assert_eq!(trace.ops["STATICCALL"].1, 1, "{mode}");
        assert!(out.gas < 3000, "{mode} digest cost {} gas", out.gas);
    }

    // Also exercise raw Option results and the two known signature vectors.
    let config = format!(
        "name='methods'\nentry='add'\ntarn_path='{}'\n{OSAKA_CASES}",
        root.display()
    );
    fs::write(dir.join("Tarn.toml"), config).unwrap();
    fs::write(dir.join("src/Main.lean"), OSAKA).unwrap();
    tarn(dir, &["test"], true);
}

#[test]
#[ignore = "requires Lake"]
fn optimizer_jobs_preserve_release_sha256() {
    let root = std::env::current_dir().unwrap();
    let fixture = root.join("tests/fixtures/guarded-arith/guarded");
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::copy(fixture.join("src/Main.lean"), dir.join("src/Main.lean")).unwrap();
    let mut manifest: toml::Table = fs::read_to_string(fixture.join("Tarn.toml"))
        .unwrap()
        .parse()
        .unwrap();
    manifest.insert(
        "tarn_path".into(),
        toml::Value::String(root.to_str().unwrap().into()),
    );
    fs::write(dir.join("Tarn.toml"), toml::to_string(&manifest).unwrap()).unwrap();
    let build = |jobs: &str| {
        let log = tarn(
            dir,
            &["build", "--no-verify", "-j", "1", "--opt-jobs", jobs, "--no-cache"],
            true,
        );
        assert!(log.contains("passing candidates") && !log.contains("cache hit"));
        ["benchmath.hex", "benchmath.creation.hex"].map(|name| {
            let hex = fs::read_to_string(dir.join("out").join(name)).unwrap();
            let bytes = evmrun::from_hex(hex.trim());
            assert!(!bytes.is_empty());
            Sha256::digest(bytes)
        })
    };
    assert_eq!(build("1"), build("4"));
}

const DYNAMIC: &str = r#"import Tarn.Prelude
open Tarn.Prelude

def digest (cd : Call) : May (List Word) := kernel_do
  let (off, n) ← abiBytes cd 0
  requireErr! n <= 256, 0x12345678
  return [Tarn.keccakBytes cd (calldataSlice cd off n)]

def items (cd : Call) : May (List Word) := kernel_do
  let (off, n) ← abiUintArray cd 0
  require! n != 0
  return [cd off / n + cd off % n]

def blocks (cd : Call) : May (List Word) := kernel_do
  let (off, n) ← abiBytes32Array cd 0
  if n > 0 then return [cd off]
  return [0]

def add (cd : Call) : May (List Word) :=
  dispatchMay! cd [
    ("digest(bytes proof)(bytes32)", digest cd),
    ("items(uint256[])(uint256)", items cd),
    ("blocks(bytes32[])(bytes32)", blocks cd)]
"#;

const DYNAMIC_CASES: &str = r#"[[test]]
name = "empty digest"
selector = "1b27a36f"
args = [32, 0]
returns = ["0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"]

[[test]]
name = "one zero byte"
selector = "1b27a36f"
args = [32, 1, 0]
returns = ["0xbc36789e7a1e281436464229828f817d6612f7b477d66591ff96a9e064bcc98a"]

[[test]]
name = "nonempty items"
selector = "b0367821"
args = [32, 2, 9, 0]
returns = [5]

[[test]]
name = "blocks"
selector = "0c08f272"
args = [32, 1, 42]
returns = [42]

[[test]]
name = "offset in head"
selector = "1b27a36f"
args = [0, 0]
revert = ""

[[test]]
name = "offset wrap"
selector = "1b27a36f"
args = ["0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0", 0]
revert = ""

[[test]]
name = "length wrap"
selector = "1b27a36f"
args = [32, "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"]
revert = ""

[[test]]
name = "count times 32 wraps"
selector = "b0367821"
args = [32, "0x0800000000000000000000000000000000000000000000000000000000000000"]
revert = ""

[[test]]
name = "missing final word"
selector = "0c08f272"
args = [32, 2, 1]
revert = ""

[[test]]
name = "nonpayable digest"
selector = "1b27a36f"
args = [32, 0]
value = 1
revert = ""

[[test]]
name = "unaligned offset"
selector = "1b27a36f"
args = [33, 0, 0]
revert = ""

[[test]]
name = "over application limit"
selector = "1b27a36f"
args = [32, 257, 0, 0, 0, 0, 0, 0, 0, 0, 0]
revert = "12345678"
"#;

const OSAKA: &str = r#"import Tarn.Prelude
open Tarn.Prelude

def power (cd : Call) : May (List Word) := kernel_do
  require! argWord cd 2 >= 1
  match modexp cd (arg0 cd) (arg1 cd) (argWord cd 2) with
  | none => throw []
  | some v => return [v]

def hashInput (cd : Call) : May (List Word) := kernel_do
  match sha256 cd (calldataSlice cd 4 32) with
  | none => throw []
  | some v => return [v]

def recover (cd : Call) : May (List Word) := kernel_do
  match ecrecover cd (arg0 cd) (arg1 cd) (argWord cd 2) (argWord cd 3) with
  | none => throw []
  | some v => return [v]

def checkSig (cd : Call) : May (List Word) := kernel_do
  match p256Verify cd (arg0 cd) (arg1 cd) (argWord cd 2) (argWord cd 3) (argWord cd 4) with
  | none => throw []
  | some v => return [v]

def add (cd : Call) : May (List Word) :=
  dispatchMay! cd [
    ("power(uint256,uint256,uint256)(uint256)", power cd),
    ("hash(bytes32)(bytes32)", hashInput cd),
    ("recover(bytes32,uint256,bytes32,bytes32)(address)", recover cd),
    ("p256(bytes32,uint256,uint256,uint256,uint256)(bool)", checkSig cd)]
"#;

const OSAKA_CASES: &str = r#"[[test]]
name = "power"
selector = "38caf90b"
args = [3, 4, 13]
returns = [3]

[[test]]
name = "SHA-256 of one word"
selector = "d8389dc5"
args = [0]
returns = ["0x66687aadf862bd776c8fc18b8e9f8e20089714856ee233b3902a591d0d5f2925"]

[[test]]
name = "invalid ec signature"
selector = "708c4651"
args = [0, 0, 0, 0]
returns = [0]

[[test]]
name = "invalid P256 signature"
selector = "ff7180d6"
args = [0, 0, 0, 0, 0]
returns = [0]

# Public test vectors with digest, secret scalar and nonce all equal to 1.
# For each curve r is the generator's x coordinate and s = r + 1.
[[test]]
name = "recover known address"
selector = "708c4651"
args = [
    1, 27,
    "0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798",
    "0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81799"
]
returns = ["0x7e5f4552091a69125d5dfcb7b8c2659029395bdf"]

[[test]]
name = "valid P256 signature"
selector = "ff7180d6"
args = [
    1,
    "0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296",
    "0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c297",
    "0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296",
    "0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5"
]
returns = [1]
"#;

const ARRAY: &str = r#"import Tarn.Prelude
open Tarn.Prelude

@[internal] def squarePlus (x y : Word) := x * x + x + y

def add (cd : Call) : May (List Word) := kernel_do
  require! matchSelector cd 0x771602f7 2
  let n := arg0 cd
  if n ≥ 8 then throw []
  let mut a := Array.replicate n 0
  for i in [0:n] do
    a := a.set! i (squarePlus i (argWord cd 1))
  return [a[1]!]
"#;

const MIXED: &str = r#"import Tarn.Prelude
open Tarn.Prelude

def add (x y : Word) : Word :=
  Tarn.Mod.add 17 (Tarn.Mod.of 19 x)
    (Tarn.Mod.neg 19 (Tarn.Mod.mul 19 18 y))

set_option tarn.deferKernel true in
plain_kernel add
"#;

// Six fixed turns exceed the base unroll limit of four. Only cascade
// can produce this straight-line rewrite and the associated proof.
const CASCADE: &str = r#"import Tarn.Prelude
open Tarn.Prelude

def add (cd : Call) : May (List Word) := kernel_do
  let mut a := Array.replicate 6 0
  for i in [0:6] do
    a := a.set! i (arg0 cd + i)
  return [a[3]!]
"#;

const FIELD: &str = r#"import Tarn.Prelude
open Tarn.Prelude
def Field.sum (a b : U256) : Word := Tarn.fadd a b
plain_kernel Field.sum
"#;

const ROUTER: &str = r#"import Tarn.Prelude
open Tarn.Prelude

def add (cd : Call) : Outcome :=
  dispatch! cd [
    (0x771602f7, 2, [arg0 cd + arg1 cd], "add(uint256,uint256)(uint256)"),
    ("mul(uint256,uint256)(uint256)", [arg0 cd * arg1 cd]),
    ("diff(uint256,uint256)(uint256)",
      [if arg0 cd < arg1 cd then arg0 cd + arg1 cd else arg0 cd - arg1 cd])]
"#;

const RECORD: &str = r#"import Field
open Tarn.Prelude
def add (cd : Call) : May (List Word) := kernel_do
  require! matchSelector cd 0x771602f7 2
  let n ← checkSize (arg0 cd)
  work n (arg1 cd)
"#;

const HELPERS: &str = r#"import Tarn.Prelude
open Tarn.Prelude
structure Totals where
  sum : Word
  count : Nat
structure State where
  totals : Totals
  buf : Array Word
@[internal] def bump (x : Word) := x + 1
@[internal] def step (s : State) (i : Word) : State :=
  { s with totals := {sum := s.totals.sum + i, count := s.totals.count + 1},
           buf := s.buf.set! i (bump i) }
def TooLarge := 0x12345678
@[internal] def checkSize (n : Word) : May Word := kernel_do
  requireErr! n < 8, TooLarge
  return n
def work (n x : Word) : May (List Word) := kernel_do
  require! n < 8
  let mut st : State := ⟨⟨0,0⟩, Array.replicate n 0⟩
  for i in [0:n] do
    st := step st i
  let mut acc := x
  for i in [0:n] do
    for j in [0:n] do
      acc := acc + (if i = 0 then bump st.buf[j]! else st.buf[j]!)
  return [acc - st.totals.sum * n - n * n]
"#;

const FILL: &str = r#"import Tarn.Prelude
open Tarn.Prelude

def add (cd : Call) : May (List Word) := kernel_do
  require! matchSelector cd 0x771602f7 2
  let n := arg0 cd
  require! n < 8
  let a := Array.fill n 5
  if n == 0 then return [7]
  return [a[1]!]
"#;

const GUARDED: &str = r#"import Tarn.Prelude
open Tarn.Prelude

def add (cd : Call) : May (List Word) := kernel_do
  require! matchSelector cd 0x771602f7 2
  let n := arg1 cd
  let i := arg0 cd
  require! n < 8
  let a := Array.replicate n 0
  let b := a.set! i 5
  return [b[i]!]
"#;

fn forge_router(dir: &Path) {
    let foundry = dir.join("foundry");
    fs::create_dir_all(foundry.join("test")).unwrap();
    fs::copy(
        dir.join("out/router.sol"),
        foundry.join("test/Router.sol"),
    )
    .unwrap();
    fs::write(foundry.join("foundry.toml"), "[profile.default]\n").unwrap();
    fs::write(
        foundry.join("test/Router.t.sol"),
        r#"// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.20;
import "./Router.sol";

contract RouterTest {
    function testAdd() external {
        IRouter instance = IRouter(address(new Router()));
        require(instance.add(2, 3) == 5);
    }
}
"#,
    )
    .unwrap();
    let out = Command::new("forge")
        .current_dir(foundry)
        .arg("test")
        .output()
        .unwrap();
    let log = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success() && log.contains("testAdd()"),
        "{log}\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    print!("{log}");
}

fn typed_projects(root: &Path) {
    let mix = r#"import Tarn.Prelude
open Tarn.Prelude
@[external "mix(uint256 x, uint256 n)(uint256 a, uint256 b)"]
def mix (x n : Word) : May (Word × Word) := kernel_do
  require! n < 8
  let mut a := zeros 9
  for j in [0:n] do
    a[j] := x + j
  return (a[0], a[1])
"#;
    let routes = r#"import Tarn.Prelude
open Tarn.Prelude
error! BadLength()
@[external "first(bytes data)(uint256 value)"]
def first (cd : Call) (s : CallBytes) : May Word := kernel_do
  requireErr! s.len != 0, BadLength
  return cd.byteAt s.off
@[external "digest(bytes data)(bytes32 value)"]
def digest (cd : Call) (s : CallBytes) : Word := keccakSlice cd s
@[external "items(uint256[] data)(uint256 count)"]
def items (s : ArraySlice) : May Word := kernel_do
  return s.len
"#;
    for (name, source, tests) in [
        (
            "mix",
            mix,
            r#"[[test]]
name = "three writes"
selector = "b4bb58fb"
args = [7, 3]
returns = [7, 8]

[[test]]
name = "empty"
selector = "b4bb58fb"
args = [7, 0]
returns = [0, 0]

[[test]]
name = "limit"
selector = "b4bb58fb"
args = [7, 8]
revert = ""
"#,
        ),
        (
            "routes",
            routes,
            r#"[[test]]
name = "empty byte"
selector = "936fc730"
args = [32, 0]
revert = "5aed9cff"

[[test]]
name = "first byte"
selector = "936fc730"
args = [32, 1, "0x4200000000000000000000000000000000000000000000000000000000000000"]
returns = [66]

[[test]]
name = "empty digest"
selector = "1b27a36f"
args = [32, 0]
returns = ["0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"]

[[test]]
name = "items"
selector = "b0367821"
args = [32, 2, 42, 0]
returns = [2]

[[test]]
name = "missing word"
selector = "b0367821"
args = [32, 1]
revert = ""
"#,
        ),
    ] {
        tarn(root, &["init", name, "--local"], true);
        let dir = root.join(name);
        let manifest = dir.join("Tarn.toml");
        let mut config = fs::read_to_string(&manifest).unwrap();
        config.truncate(config.find("[[test]]").unwrap());
        assert!(!config.contains("signatures"));
        config = config.replace("entry = \"add\"", "");
        fs::write(manifest, config + tests).unwrap();
        let main = dir.join("src/Main.lean");
        fs::write(&main, source).unwrap();
        let run = |args: &[&str]| tarn(&dir, args, true);
        run(&["check"]);
        let log = run(&["test"]);
        assert!(!dir.join("out/bundle.json").exists());
        run(&["build", "--fast"]);
        let profile = run(&["test", "--profile"]);
        let proof = run(&["build", "--proof-only"]);
        assert!(proof.contains("Tarn.Outcome.of (contract.entry cd.toCall)"));
        let statements = fs::read_to_string(dir.join("src/Statements.lean")).unwrap();
        assert!(statements.contains("theorem encodedCall"), "{statements}");
        assert!(
            statements.contains("layoutsOK _root_.contract.entry.methods = true := by decide +kernel"),
            "{statements}"
        );
        assert!(!dir.join("out/bundle.json").exists());
        if name == "routes" {
            assert!(
                log.lines().any(|line| line.contains("PASS  empty byte") && line.ends_with("→ revert with BadLength()")),
                "{log}"
            );
            run(&["build", "--proof-only"]);
            let sol = fs::read_to_string(dir.join("out/routes.sol")).unwrap();
            for method in [
                "first(bytes calldata",
                "digest(bytes calldata",
                "items(uint256[] calldata",
            ] {
                assert!(sol.contains(method), "{sol}");
            }
        } else {
            assert!(profile.contains("src/Main.lean:7  loop"), "{profile}");
        }
        assert!(run(&["audit"]).contains("[propext, Quot.sound]"));
        if name == "mix" {
            let negative = r#"import Tarn.Prelude
open Tarn.Prelude
def contract (cd : Call) : May (List Word) := kernel_do
  let a := zeros 3
  let n := a[arg0 cd]
  let b := zeros n
  return [b[0]]
"#;
            fs::write(&main, negative).unwrap();
            // An array load fits a word, but allocation needs the tighter layout bound.
            run(&["check"]);
            let why = tarn(&dir, &["build", "--fast"], false);
            for msg in [
                "[E006]",
                "src/Main.lean:6",
                "array length is below 2^32",
                "How to fix:",
                "require! n < 4294967296",
            ] {
                assert!(why.contains(msg), "{why}");
            }
            for guard in ["n < 4096", "n <= 4095"] {
                fs::write(
                    &main,
                    negative.replace("  let b", &format!("  require! {guard}\n  let b")),
                )
                .unwrap();
                run(&["build", "--fast"]);
                run(&["build", "--proof-only"]);
            }
            let load_loop = mix.replace("  require! n < 8", "  let n := (zeros 3)[x]");
            fs::write(&main, load_loop).unwrap();
            run(&["build", "--fast"]);
            run(&["build", "--proof-only"]);
            // Ordinary Nat addition can overflow even when the load itself fits.
            fs::write(
                &main,
                r#"import Tarn.Prelude
open Tarn

def contract (x : Nat) : May (List Nat) := kernel_do
  let n := (Array.replicate 3 0)[x]!
  let mut a := Array.replicate 9 0
  for j in [0:n + 1] do
    a := a.set! j x
  return [a[0]!, a[1]!]
"#,
            )
            .unwrap();
            let why = tarn(&dir, &["build", "--fast"], false);
            for msg in [
                "src/Main.lean:7",
                "for j in [0:n + 1]",
                "unbounded Nat arithmetic",
                "How to fix:",
            ] {
                assert!(why.contains(msg), "{why}");
            }
            fs::write(
                &main,
                r#"import Tarn.Prelude
open Tarn.Prelude
structure Result where
  count : Word
  value : Word
@[external "length(uint256 len)(uint256 count, uint256 value)"]
def length (len : Word) : May Result := kernel_do
  require! len < 4096
  let mut a := zeros len
  a[0] := 3
  return ⟨a.size, a[0]⟩
"#,
            )
            .unwrap();
            run(&["build", "--fast"]);
            run(&["build", "--proof-only"]);
        } else {
            fs::write(
                dir.join("src/Extra.lean"),
                r#"import Tarn.Prelude
open Tarn.Surface
@[external "verify(bytes pk, bytes msg, bytes sig)(bool ok)"]
def verify [CallCtx] (pk msg sig : CallBytes) : May Bool := kernel_do
  if pk.len = 0 then throw []
  if sig.len = 0 then throw []
  return Tarn.wadd (pk.byteAt 0).val msg.len == (sig.byteAt 0).val
"#,
            )
            .unwrap();
            fs::write(&main, "import Extra\n").unwrap();
            run(&["build", "--fast"]);
            run(&["build", "--proof-only"]);
            let spans = fs::read_to_string(dir.join("src/Export.source")).unwrap();
            assert!(spans.contains("abi src/Extra.lean:3"), "{spans}");
            fs::write(
                &main,
                routes.replace("uint256 count)", "uint256 count, uint256 other)"),
            )
            .unwrap();
            let why = tarn(&dir, &["build", "--fast"], false);
            assert!(why.contains("[E003]") && why.contains("ABI declares 2 result words")
                && why.contains("function returns 1 word"), "{why}");
        }
    }
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn guarded_throwing_frames_and_loops() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(
        dir.join("src/Main.lean"),
        r#"import Tarn.Prelude
open Tarn Tarn.Surface

@[internal] def checkedStep (x : Nat) : May Nat := kernel_do
  require! x != 0, panicPayload 0x11
  return wadd x 1

@[internal] def checkOnly (x : Nat) : May Unit := kernel_do
  require! x != 0, [77]

def contract (mode x : Nat) : May (List Nat) := kernel_do
  if mode == 4 then checkOnly x
  if mode == 5 then
    for i in [0:2] do require! x != i
  let mut y := x
  for i in [0:2] do
    for j in [0:2] do
      require! x != wadd 10 j
    if mode == 1 then
      y ← checkedStep y
    else
      if mode == 2 then
        for j in [0:2] do
          require! x != j, [42]
          y := wadd y (wadd i j)
  if mode == 3 then revert! [7]
  return [y]
"#,
    )
    .unwrap();
    fs::write(
        dir.join("Tarn.toml"),
        format!(
            r#"name = "guards"
tarn_path = "{}"
[[test]]
name = "top-level check-only frame fails"
selector = "00000000"
args = [4,0]
revert = "4d"
[[test]]
name = "top-level loop fails"
selector = "00000000"
args = [5,1]
revert = ""
[[test]]
name = "all guards skipped"
selector = "00000000"
args = [0,0]
returns = [0]
[[test]]
name = "frame fails"
selector = "00000000"
args = [1,0]
revert = "4e487b710000000000000000000000000000000000000000000000000000000000000011"
[[test]]
name = "frame succeeds and inner loop skipped"
selector = "00000000"
args = [1,1]
returns = [3]
[[test]]
name = "second inner turn fails"
selector = "00000000"
args = [2,1]
revert = "2a"
[[test]]
name = "inner loop succeeds"
selector = "00000000"
args = [2,2]
returns = [6]
[[test]]
name = "unconditional inner loop fails"
selector = "00000000"
args = [0,11]
revert = ""
[[test]]
name = "explicit revert"
selector = "00000000"
args = [3,0]
revert = "07"
"#,
            env!("CARGO_MANIFEST_DIR")
        ),
    )
    .unwrap();
    tarn(dir, &["build", "--fast"], true);
    let frames = fs::read_to_string(dir.join("src/Export.frames")).unwrap();
    assert!(
        frames.contains("checkedStep") && frames.contains("checkOnly"),
        "{frames}"
    );
    assert!(tarn(dir, &["test"], true).contains("9 passed"));
    assert!(tarn_command(dir, &["audit"], true).contains("kernel replay passed"));
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn conditional_array_turns() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(
        dir.join("src/Main.lean"),
        r#"import Tarn.Prelude
open Tarn Tarn.Prelude

@[internal] def update (x : Nat) : May Nat := kernel_do
  let mut a := zeros 3
  let mut y := x
  for i in [0:3] do
    if y == i then
      a[i] := 9
      y := y + 2
    else
      a[i] := y
      y := y + 1
  if x == 0 then a[2] := 7
  return a[0]! + a[2]! + y

def contract (x : Nat) : May (List Nat) := kernel_do
  let mut b := zeros 2
  let y ← update x
  if x == 0 then
    b[0] := y
  else
    b[1] := y
  for i in [0:2] do b[i] := b[i]! + i
  return [b[0]!, b[1]!]
"#,
    )
    .unwrap();
    fs::write(
        dir.join("Tarn.toml"),
        format!(
            r#"name = "turns"
tarn_path = "{}"
[[test]]
name = "first arm changes the condition"
selector = "00000000"
args = [0]
returns = [20,1]
[[test]]
name = "second arm"
selector = "00000000"
args = [1]
returns = [0,9]
"#,
            env!("CARGO_MANIFEST_DIR")
        ),
    )
    .unwrap();
    tarn(dir, &["build", "--fast", "--verify-ir"], true);
    assert!(tarn(dir, &["test"], true).contains("2 passed"));
    tarn(dir, &["audit"], true);
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn conditional_array_allocations() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(
        dir.join("src/Main.lean"),
        r#"import Tarn.Prelude
open Tarn Tarn.Surface

def allocate (x : Nat) : May (List Nat) := kernel_do
  let mut a := Array.replicate 1 0
  if x == 1 then
    a := Array.replicate 3 1
  else
    a := Array.replicate 2 2
  return [a[0]!, a.size]
"#,
    )
    .unwrap();
    fs::write(
        dir.join("Tarn.toml"),
        format!(
            r#"name = "allocation"
entry = "allocate"
tarn_path = "{}"
[[test]]
name = "three ones"
selector = "00000000"
args = [1]
returns = [1, 3]
[[test]]
name = "two twos"
selector = "00000000"
args = [0]
returns = [2, 2]
"#,
            env!("CARGO_MANIFEST_DIR")
        ),
    )
    .unwrap();
    tarn(dir, &["build", "--fast", "--verify-ir"], true);
    assert!(tarn(dir, &["test"], true).contains("2 passed"));
    tarn(dir, &["audit"], true);
}

// A closed function declared after a calldata reader moves before it.
// Keep both results, then read the caller's array after the nested loop.
#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn borrowed_array_results() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(
        dir.join("src/Main.lean"),
        r#"import Tarn.Prelude
open Tarn Tarn.Prelude

@[internal] def localWord (cd : Call) : Word := cd 4 + 1

@[internal] def sumPair (p : Array Nat) (n : Word) : May (Nat × Nat) := kernel_do
  let mut x := 0
  for i in [0:(n &&& 3)] do
    x := x + p[i]!
  return (x,p[1]!)

def check (cd : Call) : May (List Nat) := kernel_do
  let a := localWord cd
  let n := 4
  let mut p := zeros n
  for i in [0:(cd 36 &&& 3)] do
    p[i] := a + 2*i
  let (x,y) ← sumPair p (cd 36)
  let table : Array Nat := #[5,11,21,27,33,42,88,127]
  return [x,y,p[0]!,table[cd 4]!,table[cd 36]!]
"#,
    )
    .unwrap();
    fs::write(
        dir.join("tarn.toml"),
        format!(
            r#"name = "check"
entry = "check"
tarn_path = "{}"
[[test]]
name = "borrow"
selector = "01020304"
args = [4,2]
returns = [12,7,5,33,21]
"#,
            env!("CARGO_MANIFEST_DIR")
        ),
    )
    .unwrap();
    tarn(dir, &["build", "--fast"], true);
    tarn(dir, &["test", "--profile"], true);
    let frames = fs::read_to_string(dir.join("src/Export.frames")).unwrap();
    assert_eq!(frames, "sumPair\nlocalWord");
    assert!(tarn(dir, &["build", "--proof-only"], true).contains("[propext, Quot.sound]"));

    // Relocation can give two reads of the same graph node distinct ROM
    // offsets. Duplicate the image and repoint just the first PUSH2.
    let path = dir.join("out/check.hex");
    let hex = fs::read_to_string(&path).unwrap();
    let table = "050b151b212a587f";
    let code = hex.trim().strip_suffix(table).unwrap();
    let old = format!("61{:04x}01", code.len() / 2);
    let new = format!("61{:04x}01", (code.len() + table.len()) / 2);
    assert_eq!(code.matches(&old).count(), 2);
    let relocated = code.replacen(&old, &new, 1);
    fs::write(path, format!("{relocated}{table}{table}")).unwrap();
    assert!(tarn(dir, &["build", "--proof-only"], true).contains("[propext, Quot.sound]"));
}

// The caller keeps the payload region, but drops its header from the
// callee view. The satellite needs the cursor after both slots. Its own
// scratch array must be dead after it returns the updated input.
#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn satellite_with_private_scratch() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(
        dir.join("src/Main.lean"),
        r#"import Tarn.Prelude
open Tarn Tarn.Prelude

@[internal] def pair (x y : Word) : Word := x + y

-- Carry bounds through a loop and a nested call while the scratch
-- layout is active. Only the word result escapes.
@[internal] def collect (cd : Call) (n : Word) : May Nat := kernel_do
  let mut t := zeros 8
  t[0] := cd 4
  for i in [0:(n &&& 7)] do
    t[i] := cd 4 + i
  return pair t[0]! t[1]!

@[internal] def work (p t : Array Nat) : May (Array Nat) := kernel_do
  let mut t := t
  for i in [0:(p.size &&& 7)] do
    t[i] := p[i]! + 1
  return t

@[internal] def transform (p : Array Nat) : May (Array Nat) := kernel_do
  let t ← work p (zeros 8)
  return p.set! 0 (t[0]! + t[1]!)

def check (cd : Call) : May (List Nat) := kernel_do
  let mut p := zeros 4
  for i in [0:(cd 36 &&& 7)] do
    p[i] := cd 4 + i
  let x ← collect cd (cd 36)
  p ← transform p
  return [p[0]!, p[1]!, x]
"#,
    )
    .unwrap();
    fs::write(
        dir.join("tarn.toml"),
        format!(
            r#"name = "check"
entry = "check"
tarn_path = "{}"
[build]
split = "auto"
max_proof_weight = 200
[[test]]
name = "scratch"
selector = "01020304"
args = [4,2]
returns = [11,5,9]
"#,
            env!("CARGO_MANIFEST_DIR")
        ),
    )
    .unwrap();
    assert!(tarn(dir, &["build", "--fast"], true).contains("sat_0"));
    assert!(tarn(dir, &["test", "--profile"], true).contains("1 STATICCALL"));
    let proof = tarn(dir, &["build", "--proof-only"], true);
    assert!(proof.contains("codeAt") && proof.contains("[propext, Quot.sound]"));
    assert!(tarn(dir, &["audit"], true).contains("kernel replay passed"));
}

// Force a cut by proof weight. The call reads the second live word and
// Main reads the first after the call, including on the precompile paths.
#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn cold_boundaries() {
    let temp = tempfile::tempdir().unwrap();
    for (name, expr, answer) in [
        ("power", "modexp cd x 5 17", "7"),
        (
            "digest",
            "sha256 cd (Tarn.wordBytes x)",
            "0xd9147961436944f43cd99d28b2bbddbf452ef872b30c8279e255e7daafc7f948",
        ),
        ("recover", "ecrecover cd x 0 0 0", "2"),
        ("pverify", "p256Verify cd x 0 0 0 0", "2"),
        (
            "slice",
            "Tarn.keccakBytes cd (calldataSlice cd 68 32) + x",
            "0xbeced09521047d05b8960b7e7bcc1d1292cf3e4b2a6b63f48335cbde5f7545d7",
        ),
        (
            "masked",
            "Tarn.keccakBytes cd (calldataSlice cd 68 (x &&& 31)) + x",
            "0x800d501693feda2226878e1ec7869eef8919dbc5bd10c2bcd031b94d73492865",
        ),
        ("transform", "", "15"),
        ("fixed", "", "15"),
    ] {
        tarn(temp.path(), &["init", name, "--local"], true);
        let dir = temp.path().join(name);
        let array = matches!(name, "transform" | "fixed");
        let slice = matches!(name, "slice" | "masked");
        let precompile = matches!(name, "power" | "digest" | "recover" | "pverify");
        let helper = if array {
            "def cold (raw : Array Word) : Array Word := raw.set! 0 (raw[1]! * 5)".to_string()
        } else if precompile {
            // A direct REVERT pins a frame locally. Send the input through
            // a scalar satellite large enough to force a cut, then perform
            // the fallible call in Main while the array remains live.
            let additions: String = (1..=48).map(|i| format!("  let x := x + {i}\n")).collect();
            format!("def cold (x : Word) : Word :=\n{additions}  x - 1176")
        } else if slice {
            format!("def cold (cd : Call) (x : Word) : May Word := kernel_do\n  return {expr}")
        } else {
            format!("def cold (cd : Call) (x : Word) : Word := {expr}")
        };
        let call = if array { "" } else { "(cd : Call) " };
        let size = if name == "transform" { "b" } else { "9" };
        let result = if array {
            "buf := cold buf\n  return buf[0]".to_owned()
        } else if precompile {
            format!("let x := cold buf[1]\n  match {expr} with\n  | none => throw []\n  | some w => return w + buf[0]")
        } else if slice {
            "return (← cold cd buf[1]) + buf[0]".to_owned()
        } else {
            "return cold cd buf[1] + buf[0]".to_owned()
        };
        let source = format!(
            r#"import Tarn.Prelude
open Tarn.Prelude
@[internal] {helper}
@[external "add(uint256 a, uint256 b)(uint256 result)"]
def add {call}(a b : Word) : May Word := kernel_do
  require! b < 8
  let mut buf := zeros {size}
  for i in [0:b] do
    buf[i] := a + i
  {result}
"#
        );
        fs::write(dir.join("src/Main.lean"), source).unwrap();
        let manifest = dir.join("Tarn.toml");
        let mut text = fs::read_to_string(&manifest).unwrap();
        text.truncate(text.find("[[test]]").unwrap());
        let weight = if precompile { 200 } else if name == "transform" { 100 } else { 90 };
        let args = match name {
            "masked" => {
                r#"2,7,"0xabcdef0000000000000000000000000000000000000000000000000000000000""#
            }
            "slice" => "2,7,42",
            _ => "2,7",
        };
        text.push_str(&format!(
            r#"[build]
max_proof_weight = {weight}
[[test]]
name = "cold call"
selector = "771602f7"
args = [{args}]
returns = ["{answer}"]
"#
        ));
        if name == "transform" {
            text.push_str(
                r#"[[test]]
name = "empty"
selector = "771602f7"
args = [2,0]
returns = [0]
"#,
            );
        }
        fs::write(&manifest, &text).unwrap();
        assert!(tarn(&dir, &["build", "--fast"], true).contains("sat_0"));
        let profile = tarn(&dir, &["test", "--profile"], true);
        assert!(profile.contains("2600 gas (call overhead)"));
        let proof = tarn(&dir, &["build", "--proof-only"], true);
        assert!(proof.contains("codeAt") && proof.contains("[propext, Quot.sound]"));
        if name == "power" {
            let missed = text
                .replace("2,7", "2,8")
                .replace("returns = [\"7\"]", "revert = \"\"");
            fs::write(&manifest, missed).unwrap();
            tarn(&dir, &["build", "--fast"], true);
            assert!(tarn(&dir, &["test", "--profile"], true).contains("unexecuted cut Main → cold"));
        }
    }
}

/// `--allow-oversize` builds and measures what no chain deploys. The bytes stay
/// out of every command that speaks of a deployed contract.
#[test]
#[ignore = "release tool, Lean and revm"]
fn code_over_the_size_limit_is_for_measuring_only() {
    // Arrange: 812 constants of 32 bytes each, in one contract.
    let temp = tempfile::tempdir().unwrap();
    let (stages, width) = (14, 58);
    tarn(temp.path(), &["init", "big", "--local"], true);
    let dir = temp.path().join("big");
    let mut source = String::from("import Tarn.Prelude\nopen Tarn.Prelude\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 65536\n");
    for i in 0..stages {
        source.push_str(&format!("@[internal] def cold{i} (x : Word) : Word :=\n"));
        for j in 0..width {
            source.push_str(&format!("  let x := (x * 3) ^^^ 0x4{:063x}\n", i * width + j));
        }
        source.push_str("  x\n");
    }
    source.push_str("@[external \"add(uint256 a, uint256 b)(uint256 result)\"]\ndef add (a b : Word) : May Word := kernel_do\n  require! b < 4096\n  let mut x := a + b\n");
    (0..stages).for_each(|i| source.push_str(&format!("  x := cold{i} x\n")));
    source.push_str("  return x\n");
    fs::write(dir.join("src/Main.lean"), source).unwrap();
    let manifest = dir.join("Tarn.toml");
    let mut text = fs::read_to_string(&manifest).unwrap();
    text.truncate(text.find("[[test]]").unwrap());
    text.push_str("[build]\nsplit = \"never\"\n[[test]]\nname = \"bound\"\nselector = \"771602f7\"\nargs = [2, 4096]\nrevert = \"\"\n");
    fs::write(&manifest, text).unwrap();
    let out = dir.join("out");
    let has = |name: &str| out.join(name).exists();

    // Act and assert: a refusal without the flag, and one contract with it.
    assert!(tarn(&dir, &["build", "--fast"], false).contains("EIP-170"));
    let log = tarn(&dir, &["build", "--fast", "--allow-oversize"], true);
    assert!(log.contains("over EIP-170, not deployable"), "{log}");
    let code = fs::read_to_string(out.join("big.hex")).unwrap();
    assert!(code.trim().len() / 2 > 24576);
    assert!(has("big.abi.json") && has("IBig.sol"));
    for name in ["big.creation.hex", "BigDeploy.sol", "big.sol", "BigCodes.sol"] {
        assert!(!has(name), "{name} deploys the code");
    }
    tarn(&dir, &["test", "--allow-oversize"], true);
    assert!(tarn(&dir, &["test", "--profile", "--allow-oversize"], true).contains("over EIP-170"));

    // Every other command refuses the same bytes, from the build or given.
    fs::write(dir.join("deployed.hex"), &code).unwrap();
    for args in [
        &["test"][..], &["test", "--profile"], &["build", "--proof-only"], &["audit"], &["audit", "deployed.hex"], &["deploy"],
    ] {
        let log = tarn(&dir, args, false);
        assert!(log.contains("EIP-170"), "{args:?}\n{log}");
    }
    for args in [&["audit", "--allow-oversize"][..], &["audit", "deployed.hex", "--allow-oversize"], &["deploy", "--allow-oversize"]] {
        let (code, log) = refused(&dir, args);
        assert_eq!(code, Some(2), "{args:?}\n{log}");
        assert!(log.contains("--allow-oversize is for 'tarn build' and 'tarn test' only"), "{args:?}\n{log}");
    }
    // The cache of the build with the flag serves none without it.
    assert!(tarn(&dir, &["build", "--fast"], false).contains("EIP-170"));
}

// Hundreds of distinct PUSH32 constants keep the unsplit layout above
// EIP-170 even with the optimizer enabled. The hot loop is in the ABI entry.
fn auto_partition(root: &Path, name: &str) {
    tarn(root, &["init", name, "--local"], true);
    let dir = root.join(name);
    let array = name == "arrayhash";
    // Stress large relocations once. Use a low byte cap for the array/hash
    // proof so the verifier need not replay thousands of identical steps.
    let (stages, width) = if array { (6, 9) } else { (34, 58) };
    let mut source = String::from(
        r#"import Tarn.Prelude
open Tarn.Prelude
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536
"#,
    );
    let param = if array { "(cd : Call) " } else { "" };
    if !array {
        source.push_str("@[internal] def hot (x i : Word) := x * 5 + i\n");
    }
    for i in 0..stages {
        source.push_str(&format!(
            "@[internal] def cold{i} {param}(x : Word) : Word :=\n"
        ));
        for j in 0..width {
            source.push_str(&format!(
                "  let x := (x * 3) ^^^ 0x4{:063x}\n",
                i * width + j
            ));
        }
        source.push_str(if array {
            "  Tarn.keccak cd [x]\n"
        } else {
            "  x\n"
        });
    }
    source.push_str(if array {
        r#"@[external "add(uint256 a, uint256 b)(uint256 result)"]
def add (cd : Call) (a b : Word) : May Word := kernel_do
  require! b < 9
  let mut buf := zeros 9
  for i in [0:b] do
    buf[i] := a + i
  let mut x := buf[1]
"#
    } else {
        r#"@[external "add(uint256 a, uint256 b)(uint256 result)"]
def add (a b : Word) : May Word := kernel_do
  require! b < 4096
  let mut x := a
  for i in [0:b] do
    x := hot x i
"#
    });
    let call = if array { "cd " } else { "" };
    for i in 0..stages {
        source.push_str(&format!("  x := cold{i} {call}x\n"));
    }
    source.push_str(if array {
        "  return x + buf[0]\n"
    } else {
        "  return x\n"
    });
    fs::write(dir.join("src/Main.lean"), source).unwrap();
    let expected = if array {
        "0xedf4cc6f2d50e040426426bc8cd7b20002c34a4dc8aca749dbd3ac5237877ce4"
    } else {
        "0xe5d29a04a3c9846564df12e843c89f12c27dfd7b68388b1e8cbd3793bbda620e"
    };
    let cap = if array { "max_module_bytes = 1100" } else { "" };
    let manifest = dir.join("Tarn.toml");
    let mut text = fs::read_to_string(&manifest).unwrap();
    text.truncate(text.find("[[test]]").unwrap());
    text.push_str(&format!(
        r#"[build]
split = "auto"
# The fixture declares every cut with @[internal]. Keep the ABI entry in Main.
frames = []
{cap}
[[test]]
name = "eight"
selector = "771602f7"
args = [2, 8]
returns = ["{expected}"]
"#
    ));
    if !array {
        fs::write(&manifest, text.replace("\"auto\"", "\"never\"")).unwrap();
        assert!(tarn(&dir, &["build", "--fast"], false).contains("EIP-170"));
    }
    fs::write(&manifest, text).unwrap();
    let build = if array {
        tarn(&dir, &["build", "--no-verify"], true)
    } else {
        tarn(&dir, &["build", "--fast"], true)
    };
    assert!(build.contains("PGO"));
    assert!(build.matches("Cut estimate ").count() >= 3, "{build}");
    let work = dir.join(".tarn");
    let out = work.join("out");
    let bundle: serde_json::Value =
        serde_json::from_slice(&fs::read(out.join("bundle.json")).unwrap()).unwrap();
    let limit = if array { 1100 } else { 24576 };
    let size = bundle["monolithic_bytes"].as_u64().unwrap();
    assert!(size > if array { 2 * limit } else { 70 * 1024 });
    let sats = bundle["satellites"].as_array().unwrap();
    assert!(sats.len() >= if array { 2 } else { 3 });
    assert!(
        array
            || bundle["main"]["functions"]
                .as_array()
                .unwrap()
                .iter()
                .any(|f| f == "hot")
    );
    for module in sats.iter().chain([&bundle["main"]]) {
        assert!(module["bytes"].as_u64().unwrap() <= limit);
    }
    let profile = tarn(&dir, &["test", "--profile"], true);
    assert!(profile.contains("STATICCALLs"));
    // Keep full large-bundle replay available for stress runs.
    if array || std::env::var_os("TARN_SMOKE_LARGE_PROOF").is_some() {
        let audit = tarn(&dir, &["audit"], true);
        assert!(audit.contains("codeAt") && audit.contains("Tarn.Outcome.of (add.entry cd.toCall)"));
        assert!(audit.contains("kernel replay passed"));
        let sat = out.join("sat_0.hex");
        let original = fs::read_to_string(&sat).unwrap();
        fs::write(&sat, format!("fe{}", &original[2..])).unwrap();
        assert!(tarn(&dir, &["audit"], false).contains("satellite code hash changed"));
        fs::write(sat, original).unwrap();
    }

    // Run the original Lean function and the generated deployment script
    // independently, comparing each to the manifest answer.
    let eval = if array {
        "add ⟨fun _ => 0,0,0,{hash := Tarn.ABI.keccak256}⟩ 2 8"
    } else {
        "add 2 8"
    };
    fs::write(
        work.join("Compare.lean"),
        format!(
            r#"import Export
#eval show IO Unit from do
  match {eval} with
  | .ok w => unless w == {expected} do throw (IO.userError "wrong result")
  | .error _ => throw (IO.userError "reverted")
"#
        ),
    )
    .unwrap();
    assert!(Command::new("lake")
        .args(["env", "lean", "Compare.lean"])
        .current_dir(&work)
        .status()
        .unwrap()
        .success());
    fs::create_dir_all(work.join("test")).unwrap();
    fs::write(
        work.join("test/Bundle.t.sol"),
        format!(
            r#"// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.20;
import "../out/Deploy.s.sol";
interface IEntry {{ function add(uint256, uint256) external view returns (uint256); }}
contract BundleTest {{
    function testBundle() external {{
        address main = new Deploy().run();
        require(IEntry(main).add(2, 8) == {expected});
    }}
}}
"#
        ),
    )
    .unwrap();
    let result = Command::new("forge")
        .args(["test", "--root", "."])
        .current_dir(&work)
        .output()
        .unwrap();
    let log = String::from_utf8_lossy(&result.stdout);
    assert!(
        result.status.success() && log.contains("testBundle()"),
        "{log}\n{}",
        String::from_utf8_lossy(&result.stderr)
    );
    print!("{log}");
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn rejection_scan() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    let source = r#"import Tarn.Prelude
open Tarn.Prelude

def scan (cd : Call) : May (List Word) := kernel_do
  let n := arg0 cd
  require! n < 257
  let mut sum := 0
  for i in [0:n] do
    let x := argWord cd (i + 1)
    if x = 0 then break
    if x >= 128 then throw [0x42]
    sum := sum + x
  return [sum]
"#;
    let manifest = format!(
        r#"name = "scan"
entry = "scan"
tarn_path = "{}"
[[test]]
name = "all"
selector = "00000000"
args = [3, 1, 2, 3]
returns = [6]
[[test]]
name = "break before rejection"
selector = "00000000"
args = [3, 1, 0, 255]
returns = [1]
[[test]]
name = "reject before break"
selector = "00000000"
args = [3, 1, 255, 0]
revert = "42"
"#,
        env!("CARGO_MANIFEST_DIR")
    );
    for guard in [false, true] {
        let (program, cases) = if guard {
            (
                source.replace("if x >= 128 then throw [0x42]", "require! x < 128"),
                manifest.replace("revert = \"42\"", "revert = \"\""),
            )
        } else {
            (source.to_owned(), manifest.clone())
        };
        fs::write(dir.join("src/Main.lean"), program).unwrap();
        fs::write(dir.join("Tarn.toml"), cases).unwrap();
        tarn(dir, &["build", "--no-verify"], true);
        tarn(dir, &["build", "--proof-only"], true);
        let proof = fs::read_to_string(dir.join("src/Artifact.lean")).unwrap();
        assert!(proof.contains("turnJump_to"));
        tarn(dir, &["audit", "out/scan.hex"], true);
    }
}

#[test]
#[ignore = "requires Lake, the pinned Lean toolchain, and Forge"]
fn large_project() {
    let temp = tempfile::tempdir().unwrap();
    auto_partition(temp.path(), "large");
}

#[test]
#[ignore = "requires Lake, the pinned Lean toolchain, and Forge"]
fn array_hash_partition() {
    auto_partition(tempfile::tempdir().unwrap().path(), "arrayhash");
}

#[test]
#[ignore = "requires Lake, the pinned Lean toolchain, and Forge"]
fn projects() {
    typed_projects(tempfile::tempdir().unwrap().path());
}

// Give each project its own test so a failure leaves the other proofs running.
mod projects {
    use super::*;

    macro_rules! project {
        ($name:ident, $source:expr, $proof:literal) => {
            #[test]
            #[ignore = "requires Lake, the pinned Lean toolchain, and Forge"]
            fn $name() {
                check(stringify!($name), $source, $proof);
            }
        };
    }

    project!(dynamic, DYNAMIC, "low");
    project!(array, ARRAY, "low");
    project!(field, FIELD, "wit");
    project!(router, ROUTER, "plan");
    project!(guard, GUARDED, "low");
    project!(records, RECORD, "low");

    fn check(name: &str, source: &str, proof: &str) {
        let temp = tempfile::tempdir().unwrap();
        tarn(temp.path(), &["init", name, "--local"], true);
        let dir = temp.path().join(name);
        let run = |args: &[&str]| tarn(&dir, args, true);
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 2);
        tarn(temp.path(), &["init", name, "--local"], false);
        let manifest = dir.join("Tarn.toml");
        let mut cases = fs::read_to_string(&manifest).unwrap();
        // These replacements for the starter have no ABI to resolve by name.
        if matches!(name, "field" | "array" | "guard") {
            cases = cases.replace("fn = \"add\"", "selector = \"771602f7\"");
        }
        if name == "router" {
            assert_eq!(
                fs::read_to_string(dir.join("src/Main.lean")).unwrap(),
                include_str!("tx-init/Main.lean")
            );
            run(&["check"]);
        }
        fs::write(dir.join("src/Main.lean"), source).unwrap();
        if name == "dynamic" {
            cases.truncate(cases.find("[[test]]").unwrap());
            cases.push_str(DYNAMIC_CASES);
        } else if name == "field" {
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
        if name == "router" {
            let status = run(&["doctor"]);
            for check in [
                "elan",
                "Lean (version",
                "lean-toolchain",
                "Lake",
                "cargo",
                "forge",
                "Tarn library",
            ] {
                assert!(status.contains(check), "{status}");
            }
            cases.push_str(
                r#"
[[test]]
name = "wraps at 256 bits"
selector = "771602f7"
args = ["0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff", 1]
returns = [0]
"#,
            );
            cases.insert_str(0, "proof_split_segments = 1\n");
        }
        match name {
            "records" => {
                cases.insert_str(
                    0,
                    "signatures = [\"add(uint256 a, uint256 b)(uint256 result)\"]\n",
                );
                fs::write(dir.join("src/Field.lean"), HELPERS).unwrap();
                cases.push_str(
                    r#"
[[test]]
name = "too large"
selector = "771602f7"
args = [8, 0]
revert = "12345678"
"#,
                );
            }
            "array" => cases.insert_str(0, "proof_split_segments = 2\n"),
            "router" => cases.push_str(
                r#"
[[test]]
name = "else branch"
fn = "diff"
args = [9, 3]
returns = [6]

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
            _ => {}
        }
        fs::write(&manifest, &cases).unwrap();
        run(&["build", "--fast"]);
        let expected = if name == "field" {
            "500 runs"
        } else {
            "200 runs"
        };
        let built = run(&["build", "--no-verify"]);
        assert!(built.contains(expected));
        let base = dir.join("out").join(name);
        assert!(base.with_extension(proof).exists());
        if name == "array" {
            // The measured placement prices all calls of a frame together.
            assert_eq!(form(&dir, name)["inline"], "squarePlus");
            let graph = fs::read_to_string(dir.join("src/Planned.graph")).unwrap();
            assert!(!graph.contains("wcall"));
        }
        let hex = base.with_extension("hex");
        let runtime = fs::read_to_string(&hex).unwrap();
        assert!(!dir.join("out/bundle.json").exists());
        let tests = if name == "dynamic" {
            let log = run(&["test", "--fuzz", "96"]);
            assert!(log.contains("96 passed · Lean vs revm"));
            assert!(log.contains("→ revert with 0x12345678"));
            let abi: serde_json::Value =
                serde_json::from_slice(&fs::read(base.with_extension("abi.json")).unwrap())
                    .unwrap();
            for (i, ty) in ["bytes", "uint256[]", "bytes32[]"].iter().enumerate() {
                assert_eq!(abi[i]["inputs"][0]["type"], *ty);
            }
            log
        } else {
            run(&["test"])
        };
        assert!(tests.contains("PASS") && tests.contains(" gas)"));
        assert_eq!(fs::read_to_string(&hex).unwrap(), runtime);
        let report = run(&["test", "--profile"]);
        // Profile retains the negative tests. PGO excludes them when
        // there is at least one successful call.
        let mut returns = report
            .lines()
            .filter_map(|line| {
                let (_, tail) = line.split_once(" · ")?;
                tail.strip_suffix(" gas (return)")?.parse::<u64>().ok()
            })
            .peekable();
        let total = if returns.peek().is_some() {
            returns.sum::<u64>()
        } else {
            report
                .split_once("Total gas ")
                .unwrap()
                .1
                .split_whitespace()
                .next()
                .unwrap()
                .parse()
                .unwrap()
        };
        assert!(
            built.contains(&format!("Measured revm gas {total} total")),
            "{built}\n{report}"
        );
        assert!(built.contains("passing candidates"));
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
        if name == "records" || name == "router" {
            let fuzz = run(&["test", "--fuzz", "32"]);
            assert!(
                fuzz.contains("32 passed · Lean vs revm")
                    && fuzz.matches("gas min / avg / max").count() == 2
            );
            if name == "records" {
                assert!(tests.contains("→ revert with 0x12345678"), "{tests}");
                assert!(report.contains("revert 0x12345678 at src/Field.lean:15"), "{report}");
                for (line, count) in [(20, 2), (23, 2), (24, 4)] {
                    assert!(
                        report
                            .lines()
                            .any(|s| s.contains(&format!("src/Field.lean:{line}  loop"))
                                && s.contains(&format!("{count} completed iterations"))),
                        "{report}"
                    );
                }
                // Attribute all helpers, including those retained as
                // shared frames by the winning measured layout.
                assert!(report.contains("inlined bump · src/Field.lean:9"), "{report}");
                for helper in ["checkSize", "step"] {
                    assert!(report.contains(&format!("shared frame {helper} · "))
                        || report.contains(&format!("inlined {helper} · src/Field.lean:")), "{report}");
                }
                assert_eq!(
                    fuzz.lines().rev().take(3).collect::<Vec<_>>(),
                    run(&["test", "--fuzz", "32"])
                        .lines()
                        .rev()
                        .take(3)
                        .collect::<Vec<_>>()
                );
            }
        }
        let certificate = if name == "records" {
            run(&["build", "--proof-only"])
        } else {
            run(&["build", "--proof-only"])
        };
        let digest = Sha256::digest(evmrun::from_hex(&runtime));
        assert!(certificate.contains(&format!("{digest:x}")));
        assert!(certificate.contains("[propext, Quot.sound]"));
        assert!(certificate.contains("2 tamper checks passed"));
        if name == "router" {
            let parts = fs::read_to_string(dir.join("src/Artifact.modules")).unwrap();
            assert!(parts.lines().count() > 1);
        }
        if matches!(name, "router" | "field" | "dynamic") {
            let audit = match name {
                "router" => run(&["audit", "out/router.hex"]),
                "field" => run(&["audit", &format!("0x{runtime}")]),
                _ => run(&["audit"]),
            };
            for expected in [
                "Audit passed",
                "[propext, Quot.sound]",
                "Verified.bytecode",
                "2 tamper checks passed",
                "Statement SHA-256",
                &format!("{digest:x}"),
            ] {
                assert!(audit.contains(expected), "{audit}");
            }
            for file in ["Lang", "Plain", "Tx/Tree", "Machine", "Check", "Core"] {
                let hash = Sha256::digest(fs::read(format!("formal/Tarn/{file}.lean")).unwrap());
                assert!(audit.contains(&format!("{file}.lean SHA-256 {hash:x}")));
            }
        }
        if name == "records" || name == "router" {
            let abi: serde_json::Value =
                serde_json::from_slice(&fs::read(base.with_extension("abi.json")).unwrap())
                    .unwrap();
            assert_eq!(abi[0]["name"], "add");
            assert_eq!(abi[0]["inputs"][1]["type"], "uint256");
            if name == "router" {
                assert_eq!(abi[1]["name"], "mul");
            }
            let init =
                evmrun::from_hex(&fs::read_to_string(base.with_extension("creation.hex")).unwrap());
            let deployed = evmrun::World::new(&[]).create(&[0; 32], &init).unwrap();
            assert_eq!(deployed.code, evmrun::from_hex(&runtime));
            let mut input = evmrun::from_hex("771602f7");
            input.resize(68, 0);
            input[35] = 2;
            input[67] = 3;
            let out = evmrun::World::new(&deployed.code).call(&input);
            assert!(out.error.is_none() && out.output.len() == 32 && out.output[31] == 5);
            println!("Deployed {name} · verified runtime matches · add(2, 3) returned 5");
        }
        if name == "field" {
            fs::write(dir.join("src/Main.lean"), MIXED).unwrap();
            let mixed = cases.replace("Field.sum", "add");
            fs::write(
                &manifest,
                format!(
                    r#"{mixed}
[[test]]
name='reduce in both moduli'
selector='771602f7'
args=[18,18]
returns=[2]
"#
                ),
            )
            .unwrap();
            run(&["test", "--fuzz", "16"]);
        }
        if name == "records" {
            let sol = fs::read_to_string(base.with_extension("sol")).unwrap();
            for text in [
                "interface IRecords",
                "contract Records",
                "Verified.bytecode",
                "Lean entry add",
                &format!("{digest:x}"),
                &runtime,
            ] {
                assert!(sol.contains(text));
            }
            fs::write(
                dir.join("src/Field.lean"),
                HELPERS.replace("0x12345678", "0x12345679"),
            )
            .unwrap();
            assert!(tarn(&dir, &["test", "--profile"], false).contains("source or runtime changed"));
            let log = tarn(&dir, &["test"], false);
            assert!(log.contains("revert with 0x12345679") && log.contains("(src/Field.lean:15:"), "{log}");
        }
        if name == "array" {
            assert!(certificate.contains("GenArr (modules)"));
            let parts = fs::read_to_string(dir.join("src/Artifact.modules")).unwrap();
            assert!(parts.lines().count() > 1);
            for part in parts.lines() {
                assert!(dir
                    .join(format!("src/.lake/build/lib/lean/{part}.olean"))
                    .exists());
            }
            fs::write(
                dir.join("src/Main.lean"),
                ARRAY.replace("  if n ≥ 8 then throw []\n", ""),
            )
            .unwrap();
            assert!(tarn(&dir, &["test", "--profile"], false).contains("source or runtime changed"));
            let diagnostic = tarn(&dir, &["build", "--fast"], false);
            assert!(
                diagnostic.contains("src/Main.lean:9")
                    && diagnostic.contains("require! n < 4294967296"),
                "{diagnostic}"
            );
        }
        if name == "guard" {
            assert!(certificate.contains("GenArr (structured)"));
            let main = dir.join("src/Main.lean");
            run(&["build", "--fast"]);
            let report = run(&["test", "--profile"]);
            assert!(report.contains("src/Main.lean:10  guarded array write"));
            assert!(report.contains("src/Main.lean:11  guarded array read"));
            let bounded = GUARDED.replace("  let a :=", "  require! i < n\n  let a :=");
            fs::write(&main, bounded).unwrap();
            run(&["build", "--fast"]);
            let report = run(&["test", "--profile"]);
            assert!(!report.contains("guarded array"), "{report}");

            // Keep the early exit and the six-turn cascade on the same Lake project.
            fs::write(&main, FILL).unwrap();
            fs::write(
                &manifest,
                format!(
                    r#"{cases}
[[test]]
name='early return'
selector='771602f7'
args=[0,3]
returns=[7]
"#
                ),
            )
            .unwrap();
            run(&["test"]);
            fs::write(&main, CASCADE).unwrap();
            let sample = cases.split("[[test]]").next().unwrap();
            fs::write(
                &manifest,
                format!(
                    r#"proof_split_segments = 1
{sample}[[test]]
name='six turns'
selector='771602f7'
args=[2,3]
returns=[5]
"#
                ),
            )
            .unwrap();
            let build = run(&["build", "--no-verify"]);
            assert!(build.contains("Selected cascade (--cascade 1)"), "{build}");
            assert!(fs::read_to_string(base.with_extension("rewrite"))
                .unwrap()
                .starts_with("UNROLL\n"));
            run(&["build", "--proof-only"]);
            assert!(
                fs::read_to_string(dir.join("src/Artifact.modules"))
                    .unwrap()
                    .lines()
                    .count()
                    > 1
            );
            assert!(run(&["audit"]).contains("kernel replay passed"));
        }
        if name == "router" {
            run(&["build", "--proof-only"]);
            assert!(!dir.join("out/bundle.json").exists());
            forge_router(&dir);
            let mut flipped = evmrun::from_hex(&runtime);
            flipped[1] ^= 1;
            let corrupt = evmrun::to_hex(&flipped);
            fs::write(dir.join("deployed.hex"), &corrupt).unwrap();
            for input in ["deployed.hex", &format!("0x{corrupt}")] {
                let error = tarn(&dir, &["audit", input], false);
                assert!(
                    error.contains("runtime mismatch at byte 1") && !error.contains("Audit passed"),
                    "{error}"
                );
            }
            assert_eq!(fs::read_to_string(&hex).unwrap(), runtime);
            let theorem = dir.join("src/Statements.lean");
            let original = fs::read_to_string(&theorem).unwrap();
            fs::write(&theorem, original.replace(&runtime, &corrupt)).unwrap();
            assert!(tarn(&dir, &["audit"], false).contains("runtime mismatch at byte 1"));
            fs::write(&theorem, original.replace("#print axioms bytecode", "")).unwrap();
            assert!(tarn(&dir, &["audit"], false).contains("differs from the generated proof"));
            fs::write(&theorem, original).unwrap();
            let extra = dir.join("src/Unused.lean");
            for source in ["axiom unchecked : True", "#eval 1", "term_elab"] {
                fs::write(&extra, format!("-- note\n{source}\n")).unwrap();
                let error = tarn(&dir, &["audit"], false);
                assert!(error.contains("src/Unused.lean:2: prohibited Lean token"), "{error}");
            }
            fs::remove_file(extra).unwrap();
            fs::write(&hex, corrupt).unwrap();
            assert!(tarn(&dir, &["audit"], false).contains("runtime mismatch at byte 1"));
            assert!(!tarn(&dir, &["build", "--proof-only"], false).contains("Verified router"));
            assert!(run(&["build", "--no-verify", "--runs", "0"]).contains("0 runs"));
            fs::write(&manifest, cases.replace("returns = [5]", "returns = [6]")).unwrap();
            assert!(tarn(&dir, &["test"], false).contains("FAIL"));
            assert!(tarn(&dir, &["build", "--no-verify"], false).contains("two plus three"));
            fs::write(&manifest, cases.split("[[test]]").next().unwrap()).unwrap();
            let fallback = run(&["build", "--no-verify"]);
            assert!(fallback.contains("modelled gas") && !fallback.contains("Measured revm"));
            fs::write(
                dir.join("src/Main.lean"),
                "import Tarn.Prelude\nopen Tarn.Prelude\ndef add (cd : Call) : May (List Word) := kernel_do\n  return [missingWord]\n",
            )
            .unwrap();
            let why = tarn(&dir, &["build", "--fast"], false);
            assert!(why.contains("src/Main.lean:4:10:") && why.contains("missingWord"), "{why}");
        }
    }
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn library_refinement() {
    let bear = r#"def contract (cd : Call) : May (List Word) := kernel_do
  let x := cd 4
  let y := cd 36
  require! inRange4 KoalaBear x
  require! inRange4 KoalaBear y
  return [addLanes4 KoalaBear x y]
"#;
    let bits = r#"def contract (cd : Call) : May (List Word) := kernel_do
  return [xorLanes4 (cd 4) (cd 36)]
"#;
    let rounds = r#"def contract (cd : Call) : May (List Word) := kernel_do
  let a := cd 4
  let b := cd 36
  let c := cd 68
  let d := cd 100
  let s := cd 132
  let n := cd 164
  require! n < 9
  require! s < 16
  require! a < 4294967296
  require! b < 4294967296
  require! c < 4294967296
  require! d < 4294967296
  let v := scaleRounds4 n s (a,b,c,d)
  return [v.1, v.2.1, v.2.2.1, v.2.2.2]
"#;
    let missing = bear.replace("  require! inRange4 KoalaBear y\n", "");
    let valid = r#"[[test]]
name = "four sums"
selector = "00000000"
args = ["0x7effffff0000000000000021000000007f0000000000000000000001", "0x7efffffe000000000000000c00000000000000020000000000000005"]
returns = ["0x7efffffc000000000000002d00000000000000010000000000000006"]
"#;
    let guarded = format!(
        "{valid}\n{}",
        r#"[[test]]
name = "invalid lane"
selector = "00000000"
args = ["0x7effffff0000000000000021000000007f0000000000000000000001", "0x7f00000100000000000000000000000000000000"]
revert = ""
"#
    );
    let unguarded = format!(
        "{valid}\n{}",
        r#"[[test]]
name = "noncanonical lane"
selector = "00000000"
args = [1, 4261412867]
returns = [2]
"#
    );
    let binary = r#"[[test]]
name = "binary sum"
selector = "00000000"
args = ["0x7effffff0000000000000021000000007f0000000000000000000001", "0x7efffffe000000000000000c00000000000000020000000000000005"]
returns = ["0x1000000000000002d000000007f0000020000000000000004"]

[[test]]
name = "high bit"
selector = "00000000"
args = ["0x8000000000000000000000000000000000000000000000000000000000000000", 1]
returns = ["0x8000000000000000000000000000000000000000000000000000000000000001"]
"#;
    let one = r#"[[test]]
name = "scale"
selector = "00000000"
args = [2, 3, 5, 7, 11, 1]
returns = [22, 33, 55, 77]
"#;
    let eight = r#"[[test]]
name = "scale"
selector = "00000000"
args = [2, 3, 5, 7, 11, 8]
returns = [428717762, 643076643, 1071794405, 1500512167]
"#;
    for (name, entry, cases, spec, library, refined) in [
        (
            "bear",
            bear,
            guarded.as_str(),
            (528, 215),
            Some((326, 138)),
            true,
        ),
        ("missing", &missing, &unguarded, (622, 189), None, false),
        ("bits", bits, binary, (332, 76), Some((56, 13)), true),
        ("small", rounds, one, (333, 187), Some((369, 215)), false),
        ("large", rounds, eight, (893, 187), Some((635, 215)), true),
    ] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        fs::create_dir(dir.join("src")).unwrap();
        let source = format!("import Tarn.Swar\nopen Tarn.Prelude Tarn.Swar\n{entry}");
        fs::write(dir.join("src/Main.lean"), &source).unwrap();
        let manifest = format!(
            "name = \"{name}\"\ntarn_path = \"{}\"\n[build]\nrefine = true\n{cases}",
            env!("CARGO_MANIFEST_DIR")
        );
        fs::write(dir.join("Tarn.toml"), manifest).unwrap();
        let build = tarn(dir, &["build", "--no-verify"], true);
        let check_score = |label: &str, (gas, bytes): (u64, usize)| {
            let prefix = format!("{label} · ");
            let (cost, size) = build.lines()
                .find_map(|line| line.trim().strip_prefix(&prefix)?.strip_suffix(" B")?.split_once(" revm gas · "))
                .unwrap_or_else(|| panic!("{build}"));
            assert!(cost.parse::<u64>().unwrap() <= gas && size.parse::<usize>().unwrap() <= bytes,
                "{name} {label} exceeded {gas} gas or {bytes} bytes\n{build}");
        };
        check_score("spec", spec);
        if let Some(expected) = library {
            check_score("library", expected);
        } else {
            assert!(build.contains("no applicable library equations"), "{build}");
        }
        if entry == rounds {
            let graph = fs::read_to_string(dir.join("src/Refined.graph")).unwrap();
            assert_eq!(graph.lines().filter(|s| *s == "B").count(), 1);
            // The Ap turn emits a constant zero stop flag before its single multiply.
            assert!(graph.starts_with("B\nWV 0\nWV 1\nU 0\nwmul 0 1\nN 3 1\n"));
        }
        assert_eq!(form(dir, name) == "refined", refined);
        let verify = tarn(dir, &["build", "--proof-only"], true);
        assert!(
            verify.contains("∀ cd own, Tarn.EVM.Runs cd own Verified.code (Tarn.EVM.ended own (Tarn.Outcome.of (contract cd.toCall)))")
        );
        let audit = tarn(dir, &["audit"], true);
        assert!(audit.contains(
            "Axioms [propext, Quot.sound] · 2 tamper checks passed · kernel replay passed"
        ));
        assert_eq!(
            fs::read_to_string(dir.join("src/Main.lean")).unwrap(),
            source
        );
        if name == "bits" {
            assert!(tarn(dir, &["audit", "0xfe"], false).contains("runtime mismatch"));
            fs::write(dir.join(format!("out/{name}.export.json")), "unexpected").unwrap();
            assert!(tarn(dir, &["build", "--proof-only"], false).contains("no record of the export"));
            let fast = tarn(dir, &["build", "--fast"], true);
            assert!(form(dir, name) == "plain" && !fast.contains("Selected library"));
        }
    }
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn frontend_control_cursor() {
    let build = |name: &str, entry: &str, cases: &str| {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        fs::create_dir(dir.join("src")).unwrap();
        let source = format!("import Tarn.Prelude\nopen Tarn.Prelude\n{entry}");
        fs::write(dir.join("src/Main.lean"), source).unwrap();
        let manifest = format!(
            "name = \"{name}\"\ntarn_path = \"{}\"\n{cases}",
            env!("CARGO_MANIFEST_DIR")
        );
        fs::write(dir.join("Tarn.toml"), manifest).unwrap();
        tarn(dir, &["check"], true);
        tarn(dir, &["build", "--no-verify"], true);
        let log = tarn(dir, &["test", "--fuzz", "64"], true);
        assert!(log.contains("PASS") && log.contains("64 passed · Lean vs revm"));
        assert!(tarn(dir, &["build", "--proof-only"], true).contains("∀ cd own, Tarn.EVM.Runs cd own Verified.code"));
        // Audit replays Export, every Artifact module and Statements with leanchecker.
        assert!(tarn(dir, &["audit"], true).contains(
            "Axioms [propext, Quot.sound] · 2 tamper checks passed · kernel replay passed"
        ));
        evmrun::from_hex(&fs::read_to_string(dir.join(format!("out/{name}.hex"))).unwrap())
    };
    build(
        "turns",
        r#"def advance (stop _i acc : Word) : May Word := kernel_do
  if acc == stop then return acc + 10
  return acc + 1

def contract (cd : Call) : May (List Word) := kernel_do
  let n := arg0 cd &&& 7
  let stop := arg1 cd &&& 7
  let mut r := 0
  for i in [0:n] do
    let done := r
    r ← advance stop i r
    if done == stop then break
  let mut x := r
  if n < 4 then
    if stop == 0 then return [r]
    x := r + 2
  else x := r + 1
  requireErr! x < 10 && !(x == 5), 0x11223344
  return [x * 2]
"#,
        r#"[[test]]
name = "zero turns"
selector = "00000000"
args = [0,0]
returns = [0]
[[test]]
name = "break and early return bypass the guard"
selector = "00000000"
args = [3,0]
returns = [10]
[[test]]
name = "ordinary completion"
selector = "00000000"
args = [2,7]
returns = [8]
[[test]]
name = "break followed by revert"
selector = "00000000"
args = [7,2]
revert = "11223344"
[[test]]
name = "second conjunct fails"
selector = "00000000"
args = [3,7]
revert = "11223344"
"#,
    );
    build(
        "branch",
        r#"def contract (cd : Call) : May (List Word) := kernel_do
  let mut a := zeros 2
  if arg0 cd &&& 1 == 0 then
    let t := arg1 cd + 1
    requireErr! t != 1, 0xdeadbeef
    throw [7]
  else
    a[0] := arg1 cd
    return [a[0]!]
"#,
        r#"[[test]]
name = "first failure after binding"
selector = "00000000"
args = [0,0]
revert = "deadbeef"
[[test]]
name = "terminal throw"
selector = "00000000"
args = [2,4]
revert = "07"
[[test]]
name = "live array"
selector = "00000000"
args = [1,42]
returns = [42]
"#,
    );
    build(
        "views",
        r#"def contract (cd : Call) : May (List Word) := kernel_do
  let (n,pos) ← Cursor.u32 cd Cursor.afterSelector
  let ((off,len),pos) ← Cursor.takeBytes cd pos n 28
  let (count,pos) ← Cursor.readWord cd pos
  let ((base,k),pos) ← Cursor.takeWords cd pos count 8
  Cursor.requireEnd cd pos
  require! k != 0
  return [off, len, base, k, cd base]
"#,
        r#"[[test]]
name = "packed bytes followed by word array"
selector = "00000000"
args = ["0x0000001c0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c",1,42]
returns = [8,28,68,1,42]
[[test]]
name = "array truncated"
selector = "00000000"
args = ["0x0000001c0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c",2,42]
revert = ""
[[test]]
name = "unconsumed element"
selector = "00000000"
args = ["0x0000001c0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c",1,42,0]
revert = ""
"#,
    );
    let cases = r#"[[test]]
name = "packed order"
selector = "12345678"
args = ["0x0000000100000002000000000000000300000000000000000000000000000004",5]
returns = [1,2,3,4,5]
[[test]]
name = "extra word"
selector = "12345678"
args = ["0x0000000100000002000000000000000300000000000000000000000000000004",5,0]
revert = ""
"#;
    let order = |parser| {
        format!(
            r#"def contract (cd : Call) : May (List Word) := kernel_do
  require! selector cd == 0x12345678
{parser}
  require! version == 1 && ! (amount == 0)
  return [version, market, expiry, amount, digest]
"#
        )
    };
    let cursor = build(
        "packed",
        &order("  let (version, market, expiry, amount, digest) ← readExact! cd 4 [u32,u32,u64,u128,bytes32]"),
        cases,
    );
    let manual = build(
        "manual",
        &order(
            r#"  if Tarn.dataSize cd ≠ 68 then throw []
  let version := cd 4 >>> 224
  let market := cd 8 >>> 224
  let expiry := cd 12 >>> 192
  let amount := cd 20 >>> 128
  let digest := cd 36"#,
        ),
        cases,
    );
    assert_eq!(cursor, manual);
    let input = evmrun::from_hex(&format!(
        "12345678{:08x}{:08x}{:016x}{:032x}{:064x}",
        1, 2, 3, 4, 5
    ));
    for code in [&cursor, &manual] {
        let world = evmrun::World::new(code);
        let valid = world.call(&input);
        assert!(valid.error.is_none());
        assert_eq!((valid.gas, code.len()), (203, 100));
        for data in [
            input[..67].to_vec(),
            [&input[..], &[0]].concat(),
            [&input[..], &[0xff]].concat(),
        ] {
            let out = world.call(&data);
            assert!(out.reverted && out.output.is_empty());
            assert_eq!(out.gas, 62);
        }
    }
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn reader_check_and_array_join() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    let main = dir.join("src/Main.lean");
    fs::write(
        dir.join("Tarn.toml"),
        format!(
            r#"name = "join"
tarn_path = "{}"
[[test]]
name = "short"
selector = "00000000"
args = [0,33,44]
returns = [2,33,55,0]
[[test]]
name = "long"
selector = "00000000"
args = [1,33,44]
returns = [3,0,55,44]
"#,
            env!("CARGO_MANIFEST_DIR")
        ),
    )
    .unwrap();
    fs::write(dir.join("src/Field.lean"), "import Tarn.Prelude\n\ndef broken (x : Nat) : Nat :=\n  x + 1\n\ndef middle (x : Nat) := broken x\n").unwrap();
    fs::write(&main, "import Field\nopen Tarn\ndef contract (x : Nat) : May (List Nat) := kernel_do\n  return [middle x]\n").unwrap();
    for args in [&["check"][..], &["build", "--fast"]] {
        let error = tarn(dir, args, false);
        assert!(!error.contains("LEAN_PATH="), "{error}");
        for part in [
            "contract → middle → broken",
            "src/Field.lean:3:4",
            "src/Field.lean:4:4 in broken",
            "wadd",
        ] {
            assert!(error.contains(part), "{error}");
        }
    }
    fs::write(
        &main,
        r#"import Tarn.Prelude
open Tarn.Prelude
def contract (cd : Call) : May (List Word) := kernel_do
  let a := zeros 3
  let n := a[arg0 cd]
  let b := zeros n
  return [b[0]]
"#,
    )
    .unwrap();
    assert!(tarn(dir, &["check"], true).contains("Checked join"));
    fs::write(
        &main,
        r#"import Tarn.Prelude
open Tarn
def contract (cd : Call) : May (List Nat) := kernel_do
  let a := Array.replicate 3 0
  let n := a[cd 4]! + 1
  let b := Array.replicate n 0
  return [b[0]!]
"#,
    )
    .unwrap();
    let error = tarn(dir, &["check"], false);
    assert!(
        !error.contains(".tarn/src/") && !error.contains("LEAN_PATH="),
        "{error}"
    );
    for part in [
        "src/Main.lean:5:20 in contract",
        "a[cd 4]! + 1",
        "unbounded Nat arithmetic",
        "How to fix:",
    ] {
        assert!(error.contains(part), "{error}");
    }
    fs::write(
        &main,
        r#"import Tarn.Prelude
open Tarn.Prelude

def contract (cd : Call) : May (List Word) := kernel_do
  let a := (zeros 3).set! 2 (argWord cd 2)
  let b := (zeros 2).set! 0 (arg1 cd)
  let c := if arg0 cd != 0 then a else b
  let d := c.set! 1 55
  return [d.size, d[0]!, d[1]!, d[2]!]
"#,
    )
    .unwrap();
    for _ in 0..2 {
        assert!(tarn(dir, &["check"], true).contains("Checked join"));
        for file in [
            "out",
            "DryRun.graph",
            "Export.graph",
            "Artifact.lean",
            "Statements.lean",
        ] {
            assert!(!dir.join(".tarn").join(file).exists(), "{file}");
        }
    }
    tarn(dir, &["build", "--no-verify"], true);
    // `test` fuzzes the fast layout. Exercise the optimized bytes we
    // actually audit on both sides, including the short out-of-bounds read.
    let runtime = fs::read_to_string(dir.join("out/join.hex")).unwrap();
    let code = evmrun::from_hex(&runtime);
    let world = evmrun::World::new(&code);
    for (flag, len, first, last, gas) in [(0, 2, 33, 0, 518), (1, 3, 0, 44, 527)] {
        let input = format!("00000000{flag:064x}{:064x}{:064x}", 33, 44);
        let out = world.call(&evmrun::from_hex(&input));
        let expected = format!("{len:064x}{first:064x}{:064x}{last:064x}", 55);
        assert!(out.error.is_none() && !out.reverted);
        assert_eq!(out.output, evmrun::from_hex(&expected));
        assert!(out.gas <= gas && code.len() <= 175, "{} gas, {} B", out.gas, code.len());
    }
    let log = tarn(dir, &["test", "--fuzz", "64"], true);
    assert!(log.contains("64 passed · Lean vs revm"));
    assert!(tarn(dir, &["build", "--proof-only"], true).contains("∀ cd own, Tarn.EVM.Runs cd own Verified.code"));
    let proof = fs::read_to_string(dir.join("src/Artifact.lean")).unwrap();
    for rule in [
        "ArrayJoin.count_to",
        "WordCopy.open_checked",
        "ArrayJoin.copy_to",
    ] {
        assert!(proof.contains(rule), "{rule}");
    }
    assert!(tarn(dir, &["audit"], true)
        .contains("Axioms [propext, Quot.sound] · 2 tamper checks passed · kernel replay passed"));
    assert!(tarn(dir, &["audit", "0xfe"], false).contains("mismatch"));
}

// Keep mutable Lake outputs local even when several tests use the same fixture.
fn fixture(dir: &Path, path: &str, configure: impl FnOnce(&mut toml::Table)) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let src = root.join(path);
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::copy(src.join("src/Main.lean"), dir.join("src/Main.lean")).unwrap();
    let mut config = fs::read_to_string(src.join("Tarn.toml"))
        .unwrap()
        .parse::<toml::Table>()
        .unwrap();
    config["tarn_path"] = root.to_str().unwrap().into();
    configure(&mut config);
    fs::write(dir.join("Tarn.toml"), toml::to_string(&config).unwrap()).unwrap();
    config["name"].as_str().unwrap().to_owned()
}

#[test]
#[ignore = "requires Lake"]
fn direct_branches_dispatch_and_skip_fallible_calls() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let name = fixture(dir, "tests/fixtures/direct-branches", |_| {});
    tarn(dir, &["test"], true);
    tarn(dir, &["build", "--no-verify", "--strict-trials"], true);
    let plan = fs::read_to_string(dir.join(format!("out/{name}.plan"))).unwrap();
    // Three selectors need two forks. Both the single call and the
    // two calls sharing a computed argument need one fork each.
    for (op, count) in [("FORK", 4), ("ONCE", 7), ("SKIP", 7), ("LOOP", 0), ("HEAD", 0)] {
        assert_eq!(plan.lines().filter(|s| s.split_whitespace().next() == Some(op)).count(), count, "{plan}");
    }
    tarn(dir, &["build", "--proof-only"], true);
}

#[test]
#[ignore = "requires Lake"]
fn checked_square_preserves_panic_order() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let name = fixture(dir, "tests/fixtures/checked-square", |_| {});
    tarn(dir, &["test"], true);
    tarn(dir, &["build", "--no-verify", "--strict-trials"], true);
    let witness = fs::read_to_string(dir.join(format!("out/{name}.rewrite"))).unwrap();
    for op in ["shrby ", "JOIN "] {
        assert!(witness.lines().any(|line| line.starts_with(op)), "{witness}");
    }
    tarn(dir, &["build", "--proof-only"], true);
}

#[test]
#[ignore = "requires Lake"]
fn fast_build_streams_all_36_sphincs_endpoints() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let path = "benchmarks/lean-sphincs-144";
    let name = fixture(dir, path, |_| {});
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join(path).join("fixtures");
    fs::create_dir(dir.join("fixtures")).unwrap();
    for file in ["key0_0.bin", "kat.bin"] {
        fs::copy(fixtures.join(file), dir.join("fixtures").join(file)).unwrap();
    }
    tarn(dir, &["test"], true);
    tarn(dir, &["build", "--fast"], true);
    let base = dir.join("out").join(name);
    let model = fs::read_to_string(base.with_extension("gas")).unwrap();
    let ways: Vec<_> = model.lines().filter(|s| s.starts_with("ways ")).collect();
    assert_eq!(ways.len(), 36);
    for row in ways {
        let pcs: Vec<usize> = row.split_whitespace().skip(2)
            .map(|s| s.split_once(':').unwrap().0.parse().unwrap()).collect();
        assert_eq!(pcs.len(), 16);
        assert!(pcs.windows(2).all(|w| w[0].abs_diff(w[1]) == 16));
    }
    let code = evmrun::from_hex(&fs::read_to_string(base.with_extension("hex")).unwrap());
    let world = evmrun::World::new(&code);
    for file in ["key0_0.bin", "kat.bin"] {
        let result = world.call(&fs::read(fixtures.join(file)).unwrap());
        assert_eq!(result.error, None);
        assert_eq!(result.output, U256::from(1).to_be_bytes::<32>());
    }
}

// The example Makefiles invoke the full differential tests by exact name.
fn osaka_build(dir: &Path, example: &str, configure: impl FnOnce(&mut toml::Table)) -> Vec<u8> {
    let name = fixture(dir, &format!("examples/{example}"), configure);
    tarn(dir, &["build", "--no-verify"], true);
    tarn(dir, &["build", "--proof-only"], true);
    let main = format!("out/{name}.hex");
    let rom = format!("out/{name}.rom.hex");
    let mut args = vec!["audit", main.as_str()];
    if dir.join(&rom).exists() {
        args.push(&rom);
    }
    assert!(tarn(dir, &args, true).contains("kernel replay passed"));
    evmrun::from_hex(&fs::read_to_string(dir.join(main)).unwrap())
}

// Exercise both deployments through the same Solidity STATICCALL boundary.
fn solidity_caller(dir: &Path, a: &[u8], b: &[u8]) -> [evmrun::World; 2] {
    let root = dir.join("caller");
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(
        root.join("foundry.toml"),
        r#"[profile.default]
solc_version = "0.8.34"
evm_version = "osaka"
via_ir = true
optimizer = true
optimizer_runs = 500
"#,
    )
    .unwrap();
    fs::write(root.join("src/Caller.sol"), r#"// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.34;
contract Caller {
    fallback(bytes calldata data) external returns (bytes memory) {
        (bool ok, bytes memory result) = address(0x1111111111111111111111111111111111111111).staticcall(data);
        require(ok);
        return result;
    }
}
"#).unwrap();
    let out = Command::new("forge")
        .current_dir(root)
        .args(["inspect", "Caller", "deployedBytecode"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let caller = evmrun::from_hex(
        String::from_utf8(out.stdout)
            .unwrap()
            .trim()
            .trim_start_matches("0x"),
    );
    [a, b].map(|code| {
        let mut w = evmrun::World::new(&caller);
        w.deploy([0x11; 20].into(), code);
        w
    })
}

fn random_word(i: u64) -> U256 {
    U256::from_be_bytes(evmrun::keccak(&i.to_be_bytes()))
}

fn calldata(words: &[U256]) -> Vec<u8> {
    let mut data = vec![0; 4];
    for word in words {
        data.extend(word.to_be_bytes::<32>());
    }
    data
}

#[test]
#[ignore = "requires Lake"]
fn osaka_features() {
    for example in ["clz", "rom"] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        let name = fixture(dir, &format!("examples/{example}"), |_| {});
        tarn(dir, &["build", "--fast"], true);
        let out = dir.join("out");
        let hex = out.join(format!("{name}.hex"));
        let code = evmrun::from_hex(&fs::read_to_string(&hex).unwrap());
        let mut world = evmrun::World::new(&code);
        if example == "clz" {
            let (result, trace) = world.profile(&calldata(&[U256::ONE]));
            assert_eq!(result.output, U256::ONE.to_be_bytes::<32>());
            assert_eq!(trace.ops["CLZ"].1, 1);
        } else {
            let init = fs::read_to_string(out.join(format!("{name}.rom.creation.hex"))).unwrap();
            let rom = world.create(&[0; 32], &evmrun::from_hex(&init)).unwrap();
            assert_eq!(rom.code.len(), 513);
            let (result, trace) =
                world.profile(&calldata(&[U256::ZERO, U256::ONE, U256::ZERO, U256::ONE]));
            assert!(result.error.is_none() && !result.reverted);
            assert_eq!(trace.ops["EXTCODECOPY"].1, 2);
            let log = tarn(dir, &["audit", hex.to_str().unwrap(), "0xfe"], false);
            assert!(log.contains("ROM mismatch"), "{log}");
        }
    }
}

#[test]
#[ignore = "requires Lake, the pinned Lean toolchain, and Forge"]
fn osaka_rom() {
    let _guard = lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let external = osaka_build(dir, "rom", |_| {});
    tarn(dir, &["test"], true);
    tarn(dir, &["test", "--profile"], true);
    let read = |ext: &str| {
        evmrun::from_hex(
            &fs::read_to_string(dir.join(format!("out/twiddle.{ext}"))).unwrap(),
        )
    };
    let mut rom = read("rom.hex");
    let init = read("rom.creation.hex");
    let mut world = evmrun::World::new(&external);
    let deployed = world.create(&[0; 32], &init).unwrap();
    assert_eq!(deployed.code, rom);
    assert_eq!(rom.len(), 513);
    assert_eq!(rom[0], 0);
    let statement = fs::read_to_string(dir.join("src/Statements.lean")).unwrap();
    assert!(statement.contains(&format!(
        "cd.chain.codeAt 0x{} = _root_.Tarn.bytesOf 513 0x{}",
        evmrun::to_hex(deployed.at.as_slice()),
        evmrun::to_hex(&rom)
    )));

    // A different runtime at the pinned address violates the hypothesis.
    rom[2] ^= 1;
    let mut tampered = evmrun::World::new(&external);
    tampered.deploy(deployed.at, &rom);
    let first = calldata(&[U256::ZERO, U256::ONE, U256::ZERO, U256::ONE]);
    assert_ne!(tampered.call(&first).output, world.call(&first).output);
    let bad = evmrun::to_hex(&rom);
    fs::write(dir.join("bad.hex"), &bad).unwrap();
    let msg = tarn(dir, &["audit", "out/twiddle.hex", "bad.hex"], false);
    assert!(msg.contains("ROM mismatch"), "{msg}");
    fs::write(dir.join("out/twiddle.rom.hex"), bad).unwrap();
    let msg = tarn(dir, &["build", "--proof-only"], false);
    assert!(msg.contains("proof generation failed"), "{msg}");

    // Even a consistent new CREATE2 address must still match the Lean literal.
    let init = tarn::pack::init_code(&rom).unwrap();
    let addr = evmrun::create2_address(evmrun::PROXY, &[0; 32], &init);
    let relinked = evmrun::to_hex(&external).replace(
        &evmrun::to_hex(deployed.at.as_slice()),
        &evmrun::to_hex(addr.as_slice()),
    );
    fs::write(dir.join("out/twiddle.hex"), relinked).unwrap();
    let msg = tarn(dir, &["build", "--proof-only"], false);
    assert!(msg.contains("bad packed table"), "{msg}");

    let inline = osaka_build(dir, "rom", |c| c["build"]["external_rom"] = false.into());
    assert!(!dir.join("out/twiddle.rom.creation.hex").exists());
    assert!(external.len() < inline.len());
    let local = evmrun::World::new(&inline);
    println!(
        "twiddle: inline {} B, external {} B + {} B ROM",
        inline.len(),
        external.len(),
        rom.len()
    );
    let [via_local, mut via_rom] = solidity_caller(dir, &inline, &external);
    via_rom.deploy(deployed.at, &deployed.code);
    for n in 0..5000 {
        let x = random_word(2 * n);
        let y = random_word(2 * n + 1);
        let data = calldata(&[x & U256::from(255), x, y & U256::from(255), y]);
        let expected = local.call(&data);
        assert!(expected.error.is_none());
        for w in [&world, &via_local, &via_rom] {
            let out = w.call(&data);
            assert!(out.error.is_none());
            assert_eq!(out.output, expected.output);
        }
    }
    let mut factor = 1u64;
    for i in 0..256 {
        let x = U256::MAX - U256::from(i);
        let y = U256::from(i + 1);
        let data = calldata(&[U256::from(i), x, U256::from((i + 1) % 256), y]);
        let next = factor * 3400 % 12289;
        let product = |x: U256, w: u64| {
            let q = U256::from(12289);
            (x % q * U256::from(w) % q).to_be_bytes::<32>()
        };
        let expected = [
            product(x, factor),
            product(y, if i == 255 { 1 } else { next }),
        ]
        .concat();
        factor = next;
        for (w, op) in [(&local, 0x39), (&world, 0x3c)] {
            let (out, trace) = w.profile(&data);
            assert!(out.error.is_none());
            assert_eq!(out.output, expected);
            let costs: Vec<_> = trace
                .steps
                .iter()
                .filter(|s| s.1 == op)
                .map(|s| s.2)
                .collect();
            assert_eq!(costs, if op == 0x39 { [12, 6] } else { [2609, 103] });
            assert_eq!(out.gas, trace.steps.iter().map(|s| s.2).sum::<u64>());
            if i == 0 {
                println!("opcode {op:#x}: {} gas, copies {costs:?}", out.gas);
            }
        }
    }
    assert_eq!(factor, 12288);
    for bad in [U256::from(256), U256::MAX] {
        for pair in [[bad, U256::ZERO], [U256::ONE, bad]] {
            let data = calldata(&[pair[0], U256::ONE, pair[1], U256::MAX]);
            for w in [&local, &world] {
                let (out, trace) = w.profile(&data);
                assert!(out.reverted && out.output.is_empty());
                assert!(!trace.steps.iter().any(|s| matches!(s.1, 0x39 | 0x3c)));
                println!("revert indices {pair:?}: {} gas", out.gas);
            }
        }
    }
}

#[test]
#[ignore = "requires Lake, the pinned Lean toolchain, and Forge"]
fn osaka_clz() {
    let _guard = lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    let fast = osaka_build(tmp.path(), "clz", |_| {});
    let scan = osaka_build(tmp.path(), "clz", |c| c["entry"] = "scan256Entry".into());
    println!(
        "bit length: CLZ {} B, binary search {} B",
        fast.len(),
        scan.len()
    );
    let via = solidity_caller(tmp.path(), &fast, &scan);
    let fast = evmrun::World::new(&fast);
    let scan = evmrun::World::new(&scan);
    for i in 0..5000 {
        let x = random_word(i);
        let data = calldata(&[x]);
        for w in [&fast, &scan, &via[0], &via[1]] {
            let out = w.call(&data);
            assert!(out.error.is_none());
            assert_eq!(out.output, U256::from(x.bit_len()).to_be_bytes::<32>());
        }
    }
    let measure = |x: U256| {
        let data = calldata(&[x]);
        let (a, t) = fast.profile(&data);
        let (b, u) = scan.profile(&data);
        for out in [&a, &b] {
            assert!(out.error.is_none());
            assert_eq!(out.output, U256::from(x.bit_len()).to_be_bytes::<32>());
        }
        assert_eq!(a.gas, 30);
        assert_eq!(t.ops.get("CLZ"), Some(&(5, 1)));
        assert!(!u.ops.contains_key("CLZ"));
        assert_eq!(u.ops["SHR"].1, 8);
        (a.gas, b.gas)
    };
    for x in [
        U256::ZERO,
        U256::ONE,
        U256::ONE << 128,
        U256::ONE << 255,
        U256::MAX,
    ] {
        println!("length {x:#x}: {:?}", measure(x));
    }
    let powers = (0..256)
        .map(|i| measure(U256::ONE << i))
        .collect::<Vec<_>>();
    let random = (0u64..256)
        .map(|i| measure(random_word(i)))
        .collect::<Vec<_>>();
    for (name, results) in [("powers", powers), ("random", random)] {
        println!(
            "{name}: min {:?}, max {:?}, total {:?}",
            results.iter().min().unwrap(),
            results.iter().max().unwrap(),
            results.iter().fold((0, 0), |(a, b), (c, d)| (a + c, b + d))
        );
    }
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn automatic_frame_placement() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    let run = |source: &str, settings: &str, flags: &[&str], answer: u64| {
        fs::write(dir.join("src/Main.lean"), source).unwrap();
        fs::write(
            dir.join("tarn.toml"),
            format!(
                r#"name = "demo"
entry = "demo"
tarn_path = "{}"
[build]
{settings}
[[test]]
name = "sample"
selector = "01020304"
args = [3,5,7,9]
returns = [{answer}]
"#,
                env!("CARGO_MANIFEST_DIR")
            ),
        )
        .unwrap();
        tarn(dir, &[&["build", "--no-verify"], flags].concat(), true);
        let log = tarn(dir, &["test", "--profile"], true);
        let gas: u64 = log
            .split_once("Total gas ")
            .unwrap()
            .1
            .split_whitespace()
            .next()
            .unwrap()
            .parse()
            .unwrap();
        let form = form(dir, "demo");
        let plan = ["inline", "outline"].iter().find_map(|how| form[how].as_str()).unwrap_or("").to_owned();
        (gas, plan)
    };
    let hot = r#"import Tarn.Prelude
open Tarn.Prelude

@[internal] def step (x y : Word) : Word := x * x + y

def demo (cd : Call) : May (List Word) := kernel_do
  let mut a := Array.replicate 9 0
  a := a.set! 3 (cd 4)
  for j in [0:(cd 36 &&& 31)] do
    a := a.set! 3 (step a[3]! j)
  return [a[3]!]
"#;
    let answer = 2046574268768245;
    // A fast build keeps the frame.
    let (kept, plan) = run(hot, "", &["--fast"], answer);
    assert!(plan.is_empty());
    let (plain, _) = run(&hot.replace("@[internal] ", ""), "", &[], answer);
    let (auto, plan) = run(hot, "", &[], answer);
    assert_eq!(plan, "step");
    assert!(auto < kept && auto <= plain);
    assert!(tarn(dir, &["build", "--proof-only"], true).contains("[propext, Quot.sound]"));

    let repeated = r#"import Tarn.Prelude
open Tarn.Prelude

def step (x : Word) : Word :=
  let y := (x * x + 123456789) % 65537
  let z := (y * y + 987654321) % 65537
  (z * z + 135792468) % 65537

def demo (cd : Call) : May (List Word) := kernel_do
  return [step (cd 4) + step (cd 36) + step (cd 68) + step (cd 100)]
"#;
    let (expanded, plan) = run(repeated, "", &[], 79300);
    assert!(plan.is_empty());
    let (shared, plan) = run(repeated, "max_module_bytes = 120", &[], 79300);
    assert_eq!(plan, "+step");
    assert!(expanded < shared);
    assert!(tarn(dir, &["build", "--proof-only"], true).contains("[propext, Quot.sound]"));
    assert!(tarn(dir, &["audit"], true).contains("kernel replay passed"));
}

// A scalar chain forces two ordered satellites. With an array live, a
// shared leaf must be replicated in Main and the intermediate satellite.
fn nested_bundle(array: bool) {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    tarn(root, &["init", "nested", "--local"], true);
    let dir = root.join("nested");
    let block = |i| {
        (i..i + 9)
            .map(|j| format!("  let x := (x * 3) ^^^ 0x4{j:063x}\n"))
            .collect::<String>()
    };
    let (leaf, first, answer) = if array {
        (
            "@[internal] def leaf (x : Word) : Word := x * 5 + 1\n".to_string(),
            "leaf a",
            "0x80000000000000000000000000000000000000000000000000000004e3947f9b",
        )
    } else {
        (
            format!(
                "@[internal] def leaf (x : Word) : Word :=\n{}  x\n",
                block(18)
            ),
            "a",
            "0xc0000000000000000000000000000000000000000000000000000f1cda32746b",
        )
    };
    let entry = if array {
        "  let mut buf := zeros 9\n  buf[b] := a\n  let a := buf[0]\n"
    } else {
        ""
    };
    fs::write(
        dir.join("src/Main.lean"),
        format!(
            r#"import Tarn.Prelude
open Tarn.Prelude
{leaf}
@[internal] def middle (x : Word) : Word :=
{}  leaf x

@[external "add(uint256 a, uint256 b)(uint256 result)"]
def add (a b : Word) : May Word := kernel_do
{entry}  let x := {first}
{}  return middle x + b
"#,
            block(9),
            block(0)
        ),
    )
    .unwrap();
    let manifest = dir.join("Tarn.toml");
    let mut text = fs::read_to_string(&manifest).unwrap();
    text.truncate(text.find("[[test]]").unwrap());
    text.push_str(&format!(
        r#"[build]
max_module_bytes = 640
max_contracts = 3
[[test]]
name = "nested"
selector = "771602f7"
args = [2,0]
returns = ["{answer}"]
"#
    ));
    fs::write(manifest, text).unwrap();
    if !array {
        fs::write(
            dir.join("foundry.toml"),
            include_str!("../../tests/fixtures/mixed-returns/foundry.toml"),
        )
        .unwrap();
        fs::create_dir(dir.join("test")).unwrap();
        fs::write(
            dir.join("test/Nested.t.sol"),
            format!(
                r#"// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.20;
import {{INested}} from "../out/INested.sol";
import {{NestedDeploy}} from "../out/NestedDeploy.sol";

contract NestedTest {{
    function testBundle() public {{
        INested target = NestedDeploy.deploy();
        require(target.add(2, 0) == {answer});
        require(address(NestedDeploy.deploy()) == address(target));
    }}
}}
"#
            ),
        )
        .unwrap();
    }
    check_nested(&dir, array, !array);
}

fn check_nested(dir: &Path, shared: bool, forge: bool) {
    tarn(dir, &["build", "--no-verify"], true);
    let out = dir.join("out");
    let bundle: serde_json::Value =
        serde_json::from_slice(&fs::read(out.join("bundle.json")).unwrap()).unwrap();
    let sats = bundle["satellites"].as_array().unwrap();
    assert_eq!(sats.len(), if shared { 1 } else { 2 }, "{bundle}");
    if forge {
        let result = Command::new("forge")
            .current_dir(dir)
            .args(["test", "--root", "."])
            .output()
            .unwrap();
        let log = String::from_utf8_lossy(&result.stdout);
        assert!(
            result.status.success() && log.contains("[PASS] testBundle"),
            "{log}\n{}",
            String::from_utf8_lossy(&result.stderr)
        );
        print!("{log}");
    }
    let profile = tarn(dir, &["test", "--profile"], true);
    for i in 0..sats.len() {
        assert!(
            profile.contains(&format!("sat_{i} · 1 STATICCALLs")),
            "{profile}"
        );
    }
    if shared {
        let plan = fs::read_to_string(out.join("nested.plan")).unwrap();
        let leaf = plan.lines().find(|l| l.starts_with("FN 0 ")).unwrap();
        assert!(leaf.ends_with(" 1 1"), "{leaf}");
        for m in [&bundle["main"], &sats[0]] {
            assert!(m["functions"]
                .as_array()
                .unwrap()
                .iter()
                .any(|f| f == "leaf"));
        }
        assert_eq!(sats[0]["routes"].as_array().unwrap().len(), 1);
    } else {
        assert_eq!(sats[1]["routes"][0]["callers"][0][0], 0);
        let script = fs::read_to_string(out.join("Deploy.s.sol")).unwrap();
        assert!(script.find("sat_1.creation").unwrap() < script.find("sat_0.creation").unwrap());
    }
    let audit = tarn(dir, &["audit"], true);
    assert!(audit.contains("[propext, Quot.sound]") && audit.contains("kernel replay passed"));
    let path = out.join(format!("sat_{}.hex", sats.len() - 1));
    let bytes = fs::read_to_string(&path).unwrap();
    fs::write(path, format!("fe{}", &bytes[2..])).unwrap();
    assert!(tarn(dir, &["audit"], false).contains("satellite code hash changed"));
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain and Forge"]
fn nested_satellites() {
    nested_bundle(false);
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn nested_array_satellites() {
    nested_bundle(true);

    // The intermediate endpoint allocates at its incoming cursor and reads
    // the updated region after a second satellite transforms it.
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(
        dir.join("src/Main.lean"),
        r#"import Tarn.Prelude
open Tarn Tarn.Prelude

@[internal] def leaf (p : Array Nat) : Array Nat :=
  p.set! 0 (p[1]! * 5 + 1)

@[internal] def middle (x : Word) : May Word := kernel_do
  let mut t := zeros 8
  t[1] := x
  t := leaf t
  return t[0]! + t[1]!

def check (cd : Call) : May (List Nat) := kernel_do
  let mut t := zeros 6
  t[0] := cd 4
  t[1] := cd 36
  let x ← middle (t[0]! * t[1]!)
  return [x + t[0]!]
"#,
    )
    .unwrap();
    fs::write(
        dir.join("tarn.toml"),
        format!(
            r#"name = "check"
entry = "check"
tarn_path = "{}"
[build]
max_proof_weight = 65
max_contracts = 3
[[test]]
name = "nested"
selector = "01020304"
args = [4,2]
returns = [53]
"#,
            env!("CARGO_MANIFEST_DIR")
        ),
    )
    .unwrap();
    check_nested(dir, false, false);
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn highlevel_frontend() {
    let _guard = lake_guard();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/highlevel");
    for subdir in ["", "merklePath", "combinators", "baby", "refinement"] {
        let dir = root.join(subdir);
        tarn(&dir, &["check"], true);
        tarn(&dir, &["test"], true);
        // These assertions inspect fresh trial diagnostics on repeated runs too.
        let build = if subdir == "baby" {
            tarn(&dir, &["build", "--no-verify", "--no-cache"], true)
        } else {
            tarn(&dir, &["build", "--no-verify"], true)
        };
        if subdir == "baby" {
            // Arbitrary calldata has no field or scalar range guarantees.
            assert!(build.contains("no applicable library equations"), "{build}");
            assert_ne!(form(&dir, "baby"), "refined");
        }
        if subdir == "refinement" {
            assert_eq!(form(&dir, "binary"), "refined", "{build}");
        }
        if subdir != "refinement" {
            let name = format!("examples/highlevel/{subdir}");
            optimized_budget(name.trim_end_matches('/'), &dir);
            tarn(&dir, &["test", "--profile"], true);
        }
        // Refresh the proof when a previous run built different bytes.
        tarn(&dir, &["build", "--proof-only"], true);
        let audit = tarn(&dir, &["audit"], true);
        assert!(audit.contains("Axioms [propext, Quot.sound]"), "{audit}");
        assert!(audit.contains("kernel replay passed"), "{audit}");
        if subdir.is_empty() {
            lean(&dir, "tests/fixtures/EncodedCall.lean");
        }
    }
}

/// Check a proof of this repository against a project's `Statements`.
fn lean(dir: &Path, file: &str) {
    let out = Command::new("lake")
        .args(["env", "lean"])
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join(file))
        .current_dir(dir.join(".tarn"))
        .output()
        .unwrap();
    let log = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success() && !log.contains("warning"), "{log}{}", String::from_utf8_lossy(&out.stderr));
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn a_table_that_reads_as_a_copy_needs_a_rom() {
    let _guard = lake_guard();
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let mut inline = String::new();
    fixture(dir, "examples/rom", |config| {
        inline = toml::to_string(config).unwrap();
        config.remove("build");
        config.remove("test");
    });
    // The first entry is JUMPDEST and EXTCODECOPY.
    let main = dir.join("src/Main.lean");
    let source = fs::read_to_string(&main).unwrap();
    let entry = "(11^24 % 12289)^i % 12289";
    assert!(source.contains(entry));
    fs::write(&main, source.replace(entry, "if i = 0 then 0x5b3c else i")).unwrap();

    let refused = tarn(dir, &["build", "--no-verify", "--strict-trials"], false);
    let mut config = inline.parse::<toml::Table>().unwrap();
    config.remove("test");
    fs::write(dir.join("Tarn.toml"), toml::to_string(&config).unwrap()).unwrap();
    tarn(dir, &["build", "--no-verify", "--strict-trials"], true);
    let verified = tarn(dir, &["build", "--proof-only"], true);

    assert!(refused.contains("[E018] src/Main.lean:14:4 in products: ") && refused.contains("external_rom = true"), "{refused}");
    assert!(verified.contains("[propext, Quot.sound]"), "{verified}");
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn canonical_abi_words() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    let source = dir.join("src/Main.lean");
    fs::write(
        dir.join("Tarn.toml"),
        format!(
            r#"name = "canonical"
entry = "accept"
tarn_path = "{}"

[[test]]
name = "largest canonical inputs"
selector = "00000000"
args = ["0xffffffffffffffffffffffffffffffffffffffff", 96]
returns = [96]

[[test]]
name = "dirty unused address"
selector = "00000000"
args = ["0x10000000000000000000000000000000000000000", 96]
revert = ""

[[test]]
name = "field modulus"
selector = "00000000"
args = [0, 97]
revert = ""
"#,
            env!("CARGO_MANIFEST_DIR")
        ),
    )
    .unwrap();
    let header = "import Tarn.Prelude\nopen Tarn\n";
    fs::write(
        &source,
        format!("{header}def accept (_ : Address) (x : Fp 97) := x\n"),
    )
    .unwrap();
    tarn(dir, &["test"], true);
    tarn(dir, &["build", "--fast"], true);
    tarn(dir, &["build", "--proof-only"], true);

    for (signature, diagnostic) in [
        ("accept(uint8)(uint256)", "Nat parameters only support uint256 or bytes32"),
        ("accept(bytes32)(bool)", "an ABI bool result requires a Lean Bool"),
    ] {
        fs::write(
            &source,
            format!("{header}@[external \"{signature}\"] def accept (x : Nat) := x\n"),
        )
        .unwrap();
        let log = tarn(dir, &["build", "--fast"], false);
        assert!(log.contains(diagnostic), "{log}");
    }
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn highlevel_types() {
    let root = "tests/fixtures/typed-abi";
    for name in [
        "sum",
        "merkle",
        "typed",
        "pair",
        "standalone",
        "rlp",
        "fast",
        "guarded",
        "missing",
    ] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        fixture(dir, &format!("{root}/{name}"), |_| {});
        tarn(dir, &["check"], true);
        tarn(dir, &["test"], true);
        let build = tarn(dir, &["build", "--no-verify"], true);
        let profile = tarn(dir, &["test", "--profile"], true);
        let audit = tarn(dir, &["audit"], true);
        assert!(audit.contains("Axioms [propext, Quot.sound]"), "{audit}");
        assert!(audit.contains("kernel replay passed"), "{audit}");
        if name == "pair" {
            optimized_budget("tests/fixtures/typed-abi/pair", dir);
        }
        match name {
            "standalone" => assert!(audit.contains("(next.asWords cd.toCall)"), "{audit}"),
            "fast" | "guarded" => {
                assert!(build.contains("Selected library"), "{build}");
                assert_eq!(form(dir, name), "refined");
                if name == "fast" {
                    assert!(audit.contains("[target (cd.toCall 4) (cd.toCall 36)]"), "{audit}");
                    assert!(
                        profile.contains("Hotspot: mix (")
                            && profile.contains("@[impl mix fastFn]")
                    );
                }
            }
            "missing" => {
                assert!(build.contains("no applicable library equations"), "{build}");
                assert_ne!(form(dir, name), "refined");
            }
            _ => (),
        }
    }
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn cached_build_and_proof_replay() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    let source = dir.join("src/Main.lean");
    fs::write(&source, ARRAY).unwrap();
    let config = dir.join("Tarn.toml");
    let manifest = format!(
        "name = \"array\"\nentry = \"add\"\ntarn_path = \"{}\"\nproof_split_segments = 1\n",
        env!("CARGO_MANIFEST_DIR")
    );
    fs::write(&config, &manifest).unwrap();
    let build = || tarn(dir, &["build", "--fast", "-j", "2"], true).contains("cache hit");
    assert!(!build());
    let clock = std::time::Instant::now();
    assert!(build());
    assert!(clock.elapsed().as_secs_f64() < 2.0);
    fs::write(&source, format!("{ARRAY}\n-- changed source\n")).unwrap();
    assert!(!build());
    fs::write(&config, format!("{manifest}optimizer_runs = 42\n")).unwrap();
    assert!(!build());
    assert!(!tarn(dir, &["build", "--fast", "--runs", "43"], true).contains("cache hit"));
    let work = dir.join(".tarn");
    let runtime = work.join("out/array.hex");
    let bytes = fs::read_to_string(&runtime).unwrap();
    fs::write(&runtime, "00").unwrap();
    assert!(!build());
    assert_eq!(fs::read_to_string(&runtime).unwrap(), bytes);
    let verify = || tarn(dir, &["build", "--proof-only", "-j", "2"], true).contains("generation cache hit");
    assert!(!verify());
    let manifest = work.join("Artifact.modules");
    let modules = fs::read_to_string(&manifest).unwrap();
    assert!(modules.lines().count() > 1);
    let first = modules.lines().next().unwrap();
    let part = work.join(format!("{first}.lean"));
    let data = fs::read_to_string(&part).unwrap();
    assert!(data.contains("noncomputable def tableT"));
    let c = fs::read_to_string(work.join(format!(".lake/build/ir/{first}.c"))).unwrap();
    assert!(!c.contains("Artifact_tableT") && c.len() < 16384);
    let modified = || fs::metadata(&part).unwrap().modified().unwrap();
    let before = modified();
    assert!(verify());
    fs::write(work.join("out/extra"), "invalidate").unwrap();
    assert!(!verify());
    assert_eq!(before, modified());
    fs::write(&part, "-- damaged").unwrap();
    fs::write(&manifest, "Artifact\n").unwrap();
    let stale = work.join("ArtifactPart999.lean");
    fs::write(&stale, "").unwrap();
    assert!(!verify());
    assert_eq!(fs::read_to_string(&part).unwrap(), data);
    assert_eq!(fs::read_to_string(&manifest).unwrap(), modules);
    assert!(!stale.exists());
    let audit = tarn(dir, &["audit", "-j", "2"], true);
    assert!(audit.contains("generation cache hit") && audit.contains("kernel replay passed"));
    for code in [
        bytes[..bytes.len() - 2].to_string(),
        format!("fe{}", &bytes[2..]),
    ] {
        assert!(
            tarn(dir, &["audit", &format!("0x{code}"), "-j", "2"], false)
                .contains("runtime mismatch")
        );
    }
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn a_reused_search_restores_every_kind_of_winner() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for (project, wins, module) in [
        ("examples/highlevel/refinement", None, "Refined"),
        ("tests/fixtures/split-pgo", Some("bundle.json"), "Planned"),
    ] {
        // Arrange
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        fs::create_dir(dir.join("src")).unwrap();
        for file in fs::read_dir(root.join(project).join("src")).unwrap() {
            let file = file.unwrap().path();
            fs::copy(&file, dir.join("src").join(file.file_name().unwrap())).unwrap();
        }
        let mut manifest: toml::Table =
            fs::read_to_string(root.join(project).join("Tarn.toml")).unwrap().parse().unwrap();
        manifest["tarn_path"] = root.to_str().unwrap().into();
        fs::write(dir.join("Tarn.toml"), toml::to_string(&manifest).unwrap()).unwrap();
        assert!(!tarn(dir, &["build", "--no-verify", "-j", "1"], true).contains("search reused"));
        let first = products(dir);
        assert!(wins.is_none_or(|file| first.contains_key(file)), "{project}");
        assert_eq!(form(dir, manifest["name"].as_str().unwrap()) == "refined", module == "Refined");
        let source = dir.join("src/Main.lean");
        for (edit, moves) in [("-- one more line\n{}", true), ("{}\ntheorem oneMore : 1 = 1 := rfl\n", false)] {
            // Act
            let text = fs::read_to_string(&source).unwrap();
            fs::write(&source, edit.replace("{}", &text)).unwrap();
            fs::remove_file(dir.join(format!(".tarn/{module}.source"))).unwrap();
            let log = tarn(dir, &["build", "--no-verify", "-j", "1"], true);
            // Assert
            assert!(log.contains("search reused") && log.contains("Trials · 0 attempted"), "{log}");
            let reused = products(dir);
            let place = fs::read(dir.join(format!(".tarn/{module}.source"))).unwrap();
            tarn(dir, &["build", "--no-verify", "-j", "1", "--no-cache"], true);
            assert_eq!(products(dir), reused, "{project}");
            assert_eq!(fs::read(dir.join(format!(".tarn/{module}.source"))).unwrap(), place);
            assert!(!moves || first != reused, "{project}");
        }
        assert!(tarn(dir, &["build", "--proof-only", "-j", "1"], true).contains("Verified"));
    }
}

/// The bytes keep the frames that they were built with. A manifest that asks
/// for others changes the next build, and no proof of these bytes.
#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn a_proof_takes_the_frames_of_the_bytes() {
    // Arrange
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(dir.join("src/Main.lean"), ARRAY.replace("@[internal] ", "")).unwrap();
    let ask = |frames: &str| fs::write(dir.join("Tarn.toml"), format!(
        "name = \"array\"\nentry = \"add\"\ntarn_path = \"{}\"\n[build]\n{frames}\n[[test]]\nname = \"three\"\nargs = [3, 5]\nselector = \"771602f7\"\nreturns = [7]\n",
        env!("CARGO_MANIFEST_DIR"))).unwrap();
    let graph = || fs::read(dir.join("src/Export.graph")).unwrap();
    // A fast build does not expand the frame.
    ask("frames = [\"squarePlus\"]");
    tarn(dir, &["build", "--fast", "-j", "1"], true);
    let (built, kept) = (products(dir), graph());
    assert_eq!(form(dir, "array"), "plain");

    for other in ["frames = []", ""] {
        // Act: `check` or another command may have left the other export.
        ask(other);
        tarn(dir, &["audit", "--summary"], true);
        let asked = graph();
        let proof = tarn(dir, &["build", "--proof-only", "-j", "1"], true);

        // Assert
        assert_ne!(asked, kept, "{other}");
        assert!(proof.contains("Verified array") && !proof.contains("another graph"), "{proof}");
        assert_eq!(graph(), kept, "{other}");
        assert_eq!(products(dir)["array.hex"], built["array.hex"], "{other}");
    }
    assert!(tarn(dir, &["audit", "-j", "1"], true).contains("kernel replay passed"));
    // The next build takes the frames of now.
    tarn(dir, &["build", "--no-verify", "-j", "1"], true);
    assert_ne!(products(dir)["array.export.json"], built["array.export.json"]);
}

/// How the export was made that the bytes of `name` are of.
fn form(dir: &Path, name: &str) -> serde_json::Value {
    let record = fs::read(dir.join(format!("out/{name}.export.json"))).unwrap();
    serde_json::from_slice::<serde_json::Value>(&record).unwrap()["plan"]["form"].take()
}

/// The files of a project's out/ by name.
fn products(dir: &Path) -> std::collections::BTreeMap<String, Vec<u8>> {
    fs::read_dir(dir.join("out"))
        .unwrap()
        .map(|file| file.unwrap())
        .map(|file| (file.file_name().into_string().unwrap(), fs::read(file.path()).unwrap()))
        .collect()
}

/// A `PATH` whose `lake` is a script in `bin`: it does what `arm`, an arm of
/// a `case` over its arguments, says, and else runs the real one.
fn lake_that(bin: &Path, arm: &str) -> String {
    use std::os::unix::fs::PermissionsExt;
    let path = env::var("PATH").unwrap();
    let lake = env::split_paths(&path).map(|dir| dir.join("lake")).find(|file| file.is_file()).unwrap();
    let script = format!("#!/bin/sh\ncase \"$*\" in {arm} esac\nexec \"{}\" \"$@\"\n", lake.display());
    fs::write(bin.join("lake"), script).unwrap();
    fs::set_permissions(bin.join("lake"), fs::Permissions::from_mode(0o755)).unwrap();
    format!("{}:{path}", bin.display())
}

/// A bundle without a proof leads to the next one, as one contract does. The
/// generator is asked twice, in the search and for the proof, and here either
/// refuses the first bundle that it is given.
#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn a_bundle_without_a_proof_leads_to_the_next() {
    let refusal = r#"{"kind":"internal","stage":"GenArr","rule":"runF","node":null,"segment":null,"detail":"refused by the test"}"#;
    for asked in ["CheckLayout.lean", " Gen.lean"] {
        // Arrange
        let (temp, bin) = (tempfile::tempdir().unwrap(), tempfile::tempdir().unwrap());
        let dir = temp.path();
        fixture(dir, "tests/fixtures/control-arrays/bundle", |_| {});
        let once = bin.path().join("once");
        let arm = format!("*\"{asked}\") mkdir \"{}\" 2>/dev/null && echo 'error: TARN_TRIAL_DIAG:{refusal}' && exit 1;;", once.display());
        let path = lake_that(bin.path(), &arm);
        let build = |flags: &[&str], path: Option<&str>| {
            let mut command = Command::new(env!("CARGO_BIN_EXE_tarn"));
            command.current_dir(dir).env_remove("TARN_STRICT_TRIALS").env("TARN_GEN_WORKER", "0");
            let out = command.envs(path.map(|p| ("PATH", p))).args(["build", "-j", "1", "--opt-jobs", "2"]).args(flags).output().unwrap();
            let log = [out.stdout, out.stderr].map(|text| String::from_utf8(text).unwrap()).concat();
            assert!(out.status.success(), "{log}");
            (log, products(dir))
        };
        let (_, cheapest) = build(&["--no-verify", "--no-cache"], None);

        // Act
        let (log, taken) = build(&[], Some(&path));
        let (again, same) = build(&["--proof-only"], None);
        let audit = tarn(dir, &["audit", "-j", "1"], true);

        // Assert
        assert!(once.is_dir() && log.contains("No proof of this layout (unexpected) · GenArr/runF"), "{log}");
        assert!(log.contains(" · 1 unexpected proof refusals\n") && log.contains("Not the cheapest layout · "), "{log}");
        assert!(log.contains("Main + 1 satellites") && log.contains("2 tamper checks passed"), "{log}");
        assert_ne!(taken["check.hex"], cheapest["check.hex"], "{asked}");
        assert!(cheapest.contains_key("check.unverified") && !taken.contains_key("check.unverified"), "{asked}");
        assert!(taken.contains_key("bundle.json") && again.contains("Verified check"), "{again}");
        assert_eq!(same, taken, "{asked}");
        assert!(audit.contains("kernel replay passed"), "{audit}");
    }
}

/// A layout or an export that is killed is not refused: the build after it
/// has all that the first finished, tries that one again and ends like a
/// build in which nothing happened.
#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn a_search_that_was_stopped_goes_on_in_the_next_build() {
    // Arrange: a `lake` that is killed at the first export of a plan.
    let bin = tempfile::tempdir().unwrap();
    let killing = lake_that(bin.path(), "*cache/plans/*) kill -9 $$;;");
    let (clean, manifest) = (tempfile::tempdir().unwrap(), format!(
        "name = \"array\"\nentry = \"add\"\ntarn_path = \"{}\"\n[[test]]\nname = \"three\"\nargs = [3, 5]\nselector = \"771602f7\"\nreturns = [7]\n",
        env!("CARGO_MANIFEST_DIR")));
    let project = |dir: &Path| {
        fs::create_dir(dir.join("src")).unwrap();
        fs::write(dir.join("src/Main.lean"), ARRAY).unwrap();
        fs::write(dir.join("Tarn.toml"), &manifest).unwrap();
    };
    let build = |dir: &Path, vars: &[(&str, &str)]| {
        let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir).env_remove("TARN_STRICT_TRIALS").envs(vars.iter().copied())
            .args(["build", "--no-verify", "-j", "1", "--opt-jobs", "2"]).output().unwrap();
        let log = [out.stdout, out.stderr].map(|text| String::from_utf8(text).unwrap()).concat();
        (out.status.success(), log)
    };
    let kept = |dir: &Path, cache: &str| -> std::collections::BTreeMap<String, std::time::SystemTime> {
        fs::read_dir(dir.join("src/cache").join(cache)).map_or_else(|_| Default::default(), |found| found
            .map(|e| e.unwrap().path().join("digest")).filter(|stamp| stamp.is_file())
            .map(|stamp| (stamp.display().to_string(), stamp.metadata().unwrap().modified().unwrap())).collect())
    };
    project(clean.path());
    assert!(build(clean.path(), &[]).0);
    let expected = products(clean.path());

    for (stopped, vars) in [("layout", ("TARN_FAULT", "killed --cascade")), ("plans", ("PATH", killing.as_str()))] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        project(dir);

        // Act
        let (built, first) = build(dir, &[vars]);
        let before = kept(dir, stopped);
        let stamps = ["build", "search"].map(|cache| fs::read_dir(dir.join("src/cache").join(cache)).map_or(0, Iterator::count));
        let strict = build(dir, &[vars, ("TARN_STRICT_TRIALS", "1")]);
        let (again, second) = build(dir, &[]);
        let after = kept(dir, stopped);
        let third = build(dir, &[]).1;

        // Assert: nothing says that the first search is done.
        assert!(built && first.contains("was ended by signal 9") && first.contains(" not finished"), "{first}");
        assert!(first.contains("0 internal errors") && first.contains("Search not complete"), "{first}");
        assert_eq!(stamps, [0, 0], "{stopped}");
        // The second makes what is missing and nothing else.
        assert!(again && !second.contains("not finished") && !second.contains("Search not complete"), "{second}");
        assert!(after.len() > before.len() && before.iter().all(|(name, made)| after.get(name) == Some(made)), "{stopped}");
        assert_eq!(products(dir), expected, "{stopped}");
        assert!(third.contains("cache hit"), "{third}");
        // A strict build does not take the best of the others.
        assert!(!strict.0 && strict.1.contains("was ended by signal 9"), "{}", strict.1);
    }
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn a_comment_edit_reuses_the_search() {
    // Arrange
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    let source = dir.join("src/Main.lean");
    let case = "args = [3, 5]\nselector = \"771602f7\"\nreturns = [7]\n";
    let manifest = format!(
        "name = \"array\"\nentry = \"add\"\ntarn_path = \"{}\"\n[[test]]\nname = \"three\"\n{case}",
        env!("CARGO_MANIFEST_DIR")
    );
    fs::write(dir.join("Tarn.toml"), manifest).unwrap();
    let build = |text: &str, flags: &[&str]| {
        fs::write(&source, text).unwrap();
        let log = tarn(dir, &[&["build", "--no-verify", "-j", "1"], flags].concat(), true);
        let reused = log.contains("search reused");
        assert_eq!(reused, log.contains("Trials · 0 attempted"), "{log}");
        reused
    };
    assert!(!build(ARRAY, &[]));
    // The winner is an export of its own, in one contract.
    assert_eq!(form(dir, "array")["inline"], "squarePlus");
    let line = |out: &std::collections::BTreeMap<String, Vec<u8>>| {
        let spans = String::from_utf8(out["array.spans"].clone()).unwrap();
        let (_, tail) = spans.split_once("src/Main.lean:").expect("a span");
        tail.split(|c: char| !c.is_ascii_digit()).next().unwrap().parse::<usize>().unwrap()
    };
    let first = products(dir);
    // Act
    let edited = format!("-- one more line\n{}", ARRAY.replace("  let n :=", "  -- and one\n  let n :="));
    assert!(build(&edited, &[]));
    // Assert: what a build with no cache writes, with the lines of now.
    let reused = products(dir);
    assert!(line(&reused) > line(&first));
    assert!(!build(&edited, &["--no-cache"]));
    assert_eq!(products(dir), reused);
    // An edit of the code is searched again, and so is a damaged entry.
    let other = ARRAY.replace("x * x + x + y", "x * x * x + x + y");
    assert!(!build(&other, &[]));
    for entry in fs::read_dir(dir.join("src/cache/search")).unwrap() {
        fs::write(entry.unwrap().path().join("data/array.hex"), "00").unwrap();
    }
    assert!(!build(&format!("-- damaged\n{ARRAY}"), &[]));
    // The proof text is that of the first build. Lake checks it again.
    tarn(dir, &["build", "--proof-only", "-j", "1"], true);
    let artifact = fs::read(dir.join("src/Artifact.lean")).unwrap();
    assert!(build(&edited, &[]));
    assert!(tarn(dir, &["build", "--proof-only", "-j", "1"], true).contains("Proof generation cache hit"));
    assert_eq!(fs::read(dir.join("src/Artifact.lean")).unwrap(), artifact);
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn proof_shards_are_siblings() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    tarn(dir, &["init", "dag", "--local"], true);
    let root = dir.join("dag");
    tarn(&root, &["build", "--fast"], true);
    let work = root.join(".tarn");
    fs::write(
        work.join("Split.lean"),
        r#"import Tarn.Gen.GenArr
open Tarn.Kernel
#eval do
  let header := Gen.header ⟨"", [], "Probe"⟩ []
  let data := "noncomputable def w : Nat := 1\n\n"
  let checks := String.join ((List.range 12).map fun i =>
    s!"theorem seg{i} : w = 1 := by decide +kernel\n\n")
  GenArr.writeModules "Probe" (header ++ data ++ checks ++ "end\n\nend Probe\n") 128
"#,
    )
    .unwrap();
    for args in [
        vec!["build", "+Tarn.Gen.GenArr"],
        vec!["env", "lean", "Split.lean"],
    ] {
        assert!(Command::new("lake")
            .args(args)
            .current_dir(&work)
            .status()
            .unwrap()
            .success());
    }
    let read = |name| fs::read_to_string(work.join(format!("{name}.lean"))).unwrap();
    let join = read("Probe");
    assert!(join.contains("import ProbePart1\nimport ProbePart2"));
    for name in ["ProbePart1", "ProbePart2"] {
        assert!(read(name).contains("import ProbePart0\n"));
        assert!(!read(name).contains("import ProbePart1\n"));
    }
}

#[test]
#[ignore]
fn scalar_chain_kernel_replay() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(
        root.join("Tarn.toml"),
        format!(
            r#"name = "chain"
tarn_path = "{}"
entry = "demo"
"#,
            env!("CARGO_MANIFEST_DIR")
        ),
    )
    .unwrap();
    fs::write(
        root.join("src/Main.lean"),
        r#"import Tarn.Prelude
open Tarn.Prelude
@[internal] def square (x : Word) : Word := x * x
@[internal] def incSquare (x : Word) : Word := square x + 1
def demo (cd : Call) : May (List Word) := kernel_do
  let mut a := Array.replicate 5 0
  a := a.set! 0 (cd 4)
  return [incSquare a[0]!]
"#,
    )
    .unwrap();
    tarn(root, &["build", "--fast"], true);
    let dir = root.join(".tarn");
    let build = |mode| {
        tarn(
            &dir,
            &[
                "lean",
                "Export.graph",
                ".",
                "chain",
                "--objects",
                "1",
                "--deep-hot",
                mode,
                "--hot",
                "0",
                "--hot-frame",
                "0",
                "--bounded-joins",
                "1",
                "--beam",
                "2",
                "--moves",
                "3",
                "--shapes",
                "0",
                "--places",
                "14",
                "--simplify",
                "0",
                "--turn-jumps",
                "1",
            ],
            true,
        );
        let bytes = evmrun::from_hex(&fs::read_to_string(dir.join("chain.hex")).unwrap());
        let result =
            evmrun::World::new(&bytes).call(&evmrun::from_hex(&format!("00000000{:064x}", 3)));
        assert_eq!(result.error, None);
        assert_eq!(result.output, U256::from(10).to_be_bytes::<32>());
        result.gas
    };
    let old = build("0");
    assert!(build("1") < old);
    fs::write(
        dir.join("Trial.lean"),
        r#"import Tarn.Gen.GenArr
import Export
def main (args : List String) : IO UInt32 :=
  Tarn.Kernel.GenArr.main demo.kernel "demo.kernel" ["Export"] args
"#,
    )
    .unwrap();
    let lake = |args: &[&str], success| {
        let out = Command::new("lake")
            .args(args)
            .current_dir(&dir)
            .output()
            .unwrap();
        let log = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.status.success(), success, "{log}");
        log
    };
    let generate = |file, success| {
        lake(
            &[
                "env",
                "lean",
                "--run",
                "Trial.lean",
                "structured",
                "Artifact",
                "chain.hex",
                "chain.facts",
                file,
                "chain.low",
                "Artifact.lean",
            ],
            success,
        )
    };
    generate("chain.plan", true);
    lake(&["build", "+Artifact"], true);
    lake(&["env", "leanchecker", "Artifact"], true);
    let plan = fs::read_to_string(dir.join("chain.plan")).unwrap();
    let caller = plan.lines().find(|l| l.starts_with("FN 1 ")).unwrap();
    let prefix = caller.strip_suffix(" 1 1").unwrap();
    // A plan may claim the scratch address as a second argument, though the
    // code passes none. The kernel accepts what is written from it: the stack
    // is stated as it is, and the theorem is the same one about the same code.
    let last = |proof: &str| proof.split_once("theorem runs (cd : Call)").unwrap().1.to_owned();
    let first = fs::read_to_string(dir.join("Artifact.lean")).unwrap();
    fs::write(
        dir.join("cursor.plan"),
        plan.replace(caller, &format!("{prefix} 2 1")),
    )
    .unwrap();
    generate("cursor.plan", true);
    let second = fs::read_to_string(dir.join("Artifact.lean")).unwrap();
    assert_ne!(second, first);
    assert_eq!(last(&second), last(&first));
    lake(&["build", "+Artifact"], true);
    lake(&["env", "leanchecker", "Artifact"], true);
    // One more word than the function takes with the scratch address.
    fs::write(
        dir.join("bad.plan"),
        plan.replace(caller, &format!("{prefix} 3 1")),
    )
    .unwrap();
    assert!(generate("bad.plan", false).contains("TARN_SITE unit=2 node=? pc=36: no call of the function"));
}

fn damaged_exits(code: &[u8]) -> impl Iterator<Item = (usize, String)> + '_ {
    // Locate the checked exit even when code for cold branches follows it.
    let end = evmrun::from_hex("379050601f0160051c60051b016060f3");
    let start = code.windows(end.len()).position(|w| w == end).unwrap();
    [0, 4, 14, 15].into_iter().map(move |i| {
        let mut altered = code.to_vec();
        altered[start + i] ^= 1;
        (start + i, evmrun::to_hex(&altered))
    })
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn highlevel_returns() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fixture(dir, "tests/fixtures/mixed-returns", |_| {});
    let run = |args: &[&str]| tarn(dir, args, true);
    run(&["check"]);
    run(&["test", "--fuzz", "60"]);
    run(&["build", "--no-verify", "-j", "1"]);
    run(&["test", "--profile"]);
    optimized_budget("tests/fixtures/mixed-returns", dir);
    let audit = run(&["audit"]);
    assert!(audit.contains("contract.entry.response cd"), "{audit}");
    assert!(audit
        .contains("Axioms [propext, Quot.sound] · 2 tamper checks passed · kernel replay passed"));
    run(&["build", "--proof-only"]);
    let base = dir.join("out/mixed");
    let abi: serde_json::Value =
        serde_json::from_slice(&fs::read(base.with_extension("abi.json")).unwrap()).unwrap();
    let routes = abi.as_array().unwrap();
    assert_eq!(routes.len(), 6);
    for (name, expected) in [
        ("next", vec!["uint256"]),
        ("pair", vec!["uint256", "uint256"]),
        ("ping", vec![]),
        ("equal", vec!["bool"]),
        ("words", vec!["uint256[]"]),
        ("echo", vec!["bytes"]),
    ] {
        let route = routes.iter().find(|r| r["name"] == name).unwrap();
        let types: Vec<_> = route["outputs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|p| p["type"].as_str().unwrap())
            .collect();
        assert_eq!(types, expected, "{name}");
    }

    // Exercise the deployed, optimized runtime with nonzero trailing calldata.
    let init = evmrun::from_hex(&fs::read_to_string(base.with_extension("creation.hex")).unwrap());
    let code = evmrun::World::new(&[])
        .create(&[0; 32], &init)
        .unwrap()
        .code;
    let world = evmrun::World::new(&code);
    for (selector, width) in [("624fbfdc", 1usize), ("dc95fc7e", 32)] {
        for n in [0usize, 1, 5, 31, 32, 33, 64] {
            let mut input = evmrun::from_hex(selector);
            input.extend(U256::from(32).to_be_bytes::<32>());
            input.extend(U256::from(n).to_be_bytes::<32>());
            input.extend((0..n * width).map(|i| i as u8));
            let mut expected = input[4..].to_vec();
            expected.resize(expected.len().next_multiple_of(32), 0);
            input.extend([0xff; 32]);
            let out = world.call(&input);
            assert!(out.error.is_none());
            assert_eq!(out.output, expected);
        }
    }
    for (offset, altered) in damaged_exits(&code) {
        let supplied = format!("0x{altered}");
        let msg = tarn(dir, &["audit", &supplied], false);
        assert!(
            msg.contains(&format!("runtime mismatch at byte {offset}")),
            "{msg}"
        );
    }
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn region_return() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(
        dir.join("Tarn.toml"),
        format!(
            r#"name = "slice"
tarn_path = "{}"

[[test]]
name = "drop the first byte"
selector = "bcc0f6fa"
args = [32, 3, "0xaabbccffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"]
returns = [32, 2, "0xbbcc000000000000000000000000000000000000000000000000000000000000"]

[[test]]
name = "empty"
selector = "bcc0f6fa"
args = [32, 0]
revert = ""
"#,
            env!("CARGO_MANIFEST_DIR")
        ),
    )
    .unwrap();
    // A region supplies the slice length, forcing the array proof generator.
    fs::write(
        dir.join("src/Main.lean"),
        r#"import Tarn.Prelude
open Tarn
open Tarn.Prelude (CallBytes)

@[external "trim(bytes)(bytes)"]
def trim (bs : CallBytes) : May CallBytes := kernel_do
  if bs.len = 0 then throw []
  let mut sizes := Array.replicate 8 0
  sizes := sizes.set! 1 (wsub bs.len 1)
  return ⟨wadd bs.off 1, sizes[1]!⟩
"#,
    )
    .unwrap();
    tarn(dir, &["test"], true);
    tarn(dir, &["build", "--fast"], true);
    assert!(tarn(dir, &["build", "--proof-only"], true).contains("Tarn.Kernel.GenArr"));
    assert!(tarn(dir, &["audit"], true).contains("kernel replay passed"));

    // Force proof generation to check each damaged exit against the same kernel.
    let path = dir.join("out/slice.hex");
    let code = evmrun::from_hex(&fs::read_to_string(&path).unwrap());
    for (_, altered) in damaged_exits(&code) {
        fs::write(&path, altered).unwrap();
        let msg = tarn(dir, &["build", "--proof-only"], false);
        assert!(msg.contains("invalid dynamic return"), "{msg}");
    }
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn mixed_static_returns() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(
        dir.join("Tarn.toml"),
        format!(
            r#"name = "mixed"
tarn_path = "{}"

[[test]]
name = "empty"
selector = "5c36b186"
args = []
returns = []

[[test]]
name = "triple"
selector = "edd004e5"
args = [7]
returns = [7,8,9]
"#,
            env!("CARGO_MANIFEST_DIR")
        ),
    )
    .unwrap();
    fs::write(
        dir.join("src/Main.lean"),
        r#"import Tarn.Prelude
open Tarn
open scoped Tarn.Surface.Unchecked
@[external "ping()()"]
def ping : May Unit := pure ()
@[external "next(uint256)(uint256,uint256,uint256)"]
def next (x : U256) := (x, x + 1, x + 2)
"#,
    )
    .unwrap();
    tarn(dir, &["test"], true);
    tarn(dir, &["build", "--fast"], true);
    tarn(dir, &["build", "--proof-only"], true);
    assert!(tarn(dir, &["audit"], true).contains("kernel replay passed"));
}

#[test]
fn test_decodes_expected_and_unexpected_reverts() {
    let _guard = lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let example = Path::new("tests/fixtures/nested-calldata");
    fs::create_dir(dir.join("src")).unwrap();
    fs::copy(example.join("src/Main.lean"), dir.join("src/Main.lean")).unwrap();
    let path = dir.join("Tarn.toml");
    let manifest = fs::read_to_string(example.join("Tarn.toml"))
        .unwrap()
        .replace("../../..", env!("CARGO_MANIFEST_DIR"))
        .replace("selector = \"d15fcc5e\"", "fn = \"inspect\"");
    fs::write(&path, &manifest).unwrap();
    let pass = tarn(dir, &["test"], true);
    let traced = tarn(dir, &["test", "--trace"], true);
    let runtime = dir.join("src/test/proof.hex");
    let before = fs::read(&runtime).unwrap();
    let changed = manifest
        .lines()
        .map(|line| {
            if line.starts_with("revert = \"6dc30f14") {
                "returns = [0]"
            } else {
                line
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    fs::write(path, changed).unwrap();
    let fail = tarn(dir, &["test"], false);
    assert_eq!(before, fs::read(runtime).unwrap());
    let error = "revert with InvalidNode(index=0, got=0x5657";
    // A case that passes runs once, and says only how it ended.
    assert!(pass.contains(&format!("PASS  invalid header (1621 gas) → {error}")), "{pass}");
    assert!(!pass.contains("runtime: ") && !pass.contains(" at "), "{pass}");
    assert!(fail.contains("FAIL  invalid header (1621 gas)\n    expected return 0\n") && fail.contains(error), "{fail}");
    for log in [traced, fail] {
        assert!(log.contains("at inspect (src/Main.lean:14:"), "{log}");
        assert!(log.contains("| require! valid, InvalidNode 0 node.keccak"), "{log}");
        assert!(log.contains(", REVERT pc=0x"), "{log}");
    }
}

/// The lines of the failed or traced case `name`, without its data.
fn told<'a>(log: &'a str, name: &str) -> Vec<&'a str> {
    let from = log.lines().skip_while(|line| !line.contains(&format!("  {name} (")));
    from.skip(1).take_while(|line| line.starts_with("    ")).map(str::trim).filter(|line| !line.starts_with("runtime: ")).collect()
}

#[test]
fn a_failed_case_says_where_it_reverted() {
    // Arrange: every case expects a return of 1, and none gives it.
    let _guard = lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(dir.join("src/Main.lean"), r#"import Tarn.Prelude
open Tarn.Surface

error! TooLarge(uint256 got, uint256 most)

@[internal]
def scale (x d : U256) : Pure U256 := tarn_do
  require! d < 1000, TooLarge d 1000
  let y ← x * 3
  return ← y / d

@[external]
def total (xs : Array U256) (n d : U256) : Pure U256 := tarn_do
  let mut s : U256 := 0
  for i in [0:n.val] do
    let v ← Checked.get xs i
    let q ← scale v d
    s ← s + q
  require! s != 7
  return s

@[external]
def pay (n : U256) (ok : Bool) : Pure U256 := tarn_do
  require! ok
  require! n != 2, stringPayload "no two"
  return ← n - 3
"#).unwrap();
    let cases = [
        ("good", "total", "96, 1, 3, 1, 5"),
        ("too large", "total", "96, 1, 1000, 1, 5"),
        ("by zero", "total", "96, 1, 0, 1, 5"),
        ("overflow", "total", "96, 2, 1, 2, 5, \"0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff\""),
        ("bounds", "total", "96, 3, 1, 2, 5, 6"),
        ("seven", "total", "96, 1, 3, 1, 7"),
        ("short", "total", "1"),
        ("not ok", "pay", "5, 0"),
        ("two", "pay", "2, 1"),
        ("under", "pay", "2000, 2"),
        ("minus", "pay", "1, 1"),
    ];
    let mut manifest = format!("name = \"back\"\ntarn_path = {:?}\n", env!("CARGO_MANIFEST_DIR"));
    for (name, f, args) in cases {
        manifest += &format!("\n[[test]]\nname = {name:?}\nfn = {f:?}\nargs = [{args}]\nreturns = [1]\n");
    }
    fs::write(dir.join("Tarn.toml"), manifest).unwrap();

    // Act
    let log = tarn(dir, &["test"], false);
    let traced = tarn(dir, &["test", "--trace"], false);

    // Assert: the error, then each frame from the innermost with its line.
    let turn = |n: u32| format!("at total (src/Main.lean:17:12), turn {n} of the loop at src/Main.lean:15:2");
    let (first, second) = (turn(1), turn(2));
    let scale = "| let q ← scale v d";
    for (name, wanted) in [
        ("good", vec!["expected return 1", "got      return 5"]),
        ("too large", vec!["expected return 1", "got      revert with TooLarge(got=1000, most=1000)",
            "at scale (src/Main.lean:8:21)", "| require! d < 1000, TooLarge d 1000", &first, scale]),
        ("by zero", vec!["expected return 1", "got      revert with Panic(0x12), division or remainder by zero",
            "at scale (src/Main.lean:10:13)", "| return ← y / d", &first, scale]),
        ("overflow", vec!["expected return 1",
            "got      revert with Panic(0x11), arithmetic overflow or underflow: 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff * 3",
            "at scale (src/Main.lean:9:12)", "| let y ← x * 3", &second, scale]),
        ("bounds", vec!["expected return 1", "got      revert with Panic(0x32), array index out of bounds: index 2, length 2",
            "at total (src/Main.lean:16:12), turn 3 of the loop at src/Main.lean:15:2", "| let v ← Checked.get xs i"]),
        ("seven", vec!["expected return 1", "got      revert with no data", "at total (src/Main.lean:19:2)", "| require! s != 7"]),
        ("short", vec!["expected return 1", "got      revert with no data",
            "The ABI decoder of total(uint256[],uint256,uint256) refuses the calldata: it has 36 bytes, and the arguments take at least 100."]),
        ("not ok", vec!["expected return 1", "got      revert with no data", "at pay (src/Main.lean:24:2)", "| require! ok"]),
        ("two", vec!["expected return 1", "got      revert with Error(\"no two\")",
            "at pay (src/Main.lean:25:2)", "| require! n != 2, stringPayload \"no two\""]),
        ("under", vec!["expected return 1", "got      revert with no data",
            "The ABI decoder of pay(uint256,bool) refuses the calldata: argument 2 (bool) is 2, which the type does not hold."]),
        ("minus", vec!["expected return 1", "got      revert with Panic(0x11), arithmetic overflow or underflow: 1 - 3",
            "at pay (src/Main.lean:26:13)", "| return ← n - 3"]),
    ] {
        assert_eq!(told(&log, name), wanted, "{log}");
        assert!(told(&traced, name).starts_with(&wanted), "{traced}");
        assert!(told(&traced, name).last().unwrap().ends_with("of them its own"), "{traced}");
    }
}

#[test]
fn reader_diagnostic_codes() {
    let _guard = lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    tarn(tmp.path(), &["init", "client", "--local"], true);
    let dir = tmp.path().join("client");
    let source = dir.join("src/Main.lean");
    fs::write(&source, "import Tarn.Prelude\ndef helper (x : Nat) := x\n").unwrap();
    let log = tarn(&dir, &["check"], false);
    assert!(log.contains("[E002]") && log.contains("@[external]"), "{log}");
    fs::write(
        &source,
        r#"import Tarn.Prelude
open Tarn.Prelude
def add (cd : Call) : May (List Word) := kernel_do
  match sha256 cd (calldataSlice cd 4 32) with
  | none => return [0]
  | some v => return [v]
"#,
    )
    .unwrap();
    let log = tarn(&dir, &["check"], false);
    for part in ["[E004]", "src/Main.lean:3:4", "none", "throw []"] {
        assert!(log.contains(part), "{log}");
    }
}

/// The statement that the reader refuses, in the method or in a function that
/// it calls, with the calls that lead there. Each source is refused where it
/// says `-- here`.
#[test]
fn a_refusal_names_its_statement() {
    let _guard = lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    tarn(tmp.path(), &["init", "refusals", "--local"], true);
    let dir = tmp.path().join("refusals");
    let manifest = fs::read_to_string(dir.join("Tarn.toml")).unwrap();
    fs::write(dir.join("Tarn.toml"), manifest.split("[[").next().unwrap()).unwrap();
    let lib = r#"import Tarn.Prelude
namespace Lib
open Tarn.Surface

@[internal]
def scale (a b : U256) : Pure U256 := tarn_do
  let c ← a + b
  let d := c.val ^ b.val -- here
  require! d < 9
  return c

end Lib
"#;
    let method = |body: &str| format!("import Lib\nopen Tarn.Surface\n\n@[external]\ndef add (x y : U256) : Pure U256 := tarn_do\n{body}");
    let place = |file: &str, text: &str| {
        let (row, line) = text.lines().enumerate().find(|(_, l)| l.ends_with("-- here")).unwrap();
        format!("src/{file}.lean:{}:{}", row + 1, line.len() - line.trim_start().len())
    };
    fs::write(dir.join("src/Lib.lean"), lib).unwrap();

    // Lean's `+` before the statement must not take the blame.
    for (body, hint) in [
        ("  let z ← x + y\n  let q := Nat.gcd z.val 5 -- here\n  return .ofNat q\n", "a helper of your own"),
        ("  let mut a := Array.replicate 4 0\n  for i in [0:4] do\n    let z ← x + y\n    a[i] ← z + y -- here\n  return x\n", "a[i] := v.val"),
        ("  let mut a := Array.replicate 4 (0 : U256)\n  a[0] := x -- here\n  let v ← a[1]\n  return v\n", "Array.replicate 4 0"),
        ("  let mut s ← x + y\n  if x.val < 5 then\n    let k := x.val ^ y.val -- here\n    require! k < 9\n  return s\n", "Tarn.wexp"),
        ("  let mut s ← x + y\n  for i in [0:x.val % 6] do -- here\n    s ← s + y\n  return s\n", "let k ← n % 6"),
    ] {
        let source = method(body);
        fs::write(dir.join("src/Main.lean"), &source).unwrap();
        let log = tarn(&dir, &["check"], false);
        let at = place("Main", &source);
        assert!(log.contains(&format!("[E001] {at}")) && log.contains(hint) && !log.contains("DryRun"), "{at}: {log}");
    }

    let source = method("  let z ← x + 1\n  if z.val < 9 then\n    let w ← Lib.scale z y -- here\n    return w\n  return y\n");
    fs::write(dir.join("src/Main.lean"), &source).unwrap();
    let log = tarn(&dir, &["check"], false);
    let (inner, outer) = (place("Lib", lib), place("Main", &source));
    assert!(log.contains(&format!("[E001] {inner} in Lib.scale: ")), "{log}");
    assert!(log.contains(&format!("called at {outer} in add\n")), "{log}");
}

#[test]
fn migrated_benchmarks() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for name in ["broadcaster", "falcon512", "lean-sphincs-144"] {
        let dir = root.join("benchmarks").join(name);
        let manifest = fs::read_to_string(dir.join("Tarn.toml")).unwrap();
        let config = manifest.parse::<toml::Table>().unwrap();
        assert_eq!(dir.join(config["tarn_path"].as_str().unwrap()).canonicalize().unwrap(), root);
        let main = fs::read_to_string(dir.join("src/Main.lean")).unwrap();
        for pattern in ["[CallCtx]", ".val", "open scoped", "@[internal]", "Id.run do"] {
            assert!(!main.contains(pattern), "{name} contains {pattern}");
        }
        if name == "falcon512" {
            assert!(main.contains("import Tables"));
            assert!(dir.join("src/Tables.lean").is_file());
        }
    }
}

#[test]
#[ignore]
fn view_frames() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(dir.join("src/Helpers.lean"), r#"import Tarn.Prelude
open Tarn.Surface
namespace Example
open Tarn.Surface.Pure in
def twice (x : Nat) := x + x
def read (i : Nat) : Pure Nat := Pure.byteAt i
@[internal] def legacy (x : Nat) := Tarn.wadd (twice x) 1
end Example
"#).unwrap();
    fs::write(dir.join("src/Main.lean"), r#"import Helpers
open Tarn.Surface
def contract : Pure (List Nat) := tarn_do
  return [Example.legacy (← Example.read 0)]
"#).unwrap();
    let check = |frame: &str, success| {
        fs::write(dir.join("Tarn.toml"), format!(
            "name = 'views'\ntarn_path = '{}'\n[build]\nframes = ['{frame}', 'Example.legacy', 'Example.twice']\n",
            env!("CARGO_MANIFEST_DIR")
        )).unwrap();
        tarn(dir, &["check"], success)
    };
    assert!(check("bad..name", false).contains("build.frames"));
    assert!(check("Example.unknown", false).contains("unknown definition"));
    check("Example.read", true);
    tarn(dir, &["build", "--fast"], true);
    let frames = fs::read_to_string(dir.join("src/Export.frames")).unwrap();
    for name in ["Example.read", "Example.legacy", "Example.twice"] {
        assert!(frames.contains(name), "{frames}");
    }
    // Discovery crosses the import, preserves the source annotation
    // and leaves the tiny single-use arithmetic helper inline.
    fs::write(dir.join("Tarn.toml"), format!(
        "name = 'views'\ntarn_path = '{}'\n[build]\nframes = 'auto'\n",
        env!("CARGO_MANIFEST_DIR")
    )).unwrap();
    tarn(dir, &["build", "--fast"], true);
    let frames = fs::read_to_string(dir.join("src/Export.frames")).unwrap();
    assert!(frames.contains("Example.read"), "{frames}");
    assert!(frames.contains("Example.legacy"), "{frames}");
    assert!(!frames.contains("Example.twice"), "{frames}");
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn split_pgo_replays_and_pins_each_winner() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    for name in [
        "control-arrays/bundle",
        "control-arrays/multi",
        "control-arrays/consumer",
        "split-pgo",
        "inlining",
    ] {
        let source = root.join("tests/fixtures").join(name);
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        fs::create_dir(dir.join("src")).unwrap();
        fs::copy(source.join("src/Main.lean"), dir.join("src/Main.lean")).unwrap();
        let mut project: toml::Table = fs::read_to_string(source.join("Tarn.toml"))
            .unwrap()
            .parse()
            .unwrap();
        project["tarn_path"] = root.to_str().unwrap().into();
        fs::write(dir.join("Tarn.toml"), toml::to_string(&project).unwrap()).unwrap();
        let out = dir.join("out");
        let build = |jobs: &str| {
            let log = tarn(dir, &["build", "--no-verify", "--verify-ir", "--no-cache", "--opt-jobs", jobs], true);
            assert!(
                log.contains("Split PGO") && log.contains("Main + 1 satellites"),
                "{log}"
            );
            if name == "split-pgo" {
                assert!(log.contains("Selected inlining · rounds@advance"), "{log}");
                assert!(log.contains("Bundle --expand 1"), "{log}");
            }
            fs::read(out.join("bundle.json")).unwrap()
        };
        let manifest = build("1");
        if name == "inlining" {
            let names = fs::read_to_string(dir.join("src/Export.frames")).unwrap();
            assert_eq!(names.lines().collect::<Vec<_>>(), ["squareAt", "cubeAt"]);
            project["build"]
                .as_table_mut()
                .unwrap()
                .insert("frames".into(), "auto".into());
            fs::write(dir.join("Tarn.toml"), toml::to_string(&project).unwrap()).unwrap();
            assert_eq!(manifest, build("2"));
        }
        if name == "split-pgo" {
            assert_eq!(manifest, build("4"));
            let log = tarn(dir, &["test", "--profile"], true);
            assert!(
                log.contains("gas (revert)") && log.contains("advance · 16 entries"),
                "{log}"
            );
            // The frames of the satellites have names in a trace too.
            let log = tarn(dir, &["test", "--trace"], true);
            assert!(log.lines().any(|line| line.trim().starts_with("advance × 16 · ")), "{log}");
        }

        let read =
            |file: &str| evmrun::from_hex(fs::read_to_string(out.join(file)).unwrap().trim());
        let init = read("sat_0.creation.hex");
        let satellite = evmrun::create2_address(evmrun::PROXY, &[0; 32], &init);
        let main = project["name"].as_str().unwrap();
        let creation = read(&format!("{main}.creation.hex"));
        let mut world = evmrun::World::new(&[]);
        assert!(world.create(&[0; 32], &creation).is_err());
        world.deploy(satellite, &[0xfe]);
        assert!(world.create(&[0; 32], &creation).is_err());
        world.deploy(satellite, &read("sat_0.hex"));
        assert_eq!(
            world.create(&[0; 32], &creation).unwrap().code,
            read(&format!("{main}.hex"))
        );
    }
}

/// The numbers of one row of the frames of `tarn test --profile`: its contract, its
/// frame, exclusive and inclusive gas.
fn frame_row(line: &str) -> Option<(&str, &str, u64, u64)> {
    let fields: Vec<_> = line.trim().split(" · ").collect();
    let [contract, frame, _, own, all, _] = fields[..] else { return None };
    let gas = |s: &str, kind| s.strip_suffix(kind)?.parse().ok();
    Some((contract, frame, gas(own, " exclusive gas")?, gas(all, " inclusive gas")?))
}

#[test]
#[ignore = "requires Lake"]
fn a_profile_adds_up_over_every_contract() {
    for (path, satellite, codes) in [
        ("tests/fixtures/control-arrays/bundle", Some("mix"), "Check"),
        ("tests/fixtures/satellite-loop", Some("cubeAt"), "TableSums"),
        ("tests/fixtures/control-arrays/heaplive", None, "Heaplive"),
    ] {
        // Arrange
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        let name = fixture(dir, path, |_| {});
        tarn(dir, &["build", "--no-verify", "--opt-jobs", "1"], true);

        // Act
        let log = tarn(dir, &["test", "--profile", "--disasm"], true);
        let missing = tarn(dir, &["test", "--profile", "--disasm", "absent"], false);

        // Assert: the frames of a call spend what the call cost.
        let mut calls: Vec<(u64, Vec<_>)> = vec![];
        for line in log.lines() {
            let gas = line.split_once(" gas (").and_then(|(s, _)| s.rsplit(' ').next()?.parse().ok());
            if let Some(gas) = gas.filter(|_| line.contains(" gas (return)") || line.contains(" gas (revert)")) {
                calls.push((gas, vec![]));
            } else if line.starts_with("Total gas ") {
                calls.push((line.split(' ').nth(2).unwrap().parse().unwrap(), vec![]));
            } else if let Some(row) = frame_row(line) {
                calls.last_mut().unwrap().1.push(row);
            }
        }
        let total = calls.last().unwrap().0;
        for (gas, rows) in calls.iter().filter(|c| !c.1.is_empty()) {
            assert_eq!(rows.iter().map(|r| r.2).sum::<u64>(), *gas, "{path}: {log}");
            assert!(rows.iter().all(|r| r.2 <= r.3 && r.3 <= *gas), "{path}: {log}");
            assert!(rows.iter().any(|r| r.0 == name && r.3 == *gas), "{path}: {log}");
            assert_eq!(rows.iter().any(|r| Some(r.1) == satellite && r.0 == "sat_0"), satellite.is_some(), "{path}: {log}");
        }
        assert!(calls.iter().any(|c| !c.1.is_empty()), "{path}: {log}");
        // The listing has each instruction once, so it adds up to the total.
        let listed: u64 = log.lines().filter(|l| l.starts_with("0x"))
            .filter_map(|l| l.split_once(" runs ")?.1.split_once(" gas")?.0.trim().parse::<u64>().ok()).sum();
        assert_eq!(listed, total, "{path}: {log}");
        assert!(missing.contains("no frame `absent`"), "{missing}");

        // The check of the codes is there for a bundle and goes with it.
        let checked = dir.join(format!("out/{codes}Codes.sol"));
        assert_eq!(checked.exists(), satellite.is_some(), "{path}");
        if let Some(text) = satellite.map(|_| fs::read_to_string(&checked).unwrap()) {
            for file in [format!("{name}.hex"), "sat_0.hex".into()] {
                let code = evmrun::from_hex(fs::read_to_string(dir.join("out").join(&file)).unwrap().trim());
                assert!(text.contains(&evmrun::to_hex(&evmrun::keccak(&code))), "{file}: {text}");
            }
        }
    }
}

// A witness that the generator refuses, in Main and in a satellite. No error
// shows a number of the copy, and each names the frame that was changed.
#[test]
#[ignore = "requires Lake"]
fn a_refused_witness_names_its_frame_and_line() {
    // Arrange
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fixture(dir, "tests/fixtures/satellite-loop", |_| {});
    tarn(dir, &["build", "--no-verify", "--opt-jobs", "1"], true);
    for (file, row, changed, place) in [
        ("sat_0", "RET 30 : 4 5", "RET 30 : 5 5", "src/Main.lean:14:16 in cubeAt: the checker refuses the instruction AND"),
        ("sat_0", "CALL 3 13 :", "CALL 3 12 :", "src/Main.lean:14:16 in cubeAt: the call of the function is not at its entry"),
        ("sat_0", "BODY 2 : 9", "BODY 1 : 9", "src/Main.lean:26:2 in cubeSum (loop in `for i in [0:4] do`): a turn of the loop"),
        ("tableSums", "RET 26 : 4 5", "RET 26 : 5 5", "src/Main.lean:10:16 in squareAt: the checker refuses the instruction AND"),
    ] {
        let plan = dir.join(format!("out/{file}.plan"));
        let honest = fs::read_to_string(&plan).unwrap();
        assert_eq!(honest.matches(row).count(), 1, "{honest}");
        fs::write(&plan, honest.replace(row, changed)).unwrap();

        // Act
        let log = tarn(dir, &["build", "--proof-only"], false);
        fs::write(&plan, honest).unwrap();

        // Assert
        assert!(log.contains(place), "{place}\nin\n{log}");
        for raw in ["TARN_", "unit ", "code offset", "body ", ".lit"] {
            assert!(!log.contains(raw), "{raw} in\n{log}");
        }
    }
    tarn(dir, &["build", "--proof-only"], true);
}

// The satellite has no satellite of its own and hashes no calldata. Only its
// plan says that the loop and the leaf take the scratch address.
#[test]
#[ignore = "requires Lake"]
fn satellite_loop_passes_scratch_to_a_word_leaf() {
    // Arrange
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let source = root.join("tests/fixtures/satellite-loop");
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::copy(source.join("src/Main.lean"), dir.join("src/Main.lean")).unwrap();
    let manifest = fs::read_to_string(source.join("Tarn.toml")).unwrap();
    fs::write(dir.join("Tarn.toml"), manifest.replace("../../..", root.to_str().unwrap())).unwrap();

    // Act
    let build = tarn(dir, &["build", "--no-verify", "--opt-jobs", "2"], true);
    let verify = tarn(dir, &["build", "--proof-only"], true);

    // Assert
    assert!(build.contains("Main + 1 satellites"), "{build}");
    assert!(verify.contains("Axioms [propext, Quot.sound]"), "{verify}");
    let out = dir.join("out");
    let plan = fs::read_to_string(out.join("sat_0.plan")).unwrap();
    // Three words of the turn and the cursor; one word of the leaf and it.
    let line = |start: &str| plan.lines().find(|l| l.starts_with(start)).unwrap();
    assert_eq!(line("LOOP ").split(' ').nth(3), Some("4"), "{plan}");
    assert!(line("FN 3 ").ends_with(" 2 1"), "{plan}");

    // The tables and what is added to them make (i + 1)^2 and (i + 1)^3.
    let read = |file: &str| evmrun::from_hex(fs::read_to_string(out.join(file)).unwrap().trim());
    let mut world = evmrun::World::new(&read("tableSums.hex"));
    let at = evmrun::create2_address(evmrun::PROXY, &[0; 32], &read("sat_0.creation.hex"));
    world.deploy(at, &read("sat_0.hex"));
    let edges = (0..=256).map(U256::from).chain((0..5).map(|i| U256::MAX - U256::from(i)));
    let random = (0u32..5000).map(|i| U256::from_be_bytes::<32>(Sha256::digest(i.to_be_bytes()).into()));
    for x in edges.chain(random) {
        let terms = (0..4u64).map(|i| (x.wrapping_add(U256::from(i)) & U256::from(255)).to::<u64>() + 1);
        let want = [terms.clone().map(|i| i.pow(2)).sum::<u64>(), terms.map(|i| i.pow(3)).sum()];
        let got = world.call(&x.to_be_bytes::<32>());
        assert_eq!(got.error, None, "{x}");
        assert_eq!(got.output, want.map(|w| U256::from(w).to_be_bytes::<32>()).concat(), "{x}");
    }

    // Another number of words is another machine state: a loop or a routed
    // function without the cursor, and a leaf that takes a word after it.
    // (The leaf without it is the same state, as this cursor is a literal.)
    let forgeries = [
        ("LOOP ", " 3 4 ", " 3 3 ", "in cubeSum (loop in `for i in [0:4] do`): no loop of the kernel"),
        ("FN 5 ", " 2 1", " 1 1", "the checker refuses the instruction"),
        ("FN 3 ", " 2 1", " 3 1", "in cubeAt: no call of the function"),
    ];
    for (start, own, wrong, why) in forgeries {
        let forged = plan.replace(line(start), &line(start).replacen(own, wrong, 1));
        assert_ne!(forged, plan);
        fs::write(out.join("sat_0.plan"), forged).unwrap();
        let refused = tarn(dir, &["build", "--proof-only", "--no-cache"], false);
        assert!(refused.contains("proof generation failed") && refused.contains(why), "{refused}");
    }
    fs::write(out.join("sat_0.plan"), &plan).unwrap();
    let code = fs::read_to_string(out.join("sat_0.hex")).unwrap();
    fs::write(out.join("sat_0.hex"), format!("fe{}", &code[2..])).unwrap();
    assert!(tarn(dir, &["audit"], false).contains("satellite code hash changed"));
}

#[test]
#[ignore = "requires Lake"]
fn h1a_guarded_hash_after_precompile() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(dir.join("src/Main.lean"), r#"import Tarn.Prelude
import Tarn.Precompiles
open Tarn.Surface

@[external]
def heavy [CallCtx] (x : U256) : May Bytes32 := kernel_do
  let h ← sha256Words #[x]
  return Tarn.hashTwo h h

@[external]
def plus [CallCtx] (x : U256) : May U256 := checked! x + 1
"#).unwrap();
    fs::write(dir.join("Tarn.toml"), format!(r#"name = "guards"
tarn_path = "{}"

[[test]]
name = "plus"
selector = "0x95270080"
args = [41]
returns = [42]
"#, env!("CARGO_MANIFEST_DIR"))).unwrap();
    tarn(dir, &["build", "--no-verify", "--opt-jobs", "2"], true);
    tarn(dir, &["build", "--proof-only"], true);
    let hex = fs::read_to_string(dir.join("out/guards.hex")).unwrap();
    let world = evmrun::World::new(&evmrun::from_hex(hex.trim()));
    let mut data = evmrun::from_hex("95270080");
    data.extend(U256::from(41).to_be_bytes::<32>());
    let (out, trace) = world.profile(&data);
    assert_eq!(out.error, None);
    assert_eq!(out.output, U256::from(42).to_be_bytes::<32>());
    for op in ["STATICCALL", "KECCAK256"] {
        assert_eq!(trace.ops.get(op).map_or(0, |v| v.1), 0, "{op}");
    }
    assert!(trace.memory.iter().copied().max().unwrap_or(0) <= 64);
    assert!(out.gas < 3000, "plus cost {} gas", out.gas);

    data[..4].copy_from_slice(&evmrun::from_hex("2b451a0c"));
    let (out, trace) = world.profile(&data);
    let h = Sha256::digest(&data[4..]);
    assert_eq!(out.output, evmrun::keccak(&h.repeat(2)));
    assert_eq!(trace.ops["STATICCALL"].1, 1);
    assert_eq!(trace.ops["KECCAK256"].1, 1);
}

#[test]
#[ignore = "requires Lake"]
fn h1a_array_and_parameter_wraps() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(dir.join("src/Main.lean"), r#"import Tarn.Prelude
open Tarn Tarn.Prelude

@[internal] def wrap (x : Word) : Word := x * 1

def check (cd : Call) : May (List Word) := kernel_do
  let mut a := zeros 4
  a[0] := wrap (cd 4)
  return [a[cd 36]! + 0]
"#).unwrap();
    fs::write(dir.join("Tarn.toml"), format!(r#"name = "wraps"
entry = "check"
tarn_path = "{}"
[build]
frames = ["wrap"]
[[test]]
name = "first"
selector = "01020304"
args = [17,0]
returns = [17]
"#, env!("CARGO_MANIFEST_DIR"))).unwrap();
    tarn(dir, &["build", "--no-verify", "--opt-jobs", "2"], true);
    let cached = tarn(dir, &["build", "--no-verify", "--verify-ir"], true);
    assert!(cached.contains("cache hit"), "{cached}");
    tarn(dir, &["build", "--proof-only"], true);
}

#[test]
#[ignore = "requires Lake"]
fn h1a_strict_candidates_report_the_first_wrong_output() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(dir.join("src/Main.lean"), r#"import Tarn.Prelude
open Tarn Tarn.Prelude
def check (cd : Call) : May (List Word) := kernel_do
  return [cd 0 + 1]
"#).unwrap();
    fs::write(dir.join("Tarn.toml"), format!(r#"name = "wrong"
entry = "check"
tarn_path = "{}"
[[test]]
name = "deliberately wrong"
args = [1]
returns = [3]
"#, env!("CARGO_MANIFEST_DIR"))).unwrap();
    for mode in [&[][..], &["--fast"][..]] {
        let out = Command::new(env!("CARGO_BIN_EXE_tarn"))
            .env("TARN_STRICT_CANDIDATES", "1").current_dir(dir)
            .args(["build", "--no-verify", "--opt-jobs", "1"]).args(mode).output().unwrap();
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success());
        assert!(error.contains("optimizer candidate") && error.contains("deliberately wrong")
            && error.contains("failed in revm"), "{error}");
    }
}

#[test]
#[ignore = "requires Lake"]
fn a_manifest_that_the_source_contradicts_fails_every_build() {
    // Arrange: the source gives 2.
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(dir.join("src/Main.lean"), r#"import Tarn.Prelude
open Tarn Tarn.Prelude
def check (cd : Call) : May (List Word) := kernel_do
  require! cd 0 < 10
  return [cd 0 + 1]
"#).unwrap();
    let manifest = |cases: &str| fs::write(dir.join("Tarn.toml"), format!(
        "name = \"wrong\"\nentry = \"check\"\ntarn_path = \"{}\"\n{cases}", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let kept = || -> Vec<std::path::PathBuf> { fs::read_dir(dir.join(".tarn/failed")).map_or(vec![], |d| d.map(|e| e.unwrap().path()).collect()) };

    // Act and assert: no strict flag is needed, and Lean says who is wrong.
    manifest("[[test]]\nname = \"declared\"\nargs = [1]\nreturns = [3]\n");
    let log = tarn(dir, &["build", "--no-verify", "--opt-jobs", "1"], false);
    assert!(log.contains("tarn: workload error · ") && log.contains("test 'declared' failed in revm")
        && log.contains("so returns in Tarn.toml is wrong"), "{log}");
    assert!(!log.contains("Skipping trial") && !dir.join("out/wrong.hex").exists(), "{log}");
    assert!(kept().is_empty());

    // The flag keeps what is not a bug of the compiler.
    let log = tarn(dir, &["build", "--no-verify", "--opt-jobs", "1", "--keep-failed"], false);
    let [trial] = &kept()[..] else { panic!("{log}") };
    assert!(log.contains("Kept 1 failed trial in .tarn/failed ("), "{log}");
    for file in ["graph", "flags", "error", "code.ir", "code.facts", "code.hex"] {
        assert!(trial.join(file).exists(), "{file}\n{log}");
    }
    assert_eq!(fs::read_to_string(trial.join("calldata.hex")).unwrap(), format!("{:064x}", 1));

    // A profile that declares nothing and reverts.
    manifest("[[profile]]\nname = \"silent\"\nargs = [10]\n");
    let log = tarn(dir, &["build", "--no-verify", "--opt-jobs", "1"], false);
    assert!(log.contains("workload error") && log.contains("The Lean source reverts here too"), "{log}");

    // An unknown frame and an unknown method, before the first trial.
    for (cases, why) in [
        ("[build]\nframes = [\"absent\"]\n", "build.frames: unknown definition"),
        ("[[test]]\nname = \"f\"\nfn = \"absent\"\nreturns = []\n", "unknown ABI function absent"),
    ] {
        manifest(cases);
        let log = tarn(dir, &["build", "--fast", "--opt-jobs", "1"], false);
        assert!(log.contains("tarn: config error · ") && log.contains(why), "{log}");
        assert!(log.contains("Trials · 0 attempted"), "{log}");
    }

    // The same source with an honest manifest.
    manifest("[[test]]\nname = \"right\"\nargs = [1]\nreturns = [2]\n[[test]]\nname = \"over\"\nargs = [10]\nrevert = \"\"\n");
    tarn(dir, &["build", "--no-verify", "--opt-jobs", "1"], true);
}

#[test]
#[ignore = "requires Lake"]
fn h1a_split_pgo_with_hash_feeding_helper() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let fixture = root.join("tests/fixtures/control-arrays/bundle");
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    let source = fs::read_to_string(fixture.join("src/Main.lean")).unwrap()
        .replace("let mut a := zeros 4\n  a[0] := cd 0\n  let mut y := a[0]!", "let mut y := cd 0")
        .replace("[mix y, y]", "[Tarn.keccakOf cd [(mix y, 0, 32)], y]");
    fs::write(dir.join("src/Main.lean"), source).unwrap();
    let mut project: toml::Table = fs::read_to_string(fixture.join("Tarn.toml")).unwrap().parse().unwrap();
    project["tarn_path"] = root.to_str().unwrap().into();
    // Keep the word-only Ap entry and helper below the cap separately.
    project["build"]["max_proof_weight"] = 105.into();
    project["build"].as_table_mut().unwrap().insert("frames".into(), vec!["mix"].into());
    let value = &mut project["test"][0]["returns"][0];
    let input = value.as_str().unwrap().parse::<U256>().unwrap().to_be_bytes::<32>();
    *value = U256::from_be_bytes(evmrun::keccak(&input)).to_string().into();
    fs::write(dir.join("Tarn.toml"), toml::to_string(&project).unwrap()).unwrap();
    let log = tarn(dir, &["build", "--no-verify", "--opt-jobs", "1"], true);
    assert!(log.contains("Split PGO") && log.contains("Main + 1 satellites"), "{log}");
    assert!(!log.contains("invalid FN header"), "{log}");
    // The same graph can produce an extended header in a single contract.
    let trial = dir.join(".tarn/landed");
    fs::create_dir(&trial).unwrap();
    tarn(&dir.join(".tarn"), &["__candidate", "Export.graph", "landed", "--land", "1", "--simplify", "0"], true);
    let plan = fs::read_to_string(trial.join("code.plan")).unwrap();
    assert!(plan.lines().any(|l| l.starts_with("FN ") && l.split_whitespace().count() == 8), "{plan}");
    tarn(dir, &["build", "--proof-only"], true);
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn bounded_continuation_proofs() {
    let tmp = tempfile::tempdir().unwrap();
    let formal = Path::new(env!("CARGO_MANIFEST_DIR")).join("formal");
    let run = |args: &[&str]| {
        let output = Command::new("lake")
            .current_dir(&formal)
            .args(args)
            .output()
            .unwrap();
        let log = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.status.success(), "{log}");
        log
    };
    // make lean builds both imports before any smoke worker starts.
    let writer = tmp.path().join("Writer.lean");
    let proof = tmp.path().join("ChunkTest.lean");
    fs::write(&writer, r#"import Tarn.Gen.GenArr
import Tarn.Proof.PrefixMul
open Tarn.Kernel.GenArr Tarn.Kernel.Simplify
#print axioms Sync.inlineCall
#print axioms clonedRange
#print axioms Sync.copyRange
#print axioms prefixSite
#print axioms imagePacked
#eval do
  let steps := String.join ((List.range 1500).map fun i =>
    s!"have h{i} := tarn_step% (Eq.refl f);\n  Eq.trans h{i} <| id <|\n  ")
  let goal := "∀ (f : Nat → Prop), f = f"
  let (pr,done) := chunkProof "step" goal (steps ++ "Eq.trans h0 (funext fun _ => propext Iff.rfl)")
  IO.FS.writeFile "@PATH@" s!"import Tarn.Gen.GenArr\nnamespace ChunkTest\nset_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\n{pr}theorem done : {goal} := {done}\n#print axioms done\nend ChunkTest\n"
"#.replace("@PATH@", proof.to_str().unwrap())).unwrap();
    let deps = run(&["env", "lean", writer.to_str().unwrap()]);
    assert_eq!(deps.matches("[propext, Quot.sound]").count(), 5, "{deps}");
    let generated = fs::read_to_string(&proof).unwrap();
    assert!(generated.matches("tarn_chunk ").count() >= 10);
    assert!(generated.split("\n\n").all(|d| d.len() < 16384));
    let log = run(&["env", "lean", proof.to_str().unwrap()]);
    assert!(log.contains("[propext, Quot.sound]"), "{log}");
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn scalar_inline_certificate_binds_actual_arguments() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(
        dir.join("src/Main.lean"),
        r#"import Tarn.Prelude
open Tarn.Prelude
@[internal] def step (x y : Word) : Word := x * x + y
def demo (cd : Call) : May (List Word) := kernel_do
  return [step (cd 4) (cd 36) + step (cd 36) (cd 68)]
"#,
    )
    .unwrap();
    fs::write(
        dir.join("Tarn.toml"),
        format!(
            r#"name = "demo"
entry = "demo"
tarn_path = "{}"
optimizer_runs = 10000
[[test]]
name = "step"
selector = "01020304"
args = [3,5,7]
returns = [46]
"#,
            env!("CARGO_MANIFEST_DIR")
        ),
    )
    .unwrap();
    tarn(dir, &["build", "--no-verify", "--verify-ir"], true);
    let path = dir.join("out/demo.rewrite");
    let witness = fs::read_to_string(&path).unwrap();
    assert_eq!(witness.matches("STATE ").count(), 2, "{witness}");
    assert!(!dir.join("src/Planned.lean").exists());
    assert!(tarn(dir, &["build", "--proof-only"], true).contains("[propext, Quot.sound]"));
    let bad = witness.replacen("STATE 0 1", "STATE 1 1", 1);
    assert_ne!(witness, bad);
    fs::write(path, bad).unwrap();
    let err = tarn(dir, &["build", "--proof-only"], false);
    assert!(err.contains("Simplify.cloned"), "{err}");
}

#[test]
#[ignore = "requires Lake and the pinned Lean toolchain"]
fn prefix_mul_without_frames_or_profile() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::create_dir(root.join("src")).unwrap();
    let hashes = (1..=6)
        .map(|i: usize| {
            let tag = U256::from(i) << 224;
            let shift = 192 - i;
            format!("Tarn.keccakOf cd [(({tag} ||| (index <<< {shift})), 0, 8)]")
        })
        .collect::<Vec<_>>()
        .join(",\n    ");
    fs::write(
        root.join("src/Main.lean"),
        format!(
            r#"import Tarn.Prelude
open Tarn.Prelude
def demo (cd : Call) : May (List Word) := kernel_do
  let index := 1024 ||| (cd 4 &&& 1023)
  return [{hashes}]
"#
        ),
    )
    .unwrap();
    fs::write(
        root.join("Tarn.toml"),
        format!(
            r#"name = "demo"
entry = "demo"
tarn_path = "{}"
optimizer_runs = 10000
"#,
            env!("CARGO_MANIFEST_DIR")
        ),
    )
    .unwrap();
    tarn(root, &["build", "--no-verify", "--verify-ir"], true);
    let witness = fs::read_to_string(root.join("out/demo.rewrite")).unwrap();
    assert_eq!(
        witness
            .lines()
            .filter(|s| s.starts_with("SITE ") && s.ends_with(" 6 0"))
            .count(),
        6
    );
    assert!(tarn(root, &["build", "--proof-only"], true).contains("[propext, Quot.sound]"));
}

#[test]
#[ignore = "requires Lake"]
fn h3_inspect_expanded_entry() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(
        dir.join("Tarn.toml"),
        format!(
            "name='sample'\ntarn_path='{}'\n",
            env!("CARGO_MANIFEST_DIR")
        ),
    )
    .unwrap();
    fs::write(
        dir.join("src/Main.lean"),
        r#"import Tarn.Precompiles
import Tarn.Surface.Forward
open Tarn.Surface
@[external] def bump (x : U256) : May U256 := kernel_do
  require! x.val < 7
  checked! x + 1
"#,
    )
    .unwrap();
    let out = tarn(dir, &["audit", "--summary"], true);
    for detail in [
        "ABI routing table",
        "bump  bump(uint256) → (uint256)  1",
        "slot 0 (byte 4)  arg1 uint256  inline",
        "def contract.entry : Tarn.Call → Tarn.May (List Nat)",
        "'contract.entry' depends on axioms: [propext, Quot.sound]",
        "def bump",
        "Tarn.ABI.dispatch",
        "Tarn.ABI.AbiParam.uint256",
        "PreludeSpec",
    ] {
        assert!(out.contains(detail), "{out}");
    }
    for syntax in ["require!", "dispatchMay!", "@[external]"] {
        assert!(!out.contains(syntax), "{out}");
    }
}

#[test]
#[ignore = "requires Lake"]
fn h3_calldata_files_for_tests_and_profiles() {
    let temp = tempfile::tempdir().unwrap();
    tarn(temp.path(), &["init", "starter", "--local"], true);
    let dir = temp.path().join("starter");
    fs::create_dir(dir.join("fixtures")).unwrap();
    let manifest = dir.join("Tarn.toml");
    let mut config = fs::read_to_string(&manifest).unwrap();
    config.truncate(config.find("[[test]]").unwrap());
    for (ext, x) in [("hex", 2), ("bin", 4)] {
        let input = format!("771602f7{x:064x}{:064x}", 3);
        let path = format!("fixtures/add.{ext}");
        let data = if ext == "bin" {
            evmrun::from_hex(&input)
        } else {
            format!("0x{input}\n").into_bytes()
        };
        fs::write(dir.join(&path), data).unwrap();
        for table in ["test", "profile"] {
            config += &format!(
                "[[{table}]]\nname='{table}-{ext}'\ncalldata_file='{path}'\nreturns=[{}]\n",
                x + 3
            );
        }
    }
    fs::write(&manifest, &config).unwrap();
    let tests = tarn(&dir, &["test"], true);
    assert!(
        tests.contains("PASS  test-hex") && tests.contains("PASS  test-bin"),
        "{tests}"
    );
    let build = tarn(&dir, &["build", "--no-verify"], true);
    assert!(build.contains("2 weighted profile cases"), "{build}");
    fs::write(dir.join("fixtures/add.bin"), [0; 4]).unwrap();
    let log = tarn(&dir, &["build", "--no-verify"], false);
    assert!(log.contains("expected return"), "{log}");
    fs::write(&manifest, config + "args=[]\n").unwrap();
    let log = tarn(&dir, &["test"], false);
    assert!(
        log.contains("E012") && log.contains("calldata_file"),
        "{log}"
    );
}

#[test]
#[ignore = "requires Lake"]
fn a_build_says_what_ranks_its_layouts() {
    // Arrange
    let temp = tempfile::tempdir().unwrap();
    tarn(temp.path(), &["init", "starter", "--local"], true);
    let dir = temp.path().join("starter");
    let path = dir.join("Tarn.toml");
    let text = fs::read_to_string(&path).unwrap();
    let (head, _) = text.split_at(text.find("[[test]]").unwrap());
    let case = |table: &str| format!("[[{table}]]\nname = \"sum\"\nfn = \"add\"\nargs = [2, 3]\nreturns = [5]\n");
    let build = |cases: &str, flags: &[&str], success| {
        fs::write(&path, format!("{head}{cases}")).unwrap();
        let log = tarn(&dir, &[&["build", "--no-verify", "--opt-jobs", "1"], flags].concat(), success);
        (fs::read(dir.join("out/starter.hex")).unwrap_or_default(), log)
    };
    let gas = |log: &str| log.lines().find(|l| l.contains("Measured revm gas")).unwrap().to_owned();
    let [notice, warning, tests] = ["note: [[bench]] in Tarn.toml is deprecated", "warning: Tarn.toml has no [[profile]]", "Ranking layouts by the [[test]] cases"];
    let said = |log: &str| [notice, warning, tests].map(|line| log.matches(line).count());

    // Act
    let (new, new_log) = build(&case("profile"), &[], true);
    let (old, old_log) = build(&case("bench"), &[], true);
    let (_, both) = build(&(case("bench") + &case("profile")), &[], false);
    let (_, by_tests) = build(&case("test"), &[], true);
    let (_, by_model) = build("", &[], true);
    let (_, fast) = build("", &["--fast"], true);

    // Assert
    assert!(!new.is_empty() && new == old && gas(&new_log) == gas(&old_log), "{new_log}{old_log}");
    assert!(both.contains("tarn: config error · ") && both.contains("has both [[bench]] and [[profile]]"), "{both}");
    for (log, lines) in [(&new_log, [0, 0, 0]), (&old_log, [1, 0, 0]), (&by_tests, [0, 0, 1]), (&by_model, [0, 1, 0]), (&fast, [0, 0, 0])] {
        assert_eq!(said(log), lines, "{log}");
    }
}

#[test]
#[ignore = "requires Lake"]
fn h3_static_split_without_workload() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::copy(
        root.join("tests/fixtures/inlining/src/Main.lean"),
        dir.join("src/Main.lean"),
    )
    .unwrap();
    fs::write(dir.join("Tarn.toml"), format!(
        "name='pair'\nentry='tablePair'\ntarn_path='{}'\n[build]\nsplit='auto'\n",
        root.display()
    )).unwrap();
    let log = tarn(dir, &["build", "--no-verify", "--opt-jobs", "2"], true);
    assert!(log.contains("warning: Tarn.toml has no [[profile]] and no [[test]]: layouts are ranked by modelled gas"), "{log}");
    assert!(
        log.contains("Split static") && log.contains("Main + 1 satellites"),
        "{log}"
    );
    assert!(
        !log.contains("0 distinct layouts") && !log.contains("Skipping split layout"),
        "{log}"
    );
    tarn(dir, &["build", "--proof-only"], true);
}

#[test]
#[ignore = "requires Lake"]
fn h3_returned_allocation_from_callee() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(
        dir.join("Tarn.toml"),
        format!(
            r#"name = "alloc"
entry = "start"
tarn_path = "{}"
proof_split_segments = 2
[[test]]
name = "first"
selector = "11223344"
args = [3]
returns = [5]
"#,
            env!("CARGO_MANIFEST_DIR")
        ),
    )
    .unwrap();
    fs::write(
        dir.join("src/Main.lean"),
        r#"import Tarn.Prelude
open Tarn Tarn.Prelude
@[internal] def addTwo (a : Array Nat) (n : Nat) := a.set! 0 (a[0]! + n)
@[internal] def fresh (n : Nat) : May (Array Nat) := kernel_do
  let mut a := Array.replicate 16 (0 : Nat)
  for i in [0:(n &&& 7)] do
    a := a.set! i (n + i)
  return addTwo a 2
def start (n : Nat) : May (List Nat) := kernel_do
  require! n < 8
  let a ← fresh n
  return [a[0]!]
"#,
    )
    .unwrap();
    tarn(dir, &["test"], true);
    tarn(dir, &["build", "--fast"], true);
    let log = tarn(dir, &["build", "--proof-only"], true);
    assert!(log.contains("Axioms [propext, Quot.sound]"), "{log}");
}

#[test]
#[ignore = "requires Lake and fresh kernel replay"]
fn a_new_project_passes_every_command_as_it_is() {
    let temp = tempfile::tempdir().unwrap();
    tarn(temp.path(), &["init", "starter", "--local"], true);
    let dir = temp.path().join("starter");
    fs::write(
        dir.join("src/Proof.lean"),
        "import Tarn.Prelude\ntheorem Proof.identity (a : Nat) : a = a := rfl\n",
    )
    .unwrap();
    let config = dir.join("Tarn.toml");
    let manifest = fs::read_to_string(&config).unwrap();
    fs::write(&config, format!("theorems = [\"Proof.identity\"]\n{manifest}")).unwrap();
    let export = dir.join("out/starter.sol");

    let check = tarn(&dir, &["check"], true);
    let test = tarn(&dir, &["test"], true);
    let fast = tarn(&dir, &["build", "--fast"], true);
    assert!(!export.exists(), "nothing unproved is exported");
    let build = tarn(&dir, &["build", "--runs", "0"], true);
    let again = tarn(&dir, &["build", "--runs", "0"], true);
    let summary = tarn(&dir, &["audit", "--summary"], true);
    // Without the shortcut of `tarn`, so that the library is replayed too.
    let audit = tarn_command(&dir, &["audit"], true);

    for (log, expected) in [
        (&check, "Checked starter"), (&test, "2 passed"),
        (&fast, "Built starter (fast"), (&fast, "Not proved."),
        (&build, "Built starter (0 runs"), (&build, "Verified starter"),
        (&build, "Exported IStarter and Starter"),
        // An export is no part of what the build caches.
        (&again, "Built starter (cache hit"), (&again, "Verified starter"),
        (&summary, "add(uint256,uint256)"), (&summary, "Safety notes (unchecked & wrapping)"),
        (&audit, "User theorems"), (&audit, "Proof.identity' does not depend on any axioms"),
        (&audit, "Audit passed"), (&audit, "fresh replay of all modules"),
    ] {
        assert!(log.contains(expected), "{expected}\n{log}");
    }
    assert!(!fast.contains("Verified starter"), "{fast}");
    assert!(export.is_file());
}

#[test]
#[ignore = "requires Lake"]
fn inspect_safety_reached_helpers_and_empty_entry() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    tarn(dir, &["init", ".", "--local"], true);
    fs::write(
        dir.join("src/Helper.lean"),
        r#"import Tarn.Prelude
open Tarn.Surface
open scoped Tarn.Surface.Pure
def packed (i : Nat) : Pure Nat := tarn_do
  let x ← Pure.loadWord 4
  let y ← readU32 36
  let z ← readU16 36
  let mut a := Array.replicate 4 0
  unchecked do a[i] := x
  unchecked do return Tarn.wmul (Tarn.wadd a[i]! y) z
def unused (x : U256) := x + 99
"#,
    )
    .unwrap();
    let main = dir.join("src/Main.lean");
    fs::write(
        &main,
        r#"import Helper
open Tarn.Surface
@[external] def add (a b : U256) : Pure U256 := tarn_do
  let w : Word := ⟨a.val, a.bound⟩
  let n ← packed w.val
  let m := Tarn.wmod (Tarn.wdiv (Tarn.wsub (Tarn.wmul (Tarn.wadd n 1) 2) 3) 4) 5
  if m == 3 then revert! []
  unchecked do
    return ((a + b - b) * a / b % a) -- readU16, set!, +
"#,
    )
    .unwrap();
    let out = tarn(dir, &["audit", "--summary"], true);
    let notes = out
        .split_once("Safety notes (unchecked & wrapping)")
        .unwrap()
        .1
        .split_once("Surface specification boundary")
        .unwrap()
        .0;
    for op in [
        "+", "-", "*", "/", "%", "wadd", "wsub", "wmul", "wdiv", "wmod",
    ] {
        assert!(notes.contains(&format!("wrapping {op} in add")), "{notes}");
    }
    for (line, op) in [
        (5, "loadWord"),
        (6, "readU32"),
        (7, "readU16"),
        (9, "set!"),
        (10, "getElem!"),
    ] {
        assert!(
            notes
                .lines()
                .any(|s| s.contains(&format!("src/Helper.lean:{line}:"))
                    && s.contains(&format!("unchecked {op} in packed"))),
            "{notes}"
        );
    }
    assert!(notes.contains("unchecked do in add"), "{notes}");
    assert!(notes.contains("wrapping Word in add"), "{notes}");
    assert_eq!(notes.trim().lines().count(), 21, "{notes}");
    fs::write(
        &main,
        "import Helper\nopen Tarn.Surface\n@[external] def add (a : U256) : Pure U256 := pure a\n",
    )
    .unwrap();
    let empty = tarn(dir, &["audit", "--summary"], true);
    assert!(
        empty.contains("Safety notes (unchecked & wrapping)\n  none\n"),
        "{empty}"
    );
}

#[test]
#[ignore = "requires Lake"]
fn diag_imported_expression_and_main_offset() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    tarn(dir, &["init", ".", "--local"], true);
    let lib = dir.join("src/Math.lean");
    fs::write(&lib, "import Tarn.Surface.SurfaceAbi\nopen Tarn.Surface\ndef helper (x : U256) :=\n  x + missing\n").unwrap();
    fs::write(dir.join("src/Main.lean"), "import Math\nopen Tarn.Surface\n@[external] def add (a : U256) : Pure U256 := pure (helper a)\n").unwrap();
    let log = tarn(dir, &["check"], false);
    assert!(
        log.contains("[E001]") && log.contains("src/Math.lean:4:6 | x + missing"),
        "{log}"
    );
    fs::write(&lib, "import Tarn.Surface.SurfaceAbi\n").unwrap();
    let log = tarn(dir, &["check"], false);
    assert!(
        log.contains("[E001]")
            && log.contains("src/Main.lean:3:")
            && log.contains("pure (helper a)"),
        "{log}"
    );
}

#[test]
#[ignore = "requires Lake"]
fn init_bootstraps_missing_library_build_once() {
    // An isolated minimal package can prove the bootstrap runs without
    // removing (or rebuilding) the workspace's real library.
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let formal = dir.join("src");
    fs::create_dir_all(formal.join("Tarn/Surface")).unwrap();
    fs::write(
        formal.join("lean-toolchain"),
        include_str!("../../formal/lean-toolchain"),
    )
    .unwrap();
    fs::write(
        formal.join("lakefile.toml"),
        "name = \"tarn\"\ndefaultTargets = [\"Tarn\"]\n[[lean_lib]]\nname = \"Tarn\"\n",
    )
    .unwrap();
    for path in [
        "Tarn.lean",
        "Tarn/Prelude.lean",
        "Tarn/Surface/PreludeSpec.lean",
    ] {
        fs::write(formal.join(path), "").unwrap();
    }
    tarn(dir, &["init", "starter", "--local"], true);
    let project = dir.join("starter");
    fs::write(
        project.join("Tarn.toml"),
        "name='starter'\ntarn_path='..'\n",
    )
    .unwrap();
    // The real export will fail because this fixture has no reader.
    let first = tarn(&project, &["check"], false);
    assert!(
        first.contains("Building Tarn library")
            && formal.join(".lake/build/lib/lean/Tarn.olean").exists(),
        "{first}"
    );
    let sentinel = formal.join(".lake/build/sentinel");
    fs::write(&sentinel, "keep").unwrap();
    let second = tarn(&project, &["check"], false);
    assert!(
        !second.contains("Building Tarn library") && sentinel.exists(),
        "{second}"
    );
}

fn surface_project(dir: &Path, source: &str, config: &str) -> Vec<u8> {
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(dir.join("src/Main.lean"), source).unwrap();
    fs::write(
        dir.join("Tarn.toml"),
        format!(
            "name = \"surface\"\ntarn_path = \"{}\"\n{config}",
            env!("CARGO_MANIFEST_DIR")
        ),
    )
    .unwrap();
    tarn(dir, &["build", "--fast"], true);
    evmrun::from_hex(fs::read_to_string(dir.join("out/surface.hex")).unwrap().trim())
}

#[test]
#[ignore = "requires Lake and fresh kernel replay"]
fn dx6b_packed_external() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let code = surface_project(
        dir,
        r#"import Tarn.Prelude
open Tarn.Surface
packedLayout! Packet [a : u16, b : u8] exact
@[external] def verify (p : Packet) : Pure Bool := tarn_do return p.a == p.b
"#,
        "",
    );
    let manual = surface_project(
        &dir.join("manual"),
        r#"import Tarn.Prelude
open Tarn.Surface
open scoped Tarn.Surface.Pure
packedLayout! Packet from 4 [a : u16, b : u8] exact
def readPacket : Pure Bool := Packet.parse fun p => tarn_do return p.a == p.b
def check : Pure Bool := tarn_do
  require! (← readU32 0) == 0x8e760afe
  require! (← Pure.callValue) == 0
  readPacket
"#,
        "entry = \"check\"",
    );
    assert_eq!(code, manual);
    let selector = &evmrun::keccak(b"verify(bytes)")[..4];
    for (payload, answer) in [([0, 1, 1], U256::ONE), ([1, 1, 1], U256::ZERO)] {
        let data = [selector, &payload].concat();
        let out = evmrun::World::new(&code).call(&data);
        assert!(out.error.is_none() && !out.reverted);
        assert_eq!(out.output, answer.to_be_bytes::<32>());
        assert_eq!(out.gas, evmrun::World::new(&manual).call(&data).gas);
        println!("packed and manual {:?} cost {} gas", payload, out.gas);
    }
    for (input, value) in [
        ("8e760afe0001", U256::ZERO),
        ("8e760afe00010100", U256::ZERO),
        ("00000000000101", U256::ZERO),
        ("8e760afe000101", U256::ONE),
    ] {
        let out = evmrun::World::new(&code).sending(value).call(&evmrun::from_hex(input));
        assert!(out.reverted && out.output.is_empty(), "{input}");
    }
    let log = tarn_command(dir, &["audit"], true);
    assert!(log.contains("fresh replay of all modules"), "{log}");
}

/// The decoder, the direct read and the read whose offset simplifies to 4
/// all refer to the same word. The computed read is used first.
#[test]
fn a_tx_span_reads_the_same_calldata_word_by_both_names() {
    let _guard = lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    tarn(tmp.path(), &["init", "twice", "--local"], true);
    let dir = tmp.path().join("twice");
    fs::write(dir.join("src/Main.lean"), r#"import Tarn
open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

def twice (x : U256) : Tx (List Nat) := do
  let a ← argument 4
  let b ← argument (wadd 4 (wand 0 x.val))
  return [wadd (wadd b.val a.val) x.val]

def distant (x : U256) : Tx (List Nat) := do
  let a ← argument (wadd 4294967300 (wand 0 x.val))
  return [a.val]

contract dispatch [twice "twice(uint256)(uint256)", distant "distant(uint256)(uint256)"]

def construct (_ : U256) : Tx Unit := pure ()
tx_constructor create := construct
"#).unwrap();

    let log = tarn(&dir, &["build"], true);
    assert!(log.contains("Verified.bytecode Tx kernel type checked [propext, Quot.sound]"), "{log}");
    let hex = fs::read_to_string(dir.join("out/Witness.hex")).unwrap();
    let world = evmrun::World::new(&evmrun::from_hex(hex.trim()));
    for x in [U256::ZERO, U256::from(17), U256::MAX] {
        let mut data = calldata(&[x]);
        data[..4].copy_from_slice(&evmrun::keccak(b"twice(uint256)")[..4]);
        let out = world.call(&data);
        assert!(out.error.is_none() && !out.reverted);
        assert_eq!(out.output, (x + x + x).to_be_bytes::<32>());

        // Truncating 2^32 + 4 to a direct offset would read x instead.
        data[..4].copy_from_slice(&evmrun::keccak(b"distant(uint256)")[..4]);
        let far = world.call(&data);
        assert!(far.error.is_none() && !far.reverted);
        assert_eq!(far.output, [0; 32]);
    }
}

#[test]
fn checked_calldata_index() {
    let _guard = lake_guard();
    let temp = tempfile::tempdir().unwrap();
    let code = surface_project(
        temp.path(),
        r#"import Tarn.Prelude
open Tarn.Surface
@[external] def readAt (xs : CallArray U256) (i : U256) : Pure U256 := tarn_do
  let x ← xs.get i.val
  return x
"#,
        "",
    );
    let world = evmrun::World::new(&code);
    let read = |i| {
        // The extra word is present in calldata but outside the two-element array.
        let mut data = calldata(&[
            U256::from(64),
            i,
            U256::from(2),
            U256::from(7),
            U256::from(42),
            U256::from(99),
        ]);
        data[..4].copy_from_slice(&evmrun::keccak(b"readAt(uint256[],uint256)")[..4]);
        world.call(&data)
    };
    let out = read(U256::ONE);
    assert!(out.error.is_none() && !out.reverted);
    assert_eq!(out.output, U256::from(42).to_be_bytes::<32>());
    for i in [U256::from(2), U256::MAX] {
        let out = read(i);
        assert!(out.reverted);
        assert_eq!(
            out.output,
            evmrun::from_hex(&format!("4e487b71{:064x}", 0x32))
        );
    }
}

#[test]
#[ignore = "requires Lake"]
fn dx6b_checked_ops() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let code = surface_project(
        dir,
        r#"import Tarn.Prelude
open Tarn.Surface
@[external] def chain (a b c : U256) : Pure U256 := checked! (a + b) * c
@[external] def sub (a b : U256) : May U256 := a - b
@[external] def divide (a b : U256) : Pure U256 := checked! a / b
@[external] def modulo (a b : U256) : May U256 := a % b
@[external] def signed (a b : I128) : Pure I128 := checked! a / b
@[external] def readAt (i : U256) : Pure U256 := tarn_do
  let xs := Array.replicate 4 7
  return Checked.Operand.pack (← xs[i.val])
@[external] def writeAt (i : U256) : Pure U256 := tarn_do
  let mut xs := Array.replicate 4 7
  xs[i.val] := 9
  return Checked.Operand.pack (← xs[0])
"#,
        "",
    );
    let world = evmrun::World::new(&code);
    let check = |sig: &str, args: &[U256], result: Result<u64, u64>| {
        let mut data = calldata(args);
        data[..4].copy_from_slice(&evmrun::keccak(sig.as_bytes())[..4]);
        let out = world.call(&data);
        assert!(out.reverted || out.error.is_none(), "{sig} {:?}", out.error);
        assert_eq!(out.reverted, result.is_err(), "{sig}");
        let expected = match result {
            Ok(n) => U256::from(n).to_be_bytes::<32>().to_vec(),
            Err(n) => evmrun::from_hex(&format!("4e487b71{n:064x}")),
        };
        assert_eq!(out.output, expected, "{sig}");
    };
    let (zero, one, max) = (U256::ZERO, U256::ONE, U256::MAX);
    let chain = "chain(uint256,uint256,uint256)";
    check(chain, &[one, one, U256::from(3)], Ok(6));
    check(chain, &[max, one, zero], Err(0x11));
    check(chain, &[max, zero, U256::from(2)], Err(0x11));
    check("sub(uint256,uint256)", &[zero, one], Err(0x11));
    check("divide(uint256,uint256)", &[one, zero], Err(0x12));
    check("modulo(uint256,uint256)", &[one, zero], Err(0x12));
    check("signed(int128,int128)", &[max << 127, max], Err(0x11));
    check("signed(int128,int128)", &[one, zero], Err(0x12));
    check("readAt(uint256)", &[U256::from(3)], Ok(7));
    check("writeAt(uint256)", &[zero], Ok(9));
    for i in [U256::from(4), max] {
        check("readAt(uint256)", &[i], Err(0x32));
        check("writeAt(uint256)", &[i], Err(0x32));
    }
}

#[test]
#[ignore = "requires Lake"]
fn dx6b_loop_and_unchecked() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let source = r#"import Tarn.Prelude
open Tarn.Surface
@[external] def increment (a b : U256) : Pure U256 := tarn_do
  unchecked do return (a + 1) / b
@[external] def fill (a : U256) : Pure U256 := tarn_do
  let mut xs := Array.replicate 8 a.val
  for i in [0:xs.size] do
    let x ← xs[i]
    xs[i] := Tarn.wadd x i
  unchecked do return Checked.Operand.pack xs[3]!
"#;
    let code = surface_project(dir, source, "");
    let raw = source.replace("in [0:xs.size] do", "in [0:xs.size] do unchecked do")
        .replace("let x ← xs[i]", "let x := xs[i]");
    assert_eq!(code, surface_project(&dir.join("raw"), &raw, ""));
    let graph = fs::read_to_string(dir.join("src/Export.graph")).unwrap();
    assert!(!graph.contains("4e487b71"), "{graph}");
    let world = evmrun::World::new(&code);
    for (sig, args, expected) in [
        ("increment(uint256,uint256)", vec![U256::MAX, U256::ONE], 0),
        ("increment(uint256,uint256)", vec![U256::ONE, U256::ZERO], 0),
        ("fill(uint256)", vec![U256::ONE], 4),
    ] {
        let mut data = calldata(&args);
        data[..4].copy_from_slice(&evmrun::keccak(sig.as_bytes())[..4]);
        let out = world.call(&data);
        assert!(out.error.is_none() && !out.reverted);
        assert_eq!(out.output, U256::from(expected).to_be_bytes::<32>());
    }
}

#[test]
#[ignore = "requires Lake"]
fn dx6b_effects() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    tarn(dir, &["init", ".", "--local"], true);
    for read in ["wordAt 4", "Pure.wordAt 4"] {
        fs::write(
            dir.join("src/Main.lean"),
            format!("import Tarn.Prelude\nopen Tarn.Surface\ndef bad [ChainCtx] : U256 := {read}\n@[external] def add (x : U256) := x\n"),
        )
        .unwrap();
        let err = tarn(dir, &["check"], false);
        assert!(err.contains("[E017] src/Main.lean:3:29") && err.contains("Stage violation"), "{err}");
    }
}

/// Two methods write different slots and a fallback returns.
const TWO_WRITES: &str = "\
W 0
W 32
effect Return - 1
U 2
wadd 1 3
effect SStore - 3 4
effect Return 5 4 1
E 0 3
effect Select - 7 6 2
U 1
wadd 1 9
effect SStore - 9 10
effect Return 11 10 1
E 0 9
effect Select - 13 12 8
O 14
";

#[test]
fn the_scout_calls_a_code_too_large_only_past_a_quarter_over_the_limit() {
    // Arrange
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("entry.graph"), TWO_WRITES).unwrap();
    // How many layouts it made, and what it says of a code that is too large.
    let ask = |limit: usize, image: usize| {
        let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir).env("TARN_TIME", "1")
            .args(["lean", "entry.graph", ".", "Witness", "--scout", &limit.to_string(), "--image", &image.to_string()]).output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let said = fs::read_to_string(dir.join("Witness.scout")).ok()
            .map(|said| said.split_whitespace().map(|n| n.parse().unwrap()).collect::<Vec<usize>>());
        (String::from_utf8(out.stdout).unwrap().matches("[scout]").count(), said)
    };
    let names = || {
        let mut names: Vec<_> = fs::read_dir(dir).unwrap().map(|file| file.unwrap().file_name()).collect();
        names.sort();
        names
    };

    // Act
    let (layouts, said) = ask(1, 0);
    let [least, 1, alone] = said.unwrap()[..] else { panic!("the bytes, the cutoff and the bytes with nothing shared") };
    let enough = (1..).find(|limit| limit * 125 / 100 >= least).unwrap();

    // Assert
    assert!(least <= alone && layouts > 1);
    assert_eq!(ask(24_576, 0), (0, None), "the first layout of the search is enough");
    for file in names() { if file != "entry.graph" { fs::remove_file(dir.join(file)).unwrap(); } }
    assert_eq!(ask(enough - 1, 0), (layouts, Some(vec![least, (enough - 1) * 125 / 100, alone])));
    // What follows the code takes its place.
    assert_eq!(ask(enough + 99, 100).1, Some(vec![least, (enough - 1) * 125 / 100, alone]));
    assert_eq!(names(), ["Witness.price", "Witness.scout", "entry.graph"], "the search ends with no code");
    // What a split reads of a full search: the bytes of each method.
    let price = fs::read_to_string(dir.join("Witness.price")).unwrap();
    assert!(price.starts_with("shared 0\nsize 1 "), "{price}");
    assert_eq!(price.matches("\nsize ").count(), 2, "{price}");
    assert_eq!(ask(enough, 0).1, None, "the full search may still find one that fits");
    assert_eq!(ask(enough + 100, 100).1, None);
    assert!(names().contains(&"Witness.hex".into()), "and has gone on");
}

#[test]
fn a_search_makes_the_same_code_whether_the_scout_is_asked_or_not() {
    // Arrange
    let tmp = tempfile::tempdir().unwrap();
    // The trace but for the scout's lines and what its phase took, and the files.
    let build = |name: &str, more: &[&str]| {
        let dir = tmp.path().join(name);
        fs::create_dir(&dir).unwrap();
        fs::write(dir.join("entry.graph"), TWO_WRITES).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(&dir)
            .args(["lean", "entry.graph", ".", "Witness"]).args(more).output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let mut files: Vec<_> = fs::read_dir(&dir).unwrap().map(|file| file.unwrap().path())
            .map(|path| (path.file_name().unwrap().to_owned(), fs::read(&path).unwrap())).collect();
        files.sort();
        (String::from_utf8(out.stdout).unwrap(), files)
    };

    for small in ["0", "1"] {
        // Act: with none, with one that the first layout answers and with one
        // that makes layouts of its own, the smallest limit that is not over.
        let plain = build(&format!("plain{small}"), &["--small", small]);
        let first = build(&format!("first{small}"), &["--small", small, "--scout", "24576"]);
        let own = (1..).map(|limit| build(&format!("own{small}-{limit}"), &["--small", small, "--scout", &limit.to_string()]))
            .find(|(_, files)| files.iter().all(|(name, _)| name != "Witness.scout")).unwrap();

        // Assert
        assert!(plain == first, "small {small}, the first layout is enough");
        assert!(plain == own, "small {small}, after layouts of the scout");
    }
}

#[test]
fn tx_schedules_match_across_worker_counts() {
    // Arrange
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("entry.graph"), TWO_WRITES).unwrap();

    // Act
    let run = |jobs: &str, flags: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir)
            .env("TARN_JOBS", jobs).env_remove("TARN_TIME")
            .args(["lean", "entry.graph", jobs, "Witness"]).args(flags).output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let files = ["hex", "plan", "gas", "price"].map(|ext| fs::read(dir.join(jobs).join(format!("Witness.{ext}"))).unwrap());
        (String::from_utf8(out.stdout).unwrap(), files)
    };
    let one = run("1", &["--small", "1"]);
    let four = run("4", &["--small", "1", "--record", "1"]);

    // Assert
    assert!(one.0.contains("each method"));
    assert_eq!(one, four);

    // Several processes share their workers. One that finds a single slot works
    // on its first thread, and one that finds none waits for it.
    let slots = dir.join("slots");
    fs::create_dir(&slots).unwrap();
    for taken in [0, 3, 4] {
        let mut held: Vec<_> = (0..taken).map(|i| {
            let file = fs::File::create(slots.join(i.to_string())).unwrap();
            file.lock().unwrap();
            file
        }).collect();
        let mut started = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir)
            .env("TARN_JOBS", "4").env("TARN_SLOTS", &slots).env_remove("TARN_TIME").stdout(Stdio::piped()).stderr(Stdio::piped())
            .args(["lean", "entry.graph", "shared", "Witness", "--small", "1"]).spawn().unwrap();
        if taken == 4 {
            std::thread::sleep(std::time::Duration::from_millis(500));
            assert!(started.try_wait().unwrap().is_none(), "it works without a slot");
            held.clear();
        }
        let out = started.wait_with_output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(String::from_utf8(out.stdout).unwrap(), one.0, "{taken} slots taken");
        for (ext, bytes) in ["hex", "plan", "gas", "price"].iter().zip(&one.1) {
            assert_eq!(&fs::read(dir.join(format!("shared/Witness.{ext}"))).unwrap(), bytes, "{taken} slots taken, {ext}");
        }
        drop(held);
    }

    // Without a lock it makes nothing, and does not say that there is no layout.
    let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir)
        .env("TARN_JOBS", "4").env("TARN_SLOTS", dir.join("entry.graph")).env_remove("TARN_TIME")
        .args(["lean", "entry.graph", "unslotted", "Witness", "--small", "1"]).output().unwrap();
    let why = String::from_utf8(out.stderr).unwrap();
    assert_eq!(out.status.code(), Some(2), "{why}");
    assert!(why.contains("cannot take a slot for a worker in "), "{why}");
    assert!(!dir.join("unslotted").exists());

    // Timing adds lines to the trace and changes no file.
    let timed = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir).env("TARN_JOBS", "2").env("TARN_TIME", "1")
        .args(["lean", "entry.graph", "timed", "Witness", "--small", "1"]).output().unwrap();
    let said = String::from_utf8(timed.stdout).unwrap();
    for line in ["[time] structured, layouts for size: ", "[time] structured, each method: ", "[probe] arm 0x", " frames, "] {
        assert!(said.contains(line), "{line}: {said}");
    }
    for (ext, bytes) in ["hex", "plan", "gas", "price"].iter().zip(&one.1) {
        assert_eq!(&fs::read(dir.join(format!("timed/Witness.{ext}"))).unwrap(), bytes, "{ext}");
    }
    fs::write(dir.join("entry.graph"), TWO_WRITES.replace("U 2\n", "U 3\n")).unwrap();
    let replay = run("4", &["--small", "1", "--replay", "1"]);
    assert!(replay.0.contains("replayed method schedules"));
    assert_ne!(replay.1[0], one.1[0]);
    assert_eq!(replay.1, run("1", &["--small", "1"]).1);

    // Replaying a gas winner without a separate baseline must preserve
    // the bytes, witness plan and price, including the regression allowance.
    for regress in ["0", "17"] {
        let flags = ["--byte-gas", "1530", "--max-regress", regress];
        let recorded = run("1", &[&flags[..], &["--record", "1"]].concat());
        let replayed = run("1", &[&flags[..], &["--replay", "1"]].concat());
        assert!(replayed.0.contains("replayed method schedules"));
        assert_eq!(recorded.1, replayed.1);
    }

    // A discarded trial removes an earlier declaration at the same path.
    let (trace, _) = run("1", &["--fast", "1", "--witness-limit", "1"]);
    assert!(trace.contains("first layout") && !trace.contains("each method"));
    assert!(!dir.join("1/Witness.lean").exists());
}
