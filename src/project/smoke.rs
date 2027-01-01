//! Run with make check-smoke.
//! Smoke workers own their project directories and import the prebuilt Lean library.
use ruint::aliases::U256;
use std::{env, fs, path::Path, process::{Command, Stdio}};

mod bundled;
mod count;
mod divided;
mod faults;
mod fixture;
mod lifecycle;
mod security;

// The non-ignored tests (including security.rs) also run without make lean.
static LAKE: std::sync::Mutex<()> = std::sync::Mutex::new(());

// A failed assertion must not turn every subsequent test into a lock error.
fn lake_guard() -> std::sync::MutexGuard<'static, ()> {
    LAKE.lock().unwrap_or_else(|e| e.into_inner())
}

fn tarn(dir: &Path, args: &[&str], success: bool) -> String {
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
    fs::remove_file(src.join("Spec.lean")).unwrap();
    fs::write(dir.join("Tarn.toml"), "name = 'sample'\nentry = 'Selected'\n").unwrap();
    fs::write(src.join("Statements.lean"), include_str!("../../tests/tx/fixed/src/Statements.lean").replace("dispatch", "Selected")).unwrap();
    let lakefile = src.join("lakefile.toml");
    let package = fs::read_to_string(&lakefile).unwrap();
    fs::write(lakefile, package.replace("roots = [", "roots = ['Shared', 'Left', 'Right', ")).unwrap();
    fs::write(src.join("Shared.lean"), r#"import Tarn
open Tarn.Surface
def sharedWord (x : U256) : Pure U256 := pure x
def helperWord (x : U256) : Tx U256 := pure x
def visibleWord (x : U256) : Tx U256 := helperWord x
def twoWords (x : U256) : Tx (List Nat) := pure [x.val, x.val]
"#).unwrap();
    fs::write(src.join("Left.lean"), r#"import Shared
contract Other [sharedWord "foo(uint256)(uint256)", helperWord, twoWords "twoWords(uint256)(uint256,uint256)"]
"#).unwrap();
    let right = r#"import Shared
tx_inline helperWord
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
        serde_json::from_slice(&fs::read(dir.join("out/Sample.abi.json")).unwrap()).unwrap();
    assert_eq!(abi.iter().map(|f| f["name"].as_str().unwrap()).collect::<Vec<_>>(), ["visibleWord", "foo"]);
    assert!(!fs::read_to_string(dir.join("out/Witness.graph")).unwrap().starts_with("DYNAMIC_RETURN"));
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
fn pure_call_bytes_has_an_ordered_bytecode_proof() {
    let _guard = lake_guard();
    let tmp = tempfile::tempdir().unwrap();
    tarn(tmp.path(), &["init", "sample", "--local"], true);
    let dir = tmp.path().join("sample");
    // Keep the Lake package and replace the entire starter counter, including its proofs.
    fs::remove_file(dir.join("src/Spec.lean")).unwrap();
    fs::write(dir.join("Tarn.toml"), "name = 'sample'\nentry = 'dispatch'\n").unwrap();
    fs::write(dir.join("src/Statements.lean"), include_str!("../../tests/tx/fixed/src/Statements.lean")).unwrap();
    fs::write(dir.join("src/Main.lean"), r#"import Tarn
open Tarn.Surface

def byteCount (data : CallBytes) : Pure U256 := pure (Tarn.Word256.ofNat data.len)
contract dispatch [byteCount]
"#).unwrap();
    tarn(&dir, &["build"], true);
    let log = tarn(&dir, &["audit", "--claim", "Statements.Verified.bytecode", "--strict-axioms"], true);
    assert!(log.contains("Tarn.Tx.Tree") && log.contains("[propext, Quot.sound]"), "{log}");
}

#[test]
#[ignore = "requires make lean"]
fn entry_probe_refreshes_join_after_before_elaborating_main() {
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
        ("lean g out k --form 1", "unknown option --form"),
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
        ("evm many out k", "Export one ordered entry"),
        ("lean g out k --placed 1", "unknown option --placed"),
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
    {
        let path = root.join("formal");
        let file = "src/lakefile.toml";
        for (name, flags, kept, said) in [
            ("release", &[][..], format!("rev = \"{tag}\"\n"), format!("Tarn library: {tag} of https://github.com/sm-stack/tarn\n")),
            ("other", &["--rev", "v9.9.9"], "rev = \"v9.9.9\"\n".into(), "Tarn library: v9.9.9 of https://github.com/sm-stack/tarn\n".into()),
            ("local", &["--local"], format!("path = \"{}\"\n", path.display()), format!("Tarn library: the checkout {} (--local)", root.display())),
        ] {
            let dir = name;
            let args: Vec<_> = ["init", dir].into_iter().chain(flags.iter().copied()).collect();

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
    tarn(dir, &["init", ".", "--local"], true);
    let manifest = |test: &str| fs::write(dir.join("Tarn.toml"),
        format!("name = 'p'\n[[test]]\nname = 'case'\n{test}\n")).unwrap();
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
        ("returns = []\n[build]\nframes = ['no name']", "unknown field `build`"),
    ] {
        manifest(test);
        let (code, log) = refused(dir, &["build", "--no-verify"]);
        assert_eq!(code, Some(1), "{test}\n{log}");
        assert!(log.contains(why), "{test}\n{log}");
    }
}

fn calldata(words: &[U256]) -> Vec<u8> {
    let mut data = vec![0; 4];
    for word in words {
        data.extend(word.to_be_bytes::<32>());
    }
    data
}

fn surface_project(dir: &Path, source: &str) -> Vec<u8> {
    fixture::package(dir, "sample", "dispatch", source);
    let log = tarn(dir, &["build"], true);
    assert!(log.contains("Verified.bytecode Tx kernel type checked [propext, Quot.sound]"), "{log}");
    evmrun::from_hex(fs::read_to_string(dir.join("out/Witness.hex")).unwrap().trim())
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
        r#"import Tarn
open Tarn.Surface
def readAt (xs : CallArray U256) (i : U256) : Tx U256 := do
  Tarn.Core.req (decide (i.val < xs.len)) (panicPayload 0x32)
  return ← xs.item i.val
contract dispatch [readAt]
"#,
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
    let _guard = lake_guard();
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let code = surface_project(
        dir,
        r#"import Tarn
open Tarn hiding dispatch signed
open Tarn.Surface Tarn.Tx
def chain (a b c : U256) : Tx U256 := tarn_do
  let x ← a + b
  let y ← x * c
  return y
def sub (a b : U256) : Tx U256 := tarn_do
  let x ← a - b
  return x
def divide (a b : U256) : Tx U256 := tarn_do
  let x ← a / b
  return x
def modulo (a b : U256) : Tx U256 := tarn_do
  let x ← a % b
  return x
def signed (a b : I128) : Tx I128 := tarn_do
  let x ← a / b
  return x
def readAt (i : U256) : Tx U256 := do
  let mut xs : Array U256 := #[]
  for _ in [0:4] do xs := xs.push 7
  Checked.get xs i.val
def writeAt (i : U256) : Tx U256 := do
  let mut xs : Array U256 := #[]
  for _ in [0:4] do xs := xs.push 7
  let ys ← Checked.set xs i.val 9
  Checked.get ys 0
contract dispatch [chain, sub, divide, modulo, signed, readAt, writeAt]
"#,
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
fn scout_keeps_a_loop_that_fits_after_modular_simplification() {
    // The sum at the exit is masked to seven bits. Without the loop's
    // lazy_mod rewrite even the smallest probe includes a large modulus.
    let tmp = tempfile::tempdir().unwrap();
    fs::write(tmp.path().join("entry.graph"), "W 0\nU 0\neffect Carry - 1\neffect Carry 2 1\neffect Head 3 2 3\n\
        U 10\nS 2 5\nU 1\nwadd 2 7\nwadd 3 0\neffect Carry 4 8\neffect Carry 10 9\neffect Next 11 10 11\n\
        effect Quit 4 3\nS 2 0\neffect Select 4 14 12 13\nU 7f\nD 3 16\nU d16ffe3d20d176b2a7d92533fe20d047\n\
        wmod 17 18\neffect Return 4 19\neffect Select 4 6 15 20\nO 21\n").unwrap();
    let build = |out: &str, flags: &[&str]| {
        let done = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(tmp.path())
            .args(["lean", "entry.graph", out, "Witness", "--fit", "43"]).args(flags).output().unwrap();
        assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
        let dir = tmp.path().join(out);
        assert!(!dir.join("Witness.scout").exists(), "discarded a fitting loop");
        fs::read_to_string(dir.join("Witness.hex")).unwrap()
    };

    let full = build("full", &[]);
    let scouted = build("probed", &["--scout", "43"]);

    assert!(full.trim().len() / 2 <= 43);
    assert_eq!(scouted, full);
}

#[test]
fn oversized_scout_skips_witness_and_both_region_searches() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("Witness.graph"), TWO_WRITES).unwrap();
    fs::write(dir.join("Shared.graph"), TWO_WRITES.replace("SStore", "Enter")).unwrap();
    fs::write(dir.join("Shared.region.graph"),
        "effect Param(0) -\neffect Param(1) 0\neffect SStore 1 0 1\neffect Back 2\nO 3\n").unwrap();
    let run = |name: &str, flags: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir).env("TARN_TIME", "1")
            .args(["lean", &format!("{name}.graph"), ".", name]).args(flags).output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap()
    };

    // Both halves of the exporter's early split protocol must report over.
    for name in ["Witness", "Shared"] {
        let mut flags = vec!["--fit", "8", "--scout", "8"];
        if name == "Shared" { flags.extend(["--region", "Shared.region.graph"]); }
        let trace = run(name, &flags);
        assert!(trace.contains("[scout]") && !trace.contains(", each method:"), "{trace}");
        assert!(!dir.join(format!("{name}.hex")).exists());
        let report = fs::read_to_string(dir.join(format!("{name}.scout"))).unwrap();
        let sizes: Vec<usize> = report.split_whitespace().map(|n| n.parse().unwrap()).collect();
        assert!(matches!(sizes[..], [least, 10, _] if least > 10), "{report}");
    }

    // A direct regional comparison has no --scout. Clear stale outputs even
    // when the probe makes both the gas and size searches unnecessary.
    let compare = |bytes: usize, limit: usize| {
        fs::write(dir.join("Witness.price"), format!("bytes {bytes}\nover 1\n")).unwrap();
        run("Shared", &["--fit", &limit.to_string(), "--region", "Shared.region.graph", "--beside", "Witness.price"])
    };
    for ext in ["hex", "lean", "plan"] { fs::write(dir.join(format!("Shared.{ext}")), "stale").unwrap(); }
    let trace = compare(51_928, 8);
    assert!(trace.contains("not kept: scout") && !trace.contains("layouts for"), "{trace}");
    for ext in ["hex", "lean", "plan"] { assert!(!dir.join(format!("Shared.{ext}")).exists()); }

    // Recovery after a failed split must reach both full searches even
    // though the exporter's ordinary regional comparison has no --scout.
    let recovered = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir)
        .env("TARN_FULL_SEARCH", "1").env("TARN_TIME", "1")
        .args(["lean", "Shared.graph", ".", "Shared", "--fit", "8", "--region", "Shared.region.graph",
            "--beside", "Witness.price"]).output().unwrap();
    assert!(recovered.status.success(), "{}", String::from_utf8_lossy(&recovered.stderr));
    let trace = String::from_utf8(recovered.stdout).unwrap();
    assert!(!trace.contains("[scout]") && trace.contains("layouts for gas") && trace.contains(" B at the least,"), "{trace}");

    // At exactly 125% there is no probe. Above it a region that saves the
    // contract must get the identical full search and witness.
    let artifacts = || ["hex", "gas", "plan", "sites"].map(|ext| fs::read(dir.join(format!("Shared.{ext}"))).unwrap());
    let near = compare(1250, 1000);
    assert!(!near.contains("[scout]") && near.contains("layouts for gas"), "{near}");
    let expected = artifacts();
    let rescued = compare(51_928, 1000);
    assert!(rescued.contains("[scout]") && rescued.contains("layouts for gas"), "{rescued}");
    assert_eq!(artifacts(), expected);
    assert!(!compare(51_928, 0).contains("[scout]"));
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
        let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(&dir).env_remove("TARN_TIME")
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
    // Default gas flags from TxExport and the low-level --objects variant.
    // Both take the CLI's project=false path through each_method.
    for objects in [false, true] {
        let mut flags = vec!["--verify-ir", "--witness-limit", "24576", "--runs", "200", "--byte-gas", "1530",
            "--fit", "24576", "--scout", "24576", "--zero-offset", "65535"];
        if objects { flags.extend(["--objects", "1"]); }
        let one = run("1", &flags);
        assert!(one.0.contains("each method"), "{}", one.0);
        assert_eq!(one, run("2", &flags), "objects={objects}");
    }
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

#[test]
fn a_warm_whole_code_is_the_cold_one() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let graph = root.join("input.graph");
    fs::write(&graph, "effect Param(0) -\nW 4\nU 0\neffect SStore 0 1 2\neffect Back 3\nO 4\n").unwrap();
    let cache = root.join("cache");
    let run = |name: &str, cached: bool, verify: bool, scout: &str| {
        let out = root.join(name);
        let mut command = Command::new(env!("CARGO_BIN_EXE_tarn"));
        command.arg("lean").arg(&graph).arg(&out).args(["Witness", "--scout", scout])
            .env_remove("TARN_TIME").env_remove("TARN_CACHE");
        if cached { command.env("TARN_CACHE", &cache); }
        if verify { command.env("TARN_CACHE_VERIFY", "1"); }
        let log = command.output().unwrap();
        assert!(log.status.success(), "{log:?}");
        let files: std::collections::BTreeMap<_,_> = fs::read_dir(out).unwrap().map(|e| {
            let e = e.unwrap();
            (e.file_name(), fs::read(e.path()).unwrap())
        }).collect();
        (files, log.stdout, log.stderr)
    };
    for (i, limit) in ["24576", "1"].into_iter().enumerate() {
        let cold = run(&format!("cold{i}"), false, false, limit);
        assert_eq!(cold, run(&format!("first{i}"), true, false, limit));
        assert_eq!(cold, run(&format!("warm{i}"), true, false, limit));
        assert_eq!(cold, run(&format!("verified{i}"), true, true, limit));
    }
    assert_eq!(fs::read_dir(cache.join("codes")).unwrap().count(), 2);
}

#[test]
fn variants_side_by_side_give_the_serial_trace() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let graph = root.join("main.graph");
    fs::write(&graph,"effect Param(0) -\nW 4\nW 36\nU 0\nwadd 1 3\neffect SStore 0 4 2\neffect Back 5\nO 6\n").unwrap();
    let mut first = None;
    for cached in [false,true] {
        for jobs in ["1","2","4","8"] {
            let out = root.join(format!("{cached}{jobs}"));
            let mut command = Command::new(env!("CARGO_BIN_EXE_tarn"));
            command.arg("lean").arg(&graph).arg(&out).args(["Witness","--runs","2000","--fit","24576"])
                .env("TARN_TIME","1").env("TARN_JOBS",jobs).env_remove("TARN_CACHE");
            if cached { command.env("TARN_CACHE",root.join("cache")).env("TARN_CACHE_VERIFY","1"); }
            let log = command.output().unwrap();
            assert!(log.status.success(), "{log:?}");
            let trace=String::from_utf8(log.stdout).unwrap().lines().filter(|l|!l.contains("[time]") && !l.contains("[probe]")).collect::<Vec<_>>().join("\n");
            let files: std::collections::BTreeMap<_,_> = fs::read_dir(out).unwrap().map(|e| {
                let e = e.unwrap();
                (e.file_name(), fs::read(e.path()).unwrap())
            }).collect();
            let output=(files,trace);
            assert_eq!(first.get_or_insert_with(||output.clone()),&output);
        }
    }
}

#[test]
fn a_stretch_from_disk_is_the_search() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let graph = root.join("input.graph");
    fs::write(&graph, include_str!("../regression/wide.graph")).unwrap();
    let mut first = None;
    for jobs in ["1", "4"] {
        for mode in ["off", "cold", "warm"] {
            let out = root.join(format!("{jobs}-{mode}"));
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_tarn"));
            cmd.arg("lean").arg(&graph).arg(&out)
                .args(["Witness", "--verify-ir", "--beam", "2", "--moves", "3", "--again", "0"])
                .env_remove("TARN_CACHE").env("TARN_TIME", "1").env("TARN_JOBS", jobs);
            if mode != "off" { cmd.env("TARN_CACHE", root.join(jobs)); }
            if mode == "warm" { cmd.env("TARN_CACHE_VERIFY", "1"); }
            let result = cmd.output().unwrap();
            assert!(result.status.success(), "{result:?}");
            let files: std::collections::BTreeMap<_,_> = fs::read_dir(out).unwrap().map(|entry| {
                let e = entry.unwrap();
                (e.file_name(), fs::read(e.path()).unwrap())
            }).collect();
            assert!(first.get_or_insert_with(|| files.clone()) == &files, "{jobs} {mode}");
            if mode == "warm" {
                let log = String::from_utf8(result.stdout).unwrap();
                assert!(log.contains("stretch hits=") && !log.contains("stretch hits=0 "), "{log}");
            }
        }
    }
}
