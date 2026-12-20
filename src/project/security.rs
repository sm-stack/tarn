//! End-to-end negative tests run by make test.
use super::{tarn_command as tarn, LAKE};
use evmrun::{create2_address, from_hex, keccak, to_hex, World, PROXY};
use std::{fs, path::Path};

#[test]
fn audit_rejects_hidden_tokens_and_shadow_declarations() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().join("shadow");
    tarn(tmp.path(), &["init", "shadow"], true);
    let main = dir.join("src/Main.lean");
    let good = fs::read_to_string(&main).unwrap();
    let hole = concat!("sor", "ry");
    let option = concat!("skip", "KernelTC");
    for (source, diagnostic) in [
        (format!("def q := \"\nexample : False := by {hole}\n\"").as_str(), "multiline string"),
        (format!("def q := '\"'\nexample : False := by {hole}").as_str(), format!("token {hole}").as_str()),
        (format!("set_option debug.{option} true").as_str(), format!("token {option}").as_str()),
        ("macro_rules", "token macro_rules"),
        ("run_cmd pure ()", "token run_cmd"),
        ("@[delab app.add] def fake := 0", "token delab"),
        ("@[app_delab add] def fake := 0", "token app_delab"),
        ("@[app_unexpander add] def fake := 0", "token app_unexpander"),
        ("@[formatter Lean.Parser.Term.app] def fake := 0", "token formatter"),
        ("@[parenthesizer Lean.Parser.Term.app] def fake := 0", "token parenthesizer"),
        ("namespace Verified\nnamespace Tarn\ndef Runs (_ : _root_.Tarn.Call) (_ : List Nat) (_ : _root_.Tarn.Outcome) : Prop := True\nend Tarn\nend Verified", "reserved Verified.Tarn"),
    ] {
        fs::write(&main, format!("{good}\n{source}\n")).unwrap();
        let log = tarn(&dir, &["audit"], false);
        assert!(log.contains(diagnostic), "{log}");
    }
}

#[test]
fn audit_rejects_a_modified_core_in_another_checkout() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let formal = root.join("formal");
    fs::create_dir_all(formal.join("Tarn/Surface")).unwrap();
    for path in [
        "lean-toolchain",
        "lakefile.toml",
        "Tarn/Prelude.lean",
        "Tarn/Surface/PreludeSpec.lean",
        "Tarn/Lang.lean",
        "Tarn/Plain.lean",
        "Tarn/Evm.lean",
        "Tarn/Check.lean",
        "Tarn/Core.lean",
        "Tarn/DynamicReturnDef.lean",
        "Tarn/IR.lean",
    ] {
        fs::copy(Path::new("formal").join(path), formal.join(path)).unwrap();
    }
    tarn(root, &["init", "client"], true);
    let dir = root.join("client");
    fs::write(
        dir.join("Tarn.toml"),
        "name = 'client'\ntarn_path = '..'\n",
    )
    .unwrap();
    for name in ["Evm", "Check", "Core"] {
        let file = formal.join(format!("Tarn/{name}.lean"));
        let original = fs::read_to_string(&file).unwrap();
        fs::write(&file, format!("{original}\n-- altered\n")).unwrap();
        let log = tarn(&dir, &["audit"], false);
        assert!(
            log.contains("[E015]") && log.contains(&format!("core hash mismatch for {name}.lean")),
            "{log}"
        );
        fs::write(file, original).unwrap();
    }
}

fn build_example(dir: &Path, example: &str) {
    let src = Path::new(example);
    fs::create_dir(dir.join("src")).unwrap();
    fs::copy(src.join("src/Main.lean"), dir.join("src/Main.lean")).unwrap();
    let mut config = fs::read_to_string(src.join("Tarn.toml"))
        .unwrap()
        .parse::<toml::Table>()
        .unwrap();
    config["tarn_path"] = env!("CARGO_MANIFEST_DIR").into();
    fs::write(dir.join("Tarn.toml"), toml::to_string(&config).unwrap()).unwrap();
    tarn(dir, &["build", "--fast"], true);
}

#[test]
fn main_requires_the_pinned_rom_at_creation() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    build_example(tmp.path(), "examples/rom");
    let out = tmp.path().join(".tarn/out");
    let read = |file: &str| from_hex(fs::read_to_string(out.join(file)).unwrap().trim());
    let main = read("twiddle.creation.hex");
    let rom = read("twiddle.rom.creation.hex");
    let salt = [0; 32];
    let mut world = World::new(&[]);
    assert!(matches!(world.create(&salt, &main), Err(e) if e.contains("reverted")));
    let mut wrong = World::new(&[]);
    wrong.deploy(create2_address(PROXY, &salt, &rom), &[0, 1]);
    assert!(matches!(wrong.create(&salt, &main), Err(e) if e.contains("reverted")));
    world.create(&salt, &rom).unwrap();
    let deployed = world.create(&salt, &main).unwrap();
    assert_eq!(deployed.code, read("twiddle.hex"));
}

#[test]
fn satellite_deployment_and_failure_trace() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    build_example(dir, "tests/fixtures/control-arrays/bundle");
    tarn(dir, &["verify"], true);
    let out = dir.join(".tarn/out");
    let read = |file: &str| from_hex(fs::read_to_string(out.join(file)).unwrap().trim());
    let salt = [0; 32];
    let mut code = read("check.hex");
    let mut init = read("check.creation.hex");
    let sat = read("sat_0.hex");
    let sat_init = read("sat_0.creation.hex");
    let addr = create2_address(PROXY, &salt, &sat_init);
    let mut wrong = World::new(&[]);
    assert!(matches!(wrong.create(&salt, &init), Err(e) if e.contains("reverted")));
    wrong.deploy(addr, &[0xfe]);
    assert!(matches!(wrong.create(&salt, &init), Err(e) if e.contains("reverted")));
    let mut world = World::new(&code);
    world.create(&salt, &sat_init).unwrap();
    let deployed = world.create(&salt, &init).unwrap();
    assert_eq!(deployed.code, code);
    let mut data = [0; 32];
    data[31] = 2;
    let actual = world.call_at(deployed.at, &data);
    let baseline = world.call(&data);
    assert!(actual.error.is_none());
    assert_eq!(actual.output, baseline.output);
    assert_eq!(actual.gas, baseline.gas);
    let path = out.join("sat_0.hex");
    fs::write(&path, to_hex(&sat[1..])).unwrap();
    let log = tarn(dir, &["audit"], false);
    assert!(log.contains("satellite code hash changed"), "{log}");
    fs::write(path, to_hex(&sat)).unwrap();

    // Keep all untrusted metadata consistent. The generated table now
    // describes POP instead of REVERT, so only the failure premise rejects it.
    let manifest = out.join("bundle.json");
    let mut bundle: serde_json::Value =
        serde_json::from_slice(&fs::read(&manifest).unwrap()).unwrap();
    let pc = bundle["satellites"][0]["routes"][0]["stub"]
        .as_u64()
        .unwrap() as usize;
    assert_eq!(&code[pc + 4..pc + 9], &[0x57, 0x5f, 0x5f, 0xfd, 0x5b]);
    code[pc + 7] = 0x50;
    let start = init.len() - code.len();
    init[start..].copy_from_slice(&code);
    bundle["main"]["address"] = to_hex(create2_address(PROXY, &salt, &init).as_slice()).into();
    bundle["main"]["keccak256"] = to_hex(&keccak(&code)).into();
    fs::write(manifest, serde_json::to_vec(&bundle).unwrap()).unwrap();
    fs::write(out.join("check.hex"), to_hex(&code)).unwrap();
    fs::write(out.join("check.creation.hex"), to_hex(&init)).unwrap();
    let log = tarn(dir, &["verify"], false);
    assert!(log.contains("trace") && log.contains("revert"), "{log}");
}

#[test]
fn audit_checks_the_compiled_type_even_with_identical_source() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    tarn(tmp.path(), &["init", "compiled"], true);
    let dir = tmp.path().join("compiled");
    tarn(&dir, &["build", "--fast"], true);
    tarn(&dir, &["verify"], true);
    let work = dir.join(".tarn");
    let source = work.join("Statements.lean");
    let original = fs::read_to_string(&source).unwrap();
    let (header, _) = original.split_once("theorem bytecode ").unwrap();
    fs::write(
        &source,
        format!("{header}theorem bytecode : True := True.intro\nend Verified\n"),
    )
    .unwrap();
    let status = std::process::Command::new("lake")
        .current_dir(&work)
        .args([
            "env",
            "lean",
            "-o",
            ".lake/build/lib/lean/Statements.olean",
            "Statements.lean",
        ])
        .status()
        .unwrap();
    assert!(status.success());
    fs::write(&source, original).unwrap();
    let log = tarn(&dir, &["audit"], false);
    assert!(log.contains("wrong kernel type"), "{log}");
}

#[test]
fn audit_pins_expanded_statement_tracks_inductives_and_rejects_reserved_roots() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().join("pin");
    tarn(tmp.path(), &["init", "pin"], true);
    let main = dir.join("src/Main.lean");
    let repo_root = std::env::current_dir().unwrap();
    fs::write(
        dir.join("Tarn.toml"),
        format!("name = 'pin'\ntarn_path = '{}'\n", repo_root.display()),
    )
    .unwrap();
    let source = r#"import Tarn.Prelude
open Tarn.Surface

inductive Mode where
  | keep
  | bump

def delta (m : Mode) : U256 :=
  match m with
  | .keep => 0
  | .bump => 1

@[external "a(uint256)(uint256)"]
def compute (a : U256) : Pure U256 := tarn_do
  let y ← a + delta .bump
  return y
"#;
    fs::write(&main, source).unwrap();
    tarn(&dir, &["build", "--fast"], true);
    tarn(&dir, &["verify"], true);
    let log = tarn(&dir, &["audit", "--test-reuse-lib"], true);
    assert!(log.contains("out/pin.statement.txt, not pinned"), "{log}");
    assert!(!dir.join(".tarn/AuditStatement.txt").exists());
    let stmt_path = dir.join(".tarn/out/pin.statement.txt");
    let stmt = fs::read_to_string(&stmt_path).unwrap();
    assert!(stmt.contains("inductive Mode"), "{stmt}");
    assert!(stmt.contains("Mode.keep") && stmt.contains("Mode.bump"), "{stmt}");
    assert!(stmt.contains("Tarn.Surface.Checked.instArithmeticU256"), "{stmt}");
    assert!(!stmt.contains('⋯'), "{stmt}");
    let pin = log
        .lines()
        .find_map(|l| l.trim().strip_prefix("Expanded statement SHA-256 "))
        .and_then(|s| s.split_whitespace().next())
        .unwrap()
        .to_owned();
    let pinned_log = tarn(
        &dir,
        &["audit", "--test-reuse-lib", "--statement-sha256", &pin],
        true,
    );
    assert!(pinned_log.contains("out/pin.statement.txt, pinned"), "{pinned_log}");
    let wrong = "0".repeat(64);
    let bad_log = tarn(
        &dir,
        &["audit", "--test-reuse-lib", "--statement-sha256", &wrong],
        false,
    );
    assert!(bad_log.contains("expanded statement SHA-256 mismatch"), "{bad_log}");
    assert!(!bad_log.contains("Audit passed"), "{bad_log}");

    // Changing only the @[external] ABI signature changes the selector and breaks the old pin.
    fs::write(&main, source.replace("\"a(uint256)(uint256)\"", "\"b(uint256)(uint256)\"")).unwrap();
    tarn(&dir, &["build", "--fast"], true);
    tarn(&dir, &["verify"], true);
    let drifted = tarn(
        &dir,
        &["audit", "--test-reuse-lib", "--statement-sha256", &pin],
        false,
    );
    assert!(drifted.contains("expanded statement SHA-256 mismatch"), "{drifted}");

    // Reserved root module names under src/ must be rejected before audit proceeds.
    fs::create_dir_all(dir.join("src/Tarn")).unwrap();
    fs::write(dir.join("src/Tarn/Sneaky.lean"), "def x := 1\n").unwrap();
    let reserved = tarn(&dir, &["audit", "--test-reuse-lib"], false);
    assert!(reserved.contains("reserved root module name Tarn"), "{reserved}");
}
