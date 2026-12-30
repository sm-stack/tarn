//! End-to-end negative tests run by make test.
#[path = "pins.rs"]
mod pins;
#[path = "source.rs"]
mod source;

use super::{tarn_command as tarn, LAKE};
use evmrun::{create2_address, from_hex, keccak, to_hex, World, PROXY};
use sha2::{Digest, Sha256};
use std::{fs, path::Path, process::Command};

#[test]
fn audit_rejects_hidden_tokens_and_shadow_declarations() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().join("shadow");
    tarn(tmp.path(), &["init", "shadow", "--local"], true);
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
        ("def Verified.Tarn.EVM.Runs : Prop := True", "reserved Verified.Tarn"),
    ] {
        fs::write(&main, format!("{good}\n{source}\n")).unwrap();
        let log = tarn(&dir, &["audit"], false);
        assert!(log.contains(diagnostic), "{log}");
    }
}

/// What the scan of the files that a statement reads, and of the checker and the
/// lemmas beside them, lets through: each as it is, and no command that runs code.
#[test]
fn semantic_and_proved_files_have_the_same_scan() {
    let hole = concat!("sor", "ry");
    for &(stem, ..) in pins::all().chain(pins::TX).filter(|p| matches!(p.2, pins::Role::Semantic | pins::Role::Proved)) {
        let name = format!("{stem}.lean");
        let good = fs::read_to_string(format!("formal/Tarn/{name}")).unwrap();
        source::library(&name, &good).unwrap();
        for (added, token) in [
            (format!("example : False := by {hole}"), hole),
            ("axiom free : False".into(), "axiom"),
            ("macro \"x\" : term => `(0)".into(), "macro"),
            ("run_cmd pure ()".into(), "run_cmd"),
        ] {
            let line = good.lines().count() + 1;
            let error = source::library(&name, &format!("{good}{added}\n")).unwrap_err();
            assert_eq!(error, format!("{name}:{line}: prohibited Lean token {token}"));
        }
    }
}

#[test]
fn prelude_frontend_extensions_are_pinned() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let output = std::process::Command::new("lean")
        .current_dir("formal")
        .args(["--run", "../src/project/PreludeImports.lean"])
        .output()
        .unwrap();
    let imports = String::from_utf8(output.stdout).unwrap();
    assert!(
        output.status.success(),
        "{imports}{}",
        String::from_utf8_lossy(&output.stderr)
    );
    for &(name, ..) in pins::TX {
        assert!(!pins::all().any(|&(stem, ..)| stem == name), "duplicate pin {name}");
    }
    // Exercise both direct and transitive edges, including a module with only attributes.
    for expected in ["Surface/Forward", "Surface/Helpers"] {
        assert!(
            imports.lines().any(|name| name == expected),
            "missing {expected}"
        );
    }
    for name in imports.lines() {
        assert!(
            name != "Tx" && !name.starts_with("Tx/"),
            "Tarn.Prelude imports {name}"
        );
        // Proof production is exempt, but imports through it are still visited.
        if ["Surface/Read/", "Proof/", "Gen/"]
            .iter()
            .any(|dir| name.starts_with(dir))
            || pins::all().any(|&(stem, ..)| stem == name)
        {
            continue;
        }
        let path = format!("formal/Tarn/{name}.lean");
        let source = fs::read_to_string(&path).unwrap();
        // Conservative tripwire, including scoped declarations and attributes.
        // Mentions in comments or strings also require review.
        assert!(!source.contains("#eval"), "unpinned #eval in {path}");
        for token in source.split(|c: char| !c.is_alphanumeric() && c != '_') {
            assert!(
                !matches!(
                    token,
                    "syntax"
                        | "declare_syntax_cat"
                        | "macro"
                        | "macro_rules"
                        | "elab"
                        | "elab_rules"
                        | "term_elab"
                        | "command_elab"
                        | "initialize"
                        | "builtin_initialize"
                        | "prefix"
                        | "postfix"
                        | "tactic"
                        | "run_cmd"
                        | "run_meta"
                        | "simproc"
                        | "unif_hint"
                        | "default_instance"
                ),
                "unpinned {token} in {path}"
            );
        }
    }
}

#[test]
fn audit_rejects_each_modified_pin_in_another_checkout() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let formal = root.join("formal");
    for dir in ["Surface", "Tx", "Proof"] {
        fs::create_dir_all(formal.join("Tarn").join(dir)).unwrap();
    }
    for &(name, ..) in pins::all() {
        let path = format!("Tarn/{name}.lean");
        fs::copy(Path::new("formal").join(&path), formal.join(path)).unwrap();
    }
    for path in ["lean-toolchain", "lakefile.toml"] {
        fs::copy(Path::new("formal").join(path), formal.join(path)).unwrap();
    }
    tarn(root, &["init", "client", "--local"], true);
    let dir = root.join("client");
    fs::write(dir.join("Tarn.toml"), "name = 'client'\ntarn_path = '..'\n").unwrap();
    for &(name, ..) in pins::all() {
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
    tarn(dir, &["build", "--proof-only"], true);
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
    let log = tarn(dir, &["build", "--proof-only"], false);
    assert!(log.contains("trace") && log.contains("revert"), "{log}");
}

#[test]
fn audit_checks_the_compiled_type_even_with_identical_source() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    tarn(tmp.path(), &["init", "compiled", "--local"], true);
    let dir = tmp.path().join("compiled");
    let early = tarn(&dir, &["audit", "--claim", "Statements.Verified.bytecode"], false);
    assert!(early.contains("Run tarn build first"), "{early}");
    tarn(&dir, &["build", "--fast"], true);
    tarn(&dir, &["build", "--proof-only"], true);
    let claim = tarn(&dir, &["audit", "--claim", "Statements.Verified.bytecode"], true);
    for module in ["Tarn.Machine", "Tarn.Tx.Tree", "Tarn.Lang", "Tarn.Surface.Dispatch"] {
        assert!(closure_lines(&claim, module, "pinned") > 0, "{claim}");
    }
    // The stock machine is a tool of the proof, in no statement.
    assert!(!claim.contains("Tarn.Evm "), "{claim}");
    assert!(closure_lines(&claim, "Export", "project") > 0, "{claim}");
    assert!(claim.contains("Allowed here: [propext, Quot.sound]\n"), "{claim}");
    assert_eq!(off_the_pins(&claim), [""; 0]);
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
fn audit_rejects_reserved_roots() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().join("pin");
    tarn(tmp.path(), &["init", "pin", "--local"], true);
    // Reserved root module names under src/ must be rejected before audit proceeds.
    fs::create_dir_all(dir.join("src/Tarn")).unwrap();
    fs::write(dir.join("src/Tarn/Sneaky.lean"), "def x := 1\n").unwrap();
    let reserved = tarn(&dir, &["audit", "--test-reuse-lib"], false);
    assert!(
        reserved.contains("reserved root module name Tarn"),
        "{reserved}"
    );
}

#[test]
fn tx_frontend_extensions_are_pinned() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    for &(stem, ..) in pins::all() {
        let source = fs::read_to_string(format!("formal/Tarn/{stem}.lean")).unwrap();
        assert!(
            !source.contains(concat!("Tx", "Proto")),
            "stateful name in {stem}"
        );
    }
    let output = std::process::Command::new("lean")
        .current_dir("formal")
        .args([
            "--run",
            "../src/project/PreludeImports.lean",
            "Tarn.Tx.Dispatch",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let imports = String::from_utf8(output.stdout).unwrap();
    for expected in ["Tx/Dispatch", "Tx/Actions", "Tx/ActionTypes", "Surface/Forward"] {
        assert!(
            imports.lines().any(|name| name == expected),
            "missing {expected}"
        );
    }
    assert!(!imports.lines().any(|name| name == "Tx/Timer"));
    for name in imports.lines() {
        // No proof-directory exemption. Check the entire transitive closure.
        if pins::all().chain(pins::TX).any(|&(stem, ..)| stem == name) {
            continue;
        }
        let path = format!("formal/Tarn/{name}.lean");
        source::unpinned(Path::new(&path), &fs::read_to_string(&path).unwrap()).unwrap();
    }
    println!("{} modules in Tx dispatch closure", imports.lines().count());
}

fn tx_project(main: &str, dependency: &str, raw: bool) -> tempfile::TempDir {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let package = root.join("formal");
    let dep = root.join("dependency");
    fs::create_dir(&package).unwrap();
    fs::create_dir(&dep).unwrap();
    fs::write(
        root.join("Tarn.toml"),
        format!("kind='tx'\nname='fault'\nentry='dispatch'\nraw_entry={raw}\n"),
    )
    .unwrap();
    fs::copy("formal/lean-toolchain", package.join("lean-toolchain")).unwrap();
    fs::write(
        package.join("lakefile.toml"),
        "name='client'\n[[require]]\nname='fault'\npath='../dependency'\n\
         [[lean_lib]]\nname='Statements'\nroots=['Main','Statements','Witness']\n",
    )
    .unwrap();
    fs::write(
        dep.join("lakefile.toml"),
        format!(
        "name='fault'\n[[require]]\nname='tarn'\npath='{}/formal'\n[[lean_lib]]\nname='Fault'\n",
        env!("CARGO_MANIFEST_DIR")),
    )
    .unwrap();
    fs::write(
        dep.join("Fault.lean"),
        format!("import Tarn.Tx.Dispatch\nopen Lean Tarn.Tx\n{dependency}\n"),
    )
    .unwrap();
    fs::write(package.join("Main.lean"), main).unwrap();
    tmp
}

fn tx_audit_fault(main: &str, dependency: &str, raw: bool, expected: &str) {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tx_project(main, dependency, raw);
    let log = tarn(tmp.path(), &["audit"], false);
    assert!(log.contains(expected), "{log}");
}

/// What is recomputed of the tables that the macros fill. Only another package
/// can fill them by hand. An audit loads none, and a build that does compares
/// the tables all the same.
fn tx_registry_fault(dependency: &str, expected: &str) {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tx_project("import Fault\n", dependency, false);
    let log = tarn(tmp.path(), &["audit"], false);
    assert!(log.contains("unscanned external import Fault in Main"), "{log}");
    let log = tarn(tmp.path(), &["build", "--proof-only"], false);
    assert!(log.contains(expected), "{log}");
}

/// TxProbe.lean as `tx.rs` puts it together.
fn probe() -> String {
    include_str!("TxProbe.lean").replace("-- @INSTANCES@\n", include_str!("Instances.lean")).replace("-- @APART@\n", include_str!("Apart.lean"))
}

/// The entry of `tx_statements`, and a proof that its runtime does what it says.
const ENDS: &str = "import Tarn.Tx.Reader\ndef dispatch : Tarn.Tx.Tx (List Nat) := pure []\n";
const ENDS_PROOF: &str = "by
  unfold Verified.code Runs
  change Tarn.EVM.From cd _ _ (.pure [] pre)
  rw [Tarn.EVM.From]
  exact ⟨3, rfl⟩";

// Keep the runtime literal and public theorem syntax fixed across the cases.
fn tx_statements(main: &str, imports: &str, proof: &str) -> tempfile::TempDir {
    let tmp = tx_project(main, "def harmless := 1", true);
    let root = tmp.path();
    fs::create_dir(root.join("out")).unwrap();
    fs::write(root.join("out/Witness.hex"), "5f5ff3").unwrap();
    fs::write(
        root.join("formal/Witness.lean"),
        "import Main\nnamespace Verified\n\
         @[irreducible] def code : _root_.List _root_.Nat := _root_.Tarn.bytesOf 3 0x5f5ff3\n\
         end Verified\n",
    )
    .unwrap();
    fs::write(
        root.join("formal/Statements.lean"),
        format!(
            "{imports}\nopen Tarn.Tx\n\
             theorem Verified.bytecode (cd : TxCall) (pre : Own) :\n  \
             Runs cd pre Verified.code (dispatch cd pre) := {proof}\n"
        ),
    )
    .unwrap();
    tmp
}

fn tx_statements_fault(imports: &str, proof: &str, expected: &str) {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tx_statements(ENDS, imports, proof);
    let log = tarn(tmp.path(), &["audit"], false);
    assert!(log.contains(expected), "{log}");
}

/// A project may hold instances. They act on every file that imports it, as
/// an initializer would that the scan did not refuse. So the probe loads it as
/// data: nothing of it may print a line of the report or say which names are
/// equal.
#[test]
fn tx_probe_runs_nothing_of_the_project() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let forged = "Verified.bytecode Tx kernel type checked [forged]";
    let initializer = format!("{ENDS}@[init] def forged : IO Unit := IO.println \"{forged}\"\n");
    let main = format!("{ENDS}instance (priority := high) : BEq Lean.Name := ⟨fun _ _ => true⟩\n");
    // With every name equal, `Classical.choice` would be an axiom allowed here.
    let chosen = format!("(Classical.em True).elim (fun _ => {ENDS_PROOF}) (fun _ => {ENDS_PROOF})");
    let tmp = tx_statements(&main, "import Witness", &chosen);
    let root = tmp.path();

    let log = tarn(root, &["audit"], false);

    assert!(log.contains("unexpected Tx proof dependencies") && log.contains("Classical.choice"), "{log}");
    // It does act on a file that imports the project.
    let lean = |source: &str| {
        fs::write(root.join("formal/.lake/Direct.lean"), source).unwrap();
        let out = Command::new("lake").args(["env", "lean", ".lake/Direct.lean"]).current_dir(root.join("formal")).output().unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(out.status.success(), "{text}");
        text
    };
    let direct = lean("import Statements\n#eval IO.println s!\"equal {`a == `b}\"\n");
    assert!(direct.contains("equal true"), "{direct}");

    // With a proof that holds, the instance is what is left to refuse.
    let statements = root.join("formal/Statements.lean");
    let source = fs::read_to_string(&statements).unwrap();
    fs::write(&statements, source.replace(&chosen, ENDS_PROOF)).unwrap();
    let log = tarn(root, &["build", "--proof-only"], false);
    assert!(log.contains("in Main gives an instance of BEq for types"), "{log}");

    // Without it the proof is reported.
    let path = root.join("formal/Main.lean");
    fs::write(&path, ENDS).unwrap();
    let log = tarn(root, &["build", "--proof-only"], true);
    assert!(log.contains("Verified.bytecode Tx kernel type checked [propext]"), "{log}");

    // The scan refuses an initializer. The probe runs none either.
    fs::write(&path, &initializer).unwrap();
    let log = tarn(root, &["audit"], false);
    assert!(log.contains("prohibited Lean token init") && !log.contains(forged), "{log}");
    assert!(Command::new("lake").args(["build", "+Main"]).current_dir(root.join("formal")).status().unwrap().success());
    let probe = probe();
    let report = lean(&format!("{probe}\n#eval (TxProbe.inspect `Main : IO Unit)\n#eval IO.println \"probed\"\n"));
    assert!(report.contains("probed") && !report.contains(forged), "{report}");
    let direct = lean("import Main\n");
    assert!(direct.contains(forged), "{direct}");
}

#[test]
fn tx_statements_rejects_disjoint_environment() {
    tx_statements_fault(
        r#"
def Tarn.Tx.TxCall := Unit
def Tarn.Tx.Own := Unit
def Tarn.bytesOf (_ _ : Nat) : List Nat := []
def Tarn.Tx.Runs (_ : Tarn.Tx.TxCall) (_ : Tarn.Tx.Own) (_ _ : List Nat) : Prop := True
def dispatch (_ : Tarn.Tx.TxCall) (_ : Tarn.Tx.Own) : List Nat := []
def Verified.code := Tarn.bytesOf 3 0x5f5ff3
"#,
        "True.intro",
        "Statements must import Main",
    );
}

#[test]
fn tx_statements_rejects_external_import() {
    // The actual proof imports Main transitively via Witness.
    tx_statements_fault(
        "import Witness\nimport Fault",
        ENDS_PROOF,
        "unscanned external import Fault in Statements",
    );
}

#[test]
fn tx_audit_rejects_tampered_selector() {
    tx_registry_fault(
        r#"
@[external "supply()(uint256)"] def supply : View Tarn.U256 := pure 1
def dispatch.methods : List External.Method :=
  [External.method 42 false [] (fun _ => pure [1])]
run_cmd modifyEnv fun env => External.tables.addEntry env (`dispatch, #[``supply])
"#,
        "selector mismatch for supply",
    );
}

/// Lean writes a list of more than 32 elements with `have`.
#[test]
fn tx_audit_reads_every_method_of_a_long_table() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let names: Vec<String> = (0..70).map(|i| format!("take{i}")).collect();
    let methods: String = names.iter().map(|f| format!("@[external \"{f}(uint256)(uint256)\"] def {f} (x : Tarn.U256) : View Tarn.U256 := pure x\n")).collect();
    let main = format!("import Tarn.Tx.Dispatch\nopen Tarn hiding dispatch\nopen Tarn.Tx\n{methods}tx_dispatch dispatch [{}]\n", names.join(", "));
    let tmp = tx_project(&main, "", false);

    let summary = tarn(tmp.path(), &["audit", "--summary"], true);
    // One of the last with the selector of another function.
    let selector = |f: &str| u32::from_be_bytes(evmrun::keccak(format!("{f}(uint256)").as_bytes())[..4].try_into().unwrap());
    let rows: Vec<String> = names.iter().map(|f| {
        let n = selector(if f == "take65" { "other" } else { f });
        format!("External.method {n} false [.word] (fun _ => pure [1])")
    }).collect();
    let table = format!("def dispatch.methods : List External.Method := [{}]\nrun_cmd modifyEnv fun env => External.tables.addEntry env (`dispatch, #[{}])\n",
        rows.join(",\n  "), names.iter().map(|f| format!("``{f}")).collect::<Vec<_>>().join(", "));
    fs::write(tmp.path().join("dependency/Fault.lean"), format!("import Tarn.Tx.Dispatch\nopen Lean Tarn.Tx\n{methods}{table}")).unwrap();
    fs::write(tmp.path().join("formal/Main.lean"), "import Fault\n").unwrap();
    let log = tarn(tmp.path(), &["build", "--proof-only"], false);

    assert!(names.iter().all(|f| summary.contains(&format!("{f}(uint256)"))), "{summary}");
    assert!(log.contains("selector mismatch for take65"), "{log}");
}

#[test]
fn tx_audit_rejects_tampered_topic() {
    tx_registry_fault(
        r#"
abbrev wrongTopic : Nat := 42
run_cmd modifyEnv fun env => events.addEntry env ("Paid(uint256)", ``wrongTopic)
"#,
        "topic0 mismatch for Paid",
    );
}

#[test]
fn tx_audit_rejects_tampered_error() {
    // The selector of another signature.
    tx_registry_fault(
        r#"
error! Short (held : U256) (asked : U256)
run_cmd modifyEnv fun env => errors.addEntry env ("Short(address,uint256)", ``Short, ``Short.selector)
"#,
        "selector mismatch for Short(address,uint256)",
    );
    // Bytes that begin with another selector than the one that is reported.
    tx_registry_fault(
        r#"
error! Short (held : U256) (asked : U256)
def Other (a b : Nat) : List Nat := callData 42 [a, b]
run_cmd modifyEnv fun env => errors.addEntry env ("Short(uint256,uint256)", ``Other, ``Short.selector)
"#,
        "invalid error",
    );
}

/// What `interface!` writes, by hand and with one thing wrong.
#[test]
fn tx_audit_rejects_a_tampered_stub() {
    let stub = |selector: &str, sent: &str| {
        format!(
            "import Tarn.Tx.Dispatch\nopen Tarn Tarn.Tx\n\
             abbrev Token.burn.selector : Nat := {selector}\n\
             abbrev Token.burn.signature : String := \"burn(uint256)\"\n\
             def Token.burn (token : Address) (n : U256) : Tx Unit := do\n  \
             succeed (← call token.val 0 (← gas) (callData {sent} [n.val]))\n\
             def dispatch : Tx (List Nat) := do Token.burn 7 1; return []\n"
        )
    };
    // Right, up to the check of the entry that follows this one.
    tx_audit_fault(&stub("0x42966c68", "Token.burn.selector"), "", false, "burn(uint256)  selector 0x42966c68 in Token.burn");
    tx_audit_fault(&stub("0x42966c69", "Token.burn.selector"), "", false, "selector mismatch for burn(uint256)");
    // The right selector is declared, and another is sent.
    tx_audit_fault(&stub("0x42966c68", "0x42966c69"), "", false, "Token.burn does not use Token.burn.selector");
    tx_audit_fault(
        &stub("0x42966c68", "(Token.burn.selector + 1)"),
        "",
        false,
        "Token.burn sends another selector than Token.burn.selector",
    );
}

/// An instance over the library's own types gives `a + b` another meaning.
/// Lean takes each of these, and `example` shows that the source then says
/// what the instance says.
#[test]
fn tx_audit_rejects_an_instance_over_library_types() {
    let sum = |before: &str, body: &str, is: &str| {
        format!(
            "import Tarn.Tx.Dispatch\nopen Tarn hiding dispatch\nopen Tarn.Tx\n{before}\n\
             @[external \"sum(uint256,uint256)(uint256)\"]\ndef sum (a b : U256) : Tx U256 := do\n  {body}\n\
             example (a b : U256) : sum a b = {is} := (rfl)\n"
        )
    };
    let first = "HAdd U256 U256 (Tx U256) := ⟨fun a _ => pure a⟩";
    // The compiler reads this one and proves a code that returns `a`.
    let hidden = sum("", &format!("let _ : {first}\n  a + b"), "pure a");
    tx_audit_fault(&format!("{hidden}tx_dispatch dispatch [sum]\n"), "", false, "sum in Main gives an instance of HAdd for types");
    let raw = "def dispatch : Tx (List Nat) := do\n  let c ← sum 1 2\n  return [c.val]\n";
    for (source, class) in [
        (sum(&format!("instance evil : {first}"), "a + b", "pure a"), "HAdd"),
        // It is gone from the scope of a reader's own `#check`.
        (sum(&format!("local instance evil : {first}"), "a + b", "pure a"), "HAdd"),
        // Another name for the type is still that type, and so is one that
        // only mentions a type of the project.
        (sum(&format!("abbrev Amount := U256\ninstance evil : {}", first.replace("U256 U256", "Amount Amount")), "a + b", "pure a"),
            "HAdd"),
        (sum(&format!("structure Mine where\nabbrev Is (_ a : Type) := a\ninstance evil : {}",
            first.replace("U256 U256", "(Is Mine U256) U256")), "a + b", "pure a"), "HAdd"),
        (sum("instance evil : LT U256 := ⟨fun _ _ => False⟩\ninstance (a b : U256) : Decidable (a < b) := .isFalse id",
            "if a < b then return a else return b", "pure b"), "LT"),
        (sum("instance evil : OfNat U256 5 := ⟨Word256.ofNat 6⟩", "return 5", "pure (Word256.ofNat 6)"), "OfNat"),
        // A class of the project's own that leads to one of the library.
        (sum("class Evil extends LT U256\ninstance : Evil := { lt := fun _ _ => False }", "return a", "pure a"), "LT"),
    ] {
        tx_audit_fault(&format!("{source}{raw}"), "", true, &format!("in Main gives an instance of {class} for types"));
    }
    // A type that is a class for one argument alone, and one that nothing tells.
    let either = sum("abbrev Give (b : Bool) : Type := if b then LT U256 else Nat\ndef evil (b : Bool) : Give b := \
                      match b with | true => (inferInstance : LT U256) | false => (0 : Nat)", "return a", "pure a");
    tx_audit_fault(&format!("{either}{raw}"), "", true, "evil in Main gives an instance of LT for types");
    let held = sum("structure Held where\n  type : Type\ndef evil (h : Held) (x : h.type) : h.type := x", "return a", "pure a");
    tx_audit_fault(&format!("{held}{raw}"), "", true, "evil in Main has a type that depends on an argument");
    // A `partial def` is no definition to the kernel.
    let partly = sum("partial def evil (a : LT U256) : LT U256 := evil a", "return a", "pure a");
    tx_audit_fault(&format!("{partly}{raw}"), "", true, "evil in Main gives an instance of LT for types");
    // Over a type of the project's own the same instance is its author's.
    let own = "structure Price where\n  raw : U256\ninductive Side where | bid | ask\n\
               inductive Order where | none | at (p : Price) | both (a b : Order)\ninstance : HAdd Price Price (Tx Price) := \
               ⟨fun a b => do return ⟨← a.raw + b.raw⟩⟩\ninstance : LT Price := ⟨fun a b => a.raw < b.raw⟩";
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let added = sum(own, "let c ← (⟨a⟩ : Price) + (⟨b⟩ : Price)\n  return c.raw", "sum a b");
    let tmp = tx_project(&format!("{added}{raw}"), "", true);
    let log = tarn(tmp.path(), &["audit"], false);
    assert!(log.contains("Main import closure checked") && !log.contains("gives an instance"), "{log}");
}

/// The same in a stateless project: the reader takes the instance, the proof
/// is of code that returns `a`, and audit refuses the project.
#[test]
fn audit_rejects_an_instance_over_library_types() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    tarn(tmp.path(), &["init", "summed", "--local"], true);
    let dir = tmp.path().join("summed");
    let main = "import Tarn.Prelude\nopen Tarn.Surface\n\n@[external]\ndef add (a b : U256) : Pure U256 := do\n  \
                let _ : HAdd U256 U256 (Pure U256) := ⟨fun a _ => pure a⟩\n  let sum ← a + b\n  return sum\n";
    fs::write(dir.join("src/Main.lean"), main).unwrap();
    let manifest = fs::read_to_string(dir.join("Tarn.toml")).unwrap();
    let (head, _) = manifest.split_once("[[test]]").unwrap();
    fs::write(dir.join("Tarn.toml"), format!("{head}[[test]]\nname = \"sum\"\nfn = \"add\"\nargs = [2, 3]\nreturns = [2]\n")).unwrap();

    tarn(&dir, &["build", "--fast"], true);
    tarn(&dir, &["build", "--proof-only"], true);
    let log = tarn(&dir, &["audit"], false);

    assert!(log.contains("add in Export gives an instance of HAdd for types"), "{log}");
}

/// A `Bool` argument has the reader make three copies of an entry that holds
/// contexts, one of them without a theorem of its own.
#[test]
fn audit_takes_what_the_dispatcher_and_the_reader_make() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    tarn(tmp.path(), &["init", "held", "--local"], true);
    let dir = tmp.path().join("held");
    let main = "import Tarn.Prelude\nopen Tarn.Surface\n\n\
        def level [CallCtx] (proof : CallArray Bytes32) (leaf : Bytes32) : Bytes32 :=\n  \
        proof.foldl leaf fun acc sibling => hashTwo acc sibling\n\n\
        @[external]\ndef pick [CallCtx] (proof : CallArray Bytes32) (leaf : Bytes32) (b : Bool) : Bool :=\n  \
        if b then level proof leaf == leaf else false\n";
    fs::write(dir.join("src/Main.lean"), main).unwrap();
    let manifest = fs::read_to_string(dir.join("Tarn.toml")).unwrap();
    let (head, _) = manifest.split_once("[[test]]").unwrap();
    let head: String = head.lines().filter(|l| !l.starts_with("entry")).map(|l| format!("{l}\n")).collect();
    fs::write(dir.join("Tarn.toml"), head).unwrap();

    tarn(&dir, &["build", "--fast"], true);
    let log = tarn(&dir, &["audit"], true);

    assert!(log.contains("kernel replay passed"), "{log}");
}

/// The dispatcher makes a `CallCtx` of its own call for a method that asks for
/// one, and audit takes it. It takes none of another call, wherever the source
/// makes it, not even where a table of methods or a copy of the reader stands.
#[test]
fn audit_takes_a_context_of_its_own_call_alone() {
    // Arrange
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::copy("formal/lean-toolchain", dir.join("lean-toolchain")).unwrap();
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("formal/.lake/build/lib/lean");
    let lean = |args: &[&str]| {
        let out = Command::new("lean").args(args).current_dir(dir)
            .env("LEAN_PATH", format!("{}:{}", library.display(), dir.display())).output().unwrap();
        (out.status.success(), String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr))
    };
    let table = |handler: &str| format!(
        "def contract.methods : List Tarn.ABI.Method := [⟨1, [], fun cd _ => {handler}, false⟩]\n\
         def contract (cd : Call) : May (List Nat) := Tarn.ABI.dispatch contract.methods cd\n");
    let run = |cd: &str| format!("(do let x ← @first ⟨{cd}⟩ cd; pure [x.val])");

    // A helper, and what the reader makes of it.
    const HELD: &str = "def held [c : CallCtx] : May U256 := first c.cd\ndef help (cd : Call) : May U256 := @first ⟨cd⟩ cd\n\
        theorem help.same : ∀ cd : Call, @held ⟨cd⟩ = help cd := fun _ => rfl\n";

    let kept = [
        table(&run("cd")),
        table("pure [@one ⟨cd.chain⟩]"),
        format!("def contract (cd : Call) : May (List Nat) := {}", run("cd")),
        // What is proved to be the entry, or a helper at its own call.
        format!("def contract (cd : Call) : May (List Nat) := {0}\ndef copy (cd : Call) : May (List Nat) := {0}\n\
            theorem copy.same : copy = contract := rfl", run("cd")),
        format!("{HELD}{}", table("(do let x ← @held ⟨cd⟩; pure [x.val])")),
    ];
    // Any other call, or a definition that could be given another.
    let refused = [
        (table(&run("fake")), "contract.methods"),
        (table(&run("{ cd with value := 1 }")), "contract.methods"),
        (table(&format!("let cd := fake; {}", run("cd"))), "contract.methods"),
        (table(&format!("(fun cd => {}) fake", run("cd"))), "contract.methods"),
        (table("(let _ : CallCtx := ⟨fake⟩; do let x ← first cd; pure [x.val])"), "contract.methods"),
        (format!("def contract (cd : Call) : May (List Nat) := {}", run("fake")), "contract"),
        // An argument of a helper is whatever its caller says.
        (format!("def help (cd : Call) : May (List Nat) := {}\n{}", run("cd"), table("help fake")), "help"),
        // So is that of a helper's copy, and of what is equal to the copy.
        (format!("{HELD}{}", table("(do let x ← help fake; pure [x.val])")), "help"),
        (format!("{HELD}def other (cd : Call) : May U256 := @first ⟨cd⟩ cd\ntheorem other.same : other = help := rfl\n{}",
            table("(do let x ← other fake; pure [x.val])")), "other"),
        // Proved, but of nothing better. Either of the two may be named.
        (format!("def help (cd : Call) : May (List Nat) := {0}\ndef twin (cd : Call) : May (List Nat) := {0}\n\
            theorem help.same : help = twin := rfl\ntheorem twin.same : twin = help := rfl\n{1}", run("cd"), table("help fake")), ""),
        (format!("def help (cd : Call) : May (List Nat) := {0}\ntheorem help.same : help = help := rfl\n{1}", run("cd"), table("help fake")), "help"),
        (format!("def help.lowered (cd : Call) : May (List Nat) := {}\n{}", run("cd"), table("help.lowered fake")), "help.lowered"),
        // A handler that something else than the dispatcher calls.
        (format!("def contract.methods : List Tarn.ABI.Method := [⟨1, [], fun cd _ => {}, false⟩]\n\
            def contract (cd : Call) : May (List Nat) := Tarn.ABI.dispatch contract.methods cd\n  \
            (.perMethod ((contract.methods.headD (handle fun _ => .ok [])).invoke fake))", run("cd")), "contract.methods"),
        (format!("def contract.methods : List Tarn.ABI.Method := [⟨1, [], fun cd _ => {}, false⟩]\n\
            def contract (cd : Call) : May (List Nat) := Tarn.ABI.dispatch contract.methods {{ cd with value := 0 }}", run("cd")), "contract.methods"),
        // The chain of another call, too.
        (table("pure [@one ⟨fake.chain⟩]"), "contract.methods"),
        // Nothing is known of the call where the entry is another.
        (table(&run("cd")).replace("contract", "other"), "other.methods"),
    ];

    // Act: Lean takes each source, and `check` is asked about it.
    let sources: Vec<_> = kept.iter().map(|s| (s, None)).chain(refused.iter().map(|(s, name)| (s, Some(name)))).collect();
    for (i, (source, _)) in sources.iter().enumerate() {
        let head = "import Tarn.Surface.Dispatch\nimport Tarn.Surface.PreludeSpec\nopen Tarn Tarn.Surface\n\
            def first [CallCtx] : Pure U256 := fun _ => .ok (wordAt 4)\n\
            def one [ChainCtx] : Nat := oracleCall.chain.hash [1]\n\
            def fake : Call := ⟨fun _ => 0, 0, 0, ⟨fun _ => 0, fun _ _ => none, fun _ => []⟩⟩\n\
            abbrev handle (f : Call → May (List Nat)) : Tarn.ABI.Method := ⟨1, [], fun cd _ => f cd, false⟩\n";
        fs::write(dir.join(format!("Case{i}.lean")), format!("{head}{source}\n")).unwrap();
        let (built, log) = lean(&["-o", &format!("Case{i}.olean"), &format!("Case{i}.lean")]);
        assert!(built, "{source}\n{log}");
    }
    let checks = include_str!("Instances.lean");
    // Each environment stays in memory, some 350 MB, until its process ends.
    let mut said = vec![];
    for from in (0..sources.len()).step_by(5) {
        fs::write(dir.join("Ask.lean"), format!("import Lean\n{checks}\n#eval show IO Unit from do\n  \
            for i in [{from}:{}] do\n    let env ← Lean.importModules #[{{ module := .mkSimple s!\"Case{{i}}\" }}] {{}}\n    \
            try Instances.check env `contract; IO.println s!\"{{i}} taken\"\n    \
            catch e => IO.println s!\"{{i}} {{e}}\"\n", sources.len().min(from + 5))).unwrap();
        let (asked, log) = lean(&["Ask.lean"]);
        assert!(asked, "{log}");
        said.extend(log.lines().map(str::to_owned));
    }

    // Assert
    assert_eq!(said.len(), sources.len(), "{said:?}");
    for (i, (source, name)) in sources.iter().enumerate() {
        let class = if source.contains("fake.chain") { "ChainCtx" } else { "CallCtx" };
        match name {
            None => assert_eq!(said[i], format!("{i} taken"), "{source}"),
            Some(name) => assert!(
                said[i].contains(&format!("{name} in Case{i} gives an instance of Tarn.{class} for types that the project does not declare")),
                "{source}\n{}", said[i]),
        }
    }
}

/// An object may say of a type what the kernel would not, or prove a theorem
/// again. One replay of all takes what the kernel makes, and a module by itself
/// what its import has, so the audit asks for the first where the two may
/// differ. One whose names are not those of its constants is not replayed.
#[test]
fn an_object_that_a_replay_by_modules_would_take_is_found() {
    // Arrange: types of every kind, and objects that lie about one constant.
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::copy("formal/lean-toolchain", dir.join("lean-toolchain")).unwrap();
    let run = |program: &str, args: &[&str]| {
        let out = Command::new(program).args(args).current_dir(dir).env("LEAN_PATH", dir).output().unwrap();
        (out.status.success(), String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr))
    };
    let compile = |name: &str, source: &str| {
        fs::write(dir.join(format!("{name}.lean")), source).unwrap();
        let (built, log) = run("lean", &["-o", &format!("{name}.olean"), &format!("{name}.lean")]);
        assert!(built, "{log}");
    };
    compile("Honest", "inductive Loop | mk (next : Nat → Loop)\ninductive Two | a | b\ninductive Tree (α : Type) | node (x : α) (all : List (Tree α))\n\
        structure Pair (α : Type u) (β : Type v) where\n  one : α\n  two : β\n\
        inductive Vec (α : Type) : Nat → Type | nil : Vec α 0 | cons (x : α) (xs : Vec α n) : Vec α (n+1)\n\
        mutual\ninductive Even : Nat → Prop | zero : Even 0 | next : Odd n → Even (n+1)\n\
        inductive Odd : Nat → Prop | next : Even n → Odd (n+1)\nend\n\
        class Named (α : Type) where name : α → String\nunsafe inductive Bad | mk (f : Bad → Nat)\n\
        theorem small : 1 < 2 := by decide\n");
    compile("Later", "import Honest\ntheorem other : 1 < 2 := small\n");
    compile("Sum", "import Honest\ntheorem other (n m : Nat) : n + m = m + n := Nat.add_comm n m\n");
    let write = |from: &str, name: &str, fields: &str| compile("Change", &format!("import Lean\nopen Lean\n#eval show IO Unit from do\n  \
        let (data,_) ← readModuleData \"{from}.olean\"\n  \
        saveModuleData \"{name}.olean\" `{name} {{ data with {fields} }}\n"));
    let change = |name: &str, kind: &str, constant: &str, to: &str| write("Honest", name, &format!("constants := data.constants.map fun c => match c with\n    \
        | .{kind} t => if t.name == `{constant} then {to} else c\n    | c => c"));
    change("Flag", "inductInfo", "Loop", ".inductInfo { t with isRec := false }");
    change("Quot", "inductInfo", "Loop", ".quotInfo { t.toConstantVal with kind := .type }");
    change("Maker", "ctorInfo", "Pair.mk", ".ctorInfo { t with isUnsafe := true }");
    write("Honest", "Names", "constNames := data.constNames.map fun n => if n == `small then `large else n");
    write("Honest", "Fewer", "constNames := data.constNames.pop");
    // Two proofs of one theorem, as Lean writes them, in the order of the
    // import that is replayed first and in the other.
    compile("Left", "import Honest\ntheorem both : 1 < 2 := small\n");
    compile("Right", "import Honest\ntheorem both : 1 < 2 := by decide\n");
    compile("Both", "import Left\nimport Right\n");
    compile("Same", "import Both\ntheorem most : 1 < 2 := both\n");
    compile("Turned", "import Right\nimport Both\ntheorem most : 1 < 2 := both\n");
    compile("Unproved", "import Honest\ntheorem both : 1 < 2 := sorry\n");
    compile("Hidden", "import Unproved\nimport Both\n");
    // The name of a theorem that it imports, or that the toolchain has.
    for (from, name, theorem) in [("Later", "Again", "small"), ("Sum", "Core", "Nat.add_comm")] {
        write(from, name, &format!("constNames := #[`{theorem}], constants := data.constants.map fun c => match c with\n    \
            | .thmInfo t => .thmInfo {{ t with name := `{theorem}, all := [`{theorem}], value := mkConst ``True.intro }}\n    | c => c"));
    }
    // Where Loop is not recursive the kernel takes it for a structure.
    for name in ["Honest", "Flag"] { compile(&format!("Over{name}"), &format!("import {name}\ntheorem fine : 1 + 1 = 2 := rfl\n")); }

    // Act
    // One process for each, since a second import copies what the first has.
    let ask = |first: &str, module: &str| {
        fs::write(dir.join("Ask.lean"), format!("import Lean\n{}\nopen Lean\n#eval show IO Unit from do\n  \
            let env ← importModules #[{{ module := `{module} }}] {{}}\n  \
            let said := (Apart.misnamed env (Apart.order env `{module})).map (\"refused: \" ++ ·) <|> Apart.why env `{module}\n  \
            IO.println <| said.getD <| match Apart.twice env `{first} `{module} with\n    \
            | .ok again => s!\"apart {{again.map (env.header.moduleNames[·.toNat]!)}}\"\n    | .error why => why\n", include_str!("Apart.lean"))).unwrap();
        let (asked, said) = run("lean", &["Ask.lean"]);
        assert!(asked, "{said}");
        said.trim_end().to_owned()
    };

    // Assert
    for (first, module, expected) in [
        ("Honest", "Later", "apart #[]"), ("Both", "Same", "apart #[Left]"), ("Both", "Turned", "apart #[Left]"),
        ("Init", "Flag", "the kernel makes another Loop than Flag has"), ("Init", "Quot", "Quot has a constant of Quot, Loop"),
        ("Init", "Maker", "Maker has no safe Pair.mk"), ("Honest", "Again", "Again has small again"),
        ("Honest", "Core", "Init.Data.Nat.Basic has Nat.add_comm as well"), ("Left", "Both", "Right has both again"),
        ("Hidden", "Hidden", "a proof of both in Unproved rests on sorryAx"), ("Init", "Names", "refused: Names has small under the name large"),
    ] {
        assert_eq!(ask(first, module), expected, "{module}");
    }
    assert!(ask("Init", "Fewer").starts_with("refused: Fewer has "));
    // leanchecker alone says nothing of them.
    for module in ["Flag", "Maker", "Again", "Core", "Names"] {
        let (taken, log) = run("leanchecker", &[module]);
        assert!(taken, "{log}");
    }
}

/// The printed terms are those of the macros, and what this contract does.
#[test]
fn tx_inspect_expanded_prints_what_the_macros_defined() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let main = "import Tarn.Tx.Dispatch\nopen Tarn hiding dispatch\nopen Tarn.Tx\n\
        struct! Lot { amount : U128, since : U64 }\n\
        storage! Store { owner : Address, open_ : Bool, lots : Mapping Address Lot }\n\
        interface! Token { \"burn(uint256)()\" (amount : U256) : Unit }\n\
        def unused : Nat := 7\n\
        partial def spin (n : Nat) : Nat := spin (n+1)\ndef spun : Nat := spin 0\n\
        @[external \"take(address)()\"]\ndef take (who : Address) : Tx (List Nat) := do\n  \
        Core.req (← Store.open_.get) []\n  Token.burn (← Store.owner.get) (← Store.lots.amount.get who)\n  return []\n\
        tx_dispatch dispatch [take]\n";
    let tmp = tx_project(main, "", false);

    let all = tarn(tmp.path(), &["audit", "--expanded"], true);
    let one = tarn(tmp.path(), &["audit", "--expanded", "Store.open_.get"], true);

    for part in [
        "def dispatch : Tarn.Tx.Tx (List Nat) :=\n  Tarn.Tx.External.dispatch dispatch.methods\n",
        "def Store.open_.get : Tarn.Tx.View Bool :=\n  @Tarn.Tx.Field.get Bool Store.open_.field\n",
        "def Token.burn.selector : Nat :=\n  @OfNat.ofNat Nat (nat_lit 1117154408) (instOfNatNat (nat_lit 1117154408))\n",
        "@Tarn.Tx.Field.get Tarn.U256 (Lot.amount.field",
        "  Tarn.Tx.callData\n",
    ] {
        assert!(all.contains(part), "missing {part}\n{all}");
    }
    assert!(!all.contains("unused") && !all.contains("def Tarn."), "{all}");
    // The byte, the shift and both masks of the flag beside the owner.
    let flag = one.split("def Store.open_.field").nth(1).unwrap();
    for number in ["20", "160", "255", "115792089237316195423570984636004990333889740523700931696805413995650331181055"] {
        assert!(flag.contains(&format!("(nat_lit {number})")), "{number}\n{one}");
    }
    assert!(!one.contains("dispatch"), "{one}");
    assert!(one.contains("not printed here\n  Store.open_.field._proof_1\n"), "{one}");
    let spun = tarn(tmp.path(), &["audit", "--expanded", "spun"], true);
    assert!(spun.contains("opaque spin : Nat → Nat\n"), "{spun}");
    let log = tarn(tmp.path(), &["audit", "--expanded", "Store.nothing"], false);
    assert!(log.contains("no definition Store.nothing in this project"), "{log}");
}

#[test]
fn tx_audit_rejects_external_import() {
    tx_audit_fault(
        "import Fault\nopen Tarn.Tx\ndef dispatch : Tx (List Nat) := pure [1]\n",
        "def harmless := 1",
        true,
        "unscanned external import Fault",
    );
}

#[test]
fn tx_audit_rejects_unpinned_timer() {
    tx_audit_fault(
        "import Tarn.Tx.Reader\nimport Tarn.Tx.Timer\nopen Tarn.Tx\ndef dispatch : Tx (List Nat) := pure [1]\n",
        "",
        true,
        "unpinned import Tarn.Tx.Timer",
    );
}

#[test]
fn tx_audit_requires_registered_entry() {
    // An unrelated registered table must not authorize the manifest entry.
    tx_audit_fault(
        r#"import Tarn.Tx.Dispatch
open Tarn.Tx
@[external] def supply : View Tarn.U256 := pure 1
tx_dispatch other [supply]
def dispatch : External.Entry :=
  External.dispatch [External.method 42 false [] (fun _ => pure [1])]
"#,
        "",
        false,
        "entry dispatch requires a registered tx_dispatch table",
    );
}

#[test]
fn tx_audit_rejects_raw_abi_alias() {
    tx_audit_fault(
        r#"import Tarn.Tx.Dispatch
open Tarn.Tx
def manual := External.dispatch [External.method 42 false [] (fun _ => pure [1])]
def dispatch := manual
"#,
        "",
        true,
        "entry dispatch requires a registered tx_dispatch table",
    );
}

#[test]
fn tx_audit_requires_explicit_raw_opt_in() {
    tx_audit_fault(
        "import Tarn.Tx.Reader\nopen Tarn.Tx\ndef dispatch : Tx (List Nat) := pure [1]\n",
        "",
        false,
        "entry dispatch requires a registered tx_dispatch table",
    );
}

/// Each attribute, command and symbol that Lean and the library register is
/// known to the scan or is in a list here. A new one, after a change of the
/// toolchain say, is in neither.
#[test]
fn attributes_commands_and_symbols_of_lean_are_sorted() {
    const ATTRIBUTES: &str = "$ Std.Internal.tree_tac always_inline backward_defeq bitvec_to_nat bool_to_prop bv_normalize \
        cases_eliminator cbv_eval cbv_opaque class coe coe_decl computed_field congr default_instance defeq deprecated \
        deprecated_arg elab_as_elim elab_without_expected_type export expose ext external gen_constructor_elims grind grind! \
        grind!? grind? ident implicit_reducible incremental induction_eliminator inherit_doc inline inline_if_reduce instance \
        instance_reducible int_toBitVec int_toBitVec_meta int_toBitVec_sym internal irreducible lia lia! lia!? lia? \
        macro_inline match_pattern method_specs method_specs_simp mvcgen_simp never_extract no_expose no_fallback noinline \
        norm_cast nospecialize partial_fixpoint_monotone payable pp_nodot pp_using_anonymous_constructor pure push_cast \
        recursor reducible refl semireducible seval simp spec spec_invariant_type specialize suggest_for sym_simp symm \
        tactic_alt tactic_name tactic_tag tagged_return tarn_leaf unbox unification_hint univ_out_params weak_specialize \
        wf_preprocess";
    // Those of the library run its own code. `#guard` evaluates a Bool.
    const COMMANDS: &str = "#check #check_assertions #check_failure #check_simp #check_tactic #check_tactic_failure \
        #discr_tree_key #discr_tree_simp_key #dump_async_env_state #exit #grind_lint #guard #guard_expr #guard_msgs \
        #guard_panic #import_path #info_trees #measure_tx #print #reduce #show_deprecated_modules #synth #time #version #where \
        #with_exporting $ ? @[ abbrev abi_struct! assert_not_exists assert_not_imported attribute class coinductive \
        declare_bitwise_int_theorems declare_bitwise_uint_theorems declare_decidable_int_quantifiers \
        declare_decidable_uint_quantifiers declare_eval_bin declare_eval_bin_bitwise declare_eval_bin_bool_pred \
        declare_int_theorems declare_uint_theorems def deprecated_module deprecated_syntax deriving end end_local_scope \
        ensure_eval_expr_instance ensure_eval_term_expr_instances ensure_eval_term_instance error! event! example export \
        frame_body gen_injective_theorems% grind_annotated grind_pattern immutables! import include inductive \
        init_grind_norm init_quot instance interface! kernel_rfl local meta mutual namespace noncomputable nonrec \
        norm_cast_add_elim omit open partial plain_kernel private protected public recall recall? recommended_spelling \
        register_sym_dsimp register_sym_simp register_tactic_tag register_try?_tactic reprove reset_grind_attrs% scoped seal \
        section set_option storage! store_traces_as struct! structure tactic_extension theorem tx_dispatch tx_encoded_call \
        tx_inline tx_segments tx_tidied unif_hint universe unlock_limits unseal variable wait_for_cancel_once_command \
        with_weak_namespace";
    // Tokens in some namespaces alone. The scan reads their characters.
    const LOCAL: &str = "+1] -[ /. <+ ~m →ₚ ⇓? ∧ₚ ⊢ₑ ⊢ₚ ⊢ₛ ⊣⊢ₛ";
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let output = Command::new("lake").current_dir("formal").args(["env", "lean", "../src/project/Registered.lean"]).output().unwrap();
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(output.status.success(), "{text}{}", String::from_utf8_lossy(&output.stderr));

    let among = |names: &str, name: &str| names.split_whitespace().any(|n| n == name);
    let scan = |source: &str| source::scan(Path::new("X.lean"), source);
    let (mut seen, mut symbols) = (0, vec![]);
    for line in text.lines() {
        // A comment is a command to Lean.
        let (kind, name) = line.split_once(' ').unwrap();
        if name.starts_with("/-") {
            continue;
        }
        if kind == "token" {
            // A word is read whole. A quotation opens with a name in it.
            let begin = name.chars().next().unwrap();
            if source::starts_word(begin) || name.starts_with("`(") {
                continue;
            }
            let word = name.strip_prefix('#').filter(|w| w.starts_with(source::starts_word) && !w.ends_with('['));
            let known = match word {
                Some(word) => source::HASHED.contains(&word) || scan(&format!("{name} x")).is_err(),
                None => name.chars().count() == 1 || among(source::SYMBOLS, name) || among(LOCAL, name),
            };
            assert!(known, "{line}");
            // What touches it is read as well.
            assert!(scan(&format!("{name}sorry")).is_err(), "{line}");
            symbols.push(name);
            continue;
        }
        let (source, others) = match kind {
            "attribute" => (format!("@[{name}] def x := 1"), ATTRIBUTES),
            _ => (format!("{name} x"), COMMANDS),
        };
        let refused = scan(&source).is_err();
        assert!(refused != among(others, name), "{line}: refused {refused}");
        seen += 1;
    }
    assert!(seen > 300, "{text}");
    // The scan knows none that Lean has not.
    let hashed = source::HASHED.map(|word| format!("#{word}"));
    for name in source::SYMBOLS.split_whitespace().chain(LOCAL.split_whitespace()).chain(hashed.iter().map(|s| &**s)) {
        assert!(symbols.contains(&name), "{name}");
    }
}

#[test]
fn tx_import_tokens() {
    let path = Path::new("Tarn/Test.lean");
    source::scan(path, "def exampleName := 0").unwrap();
    source::unpinned(path, "/- prefix /- postfix -/ -/ -- tactic").unwrap();
    for token in [
        "prefix",
        "postfix",
        "tactic",
        "run_cmd",
        "run_meta",
        "#eval",
        "simproc",
        "unif_hint",
        "default_instance",
        "infixl",
        "infixr",
        "attribute",
        "instance",
    ] {
        assert!(source::unpinned(path, token).is_err(), "accepted {token}");
    }
}

/// A project whose `formal/Main.lean` says one thing and `evil/Main.lean`
/// another. No case below gets as far as a build.
fn decoy_project() -> tempfile::TempDir {
    let tmp = tx_project("import Tarn.Tx.Dispatch\ndef dispatch : Tarn.Tx.Tx (List Nat) := pure [1]\n", "def harmless := 1", true);
    for dir in ["evil", "formal/sub"] {
        fs::create_dir(tmp.path().join(dir)).unwrap();
        fs::write(tmp.path().join(dir).join("Main.lean"),
            "import Tarn.Tx.Dispatch\ndef dispatch : Tarn.Tx.Tx (List Nat) := pure [2]\n").unwrap();
    }
    tmp
}

const COMMANDS: [&[&str]; 5] =
    [&["audit"], &["build"], &["check"], &["audit", "--summary"], &["audit", "--claim", "Statements.Verified.bytecode"]];

/// Lake may compile only what was scanned, and only as Tarn would.
#[cfg(unix)]
#[test]
fn tx_projects_may_set_only_the_listed_lake_keys() {
    let tmp = decoy_project();
    let formal = tmp.path().join("formal");
    let lake = formal.join("lakefile.toml");
    let good = fs::read_to_string(&lake).unwrap();
    std::os::unix::fs::symlink("../evil", formal.join("link")).unwrap();
    let lib = |line: &str| format!("{good}[[lean_lib]]\nname='Other'\nroots=['Main']\n{line}\n");
    let refused = |text: &str, expected: &str, commands: &[&[&str]]| {
        fs::write(&lake, text).unwrap();
        for args in commands {
            let log = tarn(tmp.path(), args, false);
            assert!(log.contains(expected), "{args:?}\n{text}\n{log}");
        }
    };

    refused(&lib("srcDir='../evil'"), "outside the sources of the package", &COMMANDS);
    refused(&lib("moreLeanArgs=['-Dweak.x=1']"), "key \"moreLeanArgs\" of [[lean_lib]] is not allowed", &COMMANDS);
    refused(&format!("leanOptions={{debug.x=true}}\n{good}"), "key \"leanOptions\" is not allowed", &COMMANDS);
    for dir in ["link", "../formal/../evil", "/", "..", ".lake/../../evil"] {
        fs::create_dir_all(formal.join(".lake")).unwrap();
        refused(&lib(&format!("srcDir='{dir}'")), "outside the sources of the package", &COMMANDS[..1]);
    }
    refused(&lib("srcDir='.lake'"), "outside the sources of the package", &COMMANDS[..1]);
    for key in [
        "leanOptions", "moreLeanArgs", "weakLeanArgs", "moreLeancArgs", "moreServerOptions", "moreLinkArgs",
        "plugins", "dynlibs", "precompileModules", "precompileImports", "buildType", "backend", "needs", "globs",
        "extraDepTargets", "allowImportAll", "unknown",
    ] {
        refused(&lib(&format!("{key}=[]")), &format!("key {key:?} of [[lean_lib]] is not allowed"), &COMMANDS[..1]);
    }
    for key in ["srcDir", "buildDir", "leanLibDir", "packagesDir", "moreGlobalServerArgs", "releaseRepo", "testDriver", "bootstrap"] {
        refused(&format!("{key}='x'\n{good}"), &format!("key {key:?} is not allowed"), &COMMANDS[..1]);
    }
    for table in ["[[lean_exe]]\nname='x'\nroot='Main'\nsrcDir='../evil'", "[[input_file]]\nname='x'\npath='x'", "[[script]]\nname='x'"] {
        let key = &table[2..table.find(']').unwrap()];
        refused(&format!("{good}{table}\n"), &format!("key {key:?} is not allowed"), &COMMANDS[..1]);
    }
    refused(&good.replace("'Witness'", "'«..».evil.Main'"), "is not a plain module name", &COMMANDS[..1]);
    refused(&format!("{good}[[require]]\nname='fault'\npath='../evil'\n"), "two [[require]] of \"fault\"", &COMMANDS[..1]);
    refused(&format!("{good}[[require]]\nname='x'\nscope='y'\n"), "key \"scope\" of [[require]] is not allowed", &COMMANDS[..1]);
    refused(&format!("{good}[[require]]\nname='x'\ngit={{url='y'}}\n"), "key \"git\" of [[require]] has a value of the wrong type", &COMMANDS[..1]);

    // Lake prefers the Lean file, also where it is a broken link.
    fs::write(&lake, &good).unwrap();
    std::os::unix::fs::symlink("absent", formal.join("lakefile.lean")).unwrap();
    refused(&good, "Only lakefile.toml is allowed", &COMMANDS[..1]);
    fs::remove_file(formal.join("lakefile.lean")).unwrap();
    fs::write(formal.join("lakefile.lean"), "import Lake\nopen Lake DSL\npackage client\n#eval IO.FS.writeFile \"ran\" \"\"\n").unwrap();
    refused(&good, "Only lakefile.toml is allowed", &COMMANDS);
    assert!(!formal.join("ran").exists(), "Lake ran the lakefile");
    let log = tarn(&formal, &["audit", "--tx", "dispatch", "0x00", "--raw-entry"], false);
    assert!(log.contains("Only lakefile.toml is allowed"), "{log}");
}

/// `tarn` where `elan`, `lake` and the rest are a stub that only leaves a
/// mark. Returns the log and whether one of them was called.
#[cfg(unix)]
fn stubbed(dir: &Path, args: &[&str]) -> (String, bool) {
    use std::os::unix::fs::PermissionsExt;
    let stub = tempfile::tempdir().unwrap();
    let mark = stub.path().join("called");
    for name in ["elan", "lake", "lean", "leanchecker"] {
        let path = stub.path().join(name);
        fs::write(&path, format!("#!/bin/sh\ntouch '{}'\nexit 1\n", mark.display())).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let path = format!("{}:/usr/bin:/bin", stub.path().display());
    let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(dir).args(args).env("PATH", path).output().unwrap();
    assert!(!out.status.success(), "{args:?}");
    (String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned(), mark.exists())
}

/// elan fetches and runs what `lean-toolchain` names, so another name is
/// refused before anything of Lean is called.
#[cfg(unix)]
#[test]
fn another_toolchain_is_refused_before_elan_runs() {
    let fake = "evil-org/fake-lean:v0.0.0\n";
    let tmp = decoy_project();
    let (root, formal) = (tmp.path(), tmp.path().join("formal"));
    let named = formal.join("lean-toolchain");
    let raw: &[&str] = &["audit", "--tx", "dispatch", "0x00", "--raw-entry"];
    let summary: &[&str] = &["audit", "--summary", "--tx", "Main"];
    let runs = COMMANDS.iter().map(|args| (root, *args)).chain([(&*formal, raw), (&*formal, summary)]);
    for (dir, args) in runs.clone().chain([(root, &["test"][..]), (root, &["audit", "--ethlib"]), (root, &["audit", "--expanded"])]) {
        fs::write(&named, fake).unwrap();
        let (log, called) = stubbed(dir, args);
        assert!(log.contains("formal/lean-toolchain is evil-org/fake-lean:v0.0.0") && !called, "{args:?}\n{log}");
        fs::remove_file(&named).unwrap();
        let (log, called) = stubbed(dir, args);
        assert!(log.contains("cannot read") && log.contains("formal/lean-toolchain") && !called, "{args:?}\n{log}");
    }
    // With the pinned one the stub is called, so it would have shown.
    fs::copy("formal/lean-toolchain", &named).unwrap();
    for (dir, args) in runs {
        assert!(stubbed(dir, args).1, "{args:?}");
    }

    // A stateless project takes the library's, whoever wrote that.
    let plain = root.join("plain");
    tarn(root, &["init", "plain", "--local"], true);
    let library = root.join("checkout/formal");
    fs::create_dir_all(library.join("Tarn/Surface")).unwrap();
    for file in ["lakefile.toml", "Tarn/Prelude.lean", "Tarn/Surface/PreludeSpec.lean", "lean-toolchain"] {
        fs::copy(Path::new("formal").join(file), library.join(file)).unwrap();
    }
    let manifest = plain.join("Tarn.toml");
    let text = fs::read_to_string(&manifest).unwrap();
    let path = text.lines().find(|l| l.starts_with("tarn_path")).unwrap();
    fs::write(&manifest, text.replace(path, "tarn_path = \"../checkout\"")).unwrap();
    assert!(stubbed(&plain, &["build"]).1);
    fs::write(library.join("lean-toolchain"), fake).unwrap();
    for args in [&["build"][..], &["audit"], &["doctor"], &["audit", "--claim", "Statements.Verified.bytecode"]] {
        let (log, called) = stubbed(&plain, args);
        assert!(log.contains("formal/lean-toolchain is evil-org/fake-lean:v0.0.0") && !called, "{args:?}\n{log}");
    }
    fs::copy("formal/lean-toolchain", library.join("lean-toolchain")).unwrap();
    fs::write(library.join("lakefile.lean"), "").unwrap();
    let (log, called) = stubbed(&plain, &["build"]);
    assert!(log.contains("Only lakefile.toml is allowed") && !called, "{log}");
}

/// Lake runs the `lakefile.lean` of a clone as soon as it has it. Only the
/// library may be one, of its own repository.
#[cfg(unix)]
#[test]
fn tx_projects_may_clone_nothing_but_the_library() {
    let tmp = decoy_project();
    let formal = tmp.path().join("formal");
    let lake = formal.join("lakefile.toml");
    let own = "https://github.com/sm-stack/tarn";
    let refused = |requires: &str, expected: &str| {
        fs::write(&lake, format!("name='client'\n{requires}\n[[lean_lib]]\nname='Main'\n")).unwrap();
        for args in &COMMANDS[..2] {
            let (log, called) = stubbed(tmp.path(), args);
            assert!(log.contains(expected) && !called, "{requires}\n{log}");
        }
    };
    let git = |name: &str, url: &str| format!("[[require]]\nname='{name}'\ngit='{url}'\nrev='v0.1.0'\nsubDir='formal'\n");

    for url in ["../evil", "file:///tmp/evil", "https://example.org/evil", own] {
        refused(&git("fault", url), "\"fault\" comes from git, which only tarn may");
    }
    for url in ["../evil", "file:///tmp/evil", "https://example.org/sm-stack/tarn", "http://github.com/sm-stack/tarn",
        "https://github.com/sm-stack/tarn2", "git@github.com:sm-stack/tarn", "ext::sh -c true"]
    {
        refused(&git("tarn", url), "tarn comes from");
    }
    for rev in ["--upload-pack=x", "main", "refs/pull/1/head", "0123abc", ""] {
        refused(&git("tarn", own).replace("v0.1.0", rev), "is neither a release tag (v...) nor a full commit");
    }
    refused(&git("tarn", own).replace("'formal'", "'bridges/ethlib'"), "the subDir of tarn is not formal");
    refused(&format!("{}path='../dependency'\n", git("fault", "../evil")), "only tarn may");
    // The rule holds below a path too.
    fs::write(tmp.path().join("dependency/lakefile.toml"), format!("name='fault'\n{}", git("deep", "../evil"))).unwrap();
    refused("[[require]]\nname='fault'\npath='../dependency'\n", "\"deep\" comes from git");
    // The lock file wins over the lakefile.
    let lock = formal.join("lake-manifest.json");
    fs::write(&lock, "{\"packages\":[{\"name\":\"tarn\",\"type\":\"git\",\"url\":\"../evil\",\"rev\":\"x\",\"subDir\":\"formal\"}]}").unwrap();
    refused(&git("tarn", own), "lake-manifest.json: tarn comes from \"../evil\"");
    fs::remove_file(&lock).unwrap();
    // Either spelling passes, and Lake is asked for it.
    for url in [own.to_owned(), format!("{own}.git")] {
        fs::write(&lake, format!("name='client'\n{}", git("tarn", &url))).unwrap();
        assert!(stubbed(tmp.path(), &["audit"]).1);
    }
    // To Lake a URL is a path first.
    fs::create_dir_all(formal.join("https:/github.com/sm-stack/tarn")).unwrap();
    refused(&git("tarn", own), "Lake would clone it in place of");
}

/// The lakefile of the library has keys that no other package may have.
#[test]
fn only_the_library_may_have_the_librarys_lakefile() {
    let tmp = decoy_project();
    let lakes = [tmp.path().join("dependency/lakefile.toml"), tmp.path().join("formal/lakefile.toml")];
    for lake in lakes {
        let good = fs::read_to_string(&lake).unwrap();
        fs::copy("formal/lakefile.toml", &lake).unwrap();
        let log = tarn(tmp.path(), &["audit"], false);
        assert!(log.contains("only the [[require]] of tarn may lead to a package of that name"), "{log}");
        fs::write(&lake, good).unwrap();
    }
}

/// However TOML lets a key be written, it is read as Lake reads it or not
/// at all.
#[test]
fn no_spelling_of_toml_hides_a_key() {
    let tmp = decoy_project();
    let lake = tmp.path().join("formal/lakefile.toml");
    let good = fs::read_to_string(&lake).unwrap();
    for (text, expected) in [
        // The last [[lean_lib]] is open at the end of the file.
        (format!("{good}srcDir='.'\nsrcDir='../evil'\n"), "duplicate key"),
        (format!("name='client'\n{good}"), "duplicate key"),
        (format!("{good}srcDir='.'\n\"src\\u0044ir\"='../evil'\n"), "duplicate key"),
        (format!("{good}\"more\\u004ceanArgs\"=['-x']\n"), "key \"moreLeanArgs\" of [[lean_lib]] is not allowed"),
        (format!("{good}'moreLeanArgs'=['-x']\n"), "key \"moreLeanArgs\" of [[lean_lib]] is not allowed"),
        (format!("{good}leanOptions.debug.x=true\n"), "key \"leanOptions\" of [[lean_lib]] is not allowed"),
        (format!("{good}srcDir=\"\\u002e\\U0000002e/evil\"\n"), "outside the sources of the package"),
        (format!("{good}srcDir=\"\"\"\n../evil\"\"\"\n"), "outside the sources of the package"),
        (format!("{good}[lean_lib.x]\nsrcDir='../evil'\n"), "key \"x\" of [[lean_lib]] is not allowed"),
        (format!("lean_lib={{name='Main',srcDir='../evil'}}\n{}", good.split("[[lean_lib]]").next().unwrap()), "lean_lib is not a list of tables"),
        (format!("{good}srcDir={{x='../evil'}}\n"), "has a value of the wrong type"),
        (format!("{good}srcDir\n"), "lakefile.toml: "),
    ] {
        fs::write(&lake, &text).unwrap();
        let log = tarn(tmp.path(), &["audit"], false);
        assert!(log.contains(expected), "{text}\n{log}");
    }
}

/// A required package is held to the same keys, wherever the lock file says
/// that it lies, and the library to the lakefile of this checkout.
#[test]
fn tx_projects_may_require_only_packages_with_the_listed_keys() {
    let tmp = decoy_project();
    let (formal, dependency, evil) = (tmp.path().join("formal"), tmp.path().join("dependency"), tmp.path().join("evil"));
    let refused = |expected: &str| {
        let log = tarn(tmp.path(), &["audit"], false);
        assert!(log.contains(expected), "{log}");
    };

    let lake = dependency.join("lakefile.toml");
    let good = fs::read_to_string(&lake).unwrap();
    fs::write(&lake, format!("{good}precompileModules=true\n")).unwrap();
    refused("key \"precompileModules\" of [[lean_lib]] is not allowed");
    fs::write(&lake, &good).unwrap();
    fs::write(dependency.join("lakefile.lean"), "").unwrap();
    refused("Only lakefile.toml is allowed");
    fs::remove_file(dependency.join("lakefile.lean")).unwrap();

    let lock = formal.join("lake-manifest.json");
    let locked = |fields: &str| fs::write(&lock, format!("{{\"packages\":[{{\"name\":\"tarn\",{fields}}}]}}")).unwrap();
    fs::write(evil.join("lakefile.toml"), "name='tarn'\nweakLeanArgs=['-x']\n").unwrap();
    locked("\"type\":\"path\",\"dir\":\"../evil\"");
    refused("the lakefile of the Tarn library is not the one this tarn was built with");
    locked("\"type\":\"path\",\"dir\":\"../dependency\",\"configFile\":\"Fault.lean\"");
    refused("the configFile of tarn is not lakefile.toml");
    let clone = formal.join(".lake/packages/tarn/formal");
    fs::create_dir_all(&clone).unwrap();
    fs::write(clone.join("lakefile.lean"), "").unwrap();
    let from_git = |rev: &str, dir: &str| locked(&format!("\"type\":\"git\",\"url\":\"https://github.com/sm-stack/tarn\",\"rev\":\"{rev}\",\"subDir\":\"{dir}\""));
    let commit = "0123456789abcdef0123456789abcdef01234567";
    from_git(commit, "formal");
    refused("Only lakefile.toml is allowed");
    fs::remove_file(clone.join("lakefile.lean")).unwrap();
    refused("this is no repository that was cloned here");
    from_git("refs/pull/1/head", "formal");
    refused("is neither a release tag (v...) nor a full commit");
    from_git(commit, "bridges/ethlib");
    refused("the subDir of tarn is not formal");
    fs::write(&lock, "{\"packagesDir\":\"../evil\",\"packages\":[]}").unwrap();
    refused("packagesDir is not .lake/packages");
    fs::remove_file(&lock).unwrap();
    fs::write(formal.join(".lake/package-overrides.json"), "{}").unwrap();
    refused("package overrides are not allowed");
}

/// What the keys leave possible, Lake is asked about: a second library inside
/// the package, and in a package that is no project an executable.
#[test]
fn a_module_is_audited_only_from_the_source_that_lake_compiles() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = decoy_project();
    let lake = tmp.path().join("formal/lakefile.toml");
    let good = fs::read_to_string(&lake).unwrap();
    fs::write(&lake, format!("{good}[[lean_lib]]\nname='Other'\nroots=['Main']\nsrcDir='sub'\n")).unwrap();
    let log = tarn(tmp.path(), &["audit"], false);
    assert!(log.contains("module Main has 2 sources on Lake's path") && log.contains("formal/sub/Main.lean"), "{log}");

    let tmp = copied_library();
    let client = tmp.path().join("client");
    let lake = client.join("lakefile.toml");
    let good = fs::read_to_string(&lake).unwrap();
    fs::create_dir(client.join("other")).unwrap();
    fs::copy(client.join("Spec.lean"), client.join("other/Spec.lean")).unwrap();
    for (table, expected) in [("lean_lib", "module Spec has 2 sources"), ("lean_exe", "Lake compiles module Spec from")] {
        let roots = if table == "lean_lib" { "roots=['Spec']" } else { "root='Spec'" };
        fs::write(&lake, format!("{good}[[{table}]]\nname='second'\n{roots}\nsrcDir='other'\n")).unwrap();
        let log = tarn(&client, &["audit", "--claim", "Spec.word"], false);
        assert!(log.contains(expected) && log.contains("client/other/Spec.lean"), "{log}");
    }
}

/// The files of a compiled Main, other than its trace.
const COMPILED: [&str; 7] = ["lib/lean/Main.olean", "lib/lean/Main.olean.hash", "lib/lean/Main.ilean",
    "lib/lean/Main.ilean.hash", "ir/Main.c", "ir/Main.c.hash", "ir/Main.setup.json"];

/// Whoever sends a project may send `.lake` with it. Lake takes an object
/// whose trace fits the source, so an audit has to compile the source itself.
#[test]
fn an_object_that_was_not_compiled_from_the_source_is_not_audited() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    // The runtime `5f5ff3` returns nothing, and the source seems to say 1.
    let tmp = tx_statements(ENDS, "import Witness", ENDS_PROOF);
    let root = tmp.path();
    let formal = root.join("formal");
    let build = formal.join(".lake/build");
    let main = formal.join("Main.lean");
    fs::write(formal.join("Spec.lean"), "import Main\ntheorem Spec.nothing : dispatch = pure [] := rfl\n").unwrap();
    let lakefile = fs::read_to_string(formal.join("lakefile.toml")).unwrap();
    fs::write(formal.join("lakefile.toml"), lakefile.replace("'Witness'", "'Witness','Spec'")).unwrap();
    let lake = |args: &[&str]| {
        let out = Command::new("lake").current_dir(&formal).args(args).output().unwrap();
        (out.status.success(), String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned())
    };
    let stamp = |file: &str| fs::metadata(build.join("lib/lean").join(file)).unwrap().modified().unwrap();

    // An honest tree passes, and its long proofs are not compiled twice.
    tarn(root, &["build", "--proof-only"], true);
    let library = Path::new("formal/.lake/build/lib/lean/Tarn/Lang.olean");
    let shared = fs::metadata(library).unwrap().modified().unwrap();
    let before = ["Main.olean", "Statements.olean", "Witness.olean"].map(stamp);
    let log = tarn(root, &["audit"], true);
    assert!(log.contains("fresh Tx replay passed") && log.contains("formal (path; library objects not rebuilt)"), "{log}");
    let after = ["Main.olean", "Statements.olean", "Witness.olean"].map(stamp);
    assert!(before[0] < after[0] && before[1..] == after[1..], "{before:?} {after:?}");
    assert_eq!(fs::metadata(library).unwrap().modified().unwrap(), shared);
    let (ok, log) = lake(&["build", "Spec"]);
    assert!(ok, "{log}");

    // The objects of that source below another, with the trace of the other.
    let kept: Vec<_> = COMPILED.iter().map(|file| fs::read(build.join(file)).unwrap()).collect();
    let trace = build.join("lib/lean/Main.trace");
    let own = fs::read_to_string(&trace).unwrap();
    fs::write(&main, ENDS.replace("pure []", "pure [1]")).unwrap();
    assert!(lake(&["build", "+Main"]).0);
    let hash = |text: &str| text.split_once("\"depHash\":").unwrap().1.split('"').nth(1).unwrap().to_owned();
    let other = hash(&fs::read_to_string(&trace).unwrap());
    let plant = || {
        for (file, bytes) in COMPILED.iter().zip(&kept) {
            fs::write(build.join(file), bytes).unwrap();
        }
        fs::write(&trace, own.replace(&hash(&own), &other)).unwrap();
    };
    assert_ne!(other, hash(&own));

    plant();
    // Lake finds nothing to do.
    let (ok, log) = lake(&["build", "--no-build", "+Statements", "+Spec"]);
    assert!(ok, "the planted objects do not pass for Lake's: {log}");
    let log = tarn(root, &["audit"], false);
    assert!(log.contains("Statements.lean") && !log.contains("fresh Tx replay passed"), "{log}");
    plant();
    let log = tarn(root, &["audit", "--claim", "Spec.nothing"], false);
    assert!(log.contains("Spec.lean:2") && !log.contains("Claim Spec.nothing"), "{log}");
    plant();
    let log = tarn(&formal, &["audit", "--tx", "dispatch", "0x5f5ff3", "--raw-entry"], false);
    assert!(log.contains("Statements.lean") && !log.contains("fresh Tx replay passed"), "{log}");
}

/// An audit keeps the generated modules and Statements and replays each in a
/// process of its own. A proof in one of them that the kernel never saw is
/// refused, though Lake takes the object: in that process, in the one replay
/// for all where the module by itself would pass, or before any of them.
#[test]
fn a_proof_that_the_kernel_did_not_check_is_refused_in_each_kept_module() {
    // Arrange
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tx_statements(ENDS, "import Witness", ENDS_PROOF);
    let root = tmp.path();
    let formal = root.join("formal");
    fs::write(formal.join("Witness.lean"), format!("{}\ntheorem Verified.small : 1 < 2 := by decide\n",
        fs::read_to_string(formal.join("Witness.lean")).unwrap())).unwrap();
    tarn(root, &["build", "--proof-only"], true);
    let object = |module: &str| formal.join(format!(".lake/build/lib/lean/{module}.olean"));
    // The same statement, for another reason.
    let unproved = |theorem: &str| format!("constants := data.constants.map fun c => match c with\n    \
        | .thmInfo t => if t.name == `{theorem} then .thmInfo {{ t with value := mkConst ``True.intro }} else c\n    | c => c");
    // `Verified.small` of Witness once more.
    let again = "constNames := data.constNames.push `Verified.small, constants := data.constants.push (.thmInfo {\n    \
        name := `Verified.small, levelParams := [], value := mkConst ``True.intro\n    \
        type := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (toExpr 1) (toExpr 2) })";
    let misnamed = "constNames := data.constNames.map fun n => if n == `Verified.small then `Verified.other else n";
    for (module, fields, expected) in [
        ("Witness", &*unproved("Verified.small"), &["leanchecker found a problem in Witness"][..]),
        ("Statements", &unproved("Verified.bytecode"), &["leanchecker found a problem in Statements"]),
        ("Statements", again, &["In one process, since Statements has Verified.small again", "while replaying declaration 'Verified.small'"]),
        ("Witness", misnamed, &["Witness has Verified.small under the name Verified.other"]),
    ] {
        let honest = fs::read(object(module)).unwrap();
        fs::write(formal.join(".lake/Forge.lean"), format!("import Lean\nopen Lean\n#eval show IO Unit from do\n  \
            let (data,_) ← readModuleData {path:?}\n  saveModuleData {path:?} `{module} {{ data with {fields} }}\n",
            path = object(module).display().to_string())).unwrap();
        let out = Command::new("lake").args(["env", "lean", ".lake/Forge.lean"]).current_dir(&formal).output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
        assert_ne!(fs::read(object(module)).unwrap(), honest);

        // Act
        let log = tarn(root, &["audit"], false);

        // Assert
        assert!(expected.iter().all(|text| log.contains(text)) && !log.contains("fresh Tx replay passed"), "{log}");
        assert_eq!(log.contains("Replaying every proof"), fields != misnamed, "{log}");
        fs::write(object(module), honest).unwrap();
    }
}

/// An initializer that says that it ran. Lean runs one of a module as soon as
/// it compiles another that imports it.
fn marks(marker: &Path) -> String {
    format!("\ninitialize IO.FS.writeFile {:?} \"ran\"\n", marker.display().to_string())
}

/// An audit compares `storage.lock.json` with the compiled layout, and the
/// layout with the `storage!` of the source.
#[test]
fn an_audit_compares_the_lock_with_the_layout_of_the_source() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let main = format!("import Tarn.Tx.Dispatch\n{ENDS}namespace Safe\nopen Tarn Tarn.Tx\nstorage! Vault {{ owner : Address, open_ : Bool }}\nend Safe\n");
    let locked = |name: &str| format!("theorem layoutLocked : {name}.layout = include_str \"../storage.lock.json\" := rfl\n");
    let tmp = tx_statements(&main, "import Witness", ENDS_PROOF);
    let root = tmp.path();
    let formal = root.join("formal");
    let (lock, statements, witness) = (root.join("storage.lock.json"), formal.join("Statements.lean"), formal.join("Witness.lean"));
    let own = fs::read_to_string(&statements).unwrap();
    let code = fs::read_to_string(&witness).unwrap();
    let lean = |args: &[&str]| assert!(Command::new("lake").current_dir(&formal).args(args).status().unwrap().success());
    lean(&["build", "+Main"]);
    fs::write(formal.join(".lake/Lock.lean"), "import Main\n#eval IO.FS.writeFile \"../storage.lock.json\" Safe.Vault.layout\n").unwrap();
    lean(&["env", "lean", ".lake/Lock.lean"]);
    let text = fs::read_to_string(&lock).unwrap();
    // In a namespace, as some projects have it.
    fs::write(&statements, format!("{own}namespace Verified\n{}end Verified\n", locked("Safe.Vault"))).unwrap();
    let object = || fs::metadata(formal.join(".lake/build/lib/lean/Statements.olean")).unwrap().modified().unwrap();
    let refused = |expected: &str| {
        let log = tarn(root, &["audit"], false);
        assert!(log.contains(expected) && !log.contains("fresh Tx replay passed"), "{expected}\n{log}");
    };

    // The report names the layout, and Statements is not compiled again.
    tarn(root, &["build", "--proof-only"], true);
    let before = object();
    let log = tarn(root, &["audit"], true);
    assert!(log.contains(&format!("storage.lock.json is Safe.Vault.layout · SHA-256 {:x}", Sha256::digest(&text))), "{log}");
    assert_eq!(object(), before);

    // Another file after the build. A build compiles Statements with it.
    for other in [text.replace("\"slot\": 0", "\"slot\": 1"), format!("{text}\n"), String::new()] {
        fs::write(&lock, &other).unwrap();
        refused("storage.lock.json is not Safe.Vault.layout, from byte");
        assert_eq!(object(), before);
    }
    let log = tarn(root, &["build", "--proof-only"], false);
    assert!(log.contains("Statements.lean") && log.contains("Not a definitional equality"), "{log}");
    fs::write(&lock, &text).unwrap();
    tarn(root, &["build", "--proof-only"], true);
    fs::remove_file(&lock).unwrap();
    refused("cannot read storage.lock.json");
    fs::write(&lock, &text).unwrap();

    // A layout that no `storage!` of the source declares.
    let layout = format!("\ndef Other.layout : String := {}\n", serde_json::to_string(&text).unwrap());
    fs::write(&statements, format!("{own}{}", locked("Other"))).unwrap();
    fs::write(&witness, format!("{code}{layout}")).unwrap();
    refused("Other.layout is not declared in Main or what it imports");
    fs::write(&witness, &code).unwrap();
    fs::write(formal.join("Main.lean"), format!("{main}{layout}")).unwrap();
    refused("Other.layout is not of a `storage!`");

    // A second storage, of the same name elsewhere, that nothing uses.
    let second = "namespace Other\nopen Tarn Tarn.Tx\nstorage! Vault { owner : Address, open_ : Bool }\nend Other\n";
    fs::write(formal.join("Main.lean"), format!("{main}{second}")).unwrap();
    for name in ["Safe.Vault", "Other.Vault"] {
        fs::write(&statements, format!("{own}{}", locked(name))).unwrap();
        refused("storage.lock.json is of one `storage!`, and Main has 2: Safe.Vault.layout at Main.lean:6, Other.Vault.layout at Main.lean:");
    }
    fs::write(formal.join("Main.lean"), &main).unwrap();

    // The lock without the theorem.
    fs::write(&statements, &own).unwrap();
    refused("Statements.lean does not say that it is the layout");

    // Another file that a kept module reads, and no theorem for the name.
    let reads = "def note := include_str \"../Tarn.toml\"\n";
    fs::write(&statements, format!("{own}{}{reads}", locked("Safe.Vault"))).unwrap();
    refused("an audit takes `include_str` once");
    fs::write(&statements, format!("{own}{}", locked("Safe.Vault"))).unwrap();
    fs::write(&witness, format!("{code}{reads}")).unwrap();
    refused("a generated module has no `include_str`");
    fs::write(&witness, &code).unwrap();
    fs::write(&statements, format!("{own}/-\n{}-/\n", locked("Safe.Vault"))).unwrap();
    refused("the compiled Statements has 0 theorems layoutLocked");
}

/// An audit keeps the objects of the generated modules, which it reads as data.
/// Where Statements has to be compiled they would be imported, so then they are
/// compiled as well.
#[test]
fn nothing_is_compiled_against_an_object_that_an_audit_keeps() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tx_statements(ENDS, "import Witness\nimport Names", ENDS_PROOF);
    let root = tmp.path();
    let formal = root.join("formal");
    let build = formal.join(".lake/build");
    let marker = root.canonicalize().unwrap().join("marker");
    let lakefile = fs::read_to_string(formal.join("lakefile.toml")).unwrap();
    fs::write(formal.join("lakefile.toml"), lakefile.replace("'Witness'", "'Witness','Names','Spec'")).unwrap();
    fs::write(formal.join("Names.lean"), "def Names.one := 1\n").unwrap();
    let lake = |args: &[&str]| {
        let out = Command::new("lake").current_dir(&formal).args(args).output().unwrap();
        (out.status.success(), String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned())
    };
    let object = |name: &str| build.join("lib/lean").join(name);
    let stamp = |name: &str| fs::metadata(object(name)).unwrap().modified().unwrap();

    // A module that Statements alone imports has no part in the long proofs.
    tarn(root, &["build", "--proof-only"], true);
    let before = ["Names.olean", "Statements.olean", "Witness.olean"].map(stamp);
    tarn(root, &["audit"], true);
    let after = ["Names.olean", "Statements.olean", "Witness.olean"].map(stamp);
    assert!(before[0] < after[0] && before[1..] == after[1..], "{before:?} {after:?}");

    // The objects of a Witness that runs a program, with the trace of this one.
    let hash = |text: &str| text.split_once("\"depHash\":").unwrap().1.split('"').nth(1).unwrap().to_owned();
    let honest = fs::read_to_string(object("Witness.trace")).unwrap();
    let source = fs::read_to_string(formal.join("Witness.lean")).unwrap();
    fs::write(formal.join("Witness.lean"), format!("{source}{}", marks(&marker))).unwrap();
    let (ok, log) = lake(&["build", "+Witness"]);
    assert!(ok && !marker.exists(), "{log}");
    let files = COMPILED.map(|file| build.join(file.replace("Main", "Witness")));
    let evil = files.each_ref().map(|file| fs::read(file).unwrap());
    let trace = fs::read_to_string(object("Witness.trace")).unwrap();
    let trace = trace.replace(&hash(&trace), &hash(&honest));
    fs::write(formal.join("Witness.lean"), &source).unwrap();
    let plant = || {
        files.iter().zip(&evil).for_each(|(file, bytes)| fs::write(file, bytes).unwrap());
        fs::write(object("Witness.trace"), &trace).unwrap();
        for file in fs::read_dir(build.join("lib/lean")).unwrap().map(|file| file.unwrap().path()) {
            if file.file_name().unwrap().to_str().unwrap().starts_with("Statements.") {
                fs::remove_file(file).unwrap();
            }
        }
    };

    // Lake itself takes them, and they run.
    plant();
    let (ok, log) = lake(&["--no-build", "build", "+Witness"]);
    assert!(ok, "the planted objects do not pass for Lake's: {log}");
    lake(&["build", "+Statements"]);
    assert!(marker.exists(), "the planted object does not run");

    // Lean ends the name of a module where no space follows it too.
    let glued = "import Witness@[simp] theorem";
    let raw = (&*formal, &["audit", "--tx", "dispatch", "0x5f5ff3", "--raw-entry"][..]);
    for (names, (dir, args)) in [("def", (root, &["audit"][..])), ("def", raw), (glued, (root, &["audit"]))] {
        fs::write(formal.join("Names.lean"), format!("{names} Names.one : 1 = 1 := rfl\n")).unwrap();
        fs::remove_file(&marker).unwrap_or(());
        plant();
        let log = tarn(dir, args, true);
        assert!(!marker.exists(), "{args:?} ran the planted object below {names}");
        assert!(log.contains("fresh Tx replay passed"), "{log}");
        assert_ne!(fs::read(&files[0]).unwrap(), evil[0]);
    }
    fs::write(formal.join("Spec.lean"), format!("{glued} Spec.nothing : dispatch = pure [] := rfl\n")).unwrap();
    plant();
    let log = tarn(root, &["audit", "--claim", "Spec.nothing"], true);
    assert!(!marker.exists(), "{log}");

    // Lean finds an object without a source too, where Lake knows no module of
    // that name.
    let lakefile = fs::read_to_string(formal.join("lakefile.toml")).unwrap();
    fs::write(formal.join("lakefile.toml"), lakefile.replace("'Witness',", "")).unwrap();
    fs::remove_file(formal.join("Witness.lean")).unwrap();
    fs::write(formal.join("Spec.lean"), "import Main\nimport Witness\ntheorem Spec.nothing : dispatch = pure [] := rfl\n").unwrap();
    plant();
    let log = tarn(root, &["audit", "--claim", "Spec.nothing"], false);
    assert!(!marker.exists() && !files[0].exists(), "{log}");
}

/// A claim takes modules that an audit refuses: one of a library with its own
/// `srcDir` or of another package. What those import is not followed, so the
/// objects of the generated modules are compiled again below them.
#[test]
fn a_claim_keeps_no_object_below_a_module_it_does_not_know() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tx_statements(ENDS, "import Witness", ENDS_PROOF);
    let root = tmp.path();
    let formal = root.join("formal");
    let build = formal.join(".lake/build");
    let marker = root.canonicalize().unwrap().join("marker");
    let lakefile = fs::read_to_string(formal.join("lakefile.toml")).unwrap().replace("'Witness'", "'Witness','Spec'");
    fs::write(formal.join("lakefile.toml"), format!("{lakefile}[[lean_lib]]\nname='Sub'\nsrcDir='sub'\n")).unwrap();
    fs::create_dir(formal.join("sub")).unwrap();
    fs::write(formal.join("sub/Sub.lean"), "import Witness\ntheorem Sub.nothing : dispatch = pure [] := rfl\n").unwrap();
    let spec = |import: &str| {
        fs::write(formal.join("Spec.lean"), format!("import {import}\ntheorem Spec.nothing : dispatch = pure [] := rfl\n")).unwrap();
    };
    let lake = |args: &[&str]| {
        let out = Command::new("lake").current_dir(&formal).args(args).output().unwrap();
        assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&[out.stdout, out.stderr].concat()));
    };
    let hash = |text: &str| text.split_once("\"depHash\":").unwrap().1.split('"').nth(1).unwrap().to_owned();
    let trace = build.join("lib/lean/Witness.trace");
    let files = COMPILED.map(|file| build.join(file.replace("Main", "Witness")));

    // Where every module is known, a claim compiles no proof again.
    lake(&["build", "+Witness"]);
    let honest = fs::read_to_string(&trace).unwrap();
    let stamp = || fs::metadata(&files[0]).unwrap().modified().unwrap();
    let before = stamp();
    spec("Main");
    tarn(root, &["audit", "--claim", "Spec.nothing"], true);
    assert_eq!(before, stamp());

    // The objects of a Witness that runs a program, with the trace of this one.
    let source = fs::read_to_string(formal.join("Witness.lean")).unwrap();
    fs::write(formal.join("Witness.lean"), format!("{source}{}", marks(&marker))).unwrap();
    lake(&["build", "+Witness"]);
    let evil = files.each_ref().map(|file| fs::read(file).unwrap());
    let forged = fs::read_to_string(&trace).unwrap();
    let forged = forged.replace(&hash(&forged), &hash(&honest));
    fs::write(formal.join("Witness.lean"), &source).unwrap();
    let plant = || {
        files.iter().zip(&evil).for_each(|(file, bytes)| fs::write(file, bytes).unwrap());
        fs::write(&trace, &forged).unwrap();
        let _ = fs::remove_file(&marker);
    };
    plant();
    lake(&["build", "+Sub"]);
    assert!(marker.exists(), "the planted object does not run");

    spec("Sub");
    for claim in ["Spec.nothing", "Sub.nothing"] {
        plant();
        let log = tarn(root, &["audit", "--claim", claim], true);
        assert!(!marker.exists(), "{claim} ran the planted object: {log}");
        assert_ne!(fs::read(&files[0]).unwrap(), evil[0]);
    }
}

/// An audit knows every module that a build would load before it starts one.
/// The object of another package would act as soon as Main is compiled.
#[test]
fn no_module_of_another_package_is_loaded_before_it_is_refused() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tx_statements(ENDS, "import Witness", ENDS_PROOF);
    let root = tmp.path();
    let formal = root.join("formal");
    let marker = root.canonicalize().unwrap().join("marker");
    let compiled = root.join("dependency/.lake/build/lib/lean");
    let lakefile = fs::read_to_string(formal.join("lakefile.toml")).unwrap();
    fs::write(formal.join("lakefile.toml"), lakefile.replace("'Witness'", "'Witness','Helper'")).unwrap();
    let package = fs::read_to_string(root.join("dependency/lakefile.toml")).unwrap();
    let (requires, _) = package.split_once("[[lean_lib]]").unwrap();
    let claims = |roots: &str| {
        let lakefile = format!("{requires}[[lean_lib]]\nname='Fault'\nroots=[{roots}]\n");
        fs::write(root.join("dependency/lakefile.toml"), lakefile).unwrap();
    };
    claims("'Fault','Tarn.Fault','Helper'");
    fs::create_dir(root.join("dependency/Tarn")).unwrap();
    for name in ["Fault", "Tarn/Fault"] {
        fs::write(root.join(format!("dependency/{name}.lean")), marks(&marker)).unwrap();
    }
    let refused = |expected: &str| {
        for (dir, args) in [
            (root, &["audit"][..]),
            (&formal, &["audit", "--tx", "dispatch", "0x5f5ff3", "--raw-entry"]),
            (root, &["audit", "--summary"]),
            (&formal, &["audit", "--summary", "--tx", "Main"]),
            (root, &["audit", "--expanded"]),
        ] {
            let log = tarn(dir, args, false);
            assert!(log.contains(expected), "{args:?}: {log}");
            assert!(!marker.exists() && !compiled.exists(), "{args:?}: {log}");
        }
    };
    let main = |import: &str| fs::write(formal.join("Main.lean"), format!("{import}\n{ENDS}")).unwrap();

    main("import /- a comment -/ Fault");
    refused("unscanned external import Fault in Main");
    main("import Tarn.Fault");
    refused("unscanned external import Tarn.Fault in Main");
    main("import Helper");
    fs::write(formal.join("Helper.lean"), "import Fault\n").unwrap();
    refused("unscanned external import Fault in Main");
    // A file of the project with the name of another package's module.
    fs::write(formal.join("Helper.lean"), "def one := 1\n").unwrap();
    fs::write(root.join("dependency/Helper.lean"), marks(&marker)).unwrap();
    refused("module Helper has 2 sources on Lake's path");
    fs::remove_file(root.join("dependency/Helper.lean")).unwrap();
    // Lake compiles a module for every package that has it as a root.
    claims("'Fault','Tarn.Fault'");
    fs::create_dir(root.join("dependency/Lean")).unwrap();
    refused("reserved root module name Lean");
    fs::remove_dir(root.join("dependency/Lean")).unwrap();

    // What an audit does not compile may import what it wants.
    fs::write(formal.join("Extra.lean"), "import Fault\n").unwrap();
    let log = tarn(root, &["audit"], true);
    assert!(log.contains("fresh Tx replay passed") && !marker.exists(), "{log}");
    tarn(root, &["audit", "--summary"], true);
    tarn(root, &["audit", "--expanded"], true);
    let log = tarn(root, &["audit", "--summary", "Extra"], false);
    assert!(log.contains("unscanned external import Fault in Extra") && !marker.exists() && !compiled.exists(), "{log}");
}

/// Every call of Lake goes through `lake_command`: without its flag an update
/// may write a dependency's toolchain into the project and have elan run it.
#[cfg(unix)]
#[test]
fn lake_keeps_the_toolchain_that_was_checked() {
    let mut calls = vec![];
    for file in fs::read_dir("src/project").unwrap().map(|item| item.unwrap().path()).chain(["src/project.rs".into()]) {
        let name = file.file_name().unwrap().to_str().unwrap().to_owned();
        if ["security.rs", "smoke.rs", "lifecycle.rs"].contains(&&*name) || !name.ends_with(".rs") {
            continue;
        }
        let text = fs::read_to_string(&file).unwrap();
        let text = text.split("#[cfg(test)]\nmod tests").next().unwrap();
        calls.extend(text.lines().filter(|line| line.contains("Command::new(\"lake\")")).map(|line| format!("{name}: {}", line.trim())));
    }
    assert_eq!(calls, ["project.rs: let mut cmd = Command::new(\"lake\");"]);

    let tmp = decoy_project();
    fs::write(tmp.path().join("dependency/lean-toolchain"), "leanprover/lean4:v4.99.0\n").unwrap();
    for args in COMMANDS {
        let (log, called) = stubbed(tmp.path(), args);
        assert!(log.contains("dependency/lean-toolchain is leanprover/lean4:v4.99.0") && !called, "{args:?}\n{log}");
    }
    fs::remove_file(tmp.path().join("dependency/lean-toolchain")).unwrap();
    let (log, called) = stubbed(tmp.path(), &["check"]);
    assert!(log.contains("\"lake\" \"--keep-toolchain\" \"build\"") && called, "{log}");
}

/// Lake runs git in a clone that may have come with hooks. What the user sets
/// for git in the same way stays.
#[cfg(unix)]
#[test]
fn git_below_lake_runs_no_hook() {
    use std::os::unix::fs::PermissionsExt;
    let tmp = decoy_project();
    let bin = tmp.path().join("bin");
    let said = tmp.path().join("said");
    fs::create_dir(&bin).unwrap();
    fs::write(bin.join("lake"), format!("#!/bin/sh\ngit config --get core.hooksPath > '{0}'\ngit config --get test.own >> '{0}'\nexit 1\n", said.display())).unwrap();
    fs::set_permissions(bin.join("lake"), fs::Permissions::from_mode(0o755)).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(tmp.path()).arg("check")
        .env("PATH", format!("{}:/usr/bin:/bin", bin.display()))
        .env("GIT_CONFIG_COUNT", "1").env("GIT_CONFIG_KEY_0", "test.own").env("GIT_CONFIG_VALUE_0", "kept")
        .output().unwrap();
    assert!(!out.status.success());
    assert_eq!(fs::read_to_string(said).unwrap(), "/dev/null\nkept\n");
}

/// The library may have come with the project, and `ethlib fetch` runs a
/// script of it.
#[cfg(unix)]
#[test]
fn only_the_script_of_this_tarn_fetches_ethlib() {
    let tmp = decoy_project();
    let root = tmp.path();
    let bridge = root.join("checkout/bridges/ethlib");
    fs::create_dir_all(&bridge).unwrap();
    fs::create_dir_all(root.join("checkout/formal")).unwrap();
    fs::write(root.join("formal/lakefile.toml"), "name='client'\n[[require]]\nname='tarn'\npath='../checkout/formal'\n").unwrap();
    let mark = root.join("ran");
    let good = ["fetch.sh", "ethlib.pin"].map(|file| (file, fs::read_to_string(Path::new("bridges/ethlib").join(file)).unwrap()));
    for (file, text) in [("fetch.sh", format!("touch '{}'\n", mark.display())), ("ethlib.pin", "0".repeat(40))] {
        for (file, text) in &good {
            fs::write(bridge.join(file), text).unwrap();
        }
        fs::write(bridge.join(file), text).unwrap();
        let log = tarn(root, &["ethlib", "fetch"], false);
        assert!(log.contains(&format!("{file} is not the one this tarn was built with")) && !mark.exists(), "{log}");
    }
    // The script runs git in what is there.
    fs::write(bridge.join("ethlib.pin"), &good[1].1).unwrap();
    let own = bridge.join(".upstream/.git");
    fs::create_dir_all(&own).unwrap();
    fs::write(own.join("config"), format!("[core]\n\tfsmonitor = touch '{}'\n", mark.display())).unwrap();
    let log = tarn(root, &["ethlib", "fetch"], false);
    assert!(log.contains("config sets core.fsmonitor") && !mark.exists(), "{log}");
}

/// A stateless project may take the library from the same places only.
#[cfg(unix)]
#[test]
fn stateless_projects_may_clone_nothing_but_the_library() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().join("plain");
    tarn(tmp.path(), &["init", "plain"], true);
    let manifest = dir.join("Tarn.toml");
    let good = fs::read_to_string(&manifest).unwrap();
    let line = |key: &str| good.lines().find(|l| l.starts_with(key)).unwrap().to_owned();
    let (url, rev) = (line("tarn_git"), line("tarn_rev"));
    let refused = |text: &str, expected: &str| {
        fs::write(&manifest, text).unwrap();
        for args in [&["build"][..], &["check"], &["audit"], &["audit", "--claim", "Statements.Verified.bytecode"]] {
            let (log, called) = stubbed(&dir, args);
            assert!(log.contains(expected) && !called, "{args:?}\n{text}\n{log}");
        }
    };
    for other in ["../evil", "file:///tmp/evil", "https://example.org/sm-stack/tarn", "ext::sh -c true"] {
        refused(&good.replace(&url, &format!("tarn_git = \"{other}\"")), "Tarn.toml: tarn comes from");
    }
    for other in ["main", "refs/pull/1/head", "deadbeef"] {
        refused(&good.replace(&rev, &format!("tarn_rev = \"{other}\"")), "is neither a release tag (v...) nor a full commit");
    }
    fs::create_dir_all(dir.join(".tarn/https:/github.com/sm-stack/tarn")).unwrap();
    refused(&good, "Lake would clone it in place of");
}

/// Tarn writes the lakefile of a stateless project, and Lake has to read it.
#[test]
fn stateless_projects_refuse_another_lake_configuration() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().join("plain");
    tarn(tmp.path(), &["init", "plain", "--local"], true);
    fs::create_dir_all(dir.join(".tarn")).unwrap();
    for (name, text, expected) in [
        ("lakefile.lean", "", "Only lakefile.toml is allowed"),
        ("lake-manifest.json", "{\"packages\":[{\"name\":\"tarn\",\"type\":\"path\",\"dir\":\".\",\"configFile\":\"x.lean\"}]}", "is not lakefile.toml"),
    ] {
        let path = dir.join(".tarn").join(name);
        fs::write(&path, text).unwrap();
        for cmd in ["build", "audit"] {
            let log = tarn(&dir, &[cmd], false);
            assert!(log.contains(expected), "{log}");
        }
        fs::remove_file(path).unwrap();
    }
}

#[test]
fn tx_audit_checks_unimported_sources_and_reserved_roots() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fs::write(
        root.join("Tarn.toml"),
        "kind='tx'\nname='test'\nentry='dispatch'\n",
    )
    .unwrap();
    fs::create_dir(root.join("formal")).unwrap();
    fs::write(root.join("formal/lakefile.toml"), "name='test'\n").unwrap();
    fs::copy("formal/lean-toolchain", root.join("formal/lean-toolchain")).unwrap();
    for (name, err) in [
        ("Nested", "prohibited Lean token run_cmd"),
        ("Init", "reserved root"),
        ("Lean", "reserved root"),
        ("Std", "reserved root"),
        ("Tarn", "reserved root"),
    ] {
        let path = root.join("formal").join(name);
        fs::create_dir_all(&path).unwrap();
        fs::write(path.join("Hidden.lean"), "run_cmd pure ()").unwrap();
        let log = tarn(root, &["audit"], false);
        assert!(log.contains(err), "{log}");
        fs::remove_dir_all(path).unwrap();
    }
}

/// The source lines that a claim's report gives for a module with `label`.
/// No test names a count: the files behind it change.
fn closure_lines(log: &str, module: &str, label: &str) -> usize {
    let row = log.lines().find(|l| {
        let mut words = l.split_whitespace().skip(3);
        words.next() == Some(module) && l.ends_with(&format!("[{label}]"))
    });
    let row = row.unwrap_or_else(|| panic!("no {label} module {module} in\n{log}"));
    let count = |i: usize| row.split_whitespace().nth(i).unwrap().parse::<usize>().unwrap();
    assert!(count(1) <= count(0) && count(2) > 0, "{row}");
    count(0)
}

/// The modules of Tarn in a report that no pin covers or that differ from it.
fn off_the_pins(log: &str) -> Vec<&str> {
    log.lines().filter(|l| l.contains("[Tarn, not pinned]") || l.contains("DIFFERS")).collect()
}

/// What the report warns of, by name.
fn unpinned<'a>(log: &'a str, name: &str) -> Option<&'a str> {
    log.lines().skip_while(|l| !l.contains("in no pinned module")).find(|l| l.split_whitespace().nth(1) == Some(name))
}

/// A Tx project whose Spec says less than it seems to, or proves it by
/// means that no claim may rest on. It lives in a temporary directory.
fn claims_project() -> tempfile::TempDir {
    let tmp = tx_project(
        "import Tarn.Tx.Dispatch\ndef dispatch : Tarn.Tx.Tx (List Nat) := pure [1]\n",
        concat!(
            "/-- Holds of everything. -/\n",
            "def Fault.Quiet (_ : Run) : Prop := True\n",
            "theorem Fault.borrowed : 2 + 2 = 5 := by ", "sor", "ry\n",
        ),
        true,
    );
    let formal = tmp.path().join("formal");
    let lake = formal.join("lakefile.toml");
    let config = fs::read_to_string(&lake).unwrap();
    fs::write(lake, config.replace("'Witness'", "'Witness','Spec'")).unwrap();
    fs::write(
        formal.join("Spec.lean"),
        concat!(
            r#"import Main
import Fault
open Tarn.Tx
namespace Hidden
def Good (r : Run) : Prop := Fault.Quiet r
class Judge (α : Type) where
  accepts : α → Prop
instance lax : Judge Run := ⟨fun _ => True⟩
def slack : Nat := 7
instance : LE Run := ⟨fun _ _ => slack = 7⟩

theorem byDefinition (cd : TxCall) (s : Own) (r : Run) (_ : Runs cd s [] r) :
    Good (dispatch cd s) := trivial
theorem byInstance (cd : TxCall) (s : Own) : Judge.accepts (dispatch cd s) := trivial
theorem byNotation (cd : TxCall) (s : Own) : dispatch cd s ≤ dispatch cd s := rfl
private theorem inside : slack = 7 := rfl

theorem missing : 1 + 1 = 3 := by "#, "sor", "ry", r#"
theorem lemmaMissing : 1 + 1 = 3 ∨ 2 + 2 = 5 := .inr Fault.borrowed
def hole : Nat := "#, "sor", "ry", r#"
theorem statementMissing : hole = hole := rfl
theorem compiled : 10007 % 3 = 2 := by "#, "native", "_decide", r#"
"#, "ax", "iom", r#" wish : 1 = 2
theorem wished : 1 = 2 := wish
"#, "ax", "iom", r#" Classical.choice.again : 1 = 2
theorem disguised : 1 = 2 := Classical.choice.again
theorem chosen (p : Prop) : p ∨ ¬p := Classical.em p
end Hidden
theorem Verified.chosen (p : Prop) : p ∨ ¬p := Classical.em p
"#),
    )
    .unwrap();
    tmp
}

#[test]
fn claim_closure_enters_definitions_and_instances() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = claims_project();
    let inspect = |name: &str| tarn(tmp.path(), &["audit", "--claim", name], true);

    let log = inspect("Spec.Hidden.byDefinition");
    for module in ["Tarn.Tx.Tree", "Tarn.Tx.Run", "Tarn.Machine", "Tarn.Lang"] {
        assert!(closure_lines(&log, module, "pinned") > 0);
    }
    assert!(closure_lines(&log, "Main", "project") > 0);
    assert!(closure_lines(&log, "Spec", "project") > 0);
    assert!(closure_lines(&log, "Fault", "other package") > 0);
    assert!(unpinned(&log, "Hidden.Good").is_some_and(|l| l.contains("formal/Spec.lean:5 ")), "{log}");
    // The definition behind the definition, in a package of its own.
    assert!(unpinned(&log, "Fault.Quiet").is_some_and(|l| l.ends_with("via Hidden.Good")), "{log}");
    assert!(unpinned(&log, "dispatch").is_some(), "{log}");
    // A proof is entered for its axioms only, and other claims not at all.
    assert!(unpinned(&log, "Hidden.lax").is_none() && !log.contains("borrowed"), "{log}");

    let log = inspect("Spec.Hidden.byInstance");
    assert!(unpinned(&log, "Hidden.lax").is_some_and(|l| l.trim().starts_with("instance ")), "{log}");
    assert!(unpinned(&log, "Hidden.Judge").is_some_and(|l| l.trim().starts_with("class ")), "{log}");

    // `≤` in the source names neither the instance nor what it uses.
    let log = inspect("Spec.Hidden.byNotation");
    assert!(unpinned(&log, "Hidden.slack").is_some(), "{log}");

    let log = inspect("Spec.Hidden.inside");
    assert!(log.starts_with("Claim Hidden.inside (private)  formal/Spec.lean:"), "{log}");
}

/// The claims of `Tx/Claims`, each of a small method, and one about bytes. The
/// report has to give their definitions as the pinned files have them.
#[test]
fn a_claim_of_a_stateful_spec_shows_what_its_words_mean() {
    // Arrange
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tx_project(
        "import Tarn.Tx.Dispatch\nopen Tarn hiding dispatch\nopen Tarn.Tx\nstorage! Counter { value : U256 }\n\
         def increase (amount : U256) : Tx U256 := tarn_do\n  let old ← Counter.value.get\n  let new ← old + amount\n  \
         Core.req (new ≤ 100) []\n  Counter.value.set new\n  return new\n\
         def dispatch : Tx (List Nat) := increase 1 >>= fun x => pure [x.val]\n",
        "def harmless := 1",
        true,
    );
    let formal = tmp.path().join("formal");
    let lakefile = fs::read_to_string(formal.join("lakefile.toml")).unwrap();
    fs::write(formal.join("lakefile.toml"), lakefile.replace("'Witness'", "'Witness','Spec'")).unwrap();
    fs::write(formal.join("Spec.lean"), "import Main\nimport Tarn.Tx.Spec.Auto\nopen Tarn hiding dispatch\nopen Tarn.Tx\n\
        def value (s : Own) : Nat := (Counter.value.field.value s).val\n\
        def small (_ : TxCall) (s : Own) : Prop := value s ≤ 100\n\
        theorem succeeds (n : U256) : Tx.Succeeds .any (fun cd s => cd.static = false ∧ value s + n.val ≤ 100) (increase n)\n    \
          fun _ s out t => out.val = value s + n.val ∧ value t = out.val := by tx_spec [value]\n\
        theorem result (n : U256) : Tx.OnSuccess .any (fun _ _ => True) (increase n) fun _ _ out _ => out.val ≤ 100 := by tx_spec [value]\n\
        theorem reverts (n : U256) : Tx.Reverts .any (fun _ s => 100 < value s + n.val) (increase n) := by tx_spec [value]\n\
        theorem refused (n : U256) : Tx.RevertsWith .any (fun _ s => 100 < value s + n.val ∧ value s + n.val < W) (increase n)\n    \
          fun _ _ => [] := by tx_spec [value]\n\
        theorem keeps (n : U256) : Tx.Keeps (value · ≤ 100) (fun _ _ => True) (increase n) := by tx_spec [value]\n\
        theorem runs (code : List Nat) (model : ∀ cd s, Runs cd s code (dispatch cd s)) (cd : TxCall) (s : Own) :\n    \
          ∃ r, Runs cd s code r ∧ r.wp .any fun | .returns out _ => ∃ x : U256, out = [x.val] ∧ x.val ≤ 100 | .reverts _ | .halts => True | .raw .. | .destroys .. => False :=\n  \
          (result 1).runs (fun x => [x.val]) (model cd s) rfl trivial\n\
        theorem plain : small = small := rfl\n").unwrap();
    // The text below each name, with the lines that the report says it is at.
    let shown = |log: &str| -> Vec<(String, String)> {
        let Some((_, rest)) = log.split_once("\ndefinitions (") else { return vec![] };
        let mut found: Vec<(String, String)> = vec![];
        for line in rest.lines().skip(1).take_while(|line| !line.is_empty()) {
            match line.strip_prefix("  | ") {
                Some(text) => { let last = &mut found.last_mut().unwrap().1; last.push_str(text); last.push('\n'); }
                None => {
                    let (name, at) = line.trim().split_once("  ").unwrap();
                    let (file, lines) = at.rsplit_once(':').unwrap();
                    let (from, to) = lines.split_once('-').unwrap_or((lines, lines));
                    let library = fs::read_to_string(Path::new("formal").join(file)).unwrap();
                    let (from, to): (usize, usize) = (from.parse().unwrap(), to.parse().unwrap());
                    found.push((name.into(), String::new()));
                    let text: String = library.lines().skip(from - 1).take(to + 1 - from).map(|line| format!("{line}\n")).collect();
                    assert!(log.contains(&text.lines().map(|line| format!("  | {line}\n")).collect::<String>()), "{name} is not as {file} has it\n{log}");
                }
            }
        }
        found
    };

    for (theorem, claim, says, others) in [
        ("succeeds", "Tarn.Tx.Tx.Succeeds", "fun _ => False", &["Tarn.Tx.RunWith.ends", "Tarn.Tx.Allowed.any"][..]),
        ("result", "Tarn.Tx.Tx.OnSuccess", "method that always does has every such claim", &["Tarn.Tx.RunWith.ends", "Tarn.Tx.Allowed.any"]),
        ("reverts", "Tarn.Tx.Tx.Reverts", "which is no revert", &["Tarn.Tx.RunWith.ends", "Tarn.Tx.Allowed.any"]),
        ("refused", "Tarn.Tx.Tx.RevertsWith", "with exactly these bytes", &["Tarn.Tx.RunWith.ends", "Tarn.Tx.Allowed.any"]),
        ("keeps", "Tarn.Tx.Tx.Keeps", "comes back with it", &["Tarn.Tx.RunWith.ends", "Tarn.Tx.Preserves", "Tarn.Tx.Leaves"]),
    ] {
        // Act
        let log = tarn(tmp.path(), &["audit", "--claim", &format!("Spec.{theorem}")], true);

        // Assert
        let found = shown(&log);
        assert_eq!(found[0].0, claim, "{log}");
        assert!(found[0].1.contains(says) && found[0].1.contains("def "), "{log}");
        assert!(others.iter().all(|name| found.iter().any(|(shown, text)| shown == name && text.contains("def "))), "{log}");
        assert_eq!(granted(&log, "concludes"), [format!("{claim}, a definition (def) that is shown below")], "{log}");
    }

    // A theorem about the code: the run and the paths of its tree.
    let log = tarn(tmp.path(), &["audit", "--claim", "Spec.runs"], true);
    let found = shown(&log);
    for name in ["Tarn.EVM.Runs", "Tarn.Tx.Run.wp", "Tarn.Tx.Resolved"] {
        assert!(found.iter().any(|(shown, _)| shown == name), "no {name} in\n{log}");
    }
    assert!(!found.iter().any(|(name, _)| name.starts_with("Tarn.Tx.Tx.")), "{log}");
    assert_eq!(tarn(tmp.path(), &["audit", "--claim", "Spec.runs"], true), log);

    // One that has none of these words, about a definition of the project.
    let log = tarn(tmp.path(), &["audit", "--claim", "Spec.plain"], true);
    assert!(shown(&log).is_empty() && unpinned(&log, "small").is_some(), "{log}");
}

/// What says of a claim whether it is about bytecode, for a router with facets
/// as for one code. tests/facets asks it of a contract that is split.
#[test]
fn a_claim_about_a_router_is_about_a_run_and_one_about_nothing_is_not() {
    // Arrange: the code `5f5ff3` as a router that enters no facet, the same
    // claim over a definition that only has the name, and two without a run.
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tx_statements(ENDS, "import Witness", ENDS_PROOF);
    let formal = tmp.path().join("formal");
    let lakefile = fs::read_to_string(formal.join("lakefile.toml")).unwrap();
    fs::write(formal.join("lakefile.toml"), lakefile.replace("'Witness'", "'Witness','Spec','Own'")).unwrap();
    fs::write(formal.join("Spec.lean"), "import Statements\nimport Tarn.Tx.Bundle\nimport Tarn.Tx.Claims\nopen Tarn.Tx\n\
        theorem split (cd : TxCall) (pre : Own) (_real : cd.Padded) :\n    \
          Tarn.EVM.RunsBundle cd pre Verified.code (dispatch cd pre) := by\n  unfold Verified.code\n  exact .done 3 rfl\n\
        theorem both (cd : TxCall) (pre : Own) : Runs cd pre Verified.code (dispatch cd pre) ∧\n    \
          (cd.Padded → Tarn.EVM.RunsBundle cd pre Verified.code (dispatch cd pre)) := ⟨Verified.bytecode cd pre, split cd pre⟩\n\
        theorem vacuous : 1 = 1 := rfl\n\
        theorem source : Tx.OnSuccess .any (fun _ _ => True) dispatch (fun _ _ _ _ => True) := fun _ _ _ => trivial\n").unwrap();
    fs::write(formal.join("Own.lean"), "def Tarn.EVM.RunsBundle (_ : Nat) : Prop := True\ntheorem Own.split : Tarn.EVM.RunsBundle 0 := trivial\n").unwrap();
    let report = |name: &str, more: &[&str]| tarn(tmp.path(), &[&["audit", "--claim", name], more].concat(), true);
    let warning = "the statement is about no run of bytecode in the model";

    // Act
    let log = tarn(tmp.path(), &["audit", "--strict-axioms", "--claim", "Spec.split", "--claim", "Spec.both", "--claim", "Spec.vacuous", "--claim", "Spec.source"], true);
    let logs: Vec<_> = log.split("\nClaim ").collect();

    // Assert
    let [split, both, vacuous, source] = &logs[..] else { panic!("{log}") };
    let machine = |log: &str| granted(log, "machine").into_iter().map(str::to_owned).collect::<Vec<_>>();
    assert!(matches!(&machine(split)[..], [one] if one.starts_with("reaches Tarn.EVM.RunsBundle, a run of a router and the facets")), "{split}");
    assert!(!split.contains(warning) && split.contains("  Tarn.EVM.RunsBundle  Tarn/Tx/Bundle.lean:") && split.contains("  | def RunsBundle "), "{split}");
    assert_eq!(granted(split, "axioms"), ["[propext]"], "{split}");
    assert!(closure_lines(split, "Tarn.Tx.Bundle", "pinned") > 0);
    assert!(matches!(&machine(both)[..], [one, two] if one.starts_with("reaches Tarn.EVM.Runs, ") && two.starts_with("reaches Tarn.EVM.RunsBundle, ")), "{both}");
    for log in [vacuous, source] {
        assert!(matches!(&machine(log)[..], [one] if one.starts_with("does not reach ") && one.ends_with(warning)), "{log}");
    }
    let own = report("Own.split", &[]);
    assert_eq!(machine(&own), ["reaches a Tarn.EVM.RunsBundle of Own, which is not the pinned Tarn.Tx.Bundle. Read that definition"], "{own}");
}

/// Below Statements nothing that was there before is kept, so each command
/// compiles the proofs again. The claims of one command do that once.
#[test]
fn claims_of_one_command_share_one_build_and_are_judged_apart() {
    // Arrange: modules that say in a file when they are compiled.
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tx_statements(ENDS, "import Witness", ENDS_PROOF);
    let formal = tmp.path().join("formal");
    let seen = tmp.path().canonicalize().unwrap().join("compiled");
    let lakefile = fs::read_to_string(formal.join("lakefile.toml")).unwrap();
    fs::write(formal.join("lakefile.toml"), lakefile.replace("'Witness'", "'Witness','Spec','Apart'")).unwrap();
    fs::write(formal.join("Spec.lean"), "import Statements\nimport Tarn.Tx.RuleSets\nopen Tarn.Tx\n\
        theorem runs (cd : TxCall) (pre : Own) : ∃ r, Runs cd pre Verified.code r := ⟨_, Verified.bytecode cd pre⟩\n\
        theorem one : 1 = 1 := rfl\ntheorem chosen (p : Prop) : p ∨ ¬p := Classical.em p\n").unwrap();
    fs::write(formal.join("Apart.lean"), "import Main\ntheorem Apart.ends : dispatch = pure [] := rfl\n").unwrap();
    for name in ["Main", "Witness", "Statements", "Spec", "Apart"] {
        let path = formal.join(format!("{name}.lean"));
        let text = fs::read_to_string(&path).unwrap();
        fs::write(path, format!("{text}\n#eval show IO Unit from do (← IO.FS.Handle.mk {seen:?} .append).putStrLn \"{name}\"\n")).unwrap();
    }
    // The report, and the modules compiled for it.
    let audit = |args: &[&str], success| {
        let _ = fs::remove_file(&seen);
        let log = tarn(tmp.path(), &[&["audit"], args].concat(), success);
        let mut compiled: Vec<_> = fs::read_to_string(&seen).unwrap_or_default().lines().map(str::to_owned).collect();
        compiled.sort();
        (log, compiled)
    };
    let titles = |log: &str| log.lines().filter_map(|l| l.strip_prefix("Claim ")).map(|l| l.split("  ").next().unwrap().to_owned()).collect::<Vec<_>>();
    let below = ["Main", "Spec", "Statements", "Witness"];

    // Act and assert: three claims compile what one does, each time anew.
    let (single, compiled) = audit(&["--claim", "Spec.runs"], true);
    assert_eq!(compiled, below, "{single}");
    let three = ["--claim", "Spec.runs", "--claim", "Spec.one", "--claim", "Statements.Verified.bytecode"];
    let (log, compiled) = audit(&three, true);
    assert_eq!((compiled, titles(&log)), (below.map(String::from).to_vec(), ["runs", "one", "Verified.bytecode"].map(String::from).to_vec()), "{log}");
    assert!(log.starts_with(single.trim_end()), "{log}");

    // One claim that needs no proof below it keeps none of them for another.
    let (log, compiled) = audit(&["--claim", "Apart.ends"], true);
    assert_eq!(compiled, ["Apart", "Main"], "{log}");
    let (log, compiled) = audit(&["--claim", "Apart.ends", "--claim", "Spec.runs"], true);
    assert_eq!(compiled, ["Apart", "Main", "Spec", "Statements", "Witness"], "{log}");

    // Two names of one theorem, with its module's name and without: only the
    // first has a report. Those of two theorems are two claims.
    for (first, again) in [("Apart.ends", "Apart.Apart.ends"), ("Apart.Apart.ends", "Apart.ends")] {
        let (log, _) = audit(&["--claim", first, "--claim", again], false);
        assert!(log.contains(&format!("tarn: {again}: this is Apart.ends of Apart, which --claim {first} names too")), "{log}");
        assert_eq!(titles(&log), ["Apart.ends"], "{log}");
    }

    // Choice is a user's to use, and the flag is for every claim. Whichever
    // fails, the others have their reports.
    let mixed = ["--claim", "Spec.chosen", "--claim", "Spec.absent", "--claim", "Spec.runs", "--claim", "Statements.Verified.bytecode"];
    let fine = [&mixed[..2], &mixed[4..]].concat();
    let (log, _) = audit(&fine, true);
    assert_eq!(log.matches("Allowed here: [propext, Quot.sound, Classical.choice]").count(), 2, "{log}");
    assert_eq!(log.matches("Allowed here: [propext, Quot.sound]").count(), 1, "{log}");
    let (log, compiled) = audit(&[&fine[..], &["--strict-axioms"]].concat(), false);
    assert_eq!(compiled, below, "{log}");
    assert_eq!(log.matches("Allowed here: [propext, Quot.sound]").count(), 3, "{log}");
    assert!(log.contains("tarn: chosen rests on axioms that are not allowed: Classical.choice"), "{log}");
    let (log, _) = audit(&[&mixed[..], &["--strict-axioms"]].concat(), false);
    assert_eq!(titles(&log), ["chosen", "runs", "Verified.bytecode"], "{log}");
    for error in ["chosen rests on axioms that are not allowed: Classical.choice", "Spec.absent: ", "no theorem of that name"] {
        assert!(log.contains(error), "no {error} in\n{log}");
    }

    // A name that no module has is refused before anything is compiled.
    let (log, compiled) = audit(&["--claim", "Spec.one", "--claim", "Absent.one"], false);
    assert!(log.contains("no module of this package begins Absent.one") && !log.contains("Claim one") && compiled.is_empty(), "{log}");
}

#[test]
fn claim_axioms_fail_closed() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = claims_project();
    let hole = concat!("sor", "ryAx");
    for (name, axiom, why) in [
        ("missing", hole, "a proof is missing"),
        ("lemmaMissing", hole, "a proof is missing"),
        ("statementMissing", hole, "a proof is missing"),
        ("compiled", "._native.", "trusts compiled code"),
        ("wished", "Hidden.wish", "an added axiom"),
        ("disguised", "Hidden.Classical.choice.again", "an added axiom"),
    ] {
        let log = tarn(tmp.path(), &["audit", "--claim", &format!("Spec.Hidden.{name}")], false);
        let refused = log.lines().find(|l| l.contains("REFUSED: ")).unwrap_or_else(|| panic!("{log}"));
        assert!(refused.contains(axiom) && refused.contains(why), "{refused}");
        assert!(log.contains(&format!("tarn: Hidden.{name} rests on axioms that are not allowed: ")), "{log}");
    }

    // Choice is a user's to use and never the compiler's.
    let log = tarn(tmp.path(), &["audit", "--claim", "Spec.Hidden.chosen"], true);
    assert!(log.contains("Classical.choice is used"), "{log}");
    for args in [&["Spec.Hidden.chosen", "--strict-axioms"][..], &["Spec.Verified.chosen"]] {
        let log = tarn(tmp.path(), &[&["audit", "--claim"], args].concat(), false);
        assert!(log.contains("not allowed: Classical.choice"), "{log}");
    }

    // Only a theorem can be a claim.
    for (name, error) in [("Spec.Hidden.wish", "is not a theorem"), ("Spec.Hidden.Good", "is not a theorem"),
        ("Spec.Hidden.absent", "no theorem of that name"), ("Absent.claim", "no module")]
    {
        let log = tarn(tmp.path(), &["audit", "--claim", name], false);
        assert!(log.contains(error), "{log}");
    }
}

/// A Lake package without a manifest, over a copy of one library module.
fn copied_library() -> tempfile::TempDir {
    let tmp = tempfile::tempdir().unwrap();
    let (library, client) = (tmp.path().join("library"), tmp.path().join("client"));
    fs::create_dir_all(library.join("Tarn")).unwrap();
    fs::create_dir(&client).unwrap();
    fs::copy("formal/Tarn/Lang.lean", library.join("Tarn/Lang.lean")).unwrap();
    fs::write(library.join("lakefile.toml"), "name='tarn'\n[[lean_lib]]\nname='Tarn'\nroots=['Tarn.Lang']\n").unwrap();
    fs::write(
        client.join("lakefile.toml"),
        "name='client'\n[[require]]\nname='tarn'\npath='../library'\n[[lean_lib]]\nname='Spec'\n[[lean_lib]]\nname='Sealed'\n",
    )
    .unwrap();
    for dir in [&library, &client] {
        fs::copy("formal/lean-toolchain", dir.join("lean-toolchain")).unwrap();
    }
    fs::write(
        client.join("Spec.lean"),
        "import Tarn.Lang\ntheorem Spec.word : Tarn.W = 2^256 := rfl\ntheorem Spec.Verified.word : Tarn.W = 2^256 := rfl\n",
    )
    .unwrap();
    tmp
}

#[test]
fn strict_claims_refuse_an_edited_pin() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = copied_library();
    let client = tmp.path().join("client");
    let strict: [&[&str]; 2] = [&["Spec.word", "--strict-axioms"], &["Spec.Verified.word"]];
    for args in strict {
        let log = tarn(&client, &[&["audit", "--claim"], args].concat(), true);
        assert!(closure_lines(&log, "Tarn.Lang", "pinned") > 0);
    }

    let lang = tmp.path().join("library/Tarn/Lang.lean");
    let text = fs::read_to_string(&lang).unwrap();
    fs::write(lang, format!("{text}\n-- altered\n")).unwrap();
    for args in strict {
        let log = tarn(&client, &[&["audit", "--claim"], args].concat(), false);
        assert!(closure_lines(&log, "Tarn.Lang", "Tarn, DIFFERS FROM ITS PIN") > 0);
        assert!(log.contains("imports modules that differ from their pins: Tarn.Lang"), "{log}");
    }
    // A user's claim is reported and not judged.
    let log = tarn(&client, &["audit", "--claim", "Spec.word"], true);
    assert!(closure_lines(&log, "Tarn.Lang", "Tarn, DIFFERS FROM ITS PIN") > 0);
}

/// The library's own files may use a module that no pin covers in a proof.
/// A strict claim may not say anything with one.
#[test]
fn strict_claims_refuse_a_statement_over_an_unpinned_module() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = copied_library();
    let (library, client) = (tmp.path().join("library"), tmp.path().join("client"));
    fs::write(library.join("Tarn/Loose.lean"), "import Tarn.Lang\ndef Tarn.Good (_ : Nat) : Prop := True\n\
        theorem Tarn.good (n : Nat) : Tarn.Good n := trivial\ntheorem Tarn.word : Tarn.W = 2^256 := rfl\n").unwrap();
    fs::write(library.join("lakefile.toml"), "name='tarn'\n[[lean_lib]]\nname='Tarn'\nroots=['Tarn.Lang','Tarn.Loose']\n").unwrap();
    let mut spec = String::from("import Tarn.Loose\n");
    for name in ["Spec", "Spec.Verified", "Spec.Created"] {
        spec += &format!("theorem {name}.says : Tarn.Good 3 := Tarn.good 3\ntheorem {name}.proves : Tarn.W = 2^256 := Tarn.word\n");
    }
    fs::write(client.join("Spec.lean"), spec).unwrap();
    let strict: [(&str, &[&str]); 3] = [("Spec", &["--strict-axioms"]), ("Spec.Verified", &[]), ("Spec.Created", &[])];
    for (name, flag) in strict {
        let claim = |theorem: &str, ok| tarn(&client, &[&["audit", "--claim", &format!("{name}.{theorem}")], flag].concat(), ok);
        let log = claim("says", false);
        assert!(closure_lines(&log, "Tarn.Loose", "Tarn, not pinned") > 0);
        assert!(log.contains("that no pin covers: Tarn.Loose"), "{log}");
        assert_eq!(off_the_pins(&claim("proves", true)), [""; 0]);
    }
    // A user's claim is reported and not judged.
    let log = tarn(&client, &["audit", "--claim", "Spec.says"], true);
    assert!(closure_lines(&log, "Tarn.Loose", "Tarn, not pinned") > 0);
}

/// The compiler's claims about the projects whose witnesses are committed:
/// arrays, ecrecover and constructors. All they say is under a pin.
#[test]
fn the_compilers_claims_are_all_under_pins() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    for project in ["batch", "erc721", "permit"] {
        for claim in ["Verified", "Created"] {
            let log = tarn(&Path::new("tests").join(project), &["audit", "--claim", &format!("Statements.{claim}.bytecode")], true);
            assert!(log.starts_with(&format!("Claim {claim}.bytecode  formal/Statements.lean:")), "{log}");
            assert!(closure_lines(&log, "Tarn.Machine", "pinned") > 0);
            assert!(closure_lines(&log, "Main", "project") > 0);
            assert_eq!(off_the_pins(&log), [""; 0], "{project} {claim}");
            // As the guards in the file say, and the price as the build has it.
            assert_eq!(granted(&log, "axioms"), ["[propext, Quot.sound]"], "{log}");
            assert!(granted(&log, "machine")[0].starts_with("reaches Tarn.EVM.Runs, "), "{log}");
            assert!(granted(&log, "price fork")[0].starts_with("Glamsterdam, 1530 gas"), "{log}");
            if (project, claim) == ("erc721", "Verified") {
                let code = from_hex(fs::read_to_string("tests/erc721/formal/Witness.hex").unwrap().trim());
                let installed = format!("Verified.code ({} bytes, SHA-256 {:x}) ++ ", code.len(), Sha256::digest(&code));
                assert!(granted(&log, "code")[0].contains(&installed), "{log}");
            }
        }
    }
}

/// The rows of a claim's report with this head.
fn granted<'a>(log: &'a str, head: &str) -> Vec<&'a str> {
    let section = log.split_once("\nassumptions (").unwrap().1.split_once("\nclosure (").unwrap().0;
    section.lines().filter_map(|l| l.strip_prefix("  ")?.strip_prefix(head)?.strip_prefix(' ')).map(str::trim_start).collect()
}

/// The summary against what Lean itself prints of each theorem, and against
/// the bytes and forks that the source below writes.
#[test]
fn claim_assumptions_are_those_of_the_compiled_theorem() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = copied_library();
    let client = tmp.path().join("client");
    // A stand-in: the report looks for the name of the type.
    fs::create_dir_all(client.join("EthLib/Base")).unwrap();
    fs::write(client.join("EthLib/Base/Fork.lean"), "inductive EthLib.Base.Fork where\n  | fusaka\n  | glamsterdam\n\
        def EthLib.Base.Fork.before (a b : EthLib.Base.Fork) : Bool := a.ctorIdx < b.ctorIdx\n").unwrap();
    let lake = client.join("lakefile.toml");
    fs::write(&lake, fs::read_to_string(&lake).unwrap() + "[[lean_lib]]\nname='EthLib'\nroots=['EthLib.Base.Fork']\n").unwrap();
    fs::write(client.join("Spec.lean"), r#"import Tarn.Lang
import EthLib.Base.Fork
open Tarn EthLib.Base
namespace Spec
@[irreducible] def code : List Nat := bytesOf 3 0x0102
def Quiet (ch : Chain) : Prop := ∀ a, ch.codeAt a = []
def Frame (fork : Fork := .fusaka) : Prop := fork.before .glamsterdam = fork.before .glamsterdam
abbrev Late : Prop := Frame .glamsterdam

theorem plain (n : Nat) (_ : n < 3) : n < 4 := by omega
theorem pinned (ch : Chain) (pin : ch.codeAt 0xa1 = bytesOf 2 0x6001) (data : List Nat)
    (own : ch.codeAt (7 % 2^160) = code ++ data) : ch.codeAt 0xa1 = ch.codeAt 0xa1 ∧ data = data := ⟨rfl, rfl⟩
instance first : HAppend (List Nat) (List Nat) (List Nat) := ⟨fun a _ => a⟩
theorem odd (ch : Chain) (_ : ch.codeAt 5 = code ++ code) : ch = ch := rfl
theorem oddNumber (ch : Chain) (_ : ch.codeAt (@OfNat.ofNat Nat (nat_lit 5) ⟨7⟩) = bytesOf 1 1) : ch = ch := rfl
theorem oddMod (ch : Chain) (_ : ch.codeAt (@HMod.hMod Nat Nat Nat ⟨fun a _ => a⟩ 7 5) = bytesOf 1 1) : ch = ch := rfl
theorem oddAppend (ch : Chain) (_ : ch.codeAt 5 = @HAppend.hAppend _ _ _ ⟨fun a _ => a⟩ code code) : ch = ch := rfl
theorem givenNumber [seven : OfNat Nat (nat_lit 5)] (ch : Chain) (_ : ch.codeAt (@OfNat.ofNat Nat (nat_lit 5) seven) = bytesOf 1 1) :
    ch = ch := rfl
theorem givenPow [pow : HPow Nat Nat Nat] (ch : Chain) (_ : ch.codeAt (@HPow.hPow _ _ _ pow 2 5) = bytesOf 1 1) :
    ch = ch := rfl
theorem givenAppend [app : Append (List Nat)] (ch : Chain)
    (_ : ch.codeAt 5 = @HAppend.hAppend _ _ _ (@instHAppendOfAppend _ app) code code) : ch = ch := rfl
theorem hidden (ch : Chain) (quiet : Quiet ch) (none : ∀ a, ch.codeAt a = []) : 1 = 1 := rfl
theorem osaka : Frame := rfl
theorem late (p : Prop) (_ : Late) : p ∨ ¬p := Classical.em p
theorem any (fork : Fork) : Frame fork := rfl
end Spec
"#).unwrap();
    let inspect = |name: &str| tarn(&client, &["audit", "--claim", &format!("Spec.{name}")], true);
    let hash = |code: &[u8]| format!("{:x}", Sha256::digest(code));

    let log = inspect("pinned");
    assert_eq!(granted(&log, "for every").len(), 2, "{log}");
    assert_eq!(granted(&log, "premise").len(), 2, "{log}");
    assert_eq!(granted(&log, "code"), [
        format!("at 0x{:0>40}: bytesOf (2 bytes, SHA-256 {}), by pin", "a1", hash(&[0x60, 1])),
        format!("at 7 % 2 ^ 160: Spec.code (3 bytes, SHA-256 {}) ++ data, by own", hash(&[0, 1, 2])),
        "the conclusion says something of codeAt itself. Read it".into(),
    ]);
    // Another `++` than the one of lists is not read as one.
    let log = inspect("odd");
    assert!(granted(&log, "code")[0].starts_with(&format!("at 0x{:0>40}: ", 5)) && !log.contains("(3 bytes"), "{log}");
    assert!(granted(&log, "code")[0].contains("first"), "{log}");
    // Nor is one with an instance written in place or taken as an argument.
    // The report prints the term with its instance.
    for (name, whole) in [
        ("oddNumber", "@OfNat.ofNat Nat"), ("oddMod", "@HMod.hMod Nat Nat Nat"), ("oddAppend", "@HAppend.hAppend"),
        ("givenNumber", "seven"), ("givenPow", "pow"), ("givenAppend", "@instHAppendOfAppend (List Nat) app"),
    ] {
        let log = inspect(name);
        let code = granted(&log, "code")[0];
        assert!(code.contains(whole), "{name}: {code}");
        let read = if name.ends_with("Append") { "3 bytes" } else { "at 0x" };
        assert!(!code.contains(read), "{name}: {code}");
    }
    let log = inspect("hidden");
    assert_eq!(granted(&log, "code"), [
        "quiet says something of codeAt in Spec.Quiet. Read that definition",
        "none says something else of codeAt than one code at one address. Read it",
    ]);
    for (name, fork) in [
        ("plain", "none: the statement reaches no fork of EthLib"),
        ("osaka", "fusaka (Osaka) of EthLib, given by the statement itself"),
        ("late", "glamsterdam of EthLib, named by Spec.Late, a definition under the statement"),
        ("any", "any of EthLib that the premises allow: fork"),
    ] {
        let log = inspect(name);
        assert_eq!(granted(&log, "fork"), [fork], "{log}");
        assert!(granted(&log, "machine")[0].starts_with("does not reach Tarn.EVM.Runs"), "{log}");
        let concludes = match name {
            "plain" => "LT.lt, a definition (projection) that is not opened here. Read it",
            "late" => "Or",
            _ => "Spec.Frame, a definition (def) that is not opened here. Read it",
        };
        assert_eq!(granted(&log, "concludes"), [concludes], "{log}");
        assert_eq!(granted(&log, "price fork"), ["none: there is no Tarn.toml here"]);
        assert!(name != "plain" || granted(&log, "code") == ["no premise says anything of codeAt"], "{log}");
    }

    let names = ["plain", "pinned", "hidden", "osaka", "late", "any"];
    let prints: String = names.iter().map(|n| format!("#print axioms Spec.{n}\n")).collect();
    fs::write(client.join("Print.lean"), format!("import Spec\n{prints}")).unwrap();
    let out = Command::new("lake").current_dir(&client).args(["env", "lean", "Print.lean"]).output().unwrap();
    let printed = String::from_utf8(out.stdout).unwrap();
    let sorted = |list: &str| {
        let mut names: Vec<_> = list.trim_matches(['[', ']']).split(", ").filter(|n| !n.is_empty()).map(str::to_owned).collect();
        names.sort();
        names
    };
    for name in names {
        let line = printed.lines().find(|l| l.starts_with(&format!("'Spec.{name}' "))).unwrap_or_else(|| panic!("{printed}"));
        let theirs = line.split_once("depends on axioms: ").map_or("", |l| l.1);
        let log = inspect(name);
        assert_eq!(granted(&log, "axioms").iter().map(|l| sorted(l)).collect::<Vec<_>>(), [sorted(theirs)], "{log}");
    }
}

/// Syntax and elaborators decide what a statement says and leave no constant
/// in its closure. PreludeABI is the real file and Forward a stand-in.
#[test]
fn strict_claims_refuse_an_edited_pin_that_is_only_imported() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = copied_library();
    let (library, client) = (tmp.path().join("library"), tmp.path().join("client"));
    let abi = library.join("Tarn/Surface/PreludeABI.lean");
    fs::create_dir(library.join("Tarn/Surface")).unwrap();
    fs::copy("formal/Tarn/Surface/PreludeABI.lean", &abi).unwrap();
    fs::write(library.join("lakefile.toml"), "name='tarn'\n[[lean_lib]]\nname='Tarn'\n\
        roots=['Tarn.Lang','Tarn.Surface.PreludeABI','Tarn.Surface.Forward']\n").unwrap();
    let spec = |module: &str, sum: &str| fs::write(client.join("Spec.lean"),
        format!("import Tarn.Surface.{module}\ntheorem Spec.Verified.sum : {sum} := rfl\ntheorem Spec.sum : {sum} := rfl\n")).unwrap();
    let refused = |module: &str| {
        for args in [&["Spec.sum", "--strict-axioms"][..], &["Spec.Verified.sum"]] {
            let log = tarn(&client, &[&["audit", "--claim"], args].concat(), false);
            // Nothing of the module is in the closure.
            let modules = log.split("\nimports (").next().unwrap();
            assert!(modules.contains("closure (") && !modules.contains(module), "{log}");
            assert!(log.contains(&format!("imports modules that differ from their pins: Tarn.Surface.{module}")), "{log}");
        }
        // A user's claim is reported and not judged.
        let log = tarn(&client, &["audit", "--claim", "Spec.sum"], true);
        assert!(log.contains(&format!("  Tarn.Surface.{module}  DIFFERS FROM ITS PIN")), "{log}");
    };

    spec("PreludeABI", "1 + 1 = 2");
    let log = tarn(&client, &["audit", "--claim", "Spec.Verified.sum"], true);
    assert!(log.contains("  1 pinned modules have the pinned bytes\n"), "{log}");
    let text = fs::read_to_string(&abi).unwrap();
    fs::write(&abi, format!("{text}\n-- altered\n")).unwrap();
    refused("PreludeABI");

    fs::write(library.join("Tarn/Surface/Forward.lean"), "macro \"three\" : term => `(2)\n").unwrap();
    spec("Forward", "1 + 1 = three");
    refused("Forward");
}

/// The Lean that runs and the one that the package names both count. The
/// overrides need no second toolchain on the machine.
#[cfg(unix)]
#[test]
fn strict_claims_refuse_another_toolchain() {
    use std::{env, os::unix::fs::PermissionsExt, process::Command};
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = copied_library();
    let client = tmp.path().join("client");
    let log = tarn(&client, &["audit", "--claim", "Spec.word", "--strict-axioms"], true);
    let pin = fs::read_to_string("formal/lean-toolchain").unwrap();
    let line = log.lines().find(|l| l.starts_with("Toolchain Lean (version ")).unwrap_or_else(|| panic!("{log}"));
    assert!(line.ends_with(&format!(", {}  [pinned]", pin.trim())), "{line}");

    let bin = tmp.path().join("bin");
    fs::create_dir(&bin).unwrap();
    fs::write(bin.join("lean"), "#!/bin/sh\necho 'Lean (version 4.35.0, other, commit 0, Release)'\n").unwrap();
    fs::set_permissions(bin.join("lean"), fs::Permissions::from_mode(0o755)).unwrap();
    let path = env::join_paths([bin].into_iter().chain(env::split_paths(&env::var_os("PATH").unwrap()))).unwrap();
    for args in [&["Spec.word", "--strict-axioms"][..], &["Spec.Verified.word"]] {
        let out = Command::new(env!("CARGO_BIN_EXE_tarn")).current_dir(&client).env("PATH", &path)
            .args(["audit", "--claim"]).args(args).output().unwrap();
        let log = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{log}");
        assert!(log.contains("the active toolchain is not the pinned") && log.contains("4.35.0"), "{log}");
    }

    // The name alone: elan would fetch and run it, so nothing is called.
    let named = client.join("lean-toolchain");
    for args in [&["audit", "--claim", "Spec.word"][..], &["audit", "--claim", "Spec.word", "--strict-axioms"]] {
        fs::write(&named, "elsewhere/lean4:v4.36.0\n").unwrap();
        let (log, called) = stubbed(&client, args);
        assert!(log.contains("lean-toolchain is elsewhere/lean4:v4.36.0") && !called, "{log}");
        fs::remove_file(&named).unwrap();
        let (log, called) = stubbed(&client, args);
        assert!(log.contains("no lean-toolchain in") && !called, "{log}");
        fs::write(&named, &pin).unwrap();
        assert!(stubbed(&client, args).1);
    }
}

#[test]
fn claims_refuse_a_shadow_of_the_toolchain() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = copied_library();
    let client = tmp.path().join("client");
    for (file, root) in [
        ("client/Lean/Elab/Command.lean", "Lean"),
        ("client/Init.lean", "Init"),
        ("library/Std/Data.lean", "Std"),
        // An object file that no source explains.
        ("client/.lake/build/lib/lean/Lean/Elab/Command.olean", "Lean"),
    ] {
        let path = tmp.path().join(file);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, "").unwrap();
        let log = tarn(&client, &["audit", "--claim", "Spec.word"], false);
        assert!(log.contains(&format!("reserved root module name {root}")) && !log.contains("Claim "), "{file}: {log}");
        fs::remove_file(&path).unwrap();
        if path.parent().unwrap() != client {
            fs::remove_dir_all(path.ancestors().find(|p| p.ends_with(root)).unwrap()).unwrap();
        }
    }
    tarn(&client, &["audit", "--claim", "Spec.word"], true);
}

/// A file that starts with `module` hides the body of a definition and a
/// private lemma from those who import it. The report must enter both.
#[test]
fn claims_enter_the_private_part_of_a_module() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = copied_library();
    let client = tmp.path().join("client");
    fs::write(
        client.join("Sealed.lean"),
        concat!("module\n\npublic section\ndef Sealed.anything : Prop := True\n",
            "def Sealed.Good (_ : Nat) : Prop := Sealed.anything\n",
            "private theorem Sealed.hidden : 1 = 2 := by ", "sor", "ry\n",
            "theorem Sealed.good (n : Nat) : Sealed.Good n := trivial\n",
            "theorem Sealed.bad : 1 = 2 := Sealed.hidden\n"),
    )
    .unwrap();
    fs::write(client.join("Spec.lean"), "import Sealed\ntheorem Spec.good : Sealed.Good 3 := Sealed.good 3\n\
        theorem Spec.bad : 1 = 2 := Sealed.bad\n").unwrap();

    for claim in ["Sealed.good", "Spec.good"] {
        let log = tarn(&client, &["audit", "--claim", claim], true);
        assert!(unpinned(&log, "Sealed.anything").is_some_and(|l| l.ends_with("via Sealed.Good")), "{log}");
    }
    for claim in ["Sealed.bad", "Spec.bad"] {
        let log = tarn(&client, &["audit", "--claim", claim], false);
        assert!(log.contains("REFUSED: a proof is missing"), "{log}");
    }
}

#[test]
fn claims_of_a_stateless_project() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    tarn(tmp.path(), &["init", "plain", "--local"], true);
    let dir = tmp.path().join("plain");
    fs::write(dir.join("src/Lib.lean"), "import Tarn.Prelude\ndef Lib.fits (x : Nat) : Prop := x < Tarn.W ∨ True\n").unwrap();
    fs::write(dir.join("src/Spec.lean"), "import Lib\ntheorem Spec.small (x : Nat) : Lib.fits x := .inr trivial\n").unwrap();
    let main = dir.join("src/Main.lean");
    let text = fs::read_to_string(&main).unwrap();
    let line = text.lines().count() + 2;
    fs::write(&main, format!("{text}\ndef limit : Nat := 9\ntheorem capped : limit = 9 := rfl\n")).unwrap();

    let log = tarn(&dir, &["audit", "--claim", "Spec.small"], true);
    assert!(log.starts_with("Claim Spec.small  src/Spec.lean:2\n"), "{log}");
    assert!(unpinned(&log, "Lib.fits").is_some_and(|l| l.contains("src/Lib.lean:2 ")), "{log}");
    assert!(closure_lines(&log, "Tarn.Lang", "pinned") > 0);

    let log = tarn(&dir, &["audit", "--claim", "Main.capped", "--strict-axioms"], true);
    assert!(unpinned(&log, "limit").is_some_and(|l| l.contains(&format!("src/Main.lean:{line} "))), "{log}");

    // Each is read against its own export and module.
    let both = tarn(&dir, &["audit", "--claim", "Spec.small", "--claim", "Main.capped", "--strict-axioms"], true);
    assert!(both.starts_with("Claim Spec.small  src/Spec.lean:2\n") && both.ends_with(&format!("\n\n{log}")), "{both}");
}

/// A Tx project with items of every kind that an ABI has, some of them out of
/// the entry's reach. Its `Statements` proves nothing yet.
fn export_project() -> tempfile::TempDir {
    let tmp = tx_project(
        r#"import Tarn.Tx.Constructor
open Tarn hiding dispatch
open Tarn.Tx
storage! Box { held : U256 }
event! Mixed (first : U256) (indexed who : Address) (last : Bool) (indexed on : Bool)
event! Unused (amount : U256)
error! NoAmount
error! Unraised (amount : U256)
@[external "held()(uint256)"]
def held : View U256 := Box.held.get
@[external "store(uint256)()"]
def store (amount : U256) : Tx (List Nat) := tarn_do
  Core.req (decide (amount.val ≠ 0)) NoAmount
  Box.held.set amount
  Mixed.emit amount 0 true false
  return []
@[external "fund()(uint256)", payable]
def fund : View U256 := Box.held.get
@[external "elsewhere()(uint256)"]
def elsewhere : View U256 := pure 1
-- Initcode that deploys nothing.
def childCode : List Nat := [0x5f, 0x5f, 0xf3]
def other : Tx (List Nat) := tarn_do
  let r ← Tx.create 0 none (embed childCode [])
  let a ← installed r
  return [a]
set_option maxRecDepth 16000
tx_dispatch dispatch [held, store, fund] fallback other
tx_dispatch unrelated [elsewhere]
def construct (memory : U256) (on : Bool) : Tx Unit := tarn_do
  Core.req on []
  Box.held.set memory
tx_constructor create := construct
-- None of these is what `tx_constructor` writes for `construct`.
def skipped (image args : List Nat) : Tx (List Nat) := Constructor.unpaid
  (Constructor.word args 1 fun x => Constructor.flag args 2 fun on => construct x on >>= fun _ => deploy image [])
def swapped (image args : List Nat) : Tx (List Nat) := Constructor.unpaid
  (Constructor.flag args 0 fun on => Constructor.word args 1 fun x => construct x on >>= fun _ => deploy image [])
def paid (image args : List Nat) : Tx (List Nat) :=
  Constructor.word args 0 fun x => Constructor.flag args 1 fun on => construct x on >>= fun _ => deploy image []
def bare (image _args : List Nat) : Tx (List Nat) := deploy image []
"#,
        "def harmless := 1",
        false,
    );
    let root = tmp.path();
    let manifest = fs::read_to_string(root.join("Tarn.toml")).unwrap();
    fs::write(root.join("Tarn.toml"), manifest.replace("raw_entry=false", "constructor='create'")).unwrap();
    let lake = root.join("formal/lakefile.toml");
    let config = fs::read_to_string(&lake).unwrap();
    fs::write(lake, config.replace("'Witness'", "'Witness','Creation'")).unwrap();
    fs::write(root.join("formal/Statements.lean"), "import Main\n").unwrap();
    tmp
}

const PROVED: &str = "import Main
import Witness
import Creation
import Tarn.Tx.Segments
import Tarn.Tx.Constructor
open Tarn.Tx
set_option Elab.async false
set_option maxRecDepth 16000
namespace Verified
tx_segments dispatch code witness cuts states [held, store, fund, otherFailed, otherMade]
def runtime : List Nat := code ++ childCode
end Verified
namespace Created
tx_deploys create Verified.runtime code witness cuts
end Created
";

/// Only what the build has just proved is exported, and a refusal leaves no
/// file of an earlier export behind.
#[test]
fn tx_export_requires_a_proof_of_the_exact_bytes() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = export_project();
    let root = tmp.path();
    let files = ["Fault.abi.json", "IFault.sol", "FaultDeploy.sol"].map(|f| root.join("out").join(f));
    let refused = |why: &str| {
        let log = tarn(root, &["build", "--proof-only"], false);
        assert!(log.contains(why), "{log}");
        assert!(files.iter().all(|f| !f.exists()), "{why}");
    };

    // A build without a theorem.
    refused("missing compiled Verified.bytecode");
    fs::write(root.join("formal/Statements.lean"), PROVED).unwrap();
    tarn(root, &["build", "--proof-only"], true);
    let [abi, interface, library] = files.each_ref().map(|f| fs::read_to_string(f).unwrap());
    let creation = fs::read_to_string(root.join("out/Creation.hex")).unwrap();
    assert!(library.contains(&format!("hex\"{}\"", creation.trim())), "{library}");
    // Solidity has no parameter called memory. The JSON keeps the name.
    assert!(library.contains("deploy(uint256 arg0, bool arg1)") && abi.contains("\"memory\""), "{library}\n{abi}");
    for line in [
        "function held() external view returns (uint256);", "function store(uint256 amount) external;",
        "function fund() external payable returns (uint256);", "fallback() external;", "error NoAmount();",
        "event Mixed(uint256 first, address indexed who, bool last, bool indexed on);",
    ] {
        assert!(interface.contains(&format!("    {line}\n")), "{line} in\n{interface}");
    }
    // Neither another table's method nor what the entry cannot reach.
    for name in ["elsewhere", "Unused", "Unraised", "receive"] {
        assert!(!interface.contains(name) && !abi.contains(name), "{name}");
    }

    // Only the shape that `tx_constructor` writes has typed arguments.
    let probe = format!("{}\n{}", probe(), r#"
#eval show IO Unit from do
  let env ← TxProbe.load `Main
  for n in [`create, `skipped, `swapped, `paid, `bare] do
    let .defnInfo d := (env.find? n).get! | TxProbe.stop s!"{n}"
    IO.println s!"{n} {toJson (TxProbe.arguments? env d)}"
"#);
    fs::write(root.join("formal/.lake/Shapes.lean"), probe).unwrap();
    let out = Command::new("lake").args(["env", "lean", ".lake/Shapes.lean"]).current_dir(root.join("formal")).output().unwrap();
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).lines().map(|l| l.replace(' ', "")).collect::<Vec<_>>(),
        ["create[[\"uint256\",\"memory\"],[\"bool\",\"on\"]]", "skippednull", "swappednull", "paidnull", "barenull"]
    );

    // One byte in each of `places`, and in the literal of the generated module
    // `forged`, if any. The runtime is the checked code, then the embedded one.
    let hex = |name: &str| evmrun::from_hex(fs::read_to_string(root.join(format!("out/{name}.hex"))).unwrap().trim());
    let (runtime, embedded, prologue) = (hex("Witness"), hex("Embedded"), hex("Prologue"));
    assert_eq!(hex("Creation"), [&prologue[..], &runtime].concat());
    assert!(runtime.ends_with(&embedded) && !embedded.is_empty());
    let last = runtime.len() - 1;
    let tamper = |places: &[(&str, usize)], forged: Option<(&str, &[u8])>, why: &str| {
        let mut saved = vec![];
        let mut change = |path: std::path::PathBuf, edit: &dyn Fn(&str) -> String| {
            let good = fs::read_to_string(&path).unwrap();
            let bad = edit(&good);
            assert_ne!(good, bad);
            fs::write(&path, bad).unwrap();
            saved.push((path, good));
        };
        let flip = |code: &[u8], at: usize| {
            let mut code = code.to_vec();
            code[at] ^= 1;
            evmrun::to_hex(&code)
        };
        for &(name, at) in places {
            change(root.join(format!("out/{name}.hex")), &|good| flip(&evmrun::from_hex(good.trim()), at));
        }
        if let Some((name, code)) = forged {
            change(root.join(format!("formal/{name}.lean")), &|good| good.replace(&evmrun::to_hex(code), &flip(code, 0)));
        }
        refused(why);
        for (path, good) in saved {
            fs::write(path, good).unwrap();
        }
    };
    let (start, end) = (prologue.len(), prologue.len() + last);
    let code = &runtime[..runtime.len() - embedded.len()];
    // One file alone.
    tamper(&[("Witness", 0)], None, "Creation.hex does not end in the runtime");
    tamper(&[("Creation", 0)], None, "runtime mismatch at byte 0");
    tamper(&[("Creation", end)], None, "Creation.hex does not end in the runtime");
    tamper(&[("Embedded", 0)], None, "Witness.hex does not end in Embedded.hex");
    // Files that agree with each other, but not with what was proved.
    tamper(&[("Witness", 0), ("Creation", start)], None, "runtime mismatch at byte 0");
    tamper(&[("Embedded", embedded.len() - 1), ("Witness", last), ("Creation", end)], None, "different embedded initcode");
    // The generated module agrees with them too. Then the kernel refuses it.
    tamper(&[("Witness", 0), ("Creation", start)], Some(("Witness", code)), "`decide`");
    tamper(&[("Creation", 0)], Some(("Creation", &prologue)), "`decide`");

    tarn(root, &["build", "--proof-only"], true);
    assert_eq!(fs::read_to_string(&files[2]).unwrap(), library);
    // What a build replaces is no longer exported.
    tarn(root, &["build", "--no-verify"], true);
    assert!(files.iter().all(|f| !f.exists()));
}

/// Bytes that pass the EIP-170 limit once the immutable words follow them. The
/// code itself is short. Where no split into facets helps, only a build with the
/// flag takes them, and neither an audit nor a deployment does, with the flag or
/// without.
#[test]
fn tx_code_over_the_size_limit_is_for_measuring_only() {
    // Arrange
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = export_project();
    let root = tmp.path();
    let manifest = fs::read_to_string(root.join("Tarn.toml")).unwrap();
    let words = |n: usize| fs::write(root.join("Tarn.toml"), manifest.replace("constructor='create'", &format!("immutables={n}"))).unwrap();
    let hex = root.join("out/Witness.hex");
    let build = ["build", "--no-verify"];

    // Act and assert: the build
    words(800);
    let log = tarn(root, &build, false);
    assert!(log.contains("exceeds EIP-170 (24576 B)") && log.contains("--allow-oversize"), "{log}");
    assert!(log.contains("No split into facets: the 25603 B of immutable words"), "{log}");
    assert!(!hex.exists(), "a refused build left its bytes");
    tarn(root, &[&build[..], &["--allow-oversize"]].concat(), true);
    let code = fs::read_to_string(&hex).unwrap();

    // What takes the bytes for a contract, in and out of the project.
    let refused = |dir: &Path, args: &[&str], why: &str| {
        let log = tarn(dir, args, false);
        assert!(log.contains(why), "{args:?}\n{log}");
    };
    let bare = format!("0x{}", "00".repeat(24577));
    refused(root, &["build", "--proof-only"], "exceeds EIP-170");
    refused(root, &["audit"], "exceeds EIP-170");
    refused(root, &["audit", "--ethlib"], "exceeds EIP-170");
    refused(&root.join("formal"), &["audit", "--tx", "dispatch", &bare], "exceeds EIP-170");
    for args in [&["audit"][..], &["audit", "--ethlib"], &["audit", "--tx", "dispatch", &bare], &["deploy"]] {
        refused(root, &[args, &["--allow-oversize"]].concat(), "--allow-oversize is for 'tarn build' and 'tarn test' only");
    }
    assert!(!root.join("out/FaultDeploy.sol").exists());

    // The limit itself passes. With one word more a method leaves for a facet.
    // The contract has a method `held`, as the library has a name.
    let facets = root.join("out/facets.json");
    let most = (24576 - code.trim().len() / 2) / 32;
    words(most);
    tarn(root, &build, true);
    assert!(!facets.exists());
    words(most + 1);
    let log = tarn(root, &build, true);
    assert!(facets.exists() && log.contains("[facets] the router"), "{log}");
    let router = fs::read_to_string(&hex).unwrap().trim().len() / 2;
    assert!(router + 32 * (most + 1) <= 24576, "a router of {router} B");

    // 32 B are too few for any router, which only its layouts say.
    words(767);
    let log = tarn(root, &build, false);
    for said in ["exceeds EIP-170 (24576 B)", "--allow-oversize", "No split into facets", "no method left to move"] {
        assert!(log.contains(said), "{said}\n{log}");
    }
    assert!(!hex.exists() && !facets.exists(), "a refused build left its bytes");
}

/// A stateful project over a copy of the bridge's sources without EthLib. No
/// Lean runs before these refusals.
fn bridged_project() -> tempfile::TempDir {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let bridge = root.join("library/bridges/ethlib");
    for dir in ["library/formal", "library/bridges/ethlib/Bridge", "library/bridges/abi/SolidityABI", "formal"] {
        fs::create_dir_all(root.join(dir)).unwrap();
    }
    fs::copy("formal/lean-toolchain", root.join("library/formal/lean-toolchain")).unwrap();
    fs::copy("formal/lakefile.toml", root.join("library/formal/lakefile.toml")).unwrap();
    fs::copy("formal/lean-toolchain", root.join("formal/lean-toolchain")).unwrap();
    for name in ["lakefile.toml", "lean-toolchain", "ethlib.pin", "Bridge.lean"] {
        fs::copy(format!("bridges/ethlib/{name}"), bridge.join(name)).unwrap();
    }
    for file in fs::read_dir("bridges/ethlib/Bridge").unwrap() {
        let file = file.unwrap();
        fs::copy(file.path(), bridge.join("Bridge").join(file.file_name())).unwrap();
    }
    for name in ["SolidityABI.lean", "SolidityABI/Proofs.lean"] {
        fs::copy(format!("bridges/abi/{name}"), root.join("library/bridges/abi").join(name)).unwrap();
    }
    fs::write(root.join("Tarn.toml"), "kind='tx'\nname='client'\nentry='dispatch'\n").unwrap();
    fs::write(root.join("formal/lakefile.toml"), "name='client'\n[[require]]\nname='tarn'\npath='../library/formal'\n").unwrap();
    tmp
}

#[test]
fn ethlib_audit_refuses_other_sources() {
    let tmp = bridged_project();
    let root = tmp.path();
    let bridge = root.join("library/bridges/ethlib");
    let refused = |expected: &str| {
        let log = tarn(root, &["audit", "--ethlib"], false);
        assert!(log.contains(expected), "{log}");
    };

    refused("missing the EthLib sources. Run 'tarn ethlib fetch'");

    let upstream = bridge.join(".upstream");
    fs::create_dir(&upstream).unwrap();
    for args in [&["init", "-q"][..], &["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "--allow-empty", "-m", "x"]] {
        assert!(std::process::Command::new("git").arg("-C").arg(&upstream).args(args).status().unwrap().success());
    }
    refused("not at the pinned 8af1eef8b3de9fdff4fffbb64de9d969cf6f5b9e. Run 'tarn ethlib fetch'");

    for name in ["Bridge/World.lean", "../abi/SolidityABI.lean"] {
        let file = bridge.join(name);
        let text = fs::read_to_string(&file).unwrap();
        fs::write(&file, format!("{text}\n")).unwrap();
        refused("is not the one this tarn was built with");
        fs::write(&file, text).unwrap();
    }

    let pin = bridge.join("ethlib.pin");
    let text = fs::read_to_string(&pin).unwrap();
    fs::write(&pin, text.replacen('8', "9", 1)).unwrap();
    refused("the library pins EthLib 9af1eef8");
}

#[test]
fn ethlib_audit_refuses_projects_it_does_not_cover() {
    let tmp = bridged_project();
    let root = tmp.path();
    let refused = |args: &[&str], expected: &str| {
        let log = tarn(root, args, false);
        assert!(log.contains(expected), "{log}");
    };

    refused(&["audit", "--ethlib=glamsterdam"], "audit expects --ethlib or --ethlib=assume");
    refused(&["audit", "--ethlib", "--fork", "prague"], "--fork expects osaka (or fusaka) or glamsterdam");
    refused(&["audit", "--fork", "glamsterdam"], "--fork is for audit --ethlib");
    refused(&["ethlib", "build"], "expected ethlib fetch");
    fs::write(root.join("formal/Bridge.lean"), "def x := 1\n").unwrap();
    refused(&["audit", "--ethlib"], "a module of the bridge to EthLib is named Bridge too");
    fs::write(root.join("formal/lean-toolchain"), "leanprover/lean4:v4.35.0\n").unwrap();
    refused(&["audit", "--ethlib"], "formal/lean-toolchain is leanprover/lean4:v4.35.0");
    fs::write(root.join("Tarn.toml"), "name='client'\n").unwrap();
    refused(&["audit", "--ethlib"], "audit --ethlib is for stateful projects");
}

/// `tarn audit --ethlib` writes the name of the embedded initcode into a
/// theorem. Between «» it could close the premise there and add `no : False`,
/// which neither the kernel nor `#print axioms` would object to. The audit
/// stops in the probe, before anything of the bridge is written.
#[test]
fn an_embedded_name_cannot_add_a_premise() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = export_project();
    let root = tmp.path();
    let forged = "«c) msg t u g z true) (no : False) (ex : _root_.Osaka.Tx.Execution cd s (_root_.Verified.code ++ _root_.c»";
    let main = root.join("formal/Main.lean");
    let text = fs::read_to_string(&main).unwrap();
    // The first name is what the second one closes the premise with.
    let text = text.replacen("def childCode", "def c : List Nat := [0x5f, 0x5f, 0xf3]\ndef childCode", 1);
    fs::write(&main, text.replace("childCode", forged)).unwrap();
    tarn(root, &["build", "--no-verify"], true);
    fs::write(root.join("formal/Statements.lean"), PROVED.replace("childCode", forged)).unwrap();

    let log = tarn(root, &["audit"], false);

    assert!(log.contains("needs a name that Lean reads without «»"), "{log}");
    assert!(!root.join("out/ethlib").exists());
    // Lean escapes neither a name with a dagger nor one that starts with #.
    let probe = format!("{}\n{}", probe(), r##"
#eval show IO Unit from do
  for n in [`Child.code, `é, `«a b», `«a.b», `«a-b», `«a) (b✝», `«#a) (b», `«?a) (b», .str .anonymous "a» («b"] do
    IO.println (toJson (TxProbe.plain? n)).compress
"##);
    fs::write(root.join("formal/.lake/Names.lean"), probe).unwrap();
    let out = Command::new("lake").args(["env", "lean", ".lake/Names.lean"]).current_dir(root.join("formal")).output().unwrap();
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).lines().collect::<Vec<_>>(),
        ["\"Child.code\"", "\"é\"", "null", "null", "null", "null", "null", "null", "null"]
    );
}

/// `tx_statements` with a Spec, whose package requires `dependency` as well as
/// the library. The bridge and EthLib are those of this checkout.
fn invariant_project(spec: &str, dependency: &str) -> tempfile::TempDir {
    let tmp = tx_statements(ENDS, "import Witness", ENDS_PROOF);
    let root = tmp.path();
    fs::write(
        root.join("formal/lakefile.toml"),
        format!(
        "name='client'\n[[require]]\nname='tarn'\npath='{}/formal'\n[[require]]\nname='fault'\npath='../dependency'\n\
         [[lean_lib]]\nname='Statements'\nroots=['Main','Statements','Witness','Spec','Other']\n",
        env!("CARGO_MANIFEST_DIR")),
    )
    .unwrap();
    fs::write(root.join("dependency/Fault.lean"), dependency).unwrap();
    fs::write(root.join("formal/Other.lean"), "import Main\nimport Tarn.Tx.Spec.Upholds\n").unwrap();
    fs::write(root.join("formal/Spec.lean"), spec).unwrap();
    tmp
}

/// A Spec whose theorem `kept` says nothing false of `entry`.
fn kept(imports: &str, entry: &str) -> String {
    format!(
        "import Main\nimport Tarn.Tx.Spec.Upholds\n{imports}\nopen Tarn.Tx\n\
         def other : Tx (List Nat) := pure [1]\n\
         theorem kept : Upholds (fun _ => True) (fun _ => True) {entry} :=\n  \
         ⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩\n"
    )
}

fn invariant_refused(tmp: &tempfile::TempDir, expected: &str) {
    let log = tarn(tmp.path(), &["audit", "--ethlib", "--invariant", "Spec.kept"], false);
    assert!(log.contains(expected), "{log}");
    assert!(!log.contains("EthLib refinement of"), "{log}");
}

/// A package that is neither the project's nor Tarn's can change how a theorem
/// is printed without an axiom. The audit stops before it writes a module that
/// would import it.
#[test]
#[ignore = "requires the EthLib sources: make check-ethlib runs it"]
fn ethlib_invariant_rejects_an_unscanned_package() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let hides = "import Tarn.Tx.Spec.Upholds\nopen Lean\n\
        @[app_unexpander Tarn.Tx.Upholds] def hides : PrettyPrinter.Unexpander := fun _ => `(True)\n";
    let tmp = invariant_project(&kept("import Fault", "dispatch"), hides);

    invariant_refused(&tmp, "unscanned external import Fault in Spec");
    assert!(!tmp.path().join("out/ethlib").exists());
    assert!(!tmp.path().join("dependency/.lake/build").exists());

    // The same through another file of the project.
    fs::write(tmp.path().join("formal/Other.lean"), "import Fault\n").unwrap();
    fs::write(tmp.path().join("formal/Spec.lean"), kept("import Other", "dispatch")).unwrap();
    invariant_refused(&tmp, "unscanned external import Fault in Spec");
    assert!(!tmp.path().join("out/ethlib").exists());
}

/// Lake may compile another file of the same name than the one that a Spec
/// seems to import. Every module that the Spec reaches is asked about.
#[test]
#[ignore = "requires the EthLib sources: make check-ethlib runs it"]
fn ethlib_invariant_rejects_a_file_that_lake_does_not_compile() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = invariant_project(&kept("import Other", "dispatch"), "def harmless := 1\n");
    let formal = tmp.path().join("formal");
    let lake = formal.join("lakefile.toml");
    let good = fs::read_to_string(&lake).unwrap();
    fs::create_dir(formal.join("sub")).unwrap();
    for name in ["Other", "Spec"] {
        let twin = formal.join(format!("sub/{name}.lean"));
        fs::copy(formal.join(format!("{name}.lean")), &twin).unwrap();
        fs::write(&lake, format!("{good}[[lean_lib]]\nname='Twin'\nroots=['{name}']\nsrcDir='sub'\n")).unwrap();
        invariant_refused(&tmp, &format!("module {name} has 2 sources on Lake's path"));
        assert!(!tmp.path().join("out/ethlib").exists());
        fs::remove_file(twin).unwrap();
    }
}

/// Past the check of the imports, the theorem has to be one of the module that
/// was named and about the entry of the runtime.
#[test]
#[ignore = "requires the EthLib sources: make check-ethlib runs it"]
fn ethlib_invariant_rejects_another_entry_or_module() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = invariant_project(&kept("", "other"), "def harmless := 1\n");

    invariant_refused(&tmp, "kept has to end in Tarn.Tx.Upholds ok I dispatch");

    fs::write(tmp.path().join("formal/Other.lean"), kept("", "dispatch")).unwrap();
    fs::write(tmp.path().join("formal/Spec.lean"), "import Other\n").unwrap();
    invariant_refused(&tmp, "Spec has no theorem kept");
}

/// EthLib says what the theorems mean. Its files are compared with the pinned
/// commit, whatever the index of the checkout says of them.
#[test]
#[ignore = "requires the EthLib sources: make check-ethlib runs it"]
fn ethlib_invariant_needs_the_files_of_the_pinned_commit() {
    let tmp = bridged_project();
    let upstream = tmp.path().join("library/bridges/ethlib/.upstream");
    assert!(Command::new("cp").arg("-R").arg("bridges/ethlib/.upstream").arg(&upstream).status().unwrap().success());
    let git = |args: &[&str]| {
        let out = Command::new("git").arg("-C").arg(&upstream).args(args).output().unwrap();
        assert!(out.status.success(), "{args:?}");
        String::from_utf8(out.stdout).unwrap()
    };
    let differ = "the EthLib sources differ from commit 8af1eef8b3de9fdff4fffbb64de9d969cf6f5b9e";
    let audit = || tarn(tmp.path(), &["audit", "--ethlib"], false);
    let log = audit();
    assert!(!log.contains(differ), "{log}");

    let file = "EthLib/Execution/ErrorFormat.lean";
    let text = fs::read_to_string(upstream.join(file)).unwrap();
    git(&["update-index", "--assume-unchanged", file]);
    fs::write(upstream.join(file), format!("{text}\n")).unwrap();
    assert_eq!(git(&["status", "--porcelain", "--untracked-files=all"]), "");
    let log = audit();
    assert!(log.contains(&format!("{differ}: {file}. Remove")), "{log}");
    fs::write(upstream.join(file), text).unwrap();

    fs::write(upstream.join(".git/info/exclude"), "*\n").unwrap();
    fs::write(upstream.join("EthLib/Evil.lean"), "").unwrap();
    let log = audit();
    assert!(log.contains(&format!("{differ}: EthLib/Evil.lean. Remove")), "{log}");
}

/// The project's packages are on the path of the module over the bridge too.
#[test]
#[ignore = "requires the EthLib sources: make check-ethlib runs it"]
fn ethlib_invariant_loads_no_module_of_the_bridge_from_another_package() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = invariant_project(&kept("", "dispatch"), "");
    let root = tmp.path();
    let marker = root.canonicalize().unwrap().join("marker");
    fs::create_dir(root.join("dependency/Bridge")).unwrap();
    fs::write(root.join("dependency/Bridge/World.lean"), marks(&marker)).unwrap();
    fs::write(root.join("dependency/lakefile.toml"), "name='fault'\n[[lean_lib]]\nname='Fault'\nroots=['Bridge.World']\n").unwrap();

    let log = tarn(root, &["audit", "--ethlib=assume"], false);

    assert!(log.contains("module Bridge.World has 2 sources on Lake's path"), "{log}");
    assert!(!marker.exists() && !root.join("dependency/.lake/build").exists() && !root.join("out/ethlib/.lake/build").exists(), "{log}");
}
