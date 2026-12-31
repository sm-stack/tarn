//! Compile from source into isolated directories. A checked-in .hex alone
//! cannot detect a compiler regression.
use ruint::aliases::U256;
use serde::Deserialize;
use std::{collections::BTreeMap, fs, path::Path, process::Command};

static LAKE: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[path = "project/fixture.rs"]
mod fixture;
#[path = "regression/budget.rs"]
mod budget;
use budget::{limit, Budget};

#[derive(Deserialize)]
struct Ordered {
    mix: Budget<u64>,
    projects: BTreeMap<String, Budget<BTreeMap<String, u64>>>,
}

#[derive(Deserialize)]
struct Ratchet {
    ordered: Ordered,
    kernels: BTreeMap<String, Budget<u64>>,
}

fn run(dir: &Path, args: &[&str]) -> String {
    let result = Command::new(env!("CARGO_BIN_EXE_tarn"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(result.status.success(), "{dir:?} {args:?}\n{log}");
    log
}

#[test]
fn gas_ratchet() {
    let baseline: Ratchet = serde_json::from_str(include_str!("regression/gas.json")).unwrap();
    for (name, expected) in baseline.kernels {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        fs::copy(
            format!("src/regression/{name}.graph"),
            dir.join("input.graph"),
        )
        .unwrap();
        run(
            dir,
            &[
                "lean",
                "input.graph",
                ".",
                &name,
                "--verify-ir",
                "--beam",
                "2",
                "--moves",
                "3",
                "--again",
                "0",
            ],
        );
        let code = evmrun::from_hex(&fs::read_to_string(dir.join(format!("{name}.hex"))).unwrap());
        // The old mix layout folded the repeated matrix into a loop.
        // Keep the previous pair of limits alongside the ordered layout.
        let bytes = code.len();
        let data: Vec<_> = (1..=4)
            .flat_map(|x| U256::from(x).to_be_bytes::<32>())
            .collect();
        let out = evmrun::World::new(&code).call(&data);
        assert!(out.error.is_none(), "{name}: {:?}", out.error);
        if name == "mix" && bytes > expected.bytes {
            let ordered = &baseline.ordered.mix;
            limit(&name, "ordered runtime bytes", bytes as u64, ordered.bytes as u64);
            limit(&name, "ordered execution gas", out.gas, ordered.gas);
        } else {
            limit(&name, "runtime bytes", bytes as u64, expected.bytes as u64);
            limit(&name, "execution gas", out.gas, expected.gas);
        }
    }
}

// Build the same packages the examples use. Only the relative library path
// changes in the temporary directory. Check every manifest case, including
// malformed ABI tails, and keep the Forge and strict claim checks for Mixed.
#[test]
fn ordered_projects() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let baseline: Ratchet = serde_json::from_str(include_str!("regression/gas.json")).unwrap();
    for (path, budget) in baseline.ordered.projects {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let from = Path::new(&path);
        let config = fs::read_to_string(from.join("Tarn.toml")).unwrap();
        let manifest = config.parse::<toml::Table>().unwrap();
        fixture::package(dir, manifest["name"].as_str().unwrap(), manifest["entry"].as_str().unwrap(),
            &fs::read_to_string(from.join("src/Main.lean")).unwrap());
        fs::copy(from.join("src/Statements.lean"),dir.join("src/Statements.lean")).unwrap();
        fs::write(dir.join("Tarn.toml"), config).unwrap();
        let mixed = path == "tests/fixtures/mixed-returns";
        if mixed {
            fs::create_dir(dir.join("test")).unwrap();
            for file in ["test/Mixed.t.sol", "foundry.toml"] {
                fs::copy(from.join(file), dir.join(file)).unwrap();
            }
        }
        let log = run(dir, &["test"]);
        let code = evmrun::from_hex(&fs::read_to_string(dir.join("out/Witness.hex")).unwrap());
        limit(&path, "runtime bytes", code.len() as u64, budget.bytes as u64);
        let cases = manifest["test"].as_array().unwrap();
        assert_eq!(cases.len(), budget.gas.len(), "{path}");
        for case in cases {
            let name = case["name"].as_str().unwrap();
            let label = format!("{name}: passed (");
            let actual = log.lines().find_map(|line| line.trim().strip_prefix(&label)?.strip_suffix(" gas)"))
                .unwrap_or_else(|| panic!("missing case {name} in {log}"));
            limit(&format!("{path} {name}"), "execution gas", actual.parse().unwrap(), budget.gas[name]);
        }
        if mixed {
            assert!(log.contains("[PASS] testStaticRoutes()") && log.contains("[PASS] testDynamicRoutes()"), "{log}");
            run(dir, &["audit", "--claim", "Statements.Verified.bytecode", "--strict-axioms"]);
        }
    }
}
