//! Compile from source into isolated directories. A checked-in .hex alone
//! cannot detect a compiler regression.
use ruint::aliases::U256;
use serde::Deserialize;
use std::{collections::BTreeMap, fs, path::Path, process::Command};

static LAKE: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[path = "regression/budget.rs"]
mod budget;
use budget::{limit, Budget};

#[derive(Deserialize)]
struct Ratchet {
    projects: BTreeMap<String, Budget<BTreeMap<String, u64>>>,
    kernels: BTreeMap<String, Budget<u64>>,
}

fn run(dir: &Path, args: &[&str]) -> String {
    let result = Command::new(env!("CARGO_BIN_EXE_adder"))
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

fn fixture(dir: &Path, name: &str) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let example = root.join("examples").join(name);
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::copy(example.join("src/Main.lean"), dir.join("src/Main.lean")).unwrap();
    let mut config = fs::read_to_string(example.join("Adder.toml"))
        .unwrap()
        .parse::<toml::Table>()
        .unwrap();
    // Profile all correctness inputs, including negative cases, even for
    // examples that use a separate workload for optimized builds.
    config.remove("bench");
    config["adder_path"] = root.to_str().unwrap().into();
    fs::write(dir.join("Adder.toml"), toml::to_string(&config).unwrap()).unwrap();
}

fn forge(dir: &Path) {
    let out = Command::new("forge")
        .current_dir(dir)
        .args(["test", "--root", "."])
        .output()
        .unwrap();
    let log = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success() && log.contains("[PASS]"),
        "{log}\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    println!("{log}");
}

#[test]
fn gas_ratchet_and_foundry() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let baseline: Ratchet = serde_json::from_str(include_str!("regression/gas.json")).unwrap();
    for (name, expected) in baseline.projects {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        fixture(dir, &name);
        run(dir, &["build", "--fast", "--verify-ir", "-j", "1"]);
        let profile = run(dir, &["profile"]);
        budget::check(&name, &profile, expected);
        if name == "highlevel/f6" {
            fs::create_dir(dir.join("test")).unwrap();
            for file in ["test/Mixed.t.sol", "foundry.toml"] {
                fs::copy(
                    Path::new("examples/highlevel/f6").join(file),
                    dir.join(file),
                )
                .unwrap();
            }
            forge(dir);
        }
    }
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
        limit(
            &name,
            "runtime bytes",
            code.len() as u64,
            expected.bytes as u64,
        );
        let data: Vec<_> = (1..=4)
            .flat_map(|x| U256::from(x).to_be_bytes::<32>())
            .collect();
        let out = evmrun::World::new(&code).call(&data);
        assert!(out.error.is_none(), "{name}: {:?}", out.error);
        limit(&name, "execution gas", out.gas, expected.gas);
    }
}

#[test]
fn pgo_selection() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir, "highlevel/f5/pair");
    let path = dir.join("Adder.toml");
    let mut text = fs::read_to_string(&path)
        .unwrap()
        .replace("selector = \"9280bddf\"", "fn = \"pair\"");
    text += "\n[[test]]\nname='bad selector'\nselector='ffffffff'\nrevert=''\n";
    fs::write(&path, &text).unwrap();
    let build = || run(dir, &["build", "-j", "1"]);
    let gas = |log: &str, label: &str| {
        log.split_once(label)
            .unwrap()
            .1
            .split_whitespace()
            .next()
            .unwrap()
            .parse::<u64>()
            .unwrap()
    };
    let log = build();
    let report = run(dir, &["profile"]);
    assert_eq!(
        gas(&log, "Measured revm gas "),
        gas(&report, "two words · ") + gas(&report, "record · ")
    );
    text+="\n[[bench]]\nname='hot'\nfn='pair'\nargs=[3,7]\nweight=9\n\n[[bench]]\nname='cold'\ncall='totals'\nargs=[7,3]\nreturns=[10,21]\n";
    fs::write(&path, text).unwrap();
    let log = build();
    let report = run(dir, &["profile"]);
    assert_eq!(
        gas(&log, "Measured revm gas "),
        9 * gas(&report, "hot · ") + gas(&report, "cold · ")
    );
    assert_eq!(gas(&log, "Measured revm gas "), gas(&report, "Total gas "));
    assert!(run(dir, &["test"]).contains("3 passed"));
}
