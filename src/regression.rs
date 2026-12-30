//! Compile from source into isolated directories. A checked-in .hex alone
//! cannot detect a compiler regression.
use ruint::aliases::U256;
use serde::Deserialize;
use std::{collections::BTreeMap, fs, path::Path, process::Command};

static LAKE: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[path = "project/costs.rs"]
mod costs;
#[path = "regression/budget.rs"]
mod budget;
#[path = "regression/gate.rs"]
mod gate;
use budget::{limit, Budget};

#[derive(Deserialize)]
struct Ratchet {
    projects: BTreeMap<String, Budget<BTreeMap<String, u64>>>,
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

/// What a command says that has to fail, in the default mode of trials.
fn fail(dir: &Path, args: &[&str], envs: &[(&str, &str)]) -> String {
    ends(dir, args, envs, false)
}

/// What a command says that has to pass or to fail. Of the variables that
/// set the mode of trials it sees those of `envs` alone.
fn ends(dir: &Path, args: &[&str], envs: &[(&str, &str)], well: bool) -> String {
    let result = Command::new(env!("CARGO_BIN_EXE_tarn"))
        .current_dir(dir)
        .args(args)
        .env_remove("TARN_STRICT_TRIALS")
        .env_remove("TARN_STRICT_CANDIDATES")
        .env_remove("TARN_VERIFY_IR")
        .env_remove("TARN_TRIAL_MEMORY_MB")
        .envs(envs.iter().copied())
        .output()
        .unwrap();
    let log = format!("{}{}", String::from_utf8_lossy(&result.stdout), String::from_utf8_lossy(&result.stderr));
    assert_eq!(result.status.success(), well, "{dir:?} {args:?}\n{log}");
    log
}

fn fixture(dir: &Path, name: &str) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let example = root.join(name);
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::copy(example.join("src/Main.lean"), dir.join("src/Main.lean")).unwrap();
    let mut config = fs::read_to_string(example.join("Tarn.toml"))
        .unwrap()
        .parse::<toml::Table>()
        .unwrap();
    // Profile all correctness inputs, including negative cases, even for
    // examples that use a separate workload for optimized builds.
    config.remove("profile");
    config["tarn_path"] = root.to_str().unwrap().into();
    fs::write(dir.join("Tarn.toml"), toml::to_string(&config).unwrap()).unwrap();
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
        budget::check(&name, &budget::load(&budget::base(dir)).unwrap(), expected);
        run(dir, &["test", "--profile"]);
        if name == "tests/fixtures/mixed-returns" {
            fs::create_dir(dir.join("test")).unwrap();
            for file in ["test/Mixed.t.sol", "foundry.toml"] {
                fs::copy(Path::new(&name).join(file), dir.join(file)).unwrap();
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
    fixture(dir, "tests/fixtures/typed-abi/pair");
    let path = dir.join("Tarn.toml");
    let mut text = fs::read_to_string(&path)
        .unwrap()
        .replace("selector = \"9280bddf\"", "fn = \"pair\"");
    text += "\n[[test]]\nname='bad selector'\nselector='ffffffff'\nrevert=''\n";
    fs::write(&path, &text).unwrap();
    let build = || run(dir, &["build", "--no-verify", "-j", "1"]);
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
    let report = run(dir, &["test", "--profile"]);
    assert_eq!(
        gas(&log, "Measured revm gas "),
        gas(&report, "two words · ") + gas(&report, "record · ")
    );
    text+="\n[[profile]]\nname='hot'\nfn='pair'\nargs=[3,7]\nweight=9\n\n[[profile]]\nname='cold'\ncall='totals'\nargs=[7,3]\nreturns=[10,21]\n";
    fs::write(&path, text).unwrap();
    let log = build();
    let report = run(dir, &["test", "--profile"]);
    assert_eq!(
        gas(&log, "Measured revm gas "),
        9 * gas(&report, "hot · ") + gas(&report, "cold · ")
    );
    assert_eq!(gas(&log, "Measured revm gas "), gas(&report, "Total gas "));
    assert!(run(dir, &["test"]).contains("3 passed"));
}

/// With one node for each calldata word, `weigh` costs 830 gas and `heapstress`
/// 3,404 over its two calls.
#[test]
fn an_array_leaves_the_calldata_of_the_rest_where_it_is() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    for (name, most) in [
        ("tests/fixtures/control-arrays/unrelated", &[("weigh", 816), ("pick", 715)][..]),
        ("tests/fixtures/control-arrays/heapstress", &[("Total gas", 2618)][..]),
    ] {
        // Arrange
        let tmp = tempfile::tempdir().unwrap();
        fixture(tmp.path(), name);

        // Act
        let log = run(tmp.path(), &["build", "-j", "1"]);
        let report = run(tmp.path(), &["test", "--profile"]);

        // Assert
        assert!(log.contains("tamper checks passed"), "{log}");
        for &(case, most) in most {
            let label = if case.starts_with("Total") { format!("{case} ") } else { format!("  {case} · ") };
            let gas: u64 = report.split_once(&label).unwrap().1.split_whitespace().next().unwrap().parse().unwrap();
            assert!(gas <= most, "{name} {case}: {gas} gas over {most}");
        }
    }
}

#[test]
fn computed_returns_and_shared_records() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    for name in [
        "tests/fixtures/control-arrays/flags",
        "tests/fixtures/control-arrays/branchless",
        "tests/fixtures/control-arrays/frames",
        "tests/fixtures/control-arrays/stress",
        "tests/fixtures/control-arrays/heapstress",
        "tests/fixtures/control-arrays/heap10",
        "tests/fixtures/control-arrays/live",
        "tests/fixtures/control-arrays/heaplive",
        "tests/fixtures/control-arrays/bundle",
        "tests/fixtures/control-arrays/multi",
        "tests/fixtures/control-arrays/consumer",
        "tests/fixtures/control-arrays/affine",
        "tests/fixtures/control-arrays",
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        fixture(dir, name);
        if name.ends_with("/affine") {
            run(dir, &["build", "--no-verify", "--verify-ir", "-j", "1"]);
            let facts = fs::read_to_string(dir.join(".tarn/out/affine.facts")).unwrap();
            assert!(facts.contains("shlBound:"), "{facts}");
        } else if name.ends_with("/bundle") {
            let log = run(dir, &["build", "--no-verify", "--verify-ir", "-j", "1"]);
            assert!(log.contains("Improved bundle") && log.contains("Main + 1 satellites"), "{log}");
            let edits = fs::read_to_string(dir.join(".tarn/out/check.rewrite")).unwrap();
            assert!(edits.lines().any(|l| l.starts_with("SITE ")));
        } else {
            run(dir, &["build", "--fast", "--verify-ir", "-j", "1"]);
        }
        let report = run(dir, &["test", "--profile"]);
        if name.ends_with("/multi") || name.ends_with("/consumer") {
            assert!(report.contains("1 STATICCALLs") && report.contains("combine.payload"), "{report}");
        } else if name.ends_with("/bundle") {
            assert!(report.contains("1 STATICCALLs"));
        } else if name.ends_with("live") {
            let entry = name.rsplit('/').next().unwrap();
            let plan = fs::read_to_string(dir.join(format!(".tarn/out/{entry}.plan"))).unwrap();
            for op in ["LEAVE ", "REVERT ", "FORK ", "JOIN "] {
                assert!(plan.contains(op), "{plan}");
            }
        } else if name.ends_with("/branchless") {
            let plan = fs::read_to_string(dir.join(".tarn/out/branchless.plan")).unwrap();
            assert!(plan.contains("LOOP ") && !plan.contains("FORK "), "{plan}");
            let manual = tempfile::tempdir().unwrap();
            fixture(manual.path(), name);
            let src = manual.path().join("src/Main.lean");
            let body = fs::read_to_string(&src).unwrap();
            let explicit = body.replace("if i < cd 32 then acc else 0", "choose (wlt i (cd 32)) acc 0");
            assert_ne!(body, explicit);
            fs::write(src, explicit).unwrap();
            run(manual.path(), &["build", "--fast", "--verify-ir", "-j", "1"]);
            let runtime = ".tarn/out/branchless.hex";
            assert_eq!(
                fs::read(dir.join(runtime)).unwrap(),
                fs::read(manual.path().join(runtime)).unwrap()
            );
        } else if name.ends_with("/flags") {
            let plan = fs::read_to_string(dir.join(".tarn/out/flags.plan")).unwrap();
            assert_eq!(plan.matches("FN ").count(), 1, "{plan}");
            assert_eq!(plan.matches("CALL ").count(), 2, "{plan}");
        } else if name.ends_with("frames") {
            let plan = fs::read_to_string(dir.join(".tarn/out/frames.plan")).unwrap();
            assert_eq!(plan.matches("FN ").count(), 1);
            assert_eq!(plan.matches("CALL ").count(), 2);
            assert_eq!(plan.split_once("FN ").unwrap().1.matches("REVERT ").count(), 2);
        } else if name.ends_with("stress") {
            let entry = name.rsplit('/').next().unwrap();
            let plan = fs::read_to_string(dir.join(format!(".tarn/out/{entry}.plan"))).unwrap();
            assert_eq!(plan.matches("FN ").count(), 2);
            assert_eq!(plan.matches("CALL ").count(), 4);
            assert!(plan.contains("FORK ") && plan.contains("JOIN "));
        } else if name == "tests/fixtures/control-arrays" {
            fs::create_dir(dir.join("test")).unwrap();
            for file in ["test/Tails.t.sol", "foundry.toml"] {
                fs::copy(Path::new(name).join(file), dir.join(file)).unwrap();
            }
            forge(dir);
        }
        let proof = run(dir, &["build", "--proof-only", "-j", "1"]);
        assert!(proof.contains("2 tamper checks passed"), "{proof}");
        let audit = run(dir, &["audit", "--test-reuse-lib", "-j", "1"]);
        assert!(
            audit.contains("test replay of project modules only"),
            "{audit}"
        );
        assert!(
            audit.contains("[propext, Quot.sound]") && audit.contains("kernel replay passed"),
            "{audit}"
        );
    }
}

/// The length of an array that a function returns reaches the functions that
/// read it, so their loops test no index.
#[test]
fn a_returned_array_is_read_without_a_test_of_its_index() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    // Arrange
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir, "tests/fixtures/returned-array");
    let words: [u64; 16] = std::array::from_fn(|i| 977 * i as u64 + 7);
    let row = |a: &[u64], b: &[u64], i: usize| (0..8).fold(0, |s, j| (s + a[j]) * b[(i + j) % 8] % 2130706433);
    let rows = |a: &[u64], b: &[u64]| (0..8).fold(0, |acc, i| acc ^ row(a, b, i));
    let (a, b) = words.split_at(8);
    let expected = U256::from(rows(a, b) ^ 3 * rows(b, a));

    // Act
    run(dir, &["build", "--strict-trials", "--fast", "-j", "1"]);
    let code = evmrun::from_hex(&fs::read_to_string(dir.join(".tarn/out/ReturnedArray.hex")).unwrap());
    let data: Vec<u8> = words.iter().flat_map(|&w| U256::from(w).to_be_bytes::<32>()).collect();
    let (out, trace) = evmrun::World::new(&code).profile(&data);
    run(dir, &["build", "--proof-only", "-j", "1"]);
    let audit = run(dir, &["audit", "--test-reuse-lib", "-j", "1"]);

    // Assert
    assert_eq!(out.error, None);
    assert_eq!(out.output, expected.to_be_bytes::<32>());
    assert_eq!(trace.ops["MLOAD"].1, 256);
    assert!(!trace.ops.contains_key("LT"), "{:?}", trace.ops);
    assert!(audit.contains("[propext, Quot.sound]") && audit.contains("kernel replay passed"), "{audit}");
}

/// An entry returns 40 bytes, one with an array two whole words, and one no
/// bytes. The first names its type by an alias.
#[test]
fn an_entry_returns_the_bytes_that_its_type_says() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let word = |x: u64| U256::from(x).to_be_bytes::<32>();
    let call = |code: &[u8], words: &[u64]| evmrun::World::new(code).call(&words.iter().flat_map(|&w| word(w)).collect::<Vec<_>>());
    let build = |name: &str, file: &str| {
        let tmp = tempfile::tempdir().unwrap();
        fixture(tmp.path(), name);
        run(tmp.path(), &["build", "--strict-trials", "--fast", "-j", "1"]);
        let path = tmp.path().join(format!(".tarn/out/{file}.hex"));
        let code = evmrun::from_hex(fs::read_to_string(&path).unwrap().trim());
        (tmp, path, code)
    };

    // Arrange
    let (words, _, whole) = build("tests/fixtures/raw-return/array", "RawArray");
    let (empty, _, nothing) = build("tests/fixtures/raw-return/empty", "RawEmpty");
    let (bytes, path, part) = build("tests/fixtures/raw-return", "RawReturn");
    let dir = bytes.path();

    // Act
    let sum = call(&part, &[3, 2130706432, 5, 6]);
    let none = call(&part, &[0]);
    let many = call(&part, &[65]);
    let pair = call(&whole, &[1, 0, 0, 0, 0, 0, 0, 2]);
    let (passed, refused) = (call(&nothing, &[64]), call(&nothing, &[65]));
    run(words.path(), &["build", "--proof-only", "-j", "1"]);
    run(empty.path(), &["build", "--proof-only", "-j", "1"]);
    run(dir, &["build", "--proof-only", "-j", "1"]);
    let audit = run(dir, &["audit", "--test-reuse-lib", "-j", "1"]);
    // The same code with a RETURN of 39 bytes.
    let honest = fs::read_to_string(&path).unwrap();
    assert!(honest.trim().ends_with("60285ff3"), "{honest}");
    fs::write(&path, honest.replace("60285ff3", "60275ff3")).unwrap();
    let shorter = fail(dir, &["build", "--proof-only", "-j", "1"], &[]);
    // And with a plan that says 39 too: the proof is of another statement.
    let plan = path.with_extension("plan");
    let steps = fs::read_to_string(&plan).unwrap();
    let agreed: String = steps.lines().map(|l| if l.starts_with("END_RAW ") { l.replacen(" 40 ", " 39 ", 1) } else { l.into() } + "\n").collect();
    assert_ne!(steps, agreed);
    fs::write(&plan, agreed).unwrap();
    let proof = fail(dir, &["build", "--proof-only", "-j", "1"], &[]);
    let audited = fail(dir, &["audit", "--test-reuse-lib", "-j", "1"], &[]);

    // Assert
    assert_eq!((sum.error, sum.output), (None, [&word(10)[..], &3u64.to_be_bytes()].concat()));
    assert_eq!((none.error, none.output), (None, vec![0; 40]));
    assert!(many.error.is_some() && many.output == [7]);
    assert_eq!((passed.error, passed.output), (None, vec![]));
    assert!(refused.error.is_some() && refused.output == [7]);
    // x is 2, 6, .., 2 * 3^6 and then one more, y the XOR of them all.
    let xs: Vec<u64> = (0..8).scan(0, |x, i| { *x = 3 * *x + [2, 0, 0, 0, 0, 0, 0, 1][i]; Some(*x) }).collect();
    assert_eq!((pair.error, pair.output), (None, [word(xs[7]), word(xs.iter().fold(0, |y, x| y ^ x))].concat()));
    assert!(audit.contains("[propext, Quot.sound]") && audit.contains("kernel replay passed"), "{audit}");
    assert!(shorter.contains("invalid dynamic return descriptor or instructions"), "{shorter}");
    for log in [proof, audited] {
        assert!(log.contains("Type mismatch") && log.contains("RawReturn.result 39") && log.contains("RawReturn.result 40"), "{log}");
    }
    for (from, to, said) in [
        ("RawReturn 40", "RawReturn 65", "RawReturn 65 takes 3 words, not 2"),
        ("def total", "@[external \"total()(uint256,uint256)\"]\ndef total", "a record at the ABI boundary needs Word fields"),
    ] {
        let source = fs::read_to_string("tests/fixtures/raw-return/src/Main.lean").unwrap();
        assert!(source.contains(from));
        fs::write(dir.join("src/Main.lean"), source.replace(from, to)).unwrap();
        let log = fail(dir, &["build", "--fast", "-j", "1"], &[]);
        assert!(log.contains(said), "{log}");
    }
}

/// A body with 32 calls in a row, a bound value before them. The link of such
/// a chain once took twice the work for each call and passed 4 GB at 25 of them.
#[test]
fn a_long_chain_of_calls_is_linked() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    // Arrange
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir, "tests/fixtures/call-chain");
    let words: [u64; 9] = std::array::from_fn(|i| 977 * i as u64 + 7);
    let (a, y) = (&words[..8], words[8]);
    let expected = (1..=32).fold(y, |x, n| {
        let k = 2 * n + 1;
        if n % 2 == 1 {
            a.iter().fold(x, |acc, w| (w + acc) * k % 2130706433)
        } else {
            a.iter().fold(k, |acc, w| (w ^ acc) * x % 2130706433) + 1
        }
    });

    // Act
    run(dir, &["build", "--strict-trials", "--fast", "-j", "1"]);
    let code = evmrun::from_hex(&fs::read_to_string(dir.join(".tarn/out/CallChain.hex")).unwrap());
    let data: Vec<u8> = words.iter().flat_map(|&w| U256::from(w).to_be_bytes::<32>()).collect();
    let (out, _) = evmrun::World::new(&code).profile(&data);
    run(dir, &["build", "--proof-only", "-j", "1"]);
    let audit = run(dir, &["audit", "--test-reuse-lib", "-j", "1"]);

    // Assert
    assert_eq!(out.error, None);
    assert_eq!(out.output, U256::from(expected).to_be_bytes::<32>());
    assert!(audit.contains("[propext, Quot.sound]") && audit.contains("kernel replay passed"), "{audit}");
}

/// `tarn.unroll` takes the turns of a loop whose count the call gives four at a
/// time. A longer run costs less, a run of a turn or two more.
#[test]
fn a_loop_with_a_count_of_the_call_is_unrolled_on_request() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    // Arrange
    let tmp = tempfile::tempdir().unwrap();
    let (grouped, plain) = (tmp.path().join("grouped"), tmp.path().join("plain"));
    for dir in [&grouped, &plain] {
        fs::create_dir(dir).unwrap();
        fixture(dir, "tests/fixtures/unrolled-loop");
    }
    let option = "set_option tarn.unroll 4\n";
    let write = |dir: &Path, from: &str, to: &str| {
        let file = dir.join("src/Main.lean");
        let source = fs::read_to_string(&file).unwrap();
        assert!(source.contains(from), "{source}");
        fs::write(file, source.replace(from, to)).unwrap();
    };
    write(&plain, option, "");
    let call = |signature: &str, words: &[u64]| {
        let mut data = evmrun::keccak(signature.as_bytes())[..4].to_vec();
        data.extend(words.iter().flat_map(|&w| U256::from(w).to_be_bytes::<32>()));
        data
    };
    let power = |n: u64| {
        let expected = (0..n).fold(1, |acc, _| acc * 3 % 1_000_003);
        (call("power(uint256,uint256,uint256)", &[3, n, 1_000_003]), expected)
    };
    let capped = |n: u64| {
        let xs: Vec<u64> = (0..n).map(|i| 977 * i % 1000).collect();
        let data = [&[64, 500, n][..], &xs].concat();
        (call("capped(uint256[],uint256)", &data), xs.iter().map(|&x| x.min(500)).sum())
    };

    // Act
    let build = |dir: &Path| {
        run(dir, &["build", "--strict-trials", "--fast", "-j", "1"]);
        evmrun::from_hex(&fs::read_to_string(dir.join(".tarn/out/UnrolledLoop.hex")).unwrap())
    };
    let codes = [build(&grouped), build(&plain)];
    let gas = |(data, expected): (Vec<u8>, u64)| {
        codes.each_ref().map(|code| {
            let (out, _) = evmrun::World::new(code).profile(&data);
            assert_eq!(out.error, None);
            assert_eq!(out.output, U256::from(expected).to_be_bytes::<32>());
            out.gas
        })
    };
    run(&grouped, &["build", "--proof-only", "-j", "1"]);
    let audit = run(&grouped, &["audit", "--test-reuse-lib", "-j", "1"]);

    // Assert
    for n in 0..=17 {
        let costs = [gas(power(n)), gas(capped(n))];
        for [grouped, plain] in costs {
            assert!(n < 8 || grouped < plain, "{n} turns: {grouped} and {plain} gas");
            assert!(n > 2 || grouped > plain, "{n} turns: {grouped} and {plain} gas");
        }
    }
    for [grouped, plain] in [gas(power(128)), gas(capped(128))] {
        assert!(grouped * 100 < plain * 85, "{grouped} and {plain} gas");
    }
    assert!(audit.contains("[propext, Quot.sound]") && audit.contains("kernel replay passed"), "{audit}");

    // A contract without such a loop does not build as if it had one.
    write(&plain, "open Tarn.Surface\n", &format!("open Tarn.Surface\n{option}"));
    write(&plain, "[0:n.val]", "[0:9]");
    write(&plain, "        total := total + cap\n", "        break\n");
    let refusal = fail(&plain, &["build", "--no-verify", "-j", "1"], &[]);
    assert!(refusal.contains("tarn.unroll finds no loop to take 4 turns at a time"), "{refusal}");
}

/// `aliased` and `chosen` once read an array from memory that a write to
/// another had reached, and `unread` once reduced a word no function reads.
#[test]
fn arrays_that_may_share_memory_and_an_unread_word() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    for (name, proved) in [("aliased", true), ("chosen", false), ("unread", true)] {
        // Arrange
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        fixture(dir, &format!("tests/fixtures/control-arrays/{name}"));

        // Act
        let log = run(dir, &["build", "--no-verify", "--verify-ir", "-j", "1"]);
        let tests = run(dir, &["test", "--fuzz", "200"]);

        // Assert
        assert!(log.contains("0 internal errors"), "{log}");
        assert!(!tests.contains("failed"), "{tests}");
        let runtime = fs::read_to_string(dir.join(format!(".tarn/out/{name}.hex"))).unwrap();
        assert!(!runtime.contains("30644e72e131a029"), "{runtime}");
        if proved {
            let proof = run(dir, &["build", "--proof-only", "-j", "1"]);
            assert!(proof.contains("2 tamper checks passed"), "{proof}");
        } else {
            // `GenArr` does not prove the loop that `chosen` is read as, so
            // revm alone holds it to its source. Once this verifies, move it
            // to the proved ones.
            let refusal = fail(dir, &["build", "--proof-only", "-j", "1"], &[]);
            let place = "src/Main.lean:7:4 in contract.entry (loop that the reader made in `def chosen";
            assert!(refusal.contains("GenArr") && refusal.contains(place), "{refusal}");
            assert!(refusal.contains("the checker refuses the instruction SUB"), "{refusal}");
        }
    }
}

/// Of the arrays of one length in the arms of a turn, `GenArr` once gave a region
/// to one of another arm, and once left that of an arm open past its join.
#[test]
fn arrays_of_one_length_in_the_arms_of_a_turn() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    // Arrange
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir, "tests/fixtures/control-arrays/arms");

    // Act
    let log = ends(dir, &["build", "-j", "1"], &[], true);
    let tests = run(dir, &["test", "--fuzz", "200"]);

    // Assert: the cheapest layout has the proof.
    assert!(!log.contains("No proof of this layout") && log.contains("2 tamper checks passed"), "{log}");
    assert!(!tests.contains("failed"), "{tests}");
    // The state of the join is held with one region less, and is the same state.
    let proof = fs::read_to_string(dir.join(".tarn/Artifact.lean")).unwrap();
    let mut closed = proof.lines().filter_map(|line| line.split_once(": WordCopy.retire ")?.1.split_once(" = true")).map(|(claim, _)| claim.split(' ').collect::<Vec<_>>());
    assert!(closed.any(|c| c[2] == c[3]), "{proof}");
}

/// `GenArr` refuses the cheapest layout of `handed` and proves the next one.
/// If it proves both one day, this needs another source.
#[test]
fn a_build_takes_the_cheapest_layout_that_has_a_proof() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    // Arrange
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir, "tests/fixtures/control-arrays/handed");
    let read = |ext: &str| fs::read_to_string(dir.join(format!(".tarn/out/handed.{ext}")));
    let refused = "in contract.entry: the checker refuses the instruction MLOAD";
    let run = |dir: &Path, args: &[&str]| ends(dir, args, &[], true);
    let strictly = [("TARN_STRICT_CANDIDATES", "1")];

    // Act
    run(dir, &["build", "--no-verify", "-j", "1"]);
    let cheapest = read("hex").unwrap();
    let marked = read("unverified").is_ok();
    let alone = fail(dir, &["build", "--proof-only", "-j", "1"], &[]);
    let kept = read("hex").unwrap();
    ends(dir, &["build", "--no-verify", "-j", "1"], &strictly, true);
    let strict = fail(dir, &["build", "-j", "1"], &strictly);
    let after_strict = read("hex").is_ok();
    let build = run(dir, &["build", "-j", "1"]);
    let proved = read("hex").unwrap();
    let unmarked = read("unverified").is_err();
    let again = run(dir, &["build", "-j", "1"]);
    let proof = run(dir, &["build", "--proof-only", "-j", "1"]);
    let audit = run(dir, &["audit", "--test-reuse-lib", "-j", "1"]);
    let last = read("hex").unwrap();
    run(dir, &["test", "--fuzz", "200"]);

    // Assert
    assert!(marked && alone.contains(refused) && kept == cheapest, "{alone}");
    // The search is not run again, and its export is what other frames need.
    assert!(strict.contains("search reused") && strict.contains(refused) && !strict.contains("Trying the next layout") && !after_strict, "{strict}");
    assert!(build.contains("Trying the next layout") && unmarked && proved != cheapest, "{build}");
    assert!(build.contains("Not the cheapest layout · 770 → 922 gas, 233 → 263 B"), "{build}");
    assert!(build.contains(" · 1 unexpected proof refusals\n") && build.contains(" 0 internal errors"), "{build}");
    assert!(again.contains("cache hit") && !again.contains("Trying the next layout"), "{again}");
    assert!(proof.contains("2 tamper checks passed") && audit.contains("kernel replay passed"), "{proof}{audit}");
    assert_eq!(last, proved);
}

/// A limit that is known: of two arrays of one length in one turn, `GenArr` refuses
/// the two cheapest layouts. The build takes the next and says what that costs.
/// With a proof of a cheaper one this test fails, and its figures are to change.
#[test]
fn two_arrays_of_one_length_in_a_turn_take_the_third_layout() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    // Arrange
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir, "tests/fixtures/control-arrays/pair");

    // Act
    let log = ends(dir, &["build", "-j", "1"], &[], true);
    let tests = run(dir, &["test", "--fuzz", "200"]);

    // Assert
    let refused = "GenArr/runF · src/Main.lean:8:4 in pair.entry: the checker refuses the instruction ADD";
    assert_eq!(log.matches("Trying the next layout").count(), 2, "{log}");
    assert_eq!(log.matches(refused).count(), 2, "{log}");
    assert!(log.contains(" 0 internal errors · 2 unexpected proof refusals\n"), "{log}");
    assert!(log.contains("Not the cheapest layout · 476 → 1076 gas, 169 → 196 B"), "{log}");
    assert!(log.contains("2 tamper checks passed") && !tests.contains("failed"), "{log}{tests}");
}

/// A guard lands before an array whose first word stays on the stack. The mark of
/// that read is for a later JUMPDEST than the guard's, in Main of a bundle too.
#[test]
fn a_guard_before_an_array_is_not_taken_for_its_read() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    // Arrange
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir, "tests/fixtures/control-arrays/guarded");

    // Act
    let log = ends(dir, &["build", "-j", "1"], &[], true);
    let costs = budget::load(&dir.join(".tarn/out/guarded")).unwrap();

    // Assert: the cheapest bundle, with a proof of its own.
    assert!(!log.contains("No proof of this layout") && log.contains("2 tamper checks passed"), "{log}");
    assert!(log.contains("Selected bundle · 7156 gas"), "{log}");
    let [plan] = &costs.plans[..] else { panic!("{costs:?}") };
    assert_eq!((plan.proof, costs.taken), (costs::Proof::Checked, 0));
    // A call with another answer than the manifest declares is `Unmeasured`.
    let ran = |name: &str| &plan.cases[name].ran;
    assert!(matches!(ran("test/small"), costs::Ran::Returned(_)) && matches!(ran("test/largest"), costs::Ran::Returned(_)), "{plan:?}");
    assert!(matches!(ran("test/guard"), costs::Ran::Reverted(_)), "{plan:?}");
}

/// What the last build of `entry` took.
fn form(dir: &Path, entry: &str) -> serde_json::Value {
    let record = fs::read(dir.join(format!(".tarn/out/{entry}.export.json"))).unwrap();
    let record: serde_json::Value = serde_json::from_slice(&record).unwrap();
    record["plan"]["form"].clone()
}

/// Reading a source with its frames expanded may take more memory than a trial
/// may have. That loses the trial alone, in one contract and in a bundle, and
/// for that build alone.
#[test]
fn an_expansion_over_its_memory_leaves_the_frames_as_they_are() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    for (project, entry) in [("control-arrays/heapstress", "heapstress"), ("split-pgo", "splitLoop")] {
        // Arrange
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        fixture(dir, &format!("tests/fixtures/{project}"));

        // Act: no `lean` runs in a megabyte.
        let args = ["build", "--no-verify", "--strict-trials", "-j", "1"];
        let little = [("TARN_FAULT", "trial-memory 1")];
        let log = ends(dir, &args, &little, true);
        let tests = ends(dir, &["test"], &little, true);
        let without = form(dir, entry);
        let again = ends(dir, &args, &[], true);

        // Assert
        assert!(log.contains("(expected) · frames/memory · a process takes over 1 MB"), "{log}");
        assert!(log.contains(" 0 internal errors") && !log.contains("not finished"), "{log}");
        assert_eq!(without, "plain", "{log}");
        assert!(!tests.contains("failed"), "{tests}");
        assert!(log.contains("Search not complete"), "{log}");
        assert!(!again.contains("frames/memory") && !again.contains("Search not complete"), "{again}");
        assert_ne!(form(dir, entry), "plain", "{again}");
    }
}

/// The same limit as a user sets it. A build that lost no trial has the answer
/// for every limit, so a lower one afterwards takes it.
#[test]
fn a_higher_trial_memory_finds_what_a_lower_one_lost() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    // Arrange
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir, "tests/fixtures/control-arrays/heapstress");
    let variable = |most| [("TARN_TRIAL_MEMORY_MB", most)];
    let build = |more: &[&str], envs: &[(&str, &str)]| {
        let args = [&["build", "--no-verify", "--strict-trials", "-j", "1"], more].concat();
        let log = ends(dir, &args, envs, true);
        (form(dir, "heapstress"), log)
    };
    let hex = || fs::read(dir.join(".tarn/out/heapstress.hex")).unwrap();

    // Act: the option comes before the variable.
    let wrong = fail(dir, &["build", "--no-verify"], &variable("0"));
    let (low, low_log) = build(&[], &variable("1"));
    let (lower, lower_log) = build(&["--trial-memory", "1"], &variable("3500"));
    let (high, high_log) = build(&["--trial-memory", "3500"], &variable("1"));
    let best = hex();
    let (kept, kept_log) = build(&["--trial-memory", "1"], &[]);

    // Assert
    assert!(wrong.contains("TARN_TRIAL_MEMORY_MB expects a positive number of megabytes"), "{wrong}");
    for (form, log) in [(low, low_log), (lower, lower_log)] {
        assert!(form == "plain" && log.contains("a process takes over 1 MB") && log.contains("--trial-memory"), "{log}");
    }
    assert!(high != "plain" && !high_log.contains("frames/memory"), "{high_log}");
    assert!(kept == high && hex() == best && kept_log.contains("cache hit"), "{kept_log}");
    let tests = run(dir, &["test"]);
    assert!(!tests.contains("failed"), "{tests}");
}

/// One trial of many finds a bug of the compiler. The others would build.
#[test]
fn a_broken_layout_ends_a_default_build() {
    for (name, rule) in [("aliased", "memory"), ("unread", "residue")] {
        // Arrange
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        fixture(dir, &format!("tests/fixtures/control-arrays/{name}"));

        // Act
        let fault = format!("{rule} --pin");
        let log = fail(dir, &["build", "--no-verify", "-j", "1"], &[("TARN_FAULT", &fault)]);

        // Assert
        assert!(log.contains(&format!("invalid layout, a bug of the compiler: {rule}: TARN_FAULT")), "{log}");
        assert!(log.contains("internal error") && log.contains(".tarn/failed"), "{log}");
        assert!(!log.contains("Skipping trial") && !log.contains("Built "), "{log}");
        assert!(!dir.join(format!(".tarn/out/{name}.hex")).exists());
    }
}

#[test]
fn entry_edit_reuses_satellite_proofs() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir, "tests/fixtures/control-arrays/bundle");
    // The two mutations deliberately change the result. Keep the pricing
    // input but allow the result to vary as the entry changes.
    let path = dir.join("Tarn.toml");
    let mut config = fs::read_to_string(&path)
        .unwrap()
        .parse::<toml::Table>()
        .unwrap();
    let mut profile = config.remove("test").unwrap();
    profile[0].as_table_mut().unwrap().remove("returns");
    config.insert("profile".into(), profile);
    config.insert("proof_split_segments".into(), 1.into());
    fs::write(path, toml::to_string(&config).unwrap()).unwrap();
    let main = dir.join("src/Main.lean");
    let original = fs::read_to_string(&main).unwrap();
    let verify = |body: &str| {
        fs::write(&main, body).unwrap();
        run(dir, &["build", "--fast", "-j", "1"]);
        let log = run(dir, &["build", "--proof-only", "-j", "1"]);
        assert!(log.contains("2 tamper checks passed"), "{log}");
        let object = |name: &str| {
            let file = dir.join(format!(".tarn/.lake/build/lib/lean/{name}.olean"));
            (
                file.metadata().unwrap().modified().unwrap(),
                fs::read(file).unwrap(),
            )
        };
        let manifest = fs::read_to_string(dir.join(".tarn/Artifact.modules")).unwrap();
        let satellites = manifest
            .lines()
            .filter(|s| s.starts_with("ArtifactSat"))
            .map(object)
            .collect::<Vec<_>>();
        assert!(!satellites.is_empty());
        (satellites, object("Artifact"), object("Statements"))
    };
    let (sat, entry, claim) = verify(&original);
    let changed = original.replace("y * 3", "y * 7");
    let (same, updated, new_claim) = verify(&changed);
    assert!(sat == same, "unrelated edit rebuilt satellite proofs");
    // A continuation can elaborate to identical bytes under changed imports.
    assert_ne!(entry.0, updated.0, "entry was not rebuilt");
    assert!(claim.1 != new_claim.1, "runtime literal did not change");
    let (rebuilt, _, _) = verify(&changed.replace("x + 3", "x + 7"));
    assert_ne!(same.last().unwrap().0, rebuilt.last().unwrap().0);
    assert!(same.iter().zip(rebuilt).any(|(a, b)| a.1 != b.1));
}

// The code below a branch takes the array it writes, and no table with it.
// `tarn check` accepts the program either way: only the layout refuses it.
#[test]
fn table_of_numerals_is_read_below_a_branch() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir, "tests/fixtures/control-arrays/numerals");
    let log = run(dir, &["build", "--no-verify", "--strict-trials", "--verify-ir", "-j", "1"]);
    assert!(log.contains("0 internal errors"), "{log}");
    assert!(run(dir, &["test"]).contains("3 passed"));
    run(dir, &["build", "--proof-only", "-j", "1"]);
}

/// With `dst`, `claim` and `digest` handed over beside the state that they start,
/// the call costs 5,202 gas. The same branch as a loop of one turn costs 4,999.
#[test]
fn a_branch_does_not_take_a_word_twice() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    // Arrange
    let tmp = tempfile::tempdir().unwrap();
    fixture(tmp.path(), "tests/fixtures/control-arrays/carried");

    // Act
    let log = run(tmp.path(), &["build", "-j", "1"]);
    let report = run(tmp.path(), &["test", "--profile"]);

    // Assert
    assert!(log.contains("tamper checks passed"), "{log}");
    let gas: u64 = report.split_once("five turns · ").unwrap().1.split_whitespace().next().unwrap().parse().unwrap();
    assert!(gas <= 5013, "{gas} gas");
}

#[test]
fn shared_word_selections_keep_masks_local() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fixture(dir, "tests/fixtures/shared-selection");
    let log = run(dir, &["build", "--strict-trials", "--fast", "-j", "1"]);
    assert!(log.contains("0 internal errors"), "{log}");
    run(dir, &["build", "--proof-only", "-j", "1"]);
    // A branch-only layout would miss the original failure entirely.
    let selections: usize = fs::read_dir(dir.join(".tarn"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|p| p.file_name().unwrap().to_string_lossy().starts_with("Artifact")
            && p.extension().is_some_and(|ext| ext == "lean"))
        .map(|p| fs::read_to_string(p).unwrap().matches("Select.run μ").count())
        .sum();
    assert!(selections >= 4, "only {selections} word selections checked");
}

#[test]
fn checked_multiply_does_not_leak_into_sibling_selector() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let panel = |name: &str| {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        fixture(dir, &format!("tests/fixtures/guarded-arith/{name}"));
        run(dir, &["build", "--fast", "--verify-ir", "-j", "1"]);
        let code = evmrun::from_hex(&fs::read_to_string(dir.join(".tarn/out/benchmath.hex")).unwrap());
        let world = evmrun::World::new(&code);
        let mut root = evmrun::from_hex("56464884");
        root.extend([0; 32]);
        let (out, trace) = world.profile(&root);
        assert_eq!(out.error, None);
        assert_eq!(out.output, [0; 32]);
        assert!(out.gas < 200, "{name} root cost {}", out.gas);
        assert!(trace.ops["JUMPI"].1 <= 3);
        for op in ["MUL", "DIV", "CLZ"] {
            assert!(!trace.ops.contains_key(op), "{name} ran {op}");
        }
        root[35] = 4;
        let (square, trace) = world.profile(&root);
        assert_eq!(square.error, None);
        assert_eq!(square.output, U256::from(2).to_be_bytes::<32>());
        assert_eq!(trace.ops["CLZ"].1, 1);
        assert!(!trace.ops.contains_key("MUL"));
        assert!(square.gas < 465, "{name} square cost {}", square.gas);
        let mut swap = evmrun::from_hex("e3e463af");
        for x in [1, 1000, 2000] {
            swap.extend(U256::from(x).to_be_bytes::<32>());
        }
        let quote = world.call(&swap);
        assert_eq!(quote.error, None);
        assert_eq!(quote.output, U256::ONE.to_be_bytes::<32>());
        assert!(quote.gas < 613, "{name} swap cost {}", quote.gas);
        (out.gas, code.len())
    };
    let (a, guarded) = panel("guarded");
    let (b, control) = panel("control");
    assert!(a.abs_diff(b) <= 20, "root costs {a} and {b}");
    assert!(guarded < 680 && control < 500, "sizes {guarded} and {control}");
}

/// A source with `n` frames and an array, a case that its profile leaves out
/// and, with `cap`, one that needs a satellite.
fn chain(dir: &Path, n: u64, cap: bool) {
    let mut source = "import Tarn.Prelude\nopen Tarn Tarn.Prelude\n".to_owned();
    let mut calls = String::new();
    let apply = |i: u64, x: U256| (x.wrapping_add(U256::from(i))).wrapping_mul(x.wrapping_add(U256::from(i + n))).wrapping_add(U256::from(i));
    let mut y = U256::from(5);
    for i in 0..4 {
        y = y.wrapping_mul(U256::from(3)).wrapping_add(U256::from(i));
    }
    for i in 1..=n {
        source += &format!("@[internal] def f{i} (x : Word) : Word := (x + {i}) * (x + {}) + {i}\n", i + n);
        calls += &format!("  y := f{i} y\n");
        y = apply(i, y);
    }
    source += "def walk (cd : Call) : May (List Word) := kernel_do\n  let mut a := zeros 2\n  a[0] := cd 0\n  \
        let mut y := a[0]!\n  for i in [0:4] do\n    y := y * 3 + i\n";
    source += &(calls + "  return [y]\n");
    let limits = if cap { "max_proof_weight = 400\nmax_contracts = 2\n" } else { "" };
    let manifest = format!(
        "name = \"walk\"\nentry = \"walk\"\ntarn_path = \"{}\"\n[build]\n{limits}[[profile]]\nname = \"hot\"\nargs = [2]\nweight = 9\n\
         [[test]]\nname = \"outside\"\nargs = [5]\nreturns = [\"{y}\"]\n", env!("CARGO_MANIFEST_DIR"));
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(dir.join("src/Main.lean"), source).unwrap();
    fs::write(dir.join("Tarn.toml"), manifest).unwrap();
}

/// With 33 frames the search of a set starts as a bundle and ends there, with
/// 32 it goes through every layout first. Both record what a case outside of
/// the profile costs, and the gate reads it.
#[test]
fn the_costs_of_every_case_on_both_sides_of_the_frame_limit() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    let build = |n: u64, cap: bool| {
        // Arrange
        let tmp = tempfile::tempdir().unwrap();
        chain(tmp.path(), n, cap);
        // Act: a fast build does not try to expand each of the frames.
        let log = ends(tmp.path(), &["build", "--fast", "-j", "1"], &[("TARN_BUILD_TRACE", "1")], true);
        (log, budget::load(&tmp.path().join(".tarn/out/walk")).unwrap())
    };
    let runs = [build(32, true), build(33, true), build(33, false)];

    // Assert
    for ((log, plans), (searched, satellites)) in runs.iter().zip([(true, 1), (false, 1), (true, 0)]) {
        let costs = &plans.plans[plans.taken];
        assert_eq!(log.contains("Export · "), searched, "{log}");
        assert_eq!((costs.satellites.len(), plans.uncalled.len()), (satellites, 0), "{log}");
        let weights: Vec<_> = costs.cases.iter().map(|(id, call)| (id.as_str(), call.weight)).collect();
        assert_eq!(weights, [("profile/hot", 9), ("test/outside", 0)]);
        assert!(costs.cases.values().all(|call| matches!(call.ran, costs::Ran::Returned(gas) if gas > 0)), "{costs:?}");
        assert!(costs.deploy.unwrap() > 200 * (costs.bytes + costs.satellites.iter().sum::<usize>()) as u64);
    }
    // One contract in place of two is dearer nowhere, two are on each path.
    let [_, (_, two), (_, one)] = runs.map(|(log, mut plans)| (log, plans.plans.swap_remove(plans.taken)));
    assert_eq!(gate::against(&one, &two), ["its bytes have no proof"]);
    let why = gate::against(&two, &one);
    assert_eq!(why.len(), 3, "{why:?}");
    assert!(why[1].starts_with("profile/hot: ") && why[2].starts_with("test/outside: ") && why[2].contains(" gas (+"), "{why:?}");
}

/// Where a manifest leaves the frames open, a second set is tried after the
/// first has its proof. `twice` drops its helper and wins with a proof. `pick`
/// would keep one and costs its case more, so no proof is asked. That of `walk`
/// is cheaper and its proof is refused: a default build has the first set again,
/// and a strict one ends.
#[test]
fn another_set_of_frames_wins_with_a_proof_or_is_lost_alone() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    for (name, proof, why) in [
        ("twice", costs::Proof::Checked, None),
        ("pick", costs::Proof::Untried, Some("profile/pick: ")),
        // A generator that has this proof makes `walk` a second `twice`.
        ("walk", costs::Proof::Refused, Some("Gen/followTree")),
    ] {
        let strict = &["build", "--strict-trials", "-j", "1"][..];
        let args = if name == "walk" { &["build", "-j", "1"][..] } else { strict };
        // Arrange: as it is, since `fixture` changes what a project leaves open.
        let tmp = tempfile::tempdir().unwrap();
        let from = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/frame-sets").join(name);
        fs::create_dir_all(tmp.path().join("src")).unwrap();
        fs::copy(from.join("src/Main.lean"), tmp.path().join("src/Main.lean")).unwrap();
        let manifest = fs::read_to_string(from.join("Tarn.toml")).unwrap().replace("../../../..", env!("CARGO_MANIFEST_DIR"));
        fs::write(tmp.path().join("Tarn.toml"), &manifest).unwrap();
        let out = tmp.path().join(".tarn/out").join(name);

        // Act: a set that costs more is no error of a strict build either.
        let first = ends(tmp.path(), args, &[], true);
        let plans = budget::load(&out).unwrap();
        let bytes = fs::read(out.with_extension("hex")).unwrap();
        let again = ends(tmp.path(), args, &[], true);

        // Assert
        assert_eq!(first.contains("Took other frames"), why.is_none(), "{first}");
        assert_eq!(plans.taken > 0, why.is_none(), "{plans:?}");
        assert_eq!(plans.plans[plans.taken].proof, costs::Proof::Checked);
        assert_eq!(plans.plans.last().unwrap().proof, proof, "{plans:?}");
        assert_eq!(plans.discarded.len(), why.iter().count());
        for (lost, why) in plans.discarded.iter().zip(why) {
            assert!(lost.why.contains(why), "{}", lost.why);
        }
        if why.is_none() {
            assert_eq!(gate::against(&plans.plans[plans.taken], &plans.plans[0]), [""; 0]);
        }
        assert!(again.contains("(cache hit") && !again.contains("ther frames"), "{again}");
        assert_eq!(fs::read(out.with_extension("hex")).unwrap(), bytes);

        // A proof that the generator should have ends a strict build, whatever
        // the default one has kept, and leaves nothing to deploy.
        if proof == costs::Proof::Refused {
            let ended = ends(tmp.path(), strict, &[], false);
            assert!(ended.contains("Trying other frames") && ended.contains("a turn reverts on a path"), "{ended}");
            assert!(!out.with_extension("hex").exists());
        }
    }
}

/// The other set may be lost to its memory as well, in a strict build too.
/// The next build tries it again and takes it with a proof.
#[test]
fn another_set_of_frames_over_its_memory_is_tried_again() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    // Arrange: as it is, since `fixture` changes what a project leaves open.
    let tmp = tempfile::tempdir().unwrap();
    let from = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/frame-sets/twice");
    fs::create_dir_all(tmp.path().join("src")).unwrap();
    fs::copy(from.join("src/Main.lean"), tmp.path().join("src/Main.lean")).unwrap();
    let manifest = fs::read_to_string(from.join("Tarn.toml")).unwrap().replace("../../../..", env!("CARGO_MANIFEST_DIR"));
    fs::write(tmp.path().join("Tarn.toml"), manifest).unwrap();
    let args = ["build", "--strict-trials", "-j", "1"];

    // Act
    let low = ends(tmp.path(), &args, &[("TARN_STRICT_CANDIDATES", "1"), ("TARN_TRIAL_MEMORY_MB", "1")], true);
    let lost = budget::load(&tmp.path().join(".tarn/out/twice")).unwrap();
    let high = ends(tmp.path(), &args, &[], true);
    let won = budget::load(&tmp.path().join(".tarn/out/twice")).unwrap();

    // Assert
    assert!(low.contains("Skipping other frames (expected) · frames/memory") && low.contains("Other frames have no answer yet"), "{low}");
    assert!(lost.taken == 0 && lost.discarded.iter().any(|set| set.why.contains("a process takes over 1 MB")), "{lost:?}");
    assert!(high.contains("Took other frames") && !high.contains("frames/memory"), "{high}");
    assert!(won.taken > 0 && won.plans[won.taken].proof == costs::Proof::Checked, "{won:?}");
}

/// A frame that no case runs looks free, so the other set could make a method
/// that no case calls dearer and no one would see it.
#[test]
fn a_method_without_a_case_keeps_the_frames_asked_for() {
    let _guard = LAKE.lock().unwrap_or_else(|e| e.into_inner());
    // Arrange: `twice`, which takes the other set, with one more method.
    let tmp = tempfile::tempdir().unwrap();
    let from = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/frame-sets/twice");
    fs::create_dir_all(tmp.path().join("src")).unwrap();
    let source = fs::read_to_string(from.join("src/Main.lean")).unwrap();
    let rare = "\n@[external] def rare (seed limit : U256) : Pure U256 := tarn_do\n  return ← step seed 5 limit\n";
    fs::write(tmp.path().join("src/Main.lean"), source + rare).unwrap();
    let manifest = fs::read_to_string(from.join("Tarn.toml")).unwrap().replace("../../../..", env!("CARGO_MANIFEST_DIR"));
    let out = tmp.path().join(".tarn/out/twice");
    let build = |cases: &str| {
        fs::write(tmp.path().join("Tarn.toml"), format!("{manifest}{cases}")).unwrap();
        let log = ends(tmp.path(), &["build", "--strict-trials", "-j", "1"], &[], true);
        (log, budget::load(&out).unwrap())
    };

    // Act
    let (unseen, first) = build("");
    let (seen, second) = build("\n[[profile]]\nname = \"rare\"\nfn = \"rare\"\nargs = [3, 1000]\n");

    // Assert
    assert_eq!((first.uncalled, first.taken, first.plans.len()), (vec!["rare".to_owned()], 0, 1));
    assert!(unseen.contains("Other frames not tried · no case calls rare"), "{unseen}");
    assert!(second.uncalled.is_empty() && seen.contains("Trying other frames"), "{seen}");
}

/// The gate by hand, for a change that takes a setting away: the directories
/// of two builds with their proofs, `TARN_BEFORE=<dir> TARN_AFTER=<dir>`.
#[test]
#[ignore = "compares two builds that TARN_BEFORE and TARN_AFTER name"]
fn one_build_may_stand_for_another() {
    let [before, after] = ["TARN_BEFORE", "TARN_AFTER"].map(|name| {
        let dir = std::env::var(name).unwrap_or_else(|_| panic!("{name} names no project"));
        budget::load(&budget::base(Path::new(&dir))).unwrap()
    });
    for (label, plans) in [("before", &before), ("after", &after)] {
        let costs = &plans.plans[plans.taken];
        println!("{label} · {} B · satellites {:?} · ROM {:?} · deployment gas {:?}", costs.bytes, costs.satellites, costs.rom, costs.deploy);
        println!("  no case calls {:?}", plans.uncalled);
    }
    let why = gate::against(&after.plans[after.taken], &before.plans[before.taken]);
    assert!(why.is_empty(), "{}", why.join("\n"));
}
