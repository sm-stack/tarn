use super::*;

fn normalized(source: &str) -> Vec<&str> {
    source
        .lines()
        .flat_map(|l| l.split("//").next().unwrap().split_whitespace())
        .collect()
}

fn constant<'a>(source: &'a str, name: &str) -> &'a str {
    let marker = format!("constant {name} = ");
    let (_, rest) = source.split_once(&marker).expect("missing VK constant");
    let (value, rest) = rest.split_once(';').unwrap();
    assert!(value.bytes().all(|b| b.is_ascii_digit()) && !rest.contains(&marker));
    value
}

pub fn mainnet() -> Result {
    let dir = Path::new(".tarn/reference");
    let git = read(dir.join("contracts/ZkLighterVerifier.sol"))?;
    assert_eq!(
        sha(git.as_bytes()),
        "fb39792a0deb4087c405b90ce831c3b798f12957b90cd22c30ee1a6f04873c8a"
    );
    let deployed = load(dir.join("sourcify.json"))?;
    let eth = string(&deployed["sources"]["contracts/ZkLighterVerifier.sol"]["content"]);
    assert_eq!(
        sha(eth.as_bytes()),
        "cf25de48f02b1849ed3b7bbfa677d2264d6f1fe16986ccdc1b77b8c92d92e749"
    );
    let mut reference = git.clone();
    let mut lean = read("src/Constants.lean")?;
    for q in ["QL", "QK"] {
        for limb in ["X_lo", "X_hi", "Y_lo", "Y_hi"] {
            let key = format!("VK_{q}_COM_{limb}");
            let (from, to) = (constant(&git, &key), constant(eth, &key));
            assert_eq!(lean.matches(from).count(), 1, "{key}");
            lean = lean.replacen(from, to, 1);
            reference = reference.replacen(from, to, 1);
        }
    }
    assert!(
        normalized(&reference) == normalized(eth),
        "unexpected Solidity changes"
    );
    fs::write(dir.join("contracts/Mainnet.sol"), eth)?;
    let project = Path::new(".tarn/mainnet");
    fs::create_dir_all(project.join("src"))?;
    for file in ["src/Main.lean", "src/Calls.lean", "src/Statements.lean", "src/lean-toolchain"] {
        fs::copy(file, project.join(file))?;
    }
    fs::write(project.join("src/Constants.lean"), lean)?;
    copy_tree(Path::new("fixtures"), &project.join("fixtures"))?;
    let package = read("src/lakefile.toml")?.replace("../../../formal", "../../../../../formal");
    fs::write(project.join("src/lakefile.toml"), package)?;
    let config = read("Tarn.toml")?.replace("returns = [0] # GitHub key", "returns = [1] # Ethereum key");
    Ok(fs::write(project.join("Tarn.toml"), config)?)
}

fn calls(trace: &str) -> Vec<(&str, Vec<u8>)> {
    trace
        .split("PRECOMPILES::")
        .skip(1)
        .filter_map(|call| {
            let (name, rest) = call.split_once('(')?;
            if !matches!(name, "bls12G1Msm" | "bls12PairingCheck" | "sha256") {
                return None;
            }
            let (args, _) = rest.split_once(')')?;
            Some((name, hex(&args.replace(", 0x", ""))))
        })
        .collect()
}

pub fn traces() -> Result {
    for batch in [293213, 293211] {
        let trace = output(Command::new("forge").args([
            "test",
            "--color",
            "never",
            "-vvvv",
            "--match-test",
            &format!("^testBatch{batch}"),
        ]))?;
        let calls = calls(&trace);
        assert_eq!(
            calls.len(),
            56,
            "expected fourteen traced calls per verifier"
        );
        for pair in calls.chunks_exact(28) {
            let (reference, tarn) = pair.split_at(14);
            assert_eq!(
                reference.iter().map(|(_, b)| b.len()).collect::<Vec<_>>(),
                [1189, 36, 229, 324, 175, 45, 45, 1760, 965, 1120, 448, 800, 320, 768]
            );
            assert!(reference == tarn, "precompile input mismatch for {batch}");
        }
        println!("Matched both keys for batch {batch}");
    }
    Ok(())
}

#[test]
fn trace_preserves_order_and_full_inputs() {
    assert_eq!(calls("PRECOMPILES::sha256(0x12, 0x34)\nPRECOMPILES::modexp(0x44)\nPRECOMPILES::bls12G1Msm(0xaa)"),
        [("sha256",vec![0x12,0x34]),("bls12G1Msm",vec![0xaa])]);
}
