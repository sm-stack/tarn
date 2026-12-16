use super::*;
use chain::Chain;
use shake::{ExtendableOutput, Shake256, Update, XofReader};

fn sample() -> Result<Vec<u8>> {
    Ok(hex(&read(".adder/kat0.hex")?)[1028..1101].to_vec())
}

fn check_gas(name: &str, data: &[u8], gas: u64) -> Result {
    let exec = chain::execution(data, gas);
    if name != "SHAKE probe deployment" {
        let expected = read(format!(".adder/{name}.gas"))?.trim().parse::<u64>()?;
        assert_eq!(exec, expected, "revm vs Anvil for {name}");
    }
    println!(
        "{name} bytes {} execution {exec} calldata {} tx {gas}",
        data.len(),
        chain::calldata_cost(data)
    );
    Ok(())
}

fn deploy(chain: &Chain, init: &[u8], name: &str) -> Result<String> {
    let receipt = chain.create2(init)?;
    check_gas(name, &[&[0; 32][..], init].concat(), receipt.gas)?;
    Ok(receipt.address)
}

fn probe(chain: &Chain, up: &Path) -> Result {
    let mut sources = json!({"Measure.sol":{"content":read("Measure.sol")?}});
    for name in [
        "ZKNOX_shake.sol",
        "ZKNOX_HashToPoint.sol",
        "ZKNOX_falcon_utils.sol",
    ] {
        sources[name] = json!({"content":read(up.join("src").join(name))?});
    }
    let input = json!({"language":"Solidity","sources":sources,"settings":{"viaIR":true,
        "optimizer":{"enabled":true,"runs":500},"evmVersion":"osaka",
        "outputSelection":{"*":{"*":["evm.bytecode.object"]}}}});
    let solc = env::var_os("SOLC").unwrap_or_else(|| "solc".into());
    let out = pipe(Command::new(solc).arg("--standard-json"), &input)?;
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let result: Value = serde_json::from_slice(&out.stdout)?;
    let init = result["contracts"]["Measure.sol"]["Measure"]["evm"]["bytecode"]["object"]
        .as_str()
        .ok_or_else(|| result["errors"].to_string())?;
    let addr = deploy(chain, &hex(init), "SHAKE probe deployment")?;
    let perm = chain.call(&addr, &[])?.ok_or("permutation reverted")?;
    assert_eq!(
        U256::from_be_slice(&perm[32..64]),
        U256::from(0xf1258f7940e1dde7u64)
    );
    println!(
        "Upstream f1600(0) delta {}",
        U256::from_be_slice(&perm[..32])
    );
    let bytes = sample()?;
    let response = chain.call(&addr, &bytes)?.ok_or("hash to point reverted")?;
    let mut stream = Shake256::default().chain(bytes).finalize_xof();
    let mut expected = [word(64), word(512)].concat();
    let mut offset = 0usize;
    while expected.len() < 514 * 32 {
        let mut buf = [0; 2];
        stream.read(&mut buf);
        offset += 2;
        let x = u16::from_be_bytes(buf);
        if x < 61445 {
            expected.extend(word((x % 12289).into()));
        }
    }
    assert!(response[32..] == expected, "SHAKE256 output mismatch");
    println!(
        "Upstream SHAKE256 HashToPoint KAT 0 delta {} squeezed blocks {}",
        U256::from_be_slice(&response[..32]),
        offset.div_ceil(136)
    );
    Ok(())
}

pub fn measure(up: Option<&Path>) -> Result {
    assert!(fs::read("fixtures/kat16.bin")? == hex(&read(".adder/kat16.hex")?));
    let chain = Chain::new(None)?;
    let addr = deploy(
        &chain,
        &hex(&read(".adder/out/falcon512.creation.hex")?),
        "CREATE2",
    )?;
    println!("Verifier {addr}");
    let mut code = chain.code(&addr)?;
    assert!(code == hex(&read(".adder/out/falcon512.hex")?));
    fs::write(".adder/deployed.hex", to_hex(&code))?;
    fs::write(".adder/short.hex", to_hex(&code[..code.len() - 1]))?;
    *code.last_mut().unwrap() ^= 1;
    fs::write(".adder/flip.hex", to_hex(&code))?;
    for name in ["kat0", "kat16", "norm34034726", "norm34034727"] {
        let data = hex(&read(format!(".adder/{name}.hex"))?);
        assert_eq!(
            chain.call(&addr, &data)?,
            Some(word(usize::from(name != "norm34034727")).to_vec())
        );
        check_gas(name, &data, chain.send(Some(&addr), &data, false)?.gas)?;
    }
    if let Some(path) = up {
        probe(&chain, path)?;
    }
    Ok(())
}
