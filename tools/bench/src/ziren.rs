use super::*;
use chain::{calldata_cost, execution, Chain, Receipt};
use std::collections::BTreeMap;

fn category(op: &str) -> &'static str {
    match op {
        "SHA3" | "KECCAK256" => "Hash",
        "CALL" | "CALLCODE" | "STATICCALL" | "DELEGATECALL" => "Calls",
        "MLOAD" | "MSTORE" | "MSTORE8" | "MSIZE" => "Memory",
        "JUMP" | "JUMPI" | "JUMPDEST" | "STOP" | "RETURN" | "REVERT" => "Control",
        "POP" => "Copies",
        _ if ["DUP", "SWAP", "PUSH"].iter().any(|p| op.starts_with(p)) || op.ends_with("COPY") => {
            "Copies"
        }
        _ => "Compute",
    }
}

fn static_calls<'a>(frame: &'a Value, calls: &mut Vec<&'a Value>) {
    if let Some(children) = frame["calls"].as_array() {
        for child in children {
            if child["type"] == "STATICCALL" {
                calls.push(child);
            }
            static_calls(child, calls);
        }
    }
}

fn rejected(chain: &Chain, to: &str, data: &[u8], raw: bool) -> Result<Vec<&'static str>> {
    let mut labels = vec![];
    let mut reject = |name, bytes: &[u8]| -> Result {
        assert!(chain.call(to, bytes)?.is_none(), "accepted {name}");
        labels.push(name);
        Ok(())
    };
    let last = 99 + usize::try_from(U256::from_be_slice(&data[68..100]))?;
    let mut changes = vec![
        ("selector", 0),
        ("digest", 36),
        ("header", 100),
        ("mode", 105),
        ("profile", 106),
        ("last_root", last),
    ];
    if raw {
        changes.extend([
            ("public_output", 138),
            ("fraction", 1062),
            ("gkr", 9302),
            ("opening", 46298),
            ("reduction", 60298),
            ("whir", 80786),
            ("path", 100000),
            ("last_path", 206730),
        ]);
        let mut bad = data.to_vec();
        bad[1062..1066].copy_from_slice(&0x7f000001u32.to_le_bytes());
        reject("noncanonical_field", &bad)?;
    } else {
        changes.push(("run", 138));
    }
    for (label, idx) in changes {
        let mut bad = data.to_vec();
        bad[idx] ^= 1;
        reject(label, &bad)?;
    }
    reject("truncated", &data[..data.len() - 32])?;
    assert_eq!(labels.len(), if raw { 16 } else { 8 });
    Ok(labels)
}

fn contract(receipt: &Receipt, code: &[u8]) -> Value {
    assert!((1..=24576).contains(&code.len()));
    json!({"address":receipt.address,"size":code.len(),"deploy":receipt.gas,"sha256":sha(code)})
}

pub fn measure(fixtures_only: bool) -> Result {
    let raw = chain::fixture("b751006a076add2f541de6e265cf2f7e845e11641c385bbc927dba2c53623361")?;
    let zero = pinned(
        "test/mode3.abi",
        "f953e380eb33c96d1150cf29bda5145f3765d16a1a002eee77d7958f95ff02af",
    )?;
    fs::create_dir_all(".adder")?;
    fs::write(".adder/raw.abi", &raw)?;
    if fixtures_only {
        return Ok(());
    }
    let chain = Chain::new(None)?;
    let bundle = load(".adder/out/bundle.json")?;
    let modules = chain.bundle("ziren", &bundle)?;
    let main = &modules[0].1.address;
    let mut report = json!({"node":chain.rpc("web3_clientVersion",json!([]))?,
        "hardfork":chain.rpc("anvil_nodeInfo",json!([]))?["hardFork"],"contracts":{}});
    let mut cost = 0;
    let mut size = 0;
    let mut routes = BTreeMap::new();
    for sat in array(&bundle["satellites"]) {
        routes.insert(
            format!("0x{}", string(&sat["address"])),
            array(&sat["routes"]),
        );
    }
    for (name, receipt, code) in &modules {
        cost += receipt.gas;
        size += code.len();
        report["contracts"][name] = contract(receipt, code);
    }
    report["bundle_deploy"] = json!(cost);
    let mut init = chain::creation("ZeroRuns")?;
    init.extend(U256::from_be_slice(&hex(main)).to_be_bytes::<32>());
    let wrapper = chain.send(None, &init, false)?;
    let code = chain.code(&wrapper.address)?;
    report["contracts"]["ZeroRuns"] = contract(&wrapper, &code);
    for (mode, data, to) in [("raw", &raw, main), ("zero", &zero, &wrapper.address)] {
        let receipt = chain.send(Some(to), data, false)?;
        assert!(
            chain.rpc("eth_getTransactionByHash", json!([receipt.hash]))?["input"]
                == prefixed(data)
        );
        assert_eq!(chain.call(to, data)?, Some(word(1).to_vec()));
        let trace = chain.rpc(
            "debug_traceTransaction",
            json!([receipt.hash,{"tracer":"callTracer"}]),
        )?;
        let wrapped = mode == "zero";
        let mut world = if wrapped {
            let children = array(&trace["calls"]);
            assert_eq!(children.len(), 1);
            assert_eq!(children[0]["type"], "STATICCALL");
            assert_eq!(string(&children[0]["to"]).to_lowercase(), *main);
            assert!(children[0]["input"] == prefixed(&raw));
            size += code.len();
            cost += wrapper.gas;
            World::new(&code)
        } else {
            World::new(&modules[0].2)
        };
        for (_, part, runtime) in modules.iter().skip(usize::from(!wrapped)) {
            world.deploy(part.address.parse()?, runtime);
        }
        let mut calls = vec![];
        static_calls(
            if wrapped { &trace["calls"][0] } else { &trace },
            &mut calls,
        );
        let mut hits = BTreeMap::new();
        for call in &calls {
            let id = u64::from_str_radix(&string(&call["input"])[2..66], 16)?;
            let addr = string(&call["to"]).to_lowercase();
            assert!(routes[&addr].iter().any(|r| r["id"] == id) && call["error"].is_null());
            *hits.entry(id).or_insert(0) += 1;
        }
        let gas = execution(data, receipt.gas);
        let (out, profile) = world.profile(data);
        assert_eq!(out.error, None);
        assert_eq!(out.output, word(1));
        assert_eq!(out.gas, gas);
        let mut groups = BTreeMap::new();
        let mut ops = json!({});
        for (op, (amount, count)) in profile.ops {
            *groups.entry(category(op)).or_insert(0u64) += amount;
            ops[op] = json!({"gas":amount,"count":count});
        }
        assert_eq!(groups.values().sum::<u64>(), gas);
        let rejected = rejected(&chain, to, data, !wrapped)?;
        report[mode] = json!({"abi":data.len(),"calldata":calldata_cost(data),"execution":gas,
            "categories":groups,"opcodes":ops,"transaction":receipt.gas,
            "staticcalls":calls.len()+usize::from(wrapped),"satellite_calls_by_function":hits,
            "rejected":rejected,"contract_count":modules.len()+usize::from(wrapped),
            "runtime_bytes":size,"deploy":cost,"reverts":rejected.len()});
    }
    println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(())
}

#[test]
fn trace_accounts_for_indirect_satellite_calls() {
    let trace = json!({"type": "CALL", "calls": [
        {"type": "STATICCALL", "to": "a", "calls": [{"type": "STATICCALL", "to": "b"}]},
        {"type": "CALL", "to": "c", "calls": [{"type": "STATICCALL", "to": "d"}]}
    ]});
    let mut frames = vec![];
    static_calls(&trace, &mut frames);
    assert_eq!(
        frames.iter().map(|f| string(&f["to"])).collect::<Vec<_>>(),
        ["a", "b", "d"]
    );
}
