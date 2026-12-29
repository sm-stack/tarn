//! Each JSON ABI that `tarn build` writes for a stateful project,
//! against the one that solc gives for the interface beside it. Run by
//! `make -C tests/foundry check`, which writes both.
use serde_json::{json, Value};
use std::fs;

fn read(path: &str) -> Value {
    let text = fs::read_to_string(format!("../tests/foundry/out/{path}")).unwrap();
    serde_json::from_str(&text).unwrap()
}

/// The name of the struct that `p` is, if it is one, in place of the type that
/// the source gives, which only a struct has in ours. The same for its members.
fn structs(p: &mut Value) {
    let p = p.as_object_mut().unwrap();
    let source = p.remove("internalType");
    if let Some(members) = p.get_mut("components") {
        members.as_array_mut().unwrap().iter_mut().for_each(structs);
        let name = source.unwrap().as_str().unwrap().rsplit([' ', '.']).next().unwrap().to_owned();
        p.insert("struct".into(), json!(name));
    }
}

/// The items in one order. An interface has no names of parameters and no
/// constructor. The members of a struct have names in both.
fn normal(abi: &Value) -> Vec<String> {
    let params = |list: &Value| -> Vec<Value> {
        let one = |p: &Value| {
            let mut p = p.clone();
            p.as_object_mut().unwrap().remove("name");
            structs(&mut p);
            p
        };
        list.as_array().unwrap().iter().map(one).collect()
    };
    let mut items: Vec<_> = abi.as_array().unwrap().iter()
        .filter(|item| item["type"] != "constructor")
        .map(|item| {
            let mut item = item.clone();
            for key in ["inputs", "outputs"] {
                if item.get(key).is_some() {
                    item[key] = json!(params(&item[key]));
                }
            }
            item.to_string()
        })
        .collect();
    items.sort();
    items
}

#[test]
#[ignore = "requires the exports, run make -C tests/foundry check"]
fn the_abi_is_the_one_solc_gives_for_the_interface() {
    for (name, kinds) in [
        ("Erc20", &["function", "event"][..]),
        ("Errors", &["function", "error"]),
        ("Calls", &["function", "receive", "fallback"]),
        ("Vault", &["function", "event"]),
        ("Deployer", &["function"]),
        ("Factory", &["function", "event"]),
        ("Market", &["function", "event", "error"]),
        ("Places", &["function", "error"]),
        ("Zones", &["function", "event"]),
        ("Replies", &["function", "event"]),
    ] {
        let ours = read(&format!("src/{name}.abi.json"));
        let solc = read(&format!("forge/I{name}.sol/I{name}.json"));

        assert_eq!(normal(&ours), normal(&solc["abi"]), "{name}");
        for kind in kinds {
            assert!(ours.as_array().unwrap().iter().any(|item| item["type"] == *kind), "{name} has no {kind}");
        }
    }
}

/// Tools show a decoded log or error by these names.
#[test]
#[ignore = "requires the exports, run make -C tests/foundry check"]
fn events_and_errors_have_the_names_of_their_source() {
    let names = |contract: &str, kind: &str, item: &str| {
        let abi = read(&format!("src/{contract}.abi.json"));
        let found = abi.as_array().unwrap().iter().find(|i| i["type"] == kind && i["name"] == item).unwrap().clone();
        found["inputs"].as_array().unwrap().iter().map(|p| p["name"].as_str().unwrap().to_owned()).collect::<Vec<_>>()
    };

    assert_eq!(names("Erc20", "event", "Transfer"), ["from", "to", "value"]);
    assert_eq!(names("Errors", "error", "Refused"), ["to", "amount"]);
    for contract in ["Erc20", "Errors", "Calls", "Vault", "Deployer", "Factory", "Market", "Places"] {
        let abi = read(&format!("src/{contract}.abi.json"));
        for item in abi.as_array().unwrap().iter().filter(|i| i["type"] == "event" || i["type"] == "error") {
            assert!(item["inputs"].as_array().unwrap().iter().all(|p| p["name"] != ""), "{contract}: {item}");
        }
    }
}

#[test]
#[ignore = "requires the exports, run make -C tests/foundry check"]
fn a_constructor_has_the_names_of_its_source() {
    let inputs = |name: &str| read(&format!("src/{name}.abi.json")).as_array().unwrap().iter()
        .find(|item| item["type"] == "constructor").map(|item| item["inputs"].clone());
    let arg = |name: &str, ty: &str| json!({"name":name, "type":ty});

    assert_eq!(inputs("Erc20"), Some(json!([arg("owner", "address"), arg("amount", "uint256")])));
    assert_eq!(inputs("Vault"), Some(json!([
        arg("admin", "address"), arg("owner", "address"), arg("cap", "uint256"), arg("paused", "bool")])));
    assert_eq!(inputs("Errors"), None);
}
