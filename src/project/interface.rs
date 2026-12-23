//! The JSON ABI of a Tx project, from the report of the probe that also
//! checked its claim. Each selector and topic is computed again from the JSON
//! itself and has to be one that `tarn inspect` lists. That the values a
//! method returns are of the types its signature names is not checked here.
use super::inspect::{tx_report, TxAbi};
use super::*;
use serde_json::{json, Value};
use tarn::pack::Signature;

/// What `TxProbe.solidity` prints.
#[derive(Deserialize)]
struct Report {
    /// Signature, selector and mutability of each method of the entry.
    functions: Vec<(String, (u32, String))>,
    /// `receive` and `fallback` with their mutability.
    doors: Vec<(String, String)>,
    /// Signature, and each parameter's name and whether it is indexed.
    events: Vec<(String, Vec<(String, bool)>)>,
    /// Signature and the names of the parameters.
    errors: Vec<(String, Vec<String>)>,
    /// Types and names, or nothing for a constructor of any other shape.
    arguments: Option<Vec<(String, String)>>,
}

/// How a deployment passes the constructor its arguments.
#[derive(Debug, PartialEq)]
pub(super) enum Arguments {
    Typed(Vec<(String, String)>),
    /// The constructor reads the bytes after the image in its own way.
    Raw,
}

/// The ABI and the constructor's arguments. JSON has no way to describe raw
/// ones, so such a constructor is not in the ABI.
pub(super) fn abi(text: &str, constructor: bool) -> Result<(Vec<Value>, Arguments)> {
    let report: Report = tx_report(text, "Tx interface ")?;
    let mut abi = vec![];
    let arguments = match report.arguments {
        Some(args) if constructor => Arguments::Typed(args),
        None if constructor => Arguments::Raw,
        None => Arguments::Typed(vec![]),
        Some(_) => return Err("the probe reports a constructor that Tarn.toml does not name".into()),
    };
    if let (true, Arguments::Typed(args)) = (constructor, &arguments) {
        let inputs: Vec<_> = args.iter().map(|(ty, name)| json!({"name":name, "type":ty})).collect();
        abi.push(json!({"type":"constructor", "inputs":inputs, "stateMutability":"nonpayable"}));
    }
    for (sig, (id, mutability)) in &report.functions {
        let sig = Signature::parse(sig)?;
        if deploy::selector(&sig) != id.to_be_bytes() {
            return Err(format!("the table's selector 0x{id:08x} is not that of {}", sig.name).into());
        }
        let mut f = deploy::abi_json(&[sig]).remove(0);
        f["stateMutability"] = json!(mutability);
        abi.push(f);
    }
    for (kind, mutability) in &report.doors {
        abi.push(json!({"type":kind, "stateMutability":mutability}));
    }
    for (sig, params) in &report.events {
        let sig = Signature::parse(sig)?;
        if sig.inputs.len() != params.len() {
            return Err(format!("event {} has other parameters than its emit", sig.name).into());
        }
        let inputs: Vec<_> = sig.inputs.iter().zip(params)
            .map(|(p, (name, indexed))| json!({"name":name, "type":p.ty.text(), "indexed":indexed})).collect();
        abi.push(json!({"type":"event", "name":sig.name, "inputs":inputs, "anonymous":false}));
    }
    for (sig, names) in &report.errors {
        let sig = Signature::parse(sig)?;
        if sig.inputs.len() != names.len() {
            return Err(format!("error {} has other parameters than its definition", sig.name).into());
        }
        let inputs: Vec<_> = sig.inputs.iter().zip(names)
            .map(|(p, name)| json!({"name":name, "type":p.ty.text()})).collect();
        abi.push(json!({"type":"error", "name":sig.name, "inputs":inputs}));
    }
    // Two namespaces may each declare the same event.
    let mut distinct: Vec<Value> = vec![];
    for item in abi {
        if !distinct.contains(&item) {
            distinct.push(item);
        }
    }
    check(&distinct, &tx_report(text, "Tx ABI ")?)?;
    declarable(&distinct)?;
    Ok((distinct, arguments))
}

/// Hold the ABI as it is written to the report behind `tarn inspect`: each
/// item is listed there, and no method of the entry's table is left out.
fn check(abi: &[Value], report: &TxAbi) -> Result<()> {
    for item in abi {
        let kind = item["type"].as_str().ok_or("missing ABI type")?;
        if kind == "receive" || kind == "fallback" {
            if !report.doors.contains(&format!("{kind}()")) {
                return Err(format!("{kind} is not in the report of tarn inspect").into());
            }
            continue;
        }
        if kind == "constructor" {
            continue;
        }
        let types = item["inputs"].as_array().ok_or("missing ABI inputs")?.iter()
            .map(|p| p["type"].as_str().ok_or("missing ABI type"))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let sig = format!("{}({})", item["name"].as_str().ok_or("missing ABI name")?, types.join(","));
        let hash = evmrun::keccak(sig.as_bytes());
        let id = u32::from_be_bytes(hash[..4].try_into()?);
        let same = |s: &str| -> Result<bool> {
            let s = Signature::parse(s)?;
            let types: Vec<_> = s.inputs.iter().map(|p| p.ty.text()).collect();
            Ok(sig == format!("{}({})", s.name, types.join(",")))
        };
        let listed = match kind {
            "function" => report.selectors.iter().find(|(_, n)| *n == id).map(|(s, _)| same(s)),
            "error" => report.errors.iter().find(|(_, n)| *n == id).map(|(s, _)| same(s)),
            "event" => report.events.iter().find(|(_, t)| *t == evmrun::to_hex(&hash)).map(|(s, _)| same(s)),
            _ => return Err(format!("unexpected ABI item {kind}").into()),
        };
        if !listed.transpose()?.unwrap_or(false) {
            return Err(format!("the ABI's {kind} {sig} is not in the report of tarn inspect").into());
        }
    }
    // The selectors of a table are distinct, so with each listed a count is enough.
    let functions = abi.iter().filter(|item| item["type"] == "function").count();
    if functions != report.methods {
        return Err(format!("the ABI has {functions} functions and the entry's table {} methods", report.methods).into());
    }
    Ok(())
}

/// Lean's namespaces allow what one Solidity interface cannot declare.
fn declarable(abi: &[Value]) -> Result<()> {
    let types = |item: &Value| item["inputs"].as_array().into_iter().flatten()
        .map(|p| p["type"].clone()).collect::<Vec<_>>();
    for (i, a) in abi.iter().enumerate() {
        for b in &abi[..i] {
            let overload = a["type"] == b["type"] && a["type"] != "error" && types(a) != types(b);
            if a["name"].is_string() && a["name"] == b["name"] && !overload {
                return Err(format!("a Solidity interface cannot declare {} as {} and as {}",
                    a["name"], b["type"], a["type"]).into());
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOPIC: &str = "ddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef";

    fn report(interface: Value) -> String {
        let methods = interface["functions"].as_array().map_or(0, Vec::len);
        report_of(interface, methods)
    }

    fn report_of(interface: Value, methods: usize) -> String {
        let known = json!({
            "selectors":[["transfer(address,uint256)(bool)", 0xa9059cbbu32]], "doors":["receive()"],
            "events":[["Transfer(address,address,uint256)", TOPIC]],
            "errors":[["ERC20InsufficientBalance(address,uint256,uint256)", 0xe450d38cu32]],
            "methods":methods, "registered":true, "uses_abi":false
        });
        let mut all = json!({"functions":[], "doors":[], "events":[], "errors":[], "arguments":null});
        all.as_object_mut().unwrap().extend(interface.as_object().unwrap().clone());
        format!("Tx ABI {known}\nTx interface {all}\n")
    }

    #[test]
    fn every_kind_of_item_is_standard_json() {
        let text = report(json!({
            "functions":[["transfer(address,uint256)(bool)", [0xa9059cbbu32, "nonpayable"]]],
            "doors":[["receive", "payable"]],
            "events":[["Transfer(address,address,uint256)", [["from", true], ["to", true], ["value", false]]],
                ["Transfer(address,address,uint256)", [["from", true], ["to", true], ["value", false]]]],
            "errors":[["ERC20InsufficientBalance(address,uint256,uint256)", ["sender", "balance", "needed"]]],
            "arguments":[["address", "owner"], ["uint256", "amount"]]
        }));

        let (abi, arguments) = abi(&text, true).unwrap();

        assert_eq!(arguments, Arguments::Typed(vec![("address".into(), "owner".into()), ("uint256".into(), "amount".into())]));
        assert_eq!(json!(abi), json!([
            {"type":"constructor", "stateMutability":"nonpayable",
             "inputs":[{"name":"owner", "type":"address"}, {"name":"amount", "type":"uint256"}]},
            {"type":"function", "name":"transfer", "stateMutability":"nonpayable",
             "inputs":[{"name":"a0", "type":"address"}, {"name":"a1", "type":"uint256"}],
             "outputs":[{"name":"r0", "type":"bool"}]},
            {"type":"receive", "stateMutability":"payable"},
            {"type":"event", "name":"Transfer", "anonymous":false, "inputs":[
                {"name":"from", "type":"address", "indexed":true}, {"name":"to", "type":"address", "indexed":true},
                {"name":"value", "type":"uint256", "indexed":false}]},
            {"type":"error", "name":"ERC20InsufficientBalance", "inputs":[
                {"name":"sender", "type":"address"}, {"name":"balance", "type":"uint256"}, {"name":"needed", "type":"uint256"}]}
        ]));
    }

    #[test]
    fn a_raw_constructor_is_not_described() {
        let (abi, arguments) = abi(&report(json!({})), true).unwrap();

        assert!(abi.is_empty());
        assert_eq!(arguments, Arguments::Raw);
    }

    #[test]
    fn an_item_that_inspect_does_not_list_is_refused() {
        for (interface, why) in [
            (json!({"functions":[["transfer(address,uint256)(bool)", [1, "view"]]]}), "is not that of transfer"),
            (json!({"functions":[["mint(uint256)()", [0xa0712d68u32, "view"]]]}), "function mint(uint256) is not in"),
            (json!({"events":[["Transfer(address,uint256)", [["to", true], ["value", false]]]]}), "event Transfer(address,uint256) is not in"),
            (json!({"events":[["Transfer(address,address,uint256)", [["to", true]]]]}), "other parameters"),
            (json!({"errors":[["Short(uint256)", []]]}), "other parameters"),
            (json!({"errors":[["Short(uint256)", ["held"]]]}), "error Short(uint256) is not in"),
            (json!({"doors":[["fallback", "payable"]]}), "fallback is not in"),
            (json!({"arguments":[]}), "does not name"),
        ] {
            let error = abi(&report(interface.clone()), false).unwrap_err().to_string();
            assert!(error.contains(why), "{interface}: {error}");
        }
    }

    #[test]
    fn a_method_that_the_abi_leaves_out_or_adds_is_refused() {
        let one = json!({"functions":[["transfer(address,uint256)(bool)", [0xa9059cbbu32, "nonpayable"]]]});

        assert!(abi(&report_of(one.clone(), 1), false).is_ok());
        for methods in [0, 2] {
            let error = abi(&report_of(one.clone(), methods), false).unwrap_err().to_string();
            assert!(error.contains(&format!("1 functions and the entry's table {methods} methods")), "{error}");
        }
    }

    #[test]
    fn one_name_for_two_kinds_is_refused() {
        let item = |kind: &str, ty: &str| json!({"type":kind, "name":"Paid", "inputs":[{"type":ty}]});

        assert!(declarable(&[item("event", "address"), item("event", "uint256")]).is_ok());
        assert!(declarable(&[item("event", "address"), item("error", "uint256")]).is_err());
        assert!(declarable(&[item("error", "address"), item("error", "uint256")]).is_err());
    }
}
