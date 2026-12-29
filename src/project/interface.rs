//! The JSON ABI of a Tx project, from the report of the probe that also
//! checked its claim. Each selector and topic is computed again from the JSON
//! itself and has to be one that `tarn audit --summary` lists. That the values a
//! method returns are of the types its signature names is not checked here.
use super::inspect::{tx_report, TxAbi};
use super::*;
use serde_json::{json, Value};
use tarn::pack::{Signature, Type};

/// What `TxProbe.solidity` prints.
#[derive(Deserialize)]
struct Report {
    /// Signature, selector and mutability of each method of the entry, and
    /// each parameter's name and its struct.
    functions: Vec<(String, (u32, (String, Vec<(String, Option<Struct>)>)))>,
    /// `receive` and `fallback` with their mutability.
    doors: Vec<(String, String)>,
    /// Signature, and each parameter's name, whether it is indexed and its
    /// struct.
    events: Vec<(String, Vec<(String, (bool, Option<Struct>))>)>,
    /// Signature, and each parameter's name and its struct.
    errors: Vec<(String, Vec<(String, Option<Struct>)>)>,
    /// The structs that a method or an event takes as a place, by their names
    /// in Lean, and those in them.
    #[serde(default)]
    places: Places,
    /// Types and names, or nothing for a constructor of any other shape.
    arguments: Option<Vec<(String, String)>>,
}

/// The name of a struct, and the name and type of each member. The name ends
/// in `[]` for an array of them, and the type of a member of `Places` is
/// `struct` and a name there if it is a struct again.
type Struct = (String, Vec<(String, String)>);
type Places = Vec<(String, Struct)>;

/// A parameter in the JSON ABI. A tuple of a signature has the members that
/// the struct in Lean has, in its order. A `uint8` to a `uint248` is a U256 in
/// Lean, so its width comes from the signature, as that of an argument does.
fn parameter(ty: &Type, name: &str, of: &Option<Struct>, places: &Places) -> Result<Value> {
    let text = ty.text();
    let (base, suffix) = match ty {
        Type::Array(inner, None) => (&**inner, "[]"),
        _ => (ty, ""),
    };
    let Some((tuple, members)) = of else {
        if text.starts_with('(') {
            return Err(format!("the tuple {text} has no struct").into());
        }
        return Ok(json!({"name":name, "type":text}));
    };
    let wrong = || format!("struct {tuple} is not the {text} of its signature");
    let types = match base {
        Type::Tuple(types) if types.len() == members.len() && tuple.ends_with("[]") != suffix.is_empty() => types,
        _ => return Err(wrong().into()),
    };
    let members = members.iter().zip(types).map(|((name, lean), p)| {
        let sol = p.ty.text();
        if let Some(inner) = lean.strip_prefix("struct ") {
            let (of, suffix) = inner.strip_suffix("[]").map_or((inner, ""), |of| (of, "[]"));
            let (_, (short, members)) = places.iter().find(|(name, _)| name == of).ok_or_else(wrong)?;
            return parameter(&p.ty, name, &Some((format!("{short}{suffix}"), members.clone())), places);
        }
        if lean == &sol || lean == "uint256" && sol.starts_with("uint") && !sol.ends_with(']') {
            return Ok(json!({"name":name, "type":sol}));
        }
        Err(wrong().into())
    }).collect::<Result<Vec<_>>>()?;
    Ok(json!({"name":name, "type":format!("tuple{suffix}"), "internalType":format!("struct {tuple}"), "components":members}))
}

/// The type of a JSON parameter as a signature has it.
fn canonical(param: &Value) -> Result<String> {
    let ty = param["type"].as_str().ok_or("missing ABI type")?;
    let Some(suffix) = ty.strip_prefix("tuple") else { return Ok(ty.into()) };
    let members = param["components"].as_array().ok_or("missing tuple components")?
        .iter().map(canonical).collect::<Result<Vec<_>>>()?;
    Ok(format!("({}){suffix}", members.join(",")))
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
    let listed: TxAbi = tx_report(text, "Tx ABI ")?;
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
    for (sig, (id, (mutability, params))) in &report.functions {
        let raw = listed.raw.contains(sig);
        let sig = Signature::parse(sig)?;
        if deploy::selector(&sig) != id.to_be_bytes() {
            return Err(format!("the table's selector 0x{id:08x} is not that of {}", sig.name).into());
        }
        if params.len() != if raw { 0 } else { sig.inputs.len() } {
            return Err(format!("method {} has other parameters than its handler", sig.name).into());
        }
        // Lean has no name for one that is written `_`.
        let inputs = sig.inputs.iter().zip(params)
            .map(|(p, (name, of))| parameter(&p.ty, if name.is_empty() { &p.name } else { name }, of, &report.places))
            .collect::<Result<Vec<_>>>()?;
        let mut f = deploy::abi_json(&[sig]).remove(0);
        // The handler of a raw method has no parameters: those of the
        // signature stand as they are, with its names.
        if !raw {
            f["inputs"] = json!(inputs);
        }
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
        let inputs = sig.inputs.iter().zip(params).map(|(p, (name, (indexed, of)))| {
            let mut input = parameter(&p.ty, name, of, &report.places)?;
            input["indexed"] = json!(indexed);
            Ok(input)
        }).collect::<Result<Vec<_>>>()?;
        abi.push(json!({"type":"event", "name":sig.name, "inputs":inputs, "anonymous":false}));
    }
    for (sig, names) in &report.errors {
        let sig = Signature::parse(sig)?;
        if sig.inputs.len() != names.len() {
            return Err(format!("error {} has other parameters than its definition", sig.name).into());
        }
        let inputs = sig.inputs.iter().zip(names)
            .map(|(p, (name, of))| parameter(&p.ty, name, of, &vec![])).collect::<Result<Vec<_>>>()?;
        abi.push(json!({"type":"error", "name":sig.name, "inputs":inputs}));
    }
    // Two namespaces may each declare the same event.
    let mut distinct: Vec<Value> = vec![];
    for item in abi {
        if !distinct.contains(&item) {
            distinct.push(item);
        }
    }
    name_tuples(&mut distinct);
    check(&distinct, &listed)?;
    declarable(&distinct)?;
    Ok((distinct, arguments))
}

/// A tuple that no struct in Lean stands for, as in the results of a method that
/// returns a list of words, gets the name that the Solidity interface declares
/// for it: `Tuple1`, `Tuple2` and so on, each after those within it.
fn name_tuples(abi: &mut [Value]) {
    fn visit(param: &mut Value, taken: &str, made: &mut usize) {
        param.get_mut("components").and_then(Value::as_array_mut).into_iter().flatten().for_each(|p| visit(p, taken, made));
        let Some(suffix) = param["type"].as_str().and_then(|ty| ty.strip_prefix("tuple")) else { return };
        if param.get("internalType").is_some() {
            return;
        }
        let name = loop {
            *made += 1;
            let name = format!("Tuple{made}");
            if ["\"{}\"", "\"struct {}\"", "\"struct {}["].iter().all(|at| !taken.contains(&at.replace("{}", &name))) {
                break name;
            }
        };
        param["internalType"] = json!(format!("struct {name}{suffix}"));
    }
    let taken = json!(abi).to_string();
    let mut made = 0;
    for f in abi.iter_mut().filter(|item| item["type"] == "function") {
        for list in ["inputs", "outputs"] {
            f.get_mut(list).and_then(Value::as_array_mut).into_iter().flatten().for_each(|p| visit(p, &taken, &mut made));
        }
    }
}

/// Hold the ABI as it is written to the report behind `tarn audit --summary`: each
/// item is listed there, and no method of the entry's table is left out.
fn check(abi: &[Value], report: &TxAbi) -> Result<()> {
    for item in abi {
        let kind = item["type"].as_str().ok_or("missing ABI type")?;
        if kind == "receive" || kind == "fallback" {
            if !report.doors.contains(&format!("{kind}()")) {
                return Err(format!("{kind} is not in the report of tarn audit --summary").into());
            }
            continue;
        }
        if kind == "constructor" {
            continue;
        }
        let types = item["inputs"].as_array().ok_or("missing ABI inputs")?.iter()
            .map(canonical).collect::<Result<Vec<_>>>()?;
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
            return Err(format!("the ABI's {kind} {sig} is not in the report of tarn audit --summary").into());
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
        .map(|p| canonical(p).unwrap_or_default()).collect::<Vec<_>>();
    let mut structs: Vec<(&str, &Value)> = vec![];
    fn members<'a>(of: &'a Value, key: &str) -> Vec<&'a Value> {
        of[key].as_array().into_iter().flatten().collect()
    }
    let mut rest: Vec<&Value> = abi.iter().flat_map(|item| members(item, "inputs")).collect();
    while let Some(param) = rest.pop() {
        rest.extend(members(param, "components"));
        let Some(name) = param["internalType"].as_str().and_then(|ty| ty.strip_prefix("struct ")) else { continue };
        let name = name.split('[').next().unwrap_or(name);
        if abi.iter().any(|item| item["name"] == name) {
            return Err(format!("a Solidity interface cannot declare {name} as a struct and as {}",
                abi.iter().find(|item| item["name"] == name).map_or("", |item| item["type"].as_str().unwrap_or_default())).into());
        }
        match structs.iter().find(|(known, _)| *known == name) {
            Some((_, p)) if p["components"] != param["components"] =>
                return Err(format!("a Solidity interface cannot declare two structs {name}").into()),
            Some(_) => {}
            None => structs.push((name, param)),
        }
    }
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
            "selectors":[["transfer(address,uint256)(bool)", 0xa9059cbbu32]], "raw":[], "doors":["receive()"],
            "events":[["Transfer(address,address,uint256)", TOPIC]],
            "errors":[["ERC20InsufficientBalance(address,uint256,uint256)", 0xe450d38cu32]],
            "calls":[], "methods":methods, "registered":true, "uses_abi":false
        });
        let mut all = json!({"functions":[], "doors":[], "events":[], "errors":[], "arguments":null});
        all.as_object_mut().unwrap().extend(interface.as_object().unwrap().clone());
        format!("Tx ABI {known}\nTx interface {all}\n")
    }

    #[test]
    fn every_kind_of_item_is_standard_json() {
        let text = report(json!({
            "functions":[["transfer(address,uint256)(bool)", [0xa9059cbbu32, ["nonpayable", [["to", null], ["amount", null]]]]]],
            "doors":[["receive", "payable"]],
            "events":[["Transfer(address,address,uint256)", [["from", [true, null]], ["to", [true, null]], ["value", [false, null]]]],
                ["Transfer(address,address,uint256)", [["from", [true, null]], ["to", [true, null]], ["value", [false, null]]]]],
            "errors":[["ERC20InsufficientBalance(address,uint256,uint256)", [["sender", null], ["balance", null], ["needed", null]]]],
            "arguments":[["address", "owner"], ["uint256", "amount"]]
        }));

        let (abi, arguments) = abi(&text, true).unwrap();

        assert_eq!(arguments, Arguments::Typed(vec![("address".into(), "owner".into()), ("uint256".into(), "amount".into())]));
        assert_eq!(json!(abi), json!([
            {"type":"constructor", "stateMutability":"nonpayable",
             "inputs":[{"name":"owner", "type":"address"}, {"name":"amount", "type":"uint256"}]},
            {"type":"function", "name":"transfer", "stateMutability":"nonpayable",
             "inputs":[{"name":"to", "type":"address"}, {"name":"amount", "type":"uint256"}],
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
    fn a_struct_is_a_tuple_with_its_members() {
        let pair = |a: &str, b: &str| json!(["Pair", [[a, "address"], [b, "uint256"]]]);
        let known = |interface: Value| report(interface).replace("transfer(address,uint256)(bool)\",2835717307", "put((address,uint256))()\",741200616");
        let put = |of: Value| json!({"functions":[["put((address,uint256))()", [741200616u32, ["nonpayable", [["", of]]]]]]});

        let (abi, _) = abi(&known(put(pair("who", "amount"))), false).unwrap();

        assert_eq!(abi[0]["inputs"], json!([{"name":"a0", "type":"tuple", "internalType":"struct Pair",
            "components":[{"name":"who", "type":"address"}, {"name":"amount", "type":"uint256"}]}]));
        let error = |of: Value| super::abi(&known(put(of)), false).unwrap_err().to_string();
        assert!(error(Value::Null).contains("has no struct"));
        assert!(error(json!(["Pair", [["amount", "uint256"], ["who", "address"]]])).contains("struct Pair is not the (address,uint256)"));
    }

    #[test]
    fn a_raw_method_has_the_parameters_of_its_signature() {
        let sig = "fill((address payer,(uint256,address)[] payouts) order)(bool)";
        let id = u32::from_be_bytes(deploy::selector(&Signature::parse(sig).unwrap()));
        let of = |raw: Value, params: Value| {
            let text = report(json!({"functions":[[sig, [id, ["payable", params]]]]}))
                .replace("\"raw\":[]", &format!("\"raw\":{raw}"))
                .replace("transfer(address,uint256)(bool)\",2835717307", &format!("{sig}\",{id}"));
            abi(&text, false)
        };

        let (abi, _) = of(json!([sig]), json!([])).unwrap();

        assert_eq!(abi[0]["inputs"], json!([{"name":"order", "type":"tuple", "internalType":"struct Tuple2", "components":[
            {"name":"payer", "type":"address"},
            {"name":"payouts", "type":"tuple[]", "internalType":"struct Tuple1[]", "components":[{"name":"field0", "type":"uint256"}, {"name":"field1", "type":"address"}]}]}]));
        // Only the table says that a handler decodes nothing.
        for (raw, params) in [(json!([]), json!([])), (json!([sig]), json!([["order", null]]))] {
            assert!(of(raw, params).unwrap_err().to_string().contains("other parameters than its handler"));
        }
    }

    #[test]
    fn a_tuple_without_a_struct_has_the_name_that_the_interface_declares() {
        let tuple = |suffix: &str, members: Value| json!({"type":format!("tuple{suffix}"), "name":"r0", "components":members});
        let word = json!({"type":"uint256", "name":"field0"});
        let named = json!({"type":"tuple", "name":"a0", "internalType":"struct Tuple2", "components":[word]});
        let mut all = vec![json!({"type":"function", "name":"Tuple1", "stateMutability":"view", "inputs":[named],
            "outputs":[tuple("[]", json!([word, tuple("[2]", json!([word]))])), tuple("", json!([word]))]})];

        name_tuples(&mut all);

        let out = &all[0]["outputs"];
        assert_eq!([&out[0]["components"][1], &out[0], &out[1]].map(|p| p["internalType"].as_str().unwrap()),
            ["struct Tuple3[2]", "struct Tuple4[]", "struct Tuple5"]);
        assert_eq!(all[0]["inputs"][0], named);
        assert!(declarable(&all).is_ok());
    }

    #[test]
    fn a_narrow_member_has_the_width_of_the_signature() {
        let sig = Signature::parse("sign((uint8,uint256))()").unwrap();
        let of = |second: &str| Some(("Signature".to_string(), vec![("v".to_string(), "uint256".to_string()), ("r".to_string(), second.to_string())]));

        let param = parameter(&sig.inputs[0].ty, "s", &of("uint256"), &vec![]).unwrap();

        assert_eq!(param["components"][0], json!({"name":"v", "type":"uint8"}));
        assert!(parameter(&sig.inputs[0].ty, "s", &of("bytes32"), &vec![]).is_err());
    }

    #[test]
    fn a_place_has_the_structs_within_it() {
        let sig = Signature::parse("fill((address,(uint8,uint256)[],bytes)[])()").unwrap();
        let of = |name: &str, items: &str| Some((name.to_string(), vec![("maker".to_string(), "address".to_string()),
            ("items".to_string(), items.to_string()), ("note".to_string(), "bytes".to_string())]));
        let places = vec![("Shop.Item".to_string(), ("Item".to_string(),
            vec![("kind".to_string(), "uint8".to_string()), ("id".to_string(), "uint256".to_string())]))];
        let of = |name: &str, items: &str| parameter(&sig.inputs[0].ty, "orders", &of(name, items), &places);

        let param = of("Order[]", "struct Shop.Item[]").unwrap();

        assert_eq!(param, json!({"name":"orders", "type":"tuple[]", "internalType":"struct Order[]", "components":[
            {"name":"maker", "type":"address"},
            {"name":"items", "type":"tuple[]", "internalType":"struct Item[]",
             "components":[{"name":"kind", "type":"uint8"}, {"name":"id", "type":"uint256"}]},
            {"name":"note", "type":"bytes"}]}));
        assert!(of("Order", "struct Shop.Item[]").is_err());
        assert!(of("Order[]", "struct Shop.Item").is_err());
        assert!(of("Order[]", "struct Shop.Other[]").is_err());
        assert!(of("Order[]", "bytes").is_err());
    }

    #[test]
    fn one_name_for_two_structs_is_refused() {
        let item = |name: &str, member: &str| json!({"type":"function", "name":name, "inputs":[
            {"type":"tuple", "internalType":"struct Pair", "components":[{"type":"address", "name":member}]}]});

        assert!(declarable(&[item("put", "who"), item("take", "who")]).is_ok());
        assert!(declarable(&[item("put", "who"), item("take", "to")]).is_err());
        assert!(declarable(&[item("Pair", "who")]).is_err());
        let within = |member: &str| json!({"type":"function", "name":"all", "inputs":[
            {"type":"tuple[]", "internalType":"struct Outer[]", "components":item("", member)["inputs"]}]});
        assert!(declarable(&[item("put", "who"), within("who")]).is_ok());
        assert!(declarable(&[item("put", "who"), within("to")]).is_err());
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
            (json!({"functions":[["transfer(address,uint256)(bool)", [1, ["view", [["to", null], ["amount", null]]]]]]}), "is not that of transfer"),
            (json!({"functions":[["mint(uint256)()", [0xa0712d68u32, ["view", [["to", null]]]]]]}), "function mint(uint256) is not in"),
            (json!({"functions":[["transfer(address,uint256)(bool)", [0xa9059cbbu32, ["view", [["to", null]]]]]]}), "other parameters"),
            (json!({"events":[["Transfer(address,uint256)", [["to", [true, null]], ["value", [false, null]]]]]}), "event Transfer(address,uint256) is not in"),
            (json!({"events":[["Transfer(address,address,uint256)", [["to", [true, null]]]]]}), "other parameters"),
            (json!({"errors":[["Short(uint256)", []]]}), "other parameters"),
            (json!({"errors":[["Short(uint256)", [["held", null]]]]}), "error Short(uint256) is not in"),
            (json!({"doors":[["fallback", "payable"]]}), "fallback is not in"),
            (json!({"arguments":[]}), "does not name"),
        ] {
            let error = abi(&report(interface.clone()), false).unwrap_err().to_string();
            assert!(error.contains(why), "{interface}: {error}");
        }
    }

    #[test]
    fn a_method_that_the_abi_leaves_out_or_adds_is_refused() {
        let one = json!({"functions":[["transfer(address,uint256)(bool)", [0xa9059cbbu32, ["nonpayable", [["to", null], ["amount", null]]]]]]});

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
