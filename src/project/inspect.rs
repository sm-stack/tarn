//! Print declarations from the same elaborated module used for verification.
use super::*;
use std::fmt::Write;
use tarn::pack::{Param, Signature};

enum RouteSource {
    External,
    Inline,
    Manifest,
}

fn routing_table(
    entry: &str,
    signatures: &[Signature],
    handlers: &[(u32, (String, bool))],
    source: RouteSource,
) -> Result<String> {
    let mut table = String::from("ABI routing table\n");
    if signatures.is_empty() {
        table.push_str("  none\n");
        return Ok(table);
    }
    if matches!(source, RouteSource::Manifest) {
        table.push_str("  Tarn.toml metadata only. The entry controls dispatch.\n");
    }
    table.push_str("  Selector    Lean handler  Solidity signature  Head words\n");
    let types = |ps: &[Param]| ps.iter().map(|p| p.ty.text()).collect::<Vec<_>>().join(",");
    for sig in signatures {
        let selector = deploy::selector(sig);
        let (handler, packed) = match handlers.iter().find(|(id, _)| id.to_be_bytes() == selector) {
            Some((_, (name, packed))) => (name.as_str(), *packed),
            None if matches!(source, RouteSource::Manifest | RouteSource::Inline) => (entry, false),
            None => {
                return Err(format!(
                    "no Lean route for selector 0x{} ({}({}))",
                    evmrun::to_hex(&selector),
                    sig.name,
                    types(&sig.inputs)
                )
                .into());
            }
        };
        writeln!(
            table,
            "  0x{}  {handler}  {}({}) → ({})  {}",
            evmrun::to_hex(&selector),
            sig.name,
            types(&sig.inputs),
            types(&sig.outputs),
            if packed {
                "packed payload".into()
            } else {
                sig.head_words().to_string()
            }
        )
        .unwrap();
        if packed {
            continue;
        }
        let mut slot = 0;
        for (i, param) in sig.inputs.iter().enumerate() {
            let width = param.ty.head_words();
            let layout = if param.ty.dynamic() {
                "offset relative to byte 4".to_owned()
            } else {
                format!("inline, {width} word(s)")
            };
            writeln!(
                table,
                "    slot {slot} (byte {})  arg{} {}  {layout}",
                4 + slot * 32,
                i + 1,
                param.ty.text()
            )
            .unwrap();
            slot += width;
        }
    }
    Ok(table)
}

fn safety_notes(sites: &str) -> String {
    let mut report = String::from("Safety notes (unchecked & wrapping)\n");
    if sites.trim().is_empty() {
        report.push_str("  none\n");
    }
    for site in sites.lines() {
        writeln!(report, "  {site}").unwrap();
    }
    report
}

impl Project {
    pub(super) fn inspect(&self, expanded: bool) -> Result<()> {
        let module = self.export(&self.plan(Form::Plain))?;
        let entry = self.lean_entry(module)?;
        // Follow the original entry, including user-defined route handlers.
        // Printing only the dispatcher can hide the whole method behind a name.
        let source = include_str!("Inspect.lean")
            .replace("@EXPLICIT@", if expanded { "false" } else { "true" })
            .replace("@MODULE@", module)
            .replace("@ENTRY@", &entry)
            .replace("@OFFSET@", &export_offset().to_string())
            .replace("@HEARTBEATS@", &MAX_HEARTBEATS.to_string());
        write_changed("Inspect.lean", &source)?;
        let output = run_command(lake_command().args(["env", "lean", "Inspect.lean"]))?;
        println!("Entry {entry}");
        let handlers: Vec<(u32, (String, bool))> =
            serde_json::from_slice(&fs::read("Inspect.routes")?)?;
        let spans = fs::read_to_string(format!("{module}.source"))?;
        let source = if !handlers.is_empty() || spans.lines().any(|line| line.ends_with(" wrapper"))
        {
            RouteSource::External
        } else if spans
            .lines()
            .any(|line| line.split_whitespace().nth(1) == Some("abi"))
        {
            // dispatch! and dispatchMay! have inline arms, no separate Lean handlers.
            RouteSource::Inline
        } else {
            RouteSource::Manifest
        };
        print!(
            "{}",
            routing_table(&entry, &self.abi(module)?, &handlers, source)?
        );
        println!("{}", safety_notes(&fs::read_to_string("Inspect.safety")?));
        println!("Surface specification boundary");
        println!("  Review the entry and its helpers below against the imported Lean definitions");
        println!("  in Dispatch, SolidityABI, PreludeSpec, Types, Cursor, PreludeABI, DynamicReturnDef and Precompiles.");
        println!(
            "  Verification targets the elaborated entry. Prelude macros generate that entry.\n"
        );
        print!("{}", String::from_utf8(output)?);
        Ok(())
    }
}

#[test]
fn inspect_safety_lists_distinct_sites_and_explicit_none() {
    let sites = "src/Lib.lean:4:2  unchecked getElem! in f\nsrc/Lib.lean:4:8  wrapping + in f\n";
    let report = safety_notes(sites);
    assert!(report.starts_with("Safety notes (unchecked & wrapping)\n"));
    for site in sites.lines() {
        assert!(report.contains(site));
    }
    assert_eq!(
        safety_notes(""),
        "Safety notes (unchecked & wrapping)\n  none\n"
    );
}

#[test]
fn manifest_layout_counts_inline_tuple_and_offset_slots() {
    let sig = Signature::parse("run((uint256,bool),bytes,bytes32[])(bool)").unwrap();
    let table = routing_table("App.run", &[sig], &[], RouteSource::Manifest).unwrap();
    assert!(table.contains("metadata only"));
    assert!(table.contains("App.run  run((uint256,bool),bytes,bytes32[]) → (bool)  4"));
    assert!(table.contains("slot 2 (byte 68)  arg2 bytes  offset relative to byte 4"));
    assert!(table.contains("slot 3 (byte 100)  arg3 bytes32[]  offset relative to byte 4"));
}

#[test]
fn external_selector_must_match_a_lean_route() {
    let sig = Signature::parse("transfer(address,uint256)(bool)").unwrap();
    let routes = [(0xdeadbeef, ("unexpected".into(), false))];
    let err = routing_table("App.run", &[sig], &routes, RouteSource::External).unwrap_err();
    assert_eq!(
        err.to_string(),
        "no Lean route for selector 0xa9059cbb (transfer(address,uint256))"
    );
}

#[test]
fn inline_dispatch_uses_entry_without_manifest_label() {
    let sig = Signature::parse("add(uint256,uint256)(uint256)").unwrap();
    let table = routing_table("App.run", &[sig], &[], RouteSource::Inline).unwrap();
    assert!(table.contains("App.run  add(uint256,uint256)"));
    assert!(!table.contains("metadata only"));
}

// Tx fixtures are standalone Lake projects, just like audit --tx.
#[derive(Deserialize)]
pub(super) struct TxAbi {
    pub selectors: Vec<(String, u32)>,
    /// The signatures of the methods that decode none of their arguments.
    pub raw: Vec<String>,
    /// `receive()` and `fallback()`, where the table has them.
    pub doors: Vec<String>,
    pub events: Vec<(String, String)>,
    pub errors: Vec<(String, u32)>,
    /// The methods of other contracts that `interface!` or `Tarn.Tx.Std`
    /// calls, and payloads of Std: the definition, its signature and selector.
    pub calls: Vec<(String, (String, u32))>,
    /// How many methods the entry's own table has.
    pub methods: usize,
    pub registered: bool,
    pub uses_abi: bool,
}

pub(super) fn tx(module: &str, entry: Option<&str>) -> Result<()> {
    if !module.split('.').all(|s| valid_name(s) && !s.contains('-')) {
        return Err("invalid Tx module name".into());
    }
    audit::look_imports(&["Tarn.Tx.Dispatch", module])?;
    let report = tx_tables(module, entry)?;
    tx_abi(module, &report).map(|_| ())
}

pub(super) fn tx_tables(module: &str, entry: Option<&str>) -> Result<String> {
    let target = entry.map(|name| format!(" \"{name}\".toName")).unwrap_or_default();
    tx::probe(&[&format!("+{module}")], &format!("TxProbe.inspect \"{module}\".toName{target}"))
}

/// The definitions that the macros left of `name` and of what it uses.
pub(super) fn tx_expanded(name: &str) -> Result<()> {
    if !name.split('.').all(valid_name) {
        return Err(format!("invalid Lean name {name}").into());
    }
    audit::look_imports(&["Tarn.Tx.Dispatch", "Main"])?;
    let step = format!("TxExpanded.main \"{name}\"");
    print!("{}", tx::script("TxExpanded.lean", include_str!("TxExpanded.lean"), &["+Main"], &step)?);
    Ok(())
}

/// The probe's report as it stands, before `tx_abi` has checked it.
pub(super) fn tx_report<T: serde::de::DeserializeOwned>(text: &str, prefix: &str) -> Result<T> {
    let line = text
        .lines()
        .rev()
        .find_map(|s| s.strip_prefix(prefix))
        .ok_or_else(|| format!("missing {prefix}metadata"))?;
    Ok(serde_json::from_str(line)?)
}

// Recompute every selector and topic of the probe's report.
pub(super) fn tx_abi(module: &str, text: &str) -> Result<TxAbi> {
    let report: TxAbi = tx_report(text, "Tx ABI ")?;
    println!("Selectors in {module}");
    for (sig, id) in &report.selectors {
        let raw = if report.raw.contains(sig) { ", no argument decoded" } else { "" };
        println!("  {}{raw}", checked_selector(sig, *id)?);
    }
    for door in &report.doors {
        println!("  {door}");
    }
    if !report.raw.is_empty() {
        println!("  Verified.encodedCall says nothing of the arguments of a method that decodes none.");
    }
    println!("Events in {module}");
    for (sig, topic) in &report.events {
        println!("  {}", checked_event(sig, topic)?);
    }
    println!("Errors in {module}");
    for (sig, id) in &report.errors {
        println!("  {}", checked_selector(sig, *id)?);
    }
    if !report.calls.is_empty() {
        println!("Calls and payloads in {module}");
    }
    for (name, (sig, id)) in &report.calls {
        println!("  {} in {name}", checked_selector(sig, *id)?);
    }
    Ok(report)
}

fn checked_selector(signature: &str, id: u32) -> Result<String> {
    let expected = u32::from_be_bytes(deploy::selector(&Signature::parse(signature)?));
    if id != expected {
        return Err(format!(
            "selector mismatch for {signature}: Lean 0x{id:08x}, Rust 0x{expected:08x}"
        )
        .into());
    }
    Ok(format!("{signature}  selector 0x{id:08x}"))
}

fn checked_event(signature: &str, topic: &str) -> Result<String> {
    let hash = evmrun::to_hex(&evmrun::keccak(signature.as_bytes()));
    if topic != hash {
        return Err(format!("topic0 mismatch for {signature}: Lean 0x{topic}, Rust 0x{hash}").into());
    }
    Ok(format!("{signature}  topic0 0x{hash}"))
}

#[test]
fn reject_wrong_topic() {
    let sig = "Transfer(address,address,uint256)";
    let topic = "ddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef";
    assert!(checked_event(sig, topic).is_ok());
    assert!(checked_event(sig, &"00".repeat(32)).is_err());
}

#[test]
fn reject_wrong_error_selector() {
    let sig = "ERC20InsufficientBalance(address,uint256,uint256)";
    assert!(checked_selector(sig, 0xe450d38c).is_ok());
    assert!(checked_selector(sig, 0xe450d38d).is_err());
}
