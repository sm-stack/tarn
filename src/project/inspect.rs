//! Print declarations from the same elaborated module used for verification.
use super::*;
use tarn::pack::Signature;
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

pub(super) fn interface(entry: &str, create: Option<&str>) -> Result<String> {
    let arg = create.map_or("none".into(), |name| format!("(some \"{name}\".toName)"));
    tx::probe(&["+Main"], &format!("TxProbe.«interface» \"{entry}\".toName {arg}"))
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
