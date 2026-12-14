use super::*;
use adder::pack::{init_code, Param, Signature};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;

pub(super) fn selector(sig: &Signature) -> [u8; 4] {
    let types = sig
        .inputs
        .iter()
        .map(|p| p.ty.text())
        .collect::<Vec<_>>()
        .join(",");
    evmrun::keccak(format!("{}({types})", sig.name).as_bytes())[..4]
        .try_into()
        .unwrap()
}

fn params(ps: &[Param]) -> Vec<serde_json::Value> {
    ps.iter()
        .map(|p| json!({"name":p.name, "type":p.ty.text()}))
        .collect()
}

fn declaration(ps: &[Param], place: &str) -> String {
    ps.iter()
        .map(|p| format!("{} {}", p.ty.declared(place), p.name))
        .collect::<Vec<_>>()
        .join(", ")
}

impl Project {
    pub(super) fn abi(&self, module: &str) -> Result<Vec<Signature>> {
        let mut signatures = vec![];
        let mut seen = BTreeSet::new();
        let source = fs::read_to_string(format!("{module}.source"))?;
        for line in source.lines() {
            let mut fields = line.splitn(6, ' ');
            if fields.nth(1) != Some("abi") {
                continue;
            }
            let at = fields.next().ok_or("missing ABI location")?;
            let id: u32 = fields.next().ok_or("missing selector")?.parse()?;
            let words: usize = fields.next().ok_or("missing arity")?.parse()?;
            let sig = Signature::parse(fields.next().ok_or("missing signature")?)?;
            if selector(&sig) != id.to_be_bytes() || sig.head_words() != words {
                return Err(format!(
                    "{at} — {} expects selector 0x{} and {} argument words",
                    sig.name,
                    evmrun::to_hex(&selector(&sig)),
                    sig.head_words()
                )
                .into());
            }
            signatures.push(sig);
        }
        if signatures.is_empty() {
            for raw in &self.signatures {
                signatures.push(Signature::parse(raw)?);
            }
        }
        for sig in &signatures {
            if !seen.insert(selector(sig)) {
                return Err(format!("duplicate selector for {}", sig.name).into());
            }
        }
        Ok(signatures)
    }

    pub(super) fn artifacts(&self, code: &[u8], signatures: &[Signature]) -> Result<()> {
        let base = Path::new("out").join(&self.name);
        let abi = signatures
            .iter()
            .map(|s| {
                json!({
                    "type":"function","name":s.name,"inputs":params(&s.inputs),
                    "outputs":params(&s.outputs),"stateMutability":"view"
                })
            })
            .collect::<Vec<_>>();
        fs::write(
            base.with_extension("abi.json"),
            serde_json::to_string_pretty(&abi)?,
        )?;
        fs::write(
            base.with_extension("creation.hex"),
            evmrun::to_hex(&init_code(code)?),
        )?;
        Ok(())
    }

    pub(super) fn solidity(&self, runs: u64) -> Result<()> {
        let code = self.verify(runs)?;
        if split::Bundle::load("out", &code)?.is_some() {
            return Err("use .adder/out/Deploy.s.sol to deploy the complete bundle".into());
        }
        let base = Path::new("out").join(&self.name);
        let module = if fs::read_to_string(base.with_extension("frames"))?.is_empty() {
            "Export"
        } else {
            "Planned"
        };
        let signatures = self.abi(module)?;
        self.artifacts(&code, &signatures)?;
        if signatures.is_empty() {
            return Err("set signatures in Adder.toml or annotate dispatch! routes to generate a Solidity interface".into());
        }
        let mut name = self.name.replace('-', "_");
        if name.as_bytes()[0].is_ascii_digit() {
            name.insert(0, 'C')
        }
        name[..1].make_ascii_uppercase();
        let mut methods = String::new();
        for sig in signatures {
            let inputs = declaration(&sig.inputs, "calldata");
            let mut returns = String::new();
            if !sig.outputs.is_empty() {
                returns = format!(" returns ({})", declaration(&sig.outputs, "memory"));
            }
            methods.push_str(&format!(
                "    function {}({inputs}) external view{returns};\n",
                sig.name
            ));
        }
        let hex = evmrun::to_hex(&code);
        let digest = Sha256::digest(&code);
        let sol = format!(
            r#"// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.20;

interface I{name} {{
{methods}}}

/// @notice Deploy with new {name}() and call through I{name}.
/// @dev Lean entry {entry}, theorem Verified.bytecode
/// Runtime SHA-256 {digest:x}
contract {name} {{
    constructor() {{
        bytes memory runtime = hex"{hex}";
        assembly {{
            return(add(runtime, 32), mload(runtime))
        }}
    }}
}}
"#,
            entry = self.lean_entry(module)?
        );
        fs::write(base.with_extension("sol"), sol)?;
        println!("Exported I{name} and {name} · .adder/out/{}.sol", self.name);
        Ok(())
    }
}
