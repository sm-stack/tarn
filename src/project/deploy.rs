use super::*;
use tarn::pack::{init_code, Param, Signature};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;

// Dependencies use the canonical zero-salt proxy. Only Main's constructor
// changes, so the addresses encoded in runtime stubs stay fixed.
pub(super) fn creation(runtime: &[u8], dependencies: &[&[u8]]) -> Result<Vec<u8>> {
    if dependencies.is_empty() {
        return Ok(init_code(runtime)?);
    }
    if runtime.len() > CODE_LIMIT {
        return Err("runtime exceeds EIP-170 limit".into());
    }
    let mut init = Vec::new();
    for code in dependencies {
        if code.is_empty() {
            return Err("cannot pin an empty dependency".into());
        }
        let addr = evmrun::create2_address(evmrun::PROXY, &[0; 32], &init_code(code)?);
        init.push(0x73); // PUSH20
        init.extend(addr.as_slice());
        init.extend([0x3f, 0x7f]); // EXTCODEHASH PUSH32
        init.extend(evmrun::keccak(code));
        init.extend([0x14, 0x61]); // EQ PUSH2
        let ok = u16::try_from(init.len() + 6)?;
        init.extend(ok.to_be_bytes());
        init.extend([0x57, 0x5f, 0x5f, 0xfd, 0x5b]); // JUMPI PUSH0 PUSH0 REVERT JUMPDEST
    }
    // PUSH2 length, DUP1, PUSH2 offset, PUSH0, CODECOPY, PUSH0, RETURN.
    let offset = u16::try_from(init.len() + 11)?;
    if usize::from(offset) + runtime.len() > 2 * CODE_LIMIT {
        return Err("guarded initcode exceeds EIP-3860 limit".into());
    }
    init.push(0x61);
    init.extend((runtime.len() as u16).to_be_bytes());
    init.extend([0x80, 0x61]);
    init.extend(offset.to_be_bytes());
    init.extend([0x5f, 0x39, 0x5f, 0xf3]);
    init.extend(runtime);
    Ok(init)
}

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
        .map(|p| {
            use tarn::pack::Type;
            let mut base = &p.ty;
            while let Type::Array(inner, _) = base { base = inner; }
            let ty = p.ty.text();
            if let Type::Tuple(fields) = base {
                let suffix = &ty[base.text().len()..];
                json!({"name":p.name, "type":format!("tuple{suffix}"), "components":params(fields)})
            } else {
                json!({"name":p.name, "type":ty})
            }
        })
        .collect()
}

fn declaration(ps: &[Param], place: &str) -> String {
    ps.iter()
        .map(|p| format!("{} {}", p.ty.declared(place), p.name))
        .collect::<Vec<_>>()
        .join(", ")
}

pub(super) fn abi_json(signatures: &[Signature]) -> Vec<serde_json::Value> {
    signatures
        .iter()
        .map(|s| {
            json!({
                "type":"function","name":s.name,"inputs":params(&s.inputs),
                "outputs":params(&s.outputs),"stateMutability":"view"
            })
        })
        .collect::<Vec<_>>()
}

impl Project {
    pub(super) fn abi(&self, module: &str) -> Result<Vec<Signature>> {
        let mut signatures = vec![];
        let mut seen = BTreeSet::new();
        let source = fs::read_to_string(format!("{module}.source"))?;
        let wrapper = spans::wrapper(&source);
        if let Some(name) = wrapper {
            if name != self.entry && name != format!("{}.entry", self.entry) {
                return Err(format!("ABI wrapper {name} does not match entry {}", self.entry).into());
            }
        }
        for line in source.lines() {
            let mut fields = line.splitn(6, ' ');
            let scope = fields.next();
            // Inline dispatchers can live in helpers. A contract owns exactly its wrapper's rows.
            if fields.next() != Some("abi") || (wrapper.is_some() && scope != wrapper) {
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
            if let Some(name) = wrapper {
                return Err(format!("missing ABI routes for {name}").into());
            }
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

    pub(super) fn artifacts(
        &self,
        module: &str,
        code: &[u8],
        signatures: &[Signature],
        dependencies: &[&[u8]],
    ) -> Result<()> {
        let base = Path::new("../out").join(&self.name);
        let mut abi = abi_json(signatures);
        for sig in revert::errors(&fs::read_to_string(format!("{module}.source"))?)? {
            abi.push(json!({"type":"error", "name":sig.name, "inputs":params(&sig.inputs)}));
        }
        // The names of the files in `out/`. A bundle's satellites are deployed
        // from the last to the first, and a ROM is a dependency on its own.
        let names: Vec<_> = if self.rom("../out")?.is_some() {
            vec!["rom".to_owned()]
        } else {
            (0..dependencies.len()).rev().map(|i| format!("sat_{i}")).collect()
        };
        write_new(base.with_extension("abi.json"), serde_json::to_string_pretty(&abi)?)?;
        let init = base.with_extension("creation.hex");
        if code.len() > CODE_LIMIT {
            // Built with --allow-oversize. Nothing written here deploys it.
            foundry::interface_only(&self.name, &abi)?;
            if init.exists() {
                fs::remove_file(init)?;
            }
            return Ok(());
        }
        foundry::emit(&self.name, &abi, code, dependencies, &names)?;
        write_new(init, evmrun::to_hex(&creation(code, dependencies)?))
    }

    /// Write a contract that deploys the proved `code` of `out/`, where one
    /// contract can and has an interface.
    pub(super) fn solidity(&self, code: &[u8]) -> Result<()> {
        if self.rom("../out")?.is_some() || split::Bundle::load("../out", code)?.is_some() {
            println!("  Deploy the bundle with out/{}Deploy.sol or tarn deploy", foundry::contract_name(&self.name));
            return Ok(());
        }
        let base = Path::new("../out").join(&self.name);
        let module = ExportPlan::load(&base)?.module();
        let signatures = self.abi(module)?;
        self.artifacts(module, code, &signatures, &[])?;
        if code.len() > CODE_LIMIT {
            println!("  {}", foundry::OVERSIZE);
            return Ok(());
        }
        if signatures.is_empty() {
            println!("  No Solidity contract: set signatures in Tarn.toml or annotate the routes of dispatch! for its interface");
            return Ok(());
        }
        let name = foundry::contract_name(&self.name);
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
        let hex = evmrun::to_hex(code);
        let digest = Sha256::digest(code);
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
        write_new(base.with_extension("sol"), sol)?;
        println!("Exported I{name} and {name} · out/{}.sol", self.name);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use evmrun::{create2_address, World, PROXY};

    #[test]
    fn wrapper_selects_only_its_own_abi_rows() {
        let tmp = tempfile::tempdir().unwrap();
        let module = tmp.path().join("Export");
        let source = module.with_extension("source");
        let project = Project::parse("name='sample'\nentry='App'").unwrap();
        let read = || project.abi(module.to_str().unwrap());
        let row = |scope: &str, sig: &str| {
            let id = u32::from_be_bytes(selector(&Signature::parse(sig).unwrap()));
            format!("{scope} abi src/Main.lean:1 {id} 0 {sig}\n")
        };
        let method = row("App.entry", "selected()()");
        let helper = row("helper", "other()()");
        fs::write(&source, format!("App.entry wrapper\n{helper}{method}")).unwrap();
        let abi = read().unwrap();
        assert_eq!(abi.len(), 1);
        assert_eq!(abi[0].name, "selected");
        fs::write(&source, format!("App.entry wrapper\n{helper}")).unwrap();
        assert!(read().is_err());
        fs::write(&source, format!("Other.entry wrapper\n{method}")).unwrap();
        assert!(read().is_err());
        // An inline dispatcher has no wrapper and may be defined in a helper.
        fs::write(&source, helper).unwrap();
        assert_eq!(read().unwrap()[0].name, "other");
    }

    #[test]
    fn guarded_main_requires_every_pin_and_preserves_the_runtime() {
        let salt = [0; 32];
        let code = evmrun::from_hex("602a5f5260205ff3");
        assert_eq!(creation(&code, &[]).unwrap(), init_code(&code).unwrap());
        // More than 255 bytes of guards exercise the wide CODECOPY offset.
        let pins: &[&[u8]] = &[&[0, 1], &[0, 2], &[0, 3], &[0, 4], &[0, 5]];
        let init = creation(&code, pins).unwrap();
        for (i, dependency) in pins.iter().enumerate() {
            let mut world = World::new(&[]);
            for (j, other) in pins.iter().enumerate() {
                if i != j {
                    world.create(&salt, &init_code(other).unwrap()).unwrap();
                }
            }
            let addr = create2_address(PROXY, &salt, &init_code(dependency).unwrap());
            for wrong in [None, Some(&[][..]), Some(&[0, 99][..])] {
                if let Some(bytes) = wrong {
                    world.deploy(addr, bytes);
                }
                assert!(matches!(world.create(&salt, &init), Err(e) if e.contains("reverted")));
            }
        }
        let mut world = World::new(&[]);
        for pin in pins {
            world.create(&salt, &init_code(pin).unwrap()).unwrap();
        }
        let main = world.create(&salt, &init).unwrap();
        assert_eq!(main.code, code);
        let result = world.call_at(main.at, &[]);
        let direct = World::new(&code).call(&[]);
        assert!(result.error.is_none());
        assert_eq!(result.output, direct.output);
        assert_eq!(result.gas, direct.gas);
    }
}
