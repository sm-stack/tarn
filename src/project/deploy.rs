use super::*;
use tarn::pack::{init_code, Param, Signature};
use serde_json::json;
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

#[cfg(test)]
mod tests {
    use super::*;
    use evmrun::{create2_address, World, PROXY};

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
