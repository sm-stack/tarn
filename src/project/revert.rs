//! Test-time decoding only. Keep the raw bytes and actual REVERT PC even
//! when metadata is absent, ambiguous or inconsistent with the payload.
use super::*;
use adder::pack::Signature;
use ruint::aliases::U256;

pub(super) fn errors(source: &str) -> Result<Vec<Signature>> {
    let mut errors = vec![];
    for row in source.lines() {
        let mut parts = row.splitn(4, ' ');
        if parts.nth(1) != Some("abiError") {
            continue;
        }
        let id: u32 = parts.next().ok_or("missing error selector")?.parse()?;
        let sig = Signature::parse(parts.next().ok_or("missing error declaration")?)?;
        if deploy::selector(&sig) != id.to_be_bytes() {
            return Err(format!("wrong selector for {}", sig.name).into());
        }
        errors.push(sig);
    }
    Ok(errors)
}

fn decode(data: &[u8], errors: &[Signature]) -> Option<String> {
    let (id, payload) = data.split_at_checked(4)?;
    let mut matches = errors.iter().filter(|sig| deploy::selector(sig) == id);
    let Some(sig) = matches.next() else {
        return match id {
            [0x4e, 0x48, 0x7b, 0x71] if payload.len() == 32 => {
                Some(format!("Panic(0x{:x})", U256::from_be_slice(payload)))
            }
            [0x08, 0xc3, 0x79, 0xa0] if payload.len() >= 64 => {
                let offset = U256::from_be_slice(&payload[..32]);
                let n = usize::try_from(U256::from_be_slice(&payload[32..64])).ok()?;
                let tail = &payload[64..];
                let (msg, padding) = tail.split_at_checked(n)?;
                if offset != U256::from(32)
                    || tail.len() % 32 != 0
                    || padding.len() >= 32
                    || padding.iter().any(|&b| b != 0)
                {
                    return None;
                }
                Some(format!("Error({:?})", std::str::from_utf8(msg).ok()?))
            }
            _ => None,
        };
    };
    if matches.next().is_some() || payload.len() != sig.inputs.len() * 32 {
        return None;
    }
    let mut args = vec![];
    for (p, word) in sig.inputs.iter().zip(payload.chunks_exact(32)) {
        let value = match p.ty.text().as_str() {
            "uint256" => U256::from_be_slice(word).to_string(),
            ty if ty.starts_with("int") => {
                let bits = ty[3..].parse::<usize>().ok()?;
                let start = 32 - bits / 8;
                let negative = word[start] & 0x80 != 0;
                let fill = if negative { 0xff } else { 0 };
                if word[..start].iter().any(|&b| b != fill) {
                    return None;
                }
                let n = U256::from_be_slice(word);
                if negative { format!("-{}", n.wrapping_neg()) } else { n.to_string() }
            }
            "bytes32" => format!("0x{}", evmrun::to_hex(word)),
            "address" if word[..12] == [0; 12] => format!("0x{}", evmrun::to_hex(&word[12..])),
            _ => return None,
        };
        args.push(format!("{}={value}", p.name));
    }
    Some(format!("{}({})", sig.name, args.join(", ")))
}

pub(super) struct Trace {
    source: String,
    errors: Vec<Signature>,
    entry: String,
}

impl Trace {
    pub(super) fn load(entry: &str) -> Result<Self> {
        let source = fs::read_to_string("Export.source")?;
        Ok(Self {
            errors: errors(&source)?,
            source,
            entry: entry.into(),
        })
    }

    pub(super) fn render(
        &self,
        data: &[u8],
        out: &evmrun::Outcome,
        profile: &evmrun::Profile,
    ) -> String {
        let id = |bs: &[u8]| Some(u32::from_be_bytes(bs.get(..4)?.try_into().ok()?));
        let mut entry = self.entry.clone();
        let mut sites = std::collections::BTreeSet::new();
        let mut guards = vec![];
        for row in self.source.lines() {
            let mut fields = row.splitn(6, ' ');
            let (Some(scope), Some(op), Some(at), Some(value)) =
                (fields.next(), fields.next(), fields.next(), fields.next())
            else {
                continue;
            };
            match op {
                "abi" if value.parse::<u32>().is_ok_and(|n| Some(n) == id(data)) => {
                    if let Some((name, _)) = fields.nth(1).and_then(|s| s.split_once('(')) {
                        entry = format!("{name} at {at}");
                    }
                }
                "error"
                    if value
                        .parse::<u32>()
                        .is_ok_and(|n| Some(n) == id(&out.output)) =>
                {
                    sites.insert(format!("{scope} at {at}"));
                }
                "site.require" if out.output.is_empty() => guards.push((value, at)),
                _ => {}
            }
        }
        let mut text = format!("\n    {entry}");
        if let Some(name) = decode(&out.output, &self.errors) {
            text += &format!(" → {name}");
        } else if out.output.is_empty() {
            text += " → empty revert";
            for (function, at) in guards {
                if function.rsplit('.').next() == entry.split_whitespace().next() {
                    sites.insert(format!("require! at {at}"));
                }
            }
        } else {
            text += " → revert";
        }
        if let Some((pc, 0xfd, _)) = profile.steps.last() {
            text += &format!(" (REVERT pc=0x{pc:x})");
        }
        if !sites.is_empty() {
            text += &format!(
                "\n    possible source: {}",
                sites.into_iter().collect::<Vec<_>>().join(", ")
            );
        }
        text
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn standard_string_and_address_padding() {
        let mut data = evmrun::from_hex("08c379a0");
        data.extend(U256::from(32).to_be_bytes::<32>());
        data.extend(U256::from(3).to_be_bytes::<32>());
        data.extend(b"bad");
        data.extend([0; 29]);
        assert_eq!(decode(&data, &[]).as_deref(), Some(r#"Error("bad")"#));
        *data.last_mut().unwrap() = 1;
        assert!(decode(&data, &[]).is_none());

        let sig = Signature::parse("Denied(address sender)").unwrap();
        let mut data = deploy::selector(&sig).to_vec();
        data.extend([0; 12]);
        data.extend([0xab; 20]);
        let errors = [sig];
        assert_eq!(
            decode(&data, &errors).unwrap(),
            format!("Denied(sender=0x{})", "ab".repeat(20))
        );
        data[4] = 1;
        assert!(decode(&data, &errors).is_none());
    }

    #[test]
    fn signed_errors_require_canonical_extension() {
        let sig = Signature::parse("Range(int8 low,int256 high)").unwrap();
        let mut data = deploy::selector(&sig).to_vec();
        data.extend([0xff; 31]);
        data.push(0x80);
        data.extend(U256::from(42).to_be_bytes::<32>());
        let errors = [sig];
        assert_eq!(decode(&data, &errors).unwrap(), "Range(low=-128, high=42)");
        data[4] = 0;
        assert!(decode(&data, &errors).is_none());
    }

    #[test]
    fn exact_custom_payload_and_fallbacks() {
        let row = "InvalidNode abiError 1841499924 InvalidNode(uint256 index,bytes32 got)";
        let sigs = errors(row).unwrap();
        let mut data = evmrun::from_hex("6dc30f14");
        data.extend(U256::from(3).to_be_bytes::<32>());
        data.extend([0xab; 32]);
        assert_eq!(
            decode(&data, &sigs).unwrap(),
            format!("InvalidNode(index=3, got=0x{})", "ab".repeat(32))
        );
        assert!(decode(&data, &errors(&format!("{row}\n{row}")).unwrap()).is_none());
        assert!(decode(&data[..67], &sigs).is_none());
        assert!(decode(&data[..2], &sigs).is_none());
        assert!(errors(&row.replace("1841499924", "0")).is_err());
        let mut panic = evmrun::from_hex("4e487b71");
        panic.extend(U256::from(17).to_be_bytes::<32>());
        assert_eq!(decode(&panic, &[]).unwrap(), "Panic(0x11)");
    }
}
