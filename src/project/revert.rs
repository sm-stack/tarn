//! The name and the arguments of what a call reverted with. Bytes that are
//! no whole encoding of one known error stay bytes. Where it reverted is
//! `backtrace.rs`.
use super::*;
use tarn::pack::Signature;
use ruint::aliases::U256;

pub(super) fn errors(source: &str) -> Result<Vec<Signature>> {
    let mut errors = vec![];
    let mut named = std::collections::HashSet::new();
    for row in source.lines() {
        let mut parts = row.splitn(4, ' ');
        let declaration = parts.next().unwrap_or_default();
        if parts.next() != Some("abiError") {
            continue;
        }
        let id: u32 = parts.next().ok_or("missing error selector")?.parse()?;
        let spelling = parts.next().ok_or("missing error declaration")?;
        let sig = Signature::parse(spelling)?;
        if deploy::selector(&sig) != id.to_be_bytes() {
            return Err(format!("wrong selector for {}", sig.name).into());
        }
        // TxSpans appends the plain Tx registry to the named ABI rows.
        // Pair only a single plain spelling of the same Lean declaration.
        // Independent declarations and selector collisions stay ambiguous.
        let plain = backtrace::plain(&sig);
        if spelling != plain {
            named.insert((declaration, plain));
        } else if named.remove(&(declaration, plain)) {
            continue;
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
            ty if ty.starts_with("uint") => {
                let n = U256::from_be_slice(word);
                if n.bit_len() > ty[4..].parse().ok()? { return None }
                n.to_string()
            }
            "bool" if word[..31] == [0; 31] && word[31] < 2 => (word[31] == 1).to_string(),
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
            ty if ty.starts_with("bytes") => {
                let (kept, rest) = word.split_at(ty[5..].parse().ok().filter(|n| *n <= 32)?);
                if rest.iter().any(|&b| b != 0) { return None }
                format!("0x{}", evmrun::to_hex(kept))
            }
            "address" if word[..12] == [0; 12] => format!("0x{}", evmrun::to_hex(&word[12..])),
            _ => return None,
        };
        args.push(format!("{}={value}", p.name));
    }
    Some(format!("{}({})", sig.name, args.join(", ")))
}

/// What a revert says, for a person: its error with the arguments, or the
/// bytes where they have no known name.
pub(super) fn says(data: &[u8], errors: &[Signature]) -> String {
    if data.is_empty() {
        return "no data".into();
    }
    let Some(text) = decode(data, errors) else { return format!("0x{}", evmrun::to_hex(data)) };
    let code = data.strip_prefix(&[0x4e, 0x48, 0x7b, 0x71]).map(U256::from_be_slice).and_then(|n| u8::try_from(n).ok());
    let why = match code {
        Some(0x01) => "assertion failed",
        Some(0x11) => "arithmetic overflow or underflow",
        Some(0x12) => "division or remainder by zero",
        Some(0x21) => "no value of the enum",
        Some(0x22) => "badly encoded storage bytes",
        Some(0x31) => "pop of an empty array",
        Some(0x32) => "array index out of bounds",
        Some(0x41) => "too much memory",
        Some(0x51) => "call of an uninitialized function",
        _ => return text,
    };
    format!("{text}, {why}")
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
        let plain = "InvalidNode abiError 1841499924 InvalidNode(uint256,bytes32)";
        let both = errors(&format!("{row}\n{plain}")).unwrap();
        assert_eq!(decode(&data, &both), decode(&data, &sigs));
        assert!(decode(&data, &errors(&format!("{row}\nOther.{plain}")).unwrap()).is_none());
        assert!(decode(&data, &errors(&format!("{row}\n{row}")).unwrap()).is_none());
        assert!(decode(&data[..67], &sigs).is_none());
        assert!(decode(&data[..2], &sigs).is_none());
        assert!(errors(&row.replace("1841499924", "0")).is_err());
        let mut panic = evmrun::from_hex("4e487b71");
        panic.extend(U256::from(17).to_be_bytes::<32>());
        assert_eq!(decode(&panic, &[]).unwrap(), "Panic(0x11)");
        assert_eq!(says(&panic, &[]), "Panic(0x11), arithmetic overflow or underflow");
        assert_eq!((says(&[], &[]), says(&[1, 2], &[])), ("no data".into(), "0x0102".into()));
    }

    #[test]
    fn narrow_arguments_are_read_only_if_they_fit() {
        let sig = Signature::parse("Low(uint128 fee,bool open,bytes4 tag)").unwrap();
        let mut data = deploy::selector(&sig).to_vec();
        for word in [U256::from(9), U256::from(1), U256::from(0xabcdef01u32) << 224] {
            data.extend(word.to_be_bytes::<32>());
        }
        let errors = [sig];
        assert_eq!(decode(&data, &errors).unwrap(), "Low(fee=9, open=true, tag=0xabcdef01)");
        for at in [4, 4 + 32, 4 + 64 + 31] {
            let mut wide = data.clone();
            wide[at] = 1;
            assert!(decode(&wide, &errors).is_none(), "byte {at}");
        }
    }
}
