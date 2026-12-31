//! Address space of the ordered program before it is packed into accounts.
//! Relocate only recorded PUSH2 operands. Literal byte strings, including
//! zero-fill offsets, are not addresses in this program.
use super::*;

pub(super) fn widen(e: &mut Emitter<'_>, following: usize) -> Result<bool, LayoutError> {
    if !e.ordered
        || e.base != 0
        || e.calls.iter().any(|&(_, id)| id == region::NUMBER)
        || !e.rets.is_empty()
        || !e.ways.is_empty()
        || !e.refs.is_empty()
        || !e.data.is_empty()
        || !e
            .relocs
            .iter()
            .all(|r| matches!(r.kind, RelocKind::RomTable(_)) && r.len == 3)
    {
        return Ok(false);
    }
    let mut size = e.code.len() + following;
    let mut tables = HashSet::new();
    for r in &e.relocs {
        if let RelocKind::RomTable(t) = r.kind {
            if tables.insert(t) {
                let words = e.low.tables.get(t).ok_or("missing ordered table")?;
                size += words.len() * rom_width(words);
            }
        }
    }
    if size <= 65536 {
        return Ok(false);
    }
    let mut sites: Vec<usize> = e
        .fixups
        .iter()
        .map(|&(at, _)| at - 1)
        .chain(e.calls.iter().map(|&(at, _)| at - 1))
        .chain(e.relocs.iter().map(|r| r.at))
        .collect();
    sites.sort_unstable();
    if size + sites.len() > 1 << 24 {
        return Err("ordered program exceeds PUSH3".into());
    }
    let moved = |pc| pc + sites.partition_point(|&at| at < pc);
    let mut code = Vec::with_capacity(e.code.len() + sites.len());
    let mut from = 0;
    for &at in &sites {
        if at < from || e.code.get(at) != Some(&0x61) || at + 3 > e.code.len() {
            return Err("invalid ordered relocation".into());
        }
        code.extend_from_slice(&e.code[from..at]);
        code.extend([0x62, 0, 0, 0]);
        from = at + 3;
    }
    code.extend_from_slice(&e.code[from..]);
    for pc in &mut e.labels {
        if *pc != usize::MAX {
            *pc = moved(*pc);
        }
    }
    for (at, _) in e.fixups.iter_mut().chain(&mut e.calls) {
        *at = moved(*at - 1) + 1;
    }
    for r in &mut e.relocs {
        r.at = moved(r.at);
        r.len = 4;
    }
    for (at, _) in &mut e.marks {
        *at = moved(*at);
    }
    for (at, _) in &mut e.loops_at {
        *at = moved(*at);
    }
    // Heat still holds label indices. Layout resolves them through the
    // relocated label table once it has selected the final loop heads.
    e.code = code;
    Ok(true)
}

/// A call in the ordered caller can use PUSH3 while a nested call
/// in a separately emitted frame still uses PUSH2. The relocation
/// points to the first operand byte in either case.
pub(super) fn operand(code: &[u8], at: usize) -> Option<std::ops::Range<usize>> {
    let width = match code.get(at.checked_sub(1)?)? {
        0x61 => 2,
        0x62 => 3,
        _ => return None,
    };
    let end = at.checked_add(width)?;
    (end <= code.len()).then_some(at..end)
}

/// Return the target and the PC immediately following the operand.
pub(super) fn target(code: &[u8], at: usize) -> Option<(usize, usize)> {
    let bytes = operand(code, at)?;
    let end = bytes.end;
    Some((code[bytes].iter().fold(0usize, |n, &b| (n << 8) | usize::from(b)), end))
}

pub(super) fn patch(code: &mut [u8], at: usize, target: usize) -> Result<(), &'static str> {
    let bytes = operand(code, at).ok_or("invalid procedure relocation")?;
    let width = bytes.len();
    if target >= 1 << (8 * width) {
        return Err("procedure address exceeds operand width");
    }
    code[bytes].copy_from_slice(&target.to_be_bytes()[size_of::<usize>() - width..]);
    Ok(())
}
