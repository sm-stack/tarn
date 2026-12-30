//! Address space of the ordered program before it is packed into accounts.
//! Relocate only recorded PUSH2 operands. Literal byte strings, including
//! zero-fill offsets, are not addresses in this program.
use super::*;

pub(super) fn widen(e: &mut Emitter<'_>) -> Result<bool, LayoutError> {
    if !e.ordered
        || e.base != 0
        || !e.calls.is_empty()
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
    let mut size = e.code.len();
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
    for (at, _) in &mut e.fixups {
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
    e.code = code;
    Ok(true)
}
