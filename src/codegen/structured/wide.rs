//! Address space of the ordered program before it is packed into accounts.
//! Relocate only recorded PUSH2 operands. Literal byte strings, including
//! zero-fill offsets, are not addresses in this program.
use super::*;

pub(super) fn widen(e: &mut Emitter<'_>, following: usize) -> Result<bool, LayoutError> {
    if !e.ordered
        || e.base != 0
        || e.calls.iter().any(|&(_, id)| region::arity(id).is_some())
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
    let code = expand(&e.code, &sites)?;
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

fn expand(original: &[u8], sites: &[usize]) -> Result<Vec<u8>, LayoutError> {
    let mut code = Vec::with_capacity(original.len() + sites.len());
    let mut from = 0;
    for &at in sites {
        if at < from || original.get(at) != Some(&0x61) || at + 3 > original.len() {
            return Err("invalid ordered relocation".into());
        }
        code.extend_from_slice(&original[from..at]);
        code.extend([0x62, 0, 0, 0]);
        from = at + 3;
    }
    code.extend_from_slice(&original[from..]);
    Ok(code)
}

/// A child is originally emitted at zero. Once the caller and preceding
/// siblings have been placed, its own local return addresses and nested
/// call targets may no longer fit in two bytes. Translate the local PCs
/// first. The ordinary linker then adds the frame base exactly once.
pub(super) fn widen_frame(frame: &mut Structured, base: usize) -> Result<(), LayoutError> {
    if frame.wide_offsets || (base + frame.code.len() <= 65536 && frame.refs.is_empty()) {
        return Ok(());
    }
    let mut sites: Vec<_> = frame.jumps.iter().copied()
        .chain(frame.calls.iter().map(|c| c.0))
        .chain(frame.refs.iter().map(|r| r.0))
        .map(|at| at.checked_sub(1).ok_or("invalid frame operand"))
        .collect::<Result<_, _>>()?;
    if sites.is_empty() { return Ok(()); }
    if !frame.thin.is_empty() || !frame.rom.is_empty() || !frame.relocs.is_empty()
        || frame.marks.iter().any(|(_, mark)| matches!(mark, Mark::Ways(_))) {
        return Err("unsupported wide procedure relocation".into());
    }
    sites.sort_unstable();
    if base + frame.code.len() + sites.len() > 1 << 24 {
        return Err("ordered program exceeds PUSH3".into());
    }
    let moved = |pc| pc + sites.partition_point(|&at| at < pc);
    let operand_at = |at| moved(at - 1) + 1;
    let mut code = expand(&frame.code, &sites)?;
    for at in &mut frame.jumps {
        let (dest, _) = target(&frame.code, *at).ok_or("invalid frame jump")?;
        *at = operand_at(*at);
        patch(&mut code, *at, moved(dest))?;
    }
    for (at, _) in frame.calls.iter_mut().chain(&mut frame.refs) {
        *at = operand_at(*at);
    }
    frame.heat.relocate(moved);
    frame.loops_at.iter_mut().for_each(|l| l.0 = moved(l.0));
    frame.marks.iter_mut().for_each(|m| m.0 = moved(m.0));
    frame.methods.iter_mut().filter_map(|m| m.entry.as_mut()).for_each(|at| *at = moved(*at));
    frame.code = code;
    frame.wide_offsets = true;
    Ok(())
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
