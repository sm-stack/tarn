use super::*;

/// Assign temporary table numbers only to reads that survive lowering. The
/// same table in two functions or turns shares one packed byte string.
pub(super) fn place_rom(low: &mut Lowered, offsets: &mut HashMap<Vec<U256>, usize>, data: &mut Vec<Vec<u8>>) -> Result<(), String> {
    for op in &mut low.ops {
        if let LOp::Rom(t, _, _, off) = op {
            let table = low.tables.get(*t as usize).ok_or("missing ROM table")?;
            if let Some(&at) = offsets.get(table) {
                *off = at;
                continue;
            }
            let width = rom_width(table);
            if table.len() > 65536 / width || data.len() > u16::MAX as usize {
                return Err("literal array data is beyond PUSH2".into());
            }
            *off = data.len();
            offsets.insert(table.clone(), *off);
            let mut bytes = Vec::with_capacity(width * table.len());
            for word in table {
                bytes.extend_from_slice(&word.to_be_bytes::<32>()[32 - width..]);
            }
            data.push(bytes);
        }
    }
    for lp in &mut low.loops {
        place_rom(&mut lp.body, offsets, data)?;
    }
    Ok(())
}

/// The tables that an ordered frame reads, right behind its code: each once,
/// whole, before the image and the words that follow a deployed runtime.
pub(super) fn append_tables(built: &mut Structured, low: &Lowered) -> Result<(), String> {
    let tables = &low.tables;
    let framed = super::super::ops::framed_tables(low);
    let mut places: HashMap<usize, usize> = HashMap::new();
    for site in &built.relocs {
        let RelocKind::RomTable(t) = site.kind else { continue };
        if places.contains_key(&t) { continue; }
        let table = tables.get(t).ok_or("missing table")?;
        let width = rom_width(table);
        places.insert(t, built.data.len() + usize::from(framed));
        for word in table {
            if framed { built.data.push(0x5f + width as u8); }
            built.data.extend(&word.to_be_bytes::<32>()[32 - width..]);
        }
        // Complete the final stride, just as the next PUSH does inside the table.
        if framed { built.data.push(0); }
    }
    built.exact |= !places.is_empty();
    let end = built.data.len();
    for site in &mut built.relocs {
        site.kind = match site.kind {
            RelocKind::RomTable(t) => RelocKind::CodeEnd(places[&t]),
            RelocKind::CodeEnd(offset) => RelocKind::CodeEnd(end + offset),
            kind => kind,
        };
    }
    Ok(())
}

/// Pool only surviving runs. Move image references past the appended data,
/// leaving existing table references relative to their original bases.
pub(super) fn append_runs(built: &mut Structured, low: &Lowered) -> Result<(), String> {
    let start = built.data.len();
    let mut offsets = HashMap::new();
    for site in &built.relocs {
        let RelocKind::InputRun { node, first, count } = site.kind else { continue };
        let Some(LOp::Effect(_, xs, _)) = low.ops.get(node) else { return Err("missing input run".into()) };
        let mut bytes = Vec::with_capacity(32 * count);
        for &id in xs.words().get(first..first + count).ok_or("bad input range")? {
            let LOp::Num(v) = low.ops[id as usize] else { return Err("nonliteral input run".into()) };
            bytes.extend(v.to_be_bytes::<32>());
        }
        let at = built.data.windows(bytes.len()).position(|w| w == bytes).unwrap_or_else(|| {
            let base = built.data.len();
            built.data.extend(bytes);
            base
        });
        offsets.insert(site.kind, at);
    }
    if offsets.is_empty() { return Ok(()); }
    built.exact = true;
    for site in &mut built.relocs {
        site.kind = match site.kind {
            RelocKind::InputRun { .. } => RelocKind::CodeEnd(offsets[&site.kind]),
            RelocKind::CodeEnd(k) if k >= start => RelocKind::CodeEnd(k + built.data.len() - start),
            other => other,
        };
    }
    Ok(())
}

pub(super) const COPY_PROLOGUE: [u8; 4] = [0x5b, 0x92, 0x91, 0x90];
pub(super) const COPY_EPILOGUE: [u8; 2] = [0x90, 0x56];

/// All sites refer to final instruction positions. Never infer provenance
/// from bytes: even an entire routine can occur in literal data.
pub(super) fn link_rom(built: &mut Structured, data: Vec<Vec<u8>>, base: usize, external: bool) -> Result<(), String> {
    let code = &mut built.code;
    let copies = built.relocs.iter().filter(|site| site.kind == RelocKind::CallCopy).count();
    let entry = code.len();
    if copies != 0 {
        if built.objects { return Err("shared copy requires a single runtime".into()); }
        let target = base.checked_add(entry).ok_or("copy entry overflow")?;
        u16::try_from(target).map_err(|_| "copy entry exceeds PUSH2")?;
        code.extend(COPY_PROLOGUE);
        built.relocs.push(RelocSite { at: code.len(), len: COPY_WORDS.len(), kind: RelocKind::CopyWords, frame: 0 });
        code.extend(COPY_WORDS);
        code.extend(COPY_EPILOGUE);
        built.plan.lines_mut().push(PlanLine::Raw(format!("TRANSFER {target} {copies}")));
    }
    let data_len = built.data.len() + if external { 0 } else { data.iter().map(Vec::len).sum::<usize>() };
    if !built.objects && base.saturating_add(code.len()).saturating_add(data_len) > 65536
        && !built.wide_offsets {
        return Err(format!("layout beyond PUSH2 at {base} ({} code bytes, {data_len} data bytes)", code.len()));
    }
    // place_rom already deduplicated the tables across every body.
    // Keep the complete last entry, including any low zero bytes.
    let mut offsets = Vec::new();
    let mut address = [0; 20];
    if external && !data.is_empty() {
        built.external_rom.push(0x00);
        for table in &data {
            offsets.push(built.external_rom.len());
            built.external_rom.extend(table);
        }
        let init = crate::pack::init_code(&built.external_rom)?;
        address.copy_from_slice(evmrun::create2_address(evmrun::PROXY, &[0; 32], &init).as_slice());
    }
    if !external { built.rom = data.into_iter().map(|bytes| (bytes, Vec::new())).collect(); }
    for &RelocSite { at, len, kind, frame } in &built.relocs {
        let bytes = code.get_mut(at..at.saturating_add(len)).ok_or("invalid relocation span")?;
        let origin = if built.objects { at.checked_sub(frame).ok_or("invalid frame offset")? } else { at };
        let mut patch = |site: usize, target: usize| -> Result<(), String> {
            let value = u16::try_from(target).map_err(|_| "relocation exceeds PUSH2")?;
            bytes.get_mut(site..site+2).ok_or("invalid PUSH2 relocation")?.copy_from_slice(&value.to_be_bytes());
            Ok(())
        };
        match kind {
            RelocKind::InputRun { .. } => return Err("unlinked input run".into()),
            RelocKind::CallCopy => {
                patch(1, base + at + 7)?;
                patch(4, base + entry)?;
            }
            RelocKind::PackLow | RelocKind::CopyWords | RelocKind::Closed { .. } => {
                if kind == RelocKind::PackLow {
                    built.loops_at.push((at + 34, 63));
                } else if kind == RelocKind::CopyWords {
                    built.loops_at.push((at + 36, 50));
                    built.marks.push((at + 4, Mark::Side(0, 113)));
                }
                for (site, target) in jumps(kind) {
                    if built.objects { built.jumps.push(at + site); }
                    patch(site, base.saturating_add(origin + target))?;
                }
            }
            RelocKind::ExternalRom(id) => {
                patch(1, *offsets.get(id).ok_or("invalid external table relocation")?)?;
                bytes.get_mut(11..31).ok_or("invalid address relocation")?.copy_from_slice(&address);
            }
            RelocKind::RomTable(id) => {
                built.rom.get_mut(id).ok_or("invalid literal array relocation")?.1.push(at + 1);
            }
            RelocKind::CodeEnd(offset) => built.refs.push((at + 1, offset)),
            RelocKind::SwitchTable => {} // Resolved with the enclosing frame's labels.
        }
    }
    if built.objects {
        // A ROM can be referenced from independently deployed modules.
        // Give each relocation its own payload in the object archive.
        for (bytes, sites) in built.rom.drain(..) {
            for site in sites {
                built.refs.push((site, built.data.len()));
                built.data.extend(&bytes);
            }
        }
    }
    Ok(())
}

pub(super) fn jumps(kind: RelocKind) -> Vec<(usize, usize)> {
    match kind {
        RelocKind::PackLow => vec![(7, 26), (32, 10)],
        RelocKind::CopyWords => vec![(2, 11), (8, 40), (34, 19)],
        RelocKind::Closed { wide, room } => {
            let extra = if wide { 4 } else { 0 };
            vec![(17 + extra, 23 + extra + room)]
        }
        _ => vec![],
    }
}

/// Move only disjoint full-word stores to the end of input staging.
/// The checker replays the copy from the linked runtime, then checks
/// all arguments, including the dynamic words already in memory.
pub(super) fn stage_runs(low: &Lowered, ops: &mut [Vec<Op>], opt: &Options, heat: &Heat) {
    use crate::graph::Effect::{Closed, Probe};
    use crate::codegen::{schedule::input_word, objective::Residency};
    for (node, block) in ops.iter_mut().enumerate() {
        let LOp::Effect(call @ (Closed(_) | Probe(..)), args, _) = low.ops[node] else { continue };
        let base = if matches!(call, Probe(..)) { 128 } else { 0 };
        let xs = args.words();
        let price = Options { runs: heat.runs(opt.runs, node), ..*opt };
        let price = Residency(&price);
        let Some(end) = block.iter().position(|op| op.result == Some(node as u32)) else { continue };
        let mut copies = Vec::new();
        let mut i = 0;
        while i < end {
            let Some((_, at)) = input_word(&block[i]) else { i += 1; continue };
            let Some(offset) = at.checked_sub(base) else { i += 1; continue };
            let first = offset / 32;
            let mut j = i;
            let mut inline = 0;
            while j < end && input_word(&block[j]).is_some_and(|(v, a)| v & IMM != 0 && a == at + 32 * (j - i))
                && xs.get(first + j - i).is_some_and(|&id| matches!(low.ops[id as usize], LOp::Num(_))) {
                inline += price.make(&block[j]);
                j += 1;
            }
            let count = j - i;
            let gas = 12 + 3 * count as u32;
            if count > 1 && at <= 65535 && count <= 65535 / 32 && price.price(10 + 32 * count, gas.into()) < inline {
                let [a, b] = (at as u16).to_be_bytes();
                let [h, l] = ((count * 32) as u16).to_be_bytes();
                let mut copy = block[i].clone();
                copy.req.clear();
                copy.imms.clear();
                copy.places.clear();
                copy.tail = vec![0x61,h,l,0x61,0,0,0x61,a,b,0x39];
                copy.relocate(RelocKind::InputRun { node, first, count }, 3, 3);
                copy.gas = gas;
                copies.push((i..j, copy));
            }
            i = j.max(i + 1);
        }
        for (range, _) in copies.iter().rev() { block.drain(range.clone()); }
        if !copies.is_empty() {
            let pos = block.iter().position(|op| op.result == Some(node as u32)).unwrap();
            block.splice(pos..pos, copies.into_iter().map(|(_, op)| op));
        }
    }
}

/// Only a straight turn has a single immutable interval on every back
/// edge. A buffer, a second table or another effect keeps per-read copies.
#[derive(Clone, Copy)]
pub(super) struct Cache {
    pub table: usize,
    pub dst: usize,
    pub len: usize,
}

pub(super) fn cache_tables(low: &Lowered, ops: &mut [Vec<Op>], opt: &Options, heat: &Heat,
    turns: &HashMap<usize, crate::codegen::builder::Turns>) -> HashMap<usize, Cache> {
    use crate::graph::Effect::{Carry, Data, Next};
    use crate::codegen::objective::Residency;
    let mut cached = HashMap::new();
    let dst = (opt.kept_from + 32 * opt.places).max(32);
    'heads: for (&head, turn) in turns {
        let trips = heat.trips(head);
        if trips <= 1 || heat.heads.get(&head).is_none_or(|h| !h.parents.is_empty()) { continue; }
        let mut reads = Vec::new();
        let mut table = None;
        for &id in &turn.ops {
            match low.ops[id] {
                LOp::Effect(Data(t), ..) => {
                    if table.replace(t).is_some_and(|prev| prev != t) { continue 'heads; }
                    if !matches!(&ops[id][..], [op] if op.result == Some(id as u32) && op.call.is_some()) { continue 'heads; }
                    reads.push(id);
                }
                LOp::Effect(Carry, ..) => {}
                LOp::Effect(Next(h), ..) if h as usize == head => {}
                LOp::Effect(..) | LOp::Ite(..) => continue 'heads,
                _ => {}
            }
        }
        let Some(t) = table else { continue };
        let table = t as usize;
        let words = &low.tables[table];
        let width = rom_width(words);
        let len = width * words.len();
        if len == 0 || dst + len > u16::MAX as usize { continue; }
        let expansion = (dst + len + 32 - width).div_ceil(32) as u64;
        let copy = 12 + 3 * len.div_ceil(32) as u64 + 3 * expansion + expansion * expansion / 512;
        let by = Options { runs: heat.runs(opt.runs, head), ..*opt };
        let price = Residency(&by);
        let saved = (reads.len() as u64).saturating_mul(trips).saturating_mul(16);
        if price.price(10, copy) >= price.price(4 * reads.len(), saved) { continue; }
        for id in reads {
            let op = &mut ops[id][0];
            op.req.remove(0);
            op.imms.pop();
            op.call = None;
            let at = if width > 1 { 3 } else { 0 };
            let [hi, lo] = (dst as u16).to_be_bytes();
            op.tail.splice(at..at+8, [0x61, hi, lo, 0x01, 0x51]);
            op.gas -= 13;
        }
        cached.insert(head, Cache { table, dst, len });
    }
    cached
}
