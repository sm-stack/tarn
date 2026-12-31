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
pub(super) fn append_tables(built: &mut Structured, tables: &[Vec<U256>]) -> Result<(), String> {
    let mut places: HashMap<usize, usize> = HashMap::new();
    for site in &built.relocs {
        let RelocKind::RomTable(t) = site.kind else { continue };
        if places.contains_key(&t) { continue; }
        let table = tables.get(t).ok_or("missing table")?;
        let width = rom_width(table);
        places.insert(t, built.data.len());
        table.iter().for_each(|word| built.data.extend(&word.to_be_bytes::<32>()[32 - width..]));
    }
    built.exact = !places.is_empty();
    for site in &mut built.relocs {
        site.kind = match site.kind {
            RelocKind::RomTable(t) => RelocKind::CodeEnd(places[&t]),
            RelocKind::CodeEnd(offset) => RelocKind::CodeEnd(built.data.len() + offset),
            kind => kind,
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
