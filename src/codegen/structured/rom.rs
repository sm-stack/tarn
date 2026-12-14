use super::*;

/// Assign temporary table numbers only to reads that survive lowering. The
/// same table in two functions or turns shares one packed byte string.
pub(super) fn place_rom(low: &mut Lowered, offsets: &mut HashMap<Vec<U256>, usize>, data: &mut Vec<Vec<u8>>) -> Result<(), String> {
    for op in &mut low.ops {
        if let LOp::Rom(t, _, _, off) = op {
            let table = &low.tables[*t as usize];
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

/// Recover relocation sites after scheduling, at instruction boundaries
/// only. The other CODECOPY (Pick) takes three consecutive PUSH2s.
pub(super) fn link_rom(built: &mut Structured, data: Vec<Vec<u8>>, base: usize, external: bool) -> Result<(), String> {
    let code = &mut built.code;
    let mut pc = 0;
    let mut copies = Vec::new();
    while pc < code.len() {
        if code[pc..].starts_with(&super::CALL_COPY) { copies.push(pc); }
        pc += 1 + if (0x60..=0x7f).contains(&code[pc]) { (code[pc] - 0x5f) as usize } else { 0 };
    }
    if built.objects && !copies.is_empty() {
        // This preliminary object set only communicates oversize. The
        // partition pass emits each transfer inline at its owning frame.
        return Ok(());
    }
    if !copies.is_empty() {
        let entry = code.len();
        // Move the return address below the three arguments. The inline
        // body leaves dst above it, even when the byte count is zero.
        code.extend([0x5b,0x92,0x91,0x90]);
        code.extend(super::COPY_WORDS);
        code.extend([0x90,0x56]);
        for &site in &copies {
            if let Ok(to) = u16::try_from(base + entry) {
                code[site+1..site+3].copy_from_slice(&((base + site + 7) as u16).to_be_bytes());
                code[site+4..site+6].copy_from_slice(&to.to_be_bytes());
                code[site+6] = 0x56;
            }
        }
        built.plan.push(format!("TRANSFER {} {}", base + entry, copies.len()));
    }
    let data_len = built.data.len() + if external { 0 } else { data.iter().map(Vec::len).sum::<usize>() };
    if !built.objects && base + code.len() + data_len > 65536 {
        return Err(format!("layout beyond PUSH2 at {base} ({} code bytes, {data_len} data bytes)", code.len()));
    }
    let mut starts = vec![0];
    if built.objects {
        starts.extend(built.plan.iter().filter_map(|l| l.strip_prefix("FN ")?.split_whitespace().nth(1)?.parse::<usize>().ok()));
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
    let mut at = 0;
    while at < code.len() {
        let frame = starts[starts.partition_point(|&s| s <= at) - 1];
        if let Some(&w) = code.get(at+19).filter(|&&w| (1..32).contains(&w)) {
            if code[at..].starts_with(&super::pack_low(w)) {
                for (site, target) in [(7, 26), (32, 10)] {
                    if built.objects { built.jumps.push(at+site); }
                    let pc = u16::try_from(base + at - frame + target).map_err(|_| "packed hash exceeds PUSH2")?;
                    code[at+site..at+site+2].copy_from_slice(&pc.to_be_bytes());
                }
                built.loops_at.push((at+34, 63));
            }
        }
        if code[at..].starts_with(&super::COPY_WORDS) {
            // A turn marker charges taken backedges and credits the
            // final fallthrough. This bottom-tested loop therefore has
            // a model price of two iterations (145), or 32 if empty.
            built.loops_at.push((at+36, 50));
            built.marks.push((at+4, Mark::Side(0, 113)));
            for (site, target) in [(2, 11), (8, 40), (34, 19)] {
                if built.objects { built.jumps.push(at+site); }
                let pc = u16::try_from(base + at - frame + target).map_err(|_| "copy exceeds PUSH2")?;
                code[at+site..at+site+2].copy_from_slice(&pc.to_be_bytes());
            }
        }
        if let [0x61, hi, lo, 0x01, 0x60, _, 0x90, 0x61, _, _, op, ..] = code[at..] {
            let off = u16::from_be_bytes([hi, lo]) as usize;
            if external && op == 0x73 && code.get(at + 31) == Some(&0x3c) {
                let target = *offsets.get(off).ok_or("invalid external table relocation")?;
                code[at+1..at+3].copy_from_slice(&(target as u16).to_be_bytes());
                code[at+11..at+31].copy_from_slice(&address);
            } else if !external && op == 0x39 {
                let (_, sites) = built.rom.get_mut(off).ok_or("invalid literal array relocation")?;
                sites.push(at + 1);
            }
        }
        at += if (0x60..=0x7f).contains(&code[at]) { code[at] as usize - 0x5e } else { 1 };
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
