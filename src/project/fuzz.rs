use super::*;
use adder::pack::Signature;
use std::fmt::Write;

const SEED: u64 = 0xadd3_2026_1234_5678;

struct Route {
    selector: Vec<u8>,
    words: usize,
    // Head slot and bytes per element of each dynamic parameter.
    tails: Vec<(usize, usize)>,
}

impl Route {
    fn from_abi(sig: &Signature) -> Result<Self> {
        let mut words = 0;
        let mut tails = vec![];
        for p in &sig.inputs {
            if p.ty.dynamic() {
                let width = match p.ty.text().as_str() {
                    "bytes" => 1,
                    "uint256[]" | "bytes32[]" => 32,
                    t => return Err(format!("fuzzing {t} needs explicit [[test]] cases").into()),
                };
                tails.push((words, width));
            }
            words += p.ty.head_words();
        }
        Ok(Self {
            selector: deploy::selector(sig).to_vec(),
            words,
            tails,
        })
    }
}

fn random_word(seed: &mut u64) -> [u8; 32] {
    let mut word = [0; 32];
    for chunk in word.chunks_exact_mut(8) {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        chunk.copy_from_slice(&seed.to_be_bytes());
    }
    word
}

fn encoded(n: usize) -> [u8; 32] {
    ruint::aliases::U256::from(n).to_be_bytes()
}

const LENGTHS: [usize; 7] = [0, 1, 31, 32, 33, 64, 65];

fn input(i: usize, route: &Route, seed: &mut u64) -> Vec<u8> {
    let mut data = route.selector.clone();
    let base = data.len();
    for j in 0..route.words {
        let mut word = random_word(seed);
        match i {
            0 => word.fill(0),
            1 => {
                word.fill(0);
                word[31] = 1;
            }
            2 => word.fill(255),
            _ if i % 2 == 0 && j == 0 => {
                word.fill(0);
                word[31] = (*seed % 8) as u8;
            }
            _ => (),
        }
        data.extend(word);
    }
    for (index, &(slot, width)) in route.tails.iter().enumerate() {
        let offset = data.len() - base;
        let start = base + slot * 32;
        data[start..start + 32].copy_from_slice(&encoded(offset));
        let len = LENGTHS.get(i).copied().unwrap_or_else(|| {
            let r = random_word(seed)[0] as usize;
            if width == 1 {
                r
            } else {
                r % 17
            }
        });
        data.extend(encoded(len));
        let size = len * width;
        let padded = size.next_multiple_of(32);
        let end = data.len() + size;
        for _ in 0..padded / 32 {
            data.extend(random_word(seed));
        }
        data[end..].fill(0);
        // Mutate one field at a time, after calculating its true position.
        if index == 0 {
            match i {
                7 => data[start..start + 32].fill(0),
                8 => data[start + 31] |= 1,
                9 => data[start..start + 32].fill(255),
                10 => data[base + offset..base + offset + 32].fill(255),
                _ => (),
            }
        }
    }
    let malformed = if route.tails.is_empty() { 3 } else { 11 };
    match i.checked_sub(malformed) {
        Some(0) => data.clear(),
        Some(1) => data.truncate(3),
        Some(2) if !route.selector.is_empty() => data[0] ^= 0xff,
        Some(3) => {
            data.pop();
        }
        _ => (),
    }
    data
}

impl Project {
    pub(super) fn fuzz(&self, code: &[u8], n: usize, spans: &str) -> Result<()> {
        let graph = fs::read_to_string("Export.graph")?;
        if graph.lines().any(|line| line.starts_with("pre ")) {
            return Err("use explicit [[test]] cases for precompiles. The local Lean oracle supports Keccak only".into());
        }
        let mut routes = self
            .abi("Export")?
            .iter()
            .map(Route::from_abi)
            .collect::<Result<Vec<_>>>()?;
        if routes.is_empty() {
            for case in &self.test {
                let (id, words) = case.route()?;
                if let Some(route) = routes.iter_mut().find(|r| r.selector == id) {
                    route.words = route.words.max(words);
                } else {
                    routes.push(Route {
                        selector: id,
                        words,
                        tails: vec![],
                    })
                }
            }
        }
        if routes.is_empty() {
            return Err("set signatures or add a [[test]] case to seed fuzzing".into());
        }
        write_changed(
            "Fuzz.lean",
            &include_str!("Fuzz.lean").replace("@ENTRY@", &self.lean_entry("Export")?),
        )?;
        let mut seed = SEED;
        let mut world = evmrun::World::new(code);
        if let Some(rom) = self.rom("test")? {
            rom.install(&mut world);
        }
        if let Some(bundle) = split::Bundle::load("test", code)? {
            bundle.install(&mut world)?;
        }
        let mut gas = [vec![], vec![]];
        let mut start = 0;
        while start < n {
            let mut batch = String::new();
            let mut calls = Vec::new();
            for i in start..n.min(start.saturating_add(1024)) {
                let route = &routes[i % routes.len()];
                if route.words > 4096 {
                    return Err("fuzz inputs support up to 4096 ABI head words".into());
                }
                let data = input(i / routes.len(), route, &mut seed);
                // Dynamic tails can exceed the head limit many times over.
                // Osaka charges at least 10 gas per zero byte and 40 per
                // nonzero byte. evmrun accepts only valid 10M-gas transactions.
                let tokens = data.len() + 3 * data.iter().filter(|&&b| b != 0).count();
                if 21_000 + 10 * tokens > 10_000_000 {
                    return Err(format!("fuzz case {i} exceeds the revm calldata gas limit").into());
                }
                let out = world.call(&data);
                if !out.reverted && out.error.is_some() {
                    return Err(format!(
                        "fuzz case {i} halted on 0x{}: {:?}",
                        evmrun::to_hex(&data),
                        out.error
                    )
                    .into());
                }
                for b in &data {
                    write!(batch, "{b} ")?;
                }
                batch.push('\n');
                calls.push((i, data, out));
                if batch.len() >= 4 * 1024 * 1024 {
                    break;
                }
            }
            start += calls.len();
            fs::write("fuzz.inputs", batch)?;
            let log = String::from_utf8(run_command(Command::new("lake").args([
                "env",
                "lean",
                "Fuzz.lean",
            ]))?)?;
            let mut rows = log.lines().filter_map(|line| line.strip_prefix("oracle "));
            for (i, data, out) in calls {
                let mut row = rows
                    .next()
                    .ok_or("Lean oracle returned too few results")?
                    .split_whitespace();
                let status = row.next().ok_or("missing Lean status")?;
                let expected = row
                    .map(str::parse::<u8>)
                    .collect::<std::result::Result<Vec<_>, _>>()?;
                let actual = if out.reverted { "revert" } else { "return" };
                if status != actual || expected != out.output {
                    return Err(format!(
                        "fuzz case {i} calldata 0x{}: Lean {status} 0x{}, revm {actual} 0x{}{}",
                        evmrun::to_hex(&data),
                        evmrun::to_hex(&expected),
                        evmrun::to_hex(&out.output),
                        cases::cause(&out, spans)
                    )
                    .into());
                }
                gas[out.reverted as usize].push(out.gas);
            }
            if rows.next().is_some() {
                return Err("extra Lean oracle results".into());
            }
        }
        println!("Fuzz · {n} passed · Lean vs revm · seed 0x{SEED:x}");
        for (label, values) in ["success", "revert"].into_iter().zip(gas) {
            match (values.iter().min(), values.iter().max()) {
                (Some(lo), Some(hi)) => println!(
                    "  {label} {} · gas min / avg / max  {lo} / {} / {hi}",
                    values.len(),
                    values.iter().sum::<u64>() / values.len() as u64
                ),
                _ => println!("  {label} 0 · no samples"),
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dynamic_offsets_padding_lengths_and_mutations() {
        let route =
            Route::from_abi(&Signature::parse("f(uint256[2],bytes,uint256[],bytes32[])").unwrap())
                .unwrap();
        let mut seed = SEED;
        for (i, n) in LENGTHS.into_iter().enumerate() {
            let call = input(i, &route, &mut seed);
            let data = &call[4..];
            let mut offset = 5 * 32;
            for (slot, width) in [(2, 1), (3, 32), (4, 32)] {
                assert_eq!(&data[slot * 32..][..32], &encoded(offset));
                assert_eq!(&data[offset..][..32], &encoded(n));
                let end = offset + 32 + n * width;
                offset = end.next_multiple_of(32);
                assert!(data[end..offset].iter().all(|b| *b == 0));
            }
            assert_eq!(data.len(), offset);
        }
        let slot = 4 + 2 * 32;
        assert_eq!(input(7, &route, &mut seed)[slot..slot + 32], [0; 32]);
        assert_eq!(input(8, &route, &mut seed)[slot + 31], 161);
        assert_eq!(input(9, &route, &mut seed)[slot..slot + 32], [255; 32]);
        assert_eq!(input(10, &route, &mut seed)[164..196], [255; 32]);
        assert_eq!(input(14, &route, &mut seed).len() % 32, 3);
    }
}
