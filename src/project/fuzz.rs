use super::*;
use std::fmt::Write;

const SEED: u64 = 0xadd3_2026_1234_5678;

fn input(i: usize, selector: &[u8], words: usize, seed: &mut u64) -> Vec<u8> {
    let mut data = selector.to_vec();
    for j in 0..words {
        let mut word = [0; 32];
        for chunk in word.chunks_exact_mut(8) {
            *seed ^= *seed << 13;
            *seed ^= *seed >> 7;
            *seed ^= *seed << 17;
            chunk.copy_from_slice(&seed.to_be_bytes());
        }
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
    match i {
        3 => data.clear(),
        4 => data.truncate(3),
        5 if !selector.is_empty() => data[0] ^= 0xff,
        6 => {
            data.pop();
        }
        _ => (),
    }
    data
}

impl Project {
    pub(super) fn fuzz(&self, code: &[u8], n: usize, spans: &str) -> Result<()> {
        let graph = fs::read_to_string("Export.graph")?;
        if graph.lines().any(|s| {
            matches!(
                s.split_whitespace().next(),
                Some("keccak" | "hash" | "hdata" | "harr" | "pre")
            )
        }) {
            return Err("fuzzing requires a local Lean oracle. Chain hashes and precompiles need explicit [[test]] cases".into());
        }
        let mut routes = self
            .abi("Export")?
            .iter()
            .map(|s| (deploy::selector(s).to_vec(), s.head_words()))
            .collect::<Vec<_>>();
        if routes.is_empty() {
            for case in &self.test {
                let (id, words) = case.route()?;
                if let Some((_, max)) = routes.iter_mut().find(|(x, _)| *x == id) {
                    *max = (*max).max(words);
                } else {
                    routes.push((id, words))
                }
            }
        }
        if routes.is_empty() {
            return Err("set signatures or add a [[test]] case to seed fuzzing".into());
        }
        write_changed(
            "Fuzz.lean",
            &include_str!("Fuzz.lean").replace("@ENTRY@", &self.entry),
        )?;
        let mut seed = SEED;
        let world = evmrun::World::new(code);
        let mut gas = [vec![], vec![]];
        for start in (0..n).step_by(1024) {
            let mut batch = String::new();
            let mut calls = Vec::new();
            for i in start..n.min(start + 1024) {
                let (id, words) = &routes[i % routes.len()];
                if *words > 4096 {
                    return Err("fuzz inputs support up to 4096 ABI head words".into());
                }
                let data = input(i / routes.len(), id, *words, &mut seed);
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
            }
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
