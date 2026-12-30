//! `tarn test --fuzz N`: generated calls, the Lean source as the oracle,
//! and revm on the fast runtime and on the one `tarn build` left in
//! `out/`, where it is of the sources as they are. A call sends value on some cases. A precompile has no
//! meaning in the local oracle: a call whose source asks for none is held
//! to the oracle and to making no STATICCALL to one, and a call that asks
//! for one is held to the two runtimes agreeing. It proves nothing.
use super::*;
use tarn::pack::{Signature, Type};
use ruint::aliases::U256;
use std::fmt::Write;
use std::io::{Read, Seek};
use std::time::{Duration, Instant};

const SEED: u64 = 0xadd3_2026_1234_5678;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Extension {
    Zero(u16),
    Sign(u16),
}
use Extension::{Sign, Zero};

struct Route {
    selector: Vec<u8>,
    words: usize,
    // Head slot, bytes per element and bits of an element of each
    // dynamic parameter.
    tails: Vec<(usize, usize, Extension)>,
    // The bits a canonical value of each head word has.
    bits: Vec<Extension>,
}

fn word_bits(name: &str) -> Extension {
    match name {
        "bool" => Zero(1),
        "address" => Zero(160),
        _ => name.strip_prefix("int").and_then(|n| n.parse().ok()).map_or(Zero(256), Sign),
    }
}

fn head_bits(ty: &Type, bits: &mut Vec<Extension>) {
    match ty {
        _ if ty.dynamic() => bits.push(Zero(256)),
        Type::Word(name) => bits.push(word_bits(name)),
        Type::Tuple(ps) => ps.iter().for_each(|p| head_bits(&p.ty, bits)),
        Type::Array(element, Some(n)) => (0..*n).for_each(|_| head_bits(element, bits)),
        _ => bits.push(Zero(256)),
    }
}

/// Signature parsing validates int widths as multiples of 8 in 8..=256.
fn narrow(word: &mut [u8], extension: Extension) {
    let bits = match extension {
        Sign(bits) => {
            let first = 32 - usize::from(bits / 8);
            let fill = if word[first] & 0x80 == 0 { 0 } else { 0xff };
            word[..first].fill(fill);
            return;
        }
        Zero(bits) => bits,
    };
    for (i, byte) in word.iter_mut().enumerate() {
        let above = 8 * (31 - i) as u16;
        if above >= bits {
            *byte = 0;
        } else if bits - above < 8 {
            *byte &= (1u8 << (bits - above)) - 1;
        }
    }
}

/// What case `i` of a route sends: mostly nothing, a wei on one case in
/// eight, an ether on one in sixteen.
fn value(i: usize) -> usize {
    match i % 16 {
        3 | 11 => 1,
        7 => 2,
        _ => 0,
    }
}

const VALUES: [u64; 3] = [0, 1, 1_000_000_000_000_000_000];

impl Route {
    fn from_abi(sig: &Signature) -> Result<Self> {
        let mut words = 0;
        let mut tails = vec![];
        let mut bits = vec![];
        for p in &sig.inputs {
            if p.ty.dynamic() {
                let ty = p.ty.text();
                let (width, element) = match ty.strip_suffix("[]") {
                    None if ty == "bytes" => (1, Zero(256)),
                    Some("uint256" | "bytes32") => (32, Zero(256)),
                    Some("address") => (32, Zero(160)),
                    Some("bool") => (32, Zero(1)),
                    Some(name) if matches!(word_bits(name), Sign(_)) => (32, word_bits(name)),
                    _ => return Err(format!("fuzzing {ty} needs explicit [[test]] cases").into()),
                };
                tails.push((words, width, element));
            }
            head_bits(&p.ty, &mut bits);
            words += p.ty.head_words();
        }
        debug_assert_eq!(bits.len(), words);
        Ok(Self {
            selector: deploy::selector(sig).to_vec(),
            words,
            tails,
            bits,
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
        // Keep the all-ones case (-1 when signed) and one raw case in
        // eight to exercise rejection of dirty extension bits.
        if i != 2 && i % 8 != 5 {
            narrow(&mut word, route.bits.get(j).copied().unwrap_or(Zero(256)));
        }
        data.extend(word);
    }
    for (index, &(slot, width, element)) in route.tails.iter().enumerate() {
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
        if element != Zero(256) && i % 8 != 6 {
            let from = end - size;
            data[from..end].chunks_exact_mut(32).for_each(|word| narrow(word, element));
        }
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

/// A runtime under test: a world for each value a call may send.
struct Runtime {
    label: &'static str,
    worlds: Vec<evmrun::World>,
    spans: String,
    gas: [Vec<u64>; 2],
}

/// STATICCALLs that entered no other contract: those to a precompile.
fn precompile_calls(profile: &evmrun::Profile) -> u64 {
    let all = profile.ops.get("STATICCALL").map_or(0, |x| x.1);
    let own = profile.contracts.first().map(|c| c.1);
    let entered = profile.contracts.iter().filter(|c| Some(c.1) != own).count() as u64;
    all.saturating_sub(entered)
}

/// What a command prints, or nothing if it takes longer than `limit`. Only
/// that process is ended, so it must not leave the work to a child.
fn within_limit(cmd: &mut Command, limit: Option<Duration>) -> Result<Option<std::process::Output>> {
    // Files and not pipes, which fill up while nothing reads them.
    let (mut stdout, mut stderr) = (tempfile::tempfile()?, tempfile::tempfile()?);
    let mut child = cmd.stdout(stdout.try_clone()?).stderr(stderr.try_clone()?).spawn()?;
    let started = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if limit.is_some_and(|limit| started.elapsed() > limit) {
            child.kill()?;
            child.wait()?;
            return Ok(None);
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    let read = |file: &mut fs::File| -> Result<Vec<u8>> {
        let mut data = vec![];
        file.rewind()?;
        file.read_to_end(&mut data)?;
        Ok(data)
    };
    Ok(Some(std::process::Output { status, stdout: read(&mut stdout)?, stderr: read(&mut stderr)? }))
}

/// Lean itself, with the paths Lake gives it. `lake env` would run it as a
/// child that outlives a kill.
fn lean() -> Result<Command> {
    let env = String::from_utf8(run_command(lake_command().args(["env", "printenv"]))?)?;
    let value = |name: &str| env.lines().find_map(|l| l.strip_prefix(name)?.strip_prefix('=')).ok_or(format!("Lake sets no {name}"));
    let mut lean = Command::new(Path::new(value("LEAN_SYSROOT")?).join("bin/lean"));
    lean.env("LEAN_PATH", value("LEAN_PATH")?);
    Ok(lean)
}

/// Evaluate a batch against the original entry, retaining precompile
/// requests so callers never use an unavailable result as an oracle.
pub(super) fn oracle(entry: &str, batch: String, limit: Option<Duration>) -> Result<Vec<((&'static str, Vec<u8>), usize)>> {
    // One at a time: the files have fixed names, and trials run in parallel.
    static LEAN: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _guard = LEAN.lock().unwrap_or_else(|e| e.into_inner());
    write_changed("Fuzz.lean", &include_str!("Fuzz.lean").replace(RAW_TYPE.0, RAW_TYPE.1).replace("@ENTRY@", &lean_entry(entry, "Export")?))?;
    write_new("fuzz.inputs", batch)?;
    let out = within_limit(lean()?.arg("Fuzz.lean"), limit)
        .map_err(|e| Unfinished(format!("cannot run lean Fuzz.lean: {e}")))?
        .ok_or_else(|| Unfinished(format!("it took longer than {} s", limit.unwrap_or_default().as_secs())))?;
    let log = String::from_utf8(out.stdout)?;
    if !out.status.success() {
        return Err(ended("lean Fuzz.lean", out.status, &(log + &String::from_utf8_lossy(&out.stderr))));
    }
    let (mut results, mut need) = (vec![], 0);
    for line in log.lines() {
        if line == "tarn-pre" {
            need += 1;
        } else if let Some(row) = line.strip_prefix("oracle ") {
            let mut row = row.split_whitespace();
            let status = match row.next() {
                Some("return") => "return",
                Some("revert") => "revert",
                _ => return Err("invalid Lean status".into()),
            };
            let data = row.map(str::parse::<u8>).collect::<std::result::Result<Vec<_>, _>>()?;
            results.push(((status, data), std::mem::take(&mut need)));
        }
    }
    Ok(results)
}

impl Project {
    fn runtime(&self, label: &'static str, dir: &str, code: &[u8], spans: &str) -> Result<Runtime> {
        let rom = self.rom(dir)?;
        let bundle = split::Bundle::load(dir, code)?;
        let mut worlds = vec![];
        for value in VALUES {
            let mut world = evmrun::World::new(code);
            if value != 0 {
                world = world.sending(U256::from(value));
            }
            if let Some(rom) = &rom {
                rom.install(&mut world);
            }
            if let Some(bundle) = &bundle {
                bundle.install(&mut world)?;
            }
            worlds.push(world);
        }
        Ok(Runtime { label, worlds, spans: spans.into(), gas: [vec![], vec![]] })
    }

    /// The runtime of `tarn build`, where `out/` holds one built from
    /// the sources as they are.
    fn built(&self) -> Result<Option<Runtime>> {
        let base = Path::new("../out").join(&self.name);
        let Ok(hex) = fs::read_to_string(base.with_extension("hex")) else {
            return Ok(None);
        };
        let code = bytes(hex.trim())?;
        let spans = fs::read_to_string(base.with_extension("spans")).unwrap_or_default();
        if spans.lines().next().is_some_and(|key| spans::fingerprint(&self.entry, &code).map_or(true, |now| now != key)) {
            println!("  out · skipped, the source changed since tarn build");
            return Ok(None);
        }
        Ok(Some(self.runtime("../out", "../out", &code, &spans)?))
    }

    pub(super) fn fuzz(&self, code: &[u8], n: usize, spans: &str) -> Result<()> {
        let graph = fs::read_to_string("Export.graph")?;
        let pre = graph.lines().any(|line| line.starts_with("pre "));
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
                        bits: vec![],
                    })
                }
            }
        }
        if routes.is_empty() {
            return Err("set signatures or add a [[test]] case to seed fuzzing".into());
        }
        let mut seed = SEED;
        let mut runtimes = vec![self.runtime("fast", "test", code, spans)?];
        runtimes.extend(self.built()?);
        // A satellite is called as a precompile is: its calls are not told apart here.
        let alone = split::Bundle::load("test", code)?.is_none() && !Path::new("../out/bundle.json").exists();
        let (mut asked, mut paid) = (0, 0);
        // Calls that reach a precompile the source asks for none on: the
        // answers are still compared, and the run fails at its end.
        let mut early: Vec<String> = vec![];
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
                let sent = value(i / routes.len());
                // Dynamic tails can exceed the head limit many times over.
                // Osaka charges at least 10 gas per zero byte and 40 per
                // nonzero byte. evmrun accepts only valid 10M-gas transactions.
                let tokens = data.len() + 3 * data.iter().filter(|&&b| b != 0).count();
                if 21_000 + 10 * tokens > 10_000_000 {
                    return Err(format!("fuzz case {i} exceeds the revm calldata gas limit").into());
                }
                write!(batch, "{}", VALUES[sent])?;
                for b in &data {
                    write!(batch, " {b}")?;
                }
                batch.push('\n');
                calls.push((i, data, sent));
                if batch.len() >= 4 * 1024 * 1024 {
                    break;
                }
            }
            start += calls.len();
            let mut rows = oracle(&self.entry, batch, None)?.into_iter();
            for (i, data, sent) in calls {
                let (row, need) = rows.next().ok_or("Lean oracle returned too few results")?;
                let (status, expected) = row;
                let call = format!("fuzz case {i} calldata 0x{}{}", evmrun::to_hex(&data), match VALUES[sent] {
                    0 => String::new(),
                    wei => format!(" value {wei}"),
                });
                let mut ran: Vec<(evmrun::Outcome, u64)> = vec![];
                for runtime in &mut runtimes {
                    let world = &runtime.worlds[sent];
                    let (out, made) = if pre {
                        let (out, profile) = world.profile(&data);
                        let made = precompile_calls(&profile);
                        (out, made)
                    } else {
                        (world.call(&data), 0)
                    };
                    let which = if runtime.label == "fast" { String::new() } else { format!(" (the runtime in {}/)", runtime.label) };
                    if !out.reverted && out.error.is_some() {
                        return Err(format!("{call} halted{which}: {:?}", out.error).into());
                    }
                    let actual = if out.reverted { "revert" } else { "return" };
                    if need == 0 && (status != actual || expected != out.output) {
                        return Err(format!(
                            "{call}: Lean {status} 0x{}, revm {actual} 0x{}{which}{}",
                            evmrun::to_hex(&expected),
                            evmrun::to_hex(&out.output),
                            cases::cause(&out, &runtime.spans)
                        )
                        .into());
                    }
                    // A call is counted once, whichever runtime shows it.
                    let new = !early.last().is_some_and(|said: &String| said.starts_with(&call));
                    if need == 0 && alone && made != 0 && new {
                        early.push(format!("{call}: {made} STATICCALL to a precompile{which}"));
                    }
                    runtime.gas[out.reverted as usize].push(out.gas);
                    ran.push((out, made));
                }
                if let [(fast, made), (built, again)] = &ran[..] {
                    if (fast.reverted, &fast.output) != (built.reverted, &built.output) {
                        return Err(format!(
                            "{call}: the fast runtime {} 0x{}, the one in out/ {} 0x{}",
                            if fast.reverted { "reverts" } else { "returns" },
                            evmrun::to_hex(&fast.output),
                            if built.reverted { "reverts" } else { "returns" },
                            evmrun::to_hex(&built.output),
                        )
                        .into());
                    }
                    let new = !early.last().is_some_and(|said: &String| said.starts_with(&call));
                    if alone && need != 0 && again > made && new {
                        early.push(format!("{call}: the runtime in out/ makes {again} STATICCALLs to precompiles, the fast one {made}"));
                    }
                }
                asked += (need != 0) as usize;
                paid += (sent != 0) as usize;
            }
            if rows.next().is_some() {
                return Err("extra Lean oracle results".into());
            }
        }
        if let Some(first) = early.first() {
            return Err(format!(
                "every answer agrees, but {} of {n} calls reach a precompile the source asks for none on; the first: {first}",
                early.len()
            )
            .into());
        }
        println!("Fuzz · {n} passed · Lean vs revm · seed 0x{SEED:x}");
        let both = runtimes.len() == 2;
        if asked > 0 {
            println!(
                "  precompiles · {asked} calls ask for one: {} · {} ask for none: held to Lean, no STATICCALL made",
                if both { "the fast runtime and out/ agree" } else { "run for halts only, tarn build adds the comparison" },
                n - asked
            );
        }
        println!("  value · {paid} calls sent some{}", if both { " · out · every call agrees with the fast runtime" } else { "" });
        for runtime in &runtimes {
            for (label, values) in ["success", "revert"].into_iter().zip(&runtime.gas) {
                // The fast runtime's two lines are as they have been.
                let (name, bar) = if runtime.label == "fast" {
                    (String::new(), "gas min / avg / max  ")
                } else {
                    (format!("{} ", runtime.label), "gas ")
                };
                match (values.iter().min(), values.iter().max()) {
                    (Some(lo), Some(hi)) => println!(
                        "  {name}{label} {} · {bar}{lo} / {} / {hi}",
                        values.len(),
                        values.iter().sum::<u64>() / values.len() as u64
                    ),
                    _ => println!("  {name}{label} 0 · no samples"),
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_command_past_its_limit_is_ended() {
        // Arrange
        let slow = || { let mut cmd = Command::new("sleep"); cmd.arg("20"); cmd };
        let mut quick = Command::new("echo");
        let started = Instant::now();

        // Act
        let ended = within_limit(&mut slow(), Some(Duration::from_millis(100))).unwrap();
        let out = within_limit(quick.arg("oracle"), Some(Duration::from_secs(20))).unwrap().unwrap();

        // Assert
        assert!(ended.is_none() && started.elapsed() < Duration::from_secs(10));
        assert!(out.status.success() && out.stdout == b"oracle\n");
        assert!(within_limit(&mut Command::new("no-such-command"), None).is_err());
    }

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

    #[test]
    fn narrow_types_are_canonical_but_on_the_dirty_cases() {
        // Arrange
        let route = Route::from_abi(&Signature::parse("f(uint256,address,bool,address[],bool[])").unwrap()).unwrap();
        let mut seed = SEED;
        // A case may be cut short: a word not there is as zero.
        let word = |call: &[u8], slot: usize| call.get(4 + 32 * slot..36 + 32 * slot).map_or(U256::ZERO, U256::from_be_slice);
        // Act
        let calls: Vec<Vec<u8>> = (0..64).map(|i| input(i, &route, &mut seed)).collect();
        // Assert
        assert_eq!(route.bits, [Zero(256), Zero(160), Zero(1), Zero(256), Zero(256)]);
        assert_eq!(route.tails, [(3, 32, Zero(160)), (4, 32, Zero(1))]);
        for (i, call) in calls.iter().enumerate() {
            if i != 2 && i % 8 != 5 {
                assert!(word(call, 1) < U256::from(1) << 160, "case {i} has a dirty address");
                assert!(word(call, 2) < U256::from(2), "case {i} has a dirty flag");
            }
        }
        assert!(calls.iter().any(|call| word(call, 2) > U256::from(1)), "no case has a dirty flag");
        assert!(calls.iter().any(|call| word(call, 1) >> 160 != U256::ZERO), "no case has a dirty address");
    }

    #[test]
    fn some_cases_send_value() {
        // Arrange
        let sent = |i| VALUES[value(i)];
        // Act
        let all: Vec<u64> = (0..16).map(sent).collect();
        // Assert
        assert_eq!(all.iter().filter(|wei| **wei == 1).count(), 2);
        assert_eq!(all.iter().filter(|wei| **wei > 1).count(), 1);
        assert_eq!(sent(0), 0);
    }

    #[test]
    fn signed_heads_and_tails_extend_the_top_lane_bit() {
        let sig = Signature::parse("f(int8,int256,int128[])").unwrap();
        let route = Route::from_abi(&sig).unwrap();
        assert_eq!(route.bits, [Sign(8), Sign(256), Zero(256)]);
        let mut seed = SEED;
        let data = input(2, &route, &mut seed);
        assert_eq!(data[4..36], [0xff; 32]);
        let mut signs = [false; 2];
        for word in data[132..].chunks_exact(32) {
            let sign = (word[16] >> 7) as usize;
            signs[sign] = true;
            assert_eq!(word[..16], [if sign == 0 { 0 } else { 0xff }; 16]);
        }
        assert_eq!(signs, [true, true]);
    }

    #[test]
    fn a_word_is_cut_to_its_bits() {
        // Arrange
        let mut flag = [0xff; 32];
        let mut address = [0xff; 32];
        let mut whole = [0xff; 32];
        // Act
        narrow(&mut flag, Zero(1));
        narrow(&mut address, Zero(160));
        narrow(&mut whole, Zero(256));
        // Assert
        assert_eq!(U256::from_be_bytes(flag), U256::from(1));
        assert_eq!(U256::from_be_bytes(address), (U256::from(1) << 160) - U256::from(1));
        assert_eq!(whole, [0xff; 32]);
    }
}
