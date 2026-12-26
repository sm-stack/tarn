use super::*;
use evmrun::frames::{Contracts, Frame, Offsets, Spent};
use std::collections::{BTreeMap, BTreeSet};

const GROUPS: [&str; 6] = ["Compute", "Copies", "Control", "Memory", "Calls", "Hash"];

// Use the linked model, so a cache hit and a fresh build report the
// same destinations, independently of the number of search attempts.
pub(super) fn dispatch(model: &str) {
    let mut total = 0;
    let mut fixed = 0;
    for line in model.lines().filter_map(|s| s.strip_prefix("ways ")) {
        let pcs: Vec<usize> = line.split_whitespace().skip(1)
            .filter_map(|s| s.split_once(':')?.0.parse().ok()).collect();
        total += 1;
        if pcs.len() > 2 && pcs.windows(2).all(|pair| pair[0].abs_diff(pair[1]) == 16) {
            fixed += 1;
        }
    }
    if total != 0 {
        println!("opt selected switches={total} stride16={fixed}");
    }
}

fn group(op: &str) -> usize {
    match op {
        "KECCAK256" | "SHA3" => 5,
        "CALL" | "CALLCODE" | "STATICCALL" | "DELEGATECALL" => 4,
        "MLOAD" | "MSTORE" | "MSTORE8" | "MSIZE" => 3,
        "JUMP" | "JUMPI" | "JUMPDEST" | "STOP" | "RETURN" | "REVERT" => 2,
        "POP" => 1,
        _ if op.starts_with("DUP")
            || op.starts_with("SWAP")
            || op.starts_with("PUSH")
            || op.ends_with("COPY") =>
        {
            1
        }
        _ => 0,
    }
}

fn guards(text: &str) {
    let mut seen = BTreeSet::new();
    for line in text.lines() {
        let fields: Vec<_> = line.split_whitespace().collect();
        if let [unit, _, kind @ ("aget" | "aset"), at, node, "guard"] = fields[..] {
            if !seen.insert((unit, node)) {
                continue;
            }
            // LT and a masked address. A store also masks its value.
            let (op, cost) = if kind == "aget" {
                ("read", 8)
            } else {
                ("write", 13)
            };
            println!("  {at}  guarded array {op} (~{cost} gas per access)");
        }
    }
    if !seen.is_empty() {
        println!("  The optimizer could not prove the index is in bounds.");
        println!("  If out-of-range calls should revert, add `require! i < n` before the access");
        println!(
            "  or iterate over [0:n] for an array of length n. Rebuild and profile to compare."
        );
    }
}

// The backend records turns when it closes BODY, including nested
// loops before their parents. Copy routines have no corresponding BODY.
fn loops<'a>(plan: &'a str, model: &str) -> Vec<(&'a str, usize, LoopGas)> {
    let mut turns = model.lines().filter_map(|s| {
        s.strip_prefix("turn ")?
            .split_whitespace()
            .next()?
            .parse()
            .ok()
    });
    let mut stack = vec![];
    let mut result = vec![];
    for line in plan.lines() {
        let mut words = line.split_whitespace();
        match words.next() {
            Some("LOOP") => stack.push(words.next().unwrap_or("")),
            Some("BODY") => {
                if let (Some(body), Some(pc)) = (stack.pop(), turns.next()) {
                    result.push((body, pc, LoopGas::default()));
                }
            }
            _ => (),
        }
    }
    result
}

fn metadata<'a>(text: &'a str, tag: &str) -> BTreeMap<&'a str, &'a str> {
    text.lines()
        .filter_map(|s| {
            let mut w = s.split_whitespace();
            (w.next()? == tag).then_some((w.next()?, w.next()?))
        })
        .collect()
}

// FN addresses are byte offsets in the linked runtime. Attribute any
// trailing literal data to the last range so the budget adds up exactly.
fn budget(size: usize, spans: &str, plan: &str, placement: &str) {
    let frames = metadata(spans, "frame");
    let mut starts = vec![(0, "entry")];
    for (id, pc) in metadata(plan, "FN") {
        if let Ok(pc) = pc.parse::<usize>() {
            if pc < size {
                starts.push((pc, frames.get(id).copied().unwrap_or(id)));
            }
        }
    }
    starts.sort_unstable();
    println!("Code size · {size} / {CODE_LIMIT} B (including data)");
    for (i, &(start, name)) in starts.iter().enumerate() {
        let end = starts.get(i + 1).map_or(size, |x| x.0);
        let label = if i == 0 {
            "entry and inline code".into()
        } else {
            format!("shared frame {name}")
        };
        println!("  {label} · {} B", end - start);
    }
    for (name, at) in metadata(spans, "helper") {
        let shared = starts.iter().skip(1).any(|&(_, n)| n == name);
        if !shared {
            println!("  inlined {name} · {at}");
        } else if let Some(site) = placement
            .split(',')
            .find(|s| s.split('@').next() == Some(name))
        {
            println!("  also inlined {site} · {at}");
        }
    }
}

// A completed turn spans a taken test through the next test. Outer
// totals include inner turns and calls. An early revert ends the trace.
#[derive(Default)]
struct LoopGas {
    turns: u128,
    gas: u128,
}

impl LoopGas {
    fn measure(&mut self, pc: usize, steps: &[(usize, u8, u64)], weight: u64) {
        let mut start = None;
        let mut sum = 0;
        for (i, &(at, op, cost)) in steps.iter().enumerate() {
            sum += cost;
            if at == pc && op == 0x57 {
                if let Some(before) = start.take() {
                    self.gas += u128::from(sum - before) * u128::from(weight);
                    self.turns += u128::from(weight);
                }
                if steps.get(i + 1).is_some_and(|next| next.0 != pc + 1) {
                    start = Some(sum);
                }
            }
        }
    }
}

/// Scalar plans number linked bodies in emission order. The B records
/// map them back to the export. Array plans already use source numbers.
pub(super) struct Sample {
    pub calls: BTreeMap<usize, u64>,
    pub gas: BTreeMap<usize, u64>,
    pub cascade: Vec<usize>,
}

pub(super) fn sample(path: &Path, code: &[u8], cases: &[Case], limit: usize) -> Result<Sample> {
    let plan = fs::read_to_string(path.with_extension("plan"))?;
    let model = fs::read_to_string(path.with_extension("gas"))?;
    let scalar = !path.with_extension("low").exists();
    let bodies: Vec<usize> = fs::read_to_string(path.with_extension("facts"))?
        .lines()
        .filter_map(|s| s.strip_prefix("B ")?.parse().ok())
        .collect();
    let source = |id: usize| {
        if scalar {
            bodies.get(id).copied()
        } else {
            Some(id)
        }
    };
    let mut calls = BTreeMap::<usize, u64>::new();
    let mut entries = BTreeMap::new();
    for (id, pc) in metadata(&plan, "FN") {
        if let Some(body) = source(id.parse()?) {
            entries.insert(pc.parse::<usize>()?, body);
            calls.insert(body, 0);
        }
    }
    let mut turns = loops(&plan, &model);
    let rom = Rom::load(path)?;
    for case in cases {
        let (_, trace) = case.profile(code, "", rom.as_ref())?;
        for &(pc, op, _) in &trace.steps {
            if op == 0x5b {
                if let Some(&body) = entries.get(&pc) {
                    let count = calls.entry(body).or_default();
                    *count = count.saturating_add(case.weight());
                }
            }
        }
        for (_, pc, measured) in &mut turns {
            measured.measure(*pc, &trace.steps, case.weight());
        }
    }
    let mut gas = BTreeMap::<usize, u64>::new();
    for (id, _, measured) in turns {
        if let Some(body) = source(id.parse()?) {
            let total = gas.entry(body).or_default();
            *total = total.saturating_add(measured.gas.try_into().unwrap_or(u64::MAX));
        }
    }
    let cascade = crate::frame_plan::cascade(&plan, code.len(), limit)?
        .into_iter()
        .filter_map(source)
        .collect();
    Ok(Sample {
        calls,
        gas,
        cascade,
    })
}

// Attribute executed instructions to their enclosing shared function.
// The scalar linker renumbers bodies. Unknown frames still end the previous
// range. Inline helpers have no PC interval and get no invented gas share.
fn frame_ranges<'a>(
    spans: &'a str,
    plan: &str,
    scalar_facts: Option<&str>,
) -> BTreeMap<usize, Option<&'a str>> {
    let frames = metadata(spans, "frame");
    let source = scalar_facts.map(|facts| {
        facts
            .lines()
            .filter_map(|s| s.strip_prefix("B "))
            .collect::<Vec<_>>()
    });
    metadata(plan, "FN")
        .into_iter()
        .filter_map(|(id, pc)| {
            let body = match &source {
                Some(ids) => id.parse::<usize>().ok().and_then(|i| ids.get(i).copied()),
                None => Some(id),
            };
            let name = body
                .and_then(|n| frames.get(n).copied())
                .filter(|n| *n != "-");
            Some((pc.parse().ok()?, name))
        })
        .collect()
}

fn hotspot(gas: &BTreeMap<&str, u128>, total: u128) -> Option<String> {
    let (name, cost) = gas.iter().max_by_key(|(_, cost)| **cost)?;
    if *cost == 0 || total == 0 {
        return None;
    }
    let pct = *cost as f64 * 100. / total as f64;
    Some(format!("Hotspot: {name} ({pct:.1}% of traced gas) — use @[impl {name} fastFn] on a proof of equality to try a verified fast path."))
}

/// Count the array accesses of each frame that a mask guards and no branch,
/// under "" for the entry.
fn add_masked(contracts: &mut Contracts, masked: &BTreeMap<String, usize>) {
    for (name, count) in masked {
        let frames = contracts.frames.iter().enumerate();
        // A small leaf can be in several contracts. A frame that was laid
        // out nowhere is part of the entry.
        let mut into: Vec<_> = frames.clone().filter(|(_, f)| f.name == *name).map(|(i, _)| i).collect();
        if into.is_empty() {
            into.extend(frames.clone().find(|(_, f)| f.code == evmrun::TARGET && f.start == 0).map(|(i, _)| i));
        }
        into.into_iter().for_each(|i| contracts.guards[i].bounds += count);
    }
}

impl Project {
    /// The frames of the runtime whose witness is at `base`, and of its
    /// satellites.
    pub(super) fn frames(&self, base: &Path, spans: &str, bundle: Option<&split::Bundle>) -> Result<Vec<Frame>> {
        if let Some(b) = bundle {
            return b.frames(&self.name, base.parent().unwrap_or(Path::new("")));
        }
        let read = |ext| fs::read_to_string(base.with_extension(ext)).unwrap_or_default();
        let (plan, facts) = (read("plan"), read("facts"));
        let scalar = !base.with_extension("low").exists();
        let entry = Frame { code: evmrun::TARGET, start: 0, name: self.entry.clone() };
        let shared = frame_ranges(spans, &plan, scalar.then_some(facts.as_str())).into_iter()
            .map(|(start, name)| Frame { code: evmrun::TARGET, start, name: name.unwrap_or("-").into() });
        Ok(std::iter::once(entry).chain(shared).collect())
    }

    /// `disasm` asks for the instructions too: of one frame or of each that ran.
    pub(super) fn profile(&self, runs: u64, disasm: Option<Option<&str>>) -> Result<()> {
        if self.test.is_empty() && self.profiled.is_empty() && !Path::new("out/bundle.json").exists() {
            return Err("add a [[test]] case to Tarn.toml".into());
        }
        let base = Path::new("out").join(&self.name);
        let hex = base.with_extension("hex");
        if !hex.exists() {
            self.build(false, runs, "out")?;
        }
        let code = bytes(fs::read_to_string(hex)?.trim())?;
        if code.is_empty() {
            return Err("invalid runtime size 0 B".into());
        }
        if !self.allow_oversize {
            deployable(code.len())?;
        }
        let spans = fs::read_to_string(base.with_extension("spans")).unwrap_or_default();
        if let Some(key) = spans.lines().next() {
            if key != spans::fingerprint(&self.entry, &code)? {
                return Err("source or runtime changed. Run tarn build before tarn test --profile".into());
            }
        }
        println!("Profile {} · .tarn/out/{}.hex", self.name, self.name);
        println!(
            "  Runtime {}",
            headroom(code.len())
        );
        let bundle = split::Bundle::load("out", &code)?;
        let rom = self.rom("out")?;
        if let Some(r) = &rom {
            println!("  ROM {} B at 0x{}", r.code.len(), r.address());
        }
        let mut total = 0u128;
        let model = fs::read_to_string(base.with_extension("gas")).unwrap_or_default();
        dispatch(&model);
        let plan = fs::read_to_string(base.with_extension("plan")).unwrap_or_default();
        let placement = fs::read_to_string(base.with_extension("frames"))?;
        let sites = metadata(&spans, "turn");
        let mut loops = if let Some(b) = &bundle {
            b.profile_deployment()?;
            // The model's turn PCs belong to the original uncut layout.
            vec![]
        } else {
            budget(code.len(), &spans, &plan, &placement);
            loops(&plan, &model)
        };
        let mut contracts = {
            let all = match &bundle {
                Some(b) => b.contracts(&self.name)?,
                None => vec![(evmrun::TARGET, self.name.clone(), code.as_slice())],
            };
            Contracts::new(all, self.frames(&base, &spans, bundle.as_ref())?)
        };
        let module = ExportPlan::load(&base).map_or("Export", |plan| plan.module());
        add_masked(&mut contracts, &spans::masked(&spans, module, &self.entry));
        let mut spent = vec![Spent::default(); contracts.frames.len()];
        let mut ran = Offsets::new();
        let mut groups = [0u128; 6];
        let mut ops = BTreeMap::<&str, (u128, u128)>::new();
        let abi = serde_json::from_slice::<Vec<_>>(&fs::read(base.with_extension("abi.json"))?)?;
        let mut cases = if self.profiled.is_empty() {
            self.test.clone()
        } else {
            self.profiled.clone()
        };
        cases::resolve(&mut cases, &abi)?;
        if !self.profiled.is_empty() {
            println!("Profile cases · per-call gas, weighted totals");
        }
        for case in &cases {
            let (out, trace) = match &bundle {
                Some(b) => b.run(case)?,
                None => case
                    .profile(&code, &spans, rom.as_ref())
                    .map_err(|e| format!("{} — {e}", case.name))?,
            };
            println!(
                "  {} · {} gas ({}){}{}",
                case.name,
                out.gas,
                if out.reverted { "revert" } else { "return" },
                cases::cause(&out, &spans),
                if self.profiled.is_empty() {
                    String::new()
                } else {
                    format!(" × {}", case.weight())
                }
            );
            let mine = trace.by_frame(&contracts.frames);
            let here = trace.by_offset();
            if let Some(b) = &bundle {
                b.profile_calls(&trace);
                let mine: Vec<_> = mine.iter().map(|row| row.1).collect();
                contracts.rows(&mine, &here).iter().for_each(|row| println!("  {row}"));
            }
            for (sum, (_, one)) in spent.iter_mut().zip(mine) {
                sum.add(one, case.weight());
            }
            for (at, one) in here {
                let sum = ran.entry(at).or_default();
                sum.op = one.op;
                sum.runs += one.runs * case.weight();
                sum.exclusive += one.exclusive * case.weight();
                sum.inclusive += one.inclusive * case.weight();
            }
            let weight = u128::from(case.weight());
            total += case.cost(out.gas);
            for (_, pc, measured) in &mut loops {
                measured.measure(*pc, &trace.steps, case.weight());
            }
            for (op, (gas, count)) in trace.ops {
                let gas = u128::from(gas) * weight;
                groups[group(op)] += gas;
                let stats = ops.entry(op).or_default();
                stats.0 += u128::from(count) * weight;
                stats.1 += gas;
            }
        }
        println!("Total gas {total} · {} calls in revm", cases.len());
        for (name, gas) in GROUPS.iter().zip(groups) {
            println!("  {name:<8} {gas:>8} gas");
        }
        let delta = i128::try_from(total)? - i128::try_from(groups.iter().sum::<u128>())?;
        if delta != 0 {
            println!("  Transaction adjustment {delta:+} gas");
        }
        println!("Top hotspots");
        let mut ops: Vec<_> = ops.into_iter().collect();
        ops.sort_by_key(|(_, (_, gas))| std::cmp::Reverse(*gas));
        for (op, (count, gas)) in ops.into_iter().take(5) {
            println!("  {op:<12} {gas:>6} gas · {count} executions");
        }
        for (body, _, measured) in loops {
            let Some(at) = sites.get(body) else { continue };
            println!(
                "  {at}  loop · {} gas across {} completed iterations",
                measured.gas, measured.turns
            );
        }
        guards(&spans);
        // One call of a bundle has its rows above.
        if bundle.is_none() || cases.len() != 1 || cases[0].weight() != 1 {
            println!("Frames · weighted totals · a caller includes what it calls");
            contracts.rows(&spent, &ran).iter().for_each(|row| println!("  {row}"));
        }
        if bundle.is_none() {
            let mut by_frame = BTreeMap::new();
            for (frame, spent) in contracts.frames.iter().zip(&spent).filter(|(f, _)| f.start > 0 && f.name != "-") {
                *by_frame.entry(frame.name.as_str()).or_default() += u128::from(spent.exclusive);
            }
            let traced = spent.iter().map(|s| u128::from(s.exclusive)).sum();
            if let Some(hint) = hotspot(&by_frame, traced) {
                println!("{hint}");
            }
        }
        match disasm {
            Some(name) => print!("{}", contracts.listing(name, &spent, &ran)?),
            None => (),
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hotspot_uses_linked_body_ids_and_excludes_entry() {
        let spans = "frame 3 light\nframe 5 heavy\n";
        let plan = "FN 0 31\nFN 1 41\nFN 2 73\n";
        let ranges = frame_ranges(spans, plan, Some("B 5\nB 3\nB 4\n"));
        assert_eq!(
            ranges,
            [(31, Some("heavy")), (41, Some("light")), (73, None)].into()
        );
        assert!(ranges.range(..=30).next_back().is_none());
        let hint = hotspot(&[("light", 3), ("heavy", 6)].into(), 12).unwrap();
        assert!(hint.contains("heavy (50.0%") && hint.contains("@[impl heavy fastFn]"));
        assert!(hotspot(&BTreeMap::new(), 0).is_none());
    }

    #[test]
    fn frame_counts_follow_executed_entries_and_source_numbers() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("code");
        fs::write(path.with_extension("plan"), "FN 0 3 1 1\nFN 1 5 1 1\n").unwrap();
        fs::write(path.with_extension("facts"), "B 4\nB 2\n").unwrap();
        fs::write(path.with_extension("gas"), "gas 12\n").unwrap();
        let cases = ["first", "second"]
            .map(|name| toml::from_str(&format!("name = '{name}'\nreturns = []")).unwrap());
        let code = [0x60, 5, 0x56, 0x5b, 0, 0x5b, 0];
        let s = sample(&path, &code, &cases, CODE_LIMIT).unwrap();
        assert_eq!(s.calls, [(4, 0), (2, 2)].into());
        fs::write(path.with_extension("low"), "").unwrap();
        let s = sample(&path, &code, &cases, CODE_LIMIT).unwrap();
        assert_eq!(s.calls, [(0, 0), (1, 2)].into());
    }

    #[test]
    fn hash_landing_frames_can_compete_for_source_expansion() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("code");
        fs::write(
            path.with_extension("plan"),
            "CALL 0\nCALL 0\nFN 0 3 1 0 64 256 32\n",
        )
        .unwrap();
        fs::write(path.with_extension("facts"), "B 1\n").unwrap();
        fs::write(path.with_extension("gas"), "gas 12\n").unwrap();
        let case = toml::from_str("name = 'landing'\nreturns = []").unwrap();
        let code = [0x60, 3, 0x56, 0x5b, 0];
        let s = sample(&path, &code, &[case], CODE_LIMIT).unwrap();
        assert_eq!(s.cascade, [1]);
        let graph = tarn::graph::parse("B\nWV 0\nZ 0\nN 1\nB\nWV 0\nwcall 0 0 0\nN 1\nW 4\nW 36\nwcall 1 0 0\nwcall 1 0 1\nO 2 3\n");
        let plan = |budget| {
            crate::frame_plan::guided(
                &graph,
                &["child", "parent"],
                budget,
                1,
                Some(&s.calls),
                &s.cascade,
            )
        };
        // Both copies of the parent include the child in the growth estimate.
        assert_eq!(plan(15), "");
        assert_eq!(plan(16), "parent");
    }

    #[test]
    fn turn_totals_include_nested_work_and_stop_at_the_next_test() {
        let mut turns = loops("LOOP 2\nLOOP 1\nBODY\nBODY", "turn 7 20\nturn 9 52");
        let steps = [
            (9, 0x57, 10),
            (3, 0x5b, 1),
            (7, 0x57, 10),
            (5, 0x5b, 1),
            (7, 0x57, 10),
            (8, 0x5b, 1),
            (9, 0x57, 10),
            (10, 0, 0),
        ];
        for (_, pc, m) in &mut turns {
            m.measure(*pc, &steps, 3);
        }
        assert_eq!((turns[0].0, turns[0].2.gas, turns[0].2.turns), ("1", 33, 3));
        assert_eq!((turns[1].0, turns[1].2.gas, turns[1].2.turns), ("2", 99, 3));
    }
}
