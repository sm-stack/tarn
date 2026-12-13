use super::*;
use std::collections::{BTreeMap, BTreeSet};

const GROUPS: [&str; 6] = ["Compute", "Copies", "Control", "Memory", "Calls", "Hash"];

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
fn loops<'a>(spans: &'a str, plan: &str, model: &str) -> Vec<(&'a str, usize, LoopGas)> {
    let sites = metadata(spans, "turn");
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
                    if let Some(&at) = sites.get(body) {
                        result.push((at, pc, LoopGas::default()));
                    }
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
    turns: usize,
    gas: u64,
}

impl LoopGas {
    fn measure(&mut self, pc: usize, steps: &[(usize, u8, u64)]) {
        let mut start = None;
        let mut sum = 0;
        for (i, &(at, op, cost)) in steps.iter().enumerate() {
            sum += cost;
            if at == pc && op == 0x57 {
                if let Some(before) = start.take() {
                    self.gas += sum - before;
                    self.turns += 1;
                }
                if steps.get(i + 1).is_some_and(|next| next.0 != pc + 1) {
                    start = Some(sum);
                }
            }
        }
    }
}

impl Project {
    pub(super) fn profile(&self, runs: u64) -> Result<()> {
        if self.test.is_empty() {
            return Err("add a [[test]] case to Adder.toml".into());
        }
        let base = Path::new("out").join(&self.name);
        let hex = base.with_extension("hex");
        if !hex.exists() {
            self.build(false, runs, "out")?;
        }
        let code = bytes(fs::read_to_string(hex)?.trim())?;
        if !(1..=CODE_LIMIT).contains(&code.len()) {
            return Err("invalid runtime size".into());
        }
        let spans = fs::read_to_string(base.with_extension("spans")).unwrap_or_default();
        if let Some(key) = spans.lines().next() {
            if key != spans::fingerprint(&self.entry, &code)? {
                return Err("source or runtime changed. Run adder build before profiling".into());
            }
        }
        println!("Profile {} · .adder/out/{}.hex", self.name, self.name);
        println!(
            "  Runtime {} B · EIP-170 headroom {} B",
            code.len(),
            CODE_LIMIT - code.len()
        );
        let mut total = 0;
        let model = fs::read_to_string(base.with_extension("gas")).unwrap_or_default();
        let plan = fs::read_to_string(base.with_extension("plan")).unwrap_or_default();
        let placement = fs::read_to_string(base.with_extension("frames"))?;
        budget(code.len(), &spans, &plan, &placement);
        let mut loops = loops(&spans, &plan, &model);
        let mut groups = [0u64; 6];
        let mut ops = BTreeMap::<&str, (u64, u64)>::new();
        for case in &self.test {
            let (out, trace) = case
                .profile(&code, &spans)
                .map_err(|e| format!("{} — {e}", case.name))?;
            println!(
                "  {} · {} gas ({}){}",
                case.name,
                out.gas,
                if out.reverted { "revert" } else { "return" },
                cases::cause(&out, &spans)
            );
            total += out.gas;
            for (_, pc, measured) in &mut loops {
                measured.measure(*pc, &trace.steps);
            }
            for (op, (gas, count)) in trace.ops {
                groups[group(op)] += gas;
                let stats = ops.entry(op).or_default();
                stats.0 += count;
                stats.1 += gas;
            }
        }
        println!("Total gas {total} · {} calls in revm", self.test.len());
        for (name, gas) in GROUPS.iter().zip(groups) {
            println!("  {name:<8} {gas:>8} gas");
        }
        let delta = i128::from(total) - i128::from(groups.iter().sum::<u64>());
        if delta != 0 {
            println!("  Transaction adjustment {delta:+} gas");
        }
        println!("Top hotspots");
        let mut ops: Vec<_> = ops.into_iter().collect();
        ops.sort_by_key(|(_, (_, gas))| std::cmp::Reverse(*gas));
        for (op, (count, gas)) in ops.into_iter().take(5) {
            println!("  {op:<12} {gas:>6} gas · {count} executions");
        }
        for (at, _, measured) in loops {
            println!(
                "  {at}  loop · {} gas across {} completed iterations",
                measured.gas, measured.turns
            );
        }
        guards(&spans);
        Ok(())
    }
}
