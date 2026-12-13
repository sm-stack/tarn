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

// A turn spans the taken loop test up to and including the next test.
// Attribute only an unambiguous loop. Layout can clone or unroll bodies.
fn single_loop<'a>(spans: &'a str, model: &str) -> Option<(&'a str, usize)> {
    let mut turns = model.lines().filter_map(|s| s.strip_prefix("turn "));
    let pc = turns.next()?.split_whitespace().next()?.parse().ok()?;
    let mut loops = spans.lines().filter_map(|line| {
        let mut words = line.split_whitespace();
        (words.nth(2)? == "loop").then(|| words.next()).flatten()
    });
    let at = loops.next()?;
    (turns.next().is_none() && loops.all(|line| line == at)).then_some((at, pc))
}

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
        let site = single_loop(&spans, &model);
        let mut measured = LoopGas::default();
        let mut groups = [0u64; 6];
        let mut ops = BTreeMap::<&str, (u64, u64)>::new();
        for case in &self.test {
            let (out, trace) = case
                .profile(&code)
                .map_err(|e| format!("{} — {e}", case.name))?;
            println!(
                "  {} · {} gas ({})",
                case.name,
                out.gas,
                if out.reverted { "revert" } else { "return" }
            );
            total += out.gas;
            if let Some((_, pc)) = site {
                measured.measure(pc, &trace.steps);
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
        if let Some((at, _)) = site {
            println!(
                "  {at}  loop · {} gas across {} completed iterations",
                measured.gas, measured.turns
            );
        }
        guards(&spans);
        Ok(())
    }
}
