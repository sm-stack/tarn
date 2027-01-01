//! Fit the cheapest encoding first, then spend the spare bytes on
//! direct pushes and private table copies. Prices never affect the
//! executable boundaries certified by the flat witness.
use super::*;
use crate::codegen::{objective::Heat, ops::memory_gas};

impl Graph {
    // Head keys are operation IDs. Only the header and body labels
    // have been relocated to byte offsets. Walk backwards from each
    // latch so continuations placed before the body stay cold.
    pub(super) fn frequencies(&self, heat: &Heat) -> BTreeMap<usize, u64> {
        let mut incoming = BTreeMap::<usize, Vec<usize>>::new();
        for (&from, block) in &self.blocks {
            for to in block.edges() {
                incoming.entry(to).or_default().push(from);
            }
        }
        let mut freq = BTreeMap::new();
        for (&id, lp) in &heat.heads {
            if !self.heights.contains_key(&lp.header) {
                continue;
            }
            let mut cycle = BTreeSet::new();
            // A test at the foot jumps directly to the body. The
            // preceding header is outside that cycle.
            for head in [Some(lp.header), lp.body].into_iter().flatten() {
                let Some(pred) = incoming.get(&head) else {
                    continue;
                };
                // A latch is dominated by its target. A path back via
                // an outer turn does not make its preheader a latch.
                let outside = self.reach(0, Some(head));
                let mut todo: Vec<_> = pred
                    .iter()
                    .filter(|p| !outside.contains(p))
                    .copied()
                    .collect();
                if todo.is_empty() {
                    continue;
                }
                cycle.insert(head);
                while let Some(pc) = todo.pop() {
                    if !outside.contains(&pc) && cycle.insert(pc) {
                        todo.extend(incoming.get(&pc).into_iter().flatten().copied());
                    }
                }
                break;
            }
            for pc in cycle {
                let count = freq.entry(pc).or_insert(1u64);
                *count = count.saturating_mul(heat.trips(id));
            }
        }
        freq
    }
}

#[derive(Default)]
pub(super) struct Upgrades {
    pub plain: BTreeSet<usize>,
    pub local: BTreeSet<usize>,
}

#[derive(Default)]
pub(super) struct Totals {
    pub overhead: u64,
    pub plain: usize,
    pub shortened: usize,
    pub local: usize,
    pub external: BTreeSet<Address>,
}

enum Item {
    Push(usize),
    Table(usize),
}

impl Table {
    // Replace PUSH offset and PUSH20 address with a fixed PUSH2.
    fn reduction(&self) -> usize {
        21 + push_bytes(U256::from(self.off)).len() - 3
    }
}

impl Packing<'_> {
    // All strictly shrinking tables together pay for the shared INVALID
    // separator. Once it is paid, equal-size copies are free too.
    pub(super) fn compact(&self, live: &BTreeSet<usize>) -> Upgrades {
        let mut savings = BTreeMap::<usize, usize>::new();
        for &pc in live {
            for (_, t) in self.tables.range(pc..self.graph.blocks[&pc].end) {
                *savings.entry(t.base).or_default() += t.reduction();
            }
        }
        let mut picks = Upgrades::default();
        if savings
            .iter()
            .any(|(base, saved)| *saved > self.extents[base])
        {
            picks.local.extend(
                savings
                    .into_iter()
                    .filter_map(|(base, saved)| (saved >= self.extents[&base]).then_some(base)),
            );
        }
        picks
    }

    pub(super) fn choose(
        &self,
        page: &Page,
        limit: usize,
        freq: &BTreeMap<usize, u64>,
        opt: &Options,
        totals: &mut Totals,
    ) -> Result<Upgrades, String> {
        let mut picks = Upgrades {
            local: page.local.clone(),
            ..Upgrades::default()
        };
        let mut offers = Vec::new();
        let mut reads = BTreeMap::<usize, (u64, usize)>::new();
        // Accumulate only penalties that survive selection. Subtracting
        // an upgrade from a saturated sum loses other hot sites.
        let mut fixed = 0u64;
        let mut penalties = 0u64;
        let mut offer = |item, gas: u64, bytes: usize| {
            let saving = u128::from(gas) * u128::from(opt.runs);
            let price = u128::from(opt.byte_gas) * bytes as u128;
            if !opt.small && saving > price {
                offers.push((item, gas, bytes, saving - price));
            } else {
                penalties = penalties.saturating_add(gas);
            }
        };
        for &(start, end, _, _) in &page.blocks {
            if start == end {
                continue;
            }
            let visits = freq.get(&start).copied().unwrap_or(1);
            let mut pc = start;
            while pc < end {
                let after = next(self.code, pc)?;
                let op = self.code[pc];
                if let Some(t) = self.tables.get(&pc) {
                    let (gas, saved) = reads.entry(t.base).or_default();
                    // EXTCODECOPY replaces the 3-gas CODECOPY and adds
                    // a PUSH20. Cold surcharges are counted per account.
                    *gas = gas.saturating_add(visits.saturating_mul(100));
                    *saved += t.reduction();
                    pc = after + 3;
                    continue;
                }
                if let Some(form) = self.short.get(&pc) {
                    let extra = after - pc - form.len();
                    let penalty = match form.last() {
                        Some(0x19) => 3,
                        Some(0x1b) => 6,
                        _ => 12,
                    };
                    let gas = visits.saturating_mul(penalty);
                    totals.shortened += 1;
                    offer(Item::Push(pc), gas, extra);
                }
                if page.input != 0 {
                    let delta = match op {
                        0x35 => 23, // shift
                        0x36 => 6,  // subtract the header
                        0x37 => 29, // two swaps and a shift
                        _ => 0,
                    };
                    fixed = fixed.saturating_add(visits.saturating_mul(delta));
                }
                pc = after;
            }
        }
        for (base, (gas, saved)) in reads {
            if picks.local.contains(&base) {
                continue;
            }
            offer(Item::Table(base), gas, self.extents[&base] - saved);
        }
        // Compare ratios without rounding the cheaper choices to zero.
        offers.sort_by(|a, b| match (a.2, b.2) {
            (0, _) | (_, 0) => a.2.cmp(&b.2),
            _ => {
                let (x, y) = (a.2 as u128, b.2 as u128);
                (b.3 / y)
                    .cmp(&(a.3 / x))
                    .then_with(|| ((b.3 % y) * x).cmp(&((a.3 % x) * y)))
            }
        });
        let mut room = limit - page.code.len();
        for (item, gas, bytes, _) in offers {
            let need =
                bytes + usize::from(matches!(item, Item::Table(_)) && picks.local.is_empty());
            if need > room {
                penalties = penalties.saturating_add(gas);
                continue;
            }
            room -= need;
            match item {
                Item::Push(pc) => {
                    picks.plain.insert(pc);
                }
                Item::Table(base) => {
                    picks.local.insert(base);
                }
            }
        }
        for pc in page.locations.keys() {
            if let Some(t) = self.tables.get(pc) {
                if !picks.local.contains(&t.base) {
                    totals.external.insert(t.addr);
                }
            }
        }
        totals.plain += picks.plain.len();
        totals.local += picks.local.len();
        totals.overhead = totals
            .overhead
            .saturating_add(fixed)
            .saturating_add(penalties);
        Ok(picks)
    }
}

// Charge the successful relay, prefix restoration, and copy/expansion
// of the saved memory and the profiled calldata. The cold STATICCALL
// access is charged separately once per successor.
pub(super) fn forwarding(mem: usize, input: usize, calldata: usize, first: bool) -> u64 {
    let slots = ((input - mem) / 32) as u64;
    let words = calldata.div_ceil(32) as u64;
    let prefix = (mem / 32) as u64;
    let memory = memory_gas(prefix + slots + words);
    // Fixed instructions of transfer and entry, including one
    // JUMPDEST. A nonzero header adds two subtractions and PUSHes.
    let relay = if first { 70 } else { 83 };
    relay + 12 * slots + 3 * (words + prefix) + memory
}
