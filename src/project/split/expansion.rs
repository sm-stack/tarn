use super::*;

pub(super) fn reserve(room: &mut [usize], spare: &mut usize, owners: impl Iterator<Item = usize>, bytes: usize) -> bool {
    let bins: Vec<_> = owners.collect();
    if bins.is_empty() || bins.contains(&0) && room[0] < bytes {
        return false;
    }
    let deficit = bins.iter().map(|&i| bytes.saturating_sub(room[i])).sum::<usize>();
    if deficit > *spare {
        return false;
    }
    *spare -= deficit;
    for i in bins {
        room[i] = room[i].saturating_sub(bytes);
    }
    true
}

// An object can have many call sites for the same callee, including sites
// in different turns. Expand a caller/callee pair atomically: the reader
// can still abstract the callee in every other frame equation.
impl Graph {
    #[cfg(test)]
    pub(super) fn expansion_plans(
        &self,
        source: &adder::graph::Parsed,
        bundle: &Bundle,
        settings: &Settings,
        measured: bool,
    ) -> Vec<String> {
        let (mut plans, extra) = self.expansions(source, bundle, settings, measured);
        plans.extend(extra);
        plans
    }

    pub(super) fn expansions(
        &self,
        source: &adder::graph::Parsed,
        bundle: &Bundle,
        settings: &Settings,
        measured: bool,
    ) -> (Vec<String>, Option<String>) {
        let mut groups = BTreeMap::<_, (usize, u64)>::new();
        let mut totals = vec![0u64; self.nodes.len()];
        for e in &self.edges {
            let hits = if measured { e.calls } else { e.floor };
            totals[e.to] = totals[e.to].saturating_add(hits);
            let group = groups.entry((e.from, e.to)).or_default();
            group.0 += 1;
            group.1 = group.1.saturating_add(hits);
        }
        let mut choices = vec![];
        for ((from, to), (sites, hits)) in groups {
            let caller = &self.nodes[from];
            let f = &self.nodes[to];
            let b = &source.bodies[f.id];
            // Leave the entry and large, branching or stateful callees alone.
            // Array frames pass a scratch cursor in addition to word inputs.
            if from == 0
                || f.inputs > 5
                || f.outputs != 1
                || b.graph.nodes.len() > 64
                || b.graph.has_arrays()
                || !b.graph.loops.is_empty()
                || !b.anext.is_empty()
                || !b.requires.is_empty()
                || !b.ran.is_empty()
                || b.stop.is_some()
                || hits < 8 * sites as u64
            {
                continue;
            }
            // Two jumps, destinations and PUSH2s, plus argument/result moves.
            // A wide leaf may lose literal sharing in the caller's narrower beam.
            let saved = 24 + 3 * (f.inputs + f.outputs);
            let bytes = sites * f.bytes().max(4 * b.graph.nodes.len());
            let benefit = u128::from(hits) * saved as u128;
            let score = benefit * 1024 / bytes.max(1) as u128;
            choices.push((
                std::cmp::Reverse(score),
                std::cmp::Reverse(totals[to]),
                &caller.name,
                &f.name,
                hits / sites as u64,
                bytes,
                sites * b.graph.nodes.len(),
            ));
        }
        choices.sort_unstable();
        let Some(peak) = choices.iter().map(|c| c.4).max() else {
            return (vec![], None);
        };
        let mut plans = vec![];
        // Charge each copy to its actual linked module, including stubs
        // and data. Extra contracts may split a satellite, never Main.
        let bins: Vec<_> = std::iter::once(&bundle.main).chain(&bundle.satellites).collect();
        let limit = settings.max_module_bytes.unwrap_or(CODE_LIMIT);
        let first = bundle.satellites.len() + 1;
        // At the first expanded budget, measure both the high-rate
        // prefix and a wider trial. The latter may overflow an indivisible
        // component even with ample total capacity.
        let budgets = std::iter::once((first, peak / 8, 192))
            .chain([(first + 1, peak / 8, 192), (first + 1, peak / 16, 384)])
            .chain((first + 2..=first + choices.len() + 2).map(|k| (k, 0, usize::MAX)));
        for (k, threshold, per_caller) in budgets.take_while(|b| b.0 <= settings.contracts()) {
            let mut room: Vec<_> = bins.iter().map(|m| limit.saturating_sub(m.bytes)).collect();
            let mut spare = (k - first) * limit;
            let mut selected = vec![];
            let mut added = BTreeMap::<_, usize>::new();
            for &(_, _, caller, callee, rate, bytes, nodes) in &choices {
                let count = added.entry(caller).or_default();
                if rate < threshold || *count + nodes > per_caller {
                    continue;
                }
                let owners = bins.iter().enumerate().filter_map(|(i, m)| m.functions.contains(caller).then_some(i));
                if !reserve(&mut room, &mut spare, owners, bytes) {
                    continue;
                }
                *count += nodes;
                selected.push(format!("{callee}@{caller}"));
            }
            selected.sort();
            let plan = selected.join(",");
            if !plan.is_empty() && !plans.contains(&plan) {
                plans.push(plan);
            }
            if selected.len() == choices.len() {
                break;
            }
        }
        // Keep the compact prefixes intact. In a separate measured trial,
        // debit a new bin for cold Main frames and credit only their net
        // space after a stub. The linker re-solves the DAG after expansion.
        if measured && first < settings.contracts() {
            let mut credit = 0;
            let mut spare = limit;
            for (i, f) in self.nodes.iter().enumerate().skip(1) {
                if !f.local && totals[i] < (peak / 8).max(1) && bundle.main.functions.contains(&f.name)
                    && f.bytes() > f.stub() && f.bytes() + f.wrapper() <= spare {
                    spare -= f.bytes() + f.wrapper();
                    credit += f.bytes() - f.stub();
                }
            }
            if credit > 0 {
                let mut room: Vec<_> = bins.iter().map(|m| limit.saturating_sub(m.bytes)).collect();
                room[0] += credit;
                let mut selected = vec![];
                let mut added = BTreeMap::<_, usize>::new();
                for &(_, _, caller, callee, rate, bytes, nodes) in &choices {
                    let count = added.entry(caller).or_default();
                    if rate < peak / 16 || *count + nodes > 384 { continue; }
                    let owners = bins.iter().enumerate().filter_map(|(i, m)| m.functions.contains(caller).then_some(i));
                    if reserve(&mut room, &mut spare, owners, bytes) {
                        *count += nodes;
                        selected.push(format!("{callee}@{caller}"));
                    }
                }
                selected.sort();
                let plan = selected.join(",");
                if room[0] < credit && !plans.contains(&plan) {
                    return (plans, Some(plan));
                }
            }
        }
        (plans, None)
    }
}
