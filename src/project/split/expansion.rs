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
        let mut isolated = vec![];
        for ((from, to), (sites, hits)) in groups {
            let caller = &self.nodes[from];
            let f = &self.nodes[to];
            let b = &source.bodies[f.id];
            // The reader understands caller-qualified plans for named frames.
            // Never duplicate array state, early exits or nested calls.
            if from == 0
                || f.inputs > 5
                || !(1..=4).contains(&f.outputs)
                || b.graph.nodes.len() > 96
                || b.graph.has_arrays()
                || !b.anext.is_empty()
                || !b.ran.is_empty()
                || b.stop.is_some()
                || hits < 8 * sites as u64
            {
                continue;
            }
            let mut nodes = b.graph.nodes.len();
            if !b.graph.loops.is_empty() || !b.requires.is_empty() {
                // Re-elaborate one small helper at a time. The loop rewrite
                // itself cannot copy a terminating turn. A direct guard
                // stays in its caller's VM, with its source equation intact.
                match b.graph.loops.as_slice() {
                    [] if f.local && b.requires.len() == 1 && b.requires[0].1.is_empty() => {}
                    [lp] if b.requires.is_empty() && lp.ainit.is_empty() && lp.init.len() <= 4 => {
                        let Some(adder::graph::FNode::Num(n)) =
                            lp.count.map(|x| b.graph.nodes[x as usize])
                        else {
                            continue;
                        };
                        let turn = &source.bodies[lp.body as usize];
                        if !matches!(u32::try_from(n), Ok(2..=32))
                            || turn.ends()
                            || turn.graph.has_arrays()
                            || !turn.graph.loops.is_empty()
                        {
                            continue;
                        }
                        nodes += turn.graph.nodes.len();
                    }
                    _ => continue,
                }
                if sites * nodes > 96 || sites * f.bytes() > 512 {
                    continue;
                }
                let unique = self.edges.iter().all(|e| e.to != to || e.from == from);
                let fits = std::iter::once(&bundle.main)
                    .chain(&bundle.satellites)
                    .filter(|m| m.functions.contains(&caller.name))
                    .all(|m| {
                        let replaced = unique && m.functions.contains(&f.name);
                        let copies = sites - usize::from(replaced);
                        m.bytes + copies * f.bytes() <= self.limit
                            && m.weight + copies * f.work <= self.cap
                    });
                if fits {
                    isolated.push((
                        std::cmp::Reverse(hits),
                        format!("{}@{}", f.name, caller.name),
                    ));
                }
                continue;
            }
            let saved = 24 + 3 * (f.inputs + f.outputs);
            let bytes = sites * f.bytes().max(4 * nodes);
            let mut benefit = u128::from(hits) * saved as u128;
            // A remote pair also removes serialization and warm call
            // charges. The cold surcharge may be shared with other routes.
            if std::iter::once(&bundle.main)
                .chain(&bundle.satellites)
                .any(|m| m.functions.contains(&caller.name) && !m.functions.contains(&f.name))
            {
                benefit += self
                    .edges
                    .iter()
                    .filter(|e| e.from == from && e.to == to)
                    .map(|e| self.cost(e))
                    .sum::<u128>();
            }
            let score = benefit * 1024 / bytes.max(1) as u128;
            choices.push((
                std::cmp::Reverse(score),
                std::cmp::Reverse(totals[to]),
                &caller.name,
                &f.name,
                hits / sites as u64,
                bytes,
                sites * nodes,
            ));
        }
        choices.sort_unstable();
        isolated.sort_unstable();
        let mut plans: Vec<_> = isolated.into_iter().take(2).map(|(_, plan)| plan).collect();
        let Some(peak) = choices.iter().map(|c| c.4).max() else {
            return (plans, None);
        };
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
        let contracts = settings.max_contracts.unwrap_or(self.contracts);
        for (k, threshold, per_caller) in budgets.take_while(|b| b.0 <= contracts) {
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
        if measured && first < contracts {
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

// The backend stores three loop-body IDs separately from hot frames.
// Compete disjoint batches so argument parsing keeps every ID.
#[derive(Clone, Debug)]
pub(in crate::project) struct Batch {
    pub bodies: Vec<usize>,
    pub budget: usize,
}

impl Graph {
    pub(super) fn loop_batches(
        &self,
        source: &adder::graph::Parsed,
        bundle: &Bundle,
        ranked: &[usize],
    ) -> Vec<Batch> {
        // expand_selected spends six bytes per node, at most 768 nodes
        // per certificate. The linked size and proof limits still apply.
        let mut room = BTreeMap::new();
        let mut leaves = vec![vec![]; self.nodes.len()];
        for (i, frame) in self.nodes.iter().enumerate() {
            // Ranges identify owners even for replicas and repeated names.
            let slack = std::iter::once(&bundle.main)
                .chain(&bundle.satellites)
                .filter(|m| m.ranges.iter().any(|&(_, _, id)| id == i))
                .map(|m| self.limit.saturating_sub(m.bytes))
                .min()
                .unwrap_or(0)
                .min(6 * 768);
            let root = if i == 0 {
                &source.graph
            } else {
                &source.bodies[frame.id].graph
            };
            let mut pending = vec![root];
            let mut seen = BTreeSet::new();
            while let Some(unit) = pending.pop() {
                for lp in unit.loops.iter().filter(|lp| lp.count.is_some()) {
                    let id = lp.body as usize;
                    if !seen.insert(id) {
                        continue;
                    }
                    let body = &source.bodies[id];
                    if body.graph.loops.is_empty() && !body.ends() {
                        leaves[i].push(id);
                        let available = room.entry(id).or_insert(slack);
                        *available = slack.min(*available);
                    } else {
                        pending.push(&body.graph);
                    }
                }
            }
        }
        let mut seen = BTreeSet::new();
        let ids: Vec<_> = ranked
            .iter()
            .flat_map(|&i| &leaves[i])
            .copied()
            .filter(|&id| room[&id] >= 6 * source.bodies[id].graph.nodes.len() && seen.insert(id))
            .take(8)
            .collect();
        let slots = adder::codegen::Options::default().hot_bodies.len();
        ids.chunks(slots)
            .map(|chunk| Batch {
                bodies: chunk.to_vec(),
                budget: chunk.iter().map(|id| room[id]).min().unwrap(),
            })
            .collect()
    }
}
