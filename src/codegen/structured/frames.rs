use super::*;

/// The functions `low` calls, from its own code, its loops' bodies and
/// their own: each by its number, with its body and how many arguments.
pub(super) fn gather<'a>(low: &'a Lowered, places: &'a Places, into: &mut BTreeMap<usize, (&'a Lowered, &'a Places, usize, usize)>) {
    for (l, lp) in low.loops.iter().enumerate() {
        gather(&lp.body, &places.inner[l], into);
        if lp.count.is_none() {
            into.entry(places.number[l]).or_insert((&lp.body, &places.inner[l], lp.init.len(), lp.number as usize));
        }
    }
}

/// Solve liveness on the physical loop frames. A forwarded variable
/// needs no slot unless its result is observed, including through an
/// enclosing loop. The two edges out of a live slot account for the
/// zero-turn result and the back edge. Ordinary operations, requirements
/// and stops are roots, so a store or failure can never disappear here.
pub(super) fn strip_frames(low: &mut Lowered) -> bool {
    #[derive(Default)]
    struct Uses {
        edges: Vec<Vec<usize>>,
        roots: Vec<usize>,
    }
    impl Uses {
        fn scan(&mut self, g: &Lowered, parent: Option<usize>) {
            let starts: Vec<_> = g.loops.iter().map(|lp| {
                let start = self.edges.len();
                self.edges.resize_with(start + lp.init.len(), Vec::new);
                start
            }).collect();
            let slot = |id: u32| match g.ops[id as usize] {
                LOp::Var(j) => parent.map(|p| p + j as usize),
                LOp::LoopOut(l, j) if g.loops[l as usize].count.is_some() => Some(starts[l as usize] + j as usize),
                _ => None,
            };
            for op in &g.ops {
                self.roots.extend(op.reads(false).into_iter().filter_map(|(v, _)| slot(v)));
            }
            self.roots.extend(g.requires.iter().filter_map(|&(v, _, _)| slot(v)));
            self.roots.extend(g.stop_at.and_then(slot));
            for (j, &out) in g.outputs.iter().enumerate() {
                match (parent, slot(out)) {
                    (Some(p), Some(from)) => self.edges[p + j].push(from),
                    // Keep computed results, including all memory effects.
                    (Some(p), None) => self.roots.push(p + j),
                    (None, Some(from)) => self.roots.push(from),
                    _ => {}
                }
            }
            for (lp, &start) in g.loops.iter().zip(&starts) {
                self.roots.extend(lp.count.and_then(slot));
                for (j, &arg) in lp.init.iter().enumerate() {
                    self.edges[start + j].extend(slot(arg));
                    if lp.count.is_none() { self.roots.push(start + j); }
                }
            }
            for (lp, start) in g.loops.iter().zip(starts) {
                self.scan(&lp.body, lp.count.map(|_| start));
            }
        }
    }
    fn apply(g: &mut Lowered, live: &mut &[bool]) {
        for lp in &mut g.loops {
            let (slots, rest) = live.split_at(lp.init.len());
            lp.omitted = (0..slots.len()).filter(|&i| !slots[i]).collect();
            *live = rest;
        }
        for lp in &mut g.loops { apply(&mut lp.body, live); }
    }
    let mut uses = Uses::default();
    uses.scan(low, None);
    let mut live = vec![false; uses.edges.len()];
    while let Some(id) = uses.roots.pop() {
        if !std::mem::replace(&mut live[id], true) {
            uses.roots.extend(&uses.edges[id]);
        }
    }
    apply(low, &mut live.as_slice());
    live.contains(&false)
}
