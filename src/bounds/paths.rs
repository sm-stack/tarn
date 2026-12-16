use super::certificate::cert_text;
use super::loops::stop_test;
use super::{base, Cert, Ctx, Cut, Finder, Qty, Side, Test, Why};
use crate::graph::{FGraph, FNode};
use std::collections::{HashMap, HashSet};

/// A node that is 0 or 1.
fn bit(g: &FGraph, c: u32) -> bool {
    match g.nodes[c as usize] {
        FNode::Lt(..) | FNode::Eq(..) | FNode::IsZero(_) | FNode::SLt(..) => true,
        FNode::And(a, b) | FNode::Or(a, b) => bit(g, a) && bit(g, b),
        _ => false,
    }
}

/// The test `o` as one that may be taken a side at a time.
fn cut_of(g: &FGraph, o: u32) -> Option<Cut> {
    match g.nodes[o as usize] {
        FNode::Or(first, second) => Some(Cut {
            first,
            second,
            and: false,
        }),
        FNode::And(first, second) if bit(g, first) && bit(g, second) => Some(Cut {
            first,
            second,
            and: true,
        }),
        _ => None,
    }
}

/// The tests on every way that needs each node of `g`, and nothing for
/// a node nothing needs: a side of a choice is needed where the
/// choice is and its test came out for that side. Of a test in `cuts`
/// the second side is needed only where the first leaves it open, and
/// the test itself is not computed. A choice of arrays in `plain` is
/// no branch: both its sides are needed where it is.
fn needs(
    g: &FGraph,
    roots: &[u32],
    cuts: &HashMap<u32, Cut>,
    plain: &HashSet<u32>,
) -> Vec<Option<Vec<Test>>> {
    let n = g.nodes.len();
    let reads = |node: &FNode| match *node {
        FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) => {
            let spec = &g.loops[l as usize];
            spec.init
                .iter()
                .chain(&spec.ainit)
                .chain(&spec.count)
                .copied()
                .collect()
        }
        node => node.reads(),
    };
    let mut need: Vec<Option<Vec<Test>>> = vec![None; n];
    let mut read = vec![false; n];
    g.nodes
        .iter()
        .flat_map(reads)
        .for_each(|x| read[x as usize] = true);
    for x in roots
        .iter()
        .map(|&r| r as usize)
        .chain((0..n).filter(|&x| !read[x]))
    {
        need[x] = Some(Vec::new());
    }
    fn meet(need: &mut [Option<Vec<Test>>], x: u32, tests: &[Test]) {
        need[x as usize] = Some(match need[x as usize].take() {
            None => tests.to_vec(),
            Some(known) => known.into_iter().filter(|t| tests.contains(t)).collect(),
        });
    }
    for id in (0..n).rev() {
        let Some(here) = need[id].clone() else {
            continue;
        };
        let with = |more: &[Test]| {
            let mut tests = here.clone();
            more.iter()
                .filter(|t| !here.contains(t))
                .for_each(|&t| tests.push(t));
            tests
        };
        match g.nodes[id] {
            FNode::Ite(c, x, y) | FNode::AIte(c, x, y) if !plain.contains(&(id as u32)) => {
                // The side where the node tested is not zero, and the other.
                let (o, flip) = base(g, c);
                let (set, clear) = if flip { (y, x) } else { (x, y) };
                match cuts.get(&o) {
                    Some(cut) => {
                        let (both, open) = if cut.and { (set, clear) } else { (clear, set) };
                        meet(&mut need, cut.first, &here);
                        meet(&mut need, cut.second, &with(&[(cut.first, cut.and)]));
                        meet(
                            &mut need,
                            both,
                            &with(&[(cut.first, cut.and), (cut.second, cut.and)]),
                        );
                        meet(&mut need, open, &here);
                    }
                    None => {
                        meet(&mut need, c, &here);
                        meet(&mut need, set, &with(&[(o, true)]));
                        meet(&mut need, clear, &with(&[(o, false)]));
                    }
                }
            }
            ref node => reads(node)
                .into_iter()
                .for_each(|x| meet(&mut need, x, &here)),
        }
    }
    need
}

impl<'a> Finder<'a> {
    /// The accesses of a unit that only the tests on the way to them
    /// show to be inside: a read needed on one side of a choice, past a
    /// turn's stop, or past the first side of a test that is an OR or an
    /// AND, which is then taken a side at a time; and the store a choice
    /// of arrays makes on its side, where the tests of that side show
    /// its index, or where the choice is on the turn's stop and the store
    /// is made only by a turn that goes on. `at` is what is known where
    /// each access not free stands, or `end` for all.
    pub(super) fn paths(
        &mut self,
        unit: usize,
        end: &Ctx<'a>,
        at: &HashMap<u32, Ctx<'a>>,
        roots: &[u32],
        left: &[u32],
        stop: Option<u32>,
    ) {
        let g = self.unit_graph(unit);
        let readers = |x: u32| {
            g.nodes
                .iter()
                .filter(|n| {
                    !matches!(n, FNode::Loop(..) | FNode::WLoop(..) | FNode::ALoop(..))
                        && n.reads().contains(&x)
                })
                .count()
        };
        // Each choice of arrays that is an array with an entry set or
        // as it was, the store read by nothing else: the store, and
        // whether it is the side of a test that is not zero.
        let mut stores: HashMap<u32, (u32, bool)> = HashMap::new();
        let (mut plain, mut cuts): (HashSet<u32>, HashMap<u32, Cut>) =
            (HashSet::new(), HashMap::new());
        for (id, node) in g.nodes.iter().enumerate() {
            let (FNode::Ite(c, x, y) | FNode::AIte(c, x, y)) = *node else {
                continue;
            };
            let o = base(g, c).0;
            if let Some(cut) = cut_of(g, o) {
                cuts.insert(o, cut);
            }
            if matches!(node, FNode::AIte(..)) {
                let set = [(x, y, true), (y, x, false)]
                    .into_iter()
                    .find(|&(set, other, _)| {
                        x != y
                            && matches!(g.nodes[set as usize], FNode::ASet(a, ..) if a == other)
                            && !left.contains(&set)
                            && readers(set) == 1
                    });
                match set {
                    Some((set, _, on)) => stores.insert(id as u32, (set, on)),
                    None => plain.insert(id as u32).then_some((0, false)),
                };
            }
        }
        // The node the stop tests: a store on it is a turn's that goes on.
        let stops = stop.map(|stop| base(g, stop_test(g, stop).0).0);
        let shown = loop {
            let need = needs(g, roots, &cuts, &plain);
            // Each access shown by the tests on its ways: those it takes.
            let mut shown: HashMap<u32, (Vec<Test>, Cert)> = HashMap::new();
            for (id, node) in g.nodes.iter().enumerate() {
                let (FNode::AGet(a, x) | FNode::ASet(a, x, _)) = *node else {
                    continue;
                };
                let Some(tests) = need[id]
                    .as_ref()
                    .filter(|tests| !tests.is_empty() && !self.free[unit].contains(&(id as u32)))
                else {
                    continue;
                };
                let mut ctx = at.get(&(id as u32)).unwrap_or(end).clone();
                tests.iter().for_each(|&(t, nz)| ctx.assume_all(t, nz));
                ctx.refresh();
                if let Some(uses) =
                    ctx.prove(&Side::of(&[(Qty::Node(x), 1)], 1), &Side::one(Qty::Len(a)))
                {
                    let cert = ctx.cert(&[uses]);
                    let taken = tests.iter().copied().filter(|t| cert.whys.iter().any(|why| matches!(why, Why::Known(c) if base(g, *c).0 == base(g, t.0).0))).collect();
                    shown.insert(id as u32, (taken, cert));
                }
            }
            // A choice is no branch where its store is on the side a cut
            // leaves open, where nothing shows the store's index, and
            // where the index is free and the choice is not on the stop.
            let mut more = plain.clone();
            for (&choice, &(set, on)) in stores.iter().filter(|(choice, _)| !plain.contains(choice))
            {
                let FNode::AIte(c, ..) = g.nodes[choice as usize] else {
                    unreachable!("a choice of arrays")
                };
                let (o, flip) = base(g, c);
                let open = cuts.get(&o).is_some_and(|cut| (on != flip) != cut.and);
                let by_way = shown.get(&set).is_some_and(|(taken, _)| !taken.is_empty());
                let inside = by_way
                    || ((self.free[unit].contains(&set) || shown.contains_key(&set))
                        && stops == Some(o));
                if open || !inside {
                    more.insert(choice);
                }
            }
            if more != plain {
                plain = more;
                continue;
            }
            // Keep the first stop separate when it pays for the counter,
            // even if every index is already bounded on both sides.
            let guard = unit.checked_sub(1).and_then(|b| self.guards.get(&b));
            let takes = |cut: &Cut| {
                shown
                    .values()
                    .any(|(taken, _)| taken.iter().any(|t| t.0 == cut.first || t.0 == cut.second))
            };
            // Even an independently safe load can be avoided. Only
            // split a scalar guard when its right operand actually
            // contains a load private to that side. A shared read, a
            // store, and a word-valued AND are never a reason to split.
            let saves_load = |o: u32, cut: &Cut| {
                if need[o as usize].is_some()
                    || !g
                        .nodes
                        .iter()
                        .any(|n| matches!(n, FNode::Ite(c,..) if base(g,*c).0 == o))
                {
                    return false;
                }
                let mut seen = HashSet::new();
                let mut todo = vec![cut.second];
                while let Some(v) = todo.pop() {
                    if !seen.insert(v)
                        || !need[v as usize]
                            .as_ref()
                            .is_some_and(|t| t.contains(&(cut.first, cut.and)))
                    {
                        continue;
                    }
                    match g.nodes[v as usize] {
                        FNode::AGet(..) if self.free[unit].contains(&v) => return true,
                        FNode::IsZero(_)
                        | FNode::Eq(..)
                        | FNode::Lt(..)
                        | FNode::SLt(..)
                        | FNode::Or(..)
                        | FNode::And(..) => todo.extend(g.nodes[v as usize].reads()),
                        _ => {}
                    }
                }
                false
            };
            let before = cuts.len();
            cuts.retain(|&o, cut| {
                takes(cut)
                    || (stops == Some(o) && guard == Some(&base(g, cut.first).0))
                    || (self.split_reads && saves_load(o, cut))
            });
            if cuts.len() == before {
                break shown;
            }
        };
        let mut lines = Vec::new();
        let line = |x: u32, a: u32, cert: &Cert| format!("BG {unit} {x} {a} ; {}", cert_text(cert));
        for (id, node) in g.nodes.iter().enumerate() {
            if let (FNode::AGet(a, x), Some((taken, cert))) = (*node, shown.get(&(id as u32))) {
                self.held[unit].insert(id as u32, taken.clone());
                lines.push(line(x, a, cert));
            }
        }
        for (id, node) in g.nodes.iter().enumerate() {
            let (FNode::AIte(c, ..), Some(&(set, on)), false) = (
                *node,
                stores.get(&(id as u32)),
                plain.contains(&(id as u32)),
            ) else {
                continue;
            };
            let FNode::ASet(a, x, _) = g.nodes[set as usize] else {
                unreachable!("a store")
            };
            // The tests of the choice's side, and those the index takes.
            let (o, flip) = base(g, c);
            let mut tests: Vec<Test> = match cuts.get(&o) {
                Some(cut) => vec![(cut.first, cut.and), (cut.second, cut.and)],
                None => vec![(o, on != flip)],
            };
            if let Some((taken, cert)) = shown.get(&set) {
                taken
                    .iter()
                    .filter(|t| !tests.contains(t))
                    .copied()
                    .collect::<Vec<_>>()
                    .into_iter()
                    .for_each(|t| tests.push(t));
                lines.push(line(x, a, cert));
            } else {
                // Free: its line again, as owed on the side that stores.
                let mut ctx = end.clone();
                tests.iter().for_each(|&(t, nz)| ctx.assume_all(t, nz));
                ctx.refresh();
                if let Some(uses) =
                    ctx.prove(&Side::of(&[(Qty::Node(x), 1)], 1), &Side::one(Qty::Len(a)))
                {
                    lines.push(line(x, a, &ctx.cert(&[uses])));
                }
            }
            self.stores[unit].insert(id as u32, (set, tests));
        }
        self.lines[unit].extend(lines);
        self.cuts[unit] = cuts;
    }
}
