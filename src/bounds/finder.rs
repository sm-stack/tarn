use super::certificate::{bound_text, cert_text, join, nums, qty_text};
use super::linear::WORD;
use super::loops::{params, progress, shapes, stop_test, through};
use super::{base, small, Bound, Cert, Ctx, Finder, Found, Qty, Side, Uses, Why};
use crate::graph::{Body, FGraph, FNode, Requirement};
use std::collections::{HashMap, HashSet};

// A caller's comparison can leave the literal on the right as a graph
// node. This is only a candidate. The entry certificate must prove it.
fn comparison_ceiling(ctx: &Ctx, arg: u32) -> Option<u128> {
    ctx.known
        .iter()
        .filter_map(|fact| {
            let Bound::Le(l, r) = fact else { return None };
            if l.ts != [(Qty::Node(arg), 1)] || r.k != 0 {
                return None;
            }
            let &[(Qty::Node(id), 1)] = r.ts.as_slice() else {
                return None;
            };
            let FNode::Num(k) = ctx.g.nodes[id as usize] else {
                return None;
            };
            small(k)?.checked_sub(l.k)
        })
        .min()
}

/// A word under a literal mask is at most the mask.
fn learn_mask(ctx: &mut Ctx, x: u32) {
    let FNode::And(p, q) = ctx.g.nodes[x as usize] else { return };
    for mask in [p, q] {
        if let FNode::Num(m) = ctx.g.nodes[mask as usize] {
            if let Some(k) = small(m) {
                ctx.add(
                    Bound::Le(Side::one(Qty::Node(x)), Side::num(k)),
                    Why::Mask(x, mask),
                    vec![],
                );
            }
        }
    }
}

impl<'a> Finder<'a> {
    pub(super) fn unit_graph(&self, unit: usize) -> &'a FGraph {
        match unit {
            0 => self.graph,
            b => &self.bodies[b - 1].graph,
        }
    }

    /// One unit from the bounds it starts with: its accesses, and the
    /// loops and calls it names. What is known where it ends.
    fn unit(&mut self, unit: usize, hyps: &[Bound], ctr: Option<u32>) -> Ctx<'a> {
        let g = self.unit_graph(unit);
        let mut ctx = Ctx::new(g, ctr, hyps);
        ctx.more = self.more;
        ctx.wide = self.wide;
        ctx.hot = self.hot;
        ctx.word_bounds = self.word_bounds;
        ctx.stride_bounds = self.stride_bounds;
        // A wide caller can ask for thousands of speculative invariants
        // at every loop. Bound the search for each independently. Failure
        // to prove an index always falls back to a guarded access.
        if self.graph.nodes.len() > 768 || self.bodies.len() > 12 {
            ctx.budget = if g.nodes.len() > 256 {
                8
            } else if self.hot {
                48
            } else {
                256
            };
        }
        self.free[unit].clear();
        self.held[unit].clear();
        self.stores[unit].clear();
        self.cuts[unit].clear();
        self.windows[unit].clear();
        self.lines[unit].clear();
        let mut seen: HashSet<u32> = HashSet::new();
        // In a helper, as at entry, a requirement holds only past its test.
        let requires = if unit == 0 {
            self.requires.clone()
        } else {
            self.bodies[unit - 1].requires.iter().map(|q| q.0).collect()
        };
        let mut at: HashMap<u32, Ctx<'a>> = HashMap::new();
        for (id, node) in g.nodes.iter().enumerate() {
            let id = id as u32;
            for &r in requires.iter().filter(|&&r| r < id) {
                ctx.assume(r, true);
            }
            match *node {
                FNode::AGet(a, x) | FNode::ASet(a, x, _) => {
                    // Learn masks at the access. Arithmetic far from
                    // an index need not enter the linear search.
                    learn_mask(&mut ctx, x);
                    ctx.refresh();
                    let proof =
                        || ctx.prove(&Side::of(&[(Qty::Node(x), 1)], 1), &Side::one(Qty::Len(a)));
                    if let Some(uses) = (if self.fixed {
                        ctx.fixed_index(x, a)
                    } else {
                        None
                    })
                    .or_else(proof)
                    .or_else(|| ctx.stride_index(x, a))
                    {
                        let cert = ctx.cert(&[uses]);
                        self.free[unit].insert(id);
                        self.lines[unit].push(format!("BG {unit} {x} {a} ; {}", cert_text(&cert)));
                    } else {
                        if self.fixed && !self.wide && ctx.wide_floors(a, 4).into_iter().max() > ctx.length_floor(a) {
                            self.told.insert(unit);
                        }
                        if unit == 0 {
                            at.insert(id, ctx.clone());
                        }
                    }
                }
                FNode::HashArr(a, start, count, 32)
                    if g.nodes[start as usize] != FNode::Num(ruint::aliases::U256::ZERO) =>
                {
                    learn_mask(&mut ctx, start);
                    learn_mask(&mut ctx, count);
                    ctx.refresh();
                    let end = Side::of(&[(Qty::Node(start), 1), (Qty::Node(count), 1)], 0);
                    if let Some(uses) = ctx.prove(&end, &Side::one(Qty::Len(a))) {
                        let cert = cert_text(&ctx.cert(&[uses]));
                        self.windows[unit].insert(id);
                        self.lines[unit].push(format!("BH {unit} {start} {count} {a} ; {cert}"));
                    }
                }
                FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) if seen.insert(l) => {
                    ctx.refresh();
                    self.site(unit, &mut ctx, l);
                }
                _ => {}
            }
        }
        ctx.refresh();
        if unit == 0 {
            self.paths(0, &ctx, &at, &self.requires.clone(), &[], None);
        }
        ctx
    }

    /// A loop or a call where it is named: the bounds its body starts
    /// with, owed here; the body; and what is known here after it.
    fn site(&mut self, unit: usize, ctx: &mut Ctx<'a>, l: u32) {
        let g = self.unit_graph(unit);
        let spec = g.loops[l as usize].clone();
        let (b, body) = (spec.body as usize, &self.bodies[spec.body as usize]);
        let (words, arrays) = (spec.init.len(), spec.ainit.len());
        let p = params(body, words, arrays, spec.count.is_some());
        let ghosts: Vec<Qty> = spec.ainit.iter().map(|&a| Qty::Len(a)).collect();
        let key = format!("{unit} {b} {} {}", nums(&spec.init), nums(&spec.ainit));
        // A body's quantity as it is where the body starts.
        let enter = |q: Qty| -> Option<Qty> {
            match q {
                Qty::Ghost(i) => ghosts.get(i as usize).copied(),
                Qty::Node(v) if Some(v) == p.ctr => spec.count.map(Qty::Node),
                Qty::Node(v) => p
                    .words
                    .iter()
                    .position(|w| *w == Some(v))
                    .map(|j| Qty::Node(spec.init[j])),
                Qty::Len(a) => p
                    .arrays
                    .iter()
                    .position(|w| *w == Some(a))
                    .map(|k| Qty::Len(spec.ainit[k])),
            }
        };
        let literal = self.fixed;
        let owed = |ctx: &Ctx, b: &Bound| {
            through(b, &enter).and_then(|(l, r)| ctx.prove_shape(&l, &r, literal))
        };
        let shared = self.sites[b] > 1;
        let fixed = shared && self.inv[b].is_some();
        let scalar = self.hot && spec.count.is_none() && arrays == 0;
        let mut inv: Vec<Bound> = match &self.inv[b] {
            Some(inv) if shared => inv
                .iter()
                .filter(|c| owed(ctx, c).is_some())
                .cloned()
                .collect(),
            _ if scalar => vec![],
            _ => shapes(&p, self.more)
                .into_iter()
                .filter(|c| owed(ctx, c).is_some())
                .collect(),
        };
        // A remote transform must accept every payload length. Internal
        // counted loops and local allocations retain their own bounds.
        let remote = self.satellites
            && spec.count.is_none()
            && arrays == 1
            && spec.init.is_empty()
            && body.next.is_empty()
            && body.anext.len() == 1;
        let mut lengths = Vec::new();
        if self.fixed && !remote {
            for (j, (&array, &arg)) in p.arrays.iter().zip(&spec.ainit).enumerate() {
                let Some(a) = array else { continue };
                if !self.wide {
                    let most = ctx.wide_floors(arg, 4).into_iter().max();
                    let known = self.floors.entry((b, j)).or_default();
                    known.insert((unit, l), most.unwrap_or(0));
                    // Or a caller has less than another, which one guess
                    // for the first of them does not say.
                    if most.is_some() && (most > ctx.length_floor(arg) || known.values().any(|&k| Some(k) != most)) {
                        self.told.insert(b + 1);
                    }
                    if fixed {
                        continue;
                    }
                }
                let floor = |k| Bound::Le(Side::num(k), Side::one(Qty::Len(a)));
                let shown = ctx.length_floors(arg).into_iter().find(|&k| owed(ctx, &floor(k)).is_some());
                let Some(mut k) = shown else { continue };
                if self.wide && shared {
                    // The least of what each place that names it gives.
                    let known = self.floors.entry((b, j)).or_default();
                    known.insert((unit, l), k);
                    k = known.values().copied().min().unwrap_or(k);
                }
                lengths.push(floor(k));
            }
        }
        // Guess tight bounds on literal arguments and array lengths.
        // Entry and every turn must prove them just like any other shape.
        if self.fixed && !fixed {
            let mut guess = |c: Bound| {
                if !inv.contains(&c) && owed(ctx, &c).is_some() {
                    inv.push(c);
                }
            };
            // Blocking changes r <= n to k*r <= n, with r <= n/k
            // supplying the no-wrap premise for the multiplication.
            if let (Some(r), Some(count)) = (p.ctr, spec.count) {
                for op in &body.graph.nodes {
                    let FNode::WMul(c, i) = *op else { continue };
                    if i != r {
                        continue;
                    }
                    let FNode::Num(k) = body.graph.nodes[c as usize] else {
                        continue;
                    };
                    let Ok(k @ (2 | 4)) = u64::try_from(k) else {
                        continue;
                    };
                    if let Some((n, _)) = ctx.ceiling(count) {
                        guess(Bound::Le(Side::one(Qty::Node(r)), Side::num(n)));
                    }
                    for (&x, &out) in p.words.iter().zip(&body.next) {
                        if x == Some(out) {
                            guess(Bound::Le(
                                Side::of(&[(Qty::Node(r), k)], 0),
                                Side::one(Qty::Node(out)),
                            ));
                        }
                    }
                }
            }
            for (j, (&word, &arg)) in p.words.iter().zip(&spec.init).enumerate() {
                // Only a loop has a back edge. A function can return fewer
                // words than it takes, or no words at all.
                if spec.count.is_some() && word != body.next.get(j).copied() {
                    continue;
                }
                // Keep both ends of a variable shift across the back edge.
                // Only carry candidates whose entry and preservation check.
                if let Some(x) = word.filter(|&x| {
                    self.word_bounds
                        && body
                            .graph
                            .nodes
                            .iter()
                            .any(|op| matches!(*op, FNode::ShrBy(s, _) if s == x))
                }) {
                    let v = Side::one(Qty::Node(x));
                    guess(Bound::Le(Side::num(1), v.clone()));
                    for k in [1, 3, 7, 15, 31, 59] {
                        let bound = Bound::Le(v.clone(), Side::num(k));
                        if owed(ctx, &bound).is_some() {
                            guess(bound);
                            break;
                        }
                    }
                }
                if let (Some(x), Some(&k)) = (word, self.maxima.get(&(b, j))) {
                    guess(Bound::Le(Side::one(Qty::Node(x)), Side::num(k)));
                    continue;
                }
                if let Some(x) = word.filter(|_| self.more || spec.count.is_none()) {
                    // A counted index n-r is strictly below n during a turn.
                    let limit = match g.nodes[arg as usize] {
                        FNode::WSub(n, _) => ctx.ceiling(n).and_then(|(k, _)| k.checked_sub(1)),
                        _ => None,
                    }
                    .or_else(|| ctx.ceiling(arg).map(|(k, _)| k))
                    .or_else(|| match spec.count {
                        None => comparison_ceiling(ctx, arg),
                        Some(_) => None,
                    });
                    if let Some(k) = limit.filter(|&k| k < 1 << 32) {
                        guess(Bound::Le(Side::one(Qty::Node(x)), Side::num(k)));
                    }
                }
                if let (Some(x), FNode::Num(k)) = (word, g.nodes[arg as usize]) {
                    if let Some(k) = small(k) {
                        guess(Bound::Le(Side::one(Qty::Node(x)), Side::num(k)));
                    }
                }
            }
            lengths.into_iter().for_each(&mut guess);
        }
        // What a turn leaves of a quantity, and the bounds a turn keeps.
        let turned = |q: Qty| -> Option<Qty> {
            match q {
                Qty::Ghost(i) => Some(Qty::Ghost(i)),
                Qty::Node(v) if Some(v) == p.ctr => Some(q),
                Qty::Node(v) => p
                    .words
                    .iter()
                    .position(|w| *w == Some(v))
                    .map(|j| Qty::Node(body.next[j])),
                Qty::Len(a) => p
                    .arrays
                    .iter()
                    .position(|w| *w == Some(a))
                    .map(|k| Qty::Len(body.anext[k])),
            }
        };
        let after = |c: &Bound| -> Option<(Side, Side)> {
            let Bound::Le(l, r) = c else { return None };
            let turns = |s: &Side| {
                s.ts.iter()
                    .filter(|t| Some(t.0) == p.ctr.map(Qty::Node))
                    .map(|t| t.1 as u128)
                    .sum::<u128>()
            };
            let (mut tl, mut tr) = through(c, &turned)?;
            tl.k += turns(r);
            tr.k += turns(l);
            Some((tl, tr))
        };
        if !fixed && self.hot && spec.count.is_some() {
            for &a in p.arrays.iter().flatten() {
                let c = Bound::Le(Side::of(&[(Qty::Len(a), 1)], 1), Side::num(WORD as u128));
                if !inv.contains(&c) && owed(ctx, &c).is_some() {
                    inv.push(c);
                }
            }
            for &x in p.words.iter().flatten() {
                let c = Bound::Le(Side::of(&[(Qty::Node(x), 1)], 1), Side::num(WORD as u128));
                if !inv.contains(&c) && owed(ctx, &c).is_some() {
                    inv.push(c);
                }
            }
        }
        let ways: Vec<(&str, bool)> = match (spec.count, body.stop) {
            (None, _) => vec![],
            (Some(_), None) => vec![("go", false)],
            (Some(_), Some(_)) => vec![("go", false), ("stop", true)],
        };
        let (end, rounds, split) = loop {
            let mut split = None;
            let end = self.unit(b + 1, &inv, spec.count.map(|_| words as u32));
            let mut rounds = Vec::new();
            let mut kept = vec![true; inv.len()];
            for &(way, stops) in &ways {
                let mut at = end.clone();
                if let Some(stop) = body.stop {
                    let (test, nz) = stop_test(&body.graph, stop);
                    at.assume(test, nz == stops);
                }
                at.refresh();
                let shown = |at: &Ctx| -> Vec<Option<Uses>> {
                    inv.iter()
                        .map(|c| after(c).and_then(|(l, r)| at.prove_shape(&l, &r, literal)))
                        .collect()
                };
                let uses = shown(&at);
                if uses.iter().all(|u| u.is_some()) {
                    let uses: Vec<Uses> = uses.into_iter().flatten().collect();
                    rounds.push(format!("BR {b} {way} ; {}", cert_text(&at.cert(&uses))));
                    continue;
                }
                // Only continuing turns carry a side proof across a join.
                // At a stop the generator needs a single certificate there.
                if !self.more || stops {
                    uses.iter()
                        .enumerate()
                        .for_each(|(i, u)| kept[i] &= u.is_some());
                    continue;
                }
                // What a turn leaves is a choice: a bound it keeps on
                // each side of one test of the turn is kept, shown a
                // side at a time. The test that keeps the most.
                let mut tests: Vec<u32> = Vec::new();
                for node in &body.graph.nodes {
                    let FNode::Ite(c, ..) = *node else { continue };
                    let o = base(&body.graph, c).0;
                    let settled = at
                        .known
                        .iter()
                        .any(|k| matches!(k, Bound::Sign(n, _) if *n == o || *n == c));
                    if !settled && !tests.contains(&o) && tests.len() < 6 {
                        tests.push(o);
                    }
                }
                let count = |uses: &[Option<Uses>]| uses.iter().filter(|u| u.is_some()).count();
                let mut best: (usize, Vec<bool>, Vec<String>) = (
                    count(&uses),
                    uses.iter().map(|u| u.is_some()).collect(),
                    Vec::new(),
                );
                for t in tests {
                    let sides: Vec<(bool, Ctx, Vec<Option<Uses>>)> = [true, false]
                        .into_iter()
                        .map(|nz| {
                            let mut side = at.clone();
                            side.assume_all(t, nz);
                            side.refresh();
                            let uses = shown(&side);
                            (nz, side, uses)
                        })
                        .collect();
                    let both: Vec<bool> = (0..inv.len())
                        .map(|i| sides.iter().all(|side| side.2[i].is_some()))
                        .collect();
                    let kept_here = both.iter().filter(|k| **k).count();
                    if kept_here > best.0 {
                        let lines = match kept_here == inv.len() {
                            true => sides
                                .iter()
                                .map(|(nz, side, uses)| {
                                    format!(
                                        "BR {b} {way} {t}:{} ; {}",
                                        *nz as u8,
                                        cert_text(&side.cert(
                                            &uses.iter().flatten().cloned().collect::<Vec<Uses>>()
                                        ))
                                    )
                                })
                                .collect(),
                            false => Vec::new(),
                        };
                        if !stops && kept_here == inv.len() {
                            split = Some(t);
                        }
                        best = (kept_here, both, lines);
                    }
                }
                best.1.iter().enumerate().for_each(|(i, k)| kept[i] &= *k);
                rounds.extend(best.2);
            }
            if kept.iter().all(|&k| k) {
                break (end, rounds, split);
            }
            inv = inv
                .into_iter()
                .zip(kept)
                .filter(|(_, k)| *k)
                .map(|(c, _)| c)
                .collect();
        };
        if shared {
            self.changed |= self.inv[b]
                .as_ref()
                .is_some_and(|old| inv.len() < old.len());
            self.inv[b] = Some(inv.clone());
        }
        let roots: Vec<u32> = body
            .next
            .iter()
            .chain(&body.anext)
            .chain(&body.stop)
            .chain(body.requires.iter().map(|(r, _, _)| r))
            .copied()
            .collect();
        let entry: Vec<Uses> = inv
            .iter()
            .map(|c| owed(ctx, c).expect("a bound owed"))
            .collect();
        let mut lines = vec![
            format!("BI {b} ; {}", join(&inv, bound_text)),
            format!(
                "BE {key} ; {} ; {}",
                join(&ghosts, |q| qty_text(*q)),
                cert_text(&ctx.cert(&entry))
            ),
        ];
        lines.extend(rounds);
        // A single site fixes the count and the initial values. Revisit
        // its evidence whenever the enclosing invariant is weakened.
        if self.stops && !shared && body.stop.is_some() && body.ran.is_empty() {
            self.guards.remove(&b);
            if let Some((lt, evidence)) = progress(&spec, body, ctx, &end, split) {
                self.guards.insert(b, lt);
                lines.extend(evidence);
            }
        }
        self.paths(b + 1, &end, &HashMap::new(), &roots, &body.anext, body.stop);
        // What is known after it: of a loop its bounds read where it
        // ends, of a function what its end owes of a few shapes.
        let result = |j: usize| {
            g.nodes
                .iter()
                .position(|n| *n == FNode::WLoop(l, j as u32))
                .map(|x| Qty::Node(x as u32))
        };
        let left = |k: usize| {
            g.nodes
                .iter()
                .position(|n| *n == FNode::ALoop(l, k as u32))
                .map(|x| Qty::Len(x as u32))
        };
        let (mut outs, mut vias, mut uses) = (Vec::new(), Vec::new(), Vec::new());
        let cert = if spec.count.is_some() {
            let leave = |q: Qty| -> Option<Qty> {
                match q {
                    Qty::Ghost(i) => ghosts.get(i as usize).copied(),
                    Qty::Node(v) => p.words.iter().position(|w| *w == Some(v)).and_then(result),
                    Qty::Len(a) => p.arrays.iter().position(|w| *w == Some(a)).and_then(left),
                }
            };
            for (i, c) in inv.iter().enumerate() {
                if let Some((l, r)) = through(c, &leave) {
                    outs.push(Bound::Le(l, r));
                    vias.push(c.clone());
                    uses.push(vec![(i, 1)]);
                }
            }
            Cert {
                hyps: inv.clone(),
                whys: vec![],
                uses,
            }
        } else {
            let mut shapes = Vec::new();
            for (k, &a) in body.anext.iter().enumerate() {
                // What it allocates has a length that no argument says.
                if let Some(n) = end.length_floors(a).into_iter().max().filter(|_| self.fixed) {
                    shapes.push((Bound::Le(Side::num(n), Side::one(Qty::Len(a))), None, k));
                }
                for from in 0..arrays {
                    shapes.push((
                        Bound::Le(Side::one(Qty::Ghost(from as u32)), Side::one(Qty::Len(a))),
                        None,
                        k,
                    ));
                }
                for (j, &x) in body.next.iter().enumerate() {
                    for k0 in [0, 1] {
                        shapes.push((
                            Bound::Le(Side::of(&[(Qty::Node(x), 1)], k0), Side::one(Qty::Len(a))),
                            Some(j),
                            k,
                        ));
                    }
                }
            }
            for (via, j, k) in shapes {
                let Bound::Le(vl, vr) = &via else { continue };
                let Some(found) = end.prove(vl, vr) else {
                    continue;
                };
                // A remote array stub sees only the entry invariant. Do
                // not export a result bound that needs the internal path
                // through a loop or another call in the satellite.
                if self.satellites
                    && arrays == 1
                    && spec.init.is_empty()
                    && body.next.is_empty()
                    && body.anext.len() == 1
                    && end
                        .cert(std::slice::from_ref(&found))
                        .hyps
                        .iter()
                        .any(|h| !inv.contains(h))
                {
                    continue;
                }
                let out = match (j, via.clone()) {
                    (None, Bound::Le(Side { ts, k: n }, _)) if ts.is_empty() => {
                        left(k).map(|len| Bound::Le(Side::num(n), Side::one(len)))
                    }
                    (None, Bound::Le(Side { ts, .. }, _)) => match (ts[0].0, left(k)) {
                        (Qty::Ghost(i), Some(len)) => {
                            Some(Bound::Le(Side::one(ghosts[i as usize]), Side::one(len)))
                        }
                        _ => None,
                    },
                    (Some(j), Bound::Le(Side { k: k0, .. }, _)) => match (result(j), left(k)) {
                        (Some(word), Some(len)) => {
                            Some(Bound::Le(Side::of(&[(word, 1)], k0), Side::one(len)))
                        }
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(out) = out {
                    outs.push(out);
                    vias.push(via);
                    uses.push(found);
                }
            }
            end.cert(&uses)
        };
        let tag = if spec.count.is_some() { "BX" } else { "BK" };
        lines.push(format!(
            "{tag} {key} ; {} ; {} ; {}",
            join(&outs, bound_text),
            join(&vias, bound_text),
            cert_text(&cert)
        ));
        self.lines[unit].extend(lines);
        outs.into_iter().for_each(|out| ctx.hyp(out));
    }
}

pub(super) fn find_with(
    graph: &FGraph,
    bodies: &[Body],
    requires: &[Requirement],
    (more, wide): (bool, bool),
    sites: Vec<usize>,
    options: crate::arrays::Options,
) -> (Found, HashSet<usize>) {
    let units = bodies.len() + 1;
    let mut maxima = HashMap::new();
    for g in std::iter::once(graph).chain(bodies.iter().map(|b| &b.graph)) {
        for spec in &g.loops {
            let b = spec.body as usize;
            if sites[b] < 2 {
                continue;
            }
            for (j, &arg) in spec.init.iter().enumerate() {
                if let FNode::Num(k) = g.nodes[arg as usize] {
                    if let Some(k) = small(k) {
                        let max = maxima.entry((b, j)).or_insert(k);
                        *max = k.max(*max);
                    }
                }
            }
        }
    }
    let mut finder = Finder {
        wide,
        floors: HashMap::new(),
        told: HashSet::new(),
        satellites: options.satellites,
        maxima,
        stops: options.stops,
        changed: false,
        hot: options.hot,
        word_bounds: options.word_bounds,
        stride_bounds: (options.hot || options.satellites) && options.stride_bounds,
        guards: HashMap::new(),
        sites,
        fixed: options.simplify,
        split_reads: options.split_reads,
        graph,
        bodies,
        requires: requires.iter().map(|(r, _, _)| *r).collect(),
        inv: vec![None; bodies.len()],
        more,
        free: vec![HashSet::new(); units],
        held: vec![HashMap::new(); units],
        stores: vec![HashMap::new(); units],
        cuts: vec![HashMap::new(); units],
        windows: vec![HashSet::new(); units],
        lines: vec![Vec::new(); units],
    };
    // The first place that names a shared body guesses for all of them, so
    // go through them once to see what each has.
    if wide {
        finder.unit(0, &[], None);
        finder.inv.fill(None);
        finder.guards.clear();
    }
    // Rebuild entry, exit and access certificates after any weakening.
    // Each replay removes at least one shared hypothesis, so this ends.
    loop {
        finder.changed = false;
        finder.unit(0, &[], None);
        if !finder.changed {
            break;
        }
    }
    let found = Found {
        guards: finder.guards,
        free: finder.free,
        held: finder.held,
        stores: finder.stores,
        cuts: finder.cuts,
        windows: finder.windows,
        lines: finder.lines.into_iter().flatten().collect(),
    };
    (found, finder.told)
}
