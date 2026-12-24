use crate::bounds::Test;
use crate::graph::{Body, FGraph, FNode, Requirement};
use ruint::aliases::U256;
use std::collections::BTreeSet;

/// A stretch of memory that holds an array: a parameter's, one that a node
/// of the unit makes, or one that a loop or a call makes and leaves.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) enum Store {
    Param(u32),
    Node(u32),
    Left(u32, u32),
}

/// The stores an array may be in, one of them on each run. Two arrays may
/// share memory where their sets meet.
pub(crate) type Stores = BTreeSet<Store>;

/// What a body does with its arrays: which it may write or inspect
/// beyond their lengths, for each array it leaves the parameter whose
/// place it has, and the stores that one may be in.
#[derive(Clone, Default)]
pub(crate) struct Use {
    pub(crate) writes: Vec<bool>,
    pub(super) reads: Vec<bool>,
    pub(super) roots: Vec<Option<u32>>,
    pub(super) stores: Vec<Stores>,
    pub(super) heap: bool,
}

impl Use {
    /// Whether it needs the entries of its parameter `k`: a loop hands an
    /// array it does not use to the next turn, and a call may return it.
    pub(crate) fn needs(&self, k: u32, counted: bool) -> bool {
        let at = |of: &[bool]| of.get(k as usize) == Some(&true);
        counted || at(&self.reads) || at(&self.writes) || self.returns(k)
    }

    /// Whether an array it leaves may be its parameter `k` itself.
    pub(crate) fn returns(&self, k: u32) -> bool {
        (0..self.stores.len() as u32).any(|j| self.returns_as(j, k))
    }

    /// The same of array `j` that it leaves.
    pub(crate) fn returns_as(&self, j: u32, k: u32) -> bool {
        self.stores.get(j as usize).is_some_and(|s| s.contains(&Store::Param(k)))
    }
}

/// The stores of array node `id`, from those of the nodes before it. A
/// choice laid out as a pointer may be in those of either side. One that
/// copies has a store of its own. `below` is what the bodies do.
pub(crate) fn stores_of(g: &FGraph, readers: &[Vec<usize>], body: Option<&Body>, below: &[Use], stores: &[Stores], id: usize) -> Stores {
    let at = |a: u32| stores[a as usize].clone();
    match g.nodes[id] {
        FNode::AVar(j) => [Store::Param(j)].into(),
        FNode::ANew(..) => [Store::Node(id as u32)].into(),
        FNode::ASet(a, ..) | FNode::ACopy(a, _) => at(a),
        FNode::AIte(c, x, y) => {
            if x == y {
                at(x)
            } else if snapshots(g, c, x, y) {
                at(y)
            } else if materializes(g, readers, body, c, x, y)
                && body.is_none_or(|b| loop_update(b, below, readers, id).is_none())
            {
                [Store::Node(id as u32)].into()
            } else {
                &at(x) | &at(y)
            }
        }
        FNode::ALoop(l, j) => {
            let spec = &g.loops[l as usize];
            let inner = &below[spec.body as usize];
            if let Some(count) = spec.count {
                // With no turn it is what it was. A turn that leaves it
                // anywhere but in its place has it copied into the frame.
                let own = || spec.ainit.get(j as usize).map_or_else(Stores::new, |&a| at(a));
                if inner.roots.get(j as usize) == Some(&Some(j)) {
                    return own();
                }
                let runs = matches!(g.nodes[count as usize], FNode::Num(n) if !n.is_zero());
                let mut all = if runs { Stores::new() } else { own() };
                all.insert(Store::Left(l, j));
                return all;
            }
            // Results may share a store that the call made.
            let made: Stores = inner.stores.iter().flatten().copied().filter(|s| !matches!(s, Store::Param(_))).collect();
            inner.stores.get(j as usize).into_iter().flatten().flat_map(|s| match *s {
                Store::Param(k) => spec.ainit.get(k as usize).map_or_else(Stores::new, |&a| at(a)),
                _ => [Store::Left(l, made.iter().take_while(|m| *m != s).count() as u32)].into(),
            }).collect()
        }
        _ => Stores::new(),
    }
}

/// How many arrays a body takes.
pub(super) fn taken(body: &Body) -> usize {
    let named = body.graph.nodes.iter().filter_map(|node| match node {
        FNode::AVar(j) => Some(*j as usize + 1),
        _ => None,
    });
    named.max().unwrap_or(0).max(body.anext.len())
}

pub(crate) fn array_readers(g: &FGraph) -> Vec<Vec<usize>> {
    let mut readers: Vec<Vec<usize>> = vec![Vec::new(); g.nodes.len()];
    for (id, node) in g.nodes.iter().enumerate() {
        let reads = match *node {
            FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) => {
                g.loops[l as usize].ainit.clone()
            }
            node => node.reads(),
        };
        reads.into_iter().for_each(|x| readers[x as usize].push(id));
    }
    readers
}

// Keep a store with its dependent reads on the continuing side of a
// break. The layout must establish this guard before the physical write.
pub(super) fn read_back(
    g: &FGraph,
    readers: &[Vec<usize>],
    body: Option<&Body>,
    id: usize,
) -> Option<Test> {
    let FNode::ASet(base, ..) = g.nodes[id] else {
        return None;
    };
    let body = body?;
    if body.stop.is_none() || body.anext.contains(&(id as u32)) {
        return None;
    }
    let mut guard = None;
    let mut read = false;
    for &by in &readers[id] {
        match g.nodes[by] {
            FNode::AGet(..) => read = true,
            FNode::AIte(c, x, y) if guard.is_none() && (x == base || y == base) => {
                let (test, flip) = crate::bounds::base(g, c);
                guard = Some((test, (y == base) != flip));
            }
            _ => return None,
        }
    }
    guard.filter(|_| read)
}

// A counted update in a turn can return its input in place on the
// continuing side of a break. Keep the old descriptor on the exit and
// require the update itself to run only on the other side.
pub(super) fn loop_update(
    body: &Body,
    below: &[Use],
    readers: &[Vec<usize>],
    id: usize,
) -> Option<(u32, Test)> {
    let g = &body.graph;
    let FNode::AIte(c, x, y) = g.nodes[id] else {
        return None;
    };
    if body.stop.is_none() || !body.anext.contains(&(id as u32)) {
        return None;
    }
    for (new, old, taken) in [(x, y, true), (y, x, false)] {
        let FNode::ALoop(l, j) = g.nodes[new as usize] else {
            continue;
        };
        let spec = &g.loops[l as usize];
        let inner = &below[spec.body as usize];
        // The result may feed reads before the join, but cannot also
        // escape as a second writable alias of the same buffer.
        if spec.count.is_some()
            && !inner.heap
            && spec.ainit.get(j as usize) == Some(&old)
            && inner.writes.get(j as usize) == Some(&true)
            && inner.roots.get(j as usize) == Some(&Some(j))
            && !body.anext.contains(&new)
            && readers[new as usize]
                .iter()
                .all(|&r| r == id || matches!(g.nodes[r], FNode::AGet(..)))
        {
            let (test, flip) = crate::bounds::base(g, c);
            return Some((new, (test, taken != flip)));
        }
    }
    None
}

pub(super) fn conditional_store(
    g: &FGraph,
    readers: &[Vec<usize>],
    body: Option<&Body>,
    id: usize,
) -> bool {
    let left = |id: usize| body.is_some_and(|body| body.anext.contains(&(id as u32)));
    match g.nodes[id] {
        FNode::ASet(a, ..) => !left(id) && !readers[id].is_empty() && readers[id].iter().all(|&r| matches!(g.nodes[r], FNode::AIte(_, x, y) if (x, y) == (id as u32, a) || (x, y) == (a, id as u32))),
        _ => false,
    }
}

/// The copy that `simplify::snapshot` asks for: always the first side, into
/// a new array as long as it.
fn snapshots(g: &FGraph, c: u32, x: u32, y: u32) -> bool {
    g.nodes[c as usize] == FNode::Num(U256::ONE)
        && matches!(g.nodes[y as usize], FNode::ANew(n, _) if g.nodes[n as usize] == FNode::ALen(x))
}

/// A conditional in-place store and a copy-on-write snapshot already
/// have a destination. Other choices need a fresh header and payload.
pub(super) fn materializes(
    g: &FGraph,
    readers: &[Vec<usize>],
    body: Option<&Body>,
    c: u32,
    x: u32,
    y: u32,
) -> bool {
    x != y
        && read_back(g, readers, body, x as usize).is_none()
        && read_back(g, readers, body, y as usize).is_none()
        && !matches!(g.nodes[x as usize], FNode::ASet(a, ..) if a == y && conditional_store(g, readers, body, x as usize))
        && !matches!(g.nodes[y as usize], FNode::ASet(a, ..) if a == x && conditional_store(g, readers, body, y as usize))
        && !snapshots(g, c, x, y)
}

/// The parameter whose place each array node of a body has, where it has
/// one's; and which parameters the body may write. `below` is the same of
/// the bodies before it, which it may name.
pub(super) fn used(body: &Body, below: &[Use]) -> Use {
    let g = &body.graph;
    let mut root: Vec<Option<u32>> = vec![None; g.nodes.len()];
    let mut writes = vec![false; taken(body)];
    let mut reads = vec![false; taken(body)];
    let readers = array_readers(g);
    let mut choice_allocates = false;
    let mut stores: Vec<Stores> = Vec::with_capacity(g.nodes.len());
    // What touches an array touches each parameter it may be.
    fn mark(all: &mut [bool], of: &Stores) {
        for s in of {
            if let Store::Param(j) = *s {
                all[j as usize] = true;
            }
        }
    }
    for (id, node) in g.nodes.iter().enumerate() {
        let here = stores_of(g, &readers, Some(body), below, &stores, id);
        stores.push(here);
        match *node {
            FNode::AVar(j) => root[id] = Some(j),
            FNode::ASet(a, ..) => {
                root[id] = root[a as usize];
                mark(&mut writes, &stores[a as usize]);
            }
            FNode::Pre(
                _,
                _,
                crate::graph::CallInput::Memory | crate::graph::CallInput::BytePrefix,
                xs,
                _,
            ) => {
                mark(&mut reads, &stores[xs.words()[0] as usize]);
            }
            FNode::AGet(a, _) | FNode::HashArr(a, ..) => {
                mark(&mut reads, &stores[a as usize]);
            }
            FNode::AIte(c, x, y) => {
                if root[x as usize] == root[y as usize]
                    && (!materializes(g, &readers, Some(body), c, x, y)
                        || loop_update(body, below, &readers, id).is_some())
                {
                    root[id] = root[x as usize];
                } else {
                    choice_allocates = true;
                }
                mark(&mut reads, &stores[x as usize]);
                mark(&mut reads, &stores[y as usize]);
            }
            FNode::ACopy(a, _) => {
                root[id] = root[a as usize];
                mark(&mut writes, &stores[a as usize]);
            }
            FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) => {
                let spec = &g.loops[l as usize];
                let inner = &below[spec.body as usize];
                for (k, &a) in spec.ainit.iter().enumerate() {
                    // Calls can return a different arrangement of parameters.
                    if spec.count.is_none() || inner.reads.get(k) == Some(&true) {
                        mark(&mut reads, &stores[a as usize]);
                    }
                    if inner.writes.get(k) == Some(&true) {
                        mark(&mut writes, &stores[a as usize]);
                    }
                }
                if let FNode::ALoop(_, j) = *node {
                    let from = inner.roots.get(j as usize).copied().flatten();
                    // The zero-turn value of a permuted slot is still
                    // its own input. No fixed root describes every exit.
                    root[id] = from
                        .filter(|&k| spec.count.is_none() || k == j)
                        .and_then(|k| spec.ainit.get(k as usize))
                        .and_then(|&a| root[a as usize]);
                }
            }
            _ => {}
        }
    }
    let roots: Vec<_> = body.anext.iter().map(|&a| root[a as usize]).collect();
    let left = body.anext.iter().map(|&a| stores[a as usize].clone()).collect();
    let heap = choice_allocates
        || roots.iter().enumerate().any(|(j, &r)| r != Some(j as u32))
        || g.nodes.iter().any(|n| matches!(n, FNode::ANew(..)))
        || g.loops.iter().any(|l| below[l.body as usize].heap);
    Use {
        writes,
        reads,
        roots,
        stores: left,
        heap,
    }
}

/// What each body does with its arrays, in the order in which they may
/// name each other.
pub(crate) fn uses(bodies: &[Body]) -> Vec<Use> {
    let mut uses = Vec::new();
    for body in bodies {
        uses.push(used(body, &uses));
    }
    uses
}

/// Inclusive upper bounds, for a word or the length of an array. Keep
/// arithmetic in u32 so a bound that could cross the limit is discarded.
pub fn allocation_bounds(
    g: &FGraph,
    bodies: &[Body],
    requires: &[Requirement],
) -> Vec<Option<u32>> {
    use FNode::*;
    let small = |n: U256| (n <= U256::from(u32::MAX)).then(|| n.to::<u32>());
    let mut uses = Vec::new();
    for body in bodies {
        uses.push(used(body, &uses));
    }
    let mut bounds = vec![None; g.nodes.len()];
    for &(r, _, _) in requires {
        let (x, y, strict) = match g.nodes[r as usize] {
            Lt(x, y) => (x, y, true),
            IsZero(test) => match g.nodes[test as usize] {
                Lt(y, x) => (x, y, false),
                _ => continue,
            },
            _ => continue,
        };
        if let Num(n) = g.nodes[y as usize] {
            if let Some(cap) = n.checked_sub(U256::from(strict as u8)).and_then(small) {
                let bound = &mut bounds[x as usize];
                *bound = Some(cap.min(bound.unwrap_or(cap)));
            }
        }
    }
    // A counted accumulator may increase by at most d per turn on
    // either side of a choice. An early exit only reduces the count.
    let growth = |b: &Body, j: u32| {
        let mut delta = Vec::<Option<u32>>::new();
        for &op in &b.graph.nodes {
            let step = |x: u32| delta[x as usize];
            let add = |x, y: u32| match b.graph.nodes[y as usize] {
                Num(n) => step(x)?.checked_add(small(n)?),
                _ => None,
            };
            delta.push(match op {
                WVar(i) if i == j => Some(0),
                WAdd(x, y) => add(x, y).or_else(|| add(y, x)),
                Ite(_, x, y) => step(x).zip(step(y)).map(|(a, b)| a.max(b)),
                _ => None,
            });
        }
        delta[*b.next.get(j as usize)? as usize]
    };
    for (id, &op) in g.nodes.iter().enumerate() {
        let at = |x: u32| bounds[x as usize];
        let infer = || match op {
            Num(n) => small(n),
            ALen(x) | ANew(x, _) | ASet(x, ..) | ACopy(x, _) => at(x),
            ALit(t) => u32::try_from(g.tables[t as usize].len()).ok(),
            ALoop(l, j) => {
                let lp = &g.loops[l as usize];
                let root = (*uses[lp.body as usize].roots.get(j as usize)?)?;
                if lp.count.is_some() && root != j {
                    return None;
                }
                at(*lp.ainit.get(root as usize)?)
            }
            WLoop(l, j) => {
                let lp = &g.loops[l as usize];
                let count = at(lp.count?)?;
                let step = growth(&bodies[lp.body as usize], j)?;
                at(*lp.init.get(j as usize)?)?.checked_add(count.checked_mul(step)?)
            }
            // [a:b] takes zero turns when b < a, else b - a.
            Ite(c, x, y) => {
                let other = match (g.nodes[c as usize], g.nodes[y as usize]) {
                    (Lt(b, a), WSub(u, v)) if (b, a) == (u, v) => at(b),
                    _ => at(y),
                };
                Some(at(x)?.max(other?))
            }
            AIte(_, x, y) => Some(at(x)?.max(at(y)?)),
            ShlBy(k, x) => small(U256::from(at(x)?).checked_shl(at(k)? as usize)?),
            ShrBy(k, x) => match g.nodes[k as usize] {
                Num(n) => small(U256::MAX >> n.saturating_to::<usize>().min(256)),
                _ => at(x),
            },
            WMul(x, y) => at(x)?.checked_mul(at(y)?),
            WAdd(x, y) => at(x)?.checked_add(at(y)?),
            And(x, y) => at(x).or(at(y)),
            _ => None,
        };
        if let Some(cap) = infer() {
            bounds[id] = Some(cap.min(bounds[id].unwrap_or(cap)));
        }
    }
    bounds
}

/// Whether a node is 0 or 1 whatever it is computed from.
pub(super) fn is_bit(g: &FGraph, c: u32) -> bool {
    match g.nodes[c as usize] {
        FNode::Lt(..) | FNode::Eq(..) | FNode::IsZero(_) | FNode::SLt(..) => true,
        FNode::And(a, b) | FNode::Or(a, b) => is_bit(g, a) && is_bit(g, b),
        _ => false,
    }
}

/// Which arrays of its state a loop's body leaves as they were: at the
/// end of a turn the array is the parameter, read through the loops of
/// the turn that took it and left it so. `below` is the same of the
/// bodies before it. What the upper check asks of an array read after a
/// loop by the name it had before (`keepOkA`).
pub fn carried(body: &Body, below: &[Vec<bool>]) -> Vec<bool> {
    let g = &body.graph;
    let kept = |j: usize| {
        let mut at = body.anext[j];
        loop {
            match g.nodes[at as usize] {
                FNode::AVar(k) => return k as usize == j,
                FNode::ALoop(l, k) => {
                    let spec = &g.loops[l as usize];
                    let through = spec.count.is_some()
                        && below[spec.body as usize].get(k as usize) == Some(&true);
                    match spec.ainit.get(k as usize) {
                        Some(&from) if through => at = from,
                        _ => return false,
                    }
                }
                _ => return false,
            }
        }
    };
    (0..body.anext.len()).map(kept).collect()
}
