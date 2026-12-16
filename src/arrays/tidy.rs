use super::analysis::is_bit;
use crate::graph::{FGraph, FNode, LoopSpec};
use std::collections::HashMap;

/// A graph as `flatten` and the lower check can follow it, and where each
/// node went (`u32::MAX`: nowhere), with where `roots` went; none where it is
/// that already.
///
/// An array read after a loop that took it and left it as it was
/// (`below`: which arrays each body leaves so) is read as what the loop
/// left: the lower check knows a region after a loop only so. A choice
/// of arrays whose other side is a choice that ends in the same array,
/// `aite c a (aite d b a)`, is one choice under both tests, `aite (and
/// (iszero c) d) b a`: what a `break` after a store under a test is.
/// What nothing then needs is left out. `roots` are the nodes the
/// kernel or the body returns, requires and stops at. That the result
/// computes the graph is the upper check's to say (`RefineArr.lean`).
pub fn tidy(
    g: &FGraph,
    roots: &[u32],
    below: &[Vec<bool>],
) -> Option<(FGraph, Vec<u32>, Vec<u32>)> {
    let mut out = FGraph::over(g.modulus);
    out.tables = g.tables.clone();
    let mut to: Vec<u32> = Vec::with_capacity(g.nodes.len());
    // What an array of `out` is read as from here on, and the arrays a
    // loop took and leaves as they were: the loop and the place.
    let mut later: HashMap<u32, u32> = HashMap::new();
    let mut passed: HashMap<u32, (LoopSpec, u32)> = HashMap::new();
    let mut specs: HashMap<u32, LoopSpec> = HashMap::new();
    let mut changed = false;
    fn now(
        out: &mut FGraph,
        later: &mut HashMap<u32, u32>,
        passed: &HashMap<u32, (LoopSpec, u32)>,
        changed: &mut bool,
        mut a: u32,
    ) -> u32 {
        loop {
            if let Some(&next) = later.get(&a) {
                *changed = true;
                a = next;
            } else if let Some((spec, j)) = passed.get(&a) {
                let left = out.loop_arr(spec.clone(), *j);
                later.insert(a, left);
                *changed = true;
                a = left;
            } else {
                return a;
            }
        }
    }
    /// `aite c x (aite c2 x2 y2)`, `y2` the array `x` is, as one choice.
    #[allow(clippy::too_many_arguments)]
    fn joined(
        g: &FGraph,
        out: &mut FGraph,
        later: &mut HashMap<u32, u32>,
        passed: &HashMap<u32, (LoopSpec, u32)>,
        changed: &mut bool,
        to: &[u32],
        c: u32,
        x: u32,
        y: u32,
    ) -> Option<u32> {
        let FNode::AIte(c2, x2, y2) = g.nodes[y as usize] else {
            return None;
        };
        let tx = now(out, later, passed, changed, to[x as usize]);
        if x2 == y2 || now(out, later, passed, changed, to[y2 as usize]) != tx {
            return None;
        }
        let not = out.node(FNode::IsZero(to[c as usize]));
        let bit = if is_bit(g, c2) {
            to[c2 as usize]
        } else {
            let zero = out.node(FNode::IsZero(to[c2 as usize]));
            out.node(FNode::IsZero(zero))
        };
        let test = out.node(FNode::And(not, bit));
        let set = now(out, later, passed, changed, to[x2 as usize]);
        *changed = true;
        Some(out.node(FNode::AIte(test, set, tx)))
    }
    // A choice over a choice is made where the choice inside is, where
    // its test and its array come before that: the store it becomes is
    // then where the source has the store.
    let mut over: HashMap<u32, Vec<u32>> = HashMap::new();
    for (s, node) in g.nodes.iter().enumerate() {
        if let FNode::AIte(c, x, y) = *node {
            if matches!(g.nodes[y as usize], FNode::AIte(..)) && c < y && x < y {
                over.entry(y).or_default().push(s as u32);
            }
        }
    }
    // A store where the test is zero: the choice with its sides
    // exchanged, made where the store is for the same reason.
    let stored = |a: u32, b: u32| matches!(g.nodes[b as usize], FNode::ASet(of, ..) if of == a);
    let mut swapped: HashMap<u32, Vec<u32>> = HashMap::new();
    for (s, node) in g.nodes.iter().enumerate() {
        if let FNode::AIte(c, x, y) = *node {
            if stored(x, y) && !stored(y, x) && c < y {
                swapped.entry(y).or_default().push(s as u32);
            }
        }
    }
    let mut early: HashMap<u32, u32> = HashMap::new();
    for (at, node) in g.nodes.iter().enumerate() {
        let t = |x: u32| to[x as usize];
        // The loop whose first node this is.
        let mut fresh: Option<u32> = None;
        let id = match *node {
            FNode::AIte(..) if early.contains_key(&(at as u32)) => early[&(at as u32)],
            FNode::Loop(l, j) | FNode::WLoop(l, j) | FNode::ALoop(l, j) => {
                if !specs.contains_key(&l) {
                    fresh = Some(l);
                    let spec = &g.loops[l as usize];
                    let ainit: Vec<u32> = spec
                        .ainit
                        .iter()
                        .map(|&a| now(&mut out, &mut later, &passed, &mut changed, t(a)))
                        .collect();
                    let made = LoopSpec {
                        body: spec.body,
                        count: spec.count.map(t),
                        init: spec.init.iter().map(|&i| t(i)).collect(),
                        ainit,
                    };
                    if made.count.is_some() {
                        for (k, &a) in made.ainit.iter().enumerate() {
                            if below[made.body as usize].get(k) == Some(&true) {
                                passed.insert(a, (made.clone(), k as u32));
                            }
                        }
                    }
                    specs.insert(l, made);
                }
                let spec = specs[&l].clone();
                match node {
                    FNode::ALoop(..) => {
                        let left = out.loop_arr(spec.clone(), j);
                        // The loop's own node for an array it leaves as it was.
                        if let Some(&a) = spec
                            .ainit
                            .get(j as usize)
                            .filter(|a| passed.get(a) == Some(&(spec.clone(), j)))
                        {
                            later.insert(a, left);
                        }
                        left
                    }
                    _ => out.loop_out(spec, j, matches!(node, FNode::WLoop(..))),
                }
            }
            FNode::AIte(c, x, y) => {
                match joined(g, &mut out, &mut later, &passed, &mut changed, &to, c, x, y) {
                    Some(one) => one,
                    None => {
                        let (tx, ty) = (
                            now(&mut out, &mut later, &passed, &mut changed, t(x)),
                            now(&mut out, &mut later, &passed, &mut changed, t(y)),
                        );
                        // A store where the test is zero is one where its
                        // ISZERO is not: the sides exchanged.
                        if stored(x, y) && !stored(y, x) {
                            let not = out.node(FNode::IsZero(t(c)));
                            changed = true;
                            out.node(FNode::AIte(not, ty, tx))
                        } else {
                            out.node(FNode::AIte(t(c), tx, ty))
                        }
                    }
                }
            }
            FNode::ASet(a, i, v) => {
                let a = now(&mut out, &mut later, &passed, &mut changed, t(a));
                out.node(FNode::ASet(a, t(i), t(v)))
            }
            FNode::AGet(a, i) => {
                let a = now(&mut out, &mut later, &passed, &mut changed, t(a));
                out.node(FNode::AGet(a, t(i)))
            }
            FNode::ALen(a) => {
                let a = now(&mut out, &mut later, &passed, &mut changed, t(a));
                out.node(FNode::ALen(a))
            }
            FNode::ACopy(a, off) => {
                let a = now(&mut out, &mut later, &passed, &mut changed, t(a));
                out.node(FNode::ACopy(a, t(off)))
            }
            FNode::Pre(
                p,
                ok,
                kind @ (crate::graph::CallInput::Memory | crate::graph::CallInput::BytePrefix),
                xs,
                None,
            ) => {
                let args = xs.words();
                let a = now(&mut out, &mut later, &passed, &mut changed, t(args[0]));
                let words: Vec<_> = std::iter::once(a)
                    .chain(args[1..].iter().copied().map(t))
                    .collect();
                out.node(FNode::Pre(p, ok, kind, xs.of(&words), None))
            }
            FNode::HashArr(a, start, count, width) => {
                let a = now(&mut out, &mut later, &passed, &mut changed, t(a));
                out.node(FNode::HashArr(a, t(start), t(count), width))
            }
            other => out.node(other.reading(t)),
        };
        to.push(id);
        // What a loop leaves of an array it took and left as it was has
        // its node beside the loop's first, read or not: where a source
        // that names it would have it.
        if let Some(spec) = fresh.map(|l| specs[&l].clone()) {
            for (k, &a) in spec.ainit.iter().enumerate() {
                if passed.get(&a) == Some(&(spec.clone(), k as u32)) {
                    let left = out.loop_arr(spec.clone(), k as u32);
                    later.insert(a, left);
                }
            }
        }
        for &outer in swapped.get(&(at as u32)).into_iter().flatten() {
            let FNode::AIte(c, x, y) = g.nodes[outer as usize] else {
                return None;
            };
            let (tx, ty) = (
                now(&mut out, &mut later, &passed, &mut changed, to[x as usize]),
                now(&mut out, &mut later, &passed, &mut changed, to[y as usize]),
            );
            let not = out.node(FNode::IsZero(to[c as usize]));
            changed = true;
            early.insert(outer, out.node(FNode::AIte(not, ty, tx)));
        }
        for &outer in over.get(&(at as u32)).into_iter().flatten() {
            let FNode::AIte(c, x, y) = g.nodes[outer as usize] else {
                return None;
            };
            if let Some(one) = joined(g, &mut out, &mut later, &passed, &mut changed, &to, c, x, y)
            {
                early.insert(outer, one);
            }
        }
    }
    // What a body leaves is read the same way.
    let roots: Vec<u32> = roots
        .iter()
        .map(|&r| now(&mut out, &mut later, &passed, &mut changed, to[r as usize]))
        .collect();
    if !changed
        && !g
            .nodes
            .iter()
            .any(|op| matches!(op, FNode::AIte(..) | FNode::Pre(..)))
    {
        return None;
    }
    let reads = |id: u32| match out.nodes[id as usize] {
        FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) => {
            let spec = &out.loops[l as usize];
            spec.init
                .iter()
                .chain(&spec.ainit)
                .copied()
                .chain(spec.count)
                .collect()
        }
        node => node.reads(),
    };
    // A call leaves every result of its function: where one is read the
    // others stay, as `lower` keeps them.
    let call_of = |id: usize| match out.nodes[id] {
        FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _)
            if out.loops[l as usize].count.is_none() =>
        {
            Some(l)
        }
        _ => None,
    };
    let mut results: HashMap<u32, Vec<u32>> = HashMap::new();
    for id in 0..out.nodes.len() {
        if let Some(l) = call_of(id) {
            results.entry(l).or_default().push(id as u32);
        }
    }
    let mut live = vec![false; out.nodes.len()];
    let mut stack = roots.clone();
    while let Some(id) = stack.pop() {
        if !std::mem::replace(&mut live[id as usize], true) {
            stack.extend(reads(id));
            if let Some(l) = call_of(id as usize) {
                stack.extend(&results[&l]);
            }
        }
    }
    // Projecting a choice or reusing a payload can leave the original
    // array unreachable. Avoid changing certificates for dead scalars alone.
    if !changed
        && !out
            .nodes
            .iter()
            .enumerate()
            .any(|(i, n)| !live[i] && matches!(n, FNode::AIte(..) | FNode::ANew(..)))
    {
        return None;
    }
    let mut kept = FGraph::over(g.modulus);
    kept.tables = g.tables.clone();
    let mut moved = vec![u32::MAX; out.nodes.len()];
    for (id, node) in out.nodes.iter().enumerate() {
        if !live[id] {
            continue;
        }
        let m = |x: u32| moved[x as usize];
        moved[id] = match *node {
            FNode::Loop(l, j) | FNode::WLoop(l, j) | FNode::ALoop(l, j) => {
                let spec = &out.loops[l as usize];
                let spec = LoopSpec {
                    body: spec.body,
                    count: spec.count.map(m),
                    init: spec.init.iter().map(|&i| m(i)).collect(),
                    ainit: spec.ainit.iter().map(|&a| m(a)).collect(),
                };
                match node {
                    FNode::ALoop(..) => kept.loop_arr(spec, j),
                    _ => kept.loop_out(spec, j, matches!(node, FNode::WLoop(..))),
                }
            }
            other => kept.node(other.reading(m)),
        };
    }
    let roots = roots.iter().map(|&r| moved[r as usize]).collect();
    Some((kept, to.iter().map(|&t| moved[t as usize]).collect(), roots))
}
