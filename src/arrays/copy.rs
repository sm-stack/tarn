use crate::graph::{Body, FGraph, FNode, LoopSpec};
use ruint::aliases::U256;
use std::collections::HashMap;

/// The offset a body copies the call's data from: its state is one word
/// and one array, it asks nothing and does not stop, and a turn keeps
/// the word and sets the entry at its place, the word less the turns
/// left, to the word of the data at the offset plus 32 times the place.
/// What the upper check asks of such a body (`copyBodyOk`).
fn copier(body: &Body) -> Option<U256> {
    let node = |x: u32| body.graph.nodes[x as usize];
    if body.ends() {
        return None;
    }
    let (&[kept], &[set]) = (&body.next[..], &body.anext[..]) else {
        return None;
    };
    let (FNode::WVar(0), FNode::ASet(a, i, v)) = (node(kept), node(set)) else {
        return None;
    };
    let (FNode::AVar(0), FNode::WSub(p, q), FNode::Read(t)) = (node(a), node(i), node(v)) else {
        return None;
    };
    let (FNode::WVar(0), FNode::WVar(1), FNode::WAdd(k, u)) = (node(p), node(q), node(t)) else {
        return None;
    };
    let (FNode::Num(from), FNode::WMul(by, of)) = (node(k), node(u)) else {
        return None;
    };
    (node(by) == FNode::Num(U256::from(32)) && of == i && from < U256::from(1u64 << 32))
        .then_some(from)
}

/// A kernel's graph with each loop that fills a new array from the
/// call's data as one node, `ACopy`, and where each node went; none
/// where it has no such loop. The loop runs a body that copies
/// (`copier`) once for each entry of an array just made, as long as a
/// word of the call says, and leaves nothing else that is read.
///
/// Where the bytes its array takes are asked for again, by the array
/// made next or by a hash, the one shift is the size of the array
/// (`flatten`: `sized`).
/// That the result computes the graph is the upper check's to say
/// (`copyOk` in `RefineArr.lean`).
pub fn copies(g: &FGraph, bodies: &[Body]) -> Option<(FGraph, Vec<u32>)> {
    copies_with(g, bodies, false)
}

pub(crate) fn copies_with(g: &FGraph, bodies: &[Body], fixed: bool) -> Option<(FGraph, Vec<u32>)> {
    let named = |l: u32| {
        g.nodes.iter().filter(|node| matches!(**node, FNode::Loop(k, _) | FNode::WLoop(k, _) | FNode::ALoop(k, _) if k == l)).count()
    };
    let mut found: HashMap<usize, U256> = HashMap::new();
    for (id, node) in g.nodes.iter().enumerate() {
        let FNode::ALoop(l, 0) = *node else { continue };
        let spec = &g.loops[l as usize];
        let (Some(count), &[word], &[a]) = (spec.count, &spec.init[..], &spec.ainit[..]) else {
            continue;
        };
        let made = matches!(g.nodes[a as usize], FNode::ANew(n, _) if n == count);
        let said = match g.nodes[count as usize] {
            FNode::Word(_) | FNode::Read(_) => true,
            // The same memory limit as ANew. Neither the byte count
            // nor the last calldata offset can wrap.
            FNode::Num(n) => fixed && n < U256::from(1u64 << 32),
            _ => false,
        };
        if let (true, Some(from)) = (
            word == count && made && said && named(l) == 1,
            copier(&bodies[spec.body as usize]),
        ) {
            found.insert(id, from);
        }
    }
    if found.is_empty() {
        return None;
    }
    let mut out = FGraph::over(g.modulus);
    out.tables = g.tables.clone();
    let mut to: Vec<u32> = Vec::with_capacity(g.nodes.len());
    for (id, node) in g.nodes.iter().enumerate() {
        let t = |x: u32| to[x as usize];
        let at = match *node {
            FNode::ALoop(l, _) if found.contains_key(&id) => {
                let from = out.node(FNode::Num(found[&id]));
                out.node(FNode::ACopy(t(g.loops[l as usize].ainit[0]), from))
            }
            FNode::Loop(l, j) | FNode::WLoop(l, j) | FNode::ALoop(l, j) => {
                let spec = &g.loops[l as usize];
                let spec = LoopSpec {
                    body: spec.body,
                    count: spec.count.map(t),
                    init: spec.init.iter().map(|&i| t(i)).collect(),
                    ainit: spec.ainit.iter().map(|&a| t(a)).collect(),
                };
                match node {
                    FNode::ALoop(..) => out.loop_arr(spec, j),
                    _ => out.loop_out(spec, j, matches!(node, FNode::WLoop(..))),
                }
            }
            other => out.node(other.reading(t)),
        };
        to.push(at);
    }
    Some((out, to))
}
