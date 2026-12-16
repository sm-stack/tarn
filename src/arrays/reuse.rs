use super::analysis::array_readers;
use crate::graph::{FGraph, FNode};
use ruint::aliases::U256;
use std::collections::HashMap;

/// A private store chain with a literal capacity. No earlier version
/// escapes. All reads of the final version are lanes of the same call.
fn scratch_input(
    g: &FGraph,
    readers: &[Vec<usize>],
    roots: &[u32],
    id: usize,
    a: u32,
) -> Option<(usize, Vec<(u32, u32)>)> {
    use FNode::*;
    let Pre(p, _, kind, args, None) = g.nodes[id] else {
        return None;
    };
    let uses = &readers[a as usize];
    if uses.first() != Some(&id)
        || roots.contains(&a)
        || !uses.iter().all(
            |&r| matches!(g.nodes[r], Pre(q, _, k, xs, None) if q == p && k == kind && xs == args),
        )
    {
        return None;
    }
    let mut base = a;
    let mut stores = Vec::new();
    while let ASet(b, i, v) = g.nodes[base as usize] {
        if readers[b as usize].len() != 1 || roots.contains(&b) {
            return None;
        }
        stores.push((i, v));
        base = b;
    }
    let ANew(n, _) = g.nodes[base as usize] else {
        return None;
    };
    if stores.is_empty() || g.nodes[n as usize] != Num(U256::from(stores.len())) {
        return None;
    }
    stores.reverse();
    Some((base as usize, stores))
}

/// Finish the top-level MAP while source references can still be renamed.
/// Body products are intentionally left to the body simplifier: copyBodyOk
/// and the descending-counter bounds witness recognize explicit products.
pub(crate) fn reuse_prefixes(g: &mut FGraph, roots: &[u32], map: &mut [u32]) {
    reuse_buffers(g, roots, map);
    reduce_products(g, map);
}

/// Simplify.strength checks either operand order. In particular we can
/// lower the 32-byte stride here, after preserving copy recognition in
/// loop bodies. Never change a raw product introduced by lazy_arg: its
/// consumer's certificate depends on seeing that exact multiplication.
pub(crate) fn reduce_products(g: &mut FGraph, map: &mut [u32]) {
    use FNode::*;
    let power = |node| match node {
        WMul(a, b) => [(a, b), (b, a)]
            .into_iter()
            .find_map(|(p, x)| match g.nodes[p as usize] {
                Num(n) if n > U256::ONE && n.is_power_of_two() => Some((n.trailing_zeros(), x)),
                _ => None,
            }),
        _ => None,
    };
    if !g.nodes.iter().any(|&n| power(n).is_some()) {
        return;
    }
    let mut eligible = vec![false; g.nodes.len()];
    for &id in map.iter() {
        eligible[id as usize] = true;
    }
    // Arrays intern SHL 5 as a size or an offset. The resulting .off
    // tag cannot also witness a scalar output, even at the same value.
    let mut scaled = vec![false; g.nodes.len()];
    for &node in &g.nodes {
        if let ANew(x, _) | AGet(_, x) | ASet(_, x, _) = node {
            scaled[x as usize] = true;
        }
        if let WMulMod(a, b, _) | WAddMod(a, b, _) = node {
            eligible[a as usize] = false;
            eligible[b as usize] = false;
        }
    }
    let mut out = FGraph::over(g.modulus);
    let mut to = Vec::with_capacity(g.nodes.len());
    for (id, &node) in g.nodes.iter().enumerate() {
        let next = match power(node) {
            Some((k, x)) if eligible[id] && !(k == 5 && scaled[x as usize]) => {
                ShlBy(out.node(Num(U256::from(k))), to[x as usize])
            }
            _ => node.reading(|v| to[v as usize]),
        };
        to.push(out.node(next));
    }
    out.tables = std::mem::take(&mut g.tables);
    out.loops = std::mem::take(&mut g.loops);
    for lp in &mut out.loops {
        for x in lp.init.iter_mut().chain(&mut lp.ainit).chain(&mut lp.count) {
            *x = to[*x as usize];
        }
    }
    for x in map {
        *x = to[*x as usize];
    }
    *g = out;
}

/// Keep the original initializer in the rewrite certificate so Lean can
/// compare both store chains. Tidy removes it before laying out memory.
fn reuse_buffers(g: &mut FGraph, roots: &[u32], map: &mut [u32]) {
    use crate::graph::CallInput::{BytePrefix, Memory};
    use FNode::*;
    // In straight-line code each input dies at its last projection.
    if !g.loops.is_empty()
        || !g
            .nodes
            .iter()
            .any(|n| matches!(n, Pre(_, _, BytePrefix, ..)))
        || g.nodes
            .iter()
            .any(|n| matches!(n, AIte(..) | AVar(_) | Ite(..)))
    {
        return;
    }
    struct Buffer {
        last: usize,
        capacity: usize,
        array: u32,
    }
    let readers = array_readers(g);
    let mut out = FGraph::over(g.modulus);
    out.tables = g.tables.clone();
    let mut to = Vec::with_capacity(g.nodes.len());
    let mut buffers: Vec<Buffer> = Vec::new();
    let mut inputs = HashMap::new();
    for (id, node) in g.nodes.iter().enumerate() {
        let sent = |x: u32| to[x as usize];
        let mut next = node.reading(sent);
        if let Pre(p, lane, kind @ (BytePrefix | Memory), args, None) = *node {
            let mut words = args.words();
            let a = words[0];
            if let Some((base, stores)) = scratch_input(g, &readers, roots, id, a) {
                let size = stores.len();
                let last = readers[a as usize].last().copied().unwrap_or(id);
                let mut buf = Buffer {
                    last,
                    capacity: size,
                    array: sent(a),
                };
                // Only a byte prefix can read a larger allocation. The
                // final partial word must also be completely overwritten.
                if kind == BytePrefix
                    && (1..=64).contains(&size)
                    && matches!(g.nodes[words[1] as usize], Num(bytes)
                        if bytes <= U256::from(size * 32) && bytes > U256::from((size - 1) * 32))
                    && stores
                        .iter()
                        .enumerate()
                        .all(|(k, &(i, _))| g.nodes[i as usize] == Num(U256::from(k)))
                {
                    let best = buffers
                        .iter()
                        .enumerate()
                        .filter(|(_, b)| b.last < base && b.capacity >= size)
                        .min_by_key(|(_, b)| b.capacity);
                    if let Some((pos, _)) = best {
                        buf = buffers.swap_remove(pos);
                        buf.last = last;
                        for (i, v) in stores {
                            buf.array = out.node(ASet(buf.array, sent(i), sent(v)));
                        }
                        inputs.insert(a, buf.array);
                    }
                }
                buffers.push(buf);
            }
            if let Some(&buf) = inputs.get(&a) {
                words[0] = buf;
                words[1] = sent(words[1]);
                next = Pre(p, lane, kind, args.of(&words), None);
            }
        }
        to.push(out.node(next));
    }
    if !inputs.is_empty() {
        for x in map {
            *x = to[*x as usize];
        }
        *g = out;
    }
}
