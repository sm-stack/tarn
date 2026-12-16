//! Arrays out of a kernel: each array is a stretch of memory, and what
//! reads and writes one becomes words and explicit memory operations.
//! Frames with fresh results carry a floor and a cursor. Each allocation
//! writes a length header and initializes the payload even in reused space.
//! At the back edge only changed buffers are packed above the floor.
//! The rest of the optimizer
//! sees words alone. A read-only literal instead becomes a packed code
//! lookup (`Rom`) with no allocation or loop state.
//!
//! An array is its base, a word: the address of its entry 0. Each array of
//! the kernel lies after the one made before it, the first where the
//! code's own memory ends (`Base`). A store gives the base again under a
//! new name, so whatever reads the array after it comes after it. A body
//! takes the base of each of its arrays as a word of its state or an
//! argument more, after its own words, and its length as one more after
//! those; where the source already keeps that length as a word no turn
//! changes, that word is the length.
//!
//! An access tests its index (`guard`): past the end a read is of the
//! word at address 0 and a write puts 0 there, so that word stays 0, which
//! the layout holds to (`codegen::structured`). One whose index is shown
//! to be an entry's (`bounds::find`) has no test: the word at the entry's
//! address is read or written as it is. One whose index only the tests
//! on the way to it show is laid so too, and held to those tests
//! (`FGraph::held`): the layout runs it only inside the branches that
//! say so. Where such a test is an OR or an AND whose first side shows
//! what the second reads, each choice on it is two, one a side
//! (`choice`), so that the layout tests the first side and reads past
//! it; and a store one side of a choice of arrays makes is a store
//! under a choice between the array's base before and after.
//!
//! An array is written in place, so the source may not read one again
//! once it has set an entry of it or given it to a loop or a function
//! that writes it: such a kernel is refused, and so is all else named in
//! the messages below. Nothing here is trusted.
//!
//! A source need not be written so. Before its arrays become memory a
//! copy is made ready (`tidy`): an array read after a loop that only
//! read it is read as what the loop left, and a choice of arrays over a
//! choice is one choice. That the copy computes the source is checked in
//! Lean (`RefineArr.lean`), from where each node went.
//!
//! A loop that fills a new array with words of the call's data, one
//! after another, is one node of that copy (`copies`, `FNode::ACopy`)
//! and one CALLDATACOPY of the code (`FNode::CdCopy`).

use crate::bounds::{Cut, Test};
use crate::graph::{Requirement, Body, FGraph, FNode, LoopSpec};
use ruint::aliases::U256;
use std::collections::HashMap;

/// A kernel with its arrays as memory, and where each node went: an array
/// to its base.
pub struct Flat {
    pub graph: FGraph,
    pub to: Vec<u32>,
    pub bodies: Vec<Body>,
    pub body_to: Vec<Vec<u32>>,
    /// Of the kernel, then of each body: the nodes made here, by number.
    pub why: Vec<HashMap<u32, Why>>,
    /// The bounds that pay for the accesses laid with no test, as lines
    /// of the facts (`bounds`).
    pub bounds: Vec<String>,
    /// The stop comparisons, in the flat bodies' numbering.
    pub guards: HashMap<usize, u32>,
}

/// What a node made here is to the checker, which reads the kernel with
/// its arrays: the witness of its instruction is of the source's nodes.
/// `Inside(i, a)` tests index `i` against the length of array `a`,
/// `Off(i)` is 32 times an index and `Size(a)` 32 times a length, `Mask(v)`
/// a word times a test, `Read`, `Store` and `Hash` the source's node the
/// instruction computes, `Put(r, v)` a store with no test of array `r`'s
/// entry to word `v`, `Copy(r)` the copy of the call's data that array
/// `r` is, and `Plain` an instruction that names none.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Why {
    Inside(u32, u32),
    Off(u32),
    /// An unguarded entry at this byte displacement from region zero.
    Direct(usize),
    Size(u32),
    Plain,
    Mask(u32),
    Read(u32),
    Store(u32),
    Hash(u32),
    Put(u32, u32),
    Copy(u32),
}

impl Why {
    /// The same, its nodes under other names.
    pub fn over(&self, name: &impl Fn(u32) -> u32) -> Why {
        match *self {
            Why::Inside(i, a) => Why::Inside(name(i), name(a)),
            Why::Direct(d) => Why::Direct(d),
            Why::Off(i) => Why::Off(name(i)),
            Why::Size(a) => Why::Size(name(a)),
            Why::Plain => Why::Plain,
            Why::Mask(v) => Why::Mask(name(v)),
            Why::Read(r) => Why::Read(name(r)),
            Why::Store(r) => Why::Store(name(r)),
            Why::Hash(r) => Why::Hash(name(r)),
            Why::Put(r, v) => Why::Put(name(r), name(v)),
            Why::Copy(r) => Why::Copy(name(r)),
        }
    }
}

/// A loop or a call as its unit was flattened: the unit (0 the kernel,
/// `b + 1` body `b`), its place among that unit's loops, whether it is a
/// call, how many words it starts from and the length of each array it
/// starts from.
struct Site {
    unit: usize,
    at: usize,
    call: bool,
    words: usize,
    fixed: Vec<Option<(usize, usize)>>,
    lens: Vec<u32>,
    scratch: Vec<u32>,
}

/// What a body does with its arrays: which it may write or inspect
/// beyond their lengths, and for each
/// array it leaves the parameter whose place it has.
#[derive(Clone, Default)]
struct Use {
    writes: Vec<bool>,
    reads: Vec<bool>,
    roots: Vec<Option<u32>>,
    heap: bool,
}

/// How many arrays a body takes.
fn taken(body: &Body) -> usize {
    let named = body.graph.nodes.iter().filter_map(|node| match node {
        FNode::AVar(j) => Some(*j as usize + 1),
        _ => None,
    });
    named.max().unwrap_or(0).max(body.anext.len())
}

fn array_readers(g: &FGraph) -> Vec<Vec<usize>> {
    let mut readers: Vec<Vec<usize>> = vec![Vec::new(); g.nodes.len()];
    for (id, node) in g.nodes.iter().enumerate() {
        let reads = match *node {
            FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) => g.loops[l as usize].ainit.clone(),
            node => node.reads(),
        };
        reads.into_iter().for_each(|x| readers[x as usize].push(id));
    }
    readers
}

/// A private store chain with a literal capacity. No earlier version
/// escapes. All reads of the final version are lanes of the same call.
fn scratch_input(g: &FGraph, readers: &[Vec<usize>], roots: &[u32], id: usize, a: u32)
    -> Option<(usize, Vec<(u32, u32)>)>
{
    use FNode::*;
    let Pre(p, _, kind, args, None) = g.nodes[id] else { return None };
    let uses = &readers[a as usize];
    if uses.first() != Some(&id) || roots.contains(&a) || !uses.iter().all(|&r|
        matches!(g.nodes[r], Pre(q, _, k, xs, None) if q == p && k == kind && xs == args)) {
        return None;
    }
    let mut base = a;
    let mut stores = Vec::new();
    while let ASet(b, i, v) = g.nodes[base as usize] {
        if readers[b as usize].len() != 1 || roots.contains(&b) { return None; }
        stores.push((i, v));
        base = b;
    }
    let ANew(n, _) = g.nodes[base as usize] else { return None };
    if stores.is_empty() || g.nodes[n as usize] != Num(U256::from(stores.len())) { return None; }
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
        WMul(a, b) => [(a, b), (b, a)].into_iter().find_map(|(p, x)| match g.nodes[p as usize] {
            Num(n) if n > U256::ONE && n.is_power_of_two() => Some((n.trailing_zeros(), x)),
            _ => None,
        }),
        _ => None,
    };
    if !g.nodes.iter().any(|&n| power(n).is_some()) { return; }
    let mut eligible = vec![false; g.nodes.len()];
    for &id in map.iter() { eligible[id as usize] = true; }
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
            Some((k, x)) if eligible[id] && !(k == 5 && scaled[x as usize]) => ShlBy(out.node(Num(U256::from(k))), to[x as usize]),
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
    for x in map { *x = to[*x as usize]; }
    *g = out;
}

/// Keep the original initializer in the rewrite certificate so Lean can
/// compare both store chains. Tidy removes it before laying out memory.
fn reuse_buffers(g: &mut FGraph, roots: &[u32], map: &mut [u32]) {
    use crate::graph::CallInput::{BytePrefix, Memory};
    use FNode::*;
    // In straight-line code each input dies at its last projection.
    if !g.loops.is_empty() || !g.nodes.iter().any(|n| matches!(n, Pre(_, _, BytePrefix, ..)))
        || g.nodes.iter().any(|n| matches!(n, AIte(..) | AVar(_) | Ite(..))) {
        return;
    }
    struct Buffer { last: usize, capacity: usize, array: u32 }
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
                let mut buf = Buffer { last, capacity: size, array: sent(a) };
                // Only a byte prefix can read a larger allocation. The
                // final partial word must also be completely overwritten.
                if kind == BytePrefix && (1..=64).contains(&size)
                    && matches!(g.nodes[words[1] as usize], Num(bytes)
                        if bytes <= U256::from(size * 32) && bytes > U256::from((size - 1) * 32))
                    && stores.iter().enumerate().all(|(k, &(i, _))| g.nodes[i as usize] == Num(U256::from(k)))
                {
                    let best = buffers.iter().enumerate()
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
        for x in map { *x = to[*x as usize]; }
        *g = out;
    }
}

// Keep a store with its dependent reads on the continuing side of a
// break. The layout must establish this guard before the physical write.
fn read_back(g: &FGraph, readers: &[Vec<usize>], body: Option<&Body>, id: usize) -> Option<Test> {
    let FNode::ASet(base, ..) = g.nodes[id] else { return None };
    let body = body?;
    if body.stop.is_none() || body.anext.contains(&(id as u32)) { return None; }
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
fn loop_update(body: &Body, below: &[Use], readers: &[Vec<usize>], id: usize) -> Option<(u32, Test)> {
    let g = &body.graph;
    let FNode::AIte(c, x, y) = g.nodes[id] else { return None };
    if body.stop.is_none() || !body.anext.contains(&(id as u32)) { return None; }
    for (new, old, taken) in [(x, y, true), (y, x, false)] {
        let FNode::ALoop(l, j) = g.nodes[new as usize] else { continue };
        let spec = &g.loops[l as usize];
        let inner = &below[spec.body as usize];
        // The result may feed reads before the join, but cannot also
        // escape as a second writable alias of the same buffer.
        if spec.count.is_some() && !inner.heap && spec.ainit.get(j as usize) == Some(&old)
            && inner.writes.get(j as usize) == Some(&true)
            && inner.roots.get(j as usize) == Some(&Some(j))
            && !body.anext.contains(&new)
            && readers[new as usize].iter().all(|&r| r == id || matches!(g.nodes[r], FNode::AGet(..))) {
            let (test, flip) = crate::bounds::base(g, c);
            return Some((new, (test, taken != flip)));
        }
    }
    None
}

fn conditional_store(g: &FGraph, readers: &[Vec<usize>], body: Option<&Body>, id: usize) -> bool {
    let left = |id: usize| body.is_some_and(|body| body.anext.contains(&(id as u32)));
    match g.nodes[id] {
        FNode::ASet(a, ..) => !left(id) && !readers[id].is_empty() && readers[id].iter().all(|&r| matches!(g.nodes[r], FNode::AIte(_, x, y) if (x, y) == (id as u32, a) || (x, y) == (a, id as u32))),
        _ => false,
    }
}

/// A conditional in-place store and a copy-on-write snapshot already
/// have a destination. Other choices need a fresh header and payload.
fn materializes(g: &FGraph, readers: &[Vec<usize>], body: Option<&Body>, c: u32, x: u32, y: u32) -> bool {
    x != y && read_back(g, readers, body, x as usize).is_none()
        && read_back(g, readers, body, y as usize).is_none()
        && !matches!(g.nodes[x as usize], FNode::ASet(a, ..) if a == y && conditional_store(g, readers, body, x as usize))
        && !matches!(g.nodes[y as usize], FNode::ASet(a, ..) if a == x && conditional_store(g, readers, body, y as usize))
        && !(g.nodes[c as usize] == FNode::Num(U256::ONE)
            && matches!(g.nodes[y as usize], FNode::ANew(n, _) if g.nodes[n as usize] == FNode::ALen(x)))
}

/// The parameter whose place each array node of a body has, where it has
/// one's; and which parameters the body may write. `below` is the same of
/// the bodies before it, which it may name.
fn used(body: &Body, below: &[Use]) -> Use {
    let g = &body.graph;
    let mut root: Vec<Option<u32>> = vec![None; g.nodes.len()];
    let mut writes = vec![false; taken(body)];
    let mut reads = vec![false; taken(body)];
    let readers = array_readers(g);
    let mut choice_allocates = false;
    for (id, node) in g.nodes.iter().enumerate() {
        match *node {
            FNode::AVar(j) => root[id] = Some(j),
            FNode::ASet(a, ..) => {
                root[id] = root[a as usize];
                if let Some(j) = root[id] {
                    writes[j as usize] = true;
                }
            }
            FNode::Pre(_, _, crate::graph::CallInput::Memory | crate::graph::CallInput::BytePrefix, xs, _) => {
                if let Some(j) = root[xs.words()[0] as usize] { reads[j as usize] = true; }
            }
            FNode::AGet(a, _) | FNode::HashArr(a, ..) => {
                if let Some(j) = root[a as usize] { reads[j as usize] = true; }
            }
            FNode::AIte(c, x, y) => {
                if root[x as usize] == root[y as usize] && (!materializes(g, &readers, Some(body), c, x, y)
                    || loop_update(body, below, &readers, id).is_some()) {
                    root[id] = root[x as usize];
                } else {
                    choice_allocates = true;
                }
                for a in [x, y] {
                    if let Some(j) = root[a as usize] { reads[j as usize] = true; }
                }
            }
            FNode::ACopy(a, _) => {
                root[id] = root[a as usize];
                if let Some(j) = root[id] {
                    writes[j as usize] = true;
                }
            }
            FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) => {
                let spec = &g.loops[l as usize];
                let inner = &below[spec.body as usize];
                for (k, &a) in spec.ainit.iter().enumerate() {
                    if let Some(j) = root[a as usize] {
                        // Calls can return a different arrangement of parameters.
                        if spec.count.is_none() || inner.reads.get(k) == Some(&true) {
                            reads[j as usize] = true;
                        }
                    }
                    if let (Some(j), Some(true)) = (root[a as usize], inner.writes.get(k)) {
                        writes[j as usize] = true;
                    }
                }
                if let FNode::ALoop(_, j) = *node {
                    let from = inner.roots.get(j as usize).copied().flatten();
                    // The zero-turn value of a permuted slot is still
                    // its own input. No fixed root describes every exit.
                    root[id] = from.filter(|&k| spec.count.is_none() || k == j)
                        .and_then(|k| spec.ainit.get(k as usize)).and_then(|&a| root[a as usize]);
                }
            }
            _ => {}
        }
    }
    let roots: Vec<_> = body.anext.iter().map(|&a| root[a as usize]).collect();
    let heap = choice_allocates || roots.iter().enumerate().any(|(j, &r)| r != Some(j as u32))
        || g.nodes.iter().any(|n| matches!(n, FNode::ANew(..)))
        || g.loops.iter().any(|l| below[l.body as usize].heap);
    Use { writes, reads, roots, heap }
}

/// Identify arguments that require exclusive ownership at loop or call entry.
pub(crate) fn writes(bodies: &[Body]) -> Vec<Vec<bool>> {
    let mut uses = Vec::new();
    for body in bodies {
        uses.push(used(body, &uses));
    }
    uses.into_iter().map(|u| u.writes).collect()
}

/// Inclusive upper bounds, for a word or the length of an array. Keep
/// arithmetic in u32 so a bound that could cross the limit is discarded.
pub fn allocation_bounds(g: &FGraph, bodies: &[Body], requires: &[Requirement]) -> Vec<Option<u32>> {
    use FNode::*;
    let small = |n: U256| (n <= U256::from(u32::MAX)).then(|| n.to::<u32>());
    let mut uses = Vec::new();
    for body in bodies { uses.push(used(body, &uses)); }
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
                if lp.count.is_some() && root != j { return None; }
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
fn is_bit(g: &FGraph, c: u32) -> bool {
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
                    let through = spec.count.is_some() && below[spec.body as usize].get(k as usize) == Some(&true);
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
pub fn tidy(g: &FGraph, roots: &[u32], below: &[Vec<bool>]) -> Option<(FGraph, Vec<u32>, Vec<u32>)> {
    let mut out = FGraph::over(g.modulus);
    out.tables = g.tables.clone();
    let mut to: Vec<u32> = Vec::with_capacity(g.nodes.len());
    // What an array of `out` is read as from here on, and the arrays a
    // loop took and leaves as they were: the loop and the place.
    let mut later: HashMap<u32, u32> = HashMap::new();
    let mut passed: HashMap<u32, (LoopSpec, u32)> = HashMap::new();
    let mut specs: HashMap<u32, LoopSpec> = HashMap::new();
    let mut changed = false;
    fn now(out: &mut FGraph, later: &mut HashMap<u32, u32>, passed: &HashMap<u32, (LoopSpec, u32)>, changed: &mut bool, mut a: u32) -> u32 {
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
    fn joined(g: &FGraph, out: &mut FGraph, later: &mut HashMap<u32, u32>, passed: &HashMap<u32, (LoopSpec, u32)>, changed: &mut bool, to: &[u32], c: u32, x: u32, y: u32) -> Option<u32> {
        let FNode::AIte(c2, x2, y2) = g.nodes[y as usize] else { return None };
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
                    let ainit: Vec<u32> = spec.ainit.iter().map(|&a| now(&mut out, &mut later, &passed, &mut changed, t(a))).collect();
                    let made = LoopSpec { body: spec.body, count: spec.count.map(t), init: spec.init.iter().map(|&i| t(i)).collect(), ainit };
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
                        if let Some(&a) = spec.ainit.get(j as usize).filter(|a| passed.get(a) == Some(&(spec.clone(), j))) {
                            later.insert(a, left);
                        }
                        left
                    }
                    _ => out.loop_out(spec, j, matches!(node, FNode::WLoop(..))),
                }
            }
            FNode::AIte(c, x, y) => match joined(g, &mut out, &mut later, &passed, &mut changed, &to, c, x, y) {
                Some(one) => one,
                None => {
                    let (tx, ty) = (now(&mut out, &mut later, &passed, &mut changed, t(x)), now(&mut out, &mut later, &passed, &mut changed, t(y)));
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
            },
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
            FNode::Pre(p, ok, kind @ (crate::graph::CallInput::Memory | crate::graph::CallInput::BytePrefix), xs, None) => {
                let args = xs.words();
                let a = now(&mut out, &mut later, &passed, &mut changed, t(args[0]));
                let words: Vec<_> = std::iter::once(a).chain(args[1..].iter().copied().map(t)).collect();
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
            let FNode::AIte(c, x, y) = g.nodes[outer as usize] else { return None };
            let (tx, ty) = (now(&mut out, &mut later, &passed, &mut changed, to[x as usize]), now(&mut out, &mut later, &passed, &mut changed, to[y as usize]));
            let not = out.node(FNode::IsZero(to[c as usize]));
            changed = true;
            early.insert(outer, out.node(FNode::AIte(not, ty, tx)));
        }
        for &outer in over.get(&(at as u32)).into_iter().flatten() {
            let FNode::AIte(c, x, y) = g.nodes[outer as usize] else { return None };
            if let Some(one) = joined(g, &mut out, &mut later, &passed, &mut changed, &to, c, x, y) {
                early.insert(outer, one);
            }
        }
    }
    // What a body leaves is read the same way.
    let roots: Vec<u32> = roots.iter().map(|&r| now(&mut out, &mut later, &passed, &mut changed, to[r as usize])).collect();
    if !changed && !g.nodes.iter().any(|op| matches!(op, FNode::AIte(..) | FNode::Pre(..))) {
        return None;
    }
    let reads = |id: u32| match out.nodes[id as usize] {
        FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) => {
            let spec = &out.loops[l as usize];
            spec.init.iter().chain(&spec.ainit).copied().chain(spec.count).collect()
        }
        node => node.reads(),
    };
    // A call leaves every result of its function: where one is read the
    // others stay, as `lower` keeps them.
    let call_of = |id: usize| match out.nodes[id] {
        FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) if out.loops[l as usize].count.is_none() => Some(l),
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
    if !changed && !out.nodes.iter().enumerate().any(|(i, n)| !live[i] && matches!(n, FNode::AIte(..) | FNode::ANew(..))) {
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
                let spec = LoopSpec { body: spec.body, count: spec.count.map(m), init: spec.init.iter().map(|&i| m(i)).collect(), ainit: spec.ainit.iter().map(|&a| m(a)).collect() };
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
    let (&[kept], &[set]) = (&body.next[..], &body.anext[..]) else { return None };
    let (FNode::WVar(0), FNode::ASet(a, i, v)) = (node(kept), node(set)) else { return None };
    let (FNode::AVar(0), FNode::WSub(p, q), FNode::Read(t)) = (node(a), node(i), node(v)) else { return None };
    let (FNode::WVar(0), FNode::WVar(1), FNode::WAdd(k, u)) = (node(p), node(q), node(t)) else { return None };
    let (FNode::Num(from), FNode::WMul(by, of)) = (node(k), node(u)) else { return None };
    (node(by) == FNode::Num(U256::from(32)) && of == i && from < U256::from(1u64 << 32)).then_some(from)
}

#[derive(Clone, Copy)]
pub struct Options {
    /// Pass the tail scratch cursor through potential satellite calls.
    pub satellites: bool,
    /// Also omit the frontier across scalar-only call chains.
    pub specialize: bool,
    /// Propagate upper bounds through unsigned division and variable masks.
    pub word_bounds: bool,
    /// Reuse the stored word for a read with a proven index bound.
    pub forward: bool,
    /// Try scaled counted-index certificates on dynamic lengths.
    pub stride_bounds: bool,
    pub hot: bool,
    pub stops: bool,
    pub simplify: bool,
    /// Also split guards whose private reads already have bounds.
    pub split_reads: bool,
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
    let named = |l: u32| g.nodes.iter().filter(|node| matches!(**node, FNode::Loop(k, _) | FNode::WLoop(k, _) | FNode::ALoop(k, _) if k == l)).count();
    let mut found: HashMap<usize, U256> = HashMap::new();
    for (id, node) in g.nodes.iter().enumerate() {
        let FNode::ALoop(l, 0) = *node else { continue };
        let spec = &g.loops[l as usize];
        let (Some(count), &[word], &[a]) = (spec.count, &spec.init[..], &spec.ainit[..]) else { continue };
        let made = matches!(g.nodes[a as usize], FNode::ANew(n, _) if n == count);
        let said = match g.nodes[count as usize] {
            FNode::Word(_) | FNode::Read(_) => true,
            // The same memory limit as ANew. Neither the byte count
            // nor the last calldata offset can wrap.
            FNode::Num(n) => fixed && n < U256::from(1u64 << 32),
            _ => false,
        };
        if let (true, Some(from)) = (word == count && made && said && named(l) == 1, copier(&bodies[spec.body as usize])) {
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
                let spec = LoopSpec { body: spec.body, count: spec.count.map(t), init: spec.init.iter().map(|&i| t(i)).collect(), ainit: spec.ainit.iter().map(|&a| t(a)).collect() };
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

/// One unit as it is flattened.
struct Unit<'a> {
    g: &'a FGraph,
    flat: FGraph,
    to: Vec<u32>,
    /// Of each array node: the node its length is, the array of the kernel
    /// or the parameter whose place it has, and whether the source may no
    /// longer read it.
    len: Vec<u32>,
    root: Vec<Option<u32>>,
    /// Byte displacement and capacity by array root. A parameter has a
    /// fixed location only when all callers agree.
    fixed: HashMap<u32, (usize, usize)>,
    /// Entry addresses by region and offset. A write has an independent
    /// ordering edge, so only writes may consume a previous version's hit.
    entries: HashMap<(u32, u32), u32>,
    gone: Vec<bool>,
    /// The loops of the source, as they are in `flat`.
    loops: HashMap<u32, u32>,
    why: HashMap<u32, Why>,
    /// The reads and stores to hold to tests of the source (`hold`).
    holds: Vec<(u32, bool, Vec<Test>)>,
}

impl Unit<'_> {
    fn word(&mut self, node: FNode) -> u32 {
        self.flat.node(node)
    }

    /// Stable slots stay below the frame. Fresh results in increasing
    /// allocation order can slide directly. Otherwise stage all changed
    /// payloads above the high water mark before reusing the old frame.
    fn pack(&mut self, body: &Body, words: usize, arrays: u32, floor: u32, high: u32, next: &mut [u32]) -> Result<u32, String> {
        let changed: Vec<_> = body.anext.iter().enumerate()
            .filter(|&(j, &a)| self.root[a as usize] != Some(j as u32))
            .map(|(j, &a)| (j, a)).collect();
        if changed.is_empty() { return Ok(floor); }
        let roots: Vec<_> = changed.iter().map(|&(_, a)| self.root[a as usize]).collect();
        // A zero-trip nested loop can still point below this frame.
        // Only local allocations are ordered by their node numbers.
        let slide = roots.iter().all(|r| r.is_some_and(|k| k >= arrays &&
            matches!(self.g.nodes[(k - arrays) as usize], FNode::ANew(..) | FNode::ALit(..) | FNode::AIte(..))))
            && roots.windows(2).all(|pair| pair[0] < pair[1]);
        let stride = self.word(FNode::Num(U256::from(32)));
        let mut cursor = if slide { floor } else { high };
        // No destructive transfer before the final observations of this turn.
        for &value in next.iter().chain(&[high]) {
            cursor = self.word(FNode::After(cursor, value));
        }
        if !slide {
            for &(j, a) in &changed {
                let target = self.word(FNode::Reserve(cursor, self.len[a as usize]));
                let bytes = self.sized(a);
                let dst = self.word(FNode::MemCopy(next[words+j], bytes, target));
                next[words+j] = dst;
                cursor = self.word(FNode::WAdd(dst, bytes));
            }
            cursor = self.word(FNode::After(floor, cursor));
        }
        for &(j, a) in &changed {
            let src = self.word(FNode::WSub(next[words+j], stride));
            let payload = self.sized(a);
            let bytes = self.word(FNode::WAdd(payload, stride));
            let header = self.word(FNode::MemCopy(src, bytes, cursor));
            let base = self.word(FNode::WAdd(header, stride));
            next[words+j] = base;
            cursor = self.word(FNode::WAdd(base, payload));
        }
        Ok(cursor)
    }

    /// Scratch begins after *all* allocations, including future ones
    /// which must still read as zero. Counts are separately checked at
    /// ANew. Never use a not-yet-available value to form this address.
    fn scratch(&mut self, saved: &mut Option<u32>) -> Result<u32, String> {
        if let Some(base) = *saved { return Ok(base); }
        let mut base = self.word(FNode::Base(None));
        for (a, node) in self.g.nodes.iter().enumerate() {
            if let FNode::ANew(n, _) = *node {
                let count = match self.g.nodes[n as usize] {
                    FNode::Num(x) => self.word(FNode::Num(x)),
                    _ if self.to[n as usize] != u32::MAX => self.to[n as usize],
                    _ => return Err("a scratch operation precedes a dynamic array length it needs".into()),
                };
                let bytes = self.times32(count, Why::Size(a as u32));
                // A previous bulk copy may already have used this shift as an offset.
                self.why.insert(bytes, Why::Size(a as u32));
                base = self.word(FNode::WAdd(base, bytes));
            }
        }
        *saved = Some(base);
        Ok(base)
    }

    /// A node made here, with what it is to the checker.
    fn made(&mut self, node: FNode, why: Why) -> u32 {
        let id = self.word(node);
        self.why.entry(id).or_insert(why);
        id
    }

    /// 32 times a node: an entry's offset, a stretch's bytes.
    fn times32(&mut self, x: u32, why: Why) -> u32 {
        let five = self.word(FNode::Num(U256::from(5)));
        self.made(FNode::ShlBy(five, x), why)
    }

    /// The bytes array `a` takes, 32 times its length. Where the same
    /// shift was made as an offset, for a copy over the array, it is
    /// the size from here on: the checker adds a size to a start as
    /// where the next array starts, and takes one as a copy's length.
    fn sized(&mut self, a: u32) -> u32 {
        let size = self.times32(self.len[a as usize], Why::Size(a));
        self.why.insert(size, Why::Size(a));
        size
    }

    /// An array the source may still read.
    fn live(&self, a: u32, by: &str) -> Result<(), String> {
        match self.gone[a as usize] {
            true => Err(format!("{by} reads array node {a} after an entry of it was set or a loop or a function wrote it: an array is written in place")),
            false => Ok(()),
        }
    }

    /// 1 where entry `i` of array `a` is one of its entries, and the
    /// address of that entry.
    fn entry(&mut self, a: u32, i: u32) -> (u32, u32) {
        let (base, len, at) = (self.to[a as usize], self.len[a as usize], self.to[i as usize]);
        let inside = self.made(FNode::Lt(at, len), Why::Inside(i, a));
        let offset = self.times32(at, Why::Off(i));
        (inside, self.made(FNode::WAdd(base, offset), Why::Plain))
    }

    fn location(&self, a: u32) -> Option<(usize, usize)> {
        self.fixed.get(&self.root[a as usize]?).copied()
    }

    /// The address of a proven in-bounds entry. Record a displacement
    /// only for a literal that fits the fixed payload.
    fn address(&mut self, a: u32, i: u32, store: bool) -> u32 {
        let (base, at) = (self.to[a as usize], self.to[i as usize]);
        let offset = self.times32(at, Why::Off(i));
        let mut root = base;
        while let FNode::MStore(_, _, prev) = self.flat.nodes[root as usize] {
            root = prev;
        }
        if store {
            if let Some(&addr) = self.entries.get(&(root, offset)) { return addr; }
        }
        let direct = self.location(a).and_then(|(start, len)| {
            let FNode::Num(k) = self.g.nodes[i as usize] else { return None };
            let k = usize::try_from(k).ok()?;
            (k < len).then(|| Why::Direct(start + 32 * k))
        });
        // A distinct literal store can use the current base. Keeping the
        // root live for it would force a redundant copy after unrolling.
        let from = if store && direct.is_none() { root } else { base };
        let addr = self.made(FNode::WAdd(from, offset), direct.unwrap_or(Why::Plain));
        self.entries.entry((root, offset)).or_insert(addr);
        addr
    }

    /// `v` stored at entry `i` of array `a` where `test` is not zero and
    /// the entry is one of the array's; else 0 stored at address 0. `is`
    /// is the source's node the array then is.
    fn store(&mut self, a: u32, i: u32, v: u32, test: Option<u32>, is: u32) -> u32 {
        let (inside, address) = self.entry(a, i);
        let guard = match test {
            Some(test) => self.made(FNode::And(test, inside), Why::Plain),
            None => inside,
        };
        let at = self.made(FNode::WMul(guard, address), Why::Plain);
        let value = self.made(FNode::WMul(guard, self.to[v as usize]), Why::Mask(v));
        self.made(FNode::MStore(at, value, self.to[a as usize]), Why::Store(is))
    }

    /// The word `set` where the test `c` is not zero and `clear` where
    /// it is: one choice, or two where the test is taken a side at a
    /// time (`bounds::Cut`), the second side tested only where the first
    /// leaves the test open, so that the layout computes it there.
    fn choice(&mut self, cuts: &HashMap<u32, Cut>, c: u32, set: u32, clear: u32) -> u32 {
        let (o, flip) = crate::bounds::base(self.g, c);
        let Some(cut) = cuts.get(&o) else {
            // On the test a choice between words is on, where one is on
            // the same node: the layout makes one branch of the two.
            let other = self.g.nodes.iter().find_map(|node| match *node {
                FNode::Ite(d, ..) if crate::bounds::base(self.g, d).0 == o => Some((d, crate::bounds::base(self.g, d).1)),
                _ => None,
            });
            return match other {
                Some((d, turned)) if turned != flip => self.word(FNode::Ite(self.to[d as usize], clear, set)),
                Some((d, _)) => self.word(FNode::Ite(self.to[d as usize], set, clear)),
                None => self.word(FNode::Ite(self.to[c as usize], set, clear)),
            };
        };
        let (set, clear) = if flip { (clear, set) } else { (set, clear) };
        let (first, second) = (self.to[cut.first as usize], self.to[cut.second as usize]);
        // Either way the word the two tests share is on the side taken
        // of both, where the layout makes one block of it
        // (`structured::shared_pairs`): where both must hold, each is
        // tested for not holding.
        let (first, second, shared, rest) = match cut.and {
            true => (self.not(first), self.not(second), clear, set),
            false => (first, second, set, clear),
        };
        let inner = self.word(FNode::Ite(second, shared, rest));
        self.word(FNode::Ite(first, shared, inner))
    }

    /// A test that holds where `test` does not: what it is the ISZERO
    /// of, or its ISZERO.
    fn not(&mut self, test: u32) -> u32 {
        match self.flat.nodes[test as usize] {
            FNode::IsZero(of) => of,
            _ => self.word(FNode::IsZero(test)),
        }
    }

    /// The read or store `node`, of an entry with no test of its index,
    /// may run only where `tests` came out so. One that is also made
    /// where nothing is asked may run anywhere.
    fn hold(&mut self, node: u32, fresh: bool, tests: &[Test]) {
        self.holds.push((node, fresh, tests.to_vec()));
    }

    /// What `hold` was told, once every node has its place: a test may
    /// be a node that comes after the read it is on the way to.
    fn held(&mut self) {
        let mut free: Vec<u32> = Vec::new();
        for (node, fresh, tests) in std::mem::take(&mut self.holds) {
            let tests: Vec<Test> = tests.iter().map(|&(t, nz)| (self.to[t as usize], nz)).collect();
            match self.flat.held.get(&node) {
                _ if tests.is_empty() || free.contains(&node) => {
                    self.flat.held.remove(&node);
                    free.push(node);
                }
                None if !fresh => {}
                Some(known) if known.iter().all(|t| tests.contains(t)) => {}
                _ => {
                    self.flat.held.insert(node, tests);
                }
            }
        }
    }

    /// A node that is 0 or 1 and not zero where `c` is not.
    fn bit(&mut self, c: u32) -> u32 {
        let at = self.to[c as usize];
        if is_bit(self.g, c) {
            return at;
        }
        let zero = self.word(FNode::IsZero(at));
        self.word(FNode::IsZero(zero))
    }
}

/// The kernel with every array as memory. `requires` are the nodes the
/// kernel requires: an array's length must be one a requirement holds
/// below 2^32, so that no address of an entry wraps.
pub fn flatten(graph: &FGraph, bodies: &[Body], requires: &[Requirement]) -> Result<Flat, String> {
    flatten_with(graph, bodies, requires, Options { specialize: false, stops: true, simplify: false, satellites: false, split_reads: true, word_bounds: false, stride_bounds: false, forward: false, hot: false })
}

pub(crate) fn flatten_with(graph: &FGraph, bodies: &[Body], requires: &[Requirement], options: Options) -> Result<Flat, String> {
    crate::verify_ir::graph(graph, &[], bodies, requires)?;
    let mut uses: Vec<Use> = Vec::new();
    for body in bodies {
        uses.push(used(body, &uses));
    }
    // Only bodies that use the tail of memory (directly or through a
    // callee) need another invariant argument after the array lengths.
    let readers = array_readers(graph);
    // A byte-prefix call writes its result at the cursor. Fence the next
    // reservation until that scratch is dead, even in a leaf contract.
    let last_alloc = graph.nodes.iter().rposition(|n| matches!(n, FNode::ANew(..))).unwrap_or(0);
    let before_alloc = &graph.nodes[..last_alloc];
    let prefix_before_alloc = before_alloc.iter().any(|n| matches!(n,
        FNode::Pre(_, _, crate::graph::CallInput::BytePrefix, ..)));
    let filled = graph.nodes.iter().any(|node| matches!(*node, FNode::ANew(_, v)
        if graph.nodes[v as usize] != FNode::Num(U256::ZERO)));
    let nested_heap = graph.loops.iter().any(|l| uses[l.body as usize].heap);
    // A cursor fence between methods would force the preceding call on
    // every path. Literal heap buffers can be initialized independently
    // of their users. Nonempty tables live in code and need no cursor.
    let dispatch_buffers = (graph.loops.is_empty() || filled) && !nested_heap && !requires.is_empty()
        && requires.iter().all(|&(r, ..)| matches!(graph.nodes[r as usize], FNode::Ite(..)))
        && before_alloc.iter().any(|n| matches!(n, FNode::Pre(..)))
        && graph.nodes.iter().all(|op| match *op {
            FNode::ANew(n, v) => matches!(graph.nodes[n as usize], FNode::Num(_))
                && matches!(graph.nodes[v as usize], FNode::Num(_)),
            FNode::ALit(t) => !graph.tables[t as usize].is_empty(),
            FNode::AIte(..) | FNode::HashData(..) | FNode::HashArr(..) => false,
            _ => true,
        });
    let dynamic = dispatch_buffers || prefix_before_alloc || graph.nodes.iter().any(|node| matches!(*node, FNode::AIte(c, x, y) if materializes(graph, &readers, None, c, x, y)))
        || nested_heap || filled;
    // After the final reservation, atomic scratch users can reuse the
    // same address. Chaining them through After would merge their guards.
    let last_reservation = graph.nodes.iter().rposition(|node| match *node {
        FNode::ANew(..) | FNode::AIte(..) => true,
        FNode::ALit(t) => graph.tables[t as usize].is_empty(),
        FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) =>
            uses[graph.loops[l as usize].body as usize].heap,
        _ => false,
    });
    let remote: std::collections::BTreeSet<_> = std::iter::once(graph).chain(bodies.iter().map(|b| &b.graph))
        .flat_map(|g| &g.loops).filter(|l| options.satellites && l.count.is_none()).map(|l| l.body as usize).collect();
    // A word function or a transform that updates its input cannot return a
    // pointer to its private allocations. Reclaim that scratch on return
    // so its ABI is the same as a transform with no nested allocations.
    let scoped = |i: usize| remote.contains(&i) && uses[i].roots.iter().all(Option::is_some);
    let mut needs: Vec<bool> = Vec::new();
    let mut scalar = Vec::with_capacity(bodies.len());
    for b in bodies {
        // Body references are topologically ordered. A counted turn is
        // internal too, but a remote descendant would need payload space.
        let pure = !b.graph.has_arrays() && b.anext.is_empty()
            && !b.graph.nodes.iter().any(|n| matches!(n, FNode::Hash(..) | FNode::HashOf(..) | FNode::Rom(..)))
            && b.graph.loops.iter().all(|lp| lp.ainit.is_empty() && scalar[lp.body as usize]);
        scalar.push(pure);
        // A local word leaf can borrow the caller's frame without
        // touching its allocation frontier. Keep the cursor for any
        // potential remote payload, nested calls or scratch operations.
        let word_leaf = options.hot && !b.graph.has_arrays() && b.graph.loops.is_empty()
            && b.anext.is_empty() && !b.graph.nodes.iter().any(|x| matches!(x, FNode::HashData(..) | FNode::Pre(..)));
        needs.push((remote.contains(&needs.len()) && !word_leaf && !(options.specialize && pure)) || uses[needs.len()].heap || b.graph.nodes.iter().any(|x| matches!(x, FNode::HashData(..) | FNode::Pre(..) | FNode::HashArr(_, _, _, 1..=31)))
            || b.graph.loops.iter().any(|lp| needs[lp.body as usize]));
    }
    let sizes = allocation_bounds(graph, bodies, requires);
    let found = crate::bounds::find_options(graph, bodies, requires, options);
    let mut sites: Vec<Vec<Site>> = bodies.iter().map(|_| Vec::new()).collect();
    // Full expansion leaves the old parent in the body table for replay.
    // Its arguments still need lowering, but it cannot supply a base at
    // runtime. Propagate reachability in the same caller-first order.
    let mut reachable = vec![false; bodies.len() + 1];
    reachable[0] = true;
    let mut flats: Vec<Option<(FGraph, Vec<u32>, Vec<u32>, Vec<u32>, Option<u32>, HashMap<u32, Why>)>> = (0..=bodies.len()).map(|_| None).collect();
    // The kernel, then each body after every unit that may name it.
    for unit in std::iter::once(0).chain((1..=bodies.len()).rev()) {
        let body = unit.checked_sub(1).map(|b| &bodies[b]);
        let g = body.map_or(graph, |body| &body.graph);
        // A body's words and its arrays. The length of each array is a
        // word more after the bases, also where a word of the body's own
        // is that length: the checker knows a length by its place.
        let (mut words, mut arrays, mut call) = (0usize, 0u32, false);
        if let Some(body) = body {
            let mine = &sites[unit - 1];
            arrays = mine.first().map_or_else(|| taken(body), |site| site.lens.len()) as u32;
            call = mine.iter().any(|site| site.call);
            words = mine.first().map_or(body.next.len(), |site| site.words);
            if mine.iter().any(|site| site.call != call || site.words != words || site.lens.len() != arrays as usize) {
                return Err(format!("body {} is given other numbers of words or of arrays in different places", unit - 1));
            }
            // Each place that names it gives the lengths.
            for site in mine {
                flats.get_mut(site.unit).and_then(Option::as_mut).ok_or("unflattened caller")?.0.loops.get_mut(site.at).ok_or("missing caller loop")?.init.extend(site.lens.iter().copied().chain(site.scratch.iter().copied()));
            }
        }
        let carries = body.is_some() && needs[unit - 1];
        let heap = body.map_or(dynamic, |_| uses[unit-1].heap);
        let extras = arrays + u32::from(carries) + u32::from(heap && !call);
        let n = g.nodes.len();
        let mut flat = FGraph::over(g.modulus);
        flat.tables = g.tables.clone();
        let mut fixed = HashMap::new();
        if !dynamic && unit == 0 {
            let mut start = 0usize;
            for (id, node) in g.nodes.iter().enumerate() {
                let FNode::ANew(count, _) = *node else { continue };
                let FNode::Num(len) = g.nodes[count as usize] else { break };
                let Ok(len) = u32::try_from(len) else { break };
                let Some(end) = (len as usize).checked_mul(32).and_then(|d| start.checked_add(d)) else { break };
                fixed.insert(id as u32, (start, len as usize));
                start = end;
            }
        } else if unit > 0 {
            let callers = sites[unit - 1].iter().filter(|s| reachable[s.unit]);
            for k in 0..arrays as usize {
                let Some(loc) = callers.clone().next().and_then(|s| s.fixed[k]) else { continue };
                if callers.clone().all(|s| s.fixed[k] == Some(loc)) {
                    fixed.insert(k as u32, loc);
                }
            }
        }
        let mut u = Unit { g, flat, fixed, entries: HashMap::new(), to: vec![u32::MAX; n], len: vec![u32::MAX; n], root: vec![None; n], gone: vec![false; n], loops: HashMap::new(), why: HashMap::new(), holds: Vec::new() };
        let mut scratch = carries.then(|| u.word(FNode::WVar(words as u32 + 2 * arrays)));
        if heap && body.is_none() { scratch = Some(u.word(FNode::Base(None))); }
        let floor = (heap && body.is_some() && !call).then(|| u.word(FNode::WVar(words as u32 + 2 * arrays + 1)));
        // An entry set only for a choice of arrays to take or leave is
        // stored by the choice, under its test.
        let readers = array_readers(g);
        let left = |id: usize| body.is_some_and(|body| body.anext.contains(&(id as u32)));
        let chosen = |id| conditional_store(g, &readers, body, id);
        let cuts = &found.cuts[unit];
        let by_choice: std::collections::HashSet<u32> = found.stores[unit].values().map(|(set, _)| *set).collect();
        let mut stored = vec![false; n];
        // The array made last, and the node each array of the kernel is now.
        let mut next_base = None;
        let mut call_bases = HashMap::new();
        let (mut last, mut now): (Option<u32>, HashMap<u32, u32>) = (None, HashMap::new());
        // Literal lengths and fills have no dependencies. Reserve the
        // buffers in source order before filling any of them.
        let buffers_first = unit == 0 && dispatch_buffers;
        let order = buffers_first.then(|| {
            let mut order: Vec<_> = (0..n).collect();
            order.sort_by_key(|&id| match g.nodes[id] {
                FNode::Num(_) => 0,
                FNode::ANew(..) => 1,
                _ => 2,
            });
            order
        });
        for id in (0..n).map(|i| order.as_ref().map_or(i, |ids| ids[i])) {
            let node = &g.nodes[id];
            // Node numbers change during sharing. Include the access's
            // ordinal within its body for diagnostics in the project driver.
            let location = |op: &str, why: &str| {
                let nth = g.nodes[..id].iter()
                    .filter(|n| std::mem::discriminant(*n) == std::mem::discriminant(node)).count();
                format!("unit {unit} {op} {nth}: {why}")
            };
            let at = match *node {
                FNode::ALit(t) if heap && g.tables[t as usize].is_empty() => {
                    let zero = u.word(FNode::Num(U256::ZERO));
                    u.len[id] = zero;
                    u.root[id] = Some(arrays + id as u32);
                    let base = u.word(FNode::Reserve(scratch.ok_or("missing scratch address")?, zero));
                    scratch = Some(base);
                    base
                }
                FNode::ALit(t) => {
                    if left(id) || readers[id].iter().any(|&r| !matches!(g.nodes[r],
                        FNode::ALen(a) | FNode::AGet(a, _) if a == id as u32)) {
                        return Err("a literal array is read-only and supports only aget and alen".into());
                    }
                    // No region or allocation. The length is also the only
                    // word needed by an unfurled alen.
                    u.len[id] = u.word(FNode::Num(U256::from(g.tables[t as usize].len())));
                    u.len[id]
                }
                FNode::ANew(count, value) => {
                    if !heap && g.nodes[value as usize] != FNode::Num(U256::ZERO) {
                        return Err(location("anew", "a new array of entries that are not the number 0 is not laid out"));
                    }
                    if heap {
                        let n = u.to[count as usize];
                        u.len[id] = n;
                        u.root[id] = Some(arrays + id as u32);
                        let header = scratch.ok_or("missing scratch address")?;
                        let size = u.sized(id as u32);
                        let base = if g.nodes[value as usize] == FNode::Num(U256::ZERO) {
                            u.made(FNode::Reserve(header, n), Why::Plain)
                        } else {
                            u.made(FNode::Fill(header, n, u.to[value as usize]), Why::Plain)
                        };
                        scratch = Some(u.made(FNode::WAdd(base, size), Why::Plain));
                        base
                    } else {
                        if sizes[count as usize].is_none() {
                            return Err(location("anew", "an array is as long as a node says that no requirement of the kernel holds below 2^32"));
                        }
                        let end = match last {
                            Some(_) if next_base.is_some() => next_base.take(),
                            None => None,
                            Some(before) => {
                                let held = now[&before];
                                u.live(held, "a new array, which lies after the one before it,")?;
                                let size = u.sized(held);
                                Some(u.made(FNode::WAdd(u.to[held as usize], size), Why::Plain))
                            }
                        };
                        (u.len[id], u.root[id], last) = (u.to[count as usize], Some(id as u32), Some(id as u32));
                        u.word(FNode::Base(end))
                    }
                }
                FNode::AVar(j) => {
                    if j >= arrays {
                        return Err("an array parameter outside a body".into());
                    }
                    u.len[id] = u.word(FNode::WVar(words as u32 + arrays + j));
                    u.root[id] = Some(j);
                    u.word(FNode::WVar(words as u32 + j))
                }
                FNode::ASet(a, i, v) => {
                    u.live(a, "a store").map_err(|e| location("aset", &e))?;
                    (u.len[id], u.root[id]) = (u.len[a as usize], u.root[a as usize]);
                    let original = u.to[a as usize];
                    // A recycled base must follow the final observation of
                    // the previous payload, even under late scheduling.
                    if let Some(&read) = readers[a as usize].iter().rev().find(|&&r|
                        r < id && matches!(g.nodes[r], FNode::Pre(..))) {
                        u.to[a as usize] = u.word(FNode::After(original, u.to[read]));
                    }
                    let put = if let Some(test) = read_back(g, &readers, body, id) {
                        u.gone[a as usize] = true;
                        let fresh = u.flat.nodes.len();
                        let put = if found.free[unit].contains(&(id as u32)) {
                            let address = u.address(a, i, true);
                            u.made(FNode::MStore(address, u.to[v as usize], original), Why::Put(id as u32, v))
                        } else {
                            u.store(a, i, v, None, id as u32)
                        };
                        u.hold(put, put as usize >= fresh, &[test]);
                        put
                    } else if by_choice.contains(&(id as u32)) {
                        // Stored by its choice, on the side that sets it.
                        u.to[a as usize]
                    } else if chosen(id) {
                        // Stored here under the choice's test, where that
                        // is computed by now: what a turn leaves is then
                        // there before its first branch. Else by the choice.
                        match readers[id][..] {
                            [choice] if matches!(g.nodes[choice], FNode::AIte(c, ..) if (c as usize) < id) => {
                                let FNode::AIte(c, x, _) = g.nodes[choice] else { return Err("unexpected array node".into()) };
                                let test = if x as usize == id { u.bit(c) } else { u.word(FNode::IsZero(u.to[c as usize])) };
                                u.gone[a as usize] = true;
                                stored[id] = true;
                                u.store(a, i, v, Some(test), choice as u32)
                            }
                            _ => u.to[a as usize],
                        }
                    } else if found.free[unit].contains(&(id as u32)) {
                        u.gone[a as usize] = true;
                        let address = u.address(a, i, true);
                        u.made(FNode::MStore(address, u.to[v as usize], u.to[a as usize]), Why::Put(id as u32, v))
                    } else {
                        u.gone[a as usize] = true;
                        u.store(a, i, v, None, id as u32)
                    };
                    u.to[a as usize] = original;
                    put
                }
                FNode::AIte(c, x, y) => {
                    (u.len[id], u.root[id]) = (u.len[x as usize], u.root[x as usize]);
                    let set = |side: u32, other: u32| match g.nodes[side as usize] {
                        FNode::ASet(a, i, v) if a == other && chosen(side as usize) => Some((a, i, v)),
                        _ => None,
                    };
                    if x == y {
                        u.gone[id] = u.gone[x as usize];
                        u.to[x as usize]
                    } else if g.nodes[c as usize] == FNode::Num(U256::from(1))
                        && matches!(g.nodes[y as usize], FNode::ANew(n, _) if g.nodes[n as usize] == FNode::ALen(x)) {
                        u.live(x, "a snapshot source")?;
                        u.live(y, "a snapshot destination")?;
                        u.gone[y as usize] = true;
                        u.root[id] = u.root[y as usize];
                        let bytes = u.sized(x);
                        u.made(FNode::MemCopy(u.to[x as usize], bytes, u.to[y as usize]), Why::Copy(id as u32))
                    } else if let Some((new, guard)) = body.and_then(|b| loop_update(b, &uses, &readers, id)) {
                        u.live(new, "a guarded loop result")?;
                        u.hold(u.to[new as usize], true, &[guard]);
                        u.len[id] = u.choice(cuts, c, u.len[x as usize], u.len[y as usize]);
                        u.choice(cuts, c, u.to[x as usize], u.to[y as usize])
                    } else if read_back(g, &readers, body, x as usize).is_some() || read_back(g, &readers, body, y as usize).is_some() {
                        u.choice(cuts, c, u.to[x as usize], u.to[y as usize])
                    } else if let Some((set, tests)) = found.stores[unit].get(&(id as u32)) {
                        // The store its side alone makes, with no test:
                        // of a turn that goes on, made past its stop, or
                        // one the side's tests show the index of. The
                        // array is as it was on the other side.
                        let FNode::ASet(a, i, v) = g.nodes[*set as usize] else { return Err("expected array store".into()) };
                        u.live(a, "a store")?;
                        u.gone[a as usize] = true;
                        let address = u.address(a, i, true);
                        let fresh = u.flat.nodes.len();
                        let put = u.made(FNode::MStore(address, u.to[v as usize], u.to[a as usize]), Why::Put(*set, v));
                        u.hold(put, put as usize >= fresh, tests);
                        let (on, off) = if *set == x { (put, u.to[a as usize]) } else { (u.to[a as usize], put) };
                        u.choice(cuts, c, on, off)
                    } else if let Some(&side) = [x, y].iter().find(|&&side| stored[side as usize]) {
                        u.to[side as usize]
                    } else if let Some((a, i, v)) = set(x, y) {
                        u.live(a, "a store")?;
                        let test = u.bit(c);
                        u.gone[a as usize] = true;
                        u.store(a, i, v, Some(test), id as u32)
                    } else if let Some((a, i, v)) = set(y, x) {
                        u.live(a, "a store")?;
                        let test = u.word(FNode::IsZero(u.to[c as usize]));
                        u.gone[a as usize] = true;
                        u.store(a, i, v, Some(test), id as u32)
                    } else {
                        u.live(x, "a choice")?;
                        u.live(y, "a choice")?;
                        let cursor =
                            scratch.ok_or("a conditional store still has other readers")?;
                        let r = id as u32;
                        let test = u.to[c as usize];
                        let n = u.made(
                            FNode::JoinLen(test, u.len[x as usize], u.len[y as usize], r),
                            Why::Size(r),
                        );
                        u.len[id] = n;
                        u.root[id] = Some(arrays + id as u32);
                        let target = u.word(FNode::Reserve(cursor, n));
                        let size = u.sized(r);
                        let result = u.made(
                            FNode::JoinCopy(test, u.to[x as usize], u.to[y as usize], size, target),
                            Why::Copy(r),
                        );
                        scratch = Some(u.word(FNode::WAdd(result, size)));
                        result
                    }
                }
                FNode::AGet(a, i) if matches!(g.nodes[a as usize], FNode::ALit(_)) => {
                    let FNode::ALit(t) = g.nodes[a as usize] else { return Err("unexpected array node".into()) };
                    if g.tables[t as usize].is_empty() {
                        u.len[a as usize]
                    } else {
                        let test = !found.free[unit].contains(&(id as u32));
                        u.made(FNode::Rom(t, u.to[i as usize], test), Why::Read(id as u32))
                    }
                }
                FNode::AGet(a, i) => {
                    u.live(a, "a read").map_err(|e| location("aget", &e))?;
                    let held = found.held[unit].get(&(id as u32));
                    let free = found.free[unit].contains(&(id as u32));
                    // A just-stored word is already live here. Even the
                    // ordinary simplifying layout can use forwardOk without
                    // extending its lifetime across unrelated computations.
                    let adjacent = options.simplify && a + 1 == id as u32
                        && matches!(g.nodes[a as usize], FNode::ASet(_, j, _) if i == j);
                    let writer = (free && (options.forward || adjacent))
                        .then(|| crate::simplify::writer(g, a, i)).flatten();
                    if let Some(v) = writer {
                        u.made(FNode::Forward(u.to[v as usize], id as u32), Why::Read(id as u32))
                    } else if free || held.is_some() {
                        let address = u.address(a, i, false);
                        let fresh = u.flat.nodes.len();
                        let read = u.made(FNode::MLoad(address), Why::Read(id as u32));
                        u.hold(read, read as usize >= fresh, held.map_or(&[], |tests| tests));
                        read
                    } else {
                        let (inside, address) = u.entry(a, i);
                        let at = u.made(FNode::WMul(inside, address), Why::Plain);
                        u.made(FNode::MLoad(at), Why::Read(id as u32))
                    }
                }
                FNode::ALen(a) => u.len[a as usize],
                // Every entry at once: as many bytes as 32 times the
                // word the array was made as long as.
                FNode::ACopy(a, off) => {
                    let FNode::ANew(count, _) = g.nodes[a as usize] else {
                        return Err("a copy of the call's data into an array that is not one just made is not laid out".into());
                    };
                    u.live(a, "a copy of the call's data")?;
                    u.gone[a as usize] = true;
                    (u.len[id], u.root[id]) = (u.len[a as usize], u.root[a as usize]);
                    let bytes = match g.nodes[count as usize] {
                        FNode::Num(n) if options.simplify => u.word(FNode::Num(n << 5)),
                        _ => u.times32(u.to[count as usize], Why::Off(count)),
                    };
                    u.made(FNode::CdCopy(u.to[off as usize], bytes, u.to[a as usize]), Why::Copy(id as u32))
                }
                FNode::Pre(a, ok, data, xs, _) => {
                    if ok > 1 && !g.nodes.contains(&FNode::Pre(a, 1, data, xs, None)) {
                        return Err("wide precompile requires a status projection".into());
                    }
                    if ok > 1 && g.nodes.contains(&FNode::Pre(a, 0, data, xs, None)) {
                        return Err("use one output convention for identical precompile inputs".into());
                    }
                    let later = !heap && body.is_none() && id < last_alloc;
                    // Static regions are already live in the proof. Use
                    // their common tail for both word and calldata calls.
                    // Only a fixed input can clear a not-yet-sized tail.
                    let clear = later && data == crate::graph::CallInput::Words
                        && g.nodes[id+1..].iter().any(|n| matches!(*n, FNode::ANew(k, _)
                            if !matches!(g.nodes[k as usize], FNode::Num(_))));
                    let base = if later && !clear {
                        u.scratch(&mut scratch)?
                    } else if let Some(before) = last {
                        // A fixed region keeps its capacity across an in-place
                        // loop. Taking the end from its returned descriptor
                        // makes an unrelated selector execute the loop.
                        let held = if u.fixed.contains_key(&before) {
                            before
                        } else {
                            let current = now[&before];
                            u.live(current, "precompile scratch")?;
                            current
                        };
                        let size = u.sized(held);
                        u.made(FNode::WAdd(u.to[held as usize], size), Why::Plain)
                    } else if heap {
                        // Projections of one call share its original cursor,
                        // even when a guard separates two result lanes.
                        *call_bases.entry((a, data, xs)).or_insert(scratch.ok_or("missing scratch address")?)
                    } else {
                        scratch.unwrap_or_else(|| u.word(FNode::Base(None)))
                    };
                    let args = xs.words();
                    let lowered = if data == crate::graph::CallInput::BytePrefix {
                        let array = args[0];
                        u.live(array, "precompile input")?;
                        crate::graph::Parts::new(&[u.to[array as usize], u.sized(array), u.to[args[1] as usize]], &[(0, 32); 3])
                    } else if data == crate::graph::CallInput::Memory {
                        let (array, start, count) = (args[0], args[1], args[2]);
                        u.live(array, "precompile input")?;
                        if g.nodes[start as usize] != FNode::Num(U256::ZERO) || u.to[count as usize] != u.len[array as usize] {
                            return Err("precompile memory input requires the whole array".into());
                        }
                        crate::graph::Parts::new(&[u.to[array as usize], u.sized(array)], &[(0, 32); 2])
                    } else {
                        if args.len() > 14 { return Err("precompile input exceeds the stack window".into()); }
                        xs.of(&args.into_iter().map(|x| u.to[x as usize]).collect::<Vec<_>>())
                    };
                    u.made(FNode::Pre(a, ok, data, lowered, Some((base, clear))), Why::Hash(id as u32))
                }
                FNode::HashData(off, len, pref) => {
                    // The extra word must not wrap the length passed to SHA3.
                    let fits = |x: u32| matches!(g.nodes[x as usize], FNode::Num(n) if n <= U256::MAX - U256::from(32));
                    let bounded = fits(len) || body.is_none() && sizes[len as usize].is_some() || match g.nodes[len as usize] {
                        FNode::And(x, y) => fits(x) || fits(y),
                        FNode::Shr(k, _) => k > 0,
                        FNode::ShrBy(k, _) => matches!(g.nodes[k as usize], FNode::Num(s) if s != U256::ZERO),
                        _ => false,
                    } || body.is_none() && requires.iter().any(|&(r, _, _)| matches!(g.nodes[r as usize], FNode::Lt(x, y) if x == len && fits(y)));
                    if pref.is_some() && !bounded {
                        return Err("a prefixed calldata hash needs a length bounded below word overflow".into());
                    }
                    let base = u.scratch(&mut scratch)?;
                    let op = FNode::Slice(base, u.to[off as usize], u.to[len as usize], pref.map(|p| u.to[p as usize]));
                    u.made(op, Why::Hash(id as u32))
                }
                FNode::HashArr(a, start, count, width) => {
                    u.live(a, "a hash")?;
                    let whole = g.nodes[start as usize] == FNode::Num(U256::ZERO) && u.to[count as usize] == u.len[a as usize];
                    if !whole && width == 32 && g.nodes[start as usize] == FNode::Num(U256::ZERO) {
                        u.made(FNode::HashPrefix(u.to[a as usize], u.len[a as usize], u.to[count as usize]), Why::Hash(id as u32))
                    } else {
                        let mut base = u.to[a as usize];
                        let bytes = if whole && width == 32 {
                            u.sized(a)
                        } else {
                            // drop(start).take(count) saturates twice. No memory
                            // is observed past the end even for a huge start.
                            let len = u.len[a as usize];
                            let from = u.to[start as usize];
                            let mut min = |x, y| {
                                let lt = u.word(FNode::Lt(x, y));
                                u.word(FNode::Ite(lt, x, y))
                            };
                            let first = min(from, len);
                            let avail = u.word(FNode::WSub(len, first));
                            let take = u.to[count as usize];
                            let lt = u.word(FNode::Lt(take, avail));
                            let used = u.word(FNode::Ite(lt, take, avail));
                            let off = u.times32(first, Why::Plain);
                            base = u.word(FNode::WAdd(base, off));
                            let w = width.min(32) as u8;
                            let unit = u.word(FNode::Num(U256::from(w)));
                            let bytes = u.word(FNode::WMul(unit, used));
                            if (1..32).contains(&w) {
                                let dst = u.scratch(&mut scratch)?;
                                base = u.word(FNode::PackLow(base, bytes, dst, w));
                            }
                            bytes
                        };
                        u.made(FNode::HashMem(base, bytes), Why::Hash(id as u32))
                    }
                }
                FNode::Loop(l, j) | FNode::WLoop(l, j) | FNode::ALoop(l, j) => {
                    let spec = &g.loops[l as usize];
                    let inner = &uses[spec.body as usize];
                    if !u.loops.contains_key(&l) {
                        // Once a frame drops the last region its length tag is
                        // no longer available to justify the next allocation.
                        // Compute the boundary while that region is live.
                        if let Some(before) = last {
                            let held = now[&before];
                            let returns = spec.ainit.iter().position(|&a| a == held)
                                .is_some_and(|p| g.nodes[id..].contains(&FNode::ALoop(l, p as u32)));
                            if next_base.is_none() && !returns
                                && g.nodes[id..].iter().any(|n| matches!(n, FNode::ANew(..))) {
                                u.live(held, "a pending allocation")?;
                                let bytes = u.sized(held);
                                next_base = Some(u.made(FNode::WAdd(u.to[held as usize], bytes), Why::Plain));
                            }
                        }
                        let mut init: Vec<u32> = spec.init.iter().map(|&x| u.to[x as usize]).collect();
                        let mut lens = Vec::new();
                        // Lengths survive every in-place update. A duplicate
                        // parameter that only carries a length cannot observe
                        // the write, even through another counted loop.
                        let writes = |k: usize| inner.writes.get(k) == Some(&true);
                        for (k, &a) in spec.ainit.iter().enumerate() {
                            if spec.count.is_none() || writes(k) || inner.reads.get(k) == Some(&true) {
                                u.live(a, "a loop or a call").map_err(|e| format!("unit {unit} node {id} body {} input {k}: {e}", spec.body))?;
                                if spec.ainit.iter().enumerate().any(|(i, &b)| i != k && b == a && writes(i)) {
                                    return Err(format!("unit {unit} node {id} body {} input {k}: a loop observes another parameter written in place", spec.body));
                                }
                            }
                            lens.push(u.len[a as usize]);
                        }
                        for (k, &a) in spec.ainit.iter().enumerate() {
                            u.gone[a as usize] |= writes(k);
                        }
                        init.extend(spec.ainit.iter().map(|&a| u.to[a as usize]));
                        u.flat.loops.push(LoopSpec { body: spec.body, count: spec.count.map(|c| u.to[c as usize]), init, ainit: Vec::new() });
                        u.loops.insert(l, u.flat.loops.len() as u32 - 1);
                        let mut tail = Vec::new();
                        if needs[spec.body as usize] {
                            let here = u.scratch(&mut scratch)?;
                            tail.push(here);
                            if inner.heap && !scoped(spec.body as usize) {
                                if spec.count.is_some() { tail.push(here); }
                                let inside = &bodies[spec.body as usize];
                                let out = inside.next.len() + 2 * inside.anext.len();
                                scratch = Some(u.word(FNode::WLoop(u.loops[&l], out as u32)));
                            }
                        }
                        // A non-heap function returns a length per array parameter,
                        // even for borrowed arrays with no source-level result.
                        // Name those extra stack slots so lowering can discard them.
                        if spec.count.is_none() && !inner.heap {
                            let inside = &bodies[spec.body as usize];
                            let base = (inside.next.len() + inside.anext.len()) as u32;
                            for k in 0..spec.ainit.len() as u32 {
                                if !inner.roots.contains(&Some(k)) {
                                    u.word(FNode::WLoop(u.loops[&l], base + k));
                                }
                            }
                        }
                        let fixed = spec.ainit.iter().map(|&a| u.location(a)).collect();
                        reachable[spec.body as usize + 1] |= reachable[unit];
                        sites[spec.body as usize].push(Site { unit, fixed, scratch: tail, at: u.flat.loops.len() - 1, call: spec.count.is_none(), words: spec.init.len(), lens });
                    }
                    let at = u.loops[&l];
                    match *node {
                        FNode::Loop(..) => u.word(FNode::Loop(at, j)),
                        FNode::WLoop(..) => u.word(FNode::WLoop(at, j)),
                        // A transit-only buffer needs no physical result
                        // slot. Use the incoming descriptor directly when
                        // the callee can neither change nor observe it.
                        _ if dynamic && spec.count.is_some() && inner.roots.get(j as usize) == Some(&Some(j))
                            && inner.writes.get(j as usize) == Some(&false)
                            && inner.reads.get(j as usize) == Some(&false)
                            && !bodies[spec.body as usize].next.is_empty() => {
                            let a = spec.ainit[j as usize] as usize;
                            u.len[id] = u.len[a];
                            u.root[id] = u.root[a];
                            u.gone[id] = u.gone[a];
                            u.to[a]
                        }
                        _ if inner.heap => {
                            let inside = &bodies[spec.body as usize];
                            let base = inside.next.len() as u32;
                            u.root[id] = if inner.roots.get(j as usize).ok_or("missing array result")? == &Some(j) {
                                u.root[spec.ainit[j as usize] as usize]
                            } else { Some(arrays + id as u32) };
                            u.len[id] = u.word(FNode::WLoop(at, base + inside.anext.len() as u32 + j));
                            u.word(FNode::WLoop(at, base + j))
                        }
                        _ => {
                            // The array it leaves has the place of one it took.
                            let from = inner.roots.get(j as usize).copied().flatten().and_then(|k| spec.ainit.get(k as usize).copied());
                            let Some(from) = from else { return Err("a loop or a function leaves an array that is none it was given".into()) };
                            if spec.count.is_some() && inner.roots[j as usize] != Some(j) {
                                return Err("a loop leaves an array in the place of another of its state".into());
                            }
                            // Its length is the word the loop or the
                            // function leaves for it, after the bases.
                            let inside = &bodies[spec.body as usize];
                            let place = inner.roots[j as usize].ok_or("missing input array")?;
                            // An unchanged alias may leave as a length, never as fresh elements.
                            u.gone[id] = u.gone[from as usize] && !inner.writes[place as usize];
                            u.root[id] = u.root[from as usize];
                            u.len[id] = u.word(FNode::WLoop(at, (inside.next.len() + inside.anext.len()) as u32 + place));
                            u.word(FNode::WLoop(at, inside.next.len() as u32 + j))
                        }
                    }
                }
                // A choice on a test taken a side at a time is two
                // choices, the second where the first leaves it open.
                FNode::Ite(c, x, y) if cuts.contains_key(&crate::bounds::base(g, c).0) => u.choice(cuts, c, u.to[x as usize], u.to[y as usize]),
                // The turns left come after the state, which is now longer.
                FNode::WVar(j) if body.is_some() && !call && j as usize >= words => u.word(FNode::WVar(j + arrays + extras)),
                FNode::Pick(table, mask, j) if body.is_some() && j as usize >= words => u.word(FNode::Pick(table, mask, j + arrays + extras)),
                node => {
                    let to = &u.to;
                    let copy = node.reading(|x| to[x as usize]);
                    u.word(copy)
                }
            };
            u.to[id] = at;
            if heap && !buffers_first && (body.is_some() || last_reservation.is_some_and(|end| id < end))
                && matches!(node, FNode::HashData(..) | FNode::Pre(..) | FNode::HashArr(_, _, _, 1..=31)) {
                scratch = Some(u.word(FNode::After(scratch.ok_or("missing scratch address")?, at)));
            }
            if let Some(root) = u.root[id].filter(|_| body.is_none() && !u.gone[id]) {
                now.insert(root, id as u32);
            }
        }
        u.held();
        // A body: its bases and the lengths it is given are words of its
        // state or arguments, whether or not it reads them.
        let (mut next, mut asked, mut stop) = (Vec::new(), Vec::new(), None);
        if let Some(body) = body {
            next = body.next.iter().map(|&x| u.to[x as usize]).collect();
            for &a in &body.anext {
                u.live(a, "what a turn or a function leaves")?;
                next.push(u.to[a as usize]);
            }
            if heap {
                if !call && body.anext.len() != arrays as usize {
                    return Err("a loop must return its array arity".into());
                }
                let mut end = scratch.ok_or("missing scratch address")?;
                if let Some(dst) = floor {
                    end = u.pack(body, words, arrays, dst, end, &mut next)?;
                }
                next.extend(body.anext.iter().map(|&a| u.len[a as usize]));
                if !call || !scoped(unit - 1) { next.push(end); }
                next.extend(floor);
            } else {
                let given: Vec<u32> = (0..arrays + extras).map(|k| u.word(FNode::WVar(words as u32 + k))).collect();
                if !call {
                    if body.anext.len() != arrays as usize || (0..arrays).any(|j| u.root[body.anext[j as usize] as usize] != Some(j)) {
                        return Err("a turn leaves an array in the place of another of its state".into());
                    }
                }
                // A length it leaves is the length of the array it leaves in
                // that place: the checker reads it of that array.
                next.extend((0..arrays).map(|k| {
                    let left = body.anext.iter().find(|&&a| u.root[a as usize] == Some(k));
                    left.map_or(given[(arrays + k) as usize], |&a| u.len[a as usize])
                }));
                if carries && !call { next.push(scratch.ok_or("missing carried scratch address")?); }
            }
            asked = body.requires.iter().map(|(r, _, _)| u.to[*r as usize]).collect();
            stop = body.stop.map(|s| u.to[s as usize]);
        }
        flats[unit] = Some((u.flat, u.to, next, asked, stop, u.why));
    }
    let mut flats = flats.into_iter();
    let (graph, to, _, _, _, first) = flats.next().flatten().ok_or("missing flattened kernel")?;
    let (mut out, mut body_to, mut why) = (Vec::new(), Vec::new(), vec![first]);
    for (body, flat) in bodies.iter().zip(flats) {
        let (graph, to, next, asked, stop, made) = flat.ok_or("unflattened body")?;
        let requires = asked.into_iter().zip(&body.requires).map(|(r, (_, data, args))| (r, data.clone(), args.iter().map(|&i| to[i as usize]).collect())).collect();
        let ran = body.ran.iter().map(|&(i, r)| (i, to[r as usize])).collect();
        out.push(Body { graph, next, anext: Vec::new(), requires, ran, stop });
        body_to.push(to);
        why.push(made);
    }
    let guards = found.guards.into_iter().map(|(b, lt)| (b, body_to[b][lt as usize])).collect();
    Ok(Flat { graph, to, bodies: out, body_to, why, bounds: found.lines, guards })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::parse;

    /// A kernel's text flattened, or why it is not.
    fn flat(text: &str) -> Result<Flat, String> {
        let parsed = parse(text);
        flatten(&parsed.graph, &parsed.bodies, &parsed.requires)
    }

    #[test]
    fn stores_share_entry_addresses_but_reads_observe_the_latest_write() {
        let f = flat("U 2\nU 0\nU 1\nanew 0 1\naget 3 2\naset 3 1 2\naset 5 2 4\naget 6 2\nO 7\n").unwrap();
        let node = |i: usize| f.graph.nodes[f.to[i] as usize];
        let FNode::MLoad(addr) = node(4) else { panic!() };
        assert_eq!(node(6), FNode::MStore(addr, f.to[4], f.to[5]));
        assert_ne!(node(7), node(4));
    }

    #[test]
    fn distinct_fixed_entries_do_not_extend_the_root_lifetime() {
        let f = flat("U 2\nU 0\nU 1\nanew 0 1\naset 3 1 2\naset 4 2 2\naget 5 2\nO 6\n").unwrap();
        let FNode::MStore(addr, _, prev) = f.graph.nodes[f.to[5] as usize] else { panic!() };
        assert!(matches!(f.graph.nodes[addr as usize], FNode::WAdd(base, _) if base == prev));
    }

    #[test]
    fn array_choice_reserves_the_selected_length_and_copies_the_selected_source() {
        for arms in ["aite 0 4 5", "aite 0 5 4"] {
            let f = flat(&format!(
                "W 4\nU 0\nU 2\nU 3\nanew 2 1\nanew 3 1\n{arms}\naget 6 1\nO 7\n"
            ))
            .unwrap();
            let nodes = &f.graph.nodes;
            let (a, b) = if arms.ends_with('5') { (4, 5) } else { (5, 4) };
            let FNode::JoinCopy(test, x, y, bytes, dst) = nodes[f.to[6] as usize] else {
                panic!("no copy")
            };
            assert_eq!((test, x, y), (f.to[0], f.to[a], f.to[b]));
            let FNode::Reserve(_, n) = nodes[dst as usize] else {
                panic!("no reserve")
            };
            assert_eq!(
                nodes[n as usize],
                FNode::JoinLen(test, f.to[a - 2], f.to[b - 2], 6)
            );
            assert_eq!(f.why[0][&bytes], Why::Size(6));
        }
    }

    #[test]
    fn array_choice_preserves_both_modified_payloads() {
        let f = flat("W 4\nU 0\nU 2\nU 3\nanew 2 1\nanew 3 1\naset 4 1 0\naset 5 2 0\naite 0 6 7\naget 8 1\nO 9\n").unwrap();
        assert!(
            matches!(f.graph.nodes[f.to[8] as usize], FNode::JoinCopy(_, x, y, ..)
            if (x,y) == (f.to[6],f.to[7]))
        );
        assert_eq!(f.why[0][&f.to[8]], Why::Copy(8));
    }

    #[test]
    fn static_entries_stop_at_dynamic_lengths_and_exclude_guarded_accesses() {
        for text in [
            "W 4\nU 100000000\nS 0 1\nU 0\nanew 0 3\nU 4\nanew 5 3\naget 6 3\nO 7\nQ 2\n",
            "U 2\nU 0\nanew 0 1\naget 2 0\nO 3\n",
        ] {
            let f = flat(text).unwrap();
            assert!(!f.why[0].values().any(|w| matches!(w, Why::Direct(_))));
        }
    }

    #[test]
    fn literal_entries_in_a_shared_body_require_agreement_on_the_base() {
        let text = "B\nWV 0\nAV 0\nU 0\naget 1 2\nAN 1\nN 3\nU 4\nU 0\nanew 0 1\nanew 0 1\nXL 0 0 w 0 1 | 2\n";
        let lower = |tail: &str| {
            let p = parse(&format!("{text}{tail}"));
            flatten_with(&p.graph, &p.bodies, &[], Options { specialize: false,
                stops: true, simplify: true, satellites: false, split_reads: true, word_bounds: true, stride_bounds: true, hot: true, forward: false,
            }).unwrap()
        };
        let single = lower("O 4\n");
        assert!(single.why[1].values().any(|w| matches!(w, Why::Direct(0))), "{:?}", single.why[1]);
        let shared = lower("XL 0 0 w 0 1 | 3\nO 4 5\n");
        assert!(!shared.why[1].values().any(|w| matches!(w, Why::Direct(_))));
    }

    #[test]
    fn swapping_buffers_stages_both_payloads_and_moves_both_headers() {
        let f = flat("B\nAV 0\nAV 1\nAN 1 0\nN\nW 4\nU 0\nU 2\nanew 1 1\nanew 2 1\nXL 0 0 a 0 | 3 4\nXL 0 0 a 1 | 3 4\nalen 5\nalen 6\nO 7 8\n").unwrap();
        let b = &f.bodies[0];
        assert_eq!(b.graph.nodes.iter().filter(|n| matches!(n, FNode::MemCopy(..))).count(), 4);
        assert_eq!(b.next.len(), 6);
        assert_eq!(f.graph.loops[0].init.len(), 6);
        assert_eq!(b.graph.nodes[b.next[2] as usize], FNode::WVar(3));
        assert_eq!(b.graph.nodes[b.next[3] as usize], FNode::WVar(2));
    }

    #[test]
    fn scalar_call_borrowing_an_array_names_the_hidden_length() {
        let f = flat("B\nAV 0\nU 0\naget 0 1\nN 2 1\nU 2\nU 0\nanew 0 1\nxcall 0 w 0 | 2\nxcall 0 w 1 | 2\nO 3\n").unwrap();
        let low = crate::lower::lower_structured(&f.graph, &[f.to[3]], &f.bodies, &[]);
        assert_eq!(low.loops[0].body.outputs.len(), 3);
        for j in 0..3 {
            assert!(low.ops.contains(&crate::lower::LOp::LoopOut(0, j)));
        }
    }

    #[test]
    fn both_projections_of_one_heap_call_use_one_cursor() {
        let f = flat("B\nAV 0\nAV 1\nAN 1 0\nN\nW 4\nU 0\nU 2\nanew 1 1\nanew 2 1\nXL 0 0 a 0 | 3 4\nXL 0 0 a 1 | 3 4\nalen 5\nalen 6\npre 4 1 0 7\npre 4 0 0 7\nO 7 8 9 10\n").unwrap();
        let calls: Vec<_> = f.graph.nodes.iter().filter_map(|op| match op {
            FNode::Pre(_, _, _, _, slot) => *slot,
            _ => None,
        }).collect();
        assert_eq!(calls.len(), 2);
        assert_eq!(calls[0], calls[1]);
    }

    #[test]
    fn scalar_chain_borrows_no_frontier_but_allocating_descendants_do() {
        for (leaf, arity) in [("WV 0\nwmul 0 0\nN 1", 1),
                               ("WV 0\nU 0\nanew 0 1\naget 2 1\nN 3", 2)] {
            let p = parse(&format!("B\n{leaf}\nB\nWV 0\nwcall 0 0 0\nN 1\nU 5\nU 0\nanew 0 1\naget 2 1\nwcall 1 0 3\nO 4\n"));
            let f = flatten_with(&p.graph, &p.bodies, &[], Options {
                specialize: true, stops: true, simplify: false, satellites: true, split_reads: true,
                word_bounds: false, stride_bounds: false, forward: false, hot: true,
            }).unwrap();
            assert_eq!(f.graph.loops[0].init.len(), arity);
            assert_eq!(f.bodies[1].graph.loops[0].init.len(), arity);
        }
    }

    #[test]
    fn only_local_array_storage_is_released_on_satellite_return() {
        let lower = |text| {
            let p = parse(text);
            flatten_with(&p.graph, &p.bodies, &p.requires, Options { specialize: false,
                stops: true, simplify: false, satellites: true, split_reads: true,
                word_bounds: false, stride_bounds: false, forward: false, hot: false,
            }).unwrap()
        };
        let local = lower("B\nWV 0\nU 0\nanew 0 1\naget 2 1\nN 3\nU 5\nxcall 0 w 0 0 |\nO 1\n");
        let escaping = lower("B\nWV 0\nU 0\nanew 0 1\nAN 2\nN\nU 5\nxcall 0 a 0 0 |\nalen 1\nO 2\n");
        assert_eq!(local.bodies[0].next.len(), 1); // word
        assert_eq!(escaping.bodies[0].next.len(), 3); // base, length, cursor
    }

    #[test]
    fn a_function_can_return_more_arrays_than_it_takes() {
        let f = flat("B\nWV 0\nU 0\nanew 0 1\nAN 2\nN\nU 5\nxcall 0 a 0 0 |\nalen 1\nO 2\n").unwrap();
        assert_eq!(f.graph.loops[0].init.len(), 2);
        assert_eq!(f.bodies[0].next.len(), 3);
        assert_eq!(f.graph.nodes[f.to[2] as usize], FNode::WLoop(0, 1));
    }

    #[test]
    fn break_keeps_the_incoming_array_and_guards_the_nested_writer() {
        let text = "B\nAV 0\nU 0\nU 1\naset 0 1 2\nAN 3\nN\n\
                    B\nWV 0\nAV 0\nU 0\nU 1\nE 0 2\nT 4 2 3\nXL 0 5 a 0 | 1\n\
                    aget 6 2\nT 4 0 7\naite 4 1 6\nstop 4\nAN 9\nN 8\n\
                    U 2\nW 4\nU 0\nanew 0 2\nXL 1 0 w 0 1 | 3\nO 4\n";
        for fill in [0, 7] {
            let f = flat(&text.replace("W 4\nU 0", &format!("W 4\nU {fill}"))).unwrap();
            let b = &f.bodies[1];
            let ids = &f.body_to[1];
            assert_eq!(b.next.len(), 3); // word, base, length, no heap cursor
            assert_eq!(b.graph.nodes[b.next[1] as usize], FNode::Ite(ids[4], ids[1], ids[6]));
            assert_eq!(b.graph.held[&ids[6]], [(ids[4], false)]);
            assert!(!b.graph.nodes.iter().any(|n| matches!(n, FNode::JoinCopy(..) | FNode::MemCopy(..))));
        }
    }

    #[test]
    fn mixed_precompiles_use_the_tail_beyond_a_future_zero_buffer() {
        let f = flat("U 0\nW 4\npre 4 1 0 1\npre 4 0 0 1\npre 2 1 1 0 1\npre 2 0 1 0 1\n\
                      U 3\nanew 6 0\naget 7 0\nO 2 3 4 5 8\n").unwrap();
        let nodes = &f.graph.nodes;
        let mut tail = None;
        for id in 2..=5 {
            let FNode::Pre(_, _, _, _, Some((base, false))) = nodes[f.to[id] as usize] else { panic!() };
            assert_eq!(*tail.get_or_insert(base), base);
            let FNode::WAdd(start, size) = nodes[base as usize] else { panic!() };
            assert_eq!(start, f.to[7]);
            assert!(matches!(nodes[size as usize], FNode::ShlBy(_, n) if n == f.to[6]));
        }
        let cycle = "U 0\nW 4\npre 2 0 1 0 1\nU ff\nD 2 3\nanew 4 0\naget 5 0\nO 6\n";
        assert!(matches!(flat(cycle), Err(s) if s.contains("precedes")));
    }

    #[test]
    fn sibling_calls_after_a_fill_do_not_depend_on_each_other() {
        let f = flat("U 0\nU 2\nanew 1 1\nW 4\npre 4 1 0 3\npre 2 1 1 0 3\n\
                      T 3 4 5\naget 2 0\nO 6 7\n").unwrap();
        let slot = |id: usize| match f.graph.nodes[f.to[id] as usize] {
            FNode::Pre(_, _, _, _, Some((base, false))) => base,
            _ => panic!(),
        };
        assert_eq!(slot(4), slot(5));
        assert!(matches!(f.graph.nodes[slot(4) as usize], FNode::WAdd(base, _) if base == f.to[2]));
    }

    #[test]
    fn precompile_projections_share_scratch_past_arrays() {
        let f = flat("U 0\nU 2\nanew 1 0\npre 4 1 0 0\npre 4 0 0 0\naget 2 0\nO 3 4 5\n").unwrap();
        let g = &f.graph.nodes;
        let bases: Vec<_> = g.iter().filter_map(|n| match n {
            FNode::Pre(_, _, _, _, b) => b.map(|(base, _)| base),
            _ => None,
        }).collect();
        assert_eq!(bases.len(), 2);
        assert_eq!(bases[0], bases[1]);
        assert!(matches!(g[bases[0] as usize], FNode::WAdd(..)));
    }

    #[test]
    fn prefix_reuse_needs_complete_writes_and_a_dead_owner() {
        // The second SHA reads only one byte of its last word. Both
        // projections see the new version and reuse a single reservation.
        let graph = "U 0\nU 1\nU 2\nU 21\nW 4\nW 36\nanew 2 0\naset 6 0 4\naset 7 1 5\npre 2 1 3 8 3\npre 2 2 3 8 3\nanew 2 0\naset 11 0 5\naset 12 1 4\npre 2 1 3 13 3\npre 2 2 3 13 3\nO 9 10 14 15\n";
        for (text, count) in [
            (graph.to_string(), 1),
            (graph.replace("O 9", "aget 8 0\nO 16 9"), 2),
            (graph.replace("aset 12 1", "aset 12 0"), 2),
            (graph.replace("U 21", "U 41"), 2),
        ] {
            let mut p = parse(&text);
            crate::simplify::rewrite(&mut p);
            let (g, _, _) = tidy(&p.graph, &p.outputs, &[]).unwrap_or((p.graph, vec![], vec![]));
            assert_eq!(g.nodes.iter().filter(|n| matches!(n, FNode::ANew(..))).count(), count);
            let f = flatten(&g, &[], &[]).unwrap();
            if count == 1 {
                let inputs: Vec<_> = f.graph.nodes.iter().filter_map(|op| match op {
                    FNode::Pre(_, _, _, xs, _) => Some(xs.words()[0]),
                    _ => None,
                }).collect();
                assert_eq!(inputs[0], inputs[1]);
                assert_eq!(inputs[2], inputs[3]);
                assert_ne!(inputs[0], inputs[2]);
            }
        }
    }

    #[test]
    fn sha256_byte_prefix_fences_scratch_before_next_allocation() {
        let f = flat("U 0\nU 1\nanew 1 0\nW 4\npre 2 1 3 2 3\npre 2 2 3 2 3\nT 3 4 1\npre 2 3 3 2 3\nanew 1 0\naget 8 0\nO 4 5 6 7 9\n").unwrap();
        let nodes = &f.graph.nodes;
        let mut base = None;
        for id in [4, 5, 7] {
            let FNode::Pre(2, _, crate::graph::CallInput::BytePrefix, args, Some((slot, _))) =
                nodes[f.to[id] as usize] else { panic!() };
            assert_eq!(*base.get_or_insert(slot), slot);
            assert_eq!(args.words()[0], f.to[2]);
            assert_eq!(args.words()[2], f.to[3]);
        }
        let FNode::Reserve(cursor, _) = nodes[f.to[8] as usize] else { panic!() };
        assert!(matches!(nodes[cursor as usize], FNode::After(_, result) if result == f.to[7]));
    }

    #[test]
    fn wide_precompile_needs_status_and_the_whole_live_region() {
        let graph = "U 0\nU 2\nanew 1 0\nalen 2\npre 13 1 2 2 0 3\npre 13 9 2 2 0 3\nO 4 5\n";
        let f = flat(graph).unwrap();
        for id in [4, 5] {
            let FNode::Pre(_, _, crate::graph::CallInput::Memory, args, _) = f.graph.nodes[f.to[id] as usize] else { panic!() };
            assert_eq!(args.words()[0], f.to[2]);
        }
        assert!(flat(&graph.replace("2 0 3", "2 1 3")).is_err());
        assert!(flat("U 0\nU 1\npre 13 9 1 0 1\nO 2\n").is_err());
    }

    #[test]
    fn a_prefix_must_fit_beside_the_copied_bytes() {
        let unbounded = "W 4\nW 36\nhdata 0 1 0\nO 2\n";
        assert!(matches!(flat(unbounded), Err(s) if s.contains("overflow")));
        assert!(flat(&format!("{unbounded}U 100\nS 1 3\nQ 4\n")).is_ok());
        assert!(flat("W 4\nW 36\nhdata 0 1\nO 2\n").is_ok());
        assert!(flat("W 4\nU 1\nshrby 1 0\nhdata 0 2 0\nO 3\n").is_ok());
        assert!(flat("W 4\nU 0\nshrby 1 0\nhdata 0 2 0\nO 3\n").is_err());
        for n in [0, 48, 192] {
            assert!(flat(&format!("W 4\nU {n:x}\nhdata 0 1 0\nO 2\n")).is_ok());
        }
    }

    #[test]
    fn scratch_skips_even_later_arrays_and_rejects_a_circular_size() {
        let f = flat("U 0\nU 30\nhdata 0 1\nU 2\nanew 3 0\naget 4 0\nO 2 5\n").unwrap();
        let g = &f.graph.nodes;
        let base = g.iter().find_map(|n| if let FNode::Slice(b, ..) = n { Some(*b) } else { None }).unwrap();
        let FNode::WAdd(first, size) = g[base as usize] else { panic!("missing tail") };
        assert_eq!(g[first as usize], FNode::Base(None));
        let FNode::ShlBy(_, count) = g[size as usize] else { panic!("missing size") };
        assert_eq!(g[count as usize], FNode::Num(U256::from(2)));
        let circular = "U 0\nU 30\nhdata 0 1\nD 2 1\nanew 3 0\naget 4 0\nS 3 1\nO 5\nQ 6\n";
        assert!(matches!(flat(circular), Err(s) if s.contains("precedes")));
    }

    #[test]
    fn a_literal_cannot_be_written_even_by_a_bulk_copy() {
        for write in ["aset 0 1 1", "acopy 0 1"] {
            let text = format!("alit 1 2\nU 0\n{write}\naget 2 1\nO 3\n");
            assert!(matches!(flat(&text), Err(s) if s.contains("read-only")));
        }
    }

    /// n words of the call into an array, and its entry 1 returned.
    const FILL: &str = "B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU 20\nwmul 4 3\nread 5\naset 2 3 6\nAN 7\nN 0\nW 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nXL 0 0 a 0 0 | 4\nU 1\naget 5 6\nO 7\nQ 2\n";

    /// n words of the call from its byte 68 on into a new array, and its
    /// entry 1 returned: `$` is what follows the loop.
    const COPY: &str = "B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU 20\nwmul 4 3\nU 44\nwadd 6 5\nread 7\naset 2 3 8\nAN 9\nN 0\nW 36\nU 100000000\nS 0 1\nU 0\nanew 0 3\nXL 0 0 a 0 0 | 4\n$Q 2\n";

    /// An array of n entries, n below 2^32, and `$`: what is done with
    /// word 0x20 of the call as an index, node 5, and the test that it
    /// is below n, node 6.
    const SIDE: &str = "W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\nS 5 0\n$Q 2\n";

    #[test]
    fn a_read_past_the_first_side_of_an_and_is_held_to_it_and_the_choice_is_two() {
        // Arrange, Act: a choice on the index being below n and the
        // entry there being word 0x40 of the call.
        let flat = flat(&SIDE.replace('$', "aget 4 5\nW 40\nE 7 8\nD 6 9\nT 10 8 3\nO 11\n")).expect("a kernel that is laid out");

        // Assert: the entry's word read at its address as it is, held
        // to the test of the index; the choice one on that test not
        // holding over one on the second side not holding, the word
        // for neither on the side taken of both.
        let g = &flat.graph;
        let read = flat.to[7];
        assert!(matches!(g.nodes[read as usize], FNode::MLoad(at) if matches!(g.nodes[at as usize], FNode::WAdd(..))));
        assert_eq!(g.held.get(&read), Some(&vec![(flat.to[6], true)]));
        let FNode::Ite(first, clear, inner) = g.nodes[flat.to[11] as usize] else { panic!("no choice") };
        assert_eq!(g.nodes[first as usize], FNode::IsZero(flat.to[6]));
        let FNode::Ite(second, again, set) = g.nodes[inner as usize] else { panic!("no second choice") };
        assert_eq!(g.nodes[second as usize], FNode::IsZero(flat.to[9]));
        assert_eq!((clear, again, set), (flat.to[3], flat.to[3], flat.to[8]));
    }

    #[test]
    fn a_store_the_test_of_its_side_shows_is_a_store_under_a_choice_of_bases() {
        // Arrange, Act: word 0x40 stored at the index where it is below
        // n, and entry 0 of what that leaves.
        let flat = flat(&SIDE.replace('$', "W 40\naset 4 5 7\naite 6 8 4\naget 9 3\nO 10\n")).expect("a kernel that is laid out");

        // Assert: the array after is the store on the side of the test
        // and the base as it was on the other; the store has no mask
        // and is held to the test.
        let g = &flat.graph;
        let FNode::Ite(test, put, base) = g.nodes[flat.to[9] as usize] else { panic!("no choice") };
        assert_eq!((test, base), (flat.to[6], flat.to[4]));
        assert!(matches!(g.nodes[put as usize], FNode::MStore(at, value, _) if value == flat.to[7] && matches!(g.nodes[at as usize], FNode::WAdd(..))));
        assert_eq!(g.held.get(&put), Some(&vec![(flat.to[6], true)]));
    }

    #[test]
    fn a_fixed_copy_needs_the_same_stride_and_a_small_count() {
        // Arrange
        let text = COPY.replace('$', "U 1\naget 5 6\nO 7\n").replace("W 36", "U 10");
        let p = parse(&text);

        // Act
        let (g, _) = copies_with(&p.graph, &p.bodies, true).expect("fixed copy");
        let flat = flatten_with(&g, &p.bodies, &[], Options { specialize: false, stops: true, simplify: true, satellites: false, split_reads: true, word_bounds: false, stride_bounds: false, forward: false, hot: false }).unwrap();

        // Assert
        assert!(copies(&p.graph, &p.bodies).is_none());
        assert!(flat.graph.nodes.iter().any(|n| matches!(*n, FNode::CdCopy(_, bytes, _)
            if flat.graph.nodes[bytes as usize] == FNode::Num(U256::from(512)))));
        for bad in [text.replace("U 20\n", "U 40\n"), text.replace("U 10\n", "U 100000000\n"),
                    text.replace("XL 0 0 a 0 0", "XL 0 0 a 0 3")] {
            let p = parse(&bad);
            assert!(copies_with(&p.graph, &p.bodies, true).is_none());
        }
    }

    #[test]
    fn a_loop_that_fills_a_new_array_from_the_call_s_data_is_one_copy() {
        // Arrange
        let parsed = parse(&COPY.replace('$', "U 1\naget 5 6\nO 7\n"));

        // Act
        let (copied, to) = copies(&parsed.graph, &parsed.bodies).expect("a loop that copies");
        let requires: Vec<Requirement> = parsed.requires.iter().map(|(r, data, args)| (to[*r as usize], data.clone(), args.iter().map(|&i| to[i as usize]).collect())).collect();
        let flat = flatten(&copied, &parsed.bodies, &requires).expect("a kernel that is laid out");

        // Assert: no loop, the array a copy from byte 68; in memory one
        // CALLDATACOPY of 32 n bytes to the array's base, which the
        // checker is told is that array.
        let FNode::ACopy(a, from) = copied.nodes[to[5] as usize] else { panic!("no copy") };
        assert!(matches!(copied.nodes[a as usize], FNode::ANew(..)));
        assert_eq!(copied.nodes[from as usize], FNode::Num(U256::from(0x44)));
        assert!(!copied.nodes.iter().any(|node| matches!(node, FNode::ALoop(..))));
        let g = &flat.graph;
        let at = g.nodes.iter().position(|node| matches!(node, FNode::CdCopy(..))).expect("a copy");
        let FNode::CdCopy(off, bytes, base) = g.nodes[at] else { unreachable!("a copy") };
        assert_eq!(g.nodes[off as usize], FNode::Num(U256::from(0x44)));
        assert!(matches!(g.nodes[bytes as usize], FNode::ShlBy(_, n) if g.nodes[n as usize] == FNode::Word(36)));
        assert_eq!(g.nodes[base as usize], FNode::Base(None));
        assert_eq!(flat.why[0][&(at as u32)], Why::Copy(to[5]));
        assert!(matches!(g.nodes[*flat.to.last().expect("a node") as usize], FNode::MLoad(_)));
    }

    #[test]
    fn a_copy_s_length_is_the_size_the_next_array_is_laid_after() {
        // Arrange: a second array made before a loop has taken the first.
        let parsed = parse(&COPY.replace('$', "anew 0 3\nU 1\naget 5 7\naget 6 7\nwadd 8 9\nO 10\n"));

        // Act
        let (copied, to) = copies(&parsed.graph, &parsed.bodies).expect("a loop that copies");
        let requires: Vec<Requirement> = parsed.requires.iter().map(|(r, data, args)| (to[*r as usize], data.clone(), args.iter().map(|&i| to[i as usize]).collect())).collect();
        let flat = flatten(&copied, &parsed.bodies, &requires).expect("a kernel that is laid out");

        // Assert: one shift, the copy's length and what the second base
        // adds to the first, told to the checker as the copy's size.
        let g = &flat.graph;
        let at = g.nodes.iter().position(|node| matches!(node, FNode::CdCopy(..))).expect("a copy");
        let FNode::CdCopy(_, bytes, _) = g.nodes[at] else { unreachable!("a copy") };
        let end = g.nodes.iter().find_map(|node| if let FNode::Base(Some(end)) = *node { Some(end) } else { None }).expect("a second base");
        assert_eq!(g.nodes[end as usize], FNode::WAdd(at as u32, bytes));
        assert_eq!(flat.why[0][&bytes], Why::Size(to[5]));
    }

    #[test]
    fn a_loop_that_reads_the_call_s_data_at_another_stride_stays_a_loop() {
        // Arrange: every other word of the data.
        let parsed = parse(&COPY.replace("U 20\n", "U 40\n").replace('$', "U 1\naget 5 6\nO 7\n"));

        // Act
        let copied = copies(&parsed.graph, &parsed.bodies);

        // Assert
        assert!(copied.is_none());
    }

    #[test]
    fn a_read_tests_its_index_and_loads_the_word_at_the_address_times_the_test() {
        // Arrange, Act
        let flat = flat(FILL).expect("a kernel that is laid out");

        // Assert: MLOAD of (i < n) * (base + 32 i), the base the loop's.
        let g = &flat.graph;
        let FNode::MLoad(at) = g.nodes[*flat.to.last().expect("a node") as usize] else { panic!("no load") };
        let FNode::WMul(inside, address) = g.nodes[at as usize] else { panic!("no test") };
        let (FNode::Lt(i, n), FNode::WAdd(base, offset)) = (g.nodes[inside as usize], g.nodes[address as usize]) else { panic!("no address") };
        assert_eq!(g.nodes[i as usize], FNode::Num(U256::from(1)));
        // The length is the word the loop leaves for it, after the base.
        assert!(matches!(g.nodes[n as usize], FNode::WLoop(0, 2)));
        assert!(matches!(g.nodes[offset as usize], FNode::ShlBy(five, of) if of == i && g.nodes[five as usize] == FNode::Num(U256::from(5))));
        assert!(matches!(g.nodes[base as usize], FNode::WLoop(0, 1)));
        assert!(!g.has_arrays());
    }

    #[test]
    fn a_body_takes_an_array_s_base_after_its_words_and_its_length_after_that() {
        // Arrange, Act
        let flat = flat(FILL).expect("a kernel that is laid out");

        // Assert: the state is n, the base and the length, a word of its
        // own though n is that length; the turns left come after it, the
        // store gives the next base and the length is left as it was.
        let body = &flat.bodies[0];
        assert_eq!(flat.graph.loops[0].init.len(), 3);
        assert_eq!(body.next.len(), 3);
        assert_eq!(body.graph.nodes[body.next[2] as usize], FNode::WVar(2));
        let FNode::MStore(_, _, base) = body.graph.nodes[body.next[1] as usize] else { panic!("no store") };
        assert_eq!(body.graph.nodes[base as usize], FNode::WVar(1));
        assert!(body.graph.nodes.contains(&FNode::WVar(3)));
        assert!(!body.graph.nodes.contains(&FNode::WVar(4)));
    }

    #[test]
    fn a_store_at_an_index_the_turns_left_bound_has_no_test() {
        // Arrange, Act: entry n - t of an array of n entries, t the turns
        // left of n.
        let flat = flat(FILL).expect("a kernel that is laid out");

        // Assert: the word itself at base + 32 i, and a line of the facts
        // that pays for it.
        let body = &flat.bodies[0];
        let FNode::MStore(at, value, _) = body.graph.nodes[body.next[1] as usize] else { panic!("no store") };
        assert!(matches!(body.graph.nodes[value as usize], FNode::Read(_)));
        let FNode::WAdd(base, offset) = body.graph.nodes[at as usize] else { panic!("an address under a test") };
        assert_eq!(body.graph.nodes[base as usize], FNode::WVar(1));
        assert!(matches!(body.graph.nodes[offset as usize], FNode::ShlBy(..)));
        assert_eq!(flat.why[1][&body.next[1]], Why::Put(7, 6));
        assert!(flat.bounds.iter().any(|line| line.starts_with("BG 1 ")));
    }

    #[test]
    fn a_store_at_an_index_nothing_bounds_keeps_its_test() {
        // Arrange, Act: a word of the call for the index.
        let flat = flat("W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\naset 4 5 5\nU 0\naget 6 7\nO 8\nQ 2\n").expect("a kernel that is laid out");

        // Assert: the address and the word, each times the same test of
        // the index against the length.
        let g = &flat.graph;
        let store = g.nodes.iter().find_map(|node| if let FNode::MStore(at, value, _) = *node { Some((at, value)) } else { None }).expect("a store");
        let (FNode::WMul(inside, _), FNode::WMul(same, _)) = (g.nodes[store.0 as usize], g.nodes[store.1 as usize]) else { panic!("no test") };
        assert_eq!(inside, same);
        assert!(matches!(g.nodes[inside as usize], FNode::Lt(..)));
    }

    #[test]
    fn an_entry_set_under_a_choice_is_one_store_under_the_test_too() {
        // Arrange: a[0] set to 7 where the call's second word is below 5.
        let text = "W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\nU 5\nS 5 6\nU 7\naset 4 3 8\naite 7 9 4\naget 10 3\nO 11\nQ 2\n";

        // Act
        let flat = flat(text).expect("a kernel that is laid out");

        // Assert: one store, at (test and 0 < n) times the address.
        let g = &flat.graph;
        let stores: Vec<&FNode> = g.nodes.iter().filter(|node| matches!(node, FNode::MStore(..))).collect();
        let [FNode::MStore(at, ..)] = stores[..] else { panic!("not one store") };
        let FNode::WMul(guard, _) = g.nodes[*at as usize] else { panic!("no test") };
        let FNode::And(test, inside) = g.nodes[guard as usize] else { panic!("no choice") };
        assert!(matches!(g.nodes[test as usize], FNode::Lt(..)));
        assert!(matches!(g.nodes[inside as usize], FNode::Lt(..)));
    }

    #[test]
    fn zip_output_can_select_either_live_length() {
        // zipWith allocates min(xs.size, ys.size). An unrelated word
        // substituted for either size must still need a bound.
        let text = "U 8\nU 3\nU 0\nanew 0 2\nanew 1 2\nalen 3\nalen 4\nS 5 6\nW 4\nT 7 5 6\nanew 9 2\naget 10 2\nO 11\n";
        flat(text).expect("both lengths fit");
        for choice in ["T 7 8 6", "T 7 5 8"] {
            assert!(flat(&text.replace("T 7 5 6", choice)).is_err());
        }
    }

    #[test]
    fn a_second_array_lies_where_the_first_ends() {
        // Arrange: two arrays of n and of m entries.
        let text = "W 0\nW 20\nU 100000000\nS 0 2\nS 1 2\nU 0\nanew 0 5\nanew 1 5\naget 7 5\naget 6 5\nwadd 8 9\nO 10\nQ 3 4\n";

        // Act
        let flat = flat(text).expect("a kernel that is laid out");

        // Assert: the second base is the first plus 32 n.
        let g = &flat.graph;
        let bases: Vec<FNode> = g.nodes.iter().copied().filter(|node| matches!(node, FNode::Base(_))).collect();
        let [FNode::Base(None), FNode::Base(Some(end))] = bases[..] else { panic!("not two bases") };
        let FNode::WAdd(first, size) = g.nodes[end as usize] else { panic!("no end") };
        assert_eq!(g.nodes[first as usize], FNode::Base(None));
        let FNode::ShlBy(_, n) = g.nodes[size as usize] else { panic!("no size") };
        assert_eq!(g.nodes[n as usize], FNode::Word(0));
    }

    #[test]
    fn an_array_read_after_an_entry_of_it_is_set_is_refused() {
        // Arrange: a[0] set, then the array as it was read.
        let text = "W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nU 7\naset 4 3 5\naget 4 3\naget 6 3\nwadd 7 8\nO 9\nQ 2\n";

        // Act
        let refused = flat(text).err().expect("a kernel that is refused");

        // Assert
        assert!(refused.contains("written in place"), "{refused}");
    }

    #[test]
    fn a_second_parameter_can_observe_length_but_not_overwritten_elements() {
        let a = "B\nAV 0\nAV 1\nU 0\nalen 1\naset 0 2 3\nAN 4 1\nN\nU 8\nU 0\nanew 0 1\nXL 0 0 a 0 | 2 2\nXL 0 0 a 1 | 2 2\nalen 4\naget 3 1\nO 5 6\n";
        assert!(flat(a).is_ok());
        for text in [
            a.replace("alen 1", "aget 1 2"),
            a.replace("alen 4", "aget 4 1"),
            a.replace("alen 1", "aget 0 2").replace("aset 0", "aset 1").replace("AN 4 1", "AN 0 4"),
        ] {
            assert!(matches!(flat(&text), Err(s) if s.contains("written in place")));
        }
    }

    #[test]
    fn an_allocation_must_fit_after_scaling_or_counting() {
        let a = "U 7fffffff\nU 0\nanew 0 1\nalen 2\nU 2\nwmul 3 4\nanew 5 1\nalen 6\nO 7\n";
        assert!(flat(a).is_ok());
        assert!(flat(&a.replace("7fffffff", "80000000")).is_err());

        let b = "B\nWV 0\nU 2\nwadd 0 1\nN 2\nU 7fffffff\nU 0\nXL 0 0 w 0 1 |\nanew 2 1\nalen 3\nO 4\n";
        assert!(flat(b).is_ok());
        assert!(flat(&b.replace("7fffffff", "80000000")).is_err());
        assert!(flat(&b.replace("wadd", "wsub")).is_err());
    }

    #[test]
    fn an_array_of_a_length_no_requirement_bounds_is_refused() {
        // Arrange: the same array, and no requirement.
        let text = "W 0\nU 0\nanew 0 1\naget 2 1\nO 3\n";

        // Act
        let refused = flat(text).err().expect("a kernel that is refused");

        // Assert
        assert!(refused.contains("below 2^32"), "{refused}");
    }
    #[test]
    fn tidy_only_prunes_a_choice_that_became_dead() {
        let p = parse("W 0\nU 0\nU 1\nanew 2 1\nU 2\nanew 4 1\naite 0 3 5\nalen 6\nU 3\nO 7\n");
        assert!(tidy(&p.graph, &[7], &[]).is_none());
        let (_, moved, _) = tidy(&p.graph, &[3, 5], &[]).unwrap();
        assert_eq!(moved[6], u32::MAX);
    }

    #[test]
    fn a_choice_of_arrays_over_a_choice_becomes_one_under_both_tests() {
        // Arrange: a[0] set to 7 where the call's second word is below 5,
        // and all of that left undone where its third word is not zero.
        let text = "W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\nU 5\nS 5 6\nU 7\naset 4 3 8\naite 7 9 4\nW 40\naite 11 4 10\naget 12 3\nO 13\nQ 2\n";
        let parsed = parse(text);
        let roots: Vec<u32> = parsed.requires.iter().map(|(r, _, _)| *r).chain(parsed.outputs.iter().copied()).collect();

        // Act
        let (tidied, to, went) = tidy(&parsed.graph, &roots, &[]).expect("a graph that changes");

        // Assert: one choice, the store under ISZERO of the outer test
        // and the inner, the array as it was elsewhere; the choice inside
        // is nowhere, and what remains is laid out.
        let FNode::AGet(chosen, _) = tidied.nodes[went[1] as usize] else { panic!("no read") };
        let FNode::AIte(test, set, kept) = tidied.nodes[chosen as usize] else { panic!("no choice") };
        let FNode::And(not, inner) = tidied.nodes[test as usize] else { panic!("no joined test") };
        assert!(matches!(tidied.nodes[not as usize], FNode::IsZero(outer) if tidied.nodes[outer as usize] == FNode::Word(40)));
        assert!(matches!(tidied.nodes[inner as usize], FNode::Lt(..)));
        assert!(matches!(tidied.nodes[set as usize], FNode::ASet(a, ..) if a == kept));
        assert!(matches!(tidied.nodes[kept as usize], FNode::ANew(..)));
        assert_eq!(to[10], u32::MAX);
        assert_eq!(to[12], chosen);
        assert!(flatten(&tidied, &[], &[(went[0], Vec::new(), vec![])]).is_ok());
    }

    #[test]
    fn an_array_a_loop_only_reads_is_read_after_it_as_what_the_loop_left() {
        // Arrange: a loop that sums an array's entries and hands none
        // back, and the array's entry 1 read after it by its old name.
        let text = "B\nWV 0\nWV 1\nWV 2\nAV 0\nwsub 0 2\naget 3 4\nwadd 1 5\nAN 3\nN 0 6\nW 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nXL 0 0 w 1 0 3 | 4\nU 1\naget 4 6\nO 5 7\nQ 2\n";
        let parsed = parse(text);
        let roots: Vec<u32> = parsed.requires.iter().map(|(r, _, _)| *r).chain(parsed.outputs.iter().copied()).collect();

        // Act
        let below = vec![carried(&parsed.bodies[0], &[])];
        let (tidied, _, went) = tidy(&parsed.graph, &roots, &below).expect("a graph that changes");

        // Assert: the body leaves its one array as it was, and the read
        // names the loop's node for it.
        assert_eq!(below, vec![vec![true]]);
        let FNode::AGet(read, _) = tidied.nodes[went[2] as usize] else { panic!("no read") };
        assert!(matches!(tidied.nodes[read as usize], FNode::ALoop(_, 0)));
    }

    #[test]
    fn a_graph_that_names_each_array_as_its_loop_left_it_is_left_alone() {
        // Arrange
        let parsed = parse(FILL);
        let roots: Vec<u32> = parsed.requires.iter().map(|(r, _, _)| *r).chain(parsed.outputs.iter().copied()).collect();

        // Act
        let below = vec![carried(&parsed.bodies[0], &[])];
        let tidied = tidy(&parsed.graph, &roots, &below);

        // Assert
        assert_eq!(below, vec![vec![false]]);
        assert!(tidied.is_none());
    }
}

#[test]
fn invalid_array_references_fail_before_flattening() {
    let mut g = FGraph::over(U256::from(17));
    g.nodes.push(FNode::ANew(u32::MAX, 0));
    assert!(flatten(&g, &[], &[]).is_err());
}
