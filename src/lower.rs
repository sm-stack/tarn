//! Field graph -> EVM word operations, choosing where additions reduce mod p.
//!
//! Every value carries an upper bound. An addition whose operand bounds sum below
//! 2^256 is a plain ADD and stays unreduced; MULMOD and ADDMOD accept any word.

use crate::field::P;
use crate::graph::{FGraph, FNode};
use crate::period::{self, Period, Shape};
use ruint::aliases::U256;
use std::collections::HashSet;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LOp {
    Input(u32),
    Const(U256),
    Add(u32, u32),
    AddMod(u32, u32),
    MulMod(u32, u32),
    /// `a << k`, standing for k doublings.
    Shl(u32, u32),
    Mod(u32),
    /// The second where the first is not zero, the third where it is: a branch.
    Ite(u32, u32, u32),
}

pub struct Lowered {
    /// Live operations only, in dependency order.
    pub ops: Vec<LOp>,
    pub outputs: Vec<u32>,
    /// Modelled gas, used only to compare reduction placements.
    pub cost: u64,
    /// Lowered id of each recorded node, or u32::MAX where it is dead.
    index_of: Vec<u32>,
    /// Upper bound of each operation's value.
    pub bound: Vec<U256>,
    /// The recorded node each operation computes; for a MOD, the node it reduces.
    pub origin: Vec<u32>,
}

fn model_cost(op: &LOp) -> u64 {
    match op {
        LOp::Input(_) => 6,
        LOp::Const(_) => 0,
        LOp::Add(..) => 3,
        LOp::Shl(..) => 6,
        // ADDMOD/MULMOD 8, MOD 5, plus the DUP that fetches p.
        LOp::AddMod(..) | LOp::MulMod(..) => 11,
        LOp::Mod(_) => 8,
        // PUSH2 and JUMPI, and on one side the jump to the join.
        LOp::Ite(..) => 25,
    }
}

/// Lower with the additions in `forced` reduced even where a plain ADD would fit.
fn lower_with(g: &FGraph, outputs: &[u32], forced: &HashSet<u32>, shifts: bool) -> Lowered {
    let n = g.nodes.len();
    let mut ops: Vec<LOp> = Vec::with_capacity(n + outputs.len());
    let mut bound: Vec<U256> = Vec::with_capacity(n + outputs.len());
    let reduced = P - U256::from(1);
    for (id, node) in g.nodes.iter().enumerate() {
        let (op, b) = match *node {
            FNode::Input(i) => (LOp::Input(i), U256::MAX),
            FNode::Const(c) => (LOp::Const(c), c),
            FNode::Mul(a, b) => (LOp::MulMod(a, b), reduced),
            FNode::Ite(c, x, y) => (LOp::Ite(c, x, y), bound[x as usize].max(bound[y as usize])),
            FNode::Add(a, b) => {
                let lazy = !forced.contains(&(id as u32));
                if a == b {
                    // Repeated doubling becomes one SHL, unless the caller wants additions only.
                    let (base, k) = match ops[a as usize] {
                        LOp::Shl(k, base) if shifts => (base, k + 1),
                        _ => (a, 1),
                    };
                    match bound[base as usize].checked_shl(k as usize) {
                        Some(shifted) if lazy => (LOp::Shl(k, base), shifted),
                        _ => (LOp::AddMod(a, a), reduced),
                    }
                } else {
                    match bound[a as usize].checked_add(bound[b as usize]) {
                        Some(sum) if lazy => (LOp::Add(a, b), sum),
                        _ => (LOp::AddMod(a, b), reduced),
                    }
                }
            }
        };
        ops.push(op);
        bound.push(b);
    }

    // Outputs are canonical. Additions were forced by the caller; anything else gets a MOD.
    let mut outs = Vec::with_capacity(outputs.len());
    for &o in outputs {
        if bound[o as usize] < P {
            outs.push(o);
        } else {
            outs.push(ops.len() as u32);
            ops.push(LOp::Mod(o));
            bound.push(reduced);
        }
    }

    // Keep what the outputs reach, renumbered densely.
    let mut live = vec![false; ops.len()];
    for &o in &outs {
        live[o as usize] = true;
    }
    for id in (0..ops.len()).rev() {
        if !live[id] {
            continue;
        }
        match ops[id] {
            LOp::Add(a, b) | LOp::AddMod(a, b) | LOp::MulMod(a, b) => {
                live[a as usize] = true;
                live[b as usize] = true;
            }
            LOp::Shl(_, a) | LOp::Mod(a) => live[a as usize] = true,
            LOp::Ite(c, x, y) => {
                live[c as usize] = true;
                live[x as usize] = true;
                live[y as usize] = true;
            }
            LOp::Input(_) | LOp::Const(_) => {}
        }
    }
    let mut renumber = vec![u32::MAX; ops.len()];
    let mut dense = Vec::new();
    let mut dense_bound = Vec::new();
    let mut origin = Vec::new();
    let mut cost = 0;
    for id in 0..ops.len() {
        if !live[id] {
            continue;
        }
        let r = |x: u32| renumber[x as usize];
        let op = match ops[id] {
            LOp::Add(a, b) => LOp::Add(r(a), r(b)),
            LOp::AddMod(a, b) => LOp::AddMod(r(a), r(b)),
            LOp::MulMod(a, b) => LOp::MulMod(r(a), r(b)),
            LOp::Shl(k, a) => LOp::Shl(k, r(a)),
            LOp::Mod(a) => LOp::Mod(r(a)),
            LOp::Ite(c, x, y) => LOp::Ite(r(c), r(x), r(y)),
            leaf => leaf,
        };
        cost += model_cost(&op);
        renumber[id] = dense.len() as u32;
        dense_bound.push(bound[id]);
        origin.push(match ops[id] {
            LOp::Mod(a) if id >= n => a,
            _ => id as u32,
        });
        dense.push(op);
    }
    Lowered {
        ops: dense,
        outputs: outs.iter().map(|&o| renumber[o as usize]).collect(),
        cost,
        index_of: renumber,
        bound: dense_bound,
        origin,
    }
}

fn is_add(g: &FGraph, id: u32) -> bool {
    matches!(g.nodes[id as usize], FNode::Add(..))
}

/// Lower `g`, then hill-climb: reduce one more addition whenever that lowers the
/// modelled total (an early reduction can let several later additions stay lazy).
///
/// With a loop, every value carried between iterations is reduced, so each
/// iteration starts from the same bounds and lowers to the same operations;
/// additions inside the loop are then tried one offset at a time, all iterations
/// together.
pub fn lower(g: &FGraph, outputs: &[u32], looped: Option<&Period>, shifts: bool) -> Lowered {
    let mut forced: HashSet<u32> = outputs.iter().copied().filter(|&o| is_add(g, o)).collect();
    // A branch tests a reduced word: reduce in the addition rather than after it.
    for node in &g.nodes {
        if let FNode::Ite(c, ..) = *node {
            if is_add(g, c) {
                forced.insert(c);
            }
        }
    }
    let mut groups: Vec<Vec<u32>> = Vec::new();
    let mut grouped: HashSet<u32> = HashSet::new();
    if let Some(p) = looped {
        let orbit = |off: usize| (0..p.reps).map(move |k| (p.start + k * p.len + off) as u32);
        for &(entering, off) in &p.carried {
            forced.extend(std::iter::once(entering).chain(orbit(off)).filter(|&id| is_add(g, id)));
        }
        for off in 0..p.len {
            grouped.extend(orbit(off));
            if is_add(g, (p.start + off) as u32) {
                groups.push(orbit(off).collect());
            }
        }
    }
    groups.extend((0..g.nodes.len() as u32).filter(|id| is_add(g, *id) && !grouped.contains(id)).map(|id| vec![id]));
    groups.retain(|group| !group.iter().any(|id| forced.contains(id)));

    let mut best = lower_with(g, outputs, &forced, shifts);
    loop {
        let mut improved = false;
        for group in &groups {
            if forced.contains(&group[0]) {
                continue;
            }
            forced.extend(group);
            let trial = lower_with(g, outputs, &forced, shifts);
            if trial.cost < best.cost {
                best = trial;
                improved = true;
            } else {
                for id in group {
                    forced.remove(id);
                }
            }
        }
        if !improved {
            return best;
        }
    }
}

/// The straightforward placement: reduce only where an addition would overflow.
pub fn lower_greedy(g: &FGraph, outputs: &[u32]) -> Lowered {
    let forced = outputs.iter().copied().filter(|&o| is_add(g, o)).collect();
    lower_with(g, outputs, &forced, true)
}

pub fn graph_shapes(g: &FGraph) -> Vec<Shape> {
    g.nodes
        .iter()
        .map(|node| match *node {
            FNode::Input(i) => Shape { kind: 1 << 32 | i as u64, args: vec![] },
            FNode::Const(_) => Shape { kind: 2, args: vec![] },
            FNode::Add(a, b) => Shape { kind: 3, args: vec![a, b] },
            FNode::Mul(a, b) => Shape { kind: 4, args: vec![a, b] },
            FNode::Ite(c, x, y) => Shape { kind: 5, args: vec![c, x, y] },
        })
        .collect()
}

impl Lowered {
    /// The loop `p` of the recorded graph in lowered ids, if every iteration
    /// lowered to the same operations.
    pub fn period(&self, p: &Period) -> Option<Period> {
        let live: Vec<u32> = (p.start..p.start + p.len).map(|id| self.index_of[id]).filter(|&id| id != u32::MAX).collect();
        let (start, len) = (*live.first()? as usize, live.len());
        let shapes: Vec<Shape> = self
            .ops
            .iter()
            .map(|op| match *op {
                LOp::Input(i) => Shape { kind: 1 << 32 | i as u64, args: vec![] },
                LOp::Const(_) => Shape { kind: 2, args: vec![] },
                LOp::Add(a, b) => Shape { kind: 3, args: vec![a, b] },
                LOp::AddMod(a, b) => Shape { kind: 4, args: vec![a, b] },
                LOp::MulMod(a, b) => Shape { kind: 5, args: vec![a, b] },
                LOp::Shl(k, a) => Shape { kind: 6 << 32 | k as u64, args: vec![a] },
                LOp::Mod(a) => Shape { kind: 7, args: vec![a] },
                LOp::Ite(c, x, y) => Shape { kind: 8, args: vec![c, x, y] },
            })
            .collect();
        let carried = period::check(&shapes, start, len, p.reps)?;
        Some(Period { start, len, reps: p.reps, carried })
    }
}
