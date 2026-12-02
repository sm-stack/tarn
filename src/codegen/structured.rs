//! Bytecode for a kernel that branches.
//!
//! An `Ite` becomes a JUMPI: the nodes only one arm needs are computed inside
//! that arm, and the two arms end in the same stack layout, where the code
//! after them continues. Straight pieces between branches are scheduled by the
//! same beam search as a branch-free kernel.
//!
//! Besides the bytes this writes a plan: the pieces the code falls into, with
//! their step counts and the nodes their instructions compute. The Lean
//! generator follows it to cut the check; nothing in it is trusted.
//!
//! Not done: a branch condition is reduced with MOD even where an ADDMOD the
//! kernel already has would do, and every input is loaded up front whether or
//! not the path taken reads it.

use super::*;

pub struct Structured {
    pub code: Vec<u8>,
    /// Modelled gas of the costlier path.
    pub gas: u64,
    pub plan: Vec<String>,
}

/// Where the code stands between two pieces: the stack, and gas so far.
struct At {
    stack: Vec<u32>,
    cost: u32,
}

struct Emitter<'a> {
    low: &'a Lowered,
    opt: &'a Options,
    /// Position in the graph text of the node each lowered operation computes.
    position: &'a [u32],
    p: u32,
    /// The stack operations of each lowered operation; empty for an `Ite`.
    ops: Vec<Vec<Op>>,
    /// Region of each operation: 0 is the kernel itself, the others are arms.
    region: Vec<usize>,
    /// Regions of the two arms of each `Ite`: (taken where nonzero, the other).
    arms: HashMap<usize, (usize, usize)>,
    /// The value an `Ite` branches on, if its condition must be reduced first.
    reduced: HashMap<usize, u32>,
    /// Constants kept on the stack from the start.
    pins: HashSet<u32>,
    code: Vec<u8>,
    /// Places holding a two-byte jump target, and the label each names.
    fixups: Vec<(usize, usize)>,
    labels: Vec<usize>,
    plan: Vec<String>,
    /// The straight piece being laid out: its steps and witness so far.
    steps: usize,
    wit: Vec<u32>,
}

fn instructions(bytes: &[u8]) -> usize {
    let (mut at, mut count) = (0, 0);
    while at < bytes.len() {
        at += if (0x60..=0x7f).contains(&bytes[at]) { bytes[at] as usize - 0x5e } else { 1 };
        count += 1;
    }
    count
}

/// What the outputs reach, never following the edge from `skip.0` to its
/// taken arm (`skip.1`) or to its other arm.
fn reach(low: &Lowered, skip: Option<(usize, bool)>) -> Vec<bool> {
    let mut live = vec![false; low.ops.len()];
    for &o in &low.outputs {
        live[o as usize] = true;
    }
    for id in (0..low.ops.len()).rev() {
        if !live[id] {
            continue;
        }
        match low.ops[id] {
            LOp::Add(a, b) | LOp::AddMod(a, b) | LOp::MulMod(a, b) => {
                live[a as usize] = true;
                live[b as usize] = true;
            }
            LOp::Shl(_, a) | LOp::Mod(a) => live[a as usize] = true,
            LOp::Ite(c, x, y) => {
                live[c as usize] = true;
                if skip != Some((id, true)) {
                    live[x as usize] = true;
                }
                if skip != Some((id, false)) {
                    live[y as usize] = true;
                }
            }
            LOp::Input(_) | LOp::Const(_) => {}
        }
    }
    live
}

impl<'a> Emitter<'a> {
    fn label(&mut self) -> usize {
        self.labels.push(usize::MAX);
        self.labels.len() - 1
    }

    fn place(&mut self, label: usize) {
        self.labels[label] = self.code.len();
        self.code.push(0x5b);
        self.steps += 1;
    }

    fn push_label(&mut self, label: usize) {
        self.code.push(0x61);
        self.fixups.push((self.code.len(), label));
        self.code.extend([0, 0]);
        self.steps += 1;
    }

    /// End the piece being laid out, as plan line `head`.
    fn cut(&mut self, head: &str) {
        let wit: Vec<String> = self.wit.drain(..).map(|id| self.position[id as usize].to_string()).collect();
        self.plan.push(format!("{head} {} : {}", self.steps, wit.join(" ")));
        self.steps = 0;
    }

    /// Schedule `ops` from `at` and append the cheapest result.
    fn run(&mut self, ops: &[Op], at: At, need: &mut Vec<u32>) -> Result<At, String> {
        if ops.is_empty() {
            return Ok(at);
        }
        let beam = run(ops, vec![State { stack: at.stack, cost: 0, code: None }], need, self.p, self.opt)?;
        let best = beam.iter().min_by_key(|s| s.cost).expect("beam is never empty here");
        let bytes = best.bytes();
        self.steps += instructions(&bytes);
        self.wit.extend(best.witness());
        self.code.extend(bytes);
        Ok(At { stack: best.stack.clone(), cost: at.cost + best.cost })
    }

    /// Swaps and pops from `at` to a layout `done` accepts.
    fn settle(&mut self, at: At, need: &[u32], done: impl Fn(&[u32]) -> bool) -> Result<At, String> {
        let (stack, cost, bytes) = settle(&at.stack, need, done).ok_or("the two sides of a branch cannot meet in one stack layout")?;
        self.steps += instructions(&bytes);
        self.code.extend(bytes);
        Ok(At { stack, cost: at.cost + cost })
    }

    /// Reads of each value by `region` and the arms inside it.
    fn reads(&self, region: usize, into: &mut Vec<u32>) {
        for id in 0..self.low.ops.len() {
            if self.region[id] != region {
                continue;
            }
            for op in &self.ops[id] {
                for v in op.values() {
                    into[v as usize] += 1;
                }
            }
            if let LOp::Ite(c, x, y) = self.low.ops[id] {
                let (taken, other) = self.arms[&id];
                self.reads(taken, into);
                self.reads(other, into);
                for op in self.branch_ops(id, c).iter().chain(&self.arm_end(id, x)).chain(&self.arm_end(id, y)) {
                    for v in op.values() {
                        into[v as usize] += 1;
                    }
                }
            }
        }
    }

    /// Bring the condition of `ite` to the top, reduced if it has to be, and take it off.
    fn branch_ops(&self, ite: usize, c: u32) -> Vec<Op> {
        let mut ops = Vec::new();
        let mut on = c;
        if let Some(&reduced) = self.reduced.get(&ite) {
            let wit = matches!(self.low.ops[c as usize], LOp::Input(_)).then_some(c);
            ops.push(Op { req: vec![self.p, c], imms: vec![], commutes: false, result: Some(reduced), tail: vec![0x06], gas: 5, wit });
            on = reduced;
        }
        ops.push(Op { req: vec![on], imms: vec![], commutes: false, result: None, tail: vec![], gas: 0, wit: None });
        ops
    }

    /// The arm's value becomes the value of `ite`: no instruction, a new name.
    fn arm_end(&self, ite: usize, value: u32) -> Vec<Op> {
        let (req, imms) = match self.low.ops[value as usize] {
            LOp::Const(c) if !self.pinned(value) => (vec![IMM], vec![c]),
            _ => (vec![value], vec![]),
        };
        vec![Op { req, imms, commutes: false, result: Some(ite as u32), tail: vec![], gas: 0, wit: None }]
    }

    fn pinned(&self, id: u32) -> bool {
        self.pins.contains(&id)
    }

    /// Lay out `region`, then `tail`.
    fn region(&mut self, region: usize, mut at: At, need: &mut Vec<u32>, tail: Vec<Op>) -> Result<At, String> {
        let mut pending: Vec<Op> = Vec::new();
        for id in 0..self.low.ops.len() {
            if self.region[id] != region {
                continue;
            }
            let LOp::Ite(c, x, y) = self.low.ops[id] else {
                pending.extend(self.ops[id].iter().cloned());
                continue;
            };
            pending.extend(self.branch_ops(id, c));
            at = self.run(&std::mem::take(&mut pending), at, need)?;

            let (taken, other) = self.arms[&id];
            let (to_taken, join) = (self.label(), self.label());
            self.push_label(to_taken);
            self.cut(&format!("FORK {}", self.position[c as usize]));
            self.code.push(0x57);

            // What each side still reads: everything ahead but the other side.
            let (mut in_taken, mut in_other) = (vec![0u32; need.len()], vec![0u32; need.len()]);
            self.reads(taken, &mut in_taken);
            self.reads(other, &mut in_other);
            for op in self.arm_end(id, x) {
                op.values().for_each(|v| in_taken[v as usize] += 1);
            }
            for op in self.arm_end(id, y) {
                op.values().for_each(|v| in_other[v as usize] += 1);
            }
            let mut need_other: Vec<u32> = need.iter().zip(&in_taken).map(|(n, t)| n - t).collect();
            let mut need_taken: Vec<u32> = need.iter().zip(&in_other).map(|(n, o)| n - o).collect();

            // The side not taken falls through, and fixes the layout both meet in:
            // one copy of each value still read, nothing else.
            self.plan.push("ELSE".into());
            let start = At { stack: at.stack.clone(), cost: 0 };
            let fell = self.region(other, start, &mut need_other, self.arm_end(id, y))?;
            let after = need_other.clone();
            let clean = |stack: &[u32]| stack.iter().all(|&v| after[v as usize] > 0 && stack.iter().filter(|&&s| s == v).count() == 1);
            let fell = self.settle(fell, &after, clean)?;
            self.push_label(join);
            self.code.push(0x56);
            self.steps += 1;
            self.cut("SEG");

            self.plan.push("THEN".into());
            self.place(to_taken);
            let start = At { stack: at.stack.clone(), cost: 0 };
            let took = self.region(taken, start, &mut need_taken, self.arm_end(id, x))?;
            assert_eq!(need_taken, after, "the two sides of a branch leave different reads ahead");
            let meet = fell.stack.clone();
            let took = self.settle(took, &after, |stack| stack == &meet[..])?;
            self.cut("SEG");

            self.plan.push(format!("JOIN {}", self.position[id]));
            self.place(join);
            // PUSH2 and JUMPI; then PUSH2 and JUMP on one side, a JUMPDEST on the other; the join.
            at = At { stack: meet, cost: at.cost + 13 + (fell.cost + 11).max(took.cost + 1) + 1 };
            *need = after;
        }
        pending.extend(tail);
        self.run(&pending, at, need)
    }
}

/// `position[i]` is where the node lowered operation `i` computes sits in the graph text.
pub fn emit_structured(low: &Lowered, position: &[u32], opt: &Options) -> Result<Structured, String> {
    let n = low.ops.len();
    let mut b = Builder::new(low);

    // Everything every path needs first: p, the wide constants, the inputs.
    let mut prologue = b.pins(0..0);
    for id in 0..n as u32 {
        b.load(id, &mut prologue);
    }
    let pins: HashSet<u32> = (0..n as u32).filter(|&id| matches!(low.ops[id as usize], LOp::Const(_)) && b.pinned(id)).collect();
    let ops: Vec<Vec<Op>> = (0..n).map(|id| {
        let mut ops = Vec::new();
        b.node(id, &mut ops);
        ops
    }).collect();
    let mut tail = Vec::new();
    b.outputs(&mut tail);

    // An arm is what the outputs reach only through one edge of an `Ite`.
    // A node in several arms belongs to the smallest, the innermost.
    let all = reach(low, None);
    let mut region = vec![0usize; n];
    let mut size = vec![usize::MAX; n];
    let mut arms = HashMap::new();
    let mut reduced = HashMap::new();
    let mut regions = 1;
    let mut values = b.values() as u32;
    for id in 0..n {
        let LOp::Ite(c, ..) = low.ops[id] else { continue };
        if !all[id] {
            continue;
        }
        for taken in [true, false] {
            let without = reach(low, Some((id, taken)));
            let arm: Vec<usize> = (0..n).filter(|&i| all[i] && !without[i]).collect();
            for &i in &arm {
                if arm.len() < size[i] {
                    size[i] = arm.len();
                    region[i] = regions;
                }
            }
            regions += 1;
        }
        if matches!(low.ops[c as usize], LOp::Const(_)) {
            return Err("a branch on a constant".into());
        }
        arms.insert(id, (regions - 2, regions - 1));
        if low.bound[c as usize] >= P {
            reduced.insert(id, values);
            values += 1;
        }
    }

    let mut e = Emitter {
        low,
        opt,
        position,
        p: b.p,
        ops,
        region,
        arms,
        reduced,
        pins,
        code: Vec::new(),
        fixups: Vec::new(),
        labels: Vec::new(),
        plan: Vec::new(),
        steps: 0,
        wit: Vec::new(),
    };
    let mut need = vec![0u32; values as usize];
    for op in prologue.iter().chain(&tail) {
        op.values().for_each(|v| need[v as usize] += 1);
    }
    e.reads(0, &mut need);

    let at = e.run(&prologue, At { stack: vec![], cost: 0 }, &mut need)?;
    let at = e.region(0, at, &mut need, tail)?;
    e.code.extend(push_bytes(U256::from(32 * low.outputs.len())));
    e.code.extend([0x5f, 0xf3]);
    e.steps += 3;
    e.cut("END");

    for (at, label) in e.fixups {
        let target = e.labels[label];
        e.code[at] = (target >> 8) as u8;
        e.code[at + 1] = target as u8;
    }
    Ok(Structured { code: e.code, gas: at.cost as u64 + 5 + memory_gas(low.outputs.len() as u64), plan: e.plan })
}
