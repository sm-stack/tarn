//! Which way the tests of an ordered frame jump. A test that must hold
//! jumps where it fails, to a stub that all failures with the same data
//! share: the way on pays neither the ISZERO nor a JUMPDEST. A stub is
//! laid out once, and no path that succeeds enters one.
//!
//! Only a word that is the ISZERO of another can be tested the other way.
//! The checker reads either from the code (`fork`, in `Tx/Control.lean`).
use super::*;
use super::guards::revert_with;
use crate::graph::{Effect, Parts};

/// Have the tests of `c = ISZERO(x)` test `x` where nothing else reads `c`,
/// and leave `c` out. `forks` are the terminal branches.
pub(super) fn plan(low: &mut Lowered, forks: &[usize]) {
    let zeros: Vec<(u32, u32)> = low.ops.iter().enumerate()
        .filter_map(|(c, op)| if let LOp::IsZero(x) = *op { Some((c as u32, x)) } else { None }).collect();
    for (c, x) in zeros {
        let only = |words: &[u32]| words.iter().filter(|&&v| v == c).count() == 1;
        let mut tests = Vec::new();
        let read = low.ops.iter().enumerate().any(|(id, op)| {
            let (test, rest) = match op {
                LOp::Effect(Effect::Check | Effect::Panic, xs, _) => (only(&xs.words()), false),
                LOp::Effect(_, xs, _) => (false, xs.words().contains(&c)),
                &LOp::Ite(t, y, n) if forks.contains(&id) => (t == c && only(&[t, y, n]), [y, n].contains(&c)),
                op => (false, op.reads(false).iter().any(|r| r.0 == c)),
            };
            if test { tests.push(id); }
            rest
        });
        if read || tests.is_empty() || low.outputs.contains(&c) { continue; }
        for id in tests {
            low.ops[id] = match low.ops[id] {
                LOp::Ite(_, y, n) => LOp::Ite(x, n, y),
                LOp::Effect(op, _, prev) => LOp::Effect(Effect::Refuse(op == Effect::Panic), Parts::new(&[x], &[(0, 32)]), prev),
                _ => unreachable!("a test"),
            };
        }
        low.ops[c as usize] = LOp::Num(U256::ZERO);
    }
}

impl Emitter<'_> {
    /// Jump to the stub that reverts with `data` where the word on top is
    /// not zero.
    pub(super) fn refuse(&mut self, id: usize, data: &[u8], at: LiveState) -> LiveState {
        let mut stub = Vec::new();
        revert_with(&mut stub, data);
        let tail = 1 + revert_gas(&stub);
        let label = match self.stubs.iter().find(|(code, _)| *code == stub) {
            Some(&(_, label)) => label,
            None => {
                let label = self.label();
                self.stubs.push((stub, label));
                label
            }
        };
        self.push_label(label);
        self.cut(&format!("REFUSE {}", self.position[id]));
        let at = LiveState { cost: at.cost + 13, ..at };
        self.paths.push(at.cost);
        self.marks.push((self.code.len(), Mark::Fail(at.cost as i64, tail)));
        self.code.push(0x57);
        at
    }

    /// The stubs, where no code falls into them.
    pub(super) fn lay_stubs(&mut self) {
        for (code, label) in std::mem::take(&mut self.stubs) {
            self.place(label);
            self.code.extend(code);
        }
    }

    /// The arm at `label` is the last code. Where it only moves words and
    /// reverts, and an arm before it has the same bytes, that one serves
    /// for both. A step that computes would need a witness for each.
    pub(super) fn share_revert(&mut self, label: usize) {
        let from = self.labels[label] - self.base;
        let arm = self.code[from..].to_vec();
        let moves = |op: u8| matches!(op, 0x50 | 0x52 | 0x5b | 0x5f..=0x9f | 0xfd);
        let mut at = 0;
        while at < arm.len() {
            if !moves(arm[at]) { return; }
            at += 1 + if (0x60..=0x7f).contains(&arm[at]) { arm[at] as usize - 0x5f } else { 0 };
        }
        if arm.last() != Some(&0xfd) { return; }
        match self.reverts.iter().find(|(code, _)| *code == arm) {
            Some(&(_, first)) => {
                self.code.truncate(from);
                self.placed.pop();
                self.labels[label] = self.labels[first];
            }
            None => self.reverts.push((arm, label)),
        }
    }
}
