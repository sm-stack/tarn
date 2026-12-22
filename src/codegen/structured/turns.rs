//! Loops of ordered effects. Every arm ends the frame or a turn, so a turn
//! is an arm of the fork after `Head` that ends in `Next`. The words live
//! at the head keep their slots around a turn, and only the index and the
//! carried words take new values. Nothing stays in memory across a turn.
use super::*;
use crate::graph::Effect::{Head, Next, Select};
use crate::graph::Parts;

/// Where a turn starts, and the stack there.
#[derive(Clone)]
pub(super) struct Turn {
    label: usize,
    stack: Vec<u32>,
    /// What the way to it costs.
    cost: u32,
}

/// Name each turn's head, and have the head and the turn read what the loop
/// or the code after it reads of what was there before: such a value is
/// then computed once, ahead of the loop, and kept through every turn.
pub(super) fn plan(low: &mut Lowered) {
    let words = |op: &LOp| -> Vec<u32> {
        match op {
            LOp::Effect(_, xs, prev) => xs.words().into_iter().chain(*prev).collect(),
            op => op.reads(false).into_iter().map(|(v, _)| v).collect(),
        }
    };
    let n = low.ops.len();
    let mut used = vec![false; n];
    low.outputs.iter().for_each(|&v| used[v as usize] = true);
    for id in (0..n).rev() {
        if used[id] { words(&low.ops[id]).into_iter().for_each(|v| used[v as usize] = true); }
    }
    // The fork of a loop is the last whose predecessor is its head.
    let forks: BTreeMap<usize, usize> = (0..n).filter_map(|id| match low.ops[id] {
        LOp::Effect(Select, _, Some(prev)) if matches!(low.ops[prev as usize], LOp::Effect(Head, ..)) => Some((prev as usize, id)),
        _ => None,
    }).collect();
    for (&head, &fork) in &forks {
        let LOp::Effect(_, first, prev) = low.ops[head] else { unreachable!() };
        let mut varies = vec![false; n];
        for id in 0..head {
            varies[id] = first.words().contains(&(id as u32)) || words(&low.ops[id]).iter().any(|&v| varies[v as usize]);
        }
        // The predecessor of an effect is no value.
        let mut live: Vec<u32> = (head + 1..fork).filter(|&id| used[id]).flat_map(|id| match low.ops[id] {
            LOp::Effect(_, xs, _) => xs.words(),
            ref op => words(op),
        }).filter(|&v| (v as usize) < head && !varies[v as usize] && !matches!(low.ops[v as usize], LOp::Num(_) | LOp::Const(_))).collect();
        live.sort_unstable();
        live.dedup();
        let with = |xs: Parts| {
            let all: Vec<u32> = xs.words().into_iter().chain(live.iter().copied()).collect();
            Parts::new(&all, &vec![(0, 32); all.len()])
        };
        low.ops[head] = LOp::Effect(Head, with(first), prev);
        // The turns of this head: the arms of its fork but those inside of
        // another loop, which go back to that one.
        let LOp::Effect(_, arms, _) = low.ops[fork] else { unreachable!() };
        let mut todo = vec![arms.words()[1]];
        while let Some(id) = todo.pop() {
            match low.ops[id as usize] {
                LOp::Effect(Select, xs, prev) => {
                    let inner = prev.is_some_and(|prev| forks.get(&(prev as usize)) == Some(&(id as usize)));
                    todo.extend(&xs.words()[if inner { 2 } else { 1 }..]);
                }
                LOp::Effect(Next(_), xs, prev) => {
                    low.ops[id as usize] = LOp::Effect(Next(head as u32), with(xs), prev);
                }
                _ => {}
            }
        }
    }
}

impl Emitter<'_> {
    /// What `Head` and `Next` keep, for the count of the reads ahead.
    pub(super) fn kept(&self, id: usize) -> Vec<u32> {
        match self.low.ops[id] {
            LOp::Effect(Head | Next(_), xs, _) => xs.words().into_iter().filter(|&v| !self.number(v)).collect(),
            _ => Vec::new(),
        }
    }

    /// Where every turn starts: one copy of each word live there.
    pub(super) fn head(&mut self, id: usize, at: LiveState, need: &mut [u32]) -> Result<LiveState, LayoutError> {
        let kept = self.kept(id);
        kept.iter().for_each(|&v| need[v as usize] -= 1);
        let after = need.to_vec();
        let clean = |stack: &[u32]| stack.iter().all(|&v| after[v as usize] > 0 && stack.iter().filter(|&&s| s == v).count() == 1);
        let mut at = self.settle(at, &after, clean, None)?;
        if kept.iter().any(|&v| after[v as usize] > 0 && !at.stack.contains(&v)) {
            return Err(LayoutError::StackDepth("a word a loop keeps is not on the stack at its head".into()));
        }
        at.mem.clear();
        at.parked.clear();
        let label = self.label();
        self.cut("SEG");
        self.place(label);
        at.cost += 1;
        self.heads.insert(id, Turn { label, stack: at.stack.clone(), cost: at.cost });
        Ok(at)
    }

    /// The end of a turn: back to its head with the next words in place.
    pub(super) fn turn_back(&mut self, id: usize, at: LiveState, need: &mut [u32]) -> Result<u32, LayoutError> {
        let LOp::Effect(Next(head), next, _) = self.low.ops[id] else { return Err("not the end of a turn".into()) };
        let turn = self.heads.get(&(head as usize)).cloned().ok_or("a turn ends before its head")?;
        let LOp::Effect(Head, first, _) = self.low.ops[head as usize] else { return Err("a turn without a head".into()) };
        let (first, next) = (first.words(), next.words());
        let target: Vec<u32> = turn.stack.iter()
            .map(|v| first.iter().position(|x| x == v).map(|j| next[j]).ok_or("a word at a head that no turn keeps"))
            .collect::<Result<_, _>>()?;
        need.fill(0);
        target.iter().for_each(|&v| need[v as usize] = 1);
        let at = self.settle(at, need, |stack| stack == target, Some(&target))?;
        self.push_label(turn.label);
        self.code.push(0x56);
        self.steps += 1;
        self.cut("SEG");
        // The turn begins at its head's JUMPDEST.
        self.whole.turns.push(at.cost + 12 - turn.cost);
        Ok(at.cost + 11)
    }
}
