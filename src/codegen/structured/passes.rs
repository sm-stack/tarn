//! Which calls pass an instruction of a finished frame. Code that is shared
//! costs gas where a call passes it, so `outline` asks here what a copy is
//! worth in place: by which methods it is reached, how much those weigh,
//! whether it is in a loop and whether a call that passes can still return.
//! All of it is read off the jumps of the code. It overstates what a call
//! pays, since one that enters a method need not take every side of it.
use super::*;
use super::outline::{Item, Program};

/// The calls that pass one instruction, or a body that several places share.
#[derive(Clone, Default, PartialEq, Eq, Hash)]
pub(super) struct Passes {
    /// The arms of the dispatch, by their number in `Structured::methods`. The
    /// number after the last stands for the ways that are no method's.
    pub arms: Vec<usize>,
    pub turns: bool,
    /// Whether the call may still return.
    pub returns: bool,
    /// How many of the calls expected pass, each turn of a loop counted.
    pub heat: u64,
}

impl Passes {
    pub(super) fn and(mut self, other: &Self) -> Self {
        self.arms.extend(&other.arms);
        self.arms.sort_unstable();
        self.arms.dedup();
        Passes { arms: self.arms, turns: self.turns || other.turns, returns: self.returns || other.returns, heat: self.heat.saturating_add(other.heat) }
    }
}

/// The calls expected of a frame: the weight of each arm, and of all ways
/// that are no method's.
pub(super) fn weights(built: &Structured, objective: &Objective) -> Vec<u64> {
    built.methods.iter().map(|m| objective.weight(m.selector)).chain([1]).collect()
}

impl Program {
    /// For each instruction the place in the second list of what passes it.
    /// `entries` are the arms of the dispatch, each with where it starts.
    pub(super) fn passes(&self, entries: &[(usize, usize)], weights: &[u64], counts: &HashMap<usize, (usize, u64)>) -> (Vec<usize>, Vec<Passes>) {
        let starts: Vec<usize> = entries.iter().map(|e| e.1).collect();
        let last = weights.len() - 1;
        let mut arms = vec![Vec::new(); self.steps.len()];
        // Every call runs the dispatch. What it leads to besides the methods
        // is a receive, or the end of a call that names none.
        let (ahead, on) = (self.reached(&[0], &starts), self.leading(&starts));
        for at in (0..self.steps.len()).filter(|&at| ahead[at]) {
            arms[at] = if on[at] { (0..=last).collect() } else { vec![last] };
        }
        for &(arm, start) in entries {
            let own = self.reached(&[start], &[]);
            (0..self.steps.len()).filter(|&at| own[at]).for_each(|at| arms[at].push(arm));
        }
        let mut ends: Vec<usize> = (0..self.steps.len()).filter(|&at| matches!(self.steps[at].item.op(), 0x00 | 0xf3 | 0xff)).collect();
        // A detached procedure returns to its wrapper by an indirect
        // jump. Its caller's RETURN has not been attached yet.
        if ends.is_empty() {
            ends.extend((1..self.steps.len()).filter(|&at| self.steps[at].item.op() == 0x56
                && !matches!(self.steps[at - 1].item.op(), 0x5f..=0x7f)));
        }
        let (returns, turns) = (self.leading(&ends), self.turning());
        let visits = self.nesting(&turns, counts);
        let mut kinds: Vec<Passes> = Vec::new();
        let mut known: HashMap<Passes, usize> = HashMap::new();
        let by = arms.into_iter().enumerate().map(|(at, mut arms)| {
            arms.sort_unstable();
            arms.dedup();
            let each = arms.iter().map(|&arm| weights[arm]).sum::<u64>();
            let turns_here = if turns[at] { visits[at].unwrap_or(TURNS) } else { 1 };
            let heat = if returns[at] { each.saturating_mul(turns_here) } else { 0 };
            let passes = Passes { arms, turns: turns[at], returns: returns[at], heat };
            *known.entry(passes).or_insert_with_key(|passes| { kinds.push(passes.clone()); kinds.len() - 1 })
        }).collect();
        (by, kinds)
    }

    /// What comes after an instruction. The push of a label stands for the
    /// jump that takes it.
    fn after(&self, at: usize) -> impl Iterator<Item = usize> {
        let to = match self.steps[at].item { Item::Push(label) => Some(self.dest[label]), _ => None };
        let next = (!self.steps[at].item.ends() && at + 1 < self.steps.len()).then_some(at + 1);
        to.into_iter().chain(next)
    }

    /// What a call comes to from `from` on without passing one of `stop`.
    fn reached(&self, from: &[usize], stop: &[usize]) -> Vec<bool> {
        let mut seen = vec![false; self.steps.len()];
        let mut todo = from.to_vec();
        while let Some(at) = todo.pop() {
            if seen[at] || stop.contains(&at) { continue; }
            seen[at] = true;
            todo.extend(self.after(at));
        }
        seen
    }

    /// From where a call can come to one of `to`.
    fn leading(&self, to: &[usize]) -> Vec<bool> {
        let mut seen = vec![false; self.steps.len()];
        let mut todo = to.to_vec();
        while let Some(at) = todo.pop() {
            if std::mem::replace(&mut seen[at], true) { continue; }
            if at > 0 && !self.steps[at - 1].item.ends() { todo.push(at - 1); }
            if let Item::Dest(label) = self.steps[at].item { todo.extend(&self.pushes[label]); }
        }
        seen
    }

    /// Walk backwards from all latches of each natural loop together.
    /// The header cuts off the walk. A path from entry avoiding the
    /// header means it is not a natural loop. A foot test can make both
    /// the head and the body jump targets. Charge each source loop once.
    fn nesting(&self, turns: &[bool], counts: &HashMap<usize, (usize, u64)>) -> Vec<Option<u64>> {
        let mut visits = vec![None; turns.len()];
        let mut charged = HashSet::new();
        for (label, &head) in self.dest.iter().enumerate() {
            if !turns.get(head).copied().unwrap_or(false) { continue; }
            let mut todo: Vec<_> = self.pushes[label].iter().copied().filter(|&p| p > head && turns[p]).collect();
            if todo.is_empty() { continue; }
            let mut members = HashSet::from([head]);
            while let Some(at) = todo.pop() {
                if !members.insert(at) { continue; }
                if at > 0 && !self.steps[at - 1].item.ends() { todo.push(at - 1); }
                if let Item::Dest(l) = self.steps[at].item { todo.extend(&self.pushes[l]); }
            }
            if !members.contains(&0) {
                let source = counts.get(&head).copied();
                let trips = source.map_or(TURNS, |(_, n)| n);
                for at in members {
                    if source.is_some_and(|(id, _)| !charged.insert((id, at))) { continue; }
                    visits[at] = Some(trips.saturating_mul(visits[at].unwrap_or(1)));
                }
            }
        }
        visits
    }

    /// What a call can come to again: the turns of a loop.
    fn turning(&self) -> Vec<bool> {
        let mut turns = vec![false; self.steps.len()];
        for &head in self.dest.iter().filter(|&&at| at < self.steps.len()) {
            if turns[head] { continue; }
            let from: Vec<usize> = self.after(head).collect();
            let on = self.reached(&from, &[]);
            if !on[head] { continue; }
            let back = self.leading(&[head]);
            (0..turns.len()).filter(|&at| on[at] && back[at]).for_each(|at| turns[at] = true);
        }
        turns
    }
}
