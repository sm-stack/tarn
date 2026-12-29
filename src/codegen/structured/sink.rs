//! Where an ordered frame pushes the wide constants that it keeps on the stack,
//! with `Options::sink`: not at the entry, where every call pays for each, but
//! below the forks of the dispatch, before the first word that reads it.
//!
//! A constant that several methods read goes to the fork that leads to all of
//! them, or is pushed on both sides of one where the calls that then do without
//! it are worth the bytes of another copy. Nothing goes below a fork whose sides
//! meet, nor into a loop.
use super::*;
use crate::codegen::Objective;

/// A part of the dispatch, or a method: a leaf.
struct Part {
    region: usize,
    /// How often it is called, against the others.
    calls: u64,
    sides: Vec<Part>,
}

impl Emitter<'_> {
    /// Moves the constants of `prologue` to where they are read.
    pub(super) fn sink(&mut self, prologue: &mut Vec<Op>) {
        if !self.opt.sink || !self.ordered || !self.direct_returns { return; }
        let objective = Objective::gas(self.opt);
        let root = self.part(0, 1, &objective);
        for op in std::mem::take(prologue) {
            let v = op.result.filter(|v| op.req.is_empty() && self.pins.contains(v));
            let to = v.map_or(vec![0], |v| self.homes(&root, v, &op, root.calls, &objective).1);
            if to == [0] {
                prologue.push(op);
                continue;
            }
            for region in to { self.push_in(region, &op); }
        }
    }

    /// The sides of the one branch of `region` where its code ends, unless they
    /// meet or a loop starts before it.
    fn parted(&self, region: usize) -> Option<(usize, u32, (usize, usize))> {
        let mut found = None;
        for &id in self.order.iter().filter(|&&id| self.region[id] == region) {
            match self.low.ops[id] {
                LOp::Effect(crate::graph::Effect::Head, ..) => return None,
                LOp::Ite(c, ..) => if let Some(&arms) = self.arms.get(&id) {
                    if found.is_some() || self.joins.contains(&id) { return None; }
                    found = Some((id, c, arms));
                },
                _ => {}
            }
        }
        found
    }

    /// The dispatch from `region` on. `calls` is what it counts for as a method.
    fn part(&self, region: usize, calls: u64, objective: &Objective) -> Part {
        let leaf = Part { region, calls, sides: Vec::new() };
        let Some((_, c, (taken, other))) = self.parted(region).filter(|_| self.dispatches(region)) else { return leaf };
        let named = |last| objective.weight(self.selector(c, last));
        let sides = vec![self.part(taken, named(None), objective), self.part(other, named(Some(other)), objective)];
        Part { region, calls: sides.iter().map(|side| side.calls).sum(), sides }
    }

    /// The regions of `part` where `v` is best pushed by `op`, and their price.
    fn homes(&self, part: &Part, v: u32, op: &Op, calls: u64, objective: &Objective) -> (u128, Vec<usize>) {
        let here = objective.total(op.tail.len(), calls, u128::from(op.gas) * u128::from(part.calls));
        if part.sides.is_empty() { return (here, vec![self.deepest(part.region, v)]); }
        if self.reader(part.region, v).is_some() { return (here, vec![part.region]); }
        let (mut price, mut to) = (0, Vec::new());
        for side in part.sides.iter().filter(|side| self.read_in(side.region, v)) {
            let (more, homes) = self.homes(side, v, op, calls, objective);
            price += more;
            to.extend(homes);
        }
        if price <= here && !to.is_empty() { (price, to) } else { (here, vec![part.region]) }
    }

    /// The last region of a method that every read of `v` comes after.
    fn deepest(&self, region: usize, v: u32) -> usize {
        if self.reader(region, v).is_some() { return region; }
        let Some((_, _, (taken, other))) = self.parted(region) else { return region };
        match (self.read_in(taken, v), self.read_in(other, v)) {
            (true, false) => self.deepest(taken, v),
            (false, true) => self.deepest(other, v),
            _ => region,
        }
    }

    fn read_in(&self, region: usize, v: u32) -> bool {
        let mut reads = vec![0; self.position.len()];
        self.reads(region, &mut reads).is_ok() && reads[v as usize] > 0
    }

    /// The first operation of `region` itself that reads `v`.
    fn reader(&self, region: usize, v: u32) -> Option<usize> {
        self.order.iter().copied().filter(|&id| self.region[id] == region).find(|&id| self.ops[id].iter().any(|op| op.values().any(|read| read == v)))
    }

    /// Pushes `op` in `region`: right before its first reader where that is a
    /// plain operation with none in a branch before it, and else at the start.
    fn push_in(&mut self, region: usize, op: &Op) {
        let v = op.result.expect("a constant has a name");
        let plain = |id: &usize| self.parted(region).is_none_or(|(fork, ..)| fork != *id)
            && !self.arms.keys().any(|&fork| self.region[fork] == region && self.joins.contains(&fork))
            && !self.order.iter().any(|&at| self.region[at] == region && matches!(self.low.ops[at], LOp::Effect(crate::graph::Effect::Head, ..)));
        match self.reader(region, v).filter(plain) {
            Some(id) => self.ops[id].insert(0, op.clone()),
            None => self.sunk.entry(region).or_default().push(op.clone()),
        }
    }
}
