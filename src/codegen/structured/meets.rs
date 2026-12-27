//! Branches of ordered effects whose sides meet. A side that comes to the
//! join ends in `Pass`: its words take the join's names, the stack goes to
//! the layout that the first such side left, and what follows the join is
//! laid out once. Any other side ends the frame or a turn, as in every other
//! branch of an ordered frame. Nothing in memory is known at the join.
use super::*;
use crate::graph::Effect::{Join as Meet, Joined, Next, Pass, Quit, Select};

/// A join whose sides are being laid out.
pub(super) struct Open {
    /// The branch, and where its sides meet.
    id: usize,
    join: Join,
    /// Which of the ways through the sides come to it.
    came: Vec<usize>,
}

/// The branches of an ordered frame whose sides meet: an effect comes after
/// them. Every other branch there is the last of its region. The kernels of
/// `Build` order what follows by an `if` over the ends of its sides, which
/// is a value there: no side of theirs has a `Pass`.
pub(in crate::codegen) fn joins(low: &Lowered) -> HashSet<usize> {
    if !low.ops.iter().any(|op| matches!(op, LOp::Effect(Pass(_), ..))) {
        return HashSet::new();
    }
    low.ops.iter().filter_map(|op| match *op {
        LOp::Effect(_, _, Some(prev)) if matches!(low.ops[prev as usize], LOp::Ite(..)) => Some(prev as usize),
        _ => None,
    }).collect()
}

/// The words that the sides of `join` leave, in order.
pub(in crate::codegen) fn joined(low: &Lowered, join: u32) -> Vec<u32> {
    let mut last = join;
    (join..low.ops.len() as u32).filter(|&id| {
        let next = matches!(low.ops[id as usize], LOp::Effect(Joined, _, Some(prev)) if prev == last);
        if next { last = id; }
        next
    }).collect()
}

/// Have each `Pass` name its join.
pub(super) fn plan(low: &mut Lowered) {
    for join in 0..low.ops.len() {
        let LOp::Effect(Meet, xs, _) = low.ops[join] else { continue };
        let mut todo = xs.words()[1..].to_vec();
        while let Some(end) = todo.pop() {
            match low.ops[end as usize] {
                LOp::Effect(Select, xs, _) => todo.extend(&xs.words()[1..]),
                LOp::Effect(Pass(_), xs, prev) => low.ops[end as usize] = LOp::Effect(Pass(join as u32), xs, prev),
                _ => {}
            }
        }
    }
}

impl Emitter<'_> {
    /// Whether each way through `region` ends the frame.
    pub(super) fn ends(&self, region: usize) -> bool {
        (0..self.low.ops.len()).filter(|&id| self.region[id] == region).all(|id| match self.low.ops[id] {
            LOp::Effect(Pass(join), ..) => self.met.iter().all(|open| open.id != join as usize),
            LOp::Effect(Next(head) | Quit(head), ..) => !self.heads.contains_key(&(head as usize)),
            _ => self.arms.get(&id).is_none_or(|&(taken, other)| self.ends(taken) && self.ends(other)),
        })
    }

    /// Whether `region` does nothing but come to a join.
    pub(super) fn passes(&self, region: usize) -> bool {
        let mut own = (0..self.low.ops.len()).filter(|&id| self.region[id] == region && matches!(self.low.ops[id], LOp::Effect(..) | LOp::Ite(..)));
        own.next().is_some_and(|id| matches!(self.low.ops[id], LOp::Effect(Pass(_), ..)))
    }

    /// The branch `id`, after the operations `pending`, and its sides: where
    /// they meet.
    pub(super) fn lay_join(&mut self, id: usize, pending: Vec<Op>, at: LiveState, need: &mut Vec<u32>) -> Result<LiveState, LayoutError> {
        let (label, arms) = (self.label(), self.spine.1);
        let outer = std::mem::take(&mut self.whole.reverts);
        self.met.push(Open { id, join: Join { label, meet: None, after: Vec::new(), costs: Vec::new(), into: None }, came: Vec::new() });
        let mut ways = Join { label, meet: None, after: Vec::new(), costs: Vec::new(), into: None };
        self.fork(id, pending, at, need, &[], &mut ways, true)?;
        let Open { join, came, .. } = self.met.pop().expect("the join just opened");
        let reverts = std::mem::replace(&mut self.whole.reverts, outer);
        // A method that lies in a side has the ways that do not come here.
        let first = self.strays.len();
        let leaves = |i: &usize| !came.contains(i);
        for k in arms..self.spine.1 {
            let Some(m) = self.methods.get_mut(k) else { continue };
            let own: Vec<usize> = (m.from.0..m.from.0 + m.returns.len()).filter(leaves).collect();
            m.from.0 = first + (0..m.from.0).filter(leaves).count();
            m.returns = own.iter().map(|&i| ways.costs[i]).collect();
            m.reverts = (0..own.len()).filter(|&k| reverts.contains(&own[k])).collect();
            self.adrift.push(k);
        }
        self.strays.extend(ways.costs.iter().enumerate().filter(|(i, _)| !came.contains(i)).map(|(i, &cost)| (cost, reverts.contains(&i))));
        self.place(label);
        let mut at = join.meet.ok_or_else(|| LayoutError::JoinDivergence("no side comes to the join".into()))?;
        at.cost = came.iter().map(|&i| ways.costs[i]).max().expect("a side came") + 1;
        *need = join.after;
        Ok(at)
    }

    /// The end of a side at a join, after the words took their names.
    pub(super) fn pass(&mut self, join: u32, at: LiveState, need: &mut Vec<u32>, ways: &mut Join, falls: bool) -> Result<(), LayoutError> {
        let Some(open) = self.met.last_mut().filter(|open| open.id == join as usize) else {
            return Err("a side ends at a join it is not in".into());
        };
        open.came.push(ways.costs.len());
        let mut open = self.met.pop().expect("an open join");
        self.meet(at, need, &mut open.join, falls)?;
        if falls && !self.moves_last() {
            // The join's own JUMPDEST belongs to what follows it.
            self.code.push(0x5b);
            let Some(PlanLine::Seg { steps, .. }) = self.plan.last_mut() else { return Err("a side with no segment".into()) };
            *steps += 1;
            *open.join.costs.last_mut().expect("the side's gas") += 1;
        }
        ways.costs.extend(open.join.costs.last());
        self.met.push(open);
        let kept = self.met.last().and_then(|open| open.join.meet.as_ref()).expect("the side came");
        if !kept.mem.is_empty() || !kept.parked.is_empty() {
            return Err(LayoutError::StackDepth("a word is in memory where the sides of a branch meet".into()));
        }
        Ok(())
    }

    /// Whether the side ends in an instruction that computes nothing and is
    /// no effect. The checker follows it from there to the join, with the
    /// words named: a piece of code of its own.
    fn moves_last(&self) -> bool {
        let (mut at, mut last) = (0, 0x5b);
        while let Some(&op) = self.code.get(at) {
            last = op;
            at += 1 + if (0x60..=0x7f).contains(&op) { op as usize - 0x5f } else { 0 };
        }
        matches!(last, 0x50 | 0x5b | 0x90..=0x9f)
    }

    /// The ways out of the sides of joins, as ways of the side they lie in.
    pub(super) fn stray(&mut self, costs: &mut Vec<u32>) {
        for k in std::mem::take(&mut self.adrift) { self.methods[k].from.0 += costs.len(); }
        for (cost, reverts) in std::mem::take(&mut self.strays) {
            if reverts { self.whole.reverts.push(costs.len()); }
            costs.push(cost);
        }
    }
}
