use super::*;
use crate::codegen::repeats;

impl<'a> Emitter<'a> {
    /// The scheduler has stored every result. Nested forks have
    /// already returned on both sides and need no common suffix. The gas
    /// of the exit, or none if `id` is no exit.
    pub(super) fn return_tail(&mut self, id: usize) -> Option<u64> {
        use crate::graph::Effect::{Bubble, Built, Deploy, Over, Relay, Return, Revert, SelfDestruct};
        use crate::graph::Taker;
        let LOp::Effect(end @ (Return | Deploy | Relay | Bubble | Revert | SelfDestruct | Built(Taker::Return | Taker::Revert, _)
            | Over(Taker::Return | Taker::Revert)), args, _) = self.low.ops[id] else { return None };
        // The operation itself is the exit.
        if end == SelfDestruct {
            self.cut("END");
            return Some(5000);
        }
        if let Built(..) | Over(_) = end {
            self.cut("END");
            return Some(0);
        }
        if matches!(end, Relay | Bubble) {
            // The whole return buffer to 0, over what no exit reads.
            self.code.extend([0x3d, 0x5f, 0x5f, 0x3e, 0x3d, 0x5f, if end == Relay { 0xf3 } else { 0xfd }]);
            self.steps += 7;
            self.cut("END");
            return Some(13);
        }
        let mut bytes = args.words().len() * 32;
        if end == Revert && bytes == 0 {
            self.code.extend([0x5f, 0x5f, 0xfd]);
            self.steps += 3;
            self.cut("END");
            return Some(4);
        }
        if end == Revert {
            // The selector is the last four bytes of the first word.
            self.code.extend(push_bytes(U256::from(bytes - 28)));
            self.code.extend([0x60, 28, 0xfd]);
            self.steps += 3;
            self.cut("END");
            return Some(6);
        }
        let mut copy = 0;
        if end == Deploy {
            // The image goes below the words. Nothing reads memory after.
            let image = self.opt.image;
            self.code.extend(push_bytes(U256::from(image)));
            self.relocs.push(RelocSite { at: self.code.len(), len: 3, kind: RelocKind::CodeEnd(0), frame: 0 });
            self.code.extend([0x61, 0, 0, 0x5f, 0x39]);
            self.steps += 4;
            bytes += image;
            copy = 11 + 3 * image.div_ceil(32) as u64;
            self.inner_end = self.inner_end.max(bytes);
        }
        if end == Return && bytes == 0 {
            // STOP returns nothing, and memory is not read for it.
            self.code.push(0);
            self.steps += 1;
            self.cut("END");
            return Some(0);
        }
        self.code.extend(push_bytes(U256::from(bytes)));
        self.code.extend([0x5f, 0xf3]);
        self.steps += 3;
        self.cut("END");
        Some(copy + 5)
    }

    /// Lay out `region`, then `tail`.
    pub(super) fn region(&mut self, region: usize, at: LiveState, need: &mut Vec<u32>, tail: Vec<Op>, target: Option<&[u32]>) -> Result<LiveState, LayoutError> {
        let lead = if region == 0 { std::mem::take(&mut self.lead) } else { Vec::new() };
        let mut at = at;
        if region == 0 { self.park(&mut at, need); }
        let (at, mut pending) = self.steps_of(region, at, need, None, lead)?;
        pending.extend(tail);
        match target {
            Some(layout) => {
                // p was kept for every turn of the loops: now it is read by
                // what is left, and then dropped.
                need[self.p as usize] = pending.iter().flat_map(|op| op.values()).filter(|&v| v == self.p).count() as u32 + self.keeps_p as u32;
                for &v in layout {
                    if let Some(&slot) = at.parked.get(&v) {
                        let mut bytes = push_bytes(U256::from(slot));
                        bytes.push(0x51);
                        pending.push(Op { req: vec![], imms: vec![], commutes: false, result: Some(v), tail: bytes, gas: 6, wit: None, places: vec![], more: vec![], traits: None, call: None });
                    }
                }
                self.run_to(&pending, at, need, |stack| stack == layout, Some(layout))
            }
            None => self.run(&pending, at, need),
        }
    }

    /// The operations of `region` in their order, its loops and branches
    /// laid out, up to the branch `last` if one is named: where the code
    /// then stands, and the operations not yet scheduled.
    pub(super) fn steps_of(&mut self, region: usize, mut at: LiveState, need: &mut Vec<u32>, last: Option<usize>, mut pending: Vec<Op>) -> Result<(LiveState, Vec<Op>), LayoutError> {
        pending.extend(self.sunk.remove(&region).into_iter().flatten());
        at = self.due(region, None, &mut pending, at, need)?;
        let count = self.laid.get(region).map_or(0, Vec::len);
        for k in 0..count {
            let (place, id) = self.laid[region][k];
            self.settles = self.settling.contains(&region);
            // A choice another leads is made where that one is; and one
            // nothing reads is the body's stop alone, a word the branches
            // that leave stand for (`leaving`): it is never made.
            let unread = matches!(self.low.ops[id], LOp::Ite(..)) && !self.arms.contains_key(&id);
            if self.led.contains(&id) || unread {
                continue;
            }
            if last == Some(id) {
                break;
            }
            if let Some(&l) = self.first.get(&id) {
                if let Some(guard) = self.direct_guard(l, place, need, &pending, &at) {
                    at = self.lay_direct(guard, std::mem::take(&mut pending), at, need)?;
                } else {
                    at = self.run_with(&std::mem::take(&mut pending), at, need, false, region == 0)?;
                    if region == 0 { self.park(&mut at, need); }
                    at = self.lay_loop(l, region == 0, at, need)?;
                }
                if region == 0 { self.park(&mut at, need); }
            }
            if !matches!(self.low.ops[id], LOp::Ite(..)) {
                self.held_here(id, &at)?;
                if let Some(&head) = self.eves.get(&id) {
                    at = self.run_with(&std::mem::take(&mut pending), at, need, false, false)?;
                    at = self.settle_ahead(head, at, need);
                }
                self.here = id;
                pending.extend(self.ops[id].iter().cloned());
                use crate::graph::Effect::{Check, Head, Panic, Refuse};
                if let LOp::Effect(Head, ..) = self.low.ops[id] {
                    at = self.before_head(id, &mut pending, at, need)?;
                    at = self.run_with(&std::mem::take(&mut pending), at, need, false, false)?;
                    at = self.head(id, at, need)?;
                    continue;
                }
                if let LOp::Effect(op @ (Check | Panic(_) | Refuse(_)), ..) = self.low.ops[id] {
                    at = self.run_with(&std::mem::take(&mut pending), at, need, false, region == 0)?;
                    let mut data = Vec::new();
                    if let Panic(code) | Refuse(Some(code)) = op {
                        data.extend([0x4e, 0x48, 0x7b, 0x71]);
                        data.resize(36, 0);
                        data[35] = code;
                    }
                    at = if matches!(op, Refuse(_)) { self.refuse(id, &data, at) } else { self.guard_exit(id, &data, None, at, need, false)? };
                }
                at = self.due(region, Some(place), &mut pending, at, need)?;
                continue;
            }
            if let (LOp::Ite(c, ..), false) = (self.low.ops[id], self.switches.contains_key(&id)) {
                // A branch whose test a way out has settled: its side.
                if let Some(&nonzero) = at.known.get(&c) {
                    let (taken, other) = self.arms[&id];
                    let (lives, dead) = if nonzero { (taken, other) } else { (other, taken) };
                    let chosen = self.chosen(id)?;
                    let mut gone = vec![0u32; need.len()];
                    self.reads(dead, &mut gone)?;
                    gone[c as usize] += !self.chained.contains(&id) as u32;
                    for &(choice, x, y) in &chosen {
                        self.arm_end(choice, if nonzero { y } else { x }).iter().flat_map(|op| op.values()).for_each(|v| gone[v as usize] += 1);
                    }
                    need.iter_mut().zip(&gone).for_each(|(n, g)| *n -= g);
                    pending.extend(self.ops[id].iter().cloned());
                    (at, pending) = self.steps_of(lives, at, need, None, std::mem::take(&mut pending))?;
                    pending.extend(chosen.iter().flat_map(|&(choice, x, y)| self.arm_end(choice, if nonzero { x } else { y })));
                    at = self.due(region, Some(place), &mut pending, at, need)?;
                    continue;
                }
                if self.leaves.contains_key(&id) {
                    (at, pending) = self.leave(id, std::mem::take(&mut pending), at, need)?;
                    at = self.due(region, Some(place), &mut pending, at, need)?;
                    continue;
                }
            }
            if let Some((a, b)) = self.reversed_hash(id) {
                at = self.hash_choice(id, a, b, std::mem::take(&mut pending), at, need)?;
                at = self.due(region, Some(place), &mut pending, at, need)?;
                continue;
            }
            if self.joins.contains(&id) {
                at = self.lay_join(id, std::mem::take(&mut pending), at, need)?;
                continue;
            }
            // A branch whose sides meet here.
            let mut join = Join { label: self.label(), meet: None, after: Vec::new(), costs: Vec::new(), into: None };
            self.fork(id, std::mem::take(&mut pending), at, need, &[], &mut join, true)?;
            if self.direct_returns {
                at = LiveState { cost: *join.costs.iter().max().ok_or("empty return tree")?, ..Default::default() };
                self.stray(&mut join.costs);
                self.whole.returns = join.costs;
                need.fill(0);
                continue;
            }
            self.place(join.label);
            // Each way through, with the JUMPDEST they meet at.
            self.paths.extend(join.costs.iter().map(|cost| cost + 1));
            let cost = join.costs.iter().max().ok_or("branch has no sides")? + 1;
            at = join.meet.ok_or_else(|| LayoutError::JoinDivergence("branch has no common layout".into()))?;
            at.cost = cost;
            at.debug_assert_invariants();
            *need = join.after;
            at = self.due(region, Some(place), &mut pending, at, need)?;
        }
        // A nested branch can change settles. The original scan reset it
        // on every later operation, including those outside this region.
        if self.order.last().is_some_and(|&id| self.region[id] != region) {
            self.settles = self.settling.contains(&region);
        }
        Ok((at, pending))
    }

    /// Two single-use hashes differing only in the order of their
    /// words can share both stores and KECCAK. Check the actual ops
    /// too, to exclude pre-stores, literals, reloads and other work.
    fn reversed_hash(&self, id: usize) -> Option<(u32, u32)> {
        if !self.opt.reduce || self.members[&id] != [id] || self.loose.contains(&id)
            || self.switches.contains_key(&id) || self.shared.contains_key(&id)
            || self.asks.values().flatten().any(|ask| ask.2 == Ask::Inside(id)) {
            return None;
        }
        let LOp::Ite(_, x, y) = self.low.ops[id] else { return None };
        let (yes, no) = self.arms[&id];
        let pair = |side, h: u32| {
            if self.asks.contains_key(&side) || self.region[h as usize] != side
                || self.laid.get(side).is_some_and(|ops| ops.iter().any(|&(_, i)| i != h as usize)) {
                return None;
            }
            let LOp::Hash(2, [a,b,..]) = self.low.ops[h as usize] else { return None };
            let [one,two,hash] = self.ops[h as usize].as_slice() else { return None };
            (one.req == [a, IMM] && two.req == [b, IMM] && hash.wit == Some(h)).then_some((a,b))
        };
        let (a,b) = pair(yes, x)?;
        (pair(no, y)? == (b,a)).then_some((a,b))
    }

    fn hash_choice(&mut self, id: usize, a: u32, b: u32, mut pending: Vec<Op>, at: LiveState, need: &mut Vec<u32>) -> Result<LiveState, LayoutError> {
        let LOp::Ite(c, x, y) = self.low.ops[id] else { unreachable!() };
        // One read of each input replaces two. Neither arm computes a
        // separate stack result. Nothing may be reloaded above the triple.
        for v in [a,b,x,y] { need[v as usize] -= 1; }
        pending.extend(self.ops[id].iter().cloned());
        let (test, flip, _) = self.predicate(&mut pending, need, c, true, false);
        let mut op = self.branch_ops(test, need).pop().unwrap();
        op.req.splice(0..0, if flip { [a,b] } else { [b,a] });
        pending.push(op);
        let at = self.run(&pending, at, need)?;
        let label = self.label();
        self.push_label(label);
        self.cut(&format!("FORK {}", self.position[c as usize]));
        self.marks.push((self.code.len(), Mark::Side(3, 0)));
        self.code.extend([0x57, 0x90]);
        self.place(label);
        self.code.extend([0x60,32,0x52,0x60,64,0x52,0x60,64,0x60,32,0x20]);
        // Each proof follows the same suffix with its own hash witness.
        self.plan.push(PlanLine::Else);
        self.steps = if flip { 8 } else { 9 };
        self.wit.push(y);
        self.cut("SEG");
        self.plan.push(PlanLine::Then);
        self.steps = if flip { 9 } else { 8 };
        self.wit.push(x);
        self.cut("SEG");
        self.plan.push(PlanLine::Raw(format!("JOIN {}", self.position[id])));
        self.trace.last_mut().unwrap().push(Step::Fork { test: c, less: if flip { (0,3) } else { (3,0) }, taken: vec![], other: vec![] });
        let cost = at.cost + 13 + 3 + 1 + 60;
        self.paths.extend([cost, cost-3]);
        let mut stack = at.stack;
        stack.push(id as u32);
        Ok(LiveState { stack, cost, ..at })
    }

    /// With two opposite choices on their last reads, either the current
    /// layout or one SWAP must realize the joint result. Return the two
    /// stack indices in taken order. Each input must have a unique slot.
    pub(super) fn exchange(&self, chosen: &[(usize, u32, u32)], stack: &[u32], need: &[u32]) -> Option<(usize, usize)> {
        let &[(_, a, b), (_, x, y)] = chosen else { return None };
        if a == b || (a, b) != (y, x) || self.number(a) || self.number(b)
            || need[a as usize] != 2 || need[b as usize] != 2
            || stack.iter().enumerate().any(|(i, &v)| stack[..i].contains(&v))
        {
            return None;
        }
        let i = stack.iter().position(|&v| v == a)?;
        let j = stack.iter().position(|&v| v == b)?;
        (i.max(j) + 1 == stack.len() && i.abs_diff(j) <= 16).then_some((i, j))
    }

    /// Whether region `at` of the dispatch goes on with it: it branches
    /// before it does anything.
    pub(super) fn dispatches(&self, at: usize) -> bool {
        self.within(at).iter()
            .find_map(|&id| if self.arms.contains_key(&id) { Some(!self.joins.contains(&id) || self.table(id)) } else { matches!(self.low.ops[id], LOp::Effect(..)).then_some(false) })
            .unwrap_or(false)
    }

    /// Whether the branch `id` tests the selector, or for calldata. Before a
    /// fallback the ways of a table that are no method's meet. Of the branches
    /// whose sides meet, only such a one is part of the dispatch.
    fn table(&self, id: usize) -> bool {
        let LOp::Ite(c, ..) = self.low.ops[id] else { return false };
        let shifted = |v: u32| matches!(self.low.ops[v as usize], LOp::ShrBy(k, _) if matches!(self.low.ops[k as usize], LOp::Num(n) if n == U256::from(224)));
        // With a fallback the word has bits above it where there are no four bytes.
        let of = |v: u32| shifted(v) || matches!(self.low.ops[v as usize], LOp::Or(a, b) if shifted(a) || shifted(b));
        match self.low.ops[c as usize] {
            LOp::Size => true,
            LOp::Lt(word, k) | LOp::Eq(word, k) | LOp::Xor(word, k) => of(word) && self.number(k) || of(k) && self.number(word),
            _ => false,
        }
    }

    /// Whether `c` tests that a word is below a constant, as a table does
    /// that splits its selectors. Then neither side is one method's.
    fn splits(&self, c: u32) -> bool {
        matches!(self.low.ops[c as usize], LOp::Lt(_, k) if matches!(self.low.ops[k as usize], LOp::Num(_)))
    }

    /// The schedule that arm `k` of the dispatch has of its own
    /// (`Options::arm_forms`), and where the arm starts by it.
    fn own_form(&mut self, k: usize, start: LiveState, need: &[u32]) -> Result<LiveState, LayoutError> {
        let form = self.opt.arm_forms.get(k).copied().unwrap_or(0);
        self.sweeps |= k < crate::codegen::ARMS && self.opt.sweep_arms >> k & 1 != 0;
        if form != 0 { self.opt = &self.forms[usize::from(form % crate::codegen::DROPS) + crate::codegen::FORMS * usize::from(form / crate::codegen::EITHER)]; }
        if form & crate::codegen::DROPS == 0 { return Ok(start); }
        // A loop's head has no dead word. On top one costs a POP.
        self.settle(start, need, |stack: &[u32]| stack.last().is_none_or(|&v| need[v as usize] > 0), None)
    }

    /// The selector that an arm of the dispatch is for, where `c` is the test
    /// that leads to it. The last arm is what no test leads to, and refuses
    /// any other selector itself: `last` is where it does, by an EQ or a XOR
    /// (`polarity`).
    pub(super) fn selector(&self, c: u32, last: Option<usize>) -> Option<u32> {
        let number = |v: u32| match self.low.ops[v as usize] { LOp::Num(n) => u32::try_from(n).ok(), _ => None };
        let asked = |id: usize| match self.low.ops[id] {
            LOp::Eq(a, b) | LOp::Xor(a, b) => number(b).map(|id| (a, id)).or(number(a).map(|id| (b, id))),
            _ => None,
        };
        let first = asked(c as usize);
        let Some(last) = last else { return first.map(|own| own.1) };
        // The test before it is of the same word, or splits the table by it.
        let word = first.map(|own| own.0).or(match self.low.ops[c as usize] { LOp::Lt(word, _) => Some(word), _ => None })?;
        self.within(last).iter().find_map(|&at| asked(at).filter(|own| own.0 == word)).map(|own| own.1)
    }

    /// What arm `k` of the dispatch came to: its selector, its code from
    /// `start` on, its turns from `turned` on and the ways from `from` on.
    /// `entry` is the label of its first instruction.
    #[allow(clippy::too_many_arguments)]
    fn method(&mut self, k: usize, selector: Option<u32>, entry: usize, start: usize, turned: usize, from: usize, costs: &[u32]) {
        if self.methods.len() <= k { self.methods.resize(k + 1, Method::default()); }
        self.methods[k] = Method {
            size: self.code.len() - start, returns: costs[from..].to_vec(),
            reverts: self.whole.reverts.iter().filter(|&&way| way >= from).map(|way| way - from).collect(),
            turns: self.whole.turns[turned..].to_vec(), visits: Vec::new(),
            selector, entry: Some(entry), from: (from, turned), paid: 0,
        };
    }

    /// The branch `id`, after the operations `pending`: the side not taken
    /// falls through, and each side ends where `join` says, with `tail`
    /// run after its own value has the branch's name. One side of the two
    /// comes to that place with no jump, if `falls` and it is the last code
    /// before it: the costlier one. Where that is the side not taken, the
    /// side taken is laid out apart, after the rest of the code.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn fork(&mut self, id: usize, mut pending: Vec<Op>, at: LiveState, need: &mut Vec<u32>, tail: &[Op], join: &mut Join, falls: bool) -> Result<(), LayoutError> {
        if let Some(switch) = self.switches.get(&id).cloned() {
            if self.opt.cascade { pending.extend(self.ops[id].iter().cloned()); }
            return self.switch(switch, pending, at, need, tail, join, falls);
        }
        let LOp::Ite(c, ..) = self.low.ops[id] else { return Err(format!("operation {id} is no branch").into()) };
        pending.extend(self.ops[id].iter().cloned());
        let (taken, other) = self.arms[&id];
        // Sink an independent bit test to its consumer. The condition
        // is then already on top when the conditional jump needs it.
        if self.opt.cascade && self.members[&id].len() == 2 {
            if let Some(i) = pending.iter().rposition(|op| op.result == Some(c) && op.tail == [0x16]) {
                if pending[i + 1..].iter().all(|op| op.call.is_none() && !op.values().any(|v| v == c)) {
                    let test = pending.remove(i);
                    pending.push(test);
                }
            }
        }
        let can_flip = !self.ordered && !self.shared.contains_key(&id) && join.into.is_none() && self.weight(other) <= self.weight(taken) && !self.opt.fall_cheap;
        let reverse = self.compact && falls && join.meet.is_none() && can_flip
            && need[c as usize] == 1 && matches!(self.low.ops[c as usize], LOp::IsZero(_))
            && pending.last().is_some_and(|op| op.result == Some(c) && op.tail == [0x15]);
        let (test, flip, xor) = self.predicate(&mut pending, need, c, can_flip, false);
        if !xor { pending.extend(self.branch_ops(test, need)); }
        let mut at = self.run_with(&pending, at, need, false, self.region[id] == 0)?;
        let chosen = self.chosen(id)?;
        // The requirements next in turn that its sides test.
        let home = self.region[id];
        let done = self.asked.get(&home).copied().unwrap_or(0);
        let inside: Vec<usize> = self.asks.get(&home).map_or(Vec::new(), |asks| asks[done..].iter().take_while(|ask| ask.2 == Ask::Inside(id)).map(|ask| ask.0).collect());
        if !inside.is_empty() {
            self.asked.insert(home, done + inside.len());
        }
        // The first of two tests whose taken sides are one block
        // (`shared_pairs`), or the second: its taken side goes on into
        // the block the first test jumps to.
        let second = self.shared.get(&id).copied();
        let left_by = self.left_by(id);
        let entered = join.into.clone().filter(|into| into.inner == id && into.came.is_none());
        let to_taken = self.label();
        if let Some(lp) = self.heat.heads.values_mut().find(|lp| lp.fork == id) {
            lp.body = Some(to_taken);
        }
        let reverse = reverse && !xor && !flip && inside.is_empty()
            && self.relocs.last().is_none_or(|r| r.at + r.len < self.code.len())
            && self.wit.last() == Some(&c) && self.code.last() == Some(&0x15);
        let fork = self.plan.len();
        let saved = reverse.then(|| (self.code.len() - 1, self.fixups.len(), self.steps - 1, self.wit.clone()));
        self.jump_target(to_taken, xor, &mut at);
        self.cut(&format!("FORK {}", self.position[c as usize]));
        let (mark, from) = (self.marks.len(), join.costs.len());
        self.marks.push((self.code.len(), Mark::Side(0, 0)));
        self.code.push(0x57);

        // A contract with a receive tests for calldata first. Its methods
        // are all where there is some.
        let dispatch = self.direct_returns && self.spine.0.contains(&home) && (!self.joins.contains(&id) || self.table(id));
        let (mut arm, mut last) = (None, None);
        if dispatch {
            let sized = matches!(self.low.ops[c as usize], LOp::Size);
            // Where the table splits, it goes on on both sides.
            let split = self.splits(c) && self.dispatches(taken);
            let on = !sized && self.dispatches(other);
            let ends = !sized && !on && !self.passes(other);
            let (regions, arms) = &mut self.spine;
            regions.retain(|&region| region != home);
            let mut next = || { *arms += 1; Some(*arms - 1) };
            if !sized && !split { arm = next(); }
            // The last method has no test that branches: whoever asks for none
            // of them reverts there. What follows the last branch is its arm.
            // A way that goes on to the fallback is none.
            if ends { last = next(); }
            if sized || split { regions.push(taken); }
            if on { regions.push(other); }
        }
        // What each side still reads: everything ahead but the other side.
        let (mut in_taken, mut in_other) = (vec![0u32; need.len()], vec![0u32; need.len()]);
        self.reads(taken, &mut in_taken)?;
        self.reads(other, &mut in_other)?;
        for &(choice, x, y) in &chosen {
            for op in self.arm_end(choice, x) {
                op.values().for_each(|v| in_taken[v as usize] += 1);
            }
            for op in self.arm_end(choice, y) {
                op.values().for_each(|v| in_other[v as usize] += 1);
            }
        }
        let mut need_other: Vec<u32> = need.iter().zip(&in_taken).map(|(n, t)| n - t).collect();
        let mut need_taken: Vec<u32> = need.iter().zip(&in_other).map(|(n, o)| n - o).collect();
        // A side that comes to no join reads nothing of what follows one.
        if !self.met.is_empty() {
            if self.ends(other) { need_other = in_other; }
            if self.ends(taken) { need_taken = in_taken.clone(); }
        }
        // The side not taken of the first test leads to the block too,
        // through the second: what the block reads is read ahead of it,
        // until the second test, whose other side reads none of it.
        if second.is_some() {
            need_other = need.clone();
        }
        if let Some(into) = &entered {
            for (left, read) in need_other.iter_mut().zip(&into.reads) {
                *left = left.checked_sub(*read).ok_or("a block two tests lead to reads what the second test's side has read")?;
            }
        }
        // Each choice's value on a side takes the choice's name.
        let ends = |e: &Self, went: bool| chosen.iter().flat_map(|&(choice, x, y)| e.arm_end(choice, if went { x } else { y })).chain(tail.iter().cloned()).collect::<Vec<Op>>();
        let (heavy, light) = (self.weight(other), self.weight(taken));
        // Ordered certificates cut at a common terminal JUMPDEST. Keep
        // both arms before it, with the reader's original polarity.
        let apart = !self.ordered && entered.is_none() && if self.opt.fall_cheap { heavy < light } else { heavy > light };
        // Two opposite choices on values already on the stack are just
        // a conditional exchange. Let the true path keep the incoming
        // layout. The false path executes one SWAP before the join.
        if at.mem.is_empty() && self.opt.cascade && falls && !flip && second.is_none() && join.into.is_none() && join.meet.is_none()
            && inside.is_empty() && tail.is_empty() && chosen.len() == 2 && self.members[&id].len() == 2
            && [taken, other].iter().all(|side| !self.asks.contains_key(side) && self.laid.get(*side).is_none_or(Vec::is_empty))
        {
            if let Some((i, j)) = self.exchange(&chosen, &at.stack, need) {
                let (p, a, b) = chosen[0];
                let q = chosen[1].0;
                let mut stack = at.stack;
                stack[i] = p as u32;
                stack[j] = q as u32;
                join.meet = Some(LiveState { stack, ..at });
                join.after = need.clone();
                join.after[a as usize] = 0;
                join.after[b as usize] = 0;
                join.costs.extend([at.cost + 16, at.cost + 13]);
                self.marks[mark].1 = Mark::Side(3, 0);
                self.trace.last_mut().unwrap().push(Step::Fork { test: c, less: (3, 0), taken: vec![], other: vec![] });
                self.code.push(0x8f + i.abs_diff(j) as u8);
                // Both labels name the JUMPDEST placed by steps_of.
                self.fixups.last_mut().unwrap().1 = join.label;
                self.plan.extend([PlanLine::Else, PlanLine::empty(1), PlanLine::Then, PlanLine::empty(0),
                    PlanLine::Raw(format!("JOIN {} {}", self.position[p], self.position[q]))]);
                return Ok(());
            }
        }
        let mut entry = at.cost + 14 - flip as u32;
        let waits = second.map(|inner| join.into.replace(Into { inner, reads: in_taken.clone(), came: None }));

        // PUSH2 and JUMPI; on the side taken, the JUMPDEST it starts at.
        self.plan.push(PlanLine::Else);
        let (marks_other, apart_other) = (self.marks.len(), self.apart.len());
        self.trace.push(Vec::new());
        if flip {
            self.set_apart();
            self.place(to_taken);
        }
        at.debug_assert_invariants();
        let mut start = LiveState { cost: at.cost + 13 + flip as u32, ..at.clone() };
        start.path.push((c, false));
        if let Some((head, follows_taken)) = left_by {
            let label = if follows_taken { to_taken } else { self.label() };
            self.exit(head, label, &at)?;
            if !follows_taken && !flip && !xor {
                self.repeat_test(c, to_taken, Some((head, label)), &at);
            }
            if !follows_taken {
                self.place(label);
                start.cost += 1;
            }
        } else if self.ordered && !flip && !xor {
            if let Some(exit) = self.repeat_test(c, to_taken, None, &at) {
                self.place(exit);
                start.cost += 1;
            }
        }
        let (start_at, turned, opt) = (self.code.len(), self.whole.turns.len(), (self.opt, self.sweeps));
        let active = self.heat.active;
        if last.is_some() {
            super::IN_ARM.set(last);
            self.heat.active = self.selector(c, Some(other));
        }
        let clock = last.and_then(|_| repeats::clock());
        if let Some(k) = last { start = self.own_form(k, start, &need_other)?; }
        self.method_side(last, other, start, &mut need_other, ends(self, false), join, apart && falls)?;
        (self.opt, self.sweeps) = opt;
        self.heat.active = active;
        if last.is_some() { super::IN_ARM.set(None); }
        if let Some(k) = last {
            // It has no JUMPDEST. The code before it is not moved any more.
            let entry = self.label();
            self.labels[entry] = self.base + start_at;
            let selector = self.selector(c, Some(other));
            repeats::arm(selector, self.opt.arm_forms.get(k).copied().unwrap_or(0), clock);
            self.method(k, selector, entry, start_at, turned, from, &join.costs);
        }
        if flip { self.rejoin(); }
        let mut steps_other = self.trace.pop().expect("the side's steps");
        let between = join.costs.len();
        // The emitted side, including all stack cleanup, must be just
        // PUSH2 join, JUMP. Replace the entire suffix before placing the
        // active arm. Source order stays unchanged in the plan and trace.
        let direct = saved.filter(|&(_, fixes, _, _)| !apart && self.plan.len() == fork + 3
            && self.fixups.len() == fixes + 2 && self.fixups[fixes + 1].1 == join.label
            && self.code[self.marks[mark].0 + 1..] == [0x61, 0, 0, 0x56]);
        let direct = if let Some((start, fixes, steps, mut wit)) = direct {
            wit.pop();
            self.wit = wit;
            self.steps = steps;
            self.plan.truncate(fork);
            self.code.truncate(start);
            self.fixups.truncate(fixes);
            self.push_label(join.label);
            self.cut(&format!("FORK {}", self.position[c as usize]));
            self.marks[mark].0 = self.code.len();
            self.code.push(0x57);
            self.plan.extend([PlanLine::Else, PlanLine::empty(0)]);
            join.costs[from] -= 14;
            entry -= 4;
            true
        } else { false };
        // What the second test left for this one, where it came.
        let came = match waits {
            Some(before) => {
                let mine = std::mem::replace(&mut join.into, before).expect("what the first test said");
                Some(mine.came.ok_or("the second of two tests that lead to one block is not the last of the first's side")?)
            }
            None => None,
        };

        self.plan.push(PlanLine::Then);
        let (marks_taken, apart_taken) = (self.marks.len(), self.apart.len());
        if entered.is_some() {
            // The side taken of the second test goes on into the first
            // test's block: the first lays it out, just before the
            // block, and its segment's line is written then.
            self.plan.extend([PlanLine::empty(0), PlanLine::Into]);
            let came = Came { mark, test: c, label: to_taken, state: LiveState { cost: at.cost + 14, ..at }, line: self.plan.len() - 2, costs: (from, between), steps: steps_other, marks: (marks_other, marks_taken), apart: (apart_other, apart_taken) };
            join.into.as_mut().expect("what the first test said").came = Some(came);
        } else {
            if apart {
                self.set_apart();
            }
            // Where the second test's taken side starts: what its own
            // side left on the stack is dropped, to the stack this test
            // left and what is read ahead of its block, and the code
            // falls into the block, whose start the plan marks. Both
            // tests come to the block with the same stack, value for
            // value.
            // Where this test left a value the block does not read and
            // the second test's side has read for the last time, the
            // block starts without it: this test's way drops it first
            // and jumps over the second's start.
            let (mut enters, mut entry, mut layout) = (0, entry, at.stack.clone());
            if let Some(came) = &came {
                let whole = self.dropping_first(&came.state.stack, &need_taken, &|stack: &[u32]| stack == &at.stack[..], Some(&at.stack)).is_some();
                let mut block = None;
                if !whole {
                    layout.retain(|&v| need_taken[v as usize] > 0);
                    self.place(to_taken);
                    let there = self.settle(LiveState { cost: entry, ..at.clone() }, &need_taken, |stack| stack == &layout[..], Some(&layout))?;
                    let label = self.label();
                    self.push_label(label);
                    self.code.push(0x56);
                    self.steps += 1;
                    self.cut("SEG");
                    (entry, block) = (there.cost + 12, Some(label));
                }
                self.place(came.label);
                let there = self.settle(came.state.clone(), &need_taken, |stack| stack == &layout[..], Some(&layout))?;
                self.plan[came.line] = PlanLine::empty(self.steps);
                self.steps = 0;
                enters = there.cost + 1;
                self.place(block.unwrap_or(to_taken));
                self.plan.push(PlanLine::Raw("BLOCK".into()));
            } else if !flip && !direct {
                self.place(to_taken);
            }
            self.trace.push(Vec::new());
            let mut start = LiveState { stack: layout, cost: entry, ..at };
            // A block two tests lead to is laid out with neither known.
            if second.is_none() {
                start.path.push((c, true));
            }
            // An arm of the dispatch may have a schedule of its own.
            let opt = (self.opt, self.sweeps);
            if arm.is_some() {
                super::IN_ARM.set(arm);
                self.heat.active = self.selector(c, None);
            }
            let clock = arm.and_then(|_| repeats::clock());
            if let Some(k) = arm { start = self.own_form(k, start, &need_taken)?; }
            let (start_at, turned) = (self.code.len(), self.whole.turns.len());
            self.method_side(arm, taken, start, &mut need_taken, ends(self, true), join, !apart && falls)?;
            (self.opt, self.sweeps) = opt;
            self.heat.active = active;
            if arm.is_some() { super::IN_ARM.set(None); }
            if self.direct_returns { self.share_revert(to_taken); }
            if let Some(k) = arm {
                let selector = self.selector(c, None);
                repeats::arm(selector, self.opt.arm_forms.get(k).copied().unwrap_or(0), clock);
                self.method(k, selector, to_taken, start_at, turned, between, &join.costs);
            }
            let mut steps_taken = self.trace.pop().expect("the side's steps");
            // What each side costs at most, to where the sides meet: a call
            // that goes the cheaper way costs that much less than the model's.
            let most = |costs: &[u32]| costs.iter().copied().max().expect("a side has a way through");
            let through: Vec<u32> = join.costs[between..].to_vec();
            let (mut not_taken, is_taken) = (most(&join.costs[from..between]), most(&through));
            if let Some(mut came) = came {
                // The ways through the block from the second test: each
                // dearer than from the first by what lies between the
                // two. The second test is a branch whose taken side is
                // the block, with the block's steps as they are met on
                // that way.
                let more = enters.checked_sub(entry).ok_or("the second of two tests that lead to one block comes before the first")?;
                let through: Vec<u32> = through.iter().map(|cost| cost + more).collect();
                let (not_second, is_second) = (most(&join.costs[came.costs.0..came.costs.1]), most(&through));
                let top = not_second.max(is_second);
                let less = (top - is_second, top - not_second);
                self.marks[came.mark].1 = Mark::Side(less.0, less.1);
                self.dearer(came.marks.0..came.marks.1, came.apart.0..came.apart.1, less.1, &mut came.steps);
                let mut block = steps_taken.clone();
                raise(&mut block, more + less.0);
                steps_other.push(Step::Fork { test: came.test, less, taken: block, other: came.steps });
                not_taken = not_taken.max(is_second);
                join.costs.extend(through);
            }
            let top = not_taken.max(is_taken);
            let less = (top - is_taken, top - not_taken);
            self.marks[mark].1 = if flip || direct { Mark::Side(less.1, less.0) } else { Mark::Side(less.0, less.1) };
            // A requirement tested inside a side: the gas up to it is the
            // side's own, and a run is held to the costlier way's price,
            // which is that and what a call saves by taking the side.
            self.dearer(marks_other..marks_taken, apart_other..apart_taken, less.1, &mut steps_other);
            self.dearer(marks_taken..self.marks.len(), apart_taken..self.apart.len(), less.0, &mut steps_taken);
            if apart {
                self.rejoin();
            }
            self.trace.last_mut().expect("a list of steps").push(Step::Fork { test: c, less, taken: steps_taken, other: steps_other });
        }

        if self.direct_returns { return Ok(()); }
        // The choices the join gives a value, and after them the
        // requirements the sides tested.
        let nodes = |ids: &mut dyn Iterator<Item = usize>| ids.map(|id| self.position[id].to_string()).collect::<Vec<_>>().join(" ");
        let asked = if inside.is_empty() { String::new() } else { format!(" ; {}", nodes(&mut inside.iter().map(|&asked| self.required[asked].0))) };
        // A choice both of whose sides are one value: the sides hold its
        // slot alike, so the plan says which slot is the choice's, from
        // the top.
        let meet = join.meet.as_ref().map(|state| state.stack.as_slice()).unwrap_or(&[]);
        let alike: Vec<String> = chosen
            .iter()
            // Separate literal nodes can encode the same value (especially
            // empty tail fields). Name every live descriptor choice so that
            // even indistinguishable pairs have unambiguous witnesses.
            .filter(|choice| self.opt.dynamic_return || choice.1 == choice.2)
            .filter_map(|choice| {
                // A nested fork can fall straight into an enclosing join.
                // Follow the arm renames to the name in that final layout.
                let mut name = choice.0 as u32;
                for op in tail {
                    if op.req == [name] && op.tail.is_empty() {
                        if let Some(result) = op.result { name = result; }
                    }
                }
                meet.iter().rev().position(|&v| v == name).map(|slot| format!("{} {slot}", self.position[choice.0]))
            })
            .collect();
        let alike = if alike.is_empty() { String::new() } else { format!(" @ {}", alike.join(" ")) };
        self.plan.push(PlanLine::Raw(format!("JOIN {}{asked}{alike}", nodes(&mut chosen.iter().map(|choice| choice.0)))));
        Ok(())
    }


/// The requirements tested in the code of `marks` and in the pieces
    /// `apart` laid apart, with `steps` the same as they nest: the gas up
    /// to each is `by` more.
    pub(super) fn dearer(&mut self, marks: std::ops::Range<usize>, apart: std::ops::Range<usize>, by: u32, steps: &mut [Step]) {
        let add = |mark: &mut (usize, Mark)| {
            if let Mark::Revert(upto, _) | Mark::Fail(upto, _) = &mut mark.1 {
                *upto += by as i64;
            }
        };
        self.marks[marks].iter_mut().for_each(add);
        self.apart[apart].iter_mut().flat_map(|apart| apart.marks.iter_mut()).for_each(add);
        raise(steps, by);
    }

    /// A chain of tests of one node, after the operations `pending`: the
    /// node, on top, picks a byte of a table, a literal of 32 bytes, and a
    /// JUMP goes to the place that byte gives. BYTE leaves 0 for a node of
    /// 32 or more, so nothing is asked of the node: 0 is the side taken
    /// where no test holds, the byte of every number not tested, and the
    /// other sides are counted from it. The sides follow, each a block
    /// that starts at a JUMPDEST and ends where `join` says, the costlier
    /// last (`fork`). Where that is the side of no test the others lie
    /// before it and the byte is subtracted from its place; else it comes
    /// first and the byte is added.
    ///
    /// A side that lays out nothing, the stack at the jump being the
    /// layout the sides meet in, has no block: its byte leads to the
    /// place they meet, which lies past every side. So the bytes are then
    /// added to a place before the sides. Where the node is known to be
    /// at most a number below 32 (`mask_of`) that place is the JUMP's own
    /// and every value up to the number has its byte, the side of no test
    /// like any other; a value past the number would find 0 and jump to
    /// the JUMP, which is no JUMPDEST. Where the node may be any word the
    /// byte 0 must stay the side of no test, so that side has to lie first
    /// and have a block.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn switch(&mut self, switch: Switch, pending: Vec<Op>, at: LiveState, need: &mut Vec<u32>, tail: &[Op], join: &mut Join, falls: bool) -> Result<(), LayoutError> {
        let depth = switch.links.len();
        if depth == 0 { return Err("empty switch".into()); }
        // Each side: its region, what gives its value the names of the
        // branches it lies in, and how deep in the chain it is.
        let link = |e: &Self, t: usize| e.arm_end(switch.links[t].0, switch.links[t + 1].0 as u32);
        let mut sides: Vec<(usize, Vec<Op>, usize)> = Vec::new();
        for (i, &(ite, _, taken)) in switch.links.iter().enumerate() {
            let LOp::Ite(_, x, _) = self.low.ops[ite] else { return Err(format!("operation {ite} is no branch").into()) };
            sides.push((taken, self.arm_end(ite, x), i));
        }
        let LOp::Ite(_, _, y) = self.low.ops[switch.links[depth - 1].0] else { return Err("the chain ends in no branch".into()) };
        sides.push((switch.default, self.arm_end(switch.links[depth - 1].0, y), depth - 1));
        // The costlier side last, where it falls into the place they meet.
        let weights: Vec<u32> = sides.iter().map(|side| self.weight(side.0)).collect();
        let cheap = self.opt.fall_cheap;
        let last = (0..sides.len()).max_by_key(|&j| (if cheap { u32::MAX - weights[j] } else { weights[j] }, j)).expect("a chain has sides");
        let reverse = self.opt.cascade && falls && last == 0 && switch.ordered(self.low)
            && weights.windows(2).all(|pair| pair[0] >= pair[1]);
        let first = if last == depth { None } else { Some(depth) };
        let order: Vec<usize> = if reverse { (0..=depth).rev().collect() } else {
            first.into_iter().chain((0..sides.len()).filter(|&j| j != last && Some(j) != first)).chain([last]).collect()
        };

        let fold = if first.is_some() { 0x01 } else { 0x03 };
        let first_site = self.relocs.len();
        let options = if self.in_body { self.body_opt } else { *self.opt };
        let opt = &options;
        // The switch consumes an implicit destination above the
        // visible stack. Its jump sequence must not leave any spills.
        let resident = Options { places: 0, ..*opt };
        let cheapest = |ops: &[Op], need: &mut Vec<u32>| -> Result<State, LayoutError> {
            let start = || vec![State { stack: at.stack.clone(), cost: 0, code: None, mem: vec![], top: 0, below: 0 }];
            let mut left = need.clone();
            let beam = match schedule_segment(ops, start(), &mut left, self.p, &resident, false) {
                Ok(beam) => { *need = left; beam }
                Err(LayoutError::StackDepth(_)) if opt.places > 0 => {
                    // Keep the computed destination on top. Restore every
                    // other live value before entering any of the arms.
                    let mut beam = schedule_segment(ops, start(), need, self.p, opt, false)?;
                    for state in &mut beam {
                        let mut stack = std::mem::take(&mut state.stack);
                        let mut bytes = Vec::new();
                        finish_spills(state, &mut stack, &mut bytes, 1, opt.kept_from, opt.kept_from, self.p)?;
                        state.stack = stack;
                        state.code = Some(Rc::new(Chunk { restored: 0, moves: bytes.len(), bytes, wit: None, call: None, prev: state.code.take() }));
                    }
                    beam
                }
                Err(e) => return Err(e),
            };
            beam.into_iter().min_by_key(|s| s.cost).ok_or_else(|| LayoutError::StackDepth("empty switch schedule".into()))
        };
        let scaled = if !opt.cascade || opt.table_only {
            Err("table-only")
        } else if !falls || (first.is_some() && !reverse) {
            Err("arm-order")
        } else {
            switch.scaled(self.low, &self.shifts, &pending, need)
        };
        let mut reason = scaled.as_ref().err().copied().unwrap_or("schedule");
        let mut found = scaled.ok().and_then(|(ops, mut left)| cheapest(&ops, &mut left).ok().map(|s| (s,left)));
        let stride = found.is_some();
        let orders = if stride { Vec::new() } else { switch.table_orders(&pending, need, opt.cascade)? };
        let price = |s: &State| {
            let visits = self.heat.at(switch.links[0].0);
            let gas = u128::from(s.cost) * u128::from(visits);
            let objective = if opt.small { Objective::size(opt) } else { Objective::gas(opt) };
            self.heat.price(&objective, s.byte_len(), gas)
        };
        let mut failed = None;
        for (i, order) in orders.iter().enumerate() {
            let mut left = need.clone();
            left[switch.table as usize] += (i > 0) as u32;
            match cheapest(order, &mut left) {
                Ok(state) if found.as_ref().is_none_or(|(best, _)| state.cost <= best.cost && price(&state) < price(best)) => found = Some((state, left)),
                Ok(_) => {}
                Err(why) => failed = failed.or(Some(why)),
            }
        }
        let Some((best, left)) = found else { return Err(failed.expect("an order was tried")) };
        *need = left;
        self.mem_top = self.mem_top.max(best.top);
        let saved = self.append(&best);
        let mut at = LiveState { stack: best.stack.clone(), cost: at.cost + best.cost - saved + 6, ..at };
        let table_at = if stride { 0 } else {
            self.relocs[first_site..].iter().find(|site| site.kind == RelocKind::SwitchTable)
                .ok_or("missing switch relocation")?.at + 1
        };
        let base_at = self.code.len() + 1;
        self.code.extend([0x61, 0, 0, fold]);
        self.steps += 2;
        if opt.cascade {
            let value = if reverse { y } else {
                let LOp::Ite(_, value, _) = self.low.ops[switch.links[0].0] else { unreachable!() };
                value
            };
            // A cloned chain can start with a hash even in its shortest
            // case. Put the common input on top before dispatch so that
            // every arm ends in the very same sequence of instructions.
            let value = match self.low.ops[value as usize] {
                LOp::HashOf(parts) => parts.words().last().copied().unwrap_or(value),
                _ => value,
            };
            let len = at.stack.len();
            if let Some(k) = at.stack.iter().position(|&v| v == value) {
                if k + 1 < len && len - k <= 16 {
                    self.code.extend([0x90, 0x8f + (len - k) as u8, 0x90]);
                    self.steps += 3;
                    at.cost += 9;
                    at.stack.swap(k, len - 1);
                }
            }
        }
        self.cut(&format!("WAYS {} {}", self.position[switch.sel as usize], self.position[switch.links[0].0]));
        let jump_at = self.code.len();
        self.code.push(0x56);
        let bound = mask_of(self.low, switch.sel);
        let (mut labels, mut direct) = (vec![0usize; sides.len()], vec![false; sides.len()]);
        let leads = first.is_some();

        // What each side alone reads.
        let own: Vec<Vec<u32>> = sides
            .iter()
            .map(|(region, value, _)| {
                let mut reads = vec![0u32; need.len()];
                self.reads(*region, &mut reads)?;
                value.iter().flat_map(|op| op.values()).for_each(|v| reads[v as usize] += 1);
                Ok(reads)
            })
            .collect::<Result<_, LayoutError>>()?;
        let mut targets = vec![0usize; sides.len()];
        // What each side costs at most, to where the sides meet.
        let mut most = vec![0u32; sides.len()];
        let (fix, plan, placed, costs) = (self.fixups.len(), self.plan.len(), self.placed.len(), join.costs.len());
        let metadata = |e: &Self| (e.marks.len(), e.calls.len(), e.ways.len(), e.loops_at.len(), e.apart.len(), e.relocs.len());
        let before = metadata(self);
        for (nth, &j) in order.iter().enumerate() {
            let from = join.costs.len();
            self.plan.push(PlanLine::Case(j));
            let label = self.label();
            labels[j] = label;
            targets[j] = self.code.len();
            let (plan_from, fixups_from) = (self.plan.len(), self.fixups.len());
            self.place(label);
            // Not what the other sides read, nor the names of the branches
            // deeper in the chain than this side.
            let mut need_side = need.clone();
            for (_, reads) in own.iter().enumerate().filter(|(other, _)| *other != j) {
                need_side.iter_mut().zip(reads).for_each(|(n, r)| *n -= r);
            }
            for t in sides[j].2..depth - 1 {
                link(self, t).iter().flat_map(|op| op.values()).for_each(|v| need_side[v as usize] -= 1);
            }
            // What lay between the tests this side is past it computes first, and not the rest.
            let mut first: Vec<Op> = Vec::new();
            for &id in &self.order {
                let Some(&(_, test)) = switch.before.iter().find(|(op, _)| *op == id) else { continue };
                match test < j {
                    true => first.extend(self.ops[id].iter().cloned()),
                    false => self.ops[id].iter().flat_map(|op| op.values()).for_each(|v| need_side[v as usize] -= 1),
                }
            }
            let ends: Vec<Op> = sides[j].1.iter().cloned().chain((0..sides[j].2).rev().flat_map(|t| link(self, t))).chain(tail.iter().cloned()).collect();
            // The JUMP, and the JUMPDEST the side starts at.
            let start = LiveState { cost: at.cost + 9, ..at.clone() };
            self.side(sides[j].0, start, &mut need_side, first, ends, join, falls && nth + 1 == order.len())?;
            // A block that is its JUMPDEST and the jump to where the sides
            // meet is left out: the table leads there.
            let block = &self.code[targets[j]..];
            let nothing = block.len() == 5 && block[0] == 0x5b && block[1] == 0x61 && block[4] == 0x56;
            let only = self.plan.len() == plan_from + 1 && self.fixups.len() == fixups_from + 1;
            if nothing && only && !self.opt.cascade && (bound.is_some() || (leads && j != depth)) {
                self.code.truncate(targets[j]);
                self.plan.truncate(plan_from);
                self.fixups.truncate(fixups_from);
                self.placed.pop();
                *join.costs.last_mut().expect("the side's gas") -= 12;
                direct[j] = true;
            }
            most[j] = join.costs[from..].iter().copied().max().expect("a side has a way through");
        }
        // An unrestricted BYTE table has a zero displacement for its
        // default. Put that (longest) case first and fall through shorter
        // suffixes. Every path still starts at its own JUMPDEST.
        let mut folded = false;
        let staged: Vec<_> = order.iter().map(|&j| targets[j]).collect();
        if self.opt.cascade && falls && (first.is_none() || reverse) && !direct.contains(&true)
            && self.placed.len() == placed + sides.len() && join.costs.len() == costs + sides.len()
            && metadata(self) == before
        {
            if let Some(mut arms) = cascade_arms(&self.code, &staged, &self.fixups[fix..], join.label, &mut self.plan[plan..]) {
                if stride {
                    for step in &mut arms[1..] {
                        let Some(padded) = peephole::pad_step(step, dispatch::STRIDE - 1) else {
                            switch.diagnostic("table", "stride-width");
                            return Err("stride width".into());
                        };
                        *step = padded;
                    }
                }
                self.fixups.truncate(fix);
                self.code.truncate(staged[0]);
                self.placed.truncate(placed);
                let shared = arms[0].is_empty();
                for (rank, &j) in order.iter().enumerate().rev() {
                    targets[j] = self.code.len();
                    self.labels[labels[j]] = self.base + targets[j];
                    self.placed.push((labels[j], targets[j]));
                    if shared {
                        let PlanLine::Seg { steps, .. } = &mut self.plan[plan + 2*rank + 1] else { return Err("missing case segment".into()) };
                        *steps = steps.checked_sub(1).ok_or("empty shared segment")?;
                    }
                    if !shared || rank > 0 { self.code.push(0x5b); }
                    self.code.extend(&arms[rank]);
                    most[j] = most[j] + rank as u32 - if rank < depth { 11 } else { 0 } - shared as u32;
                    join.costs[costs + rank] = most[j];
                }
                self.code[base_at + 2] = if stride != reverse { 0x03 } else { 0x01 };
                folded = true;
            }
        }
        if !folded { reason = "incompatible-arms"; }
        if opt.cascade {
            let mode = if !folded { "table" } else if !stride { "cascade" } else if reverse { "stride-add" } else { "stride-sub" };
            switch.diagnostic(mode, if stride && folded { "full-domain" } else { reason });
        }
        if stride && !folded { return Err("incompatible stride arms".into()); }
        let top = most.iter().copied().max().expect("a chain has sides");
        let ways = (0..sides.len()).map(|j| (if direct[j] { join.label } else { labels[j] }, top - most[j])).collect();
        self.marks.push((jump_at, Mark::Ways(ways)));
        self.trace.last_mut().expect("a list of steps").push(Step::Ways);
        if direct.iter().any(|&d| d) {
            let to = |j: usize| if direct[j] { join.label } else { labels[j] };
            let side_of = |value: usize| switch.links.iter().position(|link| link.1 == value).unwrap_or(depth);
            let base = match bound {
                Some(mask) => {
                    let base = self.label();
                    self.labels[base] = self.base + jump_at;
                    self.placed.push((base, jump_at));
                    self.code[base_at + 2] = 0x01;
                    self.ways.extend((0..=mask).map(|value| (table_at + value, base, to(side_of(value)))));
                    base
                }
                None => {
                    self.ways.extend(switch.links.iter().map(|link| (table_at + link.1, labels[depth], to(side_of(link.1)))));
                    labels[depth]
                }
            };
            self.fixups.push((base_at, base));
            self.plan.push(PlanLine::Raw(format!("JOIN {}", self.position[switch.links[0].0])));
            return Ok(());
        }
        if stride {
            self.fixups.push((base_at, labels[0]));
            self.plan.push(PlanLine::Raw(format!("JOIN {}", self.position[switch.links[0].0])));
            return Ok(());
        }
        self.fixups.push((base_at, labels[depth]));
        for &(_, value, _) in &switch.links {
            let side = switch.links.iter().position(|link| link.1 == value).expect("a test of the chain");
            let apart = if (folded && !reverse) || (!folded && first.is_some()) { targets[side].checked_sub(targets[depth]) } else { targets[depth].checked_sub(targets[side]) };
            let Some(Ok(offset)) = apart.map(u8::try_from) else {
                return Err("the sides of a chain of tests lie too far apart for a table of bytes".into());
            };
            self.code[table_at + value] = offset;
        }
        self.plan.push(PlanLine::Raw(format!("JOIN {}", self.position[switch.links[0].0])));
        Ok(())
    }

    /// One side of a branch: the operations of `region`, then `tail`, then
    /// the swaps and pops to the layout the sides meet in, and a jump
    /// there unless the code falls into it. The first side laid out fixes
    /// the layout: one copy of each value still read, nothing else. A
    /// side that ends in a branch whose value is its own does not come back
    /// from it: that branch's sides go where this one would.
    pub(super) fn side(&mut self, region: usize, at: LiveState, need: &mut Vec<u32>, first: Vec<Op>, tail: Vec<Op>, join: &mut Join, falls: bool) -> Result<(), LayoutError> {
        let last = self.laid.get(region).and_then(|laid| laid.last()).map(|&(_, id)| id);
        let inner = if self.direct_returns {
            last.filter(|id| self.arms.contains_key(id))
        } else { match self.together {
            false => last.filter(|&id| self.arms.contains_key(&id) && tail.first().is_some_and(|op| op.req == [id as u32])),
            // With several choices to a branch: the branch the side's last
            // operation belongs to, where nothing else of the side follows
            // its first choice, no requirement waits for its join, and it
            // is no jump by a table.
            true => self.members.iter().find(|(_, group)| last.is_some_and(|last| group.contains(&last))).map(|(&leader, _)| leader).filter(|leader| {
                let place = |id: usize| self.order.iter().position(|&at| at == id).expect("an operation of the order");
                let alone = self.order[place(*leader) + 1..].iter().all(|id| self.region[*id] != region || self.members[leader].contains(id));
                let waits = self.asks.get(&region).is_some_and(|asks| asks.iter().any(|ask| matches!(ask.2, Ask::Here(Some(after)) if after >= place(*leader))));
                alone && !waits && !self.switches.contains_key(leader)
            }),
        }};
        let (at, mut pending) = self.steps_of(region, at, need, inner, first)?;
        self.stray(&mut join.costs);
        if let Some(id) = inner {
            return self.fork(id, pending, at, need, &tail, join, falls);
        }
        if self.asks.get(&region).is_some_and(|asks| self.asked.get(&region).copied().unwrap_or(0) < asks.len()) {
            return Err("a side of a branch ends before a requirement it is to test".into());
        }
        pending.extend(tail);
        let at = self.run(&pending, at, need)?;
        if self.direct_returns {
            let last = last.ok_or("missing terminal operation")?;
            if matches!(self.low.ops[last], LOp::Effect(crate::graph::Effect::Next(_), ..)) {
                let cost = self.turn_back(last, at, need)?;
                join.costs.push(cost);
                return Ok(());
            }
            if matches!(self.low.ops[last], LOp::Effect(crate::graph::Effect::Quit(_), ..)) {
                let cost = self.turn_out(last, at, need)?;
                join.costs.push(cost);
                return Ok(());
            }
            if let LOp::Effect(crate::graph::Effect::Pass(to), ..) = self.low.ops[last] {
                return self.pass(to, at, need, join, falls);
            }
            if let LOp::Effect(crate::graph::Effect::Back, xs, _) = self.low.ops[last] {
                // The exit of the last loop goes straight back to the caller.
                // A jump to a common epilogue would be another exit of the block.
                // A buffer region keeps the PC below the scheduled stack.
                let mut results = xs.words();
                results.reverse();
                results.extend(self.return_slot);
                let end = results.as_slice();
                let at = self.settle(at, need, |stack| stack == end, Some(end))?;
                self.cut("RET");
                self.code.push(0x56);
                join.costs.push(at.cost + 8);
                return Ok(());
            }
            let cost = self.return_tail(last).ok_or_else(|| format!("expected a terminal return in region {region}, last operation {last} is {:?}", self.low.ops[last]))?;
            use crate::graph::{Effect::*, Taker};
            if matches!(self.low.ops[last], LOp::Effect(Revert | Bubble | Built(Taker::Revert, _) | Over(Taker::Revert), ..)) {
                self.whole.reverts.push(join.costs.len());
            }
            join.costs.push(at.cost + cost as u32);
            return Ok(());
        }
        self.meet(at, need, join, falls)
    }

    /// From the end of a side to the layout the sides meet in, and there.
    pub(super) fn meet(&mut self, at: LiveState, need: &mut [u32], join: &mut Join, falls: bool) -> Result<(), LayoutError> {
        let at = match &mut join.meet {
            None => {
                let after = need.to_vec();
                let clean = |stack: &[u32]| stack.iter().all(|&v| after[v as usize] > 0 && stack.iter().filter(|&&s| s == v).count() == 1);
                let at = self.settle(at, &after, clean, None)?;
                (join.meet, join.after) = (Some(at.clone()), after);
                at
            }
            Some(meet) => {
                if *need != join.after {
                    return Err(LayoutError::JoinDivergence("the sides of a branch leave different reads ahead".into()));
                }
                let at = self.settle(at, need, |stack| stack == meet.stack, Some(&meet.stack))?;
                // Keep only facts established on every incoming path.
                meet.mem.retain(|pair| at.mem.contains(pair));
                meet.parked.retain(|v, slot| at.parked.get(v) == Some(slot));
                meet.known.retain(|v, sign| at.known.get(v) == Some(sign));
                let common = meet.path.iter().zip(&at.path).take_while(|(a, b)| a == b).count();
                meet.path.truncate(common);
                at
            }
        };
        at.debug_assert_invariants();
        let mut cost = at.cost;
        if !falls {
            self.push_label(join.label);
            self.code.push(0x56);
            self.steps += 1;
            cost += 11;
        }
        self.cut("SEG");
        join.costs.push(cost);
        Ok(())
    }
}
