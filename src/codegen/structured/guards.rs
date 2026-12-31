use super::*;

/// REVERT with constant data. It goes to memory from 0, a word at a time:
/// each word's bytes up to its last that is not zero, pushed as a number and
/// shifted to the top. Then the length and the offset.
pub(super) fn revert_with(code: &mut Vec<u8>, data: &[u8]) {
    for (i, word) in data.chunks(32).enumerate() {
        let kept = word.iter().rposition(|&byte| byte != 0).map_or(0, |last| last + 1);
        code.extend(push_bytes(U256::from_be_slice(&word[..kept])));
        if kept > 0 && kept < 32 {
            code.extend([0x60, 8 * (32 - kept) as u8, 0x1b]);
        }
        code.extend(push_bytes(U256::from(MemoryMap::words(i))));
        code.push(0x52);
    }
    code.extend(push_bytes(U256::from(data.len())));
    code.extend([0x5f, 0xfd]);
}

impl<'a> Emitter<'a> {
    /// Reads of each value by `region` and the arms inside it.
    pub(super) fn reads(&self, region: usize, into: &mut Vec<u32>) -> Result<(), LayoutError> {
        // Each requirement tested here reads its value.
        for ask in self.asks.get(&region).into_iter().flatten().filter(|ask| matches!(ask.2, Ask::Here(_))) {
            into[ask.1 as usize] += 1;
            for &arg in &self.low.requires[ask.0].2 {
                if !self.number(arg) { into[arg as usize] += 1; }
            }
        }
        for &id in self.within(region) {
            self.kept(id).into_iter().for_each(|v| into[v as usize] += 1);
            for op in &self.ops[id] {
                for v in op.values() {
                    into[v as usize] += 1;
                }
            }
            if let Some(&l) = self.first.get(&id) {
                self.enter(l, &self.shapes[l]).values().for_each(|v| into[v as usize] += 1);
                self.stored_before(l).iter().flat_map(|op| op.values()).for_each(|v| into[v as usize] += 1);
            }
            // A branch, at the first of its choices.
            if let (LOp::Ite(c, ..), Some(&(taken, other))) = (self.low.ops[id], self.arms.get(&id)) {
                self.reads(taken, into)?;
                self.reads(other, into)?;
                // A chain's first branch reads the node, and the others nothing.
                match self.switches.get(&id) {
                    Some(switch) => into[switch.sel as usize] += 1,
                    None if self.chained.contains(&id) => {}
                    None => into[c as usize] += 1,
                }
                for (choice, x, y) in self.chosen(id)? {
                    for op in self.arm_end(choice, x).iter().chain(&self.arm_end(choice, y)) {
                        for v in op.values() {
                            into[v as usize] += 1;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Bring the condition of a branch to the top and take it off.
    pub(super) fn branch_ops(&self, c: u32, need: &mut [u32]) -> Vec<Op> {
        let mut ops = self.arm_end(c as usize, c);
        if ops[0].req == [IMM] { need[c as usize] -= 1; }
        ops[0].result = None;
        // A final eviction while arranging JUMPI is still inside the
        // buffer, even when the predicate itself was computed earlier.
        if let Some(b) = self.buffers.get(&self.here).filter(|b| self.here < b.end) {
            let mut traits = LOp::Turns.traits();
            traits.buffer = Some(crate::lower::Beneath {
                start: b.start as u32, places: b.places, filled: self.here >= b.first,
            });
            ops[0].traits = Some(traits);
        }
        ops
    }

    /// Peel a single-use predicate at the end of this basic block.
    /// Its operand is still needed once, now by the jump itself.
    pub(super) fn predicate(&self, pending: &mut Vec<Op>, need: &mut [u32], c: u32, invert: bool, exiting: bool) -> (u32, bool, bool) {
        if (!self.opt.reduce && !exiting) || need[c as usize] != 1 { return (c,false,false); }
        let unary = |v: u32, op: &Op| match self.low.ops[v as usize] {
            LOp::IsZero(x) if op.req == [x] => Some(x),
            LOp::Eq(x,k) if op.req == [x, IMM] && matches!(self.low.ops[k as usize], LOp::Num(n) if n.is_zero()) => Some(x),
            _ => None,
        };
        let Some(last) = pending.last().filter(|o| o.result == Some(c)) else { return (c,false,false) };
        let Some(x) = unary(c,last) else { return (c,false,false) };
        if let [.., prev, _] = pending.as_slice() {
            if prev.result == Some(x) && need[x as usize] == 1 {
                if let Some(y) = unary(x,prev) {
                    pending.truncate(pending.len()-2);
                    need[c as usize] = 0;
                    need[x as usize] = 0;
                    return (y,false,false);
                }
                if !invert && !exiting && matches!(self.low.ops[c as usize], LOp::IsZero(_)) && prev.tail == [0x14] {
                    // Keep the operands in source order for xorJump.
                    pending.pop();
                    let eq = pending.last_mut().unwrap();
                    eq.req.reverse();
                    eq.commutes = false;
                    eq.tail.clear();
                    eq.result = None;
                    eq.wit = None;
                    eq.gas = 0;
                    need[c as usize] = 0;
                    need[x as usize] = 0;
                    return (c,false,true);
                }
            }
        }
        if !invert { return (c,false,false); }
        pending.pop();
        need[c as usize] = 0;
        (x,true,false)
    }

    /// The choices of the branch `id` leads that its join gives a value,
    /// each with the value of its side taken and of its other side.
    pub(super) fn chosen(&self, id: usize) -> Result<Vec<(usize, u32, u32)>, LayoutError> {
        let sides = |choice: usize| match self.low.ops.get(choice) {
            Some(&LOp::Ite(_, x, y)) => Ok((choice, x, y)),
            _ => Err(format!("operation {choice} is no branch").into()),
        };
        self.members.get(&id).ok_or("missing branch group")?.iter().filter(|choice| !self.loose.contains(choice)).map(|&choice| sides(choice)).collect()
    }

    /// Jump on failure. Two combined checks still have separate failure
    /// costs in the comparison with the layout that tested them in order.
    fn reject(&mut self, mut at: LiveState, asked: usize, pair: Option<usize>) -> LiveState {
        let label = self.failure.unwrap_or_else(|| self.label());
        self.failure = Some(label);
        let id = self.position[self.required[asked].0];
        if let Some(next) = pair {
            self.cut(&format!("BOTH {id} {}", self.position[self.required[next].0]));
            self.code.push(0x17);
            at.cost += 3;
        }
        self.push_label(label);
        if pair.is_some() {
            self.steps = 0; // BOTH checks OR, PUSH and JUMPI together.
        } else {
            self.cut(&format!("REQUIRE {id}"));
            self.plan.push(PlanLine::Raw("REVERT 3".into()));
        }
        at.cost += 13;
        self.marks.push((self.code.len(), Mark::Fail(at.cost as i64, 5)));
        self.code.push(0x57);
        for asked in std::iter::once(asked).chain(pair) {
            self.paths.push(at.cost);
            self.trace.last_mut().unwrap().push(Step::Revert { asked, upto: at.cost, tail: 5 });
        }
        at
    }

    /// Combine consecutive empty failures in a short, pure decoder
    /// prefix. Keep the operands in source order for bothZero_sound.
    fn paired_check(&self, done: usize, pending: &[Op], need: &[u32]) -> Option<(usize, u32, u32, u32, usize)> {
        let zero = |i: usize| {
            let &(asked, v, Ask::Here(at)) = self.asks[&0].get(i)? else { return None };
            let (id, data) = &self.required[asked];
            let LOp::IsZero(x) = self.low.ops[*id] else { return None };
            (*id == v as usize && data.is_empty() && need[*id] == 1).then_some((asked, v, x, at))
        };
        let (_, value, a, start) = zero(done)?;
        let (next, z, b, Some(end)) = zero(done + 1)? else { return None };
        let start = start.unwrap_or(0);
        (end > start && end - start <= 4
            && matches!(self.low.ops[a as usize], LOp::Value)
            && matches!(self.low.ops[b as usize], LOp::Lt(..))
            && self.order[start + 1..=end].iter().all(|&i| matches!(self.low.ops[i],
                LOp::Size | LOp::Num(_) | LOp::Lt(..) | LOp::IsZero(_)))
            && pending.iter().any(|op| op.result == Some(value) && op.req == [a]))
            .then_some((next, z, a, b, end))
    }

    /// Test the requirements of `region` that are due: each in its turn,
    /// once its value is there. `upto` is the place in the order of the
    /// operation just done, or none at the region's start.
    pub(super) fn due(&mut self, region: usize, upto: Option<usize>, pending: &mut Vec<Op>, mut at: LiveState, need: &mut Vec<u32>) -> Result<LiveState, LayoutError> {
        loop {
            let done = self.asked.get(&region).copied().unwrap_or(0);
            let Some(&(asked, value, Ask::Here(after))) = self.asks.get(&region).and_then(|asks| asks.get(done)) else { break };
            if after.is_some_and(|after| upto.is_none_or(|upto| upto < after)) {
                break;
            }
            if region == 0 && self.compact {
                if let Some((next, z, a, b, end)) = self.paired_check(done, pending, need) {
                    if upto.is_none_or(|p| p < end) { break; }
                    if pending.last().is_some_and(|op| op.result == Some(z) && op.req == [b]) {
                        pending.retain(|op| op.result != Some(value) && op.result != Some(z));
                        need[value as usize] = 0;
                        need[z as usize] = 0;
                        let mut test = self.branch_ops(a, need);
                        test[0].req.push(b);
                        pending.extend(test);
                        at = self.run_with(&std::mem::take(pending), at, need, false, true)?;
                        self.asked.insert(region, done + 2);
                        at = self.reject(at, asked, Some(next));
                        continue;
                    }
                }
            }
            self.asked.insert(region, done + 1);
            at = self.require(asked, value, pending, at, need, region == 0)?;
        }
        Ok(at)
    }

    /// Test requirement `asked` on `value`, its node or what its node is
    /// on this side of a branch: jump over a REVERT with its data where it
    /// holds.
    pub(super) fn require(&mut self, asked: usize, value: u32, pending: &mut Vec<Op>, at: LiveState, need: &mut Vec<u32>, spine: bool) -> Result<LiveState, LayoutError> {
        let (id, data) = self.required[asked].clone();
        let data = &data[..];
        if self.compact && spine && data.is_empty() && id == value as usize && need[id] == 1 {
            if let LOp::IsZero(x) = self.low.ops[id] {
                if pending.last().is_some_and(|op| op.result == Some(value) && op.req == [x]) {
                    pending.pop();
                    need[id] = 0;
                    pending.extend(self.branch_ops(x, need));
                    let at = self.run_with(&std::mem::take(pending), at, need, false, spine)?;
                    return Ok(self.reject(at, asked, None));
                }
            }
        }
        let (test, _, xor) = self.predicate(pending, need, value, false, self.turn);
        if !xor { pending.extend(self.branch_ops(test, need)); }
        let at = self.run_with(&std::mem::take(pending), at, need, false, spine)?;
        self.guard_exit(id, data, Some(asked), at, need, xor)
    }

    pub(super) fn guard_exit(&mut self, id: usize, data: &[u8], requirement: Option<usize>, mut at: LiveState, need: &mut [u32], xor: bool) -> Result<LiveState, LayoutError> {
        let holds = self.label();
        self.jump_target(holds, xor, &mut at);
        self.cut(&format!("REQUIRE {}", self.position[id]));
        let jumpi = self.code.len();
        self.code.push(0x57);
        // PUSH2 and the JUMPI not taken; what the revert itself costs is the data's.
        self.paths.push(at.cost + 13);
        let before = self.code.len();
        let args = requirement.map_or(&[][..], |i| &self.low.requires[i].2[..]);
        if !args.is_empty() {
            if data.len() != 4 { return Err("custom error needs a four-byte selector".into()); }
            // The failure edge owns its stack. Stage the whole payload before
            // writing slot zero or any ABI word that might alias a live spill.
            let stage = args.iter().any(|&v| !self.number(v) && !at.stack.iter().rev().take(16).any(|&x| x == v));
            if stage {
                let mut wanted = Vec::new();
                let mut imms = Vec::new();
                let mut places = Vec::new();
                let mut scratch = MemoryMap::words(args.len() + 1);
                for &v in args.iter().rev() {
                    let (literal, address) = match self.low.ops[v as usize] {
                        LOp::Num(x) | LOp::Const(x) => (x, None),
                        _ if at.stack.contains(&v) => { wanted.push(v); continue; }
                        _ => {
                            let addr = at.parked.get(&v).copied().or_else(|| at.mem.iter()
                                .find(|&&(id, _)| id == v).map(|&(_, slot)| MemoryMap::slot(self.opt.kept_from, slot as usize)))
                                .ok_or_else(|| LayoutError::StackDepth(format!("missing revert operand {v}")))?;
                            scratch = scratch.max(MemoryMap::slot(addr, 1));
                            (U256::ZERO, Some(addr))
                        }
                    };
                    wanted.push(IMM | imms.len() as u32);
                    imms.push(literal);
                    places.push(address);
                }
                let (_, bytes) = MemoryMap::restack(scratch, &at.stack, &wanted, &imms, &places)
                    .ok_or_else(|| LayoutError::StackDepth("cannot stage revert payload".into()))?;
                self.code.extend(bytes);
            }
            self.code.extend(push_bytes(U256::from_be_slice(data)));
            self.code.extend([0x5f, 0x52]);
            for (i, &arg) in args.iter().enumerate() {
                if !stage {
                    match self.low.ops[arg as usize] {
                        LOp::Num(x) | LOp::Const(x) => self.code.extend(push_bytes(x)),
                        _ => {
                            let depth = at.stack.iter().rev().take(16).position(|&x| x == arg)
                                .ok_or_else(|| LayoutError::StackDepth("missing revert operand".into()))?;
                            self.code.push(0x80 + depth as u8);
                        }
                    }
                }
                if !self.number(arg) {
                    let reads = &mut need[arg as usize];
                    *reads = reads.checked_sub(1).ok_or("untracked revert operand")?;
                }
                self.code.extend(push_bytes(U256::from(32 * (i + 1))));
                self.code.push(0x52);
            }
            at.mem.retain(|&(v, _)| need[v as usize] != 0);
            self.code.extend(push_bytes(U256::from(4 + 32 * args.len())));
            self.code.extend([0x60, 28]);
        } else {
            revert_with(&mut self.code, data);
            self.code.pop();
        }
        self.plan.push(PlanLine::Raw(format!("REVERT {}", instructions(&self.code[before..]))));
        self.code.push(0xfd);
        self.marks.push((jumpi, Mark::Revert(at.cost as i64 + 13, revert_gas(&self.code[before..]))));
        if let Some(asked) = requirement {
            self.trace.last_mut().expect("a list of steps").push(Step::Revert { asked, upto: at.cost + 13, tail: revert_gas(&self.code[before..]) });
        }
        self.place(holds);
        // PUSH2, JUMPI and the JUMPDEST.
        Ok(LiveState { cost: at.cost + 14, ..at })
    }

    /// The arm's value becomes the value of `ite`: no instruction, a new name.
    pub(super) fn arm_end(&self, ite: usize, value: u32) -> Vec<Op> {
        if self.direct_returns && ite != value as usize { return Vec::new(); }
        let (req, imms) = match self.low.ops[value as usize] {
            LOp::Const(c) | LOp::Num(c) if !self.pinned(value) => (vec![IMM], vec![c]),
            _ => (vec![value], vec![]),
        };
        vec![Op { req, imms, commutes: false, result: Some(ite as u32), tail: vec![], gas: 0, wit: None, places: vec![], more: vec![], traits: None, call: None }]
    }

    pub(super) fn pinned(&self, id: u32) -> bool {
        self.pins.contains(&id)
    }
}
