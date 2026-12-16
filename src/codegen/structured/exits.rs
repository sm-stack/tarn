use super::*;

impl<'a> Emitter<'a> {
    pub(super) fn number(&self, v: u32) -> bool {
        matches!(self.low.ops[v as usize], LOp::Const(_) | LOp::Num(_))
    }

    /// An operation that may run only where tests came out so
    /// (`Lowered::held`) is laid out here only if the branches the code
    /// stands inside, and the ways out it has passed, say they did: an
    /// entry read or written with no test of its index is not reached
    /// on a way where nothing shows the index to be an entry's.
    pub(super) fn held_here(&self, id: usize, at: &LiveState) -> Result<(), LayoutError> {
        let Some(tests) = self.low.held.get(&(id as u32)) else { return Ok(()) };
        let mut known: HashMap<u32, bool> = HashMap::new();
        let mut todo: Vec<(u32, bool)> = at.known.iter().map(|(&c, &nz)| (c, nz)).chain(at.path.iter().copied()).collect();
        // What a test says of its parts.
        while let Some((c, nz)) = todo.pop() {
            if known.insert(c, nz).is_some() {
                continue;
            }
            match self.low.ops[c as usize] {
                LOp::IsZero(x) => todo.push((x, !nz)),
                LOp::Or(a, b) if !nz => todo.extend([(a, false), (b, false)]),
                LOp::And(a, b) if nz => todo.extend([(a, true), (b, true)]),
                _ => {}
            }
        }
        match tests.iter().all(|&(t, nz)| t != u32::MAX && self.sign(&known, t) == Some(nz)) {
            true => Ok(()),
            false => Err(format!("operation {id} reads or writes an entry with no test of its index, where the way to it does not show the index to be an entry's").into()),
        }
    }

    /// Whether `v` is surely not zero, or surely zero, where the tests
    /// `known` came out as they say.
    pub(super) fn sign(&self, known: &HashMap<u32, bool>, v: u32) -> Option<bool> {
        if let Some(&nonzero) = known.get(&v) {
            return Some(nonzero);
        }
        match self.low.ops[v as usize] {
            LOp::Num(k) => Some(!k.is_zero()),
            LOp::Ite(c, x, y) => self.sign(known, c).and_then(|nonzero| self.sign(known, if nonzero { x } else { y })),
            LOp::IsZero(x) => self.sign(known, x).map(|nonzero| !nonzero),
            _ => None,
        }
    }

    /// What `v` is there: a choice not yet `made` whose test is known is
    /// its side.
    pub(super) fn settled(&self, known: &HashMap<u32, bool>, made: &HashSet<usize>, v: u32) -> u32 {
        match self.low.ops[v as usize] {
            // A conditional store with both operands masked off writes
            // zero to word zero. On an early exit before that store the
            // array is still available under its incoming name.
            LOp::MStore(a, w, base) if self.local => {
                let off = |id: u32| match self.low.ops[id as usize] {
                    LOp::WMul(test, _) => match self.low.ops[test as usize] {
                        LOp::And(x, y) => [x, y].iter().any(|&x| self.sign(known, x) == Some(false)),
                        _ => self.sign(known, test) == Some(false),
                    },
                    _ => false,
                };
                if off(a) && off(w) { self.settled(known, made, base) } else { v }
            }
            LOp::Ite(c, x, y) if !made.contains(&(v as usize)) => match self.sign(known, c) {
                Some(nonzero) => self.settled(known, made, if nonzero { x } else { y }),
                None => v,
            },
            _ => v,
        }
    }

    /// The branches of a turn a side of which leaves the loop: those of
    /// the turn's own region on whose one side `done`, the body's stop,
    /// is surely not zero. With them the stop is zero wherever the turn
    /// comes to its end, or this is no layout. A side that goes on may
    /// leave in its turn: a stop tested a part at a time.
    pub(super) fn leaving(&self, done: u32) -> Result<HashMap<usize, (bool, Vec<u32>)>, LayoutError> {
        let (mut known, mut made): (HashMap<u32, bool>, HashSet<usize>) = (HashMap::new(), HashSet::new());
        let mut leaves = HashMap::new();
        self.leaving_in(0, done, &mut known, &mut made, &mut leaves);
        if leaves.is_empty() || self.sign(&known, done) != Some(false) {
            return Err(format!("a turn does not leave on each way where its stop is not zero (stop {done}, {:?}, {} exits)", self.low.ops[done as usize], leaves.len()).into());
        }
        Ok(leaves)
    }

    /// The branches of `region` that leave, and of the side of each that
    /// goes on.
    fn leaving_in(&self, region: usize, done: u32, known: &mut HashMap<u32, bool>, made: &mut HashSet<usize>, leaves: &mut HashMap<usize, (bool, Vec<u32>)>) {
        for &id in &self.order {
            let (LOp::Ite(c, ..), true) = (self.low.ops[id], self.region[id] == region && !self.led.contains(&id) && self.arms.contains_key(&id)) else { continue };
            if !self.switches.contains_key(&id) && !known.contains_key(&c) {
                let on = |nonzero: bool| {
                    let mut there = known.clone();
                    there.insert(c, nonzero);
                    (self.sign(&there, done) == Some(true)).then(|| self.low.outputs.iter().map(|&o| self.settled(&there, made, o)).collect::<Vec<u32>>())
                };
                let out = match (on(true), on(false)) {
                    (Some(values), None) => Some((true, values)),
                    (None, Some(values)) => Some((false, values)),
                    _ => None,
                };
                if let Some((out, values)) = out {
                    leaves.insert(id, (out, values));
                    known.insert(c, !out);
                    let (taken, other) = self.arms[&id];
                    self.leaving_in(if out { other } else { taken }, done, known, made, leaves);
                }
            }
            made.extend(self.members[&id].iter().copied());
        }
    }

    /// The first exit becomes the untaken edge of the head. It must
    /// leave the state unchanged and cannot fail a requirement, even
    /// on a call that still has turns left. The body is reached with
    /// the opposite test known, just as it was after the first LEAVE.
    pub(super) fn take_guard(&mut self, lt: u32, need: &mut [u32], at: &mut LiveState) -> Result<(), LayoutError> {
        let first = |&id: &usize| self.region[id] == 0 && self.arms.contains_key(&id) && !self.led.contains(&id);
        let id = self.order.iter().copied().find(first).ok_or("no first stop")?;
        let LOp::Ite(c, ..) = self.low.ops[id] else { return Err("no stop branch".into()) };
        let Some((true, values)) = self.leaves.remove(&id) else { return Err("first branch does not leave".into()) };
        let leaving = HashMap::from([(c, true)]);
        let equal = c == lt && matches!(self.low.ops[c as usize], LOp::Eq(..));
        if (!equal && self.low.ops[c as usize] != LOp::IsZero(lt))
            || values.iter().enumerate().any(|(j, &v)| self.low.ops[v as usize] != LOp::Var(j as u32))
            || self.low.requires.iter().any(|&(r, _, _)| self.sign(&leaving, r) != Some(true))
        {
            return Err("first stop is not an identity exit".into());
        }
        at.known.insert(c, false);
        for test in [lt, c] {
            for op in std::mem::take(&mut self.ops[test as usize]) {
                op.values().for_each(|v| need[v as usize] -= 1);
            }
        }
        if self.leaves.is_empty() {
            self.exit = None;
        }
        Ok(())
    }

    /// The branch `id`, one side of which leaves the loop: that side ends
    /// at the loop's exit with what the turn leaves there, and the other
    /// goes on as the code after the branch, its choices named. Where the
    /// side taken leaves, it is laid out apart.
    pub(super) fn leave(&mut self, id: usize, mut pending: Vec<Op>, at: LiveState, need: &mut Vec<u32>) -> Result<(LiveState, Vec<Op>), LayoutError> {
        let (out, values) = self.leaves[&id].clone();
        let exit = self.exit.clone().expect("a turn that leaves has an exit");
        let LOp::Ite(c, ..) = self.low.ops[id] else { return Err(format!("operation {id} is no branch").into()) };
        pending.extend(self.ops[id].iter().cloned());
        // Keep the source side in LEAVE. Only the physical JUMPI and its
        // cost annotation change when we peel the last zero test.
        let (test, flip, _) = self.predicate(&mut pending, need, c, true, true);
        let jump_out = out ^ flip;
        pending.extend(self.branch_ops(test, need));
        let at = self.run(&pending, at, need)?;
        let (taken, other) = self.arms[&id];
        let (gone, stays) = if out { (taken, other) } else { (other, taken) };
        let chosen = self.chosen(id)?;
        let to_taken = self.label();
        self.push_label(to_taken);
        self.cut(&format!("LEAVE {} {}", self.position[c as usize], out as u8));
        let mark = self.marks.len();
        self.marks.push((self.code.len(), Mark::Side(0, 0)));
        self.code.push(0x57);

        // Each component's name at the exit, and 0 for a counter if present.
        let name = |v: u32, name: u32| {
            let (req, imms) = match self.low.ops[v as usize] {
                LOp::Const(k) | LOp::Num(k) => (vec![IMM], vec![k]),
                _ => (vec![v], vec![]),
            };
            Op { req, imms, commutes: false, result: Some(name), tail: vec![], gas: 0, wit: None, places: vec![], more: vec![], traits: None, call: None }
        };
        let mut ends: Vec<Op> = values.iter().zip(&exit.names).filter(|(_, to)| exit.layout.contains(to)).map(|(&v, &to)| name(v, to)).collect();
        if let Some(zero) = exit.zero {
            ends.push(Op { req: vec![IMM], imms: vec![U256::ZERO], commutes: false, result: Some(zero), tail: vec![], gas: 0, wit: None, places: vec![], more: vec![], traits: None, call: None });
        }
        let mut need_gone = vec![0u32; need.len()];
        self.reads(gone, &mut need_gone)?;
        ends.iter().flat_map(|op| op.values()).chain(exit.layout.iter().copied()).for_each(|v| need_gone[v as usize] += 1);
        // What the side that goes on reads: everything ahead but the
        // other side, and what that side was kept for.
        let mut read = vec![0u32; need.len()];
        self.reads(gone, &mut read)?;
        for &(choice, x, y) in &chosen {
            self.arm_end(choice, if out { x } else { y }).iter().flat_map(|op| op.values()).for_each(|v| read[v as usize] += 1);
        }
        values.iter().filter(|&&v| !self.number(v)).for_each(|&v| read[v as usize] += 1);
        let mut need_stays: Vec<u32> = need.iter().zip(&read).map(|(n, r)| n - r).collect();

        if jump_out {
            self.set_apart();
            self.place(to_taken);
        }
        // Both sides start with the spills live at the branch. Only the
        // high-water marks include scratch space used on the way out.
        at.debug_assert_invariants();
        let mut start = LiveState { cost: at.cost + 13 + jump_out as u32, ..at.clone() };
        start.known.insert(c, out);
        let (there, mut last) = self.steps_of(gone, start, &mut need_gone, None, Vec::new())?;
        let computed = |v: &u32| self.number(*v) || there.stack.contains(v)
            || there.parked.contains_key(v) || there.mem.iter().any(|&(id, _)| id == *v)
            || last.iter().any(|op| op.result == Some(*v));
        if values.iter().zip(&exit.names).any(|(v, to)| exit.layout.contains(to) && !computed(v)) {
            return Err("a way out of a turn leaves a value that is not computed by then".into());
        }
        last.extend(ends);
        let there = self.run(&last, there, &mut need_gone)?;
        let there = self.settle(there, &need_gone, |stack| stack == &exit.layout[..], Some(&exit.layout))?;
        self.push_label(exit.label);
        self.code.push(0x56);
        self.steps += 1;
        self.cut("OUT");
        self.left.push((mark, jump_out, there.cost + 11));
        if jump_out {
            self.rejoin();
        } else {
            self.place(to_taken);
        }

        there.debug_assert_invariants();
        let mut start = LiveState { cost: at.cost + 14 - jump_out as u32, ..at };
        start.known.insert(c, !out);
        start.debug_assert_invariants();
        let (at, mut pending) = self.steps_of(stays, start, &mut need_stays, None, Vec::new())?;
        pending.extend(chosen.iter().flat_map(|&(choice, x, y)| self.arm_end(choice, if out { y } else { x })));
        *need = need_stays;
        Ok((at, pending))
    }
}
