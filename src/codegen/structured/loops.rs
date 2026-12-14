use super::*;

impl<'a> Emitter<'a> {
    /// The loop's initial values on top, component 0 topmost: they become
    /// its state. A count that is computed goes above them: it becomes the
    /// counter. One that is a calldata word is loaded there by `lay_loop`.
    pub(super) fn enter(&self, l: usize, shape: &Shape) -> Op {
        let (mut req, mut imms) = (Vec::new(), Vec::new());
        let (count, size) = (self.low.loops[l].count.expect("a loop has a count"), self.low.loops[l].init.len());
        let on_top = shape.order.last() == Some(&size);
        for &slot in &shape.order {
            let v = if slot == size { count } else { self.low.loops[l].init[slot] };
            match self.low.ops[v as usize] {
                // Loaded on top of the others by `lay_loop`, or before them.
                LOp::Word(_) if slot == size && on_top => {}
                LOp::Word(_) if slot == size => req.push(self.loops[l].loaded),
                LOp::Const(c) | LOp::Num(c) if !self.pinned(v) => {
                    req.push(IMM | imms.len() as u32);
                    imms.push(c);
                }
                _ => req.push(v),
            }
        }
        Op { req, imms, commutes: false, result: None, tail: vec![], gas: 0, wit: None, places: vec![], more: vec![], call: None }
    }

    // Estimate the one-time shuffle from the actual enclosing stack.
    // Preserve values read after entry, including duplicate arguments.
    pub(super) fn entry_cost(&self, l: usize, shape: &Shape, at: &At, need: &[u32]) -> Option<u32> {
        let mut op = self.enter(l, shape);
        let mut left = need.to_vec();
        let mut stack = at.stack.clone();
        let mut gas = 0;
        let loaded = self.loops[l].loaded;
        if op.req.contains(&loaded) { stack.push(loaded); left[loaded as usize] += 1; }
        if matches!(self.low.ops[self.low.loops[l].count? as usize], LOp::Word(_)) { gas += 6; }
        op.places.resize(op.imms.len(), None);
        for v in &mut op.req {
            if *v & IMM != 0 { continue; }
            left[*v as usize] = left[*v as usize].checked_sub(1)?;
            if let Some(&slot) = self.parked.get(v) {
                *v = IMM | op.imms.len() as u32;
                op.imms.push(U256::ZERO);
                op.places.push(Some(slot));
            }
        }
        let live = stack.iter().copied().filter(|&v| left[v as usize] > 0);
        let (shuffle, _) = self.restack(&stack, live.chain(op.req.iter().copied()), &op.imms, &op.places)?;
        Some(gas + shuffle)
    }

    /// The stores made once before loop `l`: each word its turns find in
    /// memory, at its offset.
    pub(super) fn stored_before(&self, l: usize) -> Vec<Op> {
        let store = |&(v, offset): &(u32, usize)| {
            let (req, imms) = match self.low.ops[v as usize] {
                LOp::Const(c) | LOp::Num(c) if !self.pinned(v) => (vec![IMM], vec![c]),
                _ => (vec![v], vec![]),
            };
            let mut tail = push_bytes(U256::from(offset));
            tail.push(0x52);
            // Offset 0 is a PUSH0.
            let gas = if offset == 0 { 5 } else { 6 };
            Op { req, imms, commutes: false, result: None, tail, gas, wit: None, places: vec![], more: vec![], call: None }
        };
        self.loops[l].pre.iter().map(store).collect()
    }

    /// Lay out loop `l`: its head, its body, and the way out.
    pub(super) fn lay_loop(&mut self, l: usize, spine: bool, at: At, need: &mut Vec<u32>) -> Result<At, String> {
        let (count, size) = (self.low.loops[l].count.expect("a loop has a count"), self.low.loops[l].init.len());
        let ids = self.loops[l].clone();

        // Nothing dead rides through the loop, and nothing computed before it:
        // only p, constants and calldata words may stay under the state.
        let alive = need.clone();
        let clean = |stack: &[u32]| stack.iter().all(|&v| alive[v as usize] > 0 && stack.iter().filter(|&&s| s == v).count() == 1);
        let at = self.settle(at, &alive, clean, None)?;
        // Each table of the body into memory: its words up to the mask, entry 0 first.
        let mut copied = 0;
        for (t, &(place, words)) in self.tables[l].clone().iter().enumerate() {
            if words == 0 { continue; }
            let table = &self.low.loops[l].body.tables[t];
            self.code.extend(push2(MemoryMap::words(words)));
            self.code.push(0x61);
            self.refs.push((self.code.len(), self.data.len()));
            self.code.extend([0, 0]);
            self.code.extend(push2(place));
            self.code.push(0x39);
            self.steps += 4;
            for i in 0..words {
                self.data.extend(table.get(i).copied().unwrap_or_default().to_be_bytes::<32>());
            }
            // What the memory costs is counted once, for the whole code.
            copied += 12 + 3 * words as u32;
        }
        let at = At { stack: at.stack, cost: at.cost + copied };
        // What the loop starts from is under its state for good: moved, not copied.
        // Match a nested guarded frame to the enclosing stack. Move
        // last uses in place, then push duplicates and literals above.
        if self.opt.reduce && self.inner[l].guard.is_some() && !self.shapes[l].order.contains(&size) {
            let init = &self.low.loops[l].init;
            self.shapes[l].order.sort_by_key(|&j| {
                let v = init[j];
                at.stack.iter().position(|&x| x == v && need[v as usize] == 1).unwrap_or(usize::MAX)
            });
        }
        // If the loop reads an invariant already resident in a parent
        // slot, borrow that slot for the whole turn. The parent cannot
        // recycle it until control returns, including on zero trips.
        let lp = &self.low.loops[l];
        if self.nested[l].is_some() && self.inner[l].guard.is_none() && !self.parked.is_empty() && self.scout.is_none() {
            // A memory slot carries one assertion at a loop head. If
            // two columns enter with the same word (e.g. a count and
            // a length), keep a distinct stack witness for the other.
            let mut borrowed = std::collections::BTreeSet::new();
            self.shapes[l].order.retain(|&j| {
                if j != size && self.parked.contains_key(&lp.init[j])
                    && lp.body.ops[lp.body.outputs[j] as usize] == LOp::Var(j as u32)
                    && (need[ids.after[j] as usize] == 0 || spine)
                    && borrowed.insert(self.parked[&lp.init[j]])
                {
                    if need[ids.after[j] as usize] > 0 {
                        self.parked.insert(ids.after[j], self.parked[&lp.init[j]]);
                    }
                    need[lp.init[j] as usize] -= 1;
                    return false;
                }
                true
            });
        }
        if self.opt.align_turns && self.scout.is_none() && lp.body.loops.is_empty()
            && self.shapes[l].order.len() <= 12 && self.shapes[l].order.len() > 1
        {
            // The opaque prefix is carried unchanged. Try moving the
            // recurrence and counter relative to one another before
            // committing to the entry shuffle. Keep parked slots out of
            // the search and never materialize a dropped counter.
            let current = &self.shapes[l];
            let work = super::WORK.with(|w| w.get());
            let untried = super::UNTRIED.with(|f| f.get());
            let mut best = current.clone();
            let turns = match self.low.ops[count as usize] {
                LOp::Num(k) => u64::try_from(k).unwrap_or(u64::MAX),
                _ => self.opt.turns,
            };
            let price = |shape: &Shape| -> Option<u128> {
                let body = self.turn_of(l, shape, &[], need).ok()?;
                if !self.opt.entry_cost { return Some(body.into()); }
                let entry = self.entry_cost(l, shape, &at, need)?;
                Some(u128::from(entry) + u128::from(turns) * u128::from(body))
            };
            let mut cost = price(current).unwrap_or(u128::MAX);
            let n = current.order.len();
            let top = n.saturating_sub(3);
            let near = (top..n).flat_map(|i| (i + 1..n).map(move |j| (i, j)));
            // Try bringing deeper slots to the top. Bound both
            // the number of trials and the work spent on extra turns.
            let deep = (0..top).map(|i| (i, n - 1)).take(if self.opt.entry_cost { 6 } else { 0 });
            let mut budget = 500_000u64;
            for (i, j) in near.chain(deep) {
                if i < top && budget == 0 { break; }
                let mut trial = current.clone();
                trial.order.swap(i, j);
                super::WORK.with(|w| w.set(work));
                if let Some(gas) = price(&trial) {
                    if gas < cost { best = trial; cost = gas; }
                }
                if i < top { budget = budget.saturating_sub(work_done() - work); }
            }
            super::WORK.with(|w| w.set(work));
            super::UNTRIED.with(|f| f.set(untried));
            self.shapes[l] = best;
        }
        let shape = self.shapes[l].clone();
        let head = Head::of(&self.low.loops[l].body, &self.inner[l], &shape.order, self.opt.reduce)?;
        let on_top = shape.order.last() == Some(&size);
        let mut entering = Vec::new();
        if let (LOp::Word(offset), false, None) = (self.low.ops[count as usize], on_top, head.guard) {
            let loaded = self.loops[l].loaded;
            need[loaded as usize] += 1;
            entering.push(Op { req: vec![IMM], imms: vec![U256::from(offset)], commutes: false, result: Some(loaded), tail: vec![0x35], gas: 3, wit: None, places: vec![], more: vec![], call: None });
        }
        entering.extend(self.stored_before(l));
        entering.extend(self.delayed.remove(&l).unwrap_or_default());
        for &(offset, value) in &ids.literals {
            let mut tail = push_bytes(U256::from(offset));
            tail.push(0x52);
            entering.push(Op { req: vec![IMM], imms: vec![value], commutes: false, result: None,
                tail, gas: 6, wit: None, places: vec![], more: vec![], call: None });
            self.plan.push(format!("SEED {} {offset}", self.numbers[l]));
        }
        entering.push(self.enter(l, &shape));
        let mut at = at;
        if !self.in_body && self.opt.places > 0 && self.mem.is_empty() && at.stack.len() > 17
            && !(self.local && self.opt.max_moves < 4) {
            // An operand buried beyond SWAP16 before the entry can
            // be brought back by parking the suffix in scratch, then
            // reloading the operands last. Nothing survives in memory.
            let req = &entering.last().unwrap().req;
            if let Some(i) = at.stack.iter().position(|v| req.contains(v)) {
                let width = at.stack.len() - i;
                if width > 17 && width <= u16::MAX as usize {
                    let mut order: Vec<_> = (i..at.stack.len()).collect();
                    order.sort_by_key(|&j| req.contains(&at.stack[j]));
                    for (step,j) in (i..at.stack.len()).rev().chain(order.iter().copied()).enumerate() {
                        self.code.extend(push_bytes(U256::from(MemoryMap::slot(self.opt.kept_from, j-i))));
                        self.code.push(if step < width { 0x52 } else { 0x51 });
                        self.steps += 2;
                        at.cost += 6;
                    }
                    self.mem_top = self.mem_top.max(width as u16);
                    let tail: Vec<_> = order.iter().map(|&j| at.stack[j]).collect();
                    at.stack[i..].copy_from_slice(&tail);
                }
            }
        }
        let at = self.run_with(&entering, at, need, true, false)?;
        // Under the state the loop's code sees p, constants and calldata
        // words. What else is still read after the loop, and in a function
        // its return address, goes under those: the loop's code does not
        // reach there, and the checker follows it with that part put aside.
        let p = self.p;
        let low = self.low;
        let minus = self.minus;
        let kept = move |v: u32| Some(v) == minus || v == p || matches!(low.ops.get(v as usize), Some(LOp::Const(_) | LOp::Num(_) | LOp::Input(_) | LOp::Word(_)));
        let ordered = |under: &[u32]| {
            let first = under.iter().position(|&v| kept(v)).unwrap_or(under.len());
            under[first..].iter().all(|&v| kept(v))
        };
        let at = if ordered(&at.stack) {
            at
        } else {
            // The state is on the stack by now, in the names it has at the test.
            let entered = shape.order.len() - if on_top && matches!(self.low.ops[count as usize], LOp::Word(_)) { 1 } else { 0 };
            let top: Vec<u32> = shape.order[..entered].iter().map(|&slot| if slot == size { ids.ctr } else { ids.state[slot] }).collect();
            let mut alive = need.clone();
            top.iter().for_each(|&v| alive[v as usize] += 1);
            let under = at.stack.len();
            let with: Vec<u32> = at.stack.iter().chain(&top).copied().collect();
            let ready = |stack: &[u32]| stack.len() == under + top.len() && stack[under..] == top[..] && ordered(&stack[..under]);
            let at = match self.settle(At { stack: with.clone(), cost: at.cost }, &alive, ready, None) {
                Ok(at) => at,
                Err(e) => {
                    // A wide frame can exceed the search budget even when
                    // all the slots fit SWAP16. Partition just the prefix.
                    let mut target = with.clone();
                    target[..under].sort_by_key(|&v| kept(v));
                    // Below SWAP16 the prefix stays in its actual order.
                    // The checker carries these slots by position.
                    let (stack, cost, bytes) = match restore_order(&with, &target) {
                        Some(plan) => plan,
                        None if with.len() > 17 => (with, 0, vec![]),
                        None => return Err(e),
                    };
                    self.steps += instructions(&bytes);
                    self.code.extend(bytes);
                    At { stack, cost: at.cost + cost }
                }
            };
            At { stack: at.stack[..under].to_vec(), cost: at.cost }
        };
        if let (LOp::Word(offset), true) = (self.low.ops[count as usize], on_top) {
            self.code.extend(push_bytes(U256::from(offset)));
            self.code.push(0x35);
            self.steps += 2;
        }
        // The loop is tested below the body, one jump a turn, and the
        // loop is entered at the test: the checker's head is there.
        let (body, test) = (self.label(), self.label());
        self.push_label(test);
        self.code.push(0x56);
        self.steps += 1;
        // The body is this loop's own in the kernel of words.
        self.cut(&format!("LOOP {} {} {size}", self.numbers[l], self.position[count as usize]));

        let rest = at.stack.clone();
        if let Some((_, tried)) = self.scout.clone().filter(|(which, _)| *which == l) {
            // Asking changes nothing of the build: not its work either.
            let (work, untried) = (super::WORK.with(|work| work.get()), super::UNTRIED.with(|untried| untried.get()));
            // A turn that branches is the same wherever `at` puts what
            // may be moved: priced once for each order.
            let mut priced: HashMap<&[usize], Option<u32>> = HashMap::new();
            let mut scores = Vec::new();
            for shape in &tried {
                // Each is priced with the work the build has done so
                // far, as the build with it would lay the turn.
                super::WORK.with(|counted| counted.set(work));
                let known = priced.get(&shape.order[..]).copied().filter(|_| self.nested[l].is_some());
                let turn = known.unwrap_or_else(|| self.turn_of(l, shape, &rest, need).ok());
                priced.insert(&shape.order, turn);
                scores.push(turn);
            }
            self.scores = scores;
            super::WORK.with(|counted| counted.set(work));
            super::UNTRIED.with(|flag| flag.set(untried));
        }
        let layout = |state: &[u32], counter: u32| -> Vec<u32> {
            rest.iter().copied().chain(shape.order.iter().map(|&slot| if slot == size { counter } else { state[slot] })).collect()
        };
        // Count instructions up to JUMPI, then list the slots from the top.
        let slots: Vec<String> = shape.order.iter().rev().map(|slot| slot.to_string()).collect();
        // XOR, PUSH and JUMPI form a single truthiness proof.
        let before = if head.test.last() == Some(&0x18) { head.test.len() } else { head.test.len() + 2 };
        self.plan.push(format!("HEAD {} : {}", before, slots.join(" ")));
        if let Some(lt) = head.guard {
            self.plan.push(format!("GUARD {}", self.inner[l].node[lt as usize]));
        }
        let done = self.label();
        // A turn with a branch: laid out as a code of its own, in its own
        // numbering, and taken in below. With the choices of one test as
        // one branch, where that is laid out and its costlier way is
        // cheaper.
        let piece = self.turn_piece(l, &shape.order, &rest, &head)?;
        // A turn that leaves by itself, at the body's own stop.
        let leaves = piece.as_ref().is_some_and(|piece| piece.exit.is_some());
        let (ops, named) = ids.turn_ops(&shape);

        self.place(body);
        let turned = if let Some(piece) = piece {
            if leaves {
                self.plan.push("LEAVES stop".to_string());
            }
            let (steps, wit, cost) = (piece.steps, piece.wit.join(" "), piece.cost);
            let (marks, apart) = (self.marks.len(), self.apart.len());
            self.take(piece, done);
            // A requirement of the turn: its gas was counted from the
            // turn's start. A run takes a turn off for each time the
            // loop's JUMPI is taken, the one that enters this turn too, so
            // up to the requirement it has what led to the loop, the jump
            // to the test, and this turn so far less a whole turn.
            // A count loaded on top is not among what `at` has counted.
            let loaded = if on_top && matches!(self.low.ops[count as usize], LOp::Word(_)) { 6 } else { 0 };
            let shift = at.cost as i64 + loaded + 11 - cost as i64;
            let moved = self.marks[marks..].iter_mut().chain(self.apart[apart..].iter_mut().flat_map(|apart| apart.marks.iter_mut()));
            for mark in moved {
                if let Mark::Revert(upto, _) | Mark::Fail(upto) = &mut mark.1 {
                    *upto += shift;
                }
            }
            self.plan.push(format!("BODY {steps} : {wit}"));
            self.steps = 0;
            At { stack: Vec::new(), cost }
        } else {
            // Equal words below a loop are distinct saved slots in the
            // certificate. A restack must never replace one by a DUP of
            // another, even when both held the same value on entry.
            let mut prefix = rest.clone();
            let mut reads = vec![0u32; need.len()];
            if self.opt.objects {
                for i in 0..prefix.len() {
                    if prefix[..i].contains(&prefix[i]) {
                        prefix[i] = reads.len() as u32;
                        reads.push(0);
                    }
                }
            }
            let slots = |state: &[u32], counter: u32| {
                let mut stack = layout(state, counter);
                stack[..prefix.len()].copy_from_slice(&prefix);
                stack
            };
            for op in &ops {
                op.values().for_each(|v| reads[v as usize] += 1);
            }
            // What the next turn starts from must survive this one.
            for &v in prefix.iter().chain(&ids.out).chain([&ids.ctr2]).chain(named.keys()) {
                reads[v as usize] += 1;
            }
            let previous = self.body_opt;
            self.body_opt = self.turn_options(l);
            self.in_body = true;
            let focused = self.focused;
            self.focused = self.opt.hot_bodies.contains(&(lp.number as usize));
            let back = slots(&ids.out, ids.ctr2);
            let before_names = (self.body_opt.places > 0 || self.opt.bounded_joins).then(|| back.iter().map(|v|
                named.iter().find_map(|(x, y)| (y == v).then_some(*x)).unwrap_or(*v)).collect::<Vec<_>>());
            let toward = before_names.as_deref();
            let turned = self.run_to(&ops, At { stack: slots(&ids.state, ids.ctr), cost: 0 }, &mut reads, |stack| stack.iter().map(|v| named.get(v).unwrap_or(v)).eq(back.iter()), toward);
            self.in_body = false;
            self.body_opt = previous;
            self.focused = focused;
            let turned = turned.map_err(|e| format!("straight turn {}: {e}", self.numbers[l]))?;
            self.cut("BODY");
            turned
        };

        self.place(test);
        self.code.extend(&head.test);
        self.push_label(body);
        let landed = leaves as u32;
        let turn = turned.cost + head.gas() + 1;
        self.loops_at.push((self.code.len(), turn));
        self.code.push(0x57);
        self.turns[l] = turn;
        // Not taken: the loop is done, and what follows the loop is next.
        self.steps = 0;
        if leaves {
            self.place(done);
        }
        // The jump to the test, the test twice and a turn: the modelled gas counts one turn.
        let loaded = if on_top && matches!(self.low.ops[count as usize], LOp::Word(_)) { 6 } else { 0 };
        Ok(At { stack: layout(&ids.after, ids.spent), cost: at.cost + loaded + 11 + 2 * head.gas() + 1 + turned.cost + landed })
    }

    fn turn_options(&self, l: usize) -> Options {
        let mut opt = self.body_opt;
        if !opt.objects && opt.runs != u64::MAX {
            if let Some(LOp::Num(n)) = self.low.loops[l].count.map(|i| self.low.ops[i as usize]) {
                opt.runs = self.opt.runs.saturating_mul(u64::try_from(n).unwrap_or(u64::MAX));
            }
        }
        opt
    }

    /// A turn of loop `l` that branches, as a code of its own over `rest`
    /// with its state in `order`; none for a turn in a straight line.
    fn turn_piece(&self, l: usize, order: &[usize], rest: &[u32], head: &Head) -> Result<Option<Piece>, String> {
        let Some((body, table_base)) = &self.nested[l] else {
            if head.guard.is_some() {
                return Err("a stop needs a branching turn".into());
            }
            return Ok(None);
        };
        let p = rest.iter().position(|&v| v == self.p);
        let mut best: Option<(u32, Piece)> = None;
        let mut refused = None;
        let lp = &self.low.loops[l];
        let inherited = lp.init.iter().enumerate().filter_map(|(j, v)| {
            if order.contains(&j) || lp.omitted.contains(&j) { return None; }
            Some((body.outputs[j], *self.parked.get(v)?))
        }).collect();
        let frame = TurnFrame { focused: self.opt.hot_bodies.contains(&(lp.number as usize)), inherited, pool: if self.opt.literal_turns && body.loops.is_empty() { BTreeMap::new() } else { self.pool.clone() }, head_gas: head.gas(), guard: head.guard, rest: rest.len(), p, order: order.to_vec(), steps: 1, table_base: table_base.clone() };
        // A nested loop uses the same state convention as one in the
        // main graph. Its enclosing turn already supplies the stack prefix.
        let shapes = initial_shapes(body, &self.inner[l]);
        let choices = if body.loops.is_empty() || body.ops.iter().any(|op| matches!(op, LOp::Ite(..))) { &[false, true][..] } else { &[false][..] };
        for &together in choices {
            let lay = |s: &[Shape]| emit_laid(body, &self.inner[l], &self.turn_options(l), 0, &[], s, None, self.functions, self.memory, Variant { together, ..Variant::default() }, Some(&frame), None);
            let mut built = lay(&shapes);
            if built.is_err() && self.inner[l].inner.iter().any(|p| p.guard.is_some()) {
                built = lay(&body.loops.iter().map(|lp| project_frame(Shape::plain(lp.init.len()), lp)).collect::<Vec<_>>());
            }
            match built {
                Ok(Laid::Turn(piece)) => {
                    if best.as_ref().is_none_or(|(least, kept)| (piece.cost, piece.code.len()) < (*least, kept.code.len())) {
                        best = Some((piece.cost, piece));
                    }
                }
                Ok(Laid::Whole(_)) => unreachable!("a turn was asked for"),
                Err(why) => refused = refused.or(Some(why)),
            }
        }
        match best {
            Some((_, piece)) => Ok(Some(piece)),
            None => Err(format!("loop body {}: {}", self.numbers[l], refused.expect("no turn was laid out"))),
        }
    }

    /// What a turn of loop `l` costs in `shape` over `rest`, its test
    /// included, as `lay_loop` would lay it there, with nothing laid out:
    /// what a layout is worth is known before the kernel is built with
    /// it. `need` is as it stands where the loop starts.
    pub(super) fn turn_of(&self, l: usize, shape: &Shape, rest: &[u32], need: &[u32]) -> Result<u32, String> {
        let head = Head::of(&self.low.loops[l].body, &self.inner[l], &shape.order, self.opt.reduce)?;
        if let Some(piece) = self.turn_piece(l, &shape.order, rest, &head)? {
            return Ok(piece.cost + head.gas() + 1);
        }
        let (ids, size) = (&self.loops[l], self.low.loops[l].init.len());
        let layout = |state: &[u32], counter: u32| -> Vec<u32> {
            rest.iter().copied().chain(shape.order.iter().map(|&slot| if slot == size { counter } else { state[slot] })).collect()
        };
        let (ops, named) = ids.turn_ops(shape);
        let mut reads = vec![0u32; need.len()];
        for op in &ops {
            op.values().for_each(|v| reads[v as usize] += 1);
        }
        for &v in rest.iter().chain(&ids.out).chain([&ids.ctr2]).chain(named.keys()) {
            reads[v as usize] += 1;
        }
        let back = layout(&ids.out, ids.ctr2);
        let done = |stack: &[u32]| stack.iter().map(|v| named.get(v).unwrap_or(v)).eq(back.iter());
        let start = State { stack: layout(&ids.state, ids.ctr), cost: 0, code: None, mem: self.mem.clone(), top: self.mem_top };
        let beam = match ops.is_empty() {
            true => vec![start],
            false => run_with(&ops, vec![start], &mut reads, self.p, &self.turn_options(l), false)?,
        };
        let least = beam.iter().filter_map(|state| self.dropping_first(&state.stack, &reads, &done, None).map(|(_, cost, _)| state.cost + cost)).min();
        Ok(least.ok_or("no swaps and pops reach the stack layout a branch or loop needs")? + head.gas() + 1)
    }
}
