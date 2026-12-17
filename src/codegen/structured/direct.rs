use super::*;

/// A test and the frames it settles, in kernel execution order.
pub(super) struct Guard {
    first: usize,
    other: Option<(usize, usize)>,
    test: u32,
}

/// Mirror Check.isBit. The generated proof rechecks the word graph.
pub(super) fn boolean(ops: &[LOp], id: u32) -> bool {
    let test = |v: u32| {
        matches!(
            ops[v as usize],
            LOp::Eq(..) | LOp::Lt(..) | LOp::SLt(..) | LOp::IsZero(_)
        )
    };
    let one = |v: u32| matches!(ops[v as usize], LOp::Num(n) if n == U256::ONE);
    match ops[id as usize] {
        LOp::And(x, y) if one(x) || one(y) => true,
        LOp::And(x, y) | LOp::Or(x, y) => test(x) && test(y),
        _ => test(id),
    }
}

/// Inputs actually read by a straight-through turn. Forwarding an
/// unobserved slot alone does not require carrying it through the arm.
fn inputs(body: &Lowered, outputs: &[usize]) -> Vec<usize> {
    let mut read = vec![false; body.outputs.len()];
    let mut use_id = |v: u32| {
        if let LOp::Var(j) = body.ops[v as usize] {
            read[j as usize] = true;
        }
    };
    for op in &body.ops {
        for (v, _) in op.reads(false) {
            use_id(v);
        }
    }
    for lp in &body.loops {
        for &v in lp.init.iter().chain(&lp.count) {
            use_id(v);
        }
    }
    for (v, _, data) in &body.requires {
        use_id(*v);
        for &arg in data {
            use_id(arg);
        }
    }
    for &j in outputs {
        use_id(body.outputs[j]);
    }
    (0..read.len()).rev().filter(|&j| read[j]).collect()
}

impl Emitter<'_> {
    fn eligible(&self, l: usize) -> bool {
        let lp = &self.low.loops[l];
        self.arrays
            && self.inner[l].scalar_state
            && self.nested[l].is_some()
            && !self.delayed.contains_key(&l)
            && lp.words.iter().all(|&w| w)
            && self.tables[l].is_empty()
            && self.inner[l].guard.is_none()
            && lp.count.is_some_and(|c| boolean(&self.low.ops, c))
            && !lp.body.ops.iter().any(|op| matches!(op, LOp::Turns))
            && lp
                .body
                .stop_at
                .is_none_or(|i| matches!(lp.body.ops[i as usize], LOp::Num(n) if n.is_zero()))
    }

    // The first arm's results feed only the skipped second arm. The
    // active second arm must get all its inputs from before the fork.
    // Captures can differ in number and position between the arms.
    fn independent(&self, a: usize, b: usize, need: &[u32]) -> bool {
        let after = &self.loops[a].after;
        let lp = &self.low.loops[b];
        let out = self.live_columns(b, need);
        let entry = self.enter(b, &self.shapes[b]);
        out.iter().all(|&j| after.get(j) == Some(&lp.init[j]))
            && after
                .iter()
                .all(|&v| need[v as usize] as usize == entry.values().filter(|&x| x == v).count())
            && inputs(&lp.body, &out).iter().all(|&j| !after.contains(&lp.init[j]))
    }

    pub(super) fn direct_guard(
        &self,
        l: usize,
        place: usize,
        need: &[u32],
        pending: &[Op],
        at: &LiveState,
    ) -> Option<Guard> {
        if !self.eligible(l) || !at.mem.is_empty() || !at.parked.is_empty() {
            return None;
        }
        let test = self.low.loops[l].count?;
        let mut guard = Guard {
            first: l,
            other: None,
            test,
        };
        let id = self.order[place];
        // Only adjacent frames may share a jump. Do not cross a test,
        // a call or another computation, even if its result is dead.
        for (end, &next) in self.order.iter().enumerate().skip(place + 1) {
            if self.region[next] != self.region[id] {
                continue;
            }
            if let Some(&b) = self.first.get(&next) {
                let lp = &self.low.loops[b];
                let Some(neg) = lp.count else { break };
                if self.eligible(b)
                    && self.low.ops[neg as usize] == LOp::IsZero(test)
                    && need[neg as usize] == 1
                    && pending.iter().any(|op| op.result == Some(neg) && op.tail == [0x15])
                    && !self
                        .asks
                        .get(&self.region[id])
                        .into_iter()
                        .flatten()
                        .any(|ask| matches!(ask.2, Ask::Here(Some(p)) if (place..end).contains(&p)))
                    && self.independent(l, b, need)
                {
                    guard.other = Some((next, b));
                }
                break;
            }
            if !matches!(self.low.ops[next], LOp::LoopOut(n,_) if n as usize == l) {
                break;
            }
        }
        Some(guard)
    }

    fn live_columns(&self, l: usize, need: &[u32]) -> Vec<usize> {
        let ids = &self.loops[l].after;
        (0..ids.len()).rev().filter(|&j| need[ids[j] as usize] > 0).collect()
    }

    fn slots(&mut self, l: usize, input: &[usize], output: Option<&[usize]>) {
        let lp = &self.low.loops[l];
        let count = self.position[lp.count.unwrap() as usize];
        self.cut_with(
            if output.is_some() { "ONCE" } else { "SKIP" },
            Some(self.numbers[l]),
            &format!("{count} {}", lp.init.len()),
        );
        let list = |cols: &[usize]| cols.iter().rev().map(usize::to_string).collect::<Vec<_>>().join(" ");
        self.plan.push(PlanLine::Raw(format!(
            "SLOTS {} : {}",
            list(input),
            list(output.unwrap_or_default())
        )));
    }

    fn direct_arm(
        &mut self,
        l: usize,
        at: &LiveState,
        prefix: &[u32],
        outputs: &[usize],
        run: bool,
        join: usize,
    ) -> Result<u32, LayoutError> {
        let input = if run {
            inputs(&self.low.loops[l].body, outputs)
        } else {
            outputs.to_vec()
        };
        let op = self.enter(
            l,
            &Shape {
                order: input.clone(),
                at: vec![],
            },
        );
        let target = prefix.iter().chain(&op.req).copied();
        let target: Vec<_> = target.collect();
        let keep = at.stack.iter().zip(&target).take_while(|(x, y)| x == y).count();
        let (gas, bytes) = self
            .permute(&at.stack, &target, keep, &op.imms, &[])
            .or_else(|| {
                self.mem_top = self.mem_top.max(at.stack.len() as u16);
                MemoryMap::restack(self.opt.kept_from, &at.stack, &target, &op.imms, &[])
            })
            .ok_or("guarded arm layout")?;
        self.steps += instructions(&bytes);
        self.code.extend(bytes);
        self.slots(l, &input, run.then_some(outputs));
        let cost = at.cost + gas;
        if !run {
            return Ok(cost);
        }
        let head = Head {
            test: vec![],
            guard: None,
        };
        let piece = self
            .turn_piece(at, l, &input, prefix, &head, Some(outputs))?
            .ok_or("missing guarded body")?;
        let done = format!("DONE {} : {}", piece.steps, piece.wit.join(" "));
        let total = cost + piece.cost;
        let (marks, apart) = (self.marks.len(), self.apart.len());
        self.take(piece, join);
        self.dearer(marks..self.marks.len(), apart..self.apart.len(), cost, &mut []);
        self.plan.push(PlanLine::Raw(done));
        Ok(total)
    }

    pub(super) fn lay_direct(
        &mut self,
        g: Guard,
        mut pending: Vec<Op>,
        mut at: LiveState,
        need: &mut Vec<u32>,
    ) -> Result<LiveState, LayoutError> {
        let (a, c) = (g.first, g.test);
        let mut last = a;
        if let Some((id, b)) = g.other {
            self.first.remove(&id);
            last = b;
            let neg = self.low.loops[b].count.unwrap();
            pending.retain(|op| op.result != Some(neg));
            need[c as usize] -= 1;
        }
        pending.extend(self.branch_ops(c, need));
        at = self.run_with(&pending, at, need, false, false)?;
        if !at.mem.is_empty() {
            return Err("spilled guard".into());
        }
        // Replace both entry read sets with the predicate consumed above.
        // The arms will materialize their own inputs from the saved stack.
        need[c as usize] += 1;
        for l in std::iter::once(a).chain(g.other.map(|(_, b)| b)) {
            for v in self.enter(l, &self.shapes[l]).values() {
                need[v as usize] -= 1;
            }
        }
        let out = self.live_columns(last, need);
        let prefix: Vec<_> = at.stack.iter().copied().filter(|&v| need[v as usize] > 0).collect();
        // If the skipped state is already in place, jump straight to the
        // join using the complementary test, when the graph has one.
        let skip = self.enter(
            a,
            &Shape {
                order: out.clone(),
                at: vec![],
            },
        );
        let invert = g.other.is_none() && at.stack.iter().eq(prefix.iter().chain(&skip.req));
        let neg = self.inverse.get(&c).copied().filter(|_| invert);
        if let Some(i) = neg {
            self.code.push(0x15);
            self.wit.push(self.position.len() as u32);
            self.position.push(i);
            self.steps += 1;
            at.cost += 3;
        }
        let join = self.label();
        let taken = if neg.is_some() { join } else { self.label() };
        self.push_label(taken);
        self.cut(&format!("FORK {}", neg.unwrap_or(self.position[c as usize])));
        let mark = self.marks.len();
        self.marks.push((self.code.len(), Mark::Side(0, 0)));
        self.code.push(0x57);
        at.cost += 13;
        let start = self.apart.len();
        self.plan.push(PlanLine::Else);
        if g.other.is_some() {
            self.slots(a, &[], None);
        }
        let no = if neg.is_some() {
            self.direct_arm(a, &at, &prefix, &out, true, join)?
        } else {
            let cost = self.direct_arm(last, &at, &prefix, &out, g.other.is_some(), join)?;
            self.push_label(join);
            self.code.push(0x56);
            self.steps += 1;
            cost + 11
        };
        self.cut("SEG");
        self.plan.push(PlanLine::Then);
        let (mid, apart) = (self.marks.len(), self.apart.len());
        let yes = if neg.is_some() {
            self.slots(a, &out, None);
            at.cost
        } else {
            self.place(taken);
            at.cost += 1;
            let cost = self.direct_arm(a, &at, &prefix, &out, true, join)?;
            if g.other.is_some() {
                self.slots(last, &out, None);
            }
            cost
        };
        self.cut("SEG");
        self.plan.push(PlanLine::Raw("JOIN".into()));
        self.place(join);
        let worst = yes.max(no);
        self.marks[mark].1 = Mark::Side(worst - yes, worst - no);
        let less = if neg.is_some() {
            (worst - no, worst - yes)
        } else {
            (worst - yes, worst - no)
        };
        self.trace.last_mut().unwrap().push(Step::Fork {
            test: c,
            less,
            taken: vec![],
            other: vec![],
        });
        self.dearer(mark + 1..mid, start..apart, worst - no, &mut []);
        self.dearer(mid..self.marks.len(), apart..self.apart.len(), worst - yes, &mut []);
        at.cost = worst + 1;
        at.stack = prefix;
        at.stack.extend(out.iter().map(|&j| self.loops[last].after[j]));
        Ok(at)
    }
}
