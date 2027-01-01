use super::*;

/// The highest stack that `Options::mends` is for. Above it most of the code
/// would only move words. That comes first by a schedule that does not keep the
/// words few, and `Options::pressure` is then the one to try.
fn mended(opt: &Options) -> usize {
    17 * if opt.pressure { 3 } else { 2 }
}

/// Group by region, preserving the input order within each group.
pub(super) fn by_region<T: Clone>(region: &[usize], each: impl Iterator<Item = (usize, T)>) -> Vec<Vec<T>> {
    let mut by = vec![Vec::new(); region.iter().max().map_or(0, |last| last + 1)];
    each.for_each(|(id, what)| by[region[id]].push(what));
    by
}

impl<'a> Emitter<'a> {
    pub(super) fn label(&mut self) -> usize {
        self.labels.push(usize::MAX);
        self.labels.len() - 1
    }

    pub(super) fn place(&mut self, label: usize) {
        self.labels[label] = self.base + self.code.len();
        self.placed.push((label, self.code.len()));
        self.code.push(0x5b);
        self.steps += 1;
    }

    /// What is laid out from here on goes after the rest of the code.
    pub(super) fn set_apart(&mut self) {
        self.aside.push((std::mem::take(&mut self.code), std::mem::take(&mut self.relocs), self.placed.len(), self.fixups.len(), self.calls.len(), self.ways.len(), self.marks.len(), self.loops_at.len()));
    }

    /// Back to where the code was left.
    pub(super) fn rejoin(&mut self) {
        let (code, relocs, placed, fixups, calls, ways, marks, loops) = self.aside.pop().expect("code was set aside");
        let apart = Apart {
            relocs: std::mem::replace(&mut self.relocs, relocs),
            loops_at: self.loops_at.split_off(loops),
            code: std::mem::replace(&mut self.code, code),
            placed: self.placed.split_off(placed),
            fixups: self.fixups.split_off(fixups),
            calls: self.calls.split_off(calls),
            ways: self.ways.split_off(ways),
            marks: self.marks.split_off(marks),
        };
        self.apart.push(apart);
    }

    /// The code laid out apart, after the rest.
    pub(super) fn gather_apart(&mut self) {
        for apart in std::mem::take(&mut self.apart) {
            let from = self.code.len();
            self.relocs.extend(apart.relocs.into_iter().map(|r| r.moved(from)));
            self.code.extend(apart.code);
            self.loops_at.extend(apart.loops_at.into_iter().map(|(at, gas)| (from + at, gas)));
            for (label, at) in apart.placed {
                self.labels[label] = self.base + from + at;
            }
            self.fixups.extend(apart.fixups.into_iter().map(|(at, label)| (from + at, label)));
            self.calls.extend(apart.calls.into_iter().map(|(at, function)| (from + at, function)));
            self.ways.extend(apart.ways.into_iter().map(|(at, base, to)| (from + at, base, to)));
            self.marks.extend(apart.marks.into_iter().map(|(at, mark)| (from + at, mark)));
        }
    }

    /// Take in a turn laid out as a code of its own: its code here, its
    /// labels among this code's, what it laid apart with this code's.
    pub(super) fn take(&mut self, piece: Piece, exit: usize) {
        let from = self.code.len();
        let labels: Vec<usize> = (0..piece.labels).map(|label| if piece.exit == Some(label) { exit } else { self.label() }).collect();
        self.inner_end = self.inner_end.max(piece.scratch_end);
        self.relocs.extend(piece.relocs.into_iter().map(|r| r.moved(from)));
        self.code.extend(piece.code);
        self.loops_at.extend(piece.loops_at.into_iter().map(|(at, gas)| (from + at, gas)));
        for (label, at) in piece.placed {
            self.labels[labels[label]] = self.base + from + at;
            self.placed.push((labels[label], from + at));
        }
        self.fixups.extend(piece.fixups.into_iter().map(|(at, label)| (from + at, labels[label])));
        self.calls.extend(piece.calls.into_iter().map(|(at, function)| (from + at, function)));
        self.marks.extend(piece.marks.into_iter().map(|(at, mark)| (from + at, mark)));
        for apart in piece.apart {
            let placed = apart.placed.into_iter().map(|(label, at)| (labels[label], at)).collect();
            let fixups = apart.fixups.into_iter().map(|(at, label)| (at, labels[label])).collect();
            self.apart.push(Apart { relocs: apart.relocs, loops_at: apart.loops_at, code: apart.code, placed, fixups, calls: apart.calls, ways: apart.ways, marks: apart.marks });
        }
        self.plan.extend(piece.plan);
    }

    /// The operations of `region` alone.
    pub(super) fn within(&self, region: usize) -> &[usize] {
        self.within.get(region).map_or(&[], Vec::as_slice)
    }

    /// What the operations of `region` and of the sides of its branches
    /// cost, taking the costlier side of each.
    pub(super) fn weight(&self, region: usize) -> u32 {
        let tests = self.asks.get(&region).map_or(0, |asks| asks.iter().filter(|ask| matches!(ask.2, Ask::Here(_))).count() as u32);
        self.within(region).iter()
            .map(|&id| {
                let own: u32 = self.ops[id].iter().map(|op| op.gas).sum();
                own + self.arms.get(&id).map_or(0, |&(taken, other)| 13 + self.weight(taken).max(self.weight(other)))
            })
            .sum::<u32>()
            + if region == 0 { 0 } else { 14 * tests }
    }

    pub(super) fn push_label(&mut self, label: usize) {
        self.code.push(0x61);
        self.fixups.push((self.code.len(), label));
        self.code.extend([0, 0]);
        self.steps += 1;
    }

    /// The shortened proof starts before XOR, the usual one at JUMPI.
    pub(super) fn jump_target(&mut self, label: usize, xor: bool, at: &mut LiveState) {
        if xor {
            self.code.push(0x18);
            at.cost += 3;
        }
        self.push_label(label);
        self.steps -= xor as usize;
    }

    /// Append the code of a schedule. A call ends the piece being laid out
    /// at its JUMP, which the checker follows by the function's own check:
    /// the return address is the JUMPDEST after it, and the entry is filled
    /// in where the function is placed.
    pub(super) fn append(&mut self, state: &State) -> u32 {
        self.append_to(state, &[])
    }

    fn append_to(&mut self, state: &State, moves: &[u8]) -> u32 {
        let mut saved = 0;
        let mut start = self.code.len();
        // A repeated CALLDATASIZE needs the same node witness. Track its
        // original slot through setup moves and straight-line guards.
        let mut size = None;
        let mut pending = Vec::new();
        for chunk in state.chunks() {
            let (wit, call) = (chunk.wit, chunk.call);
            let (setup, tail) = chunk.bytes.split_at(chunk.moves);
            pending.extend_from_slice(setup);
            if tail.is_empty() && wit.is_none() && call.is_none() { continue; }
            saved += super::moves::simplify_setup(&mut pending);
            pending.extend_from_slice(tail);
            let mut bytes = std::mem::take(&mut pending);
            // Flush before the span. Its PC is known only after the
            // preceding moves shrink. No subsequent pass sees these bytes.
            if let Some(TailSite::Reloc { kind, len, trailing }) = call {
                size = None;
                let cut = bytes.len() - trailing - len;
                self.code.extend(&bytes[..cut]);
                saved += self.optimize_moves(start);
                self.relocs.push(RelocSite { at: self.code.len(), len, kind, frame: 0 });
                self.code.extend(&bytes[cut..cut + len]);
                self.steps += instructions(&bytes[cut..cut + len]);
                start = self.code.len();
                self.code.extend(&bytes[cut + len..]);
                self.wit.extend(wit);
                continue;
            }
            // PureCall traces the entire sequence, including its first
            // SWAP. A permutation spanning the argument setup and that
            // SWAP is equivalent on the EVM but loses the proof boundary.
            if wit.is_some_and(|v| matches!(self.low.ops.get(v as usize), Some(LOp::Pre(..)))) {
                saved += self.optimize_moves(start);
                self.steps += instructions(&bytes);
                self.code.extend(bytes);
                self.wit.extend(wit);
                size = None;
                start = self.code.len();
                continue;
            }
            if let Some((id, depth)) = size.take() {
                let (n, next) = super::moves::repeat_size(&mut bytes, depth);
                size = next.map(|d| (id, d));
                self.wit.extend(std::iter::repeat_n(id, n));
                saved += n as u32;
            }
            if bytes.last() == Some(&0x36) && wit.is_some_and(|v| matches!(self.low.ops.get(v as usize), Some(LOp::Size))) {
                size = wit.map(|id| (id, 1));
            }
            let Some(TailSite::Call(site)) = call else {
                if !self.in_body || self.orient_turns || self.opt.array_base != 0 {
                    if matches!(bytes.as_slice(), [.., 0x90, 0x01 | 0x02 | 0x08 | 0x09 | 0x14 | 0x16..=0x18]) {
                        arm_cache::Uses::trim();
                    }
                    saved += Op::orient(&mut bytes, self.opt.trim);
                }
                self.wit.extend(wit);
                self.code.extend(bytes);
                continue;
            };
            // Include argument preparation, keeping both PUSH2 relocations
            // and the call itself out of the optimizer.
            let cut = bytes.len() - 8;
            self.code.extend(&bytes[..cut]);
            saved += self.optimize_moves(start);
            // PUSH2 return, PUSH2 entry; then JUMP and JUMPDEST.
            self.steps += 2;
            self.code.extend(&bytes[cut..cut + 6]);
            let (ret, entry) = (self.code.len() - 5, self.code.len() - 2);
            // The return address is the JUMPDEST after the JUMP: a label,
            // since this code may be laid out apart.
            let back = self.label();
            self.fixups.push((ret, back));
            let (function, results) = self.sites[site as usize].clone();
            self.calls.push((entry, function));
            let results: Vec<String> = results.iter().map(|&v| self.position[v as usize].to_string()).collect();
            self.cut_with("CALL", Some(function), &format!(" ; {}", results.join(" ")));
            self.code.push(0x56);
            self.place(back);
            self.steps = 1;
            start = self.code.len();
        }
        pending.extend_from_slice(moves);
        saved += super::moves::simplify_setup(&mut pending);
        self.code.extend(pending);
        saved += self.optimize_moves(start);
        saved
    }

    fn optimize_moves(&mut self, start: usize) -> u32 {
        // A synthesized literal can change the step count independently
        // of the gas saving. Count this schedule after rewriting it.
        let gas = early_literals(&mut self.code, start);
        let saved = gas + compact_moves(&mut self.code, start, self.opt.hot || self.opt.bounded_joins);
        let saved = saved + super::moves::hoist_swaps(&mut self.code, start);
        self.steps += instructions(&self.code[start..]);
        saved
    }

    /// End the piece being laid out, as plan line `head`.
    pub(super) fn cut(&mut self, head: &str) {
        self.cut_with(head, None, "");
    }

    pub(super) fn cut_with(&mut self, head: &str, number: Option<usize>, more: &str) {
        let named: Vec<u32> = self.wit.drain(..).collect();
        let wit: Vec<String> = named
            .iter()
            .flat_map(|id| self.offsets.get(id).into_iter().chain([id]).chain(self.pairs.get(id).into_iter().flatten()))
            .map(|&id| self.position[id as usize].to_string())
            .collect();
        let steps = self.steps;
        let witness = wit.join(" ");
        self.plan.push(match (head, number) {
            ("SEG", _) => PlanLine::Seg { steps, witness },
            ("BODY", _) => PlanLine::Body(format!("{steps} : {witness}")),
            ("CALL", Some(id)) => PlanLine::Numbered { head: "CALL", id, rest: format!("{steps} : {witness}{more}") },
            ("LOOP" | "ONCE" | "SKIP", Some(id)) => PlanLine::Numbered { head: match head {
                "ONCE" => "ONCE", "SKIP" => "SKIP", _ => "LOOP"
            }, id, rest: format!("{more} {steps} : {witness}") },
            ("END_RAW", Some(bytes)) => PlanLine::Raw(format!("END_RAW {steps} {bytes} : {witness}")),
            _ => PlanLine::Raw(format!("{head} {steps} : {witness}")),
        });
        self.steps = 0;
    }

    /// Save a wide suffix once, before a loop or at a turn's head.
    /// This is called only on the spine of the region tree, never in an
    /// arm. Offset reuse is legal after the last read on every path.
    pub(super) fn park(&mut self, at: &mut LiveState, need: &[u32]) {
        if self.park_from == 0 || at.stack.len() <= self.park_under + 14 { return; }
        at.parked.retain(|&v,_| need[v as usize] != 0);
        while at.stack.len() > self.park_under {
            let v = *at.stack.last().unwrap();
            if v == self.p || v & IMM != 0 { break; }
            if need[v as usize] == 0 || at.parked.contains_key(&v) {
                self.code.push(0x50);
                self.steps += 1;
                at.cost += 2;
            } else {
                let Some(slot) = (self.park_from..self.opt.kept_from).step_by(32)
                    .find(|p| at.parked.values().all(|q| q != p)) else { break };
                at.parked.insert(v,slot);
                self.park_slots = self.park_slots.max((slot - self.park_from) / 32 + 1);
                self.inner_end = self.inner_end.max(MemoryMap::slot(slot, 1));
                self.code.extend(push_bytes(U256::from(slot)));
                self.code.push(0x52);
                self.steps += 2;
                at.cost += 6;
            }
            at.stack.pop();
        }
    }

    /// Refuses `ops` where a word lies on the stack, or in a slot, while an
    /// effect answers that has an earlier place in the witness, and is read
    /// after that. The checker knows of the nodes before an answer that they do
    /// not read it, and of no others (`fresh` in Tx/Graph.lean). It would refuse
    /// the code after the search is done, and this one layout of it now.
    fn check_fresh(&self, ops: &[Op], at: &LiveState, need: &[u32]) -> Result<(), LayoutError> {
        let answer = |op: &Op| op.result.filter(|&r| matches!(self.low.ops.get(r as usize), Some(LOp::Effect(..))));
        if !self.ordered || !ops.iter().any(|op| answer(op).is_some()) { return Ok(()); }
        let place = |v: u32| self.position.get(v as usize).copied();
        let leaf = |v: u32| matches!(self.low.ops.get(v as usize), None | Some(LOp::Num(_) | LOp::Const(_) | LOp::Word(_) | LOp::Input(_)));
        let mut held: Vec<u32> = at.stack.iter().copied().chain(at.mem.iter().map(|m| m.0)).chain(at.parked.keys().copied())
            .filter(|&v| !leaf(v)).collect();
        let mut left = need.to_vec();
        for op in ops {
            op.values().for_each(|v| left[v as usize] = left[v as usize].saturating_sub(1));
            if let Some(r) = answer(op) {
                if let Some(&v) = held.iter().find(|&&v| left[v as usize] > 0 && place(v) > place(r)) {
                    return Err(format!("word {:?} lies on the stack while effect {:?} answers, and the witness has it later", place(v), place(r)).into());
                }
            }
            held.extend(op.result.iter().chain(&op.more).copied().filter(|&v| !leaf(v)));
        }
        Ok(())
    }

    /// What `find` gives, and where the stack of `height` words has no
    /// arrangement for it, what it gives by way of memory (`Options::mends`).
    fn or_by_memory<T>(&mut self, height: usize, find: impl Fn(&mut Self) -> Result<T, LayoutError>) -> Result<T, LayoutError> {
        let found = find(self);
        if !self.opt.mends || self.local || height > mended(self.opt) || !matches!(found, Err(LayoutError::StackDepth(_))) { return found; }
        let form = self.forms.iter().position(|form| std::ptr::eq(form, self.opt)).map_or(0, |i| i + 1);
        let opt = std::mem::replace(&mut self.opt, &self.mended[form]);
        self.local = true;
        let found = find(self);
        (self.opt, self.local) = (opt, false);
        found
    }

    /// Only dominating segments may use the reserved parking window.
    /// Arm-local spills and back edges must restore the agreed layout.
    pub(super) fn segment(&mut self, ops: &[Op], at: &mut LiveState, need: &mut Vec<u32>, tidy: bool, spill_base: usize) -> Result<Vec<State>, LayoutError> {
        let (from, all) = (at.clone(), need.clone());
        let (beam, left, ahead) = self.or_by_memory(at.stack.len(), |e| {
            let (mut at, mut need) = (from.clone(), all.clone());
            let beam = e.stretch(ops, &mut at, &mut need, tidy, spill_base)?;
            Ok((beam, at, need))
        })?;
        (*at, *need) = (left, ahead);
        Ok(beam)
    }

    fn stretch(&mut self, ops: &[Op], at: &mut LiveState, need: &mut Vec<u32>, tidy: bool, spill_base: usize) -> Result<Vec<State>, LayoutError> {
        self.check_fresh(ops, at, need)?;
        if self.sweeps {
            let here = ops.iter().flat_map(|op| op.values().chain(op.result)).filter(|&v| (v as usize) < self.read_at.len()).max().unwrap_or(0);
            let next = |v: u32| self.read_at.get(v as usize).map(|at| at.iter().copied().find(|&id| id > here).unwrap_or(0));
            crate::codegen::beam::look_ahead(at.stack.iter().filter_map(|&v| Some((v, next(v)?))).collect());
        }
        let opt = &Options { sweep: self.sweeps, ..if self.in_body { self.body_opt } else { *self.opt } };
        let mut local = *opt;
        local.back_edge = matches!(self.low.ops.get(self.here), Some(LOp::Effect(crate::graph::Effect::Next(_), ..)));
        if opt.pressure && !opt.objects {
            local.runs = self.heat.runs(opt.runs, self.here);
        }
        let opt = &local;
        let mut stack = std::mem::take(&mut at.stack);
        let mut loaded;
        let ops = if self.pool.is_empty() && (at.parked.is_empty() || self.in_body) { ops } else {
            loaded = ops.to_vec();
            for op in &mut loaded {
                for (j, c) in op.imms.iter().enumerate() {
                    if let Some(&addr) = self.pool.get(c).filter(|_| !(self.in_body && opt.literal_turns)) {
                        let price = super::super::objective::Residency(opt);
                        if opt.page_pool || price.memory(addr) < price.immediate(*c) {
                            op.places.resize(op.imms.len(), None);
                            op.places[j].get_or_insert(addr);
                        }
                    }
                }
                if self.in_body { continue; }
                for v in &mut op.req {
                    if let Some(&addr) = at.parked.get(v) {
                        need[*v as usize] -= 1;
                        *v = IMM | op.imms.len() as u32;
                        op.places.resize(op.imms.len(), None);
                        op.imms.push(U256::ZERO);
                        op.places.push(Some(addr));
                    }
                }
            }
            &loaded
        };
        // At loop entry the last op renames its operands in place.
        // They are physically still above the scheduler's visible stack.
        let opt = &Options { kept_from: spill_base, places: if tidy { 0 } else { opt.places }, ..*opt };
        // The outer frame below p has no operands in this turn. Leave
        // it in place, even across the entry of an inner loop.
        let under = if self.in_body && opt.places > 0 && stack.len() > 16 {
            let n = stack.iter().take_while(|&&v| need[v as usize] == 1 && !ops.iter().any(|o| o.values().any(|x| x == v))).count();
            stack.drain(..n).collect::<Vec<_>>()
        } else if self.local && !self.in_body {
            // The prefix below every operand is already parked. Evicting
            // and restoring it on every branch would cost two memory
            // operations per live slot even for a one-word test.
            let limit = if opt.max_moves < 4 || opt.mends { stack.len() } else { self.under };
            let n = stack.iter().take(limit).take_while(|&&v|
                !ops.iter().any(|op| op.values().any(|x| x == v))).count();
            stack.drain(..n).collect::<Vec<_>>()
        } else { Vec::new() };
        let top = if spill_base < self.opt.kept_from { 0 } else { self.mem_top };
        let start = State { stack, cost: 0, code: None, mem: std::mem::take(&mut at.mem), top, below: 0 };
        let mut beam = if tidy && self.local && self.opt.places > 0 && !self.in_body {
            let mut remaining = need.clone();
            let entry = ops.last().filter(|o| o.tail.is_empty() && o.result.is_none()
                && o.call.is_none() && o.more.is_empty() && start.mem.is_empty());
            let attempt = if entry.is_some_and(|o| o.req.len() > 16 || (o.req.len() > 7 && opt.max_moves < 4)) {
                Err(LayoutError::StackDepth("wide entry requires a spill".into()))
            } else {
                schedule_segment(ops, vec![start.clone()], &mut remaining, self.p, opt, tidy)
            };
            match attempt {
                Ok(beam) => { *need = remaining; beam }
                Err(e) => {
                    // Preserve seed stores and any loaded counter. Only the
                    // final pseudo-op renames its operands into the loop frame.
                    let op = entry.ok_or_else(|| e.clone())?;
                    let prefix = Options { places: self.opt.places, ..*opt };
                    let states = schedule_segment(&ops[..ops.len()-1], vec![start], need, self.p, &prefix, tidy)?;
                    for v in op.values() { need[v as usize] -= 1; }
                    let candidates: Vec<_> = states.into_iter().filter_map(|mut state| {
                        let mut full = state.stack.clone();
                        let mut loads = vec![];
                        finish_spills(&mut state, &mut full, &mut loads, 0, spill_base, spill_base, self.p).ok()?;
                        let stack: Vec<_> = full.iter().copied().enumerate().filter_map(|(i,v)|
                            (need[v as usize] > 0 && !full[..i].contains(&v)).then_some(v)).collect();
                        let (cost, bytes) = self.restack(&full, stack.iter().chain(&op.req).copied(), &op.imms, &op.places)?;
                        loads.extend(bytes);
                        Some(State { stack, cost: state.cost + cost, code: Some(Rc::new(Chunk { restored: 0, moves: loads.len(), prev: state.code, bytes: loads, wit: None, call: None })),
                            mem: Vec::new(), top: state.top.max(u16::try_from(full.len()).ok()?), below: state.below })
                    }).collect();
                    if candidates.is_empty() { return Err(e); }
                    candidates
                }
            }
        } else {
            let extra = opt.hot && self.in_body && (ops.len() <= 48 || self.focused && ops.len() <= 512);
            let mut candidates = Vec::new();
            // Compete locally with the ordinary beam. A failed or exhausted
            // trial must leave the input stack and remaining reads intact.
            if self.focused && !tidy && !ops.is_empty() && ops.len() <= 512 {
                let allowance = super::HOT_LEFT.with(|left| left.get().min(3_000_000));
                if allowance > 0 {
                    let before = work_done();
                    let deep = opt.deep_hot && ops.len() <= 48;
                    let trial = Options { beam: if deep { 32 } else { 12 }, max_moves: if deep { 6 } else { 4 },
                        max_swap: if deep { 12 } else { opt.max_swap }, strict: true, pressure: false,
                        limit: opt.limit.min(before + allowance), ..*opt };
                    if let Ok(states) = schedule_segment(ops, vec![start.clone()], &mut need.clone(), self.p, &trial, tidy) {
                        candidates.extend(states);
                    }
                    super::HOT_LEFT.with(|left| left.set(left.get().saturating_sub(work_done() - before)));
                }
            }
            if opt.read_schedule && self.focused && !tidy && (49..=512).contains(&ops.len()) {
                // One narrow, budgeted trial for long hot runs. Keep the
                // original order available even when the trial times out.
                let before = work_done();
                let trial = Options { pressure: true, remat: true, places: opt.places.min(16),
                    limit: opt.limit.min(before + 1_000_000), ..*opt };
                if let Ok(states) = schedule_segment(ops, vec![start.clone()], &mut need.clone(), self.p, &trial, tidy) {
                    candidates.extend(states);
                }
            }
            if extra {
                for pressure in [false, true] {
                    let limit = if ops.len() > 48 { opt.limit.min(work_done() + 1_000_000) } else { opt.limit };
                    let trial = Options { limit, beam: opt.beam.max(16), max_moves: opt.max_moves.max(4), max_swap: opt.max_swap.max(5), pressure, ..*opt };
                    if let Ok(states) = schedule_segment(ops, vec![start.clone()], &mut need.clone(), self.p, &trial, tidy) {
                        candidates.extend(states);
                    }
                }
            }
            // On long straight-line turns compare the original order and
            // the pressure schedule locally. Keep spills within DUP16 as
            // an alternative to waiting for an operand to become unreachable.
            if opt.bounded_joins && opt.hot && self.in_body && ops.len() > 48 && (opt.places > 16 || self.focused && opt.places > 0) {
                for (pressure, places) in [(!opt.pressure, opt.places), (false, 15), (true, 15)] {
                    let trial = Options { pressure, places, limit: opt.limit.min(work_done() + 1_000_000), ..*opt };
                    if let Ok(states) = schedule_segment(ops, vec![start.clone()], &mut need.clone(), self.p, &trial, tidy) {
                        candidates.extend(states);
                    }
                }
            }
            if opt.cascade && start.mem.is_empty() && ops.iter().any(|o| o.is_call()) {
                let mut counts = need.clone();
                if let Some(trial) = stage_calls(ops, &mut counts) {
                    let search = Options { places: 0, pressure: false, ..*opt };
                    if let Ok(states) = schedule_segment(&trial, vec![start.clone()], &mut counts, self.p, &search, tidy) {
                        candidates.extend(states.into_iter().filter(|s| s.stack.iter().all(|&v| (v as usize) < need.len()) && s.mem.is_empty()));
                    }
                }
            }
            if opt.pin && start.mem.is_empty() && ops.len() <= 192 {
                let id = need.len() as u32;
                if let Some((trial, uses)) = pinned(ops, id) {
                    let mut counts = need.clone();
                    counts.push(uses);
                    let search = Options { places: 0, pressure: false, ..*opt };
                    if let Ok(states) = schedule_segment(&trial, vec![start.clone()], &mut counts, self.p, &search, tidy) {
                        candidates.extend(states.into_iter().filter(|s| s.mem.is_empty() && !s.stack.contains(&id)));
                    }
                }
            }
            if !tidy && start.mem.is_empty() && ops.iter().any(|op| matches!(op.tail[..], [0x55 | 0x5d])) {
                arm_cache::Uses::ahead();
            }
            if opt.ahead && !tidy && start.mem.is_empty() {
                if let Some((trial, names)) = crate::codegen::stores::values_first(ops, need) {
                    let first = need.len();
                    let mut counts = [&need[..], &vec![1; names]].concat();
                    let from = LiveState { stack: start.stack.clone(), parked: at.parked.clone(), ..Default::default() };
                    if self.check_fresh(&trial, &from, &counts).is_err() {
                    } else if let Ok(states) = schedule_segment(&trial, vec![start.clone()], &mut counts, self.p, opt, tidy) {
                        candidates.extend(states.into_iter().filter(|s| s.stack.iter().chain(s.mem.iter().map(|m| &m.0)).all(|&v| v & IMM != 0 || (v as usize) < first)));
                    }
                }
            }
            // A direct input store can end a live range before DUP16
            // overflows. Try it even on layouts without pressure scheduling.
            // Compare the two complete schedules at the normal frame price.
            let mut staged = None;
            if self.ordered && !opt.pressure && ops.iter().any(|o| crate::codegen::schedule::input_word(o).is_some()) {
                let mut direct = ops.to_vec();
                if crate::codegen::schedule::stage_inputs(&mut direct) {
                    let mut counts = need.clone();
                    if let Ok(states) = schedule_segment(&direct, vec![start.clone()], &mut counts, self.p, opt, tidy) {
                        staged = Some((states, counts));
                    }
                }
            }
            let mut beam = match schedule_segment(ops, vec![start], need, self.p, opt, tidy) {
                Ok(states) => {
                    if let Some((direct, counts)) = staged {
                        debug_assert_eq!(counts, *need);
                        candidates.extend(direct);
                    }
                    states
                }
                Err(e) => {
                    let Some((states, counts)) = staged else { return Err(e) };
                    *need = counts;
                    states
                }
            };
            beam.extend(candidates);
            if opt.pin {
                beam.sort_by_cached_key(|s| (s.cost, s.byte_len()));
            }
            beam
        };
        if opt.places > 0 && (self.local || !self.low.loops.is_empty() || !self.buffers.is_empty()) {
            // A branch's last pseudo-op consumes its test in the model.
            // JUMPI has yet to consume it on the machine. Keep that word
            // on top, above every reload.
            let branch = ops.last().is_some_and(|op| op.result.is_none() && op.tail.is_empty() && (op.req.len() == 1 || (!tidy && !op.req.is_empty())));
            let depth = if branch { ops.last().unwrap().req.len() } else { 0 };
            for state in &mut beam {
                // Nothing reads the words that an exit leaves behind.
                let over = (self.opt.small || self.ordered) && !self.in_body && !tidy && state.stack.iter().all(|&v| v & IMM != 0 || need[v as usize] == 0);
                let (mut stack, cost, mut bytes) = if branch || over {
                    (state.stack.clone(), 0, Vec::new())
                } else { cleared(&state.stack, need) };
                state.cost += cost;
                let before = stack.len();
                finish_spills(state, &mut stack, &mut bytes, depth, spill_base, self.opt.kept_from, self.p)?;
                let restored = (stack.len() - before) as u16;
                state.stack = stack;
                state.code = Some(Rc::new(Chunk { restored, moves: bytes.len(), prev: state.code.take(), bytes, wit: None, call: None }));
            }
        }
        if !under.is_empty() {
            for state in &mut beam { state.stack.splice(..0, under.iter().copied()); }
        }
        Ok(beam)
    }

    /// Schedule `ops` from `at` and append the cheapest result.
    pub(super) fn run(&mut self, ops: &[Op], at: LiveState, need: &mut Vec<u32>) -> Result<LiveState, LayoutError> {
        self.run_with(ops, at, need, false, false)
    }

    /// The same; with `tidy` no dead copy of an operand is left behind.
    pub(super) fn run_with(&mut self, ops: &[Op], mut at: LiveState, need: &mut Vec<u32>, tidy: bool, spine: bool) -> Result<LiveState, LayoutError> {
        at.restored = 0;
        if ops.is_empty() {
            return Ok(at);
        }
        let as_written: Vec<Op>;
        if self.ordered && ops.iter().any(|op| op.commutes && matches!(op.tail[..], [0x01 | 0x14])) {
            arm_cache::Uses::either();
        }
        let ops = if self.ordered && !self.opt.either {
            as_written = ops.iter().cloned().map(|op| if matches!(op.tail[..], [0x01 | 0x14]) { Op { commutes: false, ..op } } else { op }).collect();
            &as_written
        } else { ops };
        // Allocate directly in the free suffix. A nested frame and any
        // transient restack start above the whole reserved window. The
        // region generator identifies this window relative to the pool.
        let mut base = self.opt.kept_from;
        if spine && self.opt.keep_spills && !self.in_body && self.park_from != 0
            && !self.pool.is_empty() && at.mem.is_empty() {
            at.parked.retain(|&v,_| need[v as usize] != 0);
            base = at.parked.values().fold(self.park_from, |p, &q| p.max(MemoryMap::slot(q, 1)));
        }
        let before = self.sweeps.then(|| (at.clone(), need.clone()));
        let mut beam = self.segment(ops, &mut at, need, tidy, base)?;
        if let Some((from, all)) = before {
            // A dead word that no SWAP reaches stays there to the end.
            let sunk = |s: &State, need: &[u32]| (0..s.stack.len().saturating_sub(17)).any(|i|
                s.stack[i] & IMM == 0 && (need[s.stack[i] as usize] == 0 || s.stack[..i].contains(&s.stack[i])));
            if beam.iter().all(|s| sunk(s, need)) {
                let (stack, cost, bytes) = cleared(&from.stack, &all);
                let (mut clean, mut left) = (LiveState { cost: from.cost + cost, stack, ..from }, all);
                let swept = if cost > 0 { self.segment(ops, &mut clean, &mut left, tidy, base).ok() } else { None };
                let swept: Vec<State> = swept.into_iter().flatten().filter(|s| !sunk(s, &left)).collect();
                if !swept.is_empty() {
                    self.steps += instructions(&bytes);
                    self.code.extend(bytes);
                    (beam, at, *need) = (swept, clean, left);
                }
            }
        }
        let owed = |s: &State| if self.settles { crate::codegen::beam::debt(&s.stack, need, &[], false) } else { 0 };
        let best = beam.iter().min_by_key(|s| s.cost + owed(s)).ok_or_else(|| LayoutError::StackDepth("empty segment schedule".into()))?;
        if base < self.opt.kept_from {
            for &(v, slot) in &best.mem {
                let addr = MemoryMap::slot(base, slot as usize);
                at.parked.insert(v, addr);
                self.park_slots = self.park_slots.max((addr - self.park_from) / 32 + 1);
            }
            if best.top > 0 {
                self.inner_end = self.inner_end.max(MemoryMap::slot(base, best.top as usize));
            }
        } else {
            (at.mem, self.mem_top) = (best.mem.clone(), best.top);
        }
        // Only record the winning state's reloads, after any sweep.
        if matches!(self.low.ops.get(self.here), Some(LOp::Effect(crate::graph::Effect::Next(_), ..))) {
            at.restored = best.code.as_ref().map_or(0, |c| c.restored);
        }
        self.keep_below(ops, best.below);
        let saved = self.append(best);
        let next = LiveState { stack: best.stack.clone(), cost: at.cost + best.cost - saved, ..at };
        next.debug_assert_invariants();
        Ok(next)
    }

    /// Schedule `ops` from `at`, then swaps and pops to a layout `done` accepts:
    /// of the schedules the search ends with, the cheapest once it is there,
    /// which need not be the cheapest before.
    pub(super) fn run_to(&mut self, ops: &[Op], mut at: LiveState, need: &mut Vec<u32>, done: impl Fn(&[u32]) -> bool, toward: Option<&[u32]>) -> Result<LiveState, LayoutError> {
        if ops.is_empty() {
            return self.settle(at, need, done, toward);
        }
        let (from, all) = (at.clone(), need.clone());
        let beam = self.segment(ops, &mut at, need, false, self.opt.kept_from)?;
        // The cheapest before goes first and stays unless another is cheaper there.
        let first = beam.iter().min_by_key(|s| s.cost).ok_or_else(|| LayoutError::StackDepth("empty segment schedule".into()))?;
        let mut best: Option<(u32, &State, Vec<u32>, Vec<u8>)> = None;
        for state in std::iter::once(first).chain(&beam) {
            let route = if self.in_body && self.body_opt.places > 0 {
                toward.and_then(|target| {
                    if self.opt.bounded_joins {
                        if let Some(route) = cycle_order(&state.stack, target) { return Some(route); }
                    }
                    restore_order(&state.stack, target)
                }).filter(|(stack, ..)| done(stack))
            } else {
                self.dropping_first(&state.stack, need, &done, toward)
            };
            let Some((stack, cost, bytes)) = route else { continue };
            if best.as_ref().is_none_or(|b| state.cost + cost < b.0) {
                best = Some((state.cost + cost, state, stack, bytes));
            }
        }
        if best.is_none() && self.opt.places > 0 && !self.asides.contains_key(&self.here) {
            if let Some(target) = toward.filter(|t| done(t)) {
                for state in &beam {
                    if !state.mem.is_empty() { continue; }
                    if let Some((cost, bytes)) = self.restack(&state.stack, target.iter().copied(), &[], &[]) {
                        if best.as_ref().is_none_or(|b| state.cost + cost < b.0) {
                            best = Some((state.cost + cost, state, target.to_vec(), bytes));
                        }
                    }
                }
                if let Some((_, state, ..)) = best {
                    self.mem_top = self.mem_top.max(state.stack.len() as u16);
                }
            }
        }
        if best.is_none() && self.opt.mends && !self.local {
            *need = all;
            let at = self.run(ops, from, need)?;
            return self.settle(at, need, done, toward);
        }
        let (cost, state, stack, moves) = best.ok_or_else(|| LayoutError::StackDepth("no swaps and pops reach the required stack after a segment".into()))?;
        (at.mem, self.mem_top) = (state.mem.clone(), self.mem_top.max(state.top));
        self.keep_below(ops, state.below);
        let cost = cost - self.append_to(state, &moves);
        let next = LiveState { stack, cost: at.cost + cost, ..at };
        next.debug_assert_invariants();
        Ok(next)
    }

    /// The buffer that `start` opens has to start at `base` or higher.
    pub(super) fn raise(&mut self, start: usize, base: usize) {
        let least = self.least.entry(start).or_insert(0);
        *least = base.max(*least);
    }

    /// Notes that the first `below` places held words over a buffer of `ops`. Where
    /// one opens, all that this path has kept so far has to lie below it.
    fn keep_below(&mut self, ops: &[Op], below: u16) {
        if below == 0 { return; }
        for (buffer, opens) in ops.iter().filter_map(|op| op.traits).flat_map(|t| [(t.buffer, false), (t.opens, true)]) {
            let Some(start) = buffer.map(|buffer| buffer.start as usize) else { continue };
            let lead = self.buffers.get(&start).map_or(0, |buffer| buffer.lead);
            let places = if opens { self.crossed.insert(start); self.mem_top } else { below };
            self.raise(start, MemoryMap::slot(self.opt.kept_from, usize::from(places)) + lead);
        }
    }

    // Freeze the common prefix and construct a reachable suffix using
    // only POP, SWAP, DUP and immediate loads. Each settled slot stays
    // put, so no search over permutations is necessary.
    pub(super) fn permute(&self, start: &[u32], wanted: &[u32], keep: usize, imms: &[U256], places: &[Option<usize>]) -> Option<(u32,Vec<u8>)> {
        if start.len().max(wanted.len()) - keep > 17 { return None; }
        let mut stack = start.to_vec();
        let mut bytes = Vec::new();
        let mut cost = 0;
        let swap = |stack: &mut [u32], i: usize, bytes: &mut Vec<u8>, cost: &mut u32| {
            let top = stack.len()-1;
            if i != top {
                stack.swap(i,top);
                bytes.push(0x8f + (top-i) as u8);
                *cost += 3;
            }
        };
        let mut i = keep;
        while i < stack.len() {
            let v = stack[i];
            if stack[keep..=i].iter().filter(|&&x| x == v).count() > wanted[keep..].iter().filter(|&&x| x == v).count() {
                swap(&mut stack,i,&mut bytes,&mut cost);
                stack.pop();
                bytes.push(0x50);
                cost += 2;
            } else { i += 1; }
        }
        for (i,&v) in wanted.iter().enumerate().skip(keep) {
            if stack[keep..].iter().filter(|&&x| x == v).count() >= wanted[keep..=i].iter().filter(|&&x| x == v).count() { continue; }
            if let Some(d) = stack.iter().rev().take(16).position(|&x| x == v) {
                bytes.push(0x80 + d as u8);
                cost += 3;
            } else if v & IMM != 0 {
                let j = (v & !IMM) as usize;
                if let Some(Some(addr)) = places.get(j) {
                    bytes.extend(push_bytes(U256::from(*addr)));
                    bytes.push(0x51);
                    cost += 6;
                } else {
                    let (push, gas) = push_const(*imms.get(j)?, (!self.opt.objects).then_some(if self.in_body { self.body_opt.runs } else { self.opt.runs }), self.opt.small);
                    bytes.extend(push);
                    cost += gas;
                }
            } else { return None; }
            stack.push(v);
        }
        for (i,&v) in wanted.iter().enumerate().skip(keep) {
            if stack[i] == v { continue; }
            let j = stack.iter().rposition(|&x| x == v)?;
            if j <= i { return None; }
            swap(&mut stack,j,&mut bytes,&mut cost);
            swap(&mut stack,i,&mut bytes,&mut cost);
        }
        (stack == wanted).then_some((cost,bytes))
    }

    pub(super) fn restack(&self, start: &[u32], wanted: impl Iterator<Item=u32>, imms: &[U256], places: &[Option<usize>]) -> Option<(u32, Vec<u8>)> {
        let wanted: Vec<_> = wanted.collect();
        if self.opt.max_moves < 4 {
            let keep = start.iter().zip(&wanted).take_while(|(x,y)| x == y).count();
            if let Some(path) = self.permute(start, &wanted, keep, imms, places) { return Some(path); }
        }
        MemoryMap::restack(self.opt.kept_from, start, &wanted, imms, places)
    }

    /// Swaps and pops from `at` to a layout `done` accepts.
    pub(super) fn settle(&mut self, at: LiveState, need: &[u32], done: impl Fn(&[u32]) -> bool, toward: Option<&[u32]>) -> Result<LiveState, LayoutError> {
        let (stack, cost, bytes) = self.or_by_memory(at.stack.len(), |e| e.way(&at, need, &done, toward))?;
        self.steps += instructions(&bytes);
        self.code.extend(bytes);
        let next = LiveState { stack, cost: at.cost + cost, ..at };
        next.debug_assert_invariants();
        Ok(next)
    }

    fn way(&mut self, at: &LiveState, need: &[u32], done: &dyn Fn(&[u32]) -> bool, toward: Option<&[u32]>) -> Result<(Vec<u32>, u32, Vec<u8>), LayoutError> {
        self.dropping_first(&at.stack, need, &done, toward).or_else(|| {
            if self.opt.places == 0 || !at.mem.is_empty() { return None; }
            let target = toward.map(Vec::from).unwrap_or_else(|| at.stack.iter().enumerate()
                .filter_map(|(i,&v)| (v & IMM == 0 && need[v as usize] > 0 && !at.stack[..i].contains(&v)).then_some(v)).collect());
            if !done(&target) { return None; }
            if let Some(free) = self.asides.get(&self.here) {
                // Builder excludes permanent constants for every operation.
                // Only path-dependent parking remains to be filtered here.
                debug_assert!(self.pool.values().all(|p| free.iter().all(|a| p.abs_diff(*a) >= 32)));
                // A failed local spill schedule may need the same permutation
                // even when the caller has no crowded loop of its own.
                let slots: Vec<_>;
                let free = if at.parked.is_empty() { &free[..] } else {
                    slots = free.iter().copied().filter(|addr| !at.parked.values().any(|v| v == addr)).collect();
                    &slots[..]
                };
                let (cost, bytes, slots) = dug_out(&at.stack, &target, |i| free.get(i).copied())?;
                let end = free[..slots].last().map_or(0, |last| last + 32);
                self.inner_end = self.inner_end.max(end);
                if let Some(buffer) = self.buffers.get(&self.here) { self.raise(buffer.start, end + buffer.lead); }
                return Some((target, cost, bytes));
            }
            let whole = self.restack(&at.stack, target.iter().copied(), &[], &[]).map(|(cost, bytes)| (cost, bytes, at.stack.len()));
            let part = if self.opt.mends { dug_out(&at.stack, &target, |i| Some(MemoryMap::slot(self.opt.kept_from, i))) } else { None };
            let (cost, bytes, slots) = whole.into_iter().chain(part).min_by_key(|(cost, bytes, _)| (*cost, bytes.len()))?;
            self.mem_top = self.mem_top.max(slots as u16);
            Some((target, cost, bytes))
        }).or_else(|| {
            // The search has a limit. The layout may still be one permutation away.
            turned(&at.stack, need, toward?).filter(|(stack, ..)| done(stack))
        }).ok_or_else(|| LayoutError::StackDepth(format!("no swaps and pops reach the required layout from {} slots (local {}, body {}, target {:?})", at.stack.len(), self.local, self.in_body, toward.map(|v| v.len()))))
    }

    /// `settle`; but where arrays are kept, the length of one no test
    /// reads lies dead under a state, in what a loop left and in what a
    /// function was given, so several copies at once are dead and too
    /// far apart for the search, which then fails after all its work:
    /// five or more, or three in a stack of twelve, are dropped first,
    /// one at a time, and the search starts from what is left. Fewer are
    /// left to the search, which drops them for less where it ends.
    /// Where the layout to come to is known whole (`toward`: where the
    /// sides of a branch meet, where a turn ends), the copies are also
    /// dropped toward it (`cleared_toward`), and the cheaper of the two
    /// is kept.
    pub(super) fn dropping_first(&self, start: &[u32], need: &[u32], done: &impl Fn(&[u32]) -> bool, toward: Option<&[u32]>) -> Option<(Vec<u32>, u32, Vec<u8>)> {
        let bounded = self.opt.bounded_joins && start.len() > 7 || self.opt.mends && start.len() > 17;
        if self.local || bounded {
            let (clean, spent, mut code) = cleared(start, need);
            if done(&clean) { return Some((clean, spent, code)); }
            if let Some((stack, cost, bytes)) = toward.and_then(|t| {
                let usual = restore_order(&clean, t);
                if self.ordered {
                    if let Some(cycle) = cycle_order(&clean, t) {
                        if usual.as_ref().is_none_or(|x| cycle.1 < x.1) { return Some(cycle); }
                    }
                }
                usual
            }).filter(|(s, ..)| done(s)) {
                code.extend(bytes);
                return Some((stack, spent + cost, code));
            }
            // A long frame can have factorially many permutations.
            // Use the caller's deterministic restack in bounded mode.
            if bounded || self.opt.max_moves < 4 && start.len() > 7 { return None; }
        }
        let dead = (0..start.len()).filter(|&at| start[at] & IMM == 0 && (need[start[at] as usize] == 0 || start[..at].contains(&start[at]))).count();
        if self.arrays && (dead >= 5 || dead >= 3 && start.len() >= 12) {
            let then = |(stack, cost, mut bytes): (Vec<u32>, u32, Vec<u8>)| {
                let (stack, more, rest) = settle_search(&stack, need, done, 400_000)?;
                bytes.extend(rest);
                Some((stack, cost + more, bytes))
            };
            // No search where its answer is known: the two the same, or
            // the one already there for no more than the other's drops.
            let plain = cleared(start, need);
            let aimed = toward.map(|layout| cleared_toward(start, need, layout)).filter(|aimed| *aimed != plain);
            if let Some(aimed) = aimed.as_ref().filter(|aimed| aimed.1 <= plain.1 && done(&aimed.0)) {
                return Some(aimed.clone());
            }
            let (plain, aimed) = (then(plain), aimed.and_then(then));
            match (plain, aimed) {
                (Some(plain), Some(aimed)) => return Some(if aimed.1 < plain.1 { aimed } else { plain }),
                (Some(found), None) | (None, Some(found)) => return Some(found),
                (None, None) => {}
            }
        }
        settle(start, need, done)
    }
}
