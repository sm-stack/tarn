//! Schedule straight runs of pure instructions and optional memory reads.
//! Writes delimit pure runs. A separate pass can stage closed-call inputs.
//! Value names belong to the stack search. Witnesses stay with their ops.
use super::structured::arm_cache::Uses;
use super::{objective::Residency, run_with, Op, Options, State, IMM};
use std::cmp::Reverse;
use std::collections::HashMap;

// Accept precisely MLOAD or a single PUSH immediately followed by MLOAD.
// Do not classify a compound instruction by its last byte alone.
fn read(op: &Op) -> bool {
    match &op.tail[..] {
        [0x51] => true,
        [push @ 0x5f..=0x7f, data @ .., 0x51] => data.len() == usize::from(push - 0x5f),
        _ => false,
    }
}

pub(super) fn movable(op: &Op, reads: bool) -> bool {
    if op.result.is_none() || op.call.is_some() || !op.more.is_empty()
        || op.places.iter().any(Option::is_some) {
        return false;
    }
    // An optional load can move within a straight read-only run, never
    // across a branch or store. Only accept the exact instruction shapes.
    if read(op) {
        return reads && op.traits.is_none_or(|t| t.writes == super::MemDomain::NONE && t.buffer.is_none()
            && t.cost == super::CostClass::O1);
    }
    if let Some(t) = op.traits {
        // Only a single instruction. A fused tail may have extra effects.
        return t.speculatable && t.cost == super::CostClass::O1 && op.tail.len() == 1;
    }
    // Synthetic counter increments, calldata loads and short literals.
    match &op.tail[..] {
        [0x01 | 0x35] => true,
        [0x5f] | [0x60, _] | [0x61, _, _] => reads,
        _ => false,
    }
}

// Sethi-Ullman counts on the DAG. Only charge a shared predecessor
// once per instruction. Emit it once, on the first visit. The order of
// independent roots follows the original order of their consumers.
fn order(run: &[Op]) -> Vec<usize> {
    let mut made = HashMap::new();
    let mut children = Vec::new();
    let mut demand = Vec::new();
    let mut last = vec![0; run.len()];
    for (i, op) in run.iter().enumerate() {
        let mut inputs = Vec::new();
        for v in op.values() {
            if let Some(&j) = made.get(&v) {
                last[j] = i;
                if !inputs.contains(&j) {
                    inputs.push(j);
                }
            }
        }
        inputs.sort_by_key(|&j| Reverse(demand[j]));
        let peak = inputs
            .iter()
            .enumerate()
            .map(|(k, &j)| k + demand[j])
            .max()
            .unwrap_or(0);
        demand.push(peak.max(op.req.len()).max(1));
        children.push(inputs);
        made.insert(op.result.unwrap(), i);
    }
    let mut result = Vec::with_capacity(run.len());
    let mut seen = vec![false; run.len()];
    let mut todo = Vec::new();
    for root in 0..run.len() {
        if last[root] != 0 {
            continue;
        }
        todo.push((root, false));
        while let Some((i, done)) = todo.pop() {
            if done {
                result.push(i);
            } else if !seen[i] {
                seen[i] = true;
                todo.push((i, true));
                // For small ADDMOD and MULMOD trees, leave surviving
                // values below the dying modulus and its pair. A final
                // DUP can then supply a reused operand. Keep the ordinary
                // demand ordering for binary operations and deeper trees.
                if run[i].commutes && run[i].req.len() == 3 && children[i].iter().all(|&j| demand[j] <= 2) {
                    let modulus = Some(run[i].req[0]);
                    children[i].sort_by_key(|&j| (last[j] == i, last[j] == i && run[j].result != modulus, Reverse(demand[j])));
                } else {
                    children[i].sort_by_key(|&j| (Reverse(demand[j]), last[j] == i));
                }
                todo.extend(children[i].iter().rev().map(|&j| (j, false)));
            }
        }
    }
    result
}

/// A ready instruction has no uncomputed inputs. Prefer the one that
/// retires the most live words. A word used twice by one instruction
/// retires once, and a read beyond the run keeps it live. Source order
/// breaks ties. A value can change a ready reader's score only once.
fn release_first(run: &[Op], need: &[u32]) -> Option<Vec<usize>> {
    use std::collections::{BinaryHeap, HashSet};
    let mut made = HashSet::new();
    let mut readers = HashMap::<u32, Vec<usize>>::new();
    let mut pending = vec![0; run.len()];
    let mut score = vec![0; run.len()];
    for (i, op) in run.iter().enumerate() {
        for v in op.values() {
            let uses = readers.entry(v).or_default();
            if uses.last() != Some(&i) && made.contains(&v) { pending[i] += 1; }
            uses.push(i);
        }
        let id = op.result?;
        if readers.contains_key(&id) || !made.insert(id) { return None; }
    }
    let mut ready = BinaryHeap::new();
    let mut left = HashMap::new();
    for (&v, uses) in &mut readers {
        let local = uses.len() == need[v as usize] as usize;
        uses.dedup();
        if local {
            if uses.len() == 1 { score[uses[0]] += 1; }
            // XOR out each completed reader. When one remains the
            // accumulator is its index, without rescanning the fanout.
            left.insert(v, (uses.len(), uses.iter().fold(0, |a, &b| a ^ b)));
        }
    }
    for (i, &deps) in pending.iter().enumerate() {
        if deps == 0 { ready.push((score[i], Reverse(i))); }
    }
    let mut order = Vec::with_capacity(run.len());
    while let Some((rank, Reverse(i))) = ready.pop() {
        if rank != score[i] { continue; }
        order.push(i);
        let op = &run[i];
        for (k, &v) in op.req.iter().enumerate() {
            if op.req[..k].contains(&v) { continue; }
            if let Some((count, last)) = left.get_mut(&v) {
                *count -= 1;
                *last ^= i;
                if *count == 1 {
                    score[*last] += 1;
                    if pending[*last] == 0 { ready.push((score[*last], Reverse(*last))); }
                }
            }
        }
        for &j in readers.get(&op.result?).into_iter().flatten() {
            pending[j] -= 1;
            if pending[j] == 0 { ready.push((score[j], Reverse(j))); }
        }
    }
    (order.len() == run.len()).then_some(order)
}

/// Only move an input store identified by the lowerer. The two call
/// forms use different bases. Keep the exact address computed for each.
pub(super) fn input_word(op: &Op) -> Option<(u32, usize)> {
    let [value, dest] = op.req[..] else { return None };
    let t = op.traits?;
    if t.cost != super::CostClass::Dynamic
        || !t.writes.intersects(super::MemDomain::PRECOMPILE_SCRATCH)
        || t.buffer.is_some() || t.opens.is_some()
        || op.tail != [0x52] || op.result.is_some() || op.call.is_some() || op.wit.is_some()
        || op.places.iter().any(Option::is_some) || dest & IMM == 0 { return None; }
    let addr: usize = (*op.imms.get((dest & !IMM) as usize)?).try_into().ok()?;
    addr.is_multiple_of(32).then_some((value, addr))
}

/// End the stack live range at the producer. Cross only pure instructions
/// and disjoint input words. Any load, call or buffer boundary stops us.
pub(super) fn stage_inputs(plan: &mut [Op]) -> bool {
    let mut changed = false;
    for i in 0..plan.len() {
        let Some((v, addr)) = input_word(&plan[i]) else { continue };
        if v & IMM != 0 { continue; }
        let mut to = i;
        while to > 0 {
            let prev = &plan[to - 1];
            if prev.result == Some(v) || prev.traits.is_some_and(|t| t.buffer.is_some() || t.opens.is_some()) { break; }
            if !movable(prev, false) && input_word(prev).is_none_or(|(_, at)| at == addr) { break; }
            to -= 1;
        }
        if to < i {
            plan[to..=i].rotate_right(1);
            changed = true;
        }
    }
    changed
}

// Split a long live range by redoing one cheap instruction. Its input
// must already be live at the later use. Give the *early* copy a local
// number so the last copy still supplies all uses beyond this segment.
fn split(run: &mut [Op], names: &mut Vec<u32>, first: usize, out: &mut Vec<Op>, opt: &Options) {
    let mut uses: HashMap<u32, Vec<usize>> = HashMap::new();
    for (i, op) in run.iter().enumerate() {
        for v in op.values() {
            uses.entry(v).or_default().push(i);
        }
    }
    let mut before = vec![vec![]; run.len()];
    for i in 0..run.len() {
        let op = &run[i];
        let v = op.result.unwrap();
        let Some(reads) = uses.get(&v) else { continue };
        let price = Residency(opt);
        if read(op)
            || op.call.is_some()
            || op.values().any(|a| a as usize >= first)
            || op.values().count() > 1
            || price.make(op) > price.spill(opt.kept_from, 1)
        {
            continue;
        }
        let Some(pair) = reads.windows(2).max_by_key(|p| p[1] - p[0]) else {
            continue;
        };
        let at = pair[1];
        if at - pair[0] < 12
            || !op
                .values()
                .all(|a| uses.get(&a).is_some_and(|r| r.last() >= Some(&at)))
        {
            continue;
        }
        let early = (first + names.len()) as u32;
        names.push(v);
        before[at].push(op.clone());
        run[i].result = Some(early);
        for &j in reads.iter().take_while(|&&j| j < at) {
            for x in &mut run[j].req {
                if *x == v {
                    *x = early;
                }
            }
        }
    }
    for (mut extra, op) in before.into_iter().zip(run) {
        out.append(&mut extra);
        out.push(op.clone());
    }
}

fn scheduled(
    ops: &[Op],
    beam: Vec<State>,
    need: &mut Vec<u32>,
    p: u32,
    opt: &Options,
    tidy: bool,
) -> Result<Vec<State>, String> {
    let mut plan = Vec::with_capacity(ops.len());
    let first = need.len();
    let mut names = Vec::new();
    let pure = |op: &Op| movable(op, opt.read_schedule);
    for run in ops.chunk_by(|a, b| pure(a) == pure(b)) {
        if run.len() < 3 || !pure(&run[0]) {
            plan.extend_from_slice(run);
            continue;
        }
        let mut sorted: Vec<_> = order(run).into_iter().map(|i| run[i].clone()).collect();
        if run.len() >= 14 && (opt.remat || Uses::needs_remat()) {
            // A long run only depends on remat if split actually makes
            // another copy. Probe on a scratch plan when it is disabled.
            let before = names.len();
            if opt.remat {
                split(&mut sorted, &mut names, first, &mut plan, opt);
            } else {
                split(&mut sorted.clone(), &mut names, first, &mut Vec::new(), opt);
                plan.append(&mut sorted);
            }
            if names.len() != before {
                Uses::remat();
                if !opt.remat { names.truncate(before); }
            }
        } else {
            plan.append(&mut sorted);
        }
    }
    let mut counts = need.clone();
    counts.resize(first + names.len(), 0);
    for v in ops.iter().flat_map(Op::values) {
        counts[v as usize] -= 1;
    }
    for v in plan.iter().flat_map(Op::values) {
        counts[v as usize] += 1;
    }
    let mut states = run_with(
        &plan,
        beam,
        &mut counts,
        p,
        &Options {
            pressure: false,
            ..*opt
        },
        tidy,
    )?;
    // Dead copies may remain below the live stack. They denote the
    // original value and no spill slot survives its last read.
    for v in states.iter_mut().flat_map(|s| &mut s.stack) {
        if *v & IMM == 0 && *v as usize >= first {
            *v = names[*v as usize - first];
        }
    }
    counts.truncate(first);
    *need = counts;
    Ok(states)
}

/// Keep the ordinary order as a fallback. Only try to release words
/// earlier where a spill was needed or a closed call can take them now.
/// The trial has the same outer limit and at most one more beam's work.
pub(super) fn schedule(
    ops: &[Op], beam: Vec<State>, need: &mut Vec<u32>, p: u32, opt: &Options, tidy: bool,
) -> Result<Vec<State>, String> {
    use super::work_done;
    let closed = ops.iter().any(|op| input_word(op).is_some());
    if !closed && opt.places == 0 { return scheduled(ops, beam, need, p, opt, tidy); }
    let mut left = need.clone();
    let start = work_done();
    // A failed beam triggers frame-wide spill recovery. Replacing it
    // locally can suppress a cheaper layout of the entire frame.
    let mut states = scheduled(ops, beam.clone(), need, p, opt, tidy)?;
    let spent = work_done().saturating_sub(start);
    if work_done() >= opt.limit || !closed && states.iter().all(|s| s.top == 0) {
        return Ok(states);
    }

    let mut plan = Vec::with_capacity(ops.len());
    let mut changed = false;
    let pure = |op: &Op| movable(op, opt.read_schedule);
    for run in ops.chunk_by(|a, b| pure(a) == pure(b)) {
        let order = (run.len() >= 2 && pure(&run[0])).then(|| release_first(run, &left)).flatten();
        if let Some(order) = order {
            changed |= order.iter().copied().ne(0..run.len());
            plan.extend(order.into_iter().map(|i| run[i].clone()));
        } else {
            plan.extend_from_slice(run);
        }
        for v in run.iter().flat_map(Op::values) { left[v as usize] -= 1; }
    }
    if closed { changed |= stage_inputs(&mut plan); }
    if !changed && opt.places == 0 { return Ok(states); }
    let trial = Options {
        pressure: false,
        // Change one decision per trial. For a new order retain the
        // ordinary eviction policy, so a different victim cannot hide
        // the gain. If the order is unchanged, vary the victim instead.
        price_spills: !changed,
        limit: opt.limit.min(work_done().saturating_add(spent)),
        ..*opt
    };
    for v in plan.iter().flat_map(Op::values) { left[v as usize] += 1; }
    let Ok(other) = run_with(&plan, beam, &mut left, p, &trial, tidy) else { return Ok(states) };
    if work_done() > trial.limit { return Ok(states); }
    debug_assert_eq!(*need, left);
    let price = Residency(opt);
    // The beam charges the emitted tail (including mandatory table
    // reads), any rematerialized operands, and the actual spill traffic.
    let rank = |s: &State| (price.price(s.byte_len(), s.cost.into()), s.cost, s.top);
    // A cheaper prefix must not make the continuation more expensive.
    // Retain the exit layouts and order the caller already searched.
    for old in &mut states {
        if let Some(candidate) = other.iter().filter(|s|
            s.cost <= old.cost && s.top <= old.top && s.below <= old.below
                && s.stack == old.stack && s.mem == old.mem
        ).min_by_key(|s| rank(s)) {
            if rank(candidate) < rank(old) { *old = candidate.clone(); }
        }
    }
    Ok(states)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn op(id: u32, req: &[u32]) -> Op {
        Op {
            req: req.to_vec(),
            imms: vec![],
            commutes: true,
            result: Some(id),
            tail: vec![1],
            gas: 3,
            wit: Some(id),
            places: vec![],
            more: vec![],
            traits: None,
            call: None,
        }
    }

    #[test]
    fn visits_the_larger_subtree_first_and_shares_a_predecessor() {
        let ops = [
            op(3, &[0, 1]),
            op(4, &[0, 2]),
            op(5, &[1, 2]),
            op(6, &[4, 5]),
            op(7, &[3, 6]),
            op(8, &[7, 4]),
        ];
        assert_eq!(order(&ops), [1, 2, 3, 0, 4, 5]);
        let mut load = op(9, &[0]);
        load.tail = vec![0x51];
        assert!(!movable(&load, false));
        assert!(movable(&load, true));
        load.tail = vec![0x35];
        assert!(movable(&load, true));
        load.places.push(Some(0));
        assert!(!movable(&load, true));
    }

    #[test]
    fn a_live_operand_stays_below_the_modulus_and_its_dying_partner() {
        let ops = [op(3, &[0]), op(4, &[1]), op(5, &[1, 2]), op(6, &[3, 4, 5]), op(7, &[6, 4])];
        assert_eq!(order(&ops), [1, 0, 2, 3, 4]);
        assert_eq!(order(&ops[..4]), [0, 2, 1, 3]);
    }

    #[test]
    fn source_effects_survive_a_simple_encoded_tail() {
        use crate::lower::LOp;
        let mut instruction = op(2, &[0, 1]);
        for source in [LOp::WExp(0, 1), LOp::Reserve(0, 1), LOp::HashMem(0, 1)] {
            instruction.traits = Some(source.traits());
            assert!(!movable(&instruction, true));
        }
        instruction.traits = Some(LOp::WAdd(0, 1).traits());
        assert!(movable(&instruction, false));
    }

    #[test]
    fn read_schedule_moves_a_load_with_its_users_but_stops_at_effects() {
        let mut load = op(4, &[]);
        load.tail = vec![0x61, 0x01, 0x00, 0x51];
        let ops = [op(3, &[0]), load.clone(), op(5, &[4, 2]), op(6, &[3, 5])];
        assert!(ops.iter().all(|op| movable(op, true)));
        assert_eq!(order(&ops), [1, 2, 0, 3]);
        for tail in [vec![0x52], vec![0x20], vec![0xfa], vec![0x52, 0x51], vec![0x60, 0, 0x51, 0x51]] {
            load.tail = tail;
            assert!(!movable(&load, true));
        }
    }

    #[test]
    fn a_load_keeps_its_side_of_every_store_where_words_lie_too_deep() {
        // Arrange: 16 words on the stack, each its own number, and one that is
        // loaded and stays, so that no DUP reaches the deepest one after it.
        // Memory has 0x40 at 0 and 0x60 at 32.
        let imm = |id: Option<u32>, req: Vec<u32>, at: usize, tail: u8| Op {
            req, imms: vec![at.try_into().unwrap()], commutes: false, result: id, tail: vec![tail], wit: None, ..op(0, &[])
        };
        let load = |id: u32, at: usize| imm(Some(id), vec![IMM], at, 0x51);
        let store = |v: u32, at: usize| imm(None, vec![v, IMM], at, 0x52);
        let plans = [
            vec![store(2, 0), load(20, 0), store(20, 64), store(1, 96)],
            vec![load(20, 0), store(20, 64), store(1, 0)],
            vec![load(20, 0), store(20, 64), store(1, 16)],
            vec![load(20, 0), store(20, 64), load(21, 32), store(21, 0), store(1, 128)],
        ];
        for plan in plans {
            // The memory as the plan says, one operation after another.
            let mut memory = vec![0u8; 192];
            (memory[31], memory[63]) = (0x40, 0x60);
            let mut loaded = HashMap::new();
            for op in &plan {
                let at: usize = op.imms[0].try_into().unwrap();
                match op.result {
                    Some(id) => { loaded.insert(id, memory[at..at + 32].to_vec()); }
                    None => {
                        let v = op.req[0];
                        let word = loaded.get(&v).cloned().unwrap_or_else(|| [vec![0; 31], vec![v as u8]].concat());
                        memory[at..at + 32].copy_from_slice(&word);
                    }
                }
            }
            for read_schedule in [false, true] {
                let mut need = vec![1; 22];
                plan.iter().flat_map(Op::values).for_each(|v| need[v as usize] += 1);
                let start = State { stack: (1..17).collect(), cost: 0, code: None, mem: Vec::new(), top: 0, below: 0 };
                let opt = Options { read_schedule, sweep: true, ..Options::default() };

                // Act
                let states = schedule(&plan, vec![start], &mut need, u32::MAX, &opt, false).unwrap();

                // Assert
                for state in states {
                    let mut code = vec![0x60, 0x40, 0x5f, 0x52, 0x60, 0x60, 0x60, 0x20, 0x52];
                    code.extend((1..17).flat_map(|v| [0x60, v]));
                    code.extend(state.bytes());
                    code.extend([0x60, 192, 0x5f, 0xf3]);
                    let out = evmrun::World::new(&code).call(&[]);
                    assert_eq!(out.output, memory);
                }
            }
        }
    }

    #[test]
    fn rematerialize_a_small_push_but_never_a_read() {
        let mut ops = vec![op(0, &[]), op(1, &[IMM]), op(2, &[0, 1])];
        ops[0].tail = vec![0x60, 7];
        ops[1].tail = vec![0x51];
        ops.extend((3..16).map(|i| op(i, &[i - 1])));
        ops.push(op(16, &[0, 1]));
        assert!(ops.iter().all(|op| movable(op, true)));
        let (mut names, mut plan) = (vec![], vec![]);
        split(&mut ops, &mut names, 17, &mut plan, &Options::default());
        assert_eq!(names, [0]);
        assert_eq!(plan.iter().filter(|op| read(op)).count(), 1);
        assert_eq!(plan[16].tail, [0x60, 7]);
    }

    #[test]
    fn rematerialize_only_across_a_gap_with_live_inputs() {
        let mut ops = vec![op(2, &[0]), op(3, &[1]), op(4, &[2, 3])];
        ops.extend((5..18).map(|i| op(i, &[i - 1, 0])));
        ops.extend([op(18, &[2, 3]), op(19, &[0, 18])]);
        let (mut names, mut plan) = (vec![], vec![]);
        split(&mut ops, &mut names, 20, &mut plan, &Options::default());
        assert_eq!(names, [2]);
        assert_eq!(plan[0].result, Some(20));
        assert_eq!(plan[2].req, [20, 3]);
        assert_eq!(plan[16].wit, Some(2));
        assert_eq!(plan[17].req, [2, 3]);
    }

    #[test]
    fn release_first_counts_the_last_reader_once_and_respects_dependencies() {
        let ops = [op(4, &[0, 1]), op(5, &[2, 3]), op(6, &[4, 0]), op(7, &[5, 5])];
        // 0 survives the first addition, and 5 is consumed twice at once.
        assert_eq!(release_first(&ops, &[2, 1, 1, 1, 1, 2, 1, 1]).unwrap(), [1, 0, 2, 3]);
        // A use of 2 beyond the run makes the first two additions tie.
        assert_eq!(release_first(&ops, &[2, 1, 2, 1, 1, 2, 1, 1]).unwrap(), [0, 2, 1, 3]);
        assert!(release_first(&[op(3, &[4]), op(4, &[1])], &[0, 1, 0, 1, 1]).is_none());
    }

    fn input(v: u32, at: u32) -> Op {
        let mut traits = crate::lower::LOp::WAdd(0, 1).traits();
        traits.cost = super::super::CostClass::Dynamic;
        traits.writes = super::super::MemDomain::PRECOMPILE_SCRATCH;
        Op {
            result: None, wit: None, traits: Some(traits), imms: vec![at.try_into().unwrap()],
            commutes: false, tail: vec![0x52], ..op(0, &[v, IMM])
        }
    }

    #[test]
    fn a_budgeted_schedule_can_store_each_sum_as_it_is_made() {
        let ops = [op(4, &[2, 3]), op(5, &[0, 1]), input(4, 0), input(5, 32)];
        let start = State { stack: vec![0, 1, 2, 3], cost: 0, code: None, mem: vec![], top: 0, below: 0 };
        let opt = Options { pressure: true, ..Options::default() };
        let mut need = vec![1; 6];
        let (ordinary, work) = super::super::worked(||
            scheduled(&ops, vec![start.clone()], &mut need.clone(), u32::MAX, &opt, true).unwrap());
        let run = |limit, need: &mut Vec<u32>| super::super::worked(||
            schedule(&ops, vec![start.clone()], need, u32::MAX, &Options { limit, ..opt }, true).unwrap());
        let (bounded, _) = run(work, &mut need.clone());
        assert_eq!(bounded[0].bytes(), ordinary[0].bytes());
        let (chosen, _) = run(u64::MAX, &mut need);
        assert_eq!(need, [0; 6]);
        assert!(chosen[0].cost < ordinary[0].cost);
        assert_eq!(chosen[0].bytes(), [1, 0x5f, 0x52, 1, 0x60, 32, 0x52]);
    }

    #[test]
    fn staging_a_closed_call_stops_at_a_memory_read() {
        let (tail, kind) = super::super::closed_call(2, 2);
        let mut call = Op { tail, ..op(6, &[]) };
        call.relocate(kind, 0, call.tail.len());
        let mut plan = vec![op(3, &[1, 2]), op(4, &[1, 2]), input(3, 0), input(4, 32), call];
        assert!(stage_inputs(&mut plan));
        assert_eq!(plan[1].req, [3, IMM]);
        assert_eq!(plan[3].req, [4, IMM]);
        let load = Op { tail: vec![0x51], ..op(5, &[1]) };
        plan.insert(1, load);
        assert!(!stage_inputs(&mut plan));
        assert_eq!(plan[1].result, Some(5));
    }
}
