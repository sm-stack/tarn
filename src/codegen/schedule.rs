//! Schedule straight runs of pure instructions and optional memory reads.
//! Writes, compound operations, calls and control always delimit runs.
//! Value names belong to the stack search. Witnesses stay with their ops.
use super::{run_with, Op, Options, State, IMM};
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

// Split a long live range by redoing one cheap instruction. Its input
// must already be live at the later use. Give the *early* copy a local
// number so the last copy still supplies all uses beyond this segment.
fn split(run: &mut [Op], names: &mut Vec<u32>, first: usize, out: &mut Vec<Op>) {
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
        if read(op)
            || op.values().any(|a| a as usize >= first)
            || op.gas > 3
            || op.values().count() > 1
            || op.imms.iter().any(|c| c.byte_len() > 2)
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

pub(super) fn schedule(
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
        if opt.remat && run.len() >= 14 {
            split(&mut sorted, &mut names, first, &mut plan);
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
        split(&mut ops, &mut names, 17, &mut plan);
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
        split(&mut ops, &mut names, 20, &mut plan);
        assert_eq!(names, [2]);
        assert_eq!(plan[0].result, Some(20));
        assert_eq!(plan[2].req, [20, 3]);
        assert_eq!(plan[16].wit, Some(2));
        assert_eq!(plan[17].req, [2, 3]);
    }
}
