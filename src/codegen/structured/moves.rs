use super::*;

/// Leave surviving words in the reserved window. Restore transient
/// words below the branch operands that are still on the machine.
pub(super) fn finish_spills(state: &mut State, stack: &mut Vec<u32>, bytes: &mut Vec<u8>, depth: usize,
    base: usize, transient: usize, p: u32) {
    // The terminator operands are still on the machine stack. If a
    // reload cannot rotate past them, park them above every live slot.
    if depth > 16 && !state.mem.is_empty() {
        let first = state.mem.iter().map(|&(_, s)| s as usize + 1).max().unwrap_or(0);
        let slots = first..first + depth;
        state.top = state.top.max(slots.end as u16);
        for i in slots.clone() {
            bytes.extend(push_bytes(U256::from(MemoryMap::slot(base, i))));
            bytes.push(0x52);
            state.cost += 6;
        }
        finish_spills(state, stack, bytes, 0, base, transient, p);
        for i in slots.rev() {
            bytes.extend(push_bytes(U256::from(MemoryMap::slot(base, i))));
            bytes.push(0x51);
            state.cost += 6;
        }
        return;
    }
    state.mem.retain(|&(v, slot)| {
        if stack.contains(&v) { return false; }
        let addr = MemoryMap::slot(base, slot as usize);
        if addr < transient && v != p { return true; }
        bytes.extend(push_bytes(U256::from(addr)));
        bytes.push(0x51);
        state.cost += 6;
        for d in (1..=depth).rev() {
            bytes.push(0x8f + d as u8);
            state.cost += 3;
        }
        stack.push(v);
        false
    });
}

/// After reloading live slots in a turn, its permutation can exceed
/// the bounded search. Put each slot in place via the top of the stack.
pub(in crate::codegen) fn restore_order(stack: &[u32], target: &[u32]) -> Option<(Vec<u32>, u32, Vec<u8>)> {
    if stack.len() != target.len() { return None; }
    let mut stack = stack.to_vec();
    let mut bytes = vec![];
    for (i, &v) in target.iter().enumerate() {
        if stack[i] == v { continue; }
        let top = stack.len() - 1;
        if top - i > 16 { return None; }
        let j = i + stack[i..].iter().rposition(|&x| x == v)?;
        for at in [j, i] {
            if at != top {
                bytes.push(0x8f + (top - at) as u8);
                stack.swap(top, at);
            }
        }
    }
    Some((stack, 3 * bytes.len() as u32, bytes))
}

// Follow the permutation cycles through the top slot. Each SWAP
// places the top word permanently unless it opens a new cycle.
pub(super) fn cycle_order(start: &[u32], target: &[u32]) -> Option<(Vec<u32>, u32, Vec<u8>)> {
    if start.len() != target.len() { return None; }
    let mut stack = start.to_vec();
    let top = stack.len().checked_sub(1)?;
    let mut bytes = Vec::new();
    while let Some(first) = (0..top).find(|&i| stack[i] != target[i]) {
        if top - first > 16 { return None; }
        let at = (first..top).find(|&i| stack[i] != target[i] && target[i] == stack[top]);
        if at.is_none() && stack[top] != target[top] { return None; }
        let i = at.unwrap_or(first);
        // A missing value with duplicates could otherwise open the
        // same cycle indefinitely by swapping two identical words.
        if stack[i] == stack[top] { return None; }
        stack.swap(i, top);
        bytes.push(0x8f + (top - i) as u8);
    }
    (stack == target).then_some((stack, 3 * bytes.len() as u32, bytes))
}

/// Name the largest repeated literal in one straight stretch. The extra
/// scheduler value has no graph witness: PUSH and DUP both produce the
/// same literal tag. Keep the ordinary schedule as a fallback, including
/// when the pin would survive the stretch or create a new spill.
pub(super) fn pinned(ops: &[Op], id: u32) -> Option<(Vec<Op>, u32)> {
    let mut counts = BTreeMap::<U256, u32>::new();
    for op in ops {
        for &v in &op.req {
            if v & IMM == 0 { continue; }
            let i = (v ^ IMM) as usize;
            if op.places.get(i).copied().flatten().is_some() { continue; }
            let n = op.imms[i];
            if n.bit_len() > 56 { *counts.entry(n).or_default() += 1; }
        }
    }
    let (value, uses) = counts.into_iter().filter(|&(_, count)| count >= 2)
        .max_by_key(|(n, count)| n.bit_len() * (*count - 1) as usize)?;
    let mut result = Vec::with_capacity(ops.len() + 1);
    let mut first = true;
    for mut op in ops.iter().cloned() {
        for v in &mut op.req {
            if *v & IMM == 0 { continue; }
            let i = (*v ^ IMM) as usize;
            if op.places.get(i).copied().flatten().is_some() || op.imms[i] != value { continue; }
            if first {
                result.push(Op { req: vec![], imms: vec![], commutes: false, result: Some(id),
                    tail: push_bytes(value), gas: 3, wit: None, places: vec![], more: vec![], call: None });
                first = false;
            }
            *v = id;
        }
        result.push(op);
    }
    Some((result, uses))
}

// Move a literal or copy below the preceding expression. Scan instruction
// boundaries inside one straight schedule (no labels or relocation
// sites). At depth d, DUPn reads through the new literal iff n > d.
// Keep noncommuting operands in their original order.
pub(super) fn early_literals(code: &mut Vec<u8>, start: usize) -> u32 {
    let mut pcs: Vec<usize> = Vec::new();
    let mut pc = start;
    let mut saved = 0;
    while pc < code.len() {
        let op = code[pc];
        // Rom.program checks CODECOPY/EXTCODECOPY, PUSH dest, MLOAD
        // as one block. Never hoist a later operand into its reload.
        if op == 0x51 && pcs.len() >= 2 && matches!(code[pcs[pcs.len() - 2]], 0x39 | 0x3c) {
            pcs.clear();
        }
        // For ADDMOD/MULMOD, SWAP2 also reverses the two summands
        // or factors. Both operations commute in just those two inputs.
        let args = if matches!(op, 0x08 | 0x09) { 2 } else { 1 };
        if matches!(op, 0x03..=0x09 | 0x10..=0x13 | 0x1a..=0x1d)
            && pcs.len() >= 2
            && code[pcs[pcs.len() - 1]] == 0x8f + args
            && { let v = code[pcs[pcs.len() - 2]]; matches!(v, 0x5f..=0x7f) || (0x80 + args..=0x8f).contains(&v) }
        {
            let [prefix @ .., push, swap] = pcs.as_slice() else {
                unreachable!()
            };
            let mut need = usize::from(args);
            let mut deeper = Vec::new();
            for &at in prefix.iter().rev() {
                match code[at] {
                    0x5f..=0x7f => need -= 1,
                    dup @ 0x80..=0x8f => {
                        need -= 1;
                        if usize::from(dup - 0x7f) > need {
                            if dup == 0x8f {
                                break;
                            }
                            deeper.push(at);
                        }
                    }
                    0x01..=0x07 | 0x0a | 0x0b | 0x10..=0x14 | 0x16..=0x18 | 0x1a..=0x1d => need += 1,
                    swap @ 0x90..=0x9f if usize::from(swap - 0x8f) < need => (),
                    0x08 | 0x09 => need += 2,
                    0x15 | 0x19 | 0x35 | 0x51 => (),
                    _ => break,
                }
                if need == 0 {
                    for idx in deeper {
                        code[idx] += 1;
                    }
                    if code[*push] >= 0x80 { code[*push] -= args; }
                    let width = swap - push;
                    code[at..*swap].rotate_right(width);
                    code.remove(*swap);
                    pc -= 1;
                    saved += 3;
                    // Keep instruction boundaries for enclosing expressions.
                    pcs.pop();
                    pcs.pop();
                    let first = pcs.partition_point(|&p| p < at);
                    for p in &mut pcs[first..] { *p += width; }
                    pcs.insert(first, at);
                    break;
                }
            }
        }
        pcs.push(pc);
        pc += 1 + usize::from(op.saturating_sub(0x5f)) * usize::from(op <= 0x7f);
    }
    saved
}

pub(super) fn instructions(bytes: &[u8]) -> usize {
    let (mut at, mut count) = (0, 0);
    while at < bytes.len() {
        at += if (0x60..=0x7f).contains(&bytes[at]) { bytes[at] as usize - 0x5e } else { 1 };
        count += 1;
    }
    count
}

/// The gas of the code that reverts with a requirement's data, memory
/// aside: its pushes, shifts and stores, 3 each and 2 for a PUSH0; REVERT
/// is free.
pub(super) fn revert_gas(bytes: &[u8]) -> u32 {
    let (mut at, mut gas) = (0, 0);
    while at < bytes.len() {
        gas += match bytes[at] {
            0x5f => 2,
            0xfd => 0,
            _ => 3,
        };
        at += if (0x60..=0x7f).contains(&bytes[at]) { bytes[at] as usize - 0x5e } else { 1 };
    }
    gas
}

/// What the outputs reach, never following an edge of `skip`: from the
/// branch to its taken arm (true) or to its other arm.
/// Whether a body's stop is a choice of two numbers on a test that what
/// the body leaves reads and no choice it leaves is made on.
pub(super) fn stop_alone(low: &Lowered) -> Option<()> {
    let LOp::Ite(c, x, y) = low.ops[low.stop_at? as usize] else { return None };
    let all = reach(low, &[]);
    let number = |v: u32| matches!(low.ops[v as usize], LOp::Num(_));
    let tested = (0..low.ops.len()).any(|id| all[id] && matches!(low.ops[id], LOp::Ite(of, ..) if of == c));
    (!tested && all[c as usize] && number(x) && number(y)).then_some(())
}
