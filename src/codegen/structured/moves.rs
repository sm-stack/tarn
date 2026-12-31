use super::*;

/// Leave surviving words in the reserved window. Restore transient
/// words below the branch operands that are still on the machine.
pub(super) fn finish_spills(state: &mut State, stack: &mut Vec<u32>, bytes: &mut Vec<u8>, depth: usize,
    base: usize, transient: usize, p: u32) -> Result<(), LayoutError> {
    // The terminator operands are still on the machine stack. If a
    // reload cannot rotate past them, park them outside the live slots.
    if depth > 16 && !state.mem.is_empty() {
        let slots: Vec<_> = MemoryMap::vacancies(&state.mem).take(depth).collect();
        if slots.len() != depth { return Err(LayoutError::StackDepth("temporary spills exceed slot limit".into())); }
        state.top = state.top.max(slots[depth - 1] + 1);
        for &i in &slots {
            let addr = MemoryMap::slot(base, i.into());
            bytes.extend(push_bytes(U256::from(addr)));
            bytes.push(0x52);
            state.cost += if addr == 0 { 5 } else { 6 };
        }
        finish_spills(state, stack, bytes, 0, base, transient, p)?;
        for &i in slots.iter().rev() {
            let addr = MemoryMap::slot(base, i.into());
            bytes.extend(push_bytes(U256::from(addr)));
            bytes.push(0x51);
            state.cost += if addr == 0 { 5 } else { 6 };
        }
        return Ok(());
    }
    state.mem.retain(|&(v, slot)| {
        if stack.contains(&v) { return false; }
        let addr = MemoryMap::slot(base, slot as usize);
        if addr < transient && v != p { return true; }
        bytes.extend(push_bytes(U256::from(addr)));
        bytes.push(0x51);
        state.cost += if addr == 0 { 5 } else { 6 };
        for d in (1..=depth).rev() {
            bytes.push(0x8f + d as u8);
            state.cost += 3;
        }
        stack.push(v);
        false
    });
    Ok(())
}

/// The moves from `start` to `target`, with only so many words off the top in
/// memory, at the offsets that `slots` gives, that a SWAP reaches the deepest
/// word out of place. The rest is put in place by SWAPs, and those words come
/// back in the order of `target`. With the moves, what they cost and how many
/// slots. None where `target` has a word twice or one that `start` does not
/// have, and where the slots are too few.
pub(super) fn dug_out(start: &[u32], target: &[u32], slots: impl Fn(usize) -> Option<usize>) -> Option<(u32, Vec<u8>, usize)> {
    let within = |words: &[u32], v: u32| words.iter().position(|&x| x == v);
    if target.iter().enumerate().any(|(i, &v)| v & IMM != 0 || target[..i].contains(&v) || !start.contains(&v)) { return None; }
    let keep = start.iter().zip(target).take_while(|(x, y)| x == y).count();
    let (mut stack, mut aside) = (start.to_vec(), Vec::<u32>::new());
    let (mut bytes, mut cost) = (Vec::new(), 0);
    let access = |slot: usize, code: u8, bytes: &mut Vec<u8>| {
        let push = push_bytes(U256::from(slots(slot)?));
        let gas = if push[0] == 0x5f { 5 } else { 6 };
        bytes.extend(push);
        bytes.push(code);
        Some(gas)
    };
    // Takes the word on top away: nothing asks for it, or it waits in memory.
    let clear = |stack: &mut Vec<u32>, aside: &mut Vec<u32>, bytes: &mut Vec<u8>| {
        let v = stack.pop().expect("a word on top");
        if !target.contains(&v) || stack.contains(&v) || aside.contains(&v) {
            bytes.push(0x50);
            return Some(2);
        }
        aside.push(v);
        access(aside.len() - 1, 0x52, bytes)
    };
    for (to, &v) in target.iter().enumerate().skip(keep) {
        while stack.len() > to + 17 { cost += clear(&mut stack, &mut aside, &mut bytes)?; }
        if stack.get(to) == Some(&v) { continue; }
        if within(&stack[to..], v).is_none() {
            if stack.len() == to + 17 { cost += clear(&mut stack, &mut aside, &mut bytes)?; }
            cost += access(within(&aside, v)?, 0x51, &mut bytes)?;
            stack.push(v);
        }
        let at = to + within(&stack[to..], v)?;
        for at in [at, to] {
            let top = stack.len() - 1;
            if at == top { continue; }
            stack.swap(at, top);
            bytes.push(0x8f + (top - at) as u8);
            cost += 3;
        }
    }
    while stack.len() > target.len() { stack.pop(); bytes.push(0x50); cost += 2; }
    (stack == target).then_some((cost, bytes, aside.len()))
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

/// `start` with no dead word, and its words then turned into `target`.
pub(super) fn turned(start: &[u32], need: &[u32], target: &[u32]) -> Option<(Vec<u32>, u32, Vec<u8>)> {
    let (clean, spent, mut code) = cleared(start, need);
    let (stack, cost, bytes) = cycle_order(&clean, target)?;
    code.extend(bytes);
    Some((stack, spent + cost, code))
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
                    tail: push_bytes(value), gas: 3, wit: None, places: vec![], more: vec![], traits: None, call: None });
                first = false;
            }
            *v = id;
        }
        result.push(op);
    }
    Some((result, uses))
}

fn binary(op: u8) -> bool {
    matches!(op, 0x01..=0x07 | 0x0a | 0x0b | 0x10..=0x14 | 0x16..=0x18 | 0x1a..=0x1d)
}

// Find a suffix producing exactly 'need' values without consuming the
// incoming stack. Moving a push or pops to its front shifts external DUP
// sources by delta. A copy of a temporary stays put. Fail without edits
// if a source would be popped or fall beyond DUP16.
fn rebase(code: &mut [u8], pcs: &[usize], mut need: usize, delta: isize) -> Option<usize> {
    let mut copies = Vec::new();
    for &at in pcs.iter().rev() {
        match code[at] {
            // Rematerializing a DUP as CALLDATASIZE must still allow
            // a later literal below the expression. Only the literal
            // moves, so the size witness stays in its original order.
            0x36 if delta > 0 => need -= 1,
            0x5f..=0x7f => need -= 1,
            dup @ 0x80..=0x8f => {
                need -= 1;
                let depth = usize::from(dup - 0x7f);
                if depth > need {
                    let next = depth.checked_add_signed(delta)?;
                    if next <= need || next > 16 { return None; }
                    copies.push((at, 0x7f + next as u8));
                }
            }
            op if binary(op) => need += 1,
            0x08 | 0x09 => need += 2,
            0x15 | 0x19 => (),
            0x35 | 0x51 if delta > 0 => (),
            swap @ 0x90..=0x9f if usize::from(swap - 0x8f) < need => (),
            _ => return None,
        }
        if need == 0 {
            for (i, dup) in copies { code[i] = dup; }
            return Some(at);
        }
    }
    None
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
        // ArrayJoin.count and ArrayJoin.copy recognize this exact
        // sequence. Its DUP3 SWAP1 SUB is not operand preparation.
        if code[pc..].starts_with(&super::super::ARRAY_SELECT) {
            pc += super::super::ARRAY_SELECT.len();
            pcs.clear();
            continue;
        }
        // Rom.program checks CODECOPY/EXTCODECOPY, PUSH dest, MLOAD
        // as one block. Never hoist a later operand into its reload.
        if op == 0x51 && pcs.len() >= 2 && matches!(code[pcs[pcs.len() - 2]], 0x39 | 0x3c) {
            pcs.clear();
        }
        if code[pc..].starts_with(&[0x90, 0x50]) {
            let mut end = pc + 2;
            while code[end..].starts_with(&[0x90, 0x50]) { end += 2; }
            let dead = (end - pc) / 2;
            if let Some(at) = rebase(code, &pcs, 1, -(dead as isize)) {
                code[pc..pc + dead].fill(0x50);
                code.drain(pc + dead..end);
                code[at..pc + dead].rotate_right(dead);
                saved += 3 * dead as u32;
                pc += dead;
                pcs.clear();
                continue;
            }
            // A binary operation with MAX (e.g. a decrement) consumes
            // the incoming top. Park it below the dead slots with SWAPn.
            // Saving at least one swap pays for PUSH0 NOT even in hot code.
            if let [.., push, bin] = *pcs.as_slice() {
                let op = code[bin];
                if (2..=16).contains(&dead) && binary(op)
                    && code[push] == 0x7f && code[push + 1..bin] == [0xff; 32]
                {
                    code[push] = 0x8f + dead as u8;
                    code[push + 1..=push + dead].fill(0x50);
                    let after = push + dead + 1;
                    code.splice(after..end, [0x5f, 0x19, op]);
                    saved += 3 * (dead as u32 - 1) - 2;
                    end = after + 3;
                }
            }
            // A POP is a barrier for the backwards scan.
            pc = end;
            pcs.clear();
            continue;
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
            if let Some(at) = rebase(code, prefix, usize::from(args), 1) {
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
            }
        }
        pcs.push(pc);
        pc += 1 + usize::from(op.saturating_sub(0x5f)) * usize::from(op <= 0x7f);
    }
    saved
}

// A binary op consumes two words and leaves one. SWAP2 hides the
// original top just below that result, where a conjugated swap exchanges
// it with depth n. Do the exchange at depth n+1 on the incoming stack.
// Likewise, stage a store value before copying a base and adding its
// literal displacement. Keep the ADD that produces the entry witness.
pub(super) fn hoist_swaps(code: &mut Vec<u8>, start: usize) -> u32 {
    let mut pc = start;
    let before = code.len();
    while pc < code.len() {
        match code[pc..] {
            [0x91, op, 0x90, n @ 0x91..=0x9e, 0x90, ..] if binary(op) => {
                code.splice(pc..pc + 5, [n + 1, 0x91, op]);
                pc += 3;
            }
            [0x81, push @ 0x5f..=0x7f, ..] => {
                let add = pc + 2 + usize::from(push - 0x5f);
                if let Some([0x01, 0x90, n @ 0x92..=0x9f, 0x90, 0x52]) = code.get(add..add + 5) {
                    let swap = n - 1;
                    code.copy_within(pc..=add, pc + 1);
                    code[pc] = swap;
                    code.drain(add + 2..add + 4);
                    pc = add + 3;
                } else {
                    pc = add;
                }
            }
            [push @ 0x60..=0x7f, ..] => pc += usize::from(push - 0x5e),
            _ => pc += 1,
        }
    }
    3 * (before - code.len()) as u32
}

// Rebuild a suffix of fresh pushes and copies followed by a permutation.
// Symbolic slots stand for the incoming stack, equal literals share a
// name. Try each rotation in both directions (at most 16 schedules).
// Branch and call destinations stay pinned outside the window.
fn shuffle(bytes: &[u8], pushes: usize) -> Option<Vec<u8>> {
    let mut stack: Vec<u32> = (0..17).collect();
    let mut literals: Vec<&[u8]> = Vec::new();
    let mut pc = 0;
    while pc < pushes {
        let op = bytes[pc];
        if op >= 0x80 {
            let value = stack[stack.len() - (op - 0x7f) as usize];
            // Keep copies of fresh literals as copies. Replaying them as
            // pushes could change both the gas and instruction widths.
            if value >= 17 { return None; }
            stack.push(value);
            pc += 1;
        } else {
            let end = pc + (op - 0x5e) as usize;
            let literal = &bytes[pc..end];
            let index = literals.iter().position(|&x| x == literal).unwrap_or_else(|| {
                literals.push(literal);
                literals.len() - 1
            });
            stack.push(17 + index as u32);
            pc = end;
        }
    }
    let mut fresh = stack.split_off(17);
    let mut target = stack.clone();
    target.extend(&fresh);
    let top = target.len() - 1;
    for op in &bytes[pushes..] {
        target.swap(top, top - (op - 0x8f) as usize);
    }
    let mut best = None;
    let mut limit = bytes.len();
    for _ in 0..2 {
        fresh.reverse();
        for _ in 0..fresh.len() {
            fresh.rotate_left(1);
            stack.truncate(17);
            let mut trial = Vec::new();
            for &v in &fresh {
                if v >= 17 {
                    trial.extend(literals[(v - 17) as usize]);
                } else {
                    let d = stack.iter().rev().position(|&x| x == v)?;
                    if d >= 16 { break; }
                    trial.push(0x80 + d as u8);
                }
                stack.push(v);
            }
            if let Some((_, _, swaps)) = cycle_order(&stack, &target) {
                if trial.len() + swaps.len() < limit {
                    trial.extend(swaps);
                    limit = trial.len();
                    best = Some(trial);
                }
            }
        }
    }
    best
}

// Track a CALLDATASIZE through moves and simple guard chains. Stop at
// the first consumer of the tracked slot or any unrecognized tail.
pub(super) fn repeat_size(code: &mut [u8], mut depth: usize) -> (usize, Option<usize>) {
    let (mut pc, mut saved) = (0, 0);
    while let Some(&op) = code.get(pc) {
        match op {
            0x5f..=0x7f => { pc += (op - 0x5f) as usize; depth += 1; }
            0x80..=0x8f => {
                if depth == (op - 0x7f) as usize {
                    code[pc] = 0x36;
                    saved += 1;
                }
                depth += 1;
            }
            0x90..=0x9f => {
                let other = (op - 0x8e) as usize;
                if depth == 1 { depth = other; } else if depth == other { depth = 1; }
            }
            0x15 if depth > 1 && pc + 1 == code.len() => {}
            0x10..=0x14 | 0x16..=0x18 if depth > 2 && pc + 1 == code.len() => depth -= 1,
            _ => return (saved, None),
        }
        pc += 1;
    }
    (saved, Some(depth))
}

// Every rewrite deletes only SWAPs, so the number of saved steps is
// also the byte saving. Walk instruction boundaries even in spill code.
pub(super) fn compact_moves(code: &mut Vec<u8>, start: usize, mixed: bool) -> u32 {
    let before = code.len();
    let mut pc = start;
    let mut run = start;
    let mut count = 0;
    while pc < code.len() {
        let op = code[pc];
        if (0x5f..=0x7f).contains(&op) {
            let end = pc + (op - 0x5e) as usize;
            // The swap puts the literal below exactly n dead slots.
            if let Some(&swap @ 0x91..=0x9f) = code.get(end) {
                let n = (swap - 0x8f) as usize;
                if code.get(end + 1..end + 1 + n).is_some_and(|xs| xs.iter().all(|&x| x == 0x50)) {
                    code.copy_within(pc..end, pc + n);
                    code[pc..pc+n].fill(0x50);
                    code.remove(end+n);
                    pc += n;
                    run = pc;
                    count = 0;
                    continue;
                }
            }
            let mut after = end;
            while code[after..].starts_with(&[0x90, 0x50]) { after += 2; }
            if after > end {
                let dead = (after - end) / 2;
                code.copy_within(pc..end, pc + dead);
                code[pc..pc + dead].fill(0x50);
                code.drain(end + dead..after);
                pc += dead;
                run = pc;
                count = 0;
            }
            pc += (op - 0x5e) as usize;
            count += 1;
        } else if (0x80..=0x8f).contains(&op) {
            // DUPk PUSH addr MLOAD SWAP1 = PUSH addr MLOAD DUP(k+1).
            // The new copy must still be reachable after every reload.
            while code[pc] < 0x8f && matches!(code.get(pc + 1), Some(0x5f..=0x7f)) {
                let load = pc + 1 + (code[pc + 1] - 0x5e) as usize;
                if !code[load..].starts_with(&[0x51, 0x90]) { break; }
                code[load + 1] = code[pc] + 1;
                code.remove(pc);
                pc = load;
                run = pc;
                count = 0;
            }
            pc += 1;
            count += 1;
        } else {
            if mixed && (1..=8).contains(&count) && (0x90..=0x9f).contains(&op) {
                let mut end = pc + 1;
                while matches!(code.get(end), Some(0x90..=0x9f)) { end += 1; }
                // Keep the first three swaps of the checked precompile
                // block out of the preceding operand shuffle.
                if end - pc > 3 && code[end - 3..].starts_with(&super::super::CLAMP_BYTES) {
                    end -= 3;
                }
                if (4..=24).contains(&(end - pc)) {
                    if let Some(best) = shuffle(&code[run..end], pc - run) {
                        let old = end;
                        end = run + best.len();
                        code.splice(run..old, best);
                    }
                }
                pc = end;
            } else {
                pc += 1;
            }
            run = pc;
            count = 0;
        }
    }
    3 * (before - code.len()) as u32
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
            0x50 | 0x5f => 2,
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

/// Only scheduler setup reaches this pass. Keeping whole instructions
/// in the window prevents a literal's payload from matching a rule.
pub(super) fn simplify_setup(code: &mut Vec<u8>) -> u32 {
    if code.len() < 2 { return 0; }
    let mut ops: Vec<&[u8]> = Vec::new();
    let mut rest = code.as_slice();
    let mut saved = 0;
    while let Some(&op) = rest.first() {
        let width = if (0x60..=0x7f).contains(&op) { usize::from(op - 0x5e) } else { 1 };
        let Some((instr, next)) = rest.split_at_checked(width) else { return 0 };
        rest = next;
        let n = ops.len();
        let last = ops.last().map(|x| x[0]);
        match (op, last) {
            (0x50, Some(x @ 0x5f..=0x8f)) => {
                ops.pop();
                saved += if x == 0x5f { 4 } else { 5 };
            }
            (0x90..=0x9f, Some(x)) if x == op => {
                ops.pop();
                saved += 6;
            }
            (0x90, Some(0x80)) => saved += 3,
            (0x90, Some(0x5f..=0x7f)) if n >= 2 && (0x5f..=0x7f).contains(&ops[n-2][0]) => {
                ops.swap(n-2, n-1);
                saved += 3;
            }
            (0x51 | 0x52, Some(0x5f..=0x7f)) => {
                ops.push(instr);
                saved += super::memory::scratch_window(&mut ops);
            }
            _ => ops.push(instr),
        }
    }
    if saved != 0 { *code = ops.concat(); }
    saved
}
