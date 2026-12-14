use super::*;

/// Stage the leading arguments of a wide call before computing the rest.
/// Rename the staged slots so the scheduler knows each is consumed once,
/// even when the caller also needs the original after the call. Never
/// move a memory read or cross an earlier call.
pub(super) fn stage_calls(ops: &[Op], counts: &mut Vec<u32>) -> Option<Vec<Op>> {
    let mut trial = Vec::new();
    let mut start = 0;
    let original = counts.len();
    // Only the interior of a series. The first and last calls often
    // share setup and cleanup with the enclosing segment.
    let last = ops.iter().rposition(|op| op.call.is_some())?;
    for (i, call) in ops.iter().enumerate().filter(|(_, op)| op.call.is_some()) {
        let mut next = call.clone();
        let chunk = &ops[start..i];
        let mut rotate = 0;
        if start > 0 && i < last && call.req.len() > 4 && call.req[0] & IMM != 0
            && call.places.iter().all(Option::is_none)
        {
            let earliest = |v: u32| chunk.iter().position(|op| op.result == Some(v));
            let prefix = call.req.iter().take_while(|&&v| earliest(v).is_none()).count();
            if prefix < call.req.len() {
                // Two independent expressions emitted in reverse argument
                // order can trade places, avoiding the final SWAP1.
                if let [a, b] = call.req[prefix..] {
                    if let Some(k) = earliest(b) {
                        let pure = |op: &Op| op.result.is_some() && op.more.is_empty()
                            && op.places.iter().all(Option::is_none)
                            && matches!(op.tail.as_slice(), [0x01..=0x0b | 0x10..=0x1e | 0x35 | 0x36]);
                        if earliest(a) == chunk.len().checked_sub(1) && chunk.iter().all(pure)
                            && chunk[k + 1..].iter().flat_map(Op::values).all(|v| earliest(v).is_none_or(|j| j > k))
                        {
                            rotate = k + 1;
                        }
                    }
                }
                for r in &mut next.req[..prefix] {
                    let id = counts.len() as u32;
                    counts.push(1);
                    let (req, imms) = if *r & IMM != 0 {
                        (vec![IMM], vec![call.imms[(*r & !IMM) as usize]])
                    } else {
                        (vec![*r], Vec::new())
                    };
                    trial.push(Op { req, imms, commutes: false, result: Some(id), tail: vec![], gas: 0,
                        wit: None, places: vec![], more: vec![], call: None });
                    *r = id;
                }
            }
        }
        trial.extend_from_slice(&chunk[rotate..]);
        trial.extend_from_slice(&chunk[..rotate]);
        trial.push(next);
        start = i + 1;
    }
    trial.extend_from_slice(&ops[start..]);
    (counts.len() > original).then_some(trial)
}

/// Widen a PUSH immediate (never PUSH0, which has different gas)
/// without adding executed instructions. The caller supplies a whole
/// straight-line block with the leading JUMPDEST excluded.
pub(super) fn pad_step(bytes: &[u8], width: usize) -> Option<Vec<u8>> {
    let extra = width.checked_sub(bytes.len())?;
    if extra == 0 { return Some(bytes.to_vec()); }
    let mut pc = 0;
    while pc < bytes.len() {
        let n = bytes[pc].saturating_sub(0x5f) as usize;
        if (1..=32).contains(&n) {
            if n + extra <= 32 && pc + n < bytes.len() {
                let mut out = bytes[..pc].to_vec();
                out.push(bytes[pc] + extra as u8);
                out.resize(out.len() + extra, 0);
                out.extend_from_slice(&bytes[pc+1..]);
                return Some(out);
            }
            pc += n;
        }
        pc += 1;
    }
    None
}

/// Replace a table look-up by an already witnessed right shift followed
/// by a scaled mask. The only code between the extraction and BYTE may
/// be a literal store, which leaves both the stack and witness alone.
pub(super) fn stride_layout(low: &Lowered, sw: &Switch, arms: &[Vec<u8>], extract: &[u8]) -> Option<(Vec<Vec<u8>>, u32, u8, u8)> {
    let depth = sw.links.len();
    if mask_of(low, sw.sel)? != depth || !sw.links.iter().enumerate().all(|(i,l)| l.1 == i) { return None; }
    let stride = (arms.iter().map(Vec::len).max()? + 1).next_power_of_two();
    let d = stride.trailing_zeros() as usize;
    let [0x81..=0x8f, 0x60, shift, 0x1c, 0x60, mask, 0x16, after @ ..] = extract else { return None };
    if !after.is_empty() {
        let push = |op: u8| (0x5f..=0x7f).contains(&op).then(|| (op-0x5e) as usize);
        let n = push(after[0])?;
        if n + push(*after.get(n)?)? + 1 != after.len() || !matches!(after.last(), Some(0x52 | 0x53)) { return None; }
    }
    if depth != *mask as usize || depth * stride > 255 || d >= *shift as usize { return None; }
    let LOp::And(s,k) = low.ops[sw.sel as usize] else { return None };
    let LOp::ShrBy(b,x) = low.ops[s as usize] else { return None };
    if low.ops[b as usize] != LOp::Num(U256::from(*shift)) || low.ops[k as usize] != LOp::Num(U256::from(depth)) { return None; }
    let a = *shift - d as u8;
    let r = low.ops.iter().position(|op| matches!(*op, LOp::ShrBy(j,y) if y == x && low.ops[j as usize] == LOp::Num(U256::from(a))))?;
    let mut blocks = vec![arms[0].clone()];
    for step in &arms[1..] { blocks.push(pad_step(step, stride - 1)?); }
    Some((blocks, r as u32, a, (depth * stride) as u8))
}

/// Merge straight switch arms when each smaller arm is an instruction-aligned
/// suffix of the next. Keep a separate path witness for each table entry.
/// No branches, position reads, or relocations may move with a suffix.
pub(super) fn cascade_arms(code: &[u8], targets: &[usize], fixups: &[(usize, usize)], join: usize, plan: &mut [String]) -> Option<Vec<Vec<u8>>> {
    let depth = targets.len().checked_sub(1)?;
    if fixups.len() != depth || plan.len() != targets.len() * 2 {
        return None;
    }
    let mut arms = Vec::new();
    let mut previous: &[u8] = &[];
    let mut updated = Vec::new();
    for (j, &start) in targets.iter().enumerate() {
        let mut end = code.len();
        if j < depth {
            end = targets[j + 1].checked_sub(4)?;
            if fixups[j] != (end + 1, join) || code.get(end..end + 4)? != [0x61, 0, 0, 0x56] {
                return None;
            }
        }
        let body = code.get(start..end)?.strip_prefix(&[0x5b])?;
        let prefix = body.strip_suffix(previous)?;
        let mut pc = 0;
        while pc < prefix.len() {
            pc += match prefix[pc] {
                0x01..=0x0b | 0x10..=0x1e | 0x20 | 0x35 | 0x36 | 0x50..=0x53 | 0x5f | 0x80..=0x9f => 1,
                op @ 0x60..=0x7f => (op - 0x5f) as usize + 1,
                _ => return None,
            };
        }
        if pc != prefix.len() || plan[2 * j] != format!("CASE {j}") {
            return None;
        }
        let (count, wit) = plan[2 * j + 1].strip_prefix("SEG ")?.split_once(" : ")?;
        let steps = count.parse::<usize>().ok()?.checked_sub(if j < depth { 2 } else { 0 })? + j;
        updated.push(format!("SEG {steps} : {wit}"));
        arms.push(prefix.to_vec());
        previous = body;
    }
    for (i, line) in updated.into_iter().enumerate() {
        plan[2 * i + 1] = line;
    }
    Some(arms)
}
