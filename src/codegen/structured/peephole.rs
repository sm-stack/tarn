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
    let last = ops.iter().rposition(|op| op.is_call())?;
    for (i, call) in ops.iter().enumerate().filter(|(_, op)| op.is_call()) {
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
                        let pure = |op: &Op| super::super::schedule::movable(op, false);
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
                        wit: None, places: vec![], more: vec![], traits: None, call: None });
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

/// A full domain has one destination per value. Gen.followTree shares
/// one proof (including the starting PC) among *all* default values.
/// A partial switch therefore still needs BYTE to alias those entries.
pub(super) fn stride_steps(low: &Lowered, sw: &Switch, arms: &[Vec<u8>], extract: &[u8]) -> Option<(Vec<Vec<u8>>, u32, u8, usize)> {
    let depth = sw.links.len();
    if mask_of(low, sw.sel)? != depth || !sw.links.iter().enumerate().all(|(i,l)| l.1 == i) { return None; }
    // The shortest suffix is last, so its length doesn't affect spacing.
    let stride = (arms.get(1..)?.iter().map(Vec::len).max()? + 1).next_power_of_two();
    let d = stride.trailing_zeros() as u8;
    let [0x60, shift, 0x1c, 0x60, mask, 0x16, after @ ..] = extract else { return None };
    if !after.is_empty() {
        let push = |op: u8| (0x5f..=0x7f).contains(&op).then(|| (op-0x5e) as usize);
        let n = push(after[0])?;
        if n + push(*after.get(n)?)? + 1 != after.len() || !matches!(after.last(), Some(0x52 | 0x53)) { return None; }
    }
    let scaled = depth.checked_mul(stride)?;
    if depth != *mask as usize || scaled > u16::MAX as usize { return None; }
    let LOp::And(s,k) = low.ops[sw.sel as usize] else { return None };
    let LOp::ShrBy(b,x) = low.ops[s as usize] else { return None };
    if low.ops[b as usize] != LOp::Num(U256::from(*shift)) || low.ops[k as usize] != LOp::Num(U256::from(depth)) { return None; }
    let a = shift.checked_sub(d)?;
    let r = low.ops.iter().position(|op| matches!(*op, LOp::ShrBy(j,y) if y == x && low.ops[j as usize] == LOp::Num(U256::from(a))))?;
    let mut blocks = vec![arms[0].clone()];
    for step in &arms[1..] { blocks.push(pad_step(step, stride - 1)?); }
    Some((blocks, r as u32, a, scaled))
}

pub(super) struct Stride {
    pub blocks: Vec<Vec<u8>>,
    pub from: usize,
    pub dispatch: Vec<u8>,
    pub witness: Vec<u32>,
    pub steps_saved: usize,
    pub gas_saved: u32,
}

/// Replace the complete lookup, including its witness suffix. Either
/// the table precedes extraction or SWAP1 puts it below the selector.
/// In the latter case leave any packed frame permutation in place.
pub(super) fn stride_layout(low: &Lowered, sw: &Switch, arms: &[Vec<u8>], code: &[u8],
    setup: std::ops::Range<usize>, byte: usize, wit: &[u32]) -> Option<Stride>
{
    let table = setup.end;
    let tail = code.get(table+33..byte)?;
    let mut shared = None;
    let (from, prefix, extract, steps_saved) = match tail {
        // x -> table x -> sel table x -> r table sel -> sel table r.
        // Shift x only once and leave a copy below the scaled selector.
        [0x81, _, _, _, _, _, _, 0x91, 0x60, k, 0x1c, 0x91] => {
            shared = Some(*k);
            (table, None, &tail[1..7], 6)
        }
        [dup @ 0x81..=0x8f, rest @ ..] => (table, Some(dup-1), rest, 2),
        [0x90, rest @ ..] if !rest.is_empty() => (table, None, rest, 3),
        [0x90] => {
            let at = table.checked_sub(6)?;
            // Do not mistake the end of a PUSH for the extraction.
            let mut pc = setup.start;
            while pc < at {
                pc += match code[pc] { op @ 0x60..=0x7f => (op - 0x5e) as usize, _ => 1 };
            }
            if pc != at { return None; }
            (at, None, &code[at..table], 3)
        }
        _ => return None,
    };
    let (blocks, r, a, mask) = stride_steps(low, sw, arms, extract)?;
    let LOp::And(s, _) = low.ops[sw.sel as usize] else { return None };
    let before = match shared {
        Some(k) if k == a => wit.strip_suffix(&[s, sw.sel, r, sw.sel])?,
        Some(_) => return None,
        None => wit.strip_suffix(&[s, sw.sel, sw.sel])?,
    };
    let mut witness = before.to_vec();
    witness.extend([r, sw.sel]);
    let mut dispatch: Vec<u8> = prefix.into_iter().collect();
    dispatch.extend(push_bytes(U256::from(a)));
    dispatch.push(0x1c);
    if shared.is_some() { dispatch.push(0x80); }
    dispatch.extend(push_bytes(U256::from(mask)));
    dispatch.push(0x16);
    dispatch.extend_from_slice(&extract[6..]);
    let gas_saved = 3 * steps_saved as u32 + u32::from(a == 0);
    Some(Stride { blocks, from, dispatch, witness, steps_saved, gas_saved })
}

/// Merge straight switch arms when each smaller arm is an instruction-aligned
/// suffix of the next. Keep a separate path witness for each table entry.
/// No branches, position reads, or relocations may move with a suffix.
pub(super) fn cascade_arms(code: &[u8], targets: &[usize], fixups: &[(usize, usize)], join: usize, plan: &mut [PlanLine]) -> Option<Vec<Vec<u8>>> {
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
        if pc != prefix.len() || plan[2 * j] != PlanLine::Case(j) {
            return None;
        }
        let PlanLine::Seg { steps, witness } = &plan[2*j + 1] else { return None };
        let steps = steps.checked_sub(if j < depth { 2 } else { 0 })?.checked_add(j)?;
        updated.push(PlanLine::Seg { steps, witness: witness.clone() });
        arms.push(prefix.to_vec());
        previous = body;
    }
    for (i, line) in updated.into_iter().enumerate() {
        plan[2 * i + 1] = line;
    }
    Some(arms)
}
