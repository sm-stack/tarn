//! A write to storage takes its slot from on top of its value. Where the source
//! names the slot first, its hash lies under the value and a SWAP1 follows.
//! This puts the value first, for the search to try beside the order as given.
use super::{push_bytes, schedule::movable, Op, IMM};

/// `ops` with the value of each SSTORE and TSTORE made before the hash that is
/// its slot, or None where that changes nothing. A value that is read again is
/// copied there: the copies have the names from `need.len()` on, each read once,
/// and the second result says how many there are. `need` has the reads ahead.
pub(super) fn values_first(ops: &[Op], need: &[u32]) -> Option<(Vec<Op>, usize)> {
    let mut plan = ops.to_vec();
    let mut names = 0;
    let mut at = 0;
    let mut changed = false;
    while at < plan.len() {
        let before = plan.len();
        changed |= matches!(plan[at].tail[..], [0x55 | 0x5d]) && first(&mut plan, at, need, &mut names).is_some();
        at += 1 + plan.len() - before;
    }
    changed.then_some((plan, names))
}

/// The same for the one write at `at`.
fn first(plan: &mut Vec<Op>, at: usize, need: &[u32], names: &mut usize) -> Option<()> {
    let [value, slot] = plan[at].req[..] else { return None };
    if slot & IMM != 0 || value == slot { return None; }
    let made = |v: u32, plan: &[Op]| plan[..at].iter().rposition(|op| op.result == Some(v));
    let hash = made(slot, plan)?;
    // Back to where the slot begins: the words that are stored for it, and
    // what is computed for those.
    let mut read: Vec<u32> = plan[hash].values().collect();
    let mut start = hash;
    while let Some(op) = start.checked_sub(1).map(|i| &plan[i]) {
        let stored = op.result.is_none() && op.call.is_none() && op.more.is_empty() && matches!(op.tail[..], [0x52 | 0x53]);
        // A word that is read again stays under the value.
        let spent = |v: u32| read.iter().filter(|&&r| r == v).count() == need[v as usize] as usize;
        if !stored && !op.result.is_some_and(|v| read.contains(&v) && spent(v)) { break; }
        read.extend(op.values());
        start -= 1;
    }
    if start == hash { return None; }
    let name = (need.len() + *names) as u32;
    if value & IMM != 0 {
        let number = plan[at].imms[(value & !IMM) as usize];
        if number.byte_len() > 4 || plan[at].places.iter().any(Option::is_some) { return None; }
        let gas = if number.is_zero() { 2 } else { 3 };
        plan[at].req[0] = name;
        plan.insert(start, Op { result: Some(name), tail: push_bytes(number), gas, ..renamed(Vec::new()) });
        *names += 1;
        return Some(());
    }
    // What the value is computed from since then goes with it.
    let mut moved: Vec<usize> = Vec::new();
    let mut todo: Vec<usize> = made(value, plan).filter(|&i| i >= start).into_iter().collect();
    while let Some(i) = todo.pop() {
        if i <= hash || !(movable(&plan[i], false) || plan[i].tail == [0x35]) { return None; }
        if moved.contains(&i) { continue; }
        moved.push(i);
        todo.extend(plan[i].values().filter_map(|v| made(v, plan)).filter(|&i| i >= start));
    }
    moved.sort_unstable();
    let read = plan[..=at].iter().flat_map(Op::values).filter(|&v| v == value).count();
    let again = need[value as usize] as usize > read;
    if moved.is_empty() && !again { return None; }
    if again { plan[at].req[0] = name; }
    for (to, &from) in moved.iter().enumerate() {
        let op = plan.remove(from);
        plan.insert(start + to, op);
    }
    if again {
        plan.insert(start + moved.len(), Op { result: Some(name), ..renamed(vec![value]) });
        *names += 1;
    }
    Some(())
}

/// No instruction: a new name for `req`, which is copied if it is read again.
fn renamed(req: Vec<u32>) -> Op {
    Op { req, imms: vec![], commutes: false, result: None, tail: vec![], gas: 0, wit: None, places: vec![], more: vec![], traits: None, call: None }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ruint::aliases::U256;

    fn op(result: Option<u32>, req: &[u32], tail: &[u8]) -> Op {
        let imms = req.iter().filter(|&&v| v & IMM != 0).map(|_| U256::from(9)).collect();
        Op { result, imms, tail: tail.to_vec(), gas: 3, ..renamed(req.to_vec()) }
    }

    /// Word 0 stored, its hash 1, `value` as word 2, and the write.
    fn write(value: Op) -> Vec<Op> {
        vec![op(None, &[0, IMM], &[0x52]), op(Some(1), &[], &[0x60, 0x40, 0x5f, 0x20]), value, op(None, &[2, 1], &[0x55])]
    }

    fn tails(plan: &[Op]) -> Vec<Vec<u8>> {
        plan.iter().map(|op| op.tail.clone()).collect()
    }

    #[test]
    fn a_value_goes_before_the_words_that_its_slot_is_hashed_from() {
        let ops = write(op(Some(2), &[IMM], &[0x35]));

        // Read once, and read again after the write.
        let (once, copies) = values_first(&ops, &[1, 1, 1]).unwrap();
        let (again, more) = values_first(&ops, &[1, 1, 2]).unwrap();

        assert_eq!((tails(&once), copies), (vec![vec![0x35], vec![0x52], vec![0x60, 0x40, 0x5f, 0x20], vec![0x55]], 0));
        assert_eq!((tails(&again), more), (vec![vec![0x35], vec![], vec![0x52], vec![0x60, 0x40, 0x5f, 0x20], vec![0x55]], 1));
        assert_eq!((&again[1].req, again[1].result, &again[4].req), (&vec![2], Some(3), &vec![3, 1]));
    }

    #[test]
    fn a_number_is_pushed_before_the_hash() {
        let mut ops = write(op(Some(2), &[IMM], &[0x35]));
        ops.remove(2);
        ops[2] = op(None, &[IMM, 1], &[0x55]);

        let (plan, copies) = values_first(&ops, &[1, 1, 0]).unwrap();

        assert_eq!((&plan[0].tail, plan[0].result, &plan[3].req, copies), (&vec![0x60, 9], Some(3), &vec![3, 1], 1));
    }

    #[test]
    fn a_value_that_the_slot_or_memory_leads_to_stays() {
        // What the slot held, a word of memory, and a sum with the slot.
        for value in [op(Some(2), &[1], &[0x54]), op(Some(2), &[IMM], &[0x51]), op(Some(2), &[1, 0], &[0x01])] {
            assert!(values_first(&write(value), &[2, 2, 1]).is_none());
        }
        // A slot that no hash gives.
        let ops = [op(Some(2), &[IMM], &[0x35]), op(None, &[2, IMM], &[0x55])];
        assert!(values_first(&ops, &[0, 0, 1]).is_none());
    }
}
