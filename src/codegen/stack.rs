use super::repeats::{Arranged, Repeat};
use super::{push_bytes, push_const, search, structured, MemoryMap, Op, Options, IMM, WORK};
use ruint::aliases::U256;
use rustc_hash::FxHashMap;
use std::cell::RefCell;

pub(super) fn matches(stack: &[u32], op: &Op) -> bool {
    let k = op.req.len();
    if stack.len() < k {
        return false;
    }
    let top = &stack[stack.len() - k..];
    let mut n = k;
    if op.commutes && k >= 2 && top[k-1] == op.req[k-2] && top[k-2] == op.req[k-1] {
        n -= 2;
    }
    while n > 0 {
        n -= 1;
        if top[n] != op.req[n] { return false; }
    }
    true
}

/// Consuming the operands must leave a copy of every value still needed
/// later, on the stack or in memory, and no immediate.
pub(super) fn legal(stack: &[u32], op: &Op, need: &[u32], mem: &[(u32, u16)]) -> bool {
    let rest = &stack[..stack.len() - op.req.len()];
    if rest.iter().any(|s| s & IMM != 0) {
        return false;
    }
    op.values().all(|v| {
        let used = op.req.iter().filter(|&&r| r == v).count() as u32;
        need[v as usize] == used || rest.contains(&v) || mem.iter().any(|&(kept, _)| kept == v)
    })
}

/// A copy may be dropped when nothing reads the value any more, or another copy exists.
pub(super) fn droppable(stack: &[u32], need: &[u32]) -> bool {
    stack.last().is_some_and(|&top| {
        top & IMM == 0
            && (need[top as usize] == 0 || stack.iter().filter(|&&s| s == top).count() >= 2)
    })
}

thread_local! {
    static SEARCH: RefCell<search::Search> = RefCell::default();
}

/// Maximum breadth-first arena before trying direct operand placement.
const MOVE_LAYOUTS: usize = 100_000;

/// What a deep search is asked: all of what it reads.
type Asked = (
    bool,
    Vec<u32>,
    Vec<u32>,
    Vec<U256>,
    Vec<Option<usize>>,
    Vec<u32>,
    Vec<bool>,
    Vec<(u32, u16)>,
    [u64; 8],
);

thread_local! {
    /// The deep searches made, each with what it found. A kernel is built
    /// again for each layout of a loop that is tried, and what leads to
    /// the loops before it is then asked again, the same: the search for
    /// the state a loop starts from is most of such a build. A deep
    /// search is not counted as work, so an answer kept changes no build.
    static DEEP: RefCell<FxHashMap<Asked, Vec<(Vec<u32>, u32, Vec<u8>)>>> = RefCell::default();
}

/// Every way found to arrange the operands of `op` within the move budget:
/// (stack before the operation executes, cost of the moves, their bytes).
pub(super) fn arrangements(
    start: &[u32],
    op: &Op,
    need: &[u32],
    dup_ok: &[bool],
    opt: &Options,
    deep: bool,
    mem: &[(u32, u16)],
) -> Vec<(Vec<u32>, u32, Vec<u8>)> {
    if deep && opt.max_moves < 4 && opt.array_base > 0 {
        return swapped_up(start, op, need, opt, mem).into_iter().collect();
    }
    if deep && !op.is_call() && start.len() > 17 && op.req.len() >= 6 {
        // Bring last uses into the accessible suffix before pushing
        // literals and duplicates, which may bury them below SWAP16.
        let mut target = start.to_vec();
        let first = start.len() - 17;
        target[first..].sort_by_key(|v| op.req.contains(v));
        if let Some((stack, spent, mut code)) = structured::restore_order(start, &target) {
            if let Some((end, more, bytes)) = swapped_up(&stack, op, need, opt, mem) {
                code.extend(bytes);
                return vec![(end, spent + more, code)];
            }
        }
    }
    if deep && !op.is_call() && op.req.len() > 10 {
        if let Some(plan) = swapped_up(start, op, need, opt, mem) {
            return vec![plan];
        }
    }
    // A limited trial counts visits up to the exact point of refusal. Keep
    // its previous hit policy, including the full deep-search inputs.
    if !deep || op.is_call() || !crate::effort::limited() {
        return arrangements_new(start, op, need, dup_ok, opt, deep, mem);
    }
    let numbers = [
        opt.max_moves as u64,
        opt.slack as u64,
        if opt.objects { u64::MAX } else { opt.runs },
        opt.kept_from as u64,
        opt.places as u64,
        opt.reach as u64,
        opt.max_swap as u64,
        u64::from(opt.small),
    ];
    let asked: Asked = (
        op.commutes,
        start.to_vec(),
        op.req.clone(),
        op.imms.clone(),
        op.places.clone(),
        need.to_vec(),
        dup_ok.to_vec(),
        mem.to_vec(),
        numbers,
    );
    if let Some(found) = DEEP.with(|deep| deep.borrow().get(&asked).cloned()) {
        return found;
    }
    let found = arrangements_new(start, op, need, dup_ok, opt, deep, mem);
    DEEP.with(|deep| deep.borrow_mut().insert(asked, found.clone()));
    found
}

/// The search itself.
pub(super) fn arrangements_new(
    start: &[u32],
    op: &Op,
    need: &[u32],
    dup_ok: &[bool],
    opt: &Options,
    deep: bool,
    mem: &[(u32, u16)],
) -> Vec<(Vec<u32>, u32, Vec<u8>)> {
    // For a wide call, compare copying every operand with moving
    // last uses into place. Avoid enumerating full stack permutations.
    if (op.is_call() || !op.more.is_empty() || op.is_unknown_call()) && op.req.len() > 4 {
        let moved = swapped_up(start, op, need, opt, mem);
        let (mut stack, mut cost, mut bytes) = (start.to_vec(), 0u32, Vec::new());
        let direct = op.req.iter().all(|&r| {
            if r & IMM != 0 {
                let k = (r & !IMM) as usize;
                let (push, gas) = match op.places.get(k).copied().flatten() {
                    Some(at) => (
                        [push_bytes(U256::from(at)), vec![0x51]].concat(),
                        if at == 0 { 5 } else { 6 },
                    ),
                    None => push_const(op.imms[k], (!opt.objects).then_some(opt.runs), opt.small),
                };
                bytes.extend(push);
                cost += gas;
            } else {
                let Some(at) = stack
                    .iter()
                    .rposition(|&s| s == r)
                    .filter(|_| dup_ok[r as usize])
                else {
                    return false;
                };
                let depth = stack.len() - at;
                if depth > 16 {
                    return false;
                }
                bytes.push(0x7f + depth as u8);
                cost += 3;
            }
            stack.push(r);
            true
        });
        if direct && legal(&stack, op, need, mem) {
            // Charge the direct plan for copies that have to be popped.
            let cleanup = op.values().filter(|&v| need[v as usize] == 1).count() as u32;
            return vec![moved
                .filter(|p| p.1 <= cost + 2 * cleanup)
                .unwrap_or((stack, cost, bytes))];
        }
        if let Some(plan) = moved {
            return vec![plan];
        }
    }
    // A wide permutation that the direct planners could not construct
    // cannot be searched exhaustively. Let the frame spiller rebuild it.
    if op.req.len() > 16 {
        return vec![];
    }
    // Before a SWAP the search has made at most deepest - 1 pushes.
    // Record this upper bound even on a move-cache hit.
    let depth = if op.is_call() || deep { opt.max_moves.max(2 * op.req.len() + 2).min(10) } else { opt.max_moves };
    super::structured::arm_cache::Uses::swap(start.len().saturating_add(depth).saturating_sub(2));
    let memo = !crate::effort::limited() || (!deep && opt.max_moves > 2);
    let asked = memo.then(|| Repeat::new(start, op, need, dup_ok, opt, deep, mem)).flatten();
    if let Some((found, work)) = asked.as_ref().and_then(Repeat::known) {
        WORK.with(|done| done.set(done.get() + work));
        return found.unwrap_or_else(|| swapped_up(start, op, need, opt, mem).into_iter().collect());
    }
    let before = WORK.with(|work| work.get());
    let layouts = crate::effort::done().layouts;
    if super::repeats::counting() {
        super::repeats::record(asked.as_ref(), start, op, need, dup_ok, opt, deep, mem);
    }
    let found = SEARCH.with_borrow_mut(|nodes| search_moves(nodes, start, op, need, dup_ok, opt, deep, mem));
    if let Some(asked) = asked {
        asked.keep(found.as_deref(), WORK.with(|work| work.get()) - before, crate::effort::done().layouts - layouts);
    }
    found.unwrap_or_else(|| swapped_up(start, op, need, opt, mem).into_iter().collect())
}

/// What the search found, or none where the operands are to be placed directly
/// instead (`swapped_up`).
#[allow(clippy::too_many_arguments)]
fn search_moves(
    nodes: &mut search::Search,
    start: &[u32],
    op: &Op,
    need: &[u32],
    dup_ok: &[bool],
    opt: &Options,
    deep: bool,
    mem: &[(u32, u16)],
) -> Option<Vec<Arranged>> {
    nodes.reset(start);
    let mut stack = Vec::new();
    let mut frontier = 0..1;
    let mut goals = Vec::new();
    // Encode each possible load once, in the same order as its moves.
    let mut loads = Vec::new();
    for (k, imm) in op.imms.iter().enumerate() {
        let (bytes, gas) = match op.places.get(k).copied().flatten() {
            Some(at) => (
                [push_bytes(U256::from(at)), vec![0x51]].concat(),
                if at == 0 { 5 } else { 6 },
            ),
            None => push_const(*imm, (!opt.objects).then_some(opt.runs), opt.small),
        };
        loads.push((IMM | k as u32, 1, gas, bytes));
    }
    for &(v, place) in mem {
        let takes = op.req.iter().filter(|&&r| r == v).count();
        if takes > 0 {
            let mut bytes = push_bytes(U256::from(MemoryMap::slot(opt.kept_from, place as usize)));
            let gas = if bytes[0] == 0x5f { 5 } else { 6 };
            bytes.push(0x51);
            loads.push((v, takes, gas, bytes));
        }
    }
    // A call takes all its arguments at once, in the function's order: the
    // search goes as deep as that may take, where nothing is found sooner.
    let deepest = if op.is_call() || deep {
        opt.max_moves.max(2 * op.req.len() + 2).min(10)
    } else {
        opt.max_moves
    };
    let mut last = deepest;
    for depth in 0..=deepest {
        if depth > last {
            break;
        }
        let next = nodes.len();
        for at in frontier {
            let Some((current, cost)) = nodes.get(at) else {
                continue;
            };
            if matches(current, op) && legal(current, op, need, mem) {
                goals.push(at);
                last = last.min(depth + opt.slack);
                continue;
            }
            // A single breadth-first layer can multiply the arena several
            // times over. Finish checking queued layouts at the budget,
            // but stop adding successors even after finding a first goal.
            if depth >= last || nodes.len() >= MOVE_LAYOUTS {
                continue;
            }
            stack.clear();
            stack.extend_from_slice(current);
            let len = stack.len();
            for (k, &(slot, takes, gas, _)) in loads.iter().enumerate() {
                if stack.iter().filter(|&&s| s == slot).take(takes).count() < takes {
                    stack.push(slot);
                    nodes.visit(&stack, at, cost + gas, 256 + k, true);
                    stack.pop();
                }
            }
            for j in 1..=len.min(16) {
                let slot = stack[len - j];
                if slot & IMM == 0 && dup_ok[slot as usize] {
                    stack.push(slot);
                    nodes.visit(&stack, at, cost + 3, 0x7f + j, true);
                    stack.pop();
                }
            }
            // Where values go to memory the stack is kept as long as a
            // SWAP reaches, and a value read for the last time lies
            // anywhere in it: a swap to any depth brings it up, where a
            // copy would leave it to be dropped.
            let max_swap = if opt.places > 0 {
                opt.reach.max(opt.max_swap)
            } else {
                opt.max_swap
            };
            let (last_step, pushed) = nodes.previous(at);
            for j in 1..=max_swap.min(len.saturating_sub(1)) {
                // Past the depth of the search as given, only to bring up
                // what the operation reads.
                if j > opt.max_swap && !op.req.contains(&stack[len - 1 - j]) {
                    continue;
                }
                if stack[len - 1] != stack[len - 1 - j] {
                    stack.swap(len - 1, len - 1 - j);
                    if last_step == 0x8f + j && !pushed {
                        nodes.inverse(len);
                    } else {
                        nodes.visit(&stack, at, cost + 3, 0x8f + j, true);
                    }
                    stack.swap(len - 1, len - 1 - j);
                }
            }
            if droppable(&stack, need) {
                if pushed { nodes.inverse(len - 1); }
                else { nodes.visit(&stack[..len - 1], at, cost + 2, 0x50, true); }
            }
            nodes.count();
        }
        frontier = next..nodes.len();
        if frontier.is_empty() {
            break;
        }
    }
    nodes.measured();
    // A search that went deep where the first found nothing is not counted:
    // what a build is given to try next stays what it was.
    if !deep {
        WORK.with(|work| work.set(work.get() + nodes.len() as u64));
    }
    if (deep || nodes.len() >= MOVE_LAYOUTS || opt.array_base > 0 && opt.max_moves < 4)
        && goals.is_empty()
    {
        return None;
    }
    Some(goals.into_iter().map(|at| nodes.result(at, &loads)).collect())
}

/// Arrange last uses before pushing the trailing constants and copies.
/// Keep the original strategy available when a later DUP would be too deep.
pub(super) fn swapped_up(
    start: &[u32],
    op: &Op,
    need: &[u32],
    opt: &Options,
    mem: &[(u32, u16)],
) -> Option<(Vec<u32>, u32, Vec<u8>)> {
    let plan = swapped_up_order(start, op, need, opt, mem);
    let n = op.req.len();
    if !op.commutes || n < 2 || op.req[n - 2] == op.req[n - 1] || matches!(plan, Some((_, 0, _))) {
        return plan;
    }
    // The split between dying operands and trailing copies depends on
    // their order. Reverse only the top pair, never a modulus below it.
    let mut other = op.clone();
    other.req.swap(n - 2, n - 1);
    plan.into_iter()
        .chain(swapped_up_order(start, &other, need, opt, mem))
        .min_by_key(|p| p.1)
}

fn swapped_up_order(
    start: &[u32],
    op: &Op,
    need: &[u32],
    opt: &Options,
    mem: &[(u32, u16)],
) -> Option<(Vec<u32>, u32, Vec<u8>)> {
    let spare = |v: u32| {
        usize::from(
            v & IMM == 0
                && !mem.iter().any(|&(x, _)| x == v)
                && need[v as usize] as usize > op.req.iter().filter(|&&x| x == v).count(),
        )
    };
    let split = op
        .req
        .iter()
        .enumerate()
        .rfind(|&(i, &v)| {
            start.iter().filter(|&&x| x == v).count()
                > spare(v) + op.req[..i].iter().filter(|&&x| x == v).count()
        })
        .map_or(0, |(i, _)| i + 1);
    let push = |stack: &mut Vec<u32>, bytes: &mut Vec<u8>, v: u32| -> Option<u32> {
        let cost;
        if v & IMM != 0 {
            let slot = (v & !IMM) as usize;
            let (push, gas) = match op.places.get(slot).copied().flatten() {
                Some(place) => (
                    [push_bytes(U256::from(place)), vec![0x51]].concat(),
                    if place == 0 { 5 } else { 6 },
                ),
                None => push_const(op.imms[slot], (!opt.objects).then_some(opt.runs), opt.small),
            };
            bytes.extend(push);
            cost = gas;
        } else if let Some(pos) = stack.iter().rposition(|&s| s == v) {
            let depth = stack.len() - pos;
            if depth > 16 {
                return None;
            }
            bytes.push(0x7f + depth as u8);
            cost = 3;
        } else {
            let slot = mem.iter().find(|e| e.0 == v)?.1;
            let addr = MemoryMap::slot(opt.kept_from, slot as usize);
            bytes.extend(push_bytes(U256::from(addr)));
            bytes.push(0x51);
            cost = if addr == 0 { 5 } else { 6 };
        }
        stack.push(v);
        Some(cost)
    };
    let attempt = |k: usize| {
        let (mut stack, mut bytes, mut cost) = (start.to_vec(), Vec::new(), 0u32);
        for (at, &v) in op.req[..k].iter().enumerate() {
            if op.req[..at].contains(&v) {
                continue;
            }
            let wanted = op.req[..k].iter().filter(|&&r| r == v).count() + spare(v);
            while stack.iter().filter(|&&s| s == v).count() < wanted {
                cost += push(&mut stack, &mut bytes, v)?;
            }
        }
        let len = stack.len();
        // A parked prefix below the accessible suffix needs no swaps.
        if len < k || k > 17 {
            return None;
        }
        for (at, &v) in (len - k..len).zip(&op.req) {
            // The top two operands may already be in the other legal
            // order. For modular arithmetic the modulus stays below both.
            if k == op.req.len() && op.commutes && at + 2 == len && matches(&stack, op) {
                break;
            }
            if stack[at] == v {
                continue;
            }
            // The copy nearest the top that is in no place already filled.
            let from = (0..len)
                .rev()
                .find(|&i| stack[i] == v && !(len - k..at).contains(&i))?;
            if len - from > 17 {
                return None;
            }
            for other in [from, at] {
                if other != len - 1 {
                    stack.swap(len - 1, other);
                    bytes.push(0x8f + (len - 1 - other) as u8);
                    cost += 3;
                }
            }
        }
        for &v in &op.req[k..] {
            cost += push(&mut stack, &mut bytes, v)?;
        }
        (matches(&stack, op) && legal(&stack, op, need, mem)).then_some((stack, cost, bytes))
    };
    let full = op.req.len();
    let plan = attempt(split);
    if split == full || split == 0 && plan.is_some() {
        return plan;
    }
    plan.into_iter().chain(attempt(full)).min_by_key(|p| p.1)
}

/// Swaps and pops that bring the stack to a layout accepted by `done`: the
/// cheapest, or where that search is too wide, first every copy nothing reads
/// dropped one at a time and then the cheapest from there.
pub(super) fn settle(
    start: &[u32],
    need: &[u32],
    done: impl Fn(&[u32]) -> bool,
) -> Option<(Vec<u32>, u32, Vec<u8>)> {
    // A wide frontier of interchangeable dead slots is expensive. Try a
    // short joint search before clearing those slots and searching again.
    let (stack, cost, mut bytes) = cleared(start, need);
    let budget = if cost == 0 { 400_000 } else { 24_000 };
    if let Some(found) = settle_search(start, need, &done, budget) {
        return Some(found);
    }
    // Nothing to drop: the same search again, which found nothing.
    if cost == 0 {
        return None;
    }
    let (stack, more, rest) = settle_search(&stack, need, &done, 400_000)?;
    bytes.extend(rest);
    Some((stack, cost + more, bytes))
}

/// `start` with every copy nothing reads dropped, one at a time: the
/// stack left, what the swaps and pops cost, and their bytes.
pub(super) fn cleared(start: &[u32], need: &[u32]) -> (Vec<u32>, u32, Vec<u8>) {
    let (mut stack, mut cost, mut bytes) = (start.to_vec(), 0, Vec::new());
    loop {
        let dead = |at: usize| {
            let v = stack[at];
            v & IMM == 0 && (need[v as usize] == 0 || stack[..at].contains(&v))
        };
        // The shallowest such copy, within reach of a SWAP.
        let Some(depth) = (0..stack.len().min(17)).find(|&depth| dead(stack.len() - 1 - depth))
        else {
            break;
        };
        if depth > 0 {
            let top = stack.len() - 1;
            stack.swap(top, top - depth);
            bytes.push(0x8f + depth as u8);
            cost += 3;
        }
        stack.pop();
        bytes.push(0x50);
        cost += 2;
    }
    (stack, cost, bytes)
}

/// `cleared`, toward a layout the stack is to come to: where the value
/// on top is read later and the place it has in `layout` is now held
/// by a copy nothing reads, the two are swapped and the copy dropped,
/// so that the value lies where it is wanted for the one swap that
/// dropping the copy takes anyway. A value a side of a branch computes
/// for a word the other side leaves as it was comes so into the word's
/// place. Else the shallowest such copy is dropped, as in `cleared`.
pub(super) fn cleared_toward(
    start: &[u32],
    need: &[u32],
    layout: &[u32],
) -> (Vec<u32>, u32, Vec<u8>) {
    let (mut stack, mut cost, mut bytes) = (start.to_vec(), 0, Vec::new());
    loop {
        let dead = |at: usize| {
            let v = stack[at];
            v & IMM == 0 && (need[v as usize] == 0 || stack[..at].contains(&v))
        };
        let len = stack.len();
        // The stack beside the layout, from the bottom: a value that
        // stays lies where the layout has it; a copy nothing reads
        // holds the place of the layout's next value where that one
        // lies above it, and is else only in the way.
        let (mut wanted, mut next) = (vec![None; len], 0);
        for at in 0..len {
            let Some(&want) = layout.get(next) else { break };
            if stack[at] == want && !dead(at) {
                next += 1;
            } else if dead(at) {
                if (at + 1..len).any(|above| stack[above] == want && !dead(above)) {
                    wanted[at] = Some(want);
                    next += 1;
                }
            } else {
                break;
            }
        }
        let home = (1..len.min(17))
            .find(|&depth| !dead(len - 1) && wanted[len - 1 - depth] == Some(stack[len - 1]));
        let Some(depth) = home.or_else(|| (0..len.min(17)).find(|&depth| dead(len - 1 - depth)))
        else {
            break;
        };
        if depth > 0 {
            stack.swap(len - 1, len - 1 - depth);
            bytes.push(0x8f + depth as u8);
            cost += 3;
        }
        stack.pop();
        bytes.push(0x50);
        cost += 2;
    }
    (stack, cost, bytes)
}

pub(super) fn settle_search(
    start: &[u32],
    need: &[u32],
    done: &impl Fn(&[u32]) -> bool,
    budget: usize,
) -> Option<(Vec<u32>, u32, Vec<u8>)> {
    // Release the thread-local borrow in case `done` starts another search.
    let mut nodes = SEARCH.take();
    let found = settle_search_in(&mut nodes, start, need, done, budget);
    SEARCH.set(nodes);
    found
}

fn settle_search_in(
    nodes: &mut search::Search,
    start: &[u32],
    need: &[u32],
    done: &impl Fn(&[u32]) -> bool,
    budget: usize,
) -> Option<(Vec<u32>, u32, Vec<u8>)> {
    nodes.reset(start);
    let mut stack = Vec::new();
    let mut at = 0;
    while at < nodes.len() && nodes.len() < budget {
        let (current, cost) = nodes.get(at).unwrap();
        if done(current) {
            return Some(nodes.result(at, &[]));
        }
        stack.clear();
        stack.extend_from_slice(current);
        let len = stack.len();
        if droppable(&stack, need) {
            nodes.visit(&stack[..len - 1], at, cost + 2, 0x50, false);
        }
        for j in 1..=16.min(len.saturating_sub(1)) {
            if stack[len - 1] != stack[len - 1 - j] {
                stack.swap(len - 1, len - 1 - j);
                nodes.visit(&stack, at, cost + 3, 0x8f + j, false);
                stack.swap(len - 1, len - 1 - j);
            }
        }
        nodes.count();
        at += 1;
    }
    None
}

/// The deep memo affects visit limits inside a bounded trial. Never
/// discard it while such a trial can still consult it.
pub(super) fn finish_frame() {
    SEARCH.with_borrow_mut(search::Search::release_large);
    if !crate::effort::limited() { DEEP.take(); }
}
