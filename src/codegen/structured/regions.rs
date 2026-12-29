use super::*;

/// A chain of tests of one node against numbers below 32, `ite (eq n c0)
/// x0 (ite (eq n c1) x1 ...)`: laid out as one JUMP to a place read from
/// a table of bytes by the node, each side a block of its own after it
/// (`Emitter::switch`).
#[derive(Clone)]
pub(super) struct Switch {
    pub(super) sel: u32,
    /// Each test, from the outermost: its branch, the number the node is
    /// compared with, and the side taken where they are equal.
    pub(super) links: Vec<(usize, usize, usize)>,
    /// The side taken where the node is none of those.
    pub(super) default: usize,
    /// The name the table has as a value on the stack, where it is pushed
    /// before the node is computed.
    pub(super) table: u32,
    /// What the sides not taken compute beside the next test, each with
    /// the number of its test in the chain: no place lies between two
    /// tests, so every side past that test computes it for itself.
    pub(super) before: Vec<(usize, usize)>,
}

/// The number a node is at most, where it is an AND with a number below
/// 32: the lower check then asks a place of the jump for each value up to
/// that number alone (`waysOf`, in `Check.lean`).
pub(super) fn mask_of(low: &Lowered, sel: u32) -> Option<usize> {
    let number = |x: u32| match low.ops[x as usize] {
        LOp::Num(v) if v < U256::from(32) => Some(v.to::<usize>()),
        _ => None,
    };
    match low.ops[sel as usize] {
        LOp::And(a, b) => number(b).or(number(a)),
        _ => None,
    }
}

/// The chains of `low` that may be laid out so, by the branch each starts
/// with; the branches inside them; and their tests, which then no
/// instruction computes. A test is an `Eq` of the node and a number, read
/// by its branch alone, and the side not taken holds the next test, its
/// branch and nothing else but operations that only compute.
pub(super) fn find_switches(low: &Lowered, region: &[usize], arms: &HashMap<usize, (usize, usize)>, uses: &[u32]) -> (HashMap<usize, Switch>, HashSet<usize>, Vec<usize>) {
    let n = low.ops.len();
    let number = |x: u32| match low.ops[x as usize] {
        LOp::Num(v) if v < U256::from(32) => Some(v.to::<usize>()),
        _ => None,
    };
    let test = |c: u32| match low.ops[c as usize] {
        LOp::Eq(a, b) if uses[c as usize] == 1 => number(b).map(|k| (a, k)).or(number(a).map(|k| (b, k))),
        _ => None,
    };
    let (mut switches, mut inside, mut tests) = (HashMap::new(), HashSet::new(), Vec::new());
    let computes = |op: &LOp| {
        let t = op.traits();
        t.speculatable && t.cost == CostClass::O1
    };
    // From the outermost: a branch has a higher number than those inside it.
    for id in (0..n).rev() {
        let LOp::Ite(c, _, y) = low.ops[id] else { continue };
        if inside.contains(&id) || !arms.contains_key(&id) {
            continue;
        }
        let Some((sel, first)) = test(c) else { continue };
        // A node known to be at most a number is tested against less: the
        // number itself is the side of no test's, as the checker reads it.
        let within = |k: usize| mask_of(low, sel).is_none_or(|mask| k < mask);
        if !within(first) {
            continue;
        }
        let (mut links, mut conds, mut cur, mut next) = (vec![(id, first, arms[&id].0)], vec![c as usize], id, y);
        let mut before = Vec::new();
        loop {
            let other = arms[&cur].1;
            let LOp::Ite(c2, _, y2) = low.ops[next as usize] else { break };
            if region[next as usize] != other || !arms.contains_key(&(next as usize)) {
                break;
            }
            let Some((sel2, k)) = test(c2) else { break };
            let beside: Vec<usize> = (0..n).filter(|&i| region[i] == other && i != next as usize && i != c2 as usize).collect();
            let alone = beside.iter().all(|&i| computes(&low.ops[i]));
            if sel2 != sel || !alone || !within(k) || links.iter().any(|link| link.1 == k) {
                break;
            }
            before.extend(beside.into_iter().map(|i| (i, links.len() - 1)));
            links.push((next as usize, k, arms[&(next as usize)].0));
            conds.push(c2 as usize);
            (cur, next) = (next as usize, y2);
        }
        if links.len() < 2 {
            continue;
        }
        inside.extend(links[1..].iter().map(|link| link.0));
        tests.extend(conds);
        switches.insert(id, Switch { sel, links, default: arms[&cur].1, table: 0, before });
    }
    (switches, inside, tests)
}

/// The order of `low`'s operations with each that only computes moved to
/// just before the first that reads it. A reader inside a side of a branch
/// counts as the branch. None where that is the order as written, or where
/// the kernel has what is laid out by the place of an operation: a
/// requirement, a loop, a hash a bit places.
pub(super) fn late_order(low: &Lowered, region: &[usize], arms: &HashMap<usize, (usize, usize)>) -> Option<Vec<usize>> {
    let n = low.ops.len();
    if !low.requires.is_empty() || low.loops.iter().any(|l| l.count.is_some()) || low.ops.iter().any(|op| on_array(op) || matches!(op, LOp::Sel(..))) {
        return None;
    }
    // The branch each side belongs to.
    let owner: HashMap<usize, usize> = arms.iter().flat_map(|(&ite, &(taken, other))| [(taken, ite), (other, ite)]).collect();
    // Where a reader stands for an operation of region `home`: itself, or
    // the branch of `home` it lies inside; the end, if it is the branch a
    // side's value goes to.
    let seen_from = |reader: usize, home: usize| -> usize {
        let mut at = reader;
        while region[at] != home {
            match owner.get(&region[at]) {
                Some(&ite) => at = ite,
                None => return usize::MAX,
            }
        }
        at
    };
    let mut readers: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (id, op) in low.ops.iter().enumerate() {
        match *op {
            LOp::Ite(c, x, y) => {
                readers[c as usize].push(id);
                // A side's value is read where the side ends.
                for (value, side) in [(x, arms.get(&id).map(|a| a.0)), (y, arms.get(&id).map(|a| a.1))] {
                    readers[value as usize].push(if Some(region[value as usize]) == side { usize::MAX } else { id });
                }
            }
            LOp::LoopOut(l, _) => low.loops[l as usize].init.iter().for_each(|&x| readers[x as usize].push(id)),
            _ => op.reads(low.word[id]).into_iter().for_each(|(x, _)| readers[x as usize].push(id)),
        }
    }
    low.outputs.iter().for_each(|&o| readers[o as usize].push(usize::MAX));
    let moves = |op: &LOp| op.traits().speculatable
        && !matches!(op, LOp::Input(_) | LOp::Const(_) | LOp::Var(_) | LOp::Word(_) | LOp::Num(_));
    let mut anchor: Vec<usize> = (0..n).collect();
    for id in (0..n).rev() {
        if !moves(&low.ops[id]) || readers[id].is_empty() {
            continue;
        }
        anchor[id] = readers[id]
            .iter()
            .map(|&reader| if reader == usize::MAX { usize::MAX } else { anchor.get(seen_from(reader, region[id])).copied().unwrap_or(usize::MAX) })
            .min()
            .expect("it has a reader");
    }
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|&id| (anchor[id], id));
    (order != (0..n).collect::<Vec<_>>()).then_some(order)
}

/// The order of `low`'s operations with each run where the first that reads
/// it needs it, from the words returned back: of the operands of one
/// operation, the one at the end of the longest chain first, so that the
/// fewest values wait on the stack for the others. The results of a call
/// are made together, where the first of them is needed. `late_order`
/// moves an operation to before the branch or the call that reads it, and
/// in a kernel with neither moves nothing. None where this is the order
/// as written, or where the kernel has what is laid out by the place of
/// an operation: a branch, a requirement, a loop, a hash.
pub(super) fn needed_order(low: &Lowered) -> Option<Vec<usize>> {
    let n = low.ops.len();
    // Move a function as one unit only if its entire body may move.
    fn reorderable(low: &Lowered) -> bool {
        low.requires.is_empty() && low.ran.is_empty()
            && low.loops.iter().all(|l| l.count.is_none() && reorderable(&l.body))
            && low.ops.iter().all(|op| op.traits().speculatable || matches!(op, LOp::LoopOut(..)))
    }
    if !reorderable(low) {
        return None;
    }
    let reads = |id: usize| -> Vec<usize> {
        match low.ops[id] {
            LOp::LoopOut(l, _) => low.loops[l as usize].init.iter().map(|&x| x as usize).collect(),
            op => op.reads(low.word[id]).into_iter().map(|(x, _)| x as usize).collect(),
        }
    };
    let mut height = vec![0usize; n];
    for id in 0..n {
        height[id] = reads(id).iter().map(|&x| height[x] + 1).max().unwrap_or(0);
    }
    // What is read from the call or pushed is made where it is first read
    // whatever its place (`Builder::load`): it keeps the place it has.
    let leaf = |op: &LOp| matches!(op, LOp::Input(_) | LOp::Const(_) | LOp::Var(_) | LOp::Word(_) | LOp::Num(_));
    let mut placed: Vec<bool> = low.ops.iter().map(leaf).collect();
    let mut order: Vec<usize> = (0..n).filter(|&id| placed[id]).collect();
    let mut todo: Vec<(usize, bool)> = low.outputs.iter().rev().map(|&o| (o as usize, false)).collect();
    while let Some((id, ready)) = todo.pop() {
        if placed[id] {
            continue;
        }
        if ready {
            let together: Vec<usize> = match low.ops[id] {
                LOp::LoopOut(l, _) => (0..n).filter(|&i| matches!(low.ops[i], LOp::LoopOut(of, _) if of == l)).collect(),
                _ => vec![id],
            };
            together.iter().for_each(|&i| placed[i] = true);
            order.extend(together);
            continue;
        }
        todo.push((id, true));
        // The last pushed is the first made: the tallest, and of two as
        // tall the one written first.
        let mut operands = reads(id);
        operands.reverse();
        operands.sort_by_key(|&x| height[x]);
        todo.extend(operands.into_iter().filter(|&x| !placed[x]).map(|x| (x, false)));
    }
    // What no word returned reads, after everything.
    order.extend((0..n).filter(|&id| !placed[id]));
    (order != (0..n).collect::<Vec<_>>()).then_some(order)
}

/// The parts of the hashes of `low` that are stored before its first
/// branch: the same word at the same place in hashes on more than one side
/// of its branches, a word that is there from the start, and bytes no
/// other part's store runs over. Each with the offset its word is stored at.
pub(super) fn parts_ahead(low: &Lowered, region: &[usize], arms: &HashMap<usize, (usize, usize)>, skip: &[usize], cascade: bool) -> Vec<(u32, usize)> {
    let mut found: BTreeMap<(usize, u32, (u8, u8)), HashSet<usize>> = BTreeMap::new();
    for (id, op) in low.ops.iter().enumerate() {
        let LOp::HashOf(parts) = *op else { continue };
        if skip.contains(&id) {
            continue;
        }
        let (words, cuts) = (parts.words(), parts.cuts());
        let (_, at) = window(&cuts);
        for i in (0..cuts.len()).filter(|&i| cuts[i].1 > 0) {
            found.entry((at[i], words[i], cuts[i])).or_default().insert(region[id]);
        }
    }
    // (the bytes a part's store runs over, the bytes it is to hold)
    let span = |&(at, _, (from, len)): &(usize, u32, (u8, u8))| match (from, len) {
        (31, 1) => (at, at + 1, at, at + 1),
        _ => (at - from as usize, at - from as usize + 32, at, at + len as usize),
    };
    let meet = |a: (usize, usize), b: (usize, usize)| a.0 < b.1 && b.0 < a.1;
    let leaf = |w: u32| matches!(low.ops[w as usize], LOp::Const(_) | LOp::Num(_) | LOp::Input(_) | LOp::Word(_) | LOp::Var(_));
    // A store shared by some methods must not expand memory in the
    // others. Two covered siblings cover their parent, recursively.
    let mut parent = vec![(0, 0); 1 + arms.len() * 2];
    for (&id, &(left, right)) in arms {
        parent[left] = (region[id], right);
        parent[right] = (region[id], left);
    }
    let covers = |sides: &HashSet<usize>| {
        let mut covered = sides.clone();
        for &side in sides {
            let mut at = side;
            while at != 0 {
                let (up, sibling) = parent[at];
                if !covered.contains(&sibling) || !covered.insert(up) { break; }
                at = up;
            }
        }
        covered.contains(&0)
    };
    let mut kept: Vec<(usize, u32, (u8, u8))> = Vec::new();
    for (key, sides) in &found {
        if sides.len() < 2 || !leaf(key.1) || key.2 == (31, 1) || !covers(sides) {
            continue;
        }
        let holds = (span(key).2, span(key).3);
        // An earlier prologue store may overrun its own slice. The
        // present store restores the following bytes before any read.
        let run_over = found.keys().any(|other| other != key
            && (!cascade || !kept.contains(other))
            && meet((span(other).0, span(other).1), holds));
        let with_kept = kept.iter().any(|other|
            meet((span(key).0, span(key).1), (span(other).2, span(other).3)));
        if !run_over && !with_kept {
            kept.push(*key);
        }
    }
    kept.iter().map(|key| (key.1, span(key).0)).collect()
}

/// Replace the SSA edge with an indivisible PUSH/ADD. Even a pressure
/// schedule cannot separate the PUSH from its consumer, pool it or spill it.
/// Keep the original definition for mixed uses (e.g. a calldata copy).
pub(super) fn immediate_offsets(low: &Lowered, places: &Places, opt: &Options, in_loop: bool, ops: &mut [Vec<Op>]) -> HashMap<u32, u32> {
    let mut literals = HashMap::new();
    for (&id, &offset) in &places.offsets {
        if !offset { continue; }
        let LOp::ShlBy(shift, index) = low.ops[id as usize] else { continue };
        let (LOp::Num(five), LOp::Num(k)) = (low.ops[shift as usize], low.ops[index as usize]) else { continue };
        if five != U256::from(5) || k > U256::from(u32::MAX) { continue; }
        let [op] = ops[id as usize].as_slice() else { continue };
        if op.result == Some(id) && op.wit == Some(id) && op.values().next().is_none() {
            literals.insert(id, k << 5);
        }
    }
    if literals.is_empty() { return HashMap::new(); }
    let mut keep = HashSet::new();
    keep.extend(low.outputs.iter().copied());
    keep.extend(low.stop_at);
    keep.extend(low.requires.iter().flat_map(|r| std::iter::once(r.0).chain(r.2.iter().copied())));
    for lp in &low.loops {
        keep.extend(lp.init.iter().copied());
        keep.extend(lp.count);
    }
    let mut witnesses = HashMap::new();
    // Fuse the literal with the memory instruction. Only the store's
    // value remains an input. The array rename still orders later uses.
    let mut direct = HashMap::new();
    // In a loop the reduced candidate can fold the complete invariant
    // address. entries only contains bases agreed on by every caller.
    let fixed = opt.static_entries || in_loop && opt.reduce;
    // At offset zero, even the immediate-only schedule can replace a
    // local base copy and PUSH0 ADD with a checked literal store. Keep
    // the carried base available to the loop scheduler. Heap addresses
    // have no fixed entry witness and must retain the address addition.
    for (&addr, &d) in &places.entries {
        let LOp::WAdd(base, off) = low.ops[addr as usize] else { continue };
        let Some(address) = opt.array_base.checked_add(d) else { continue };
        let Some(&bytes) = literals.get(&off) else { continue };
        if fixed || (bytes == U256::ZERO && matches!(low.ops[base as usize], LOp::Base(_))) {
            direct.insert(addr, (off, address));
        }
    }
    for (i, group) in ops.iter_mut().enumerate() {
        // Branches read the test and arms directly, outside the scheduler.
        if let LOp::Ite(c, x, y) = low.ops[i] { keep.extend([c, x, y]); }
        for op in group {
            if let LOp::MLoad(addr) | LOp::MStore(addr, ..) = low.ops[i] {
                if let Some(&(off, address)) = direct.get(&addr) {
                    if (op.tail == [0x52] || fixed && op.tail == [0x51])
                        && op.req.last() == Some(&addr) && op.wit == Some(i as u32) {
                        op.req.pop();
                        let opcode = op.tail[0];
                        op.tail = push_bytes(U256::from(address));
                        op.tail.push(opcode);
                        op.gas += 3;
                        witnesses.insert(i as u32, off);
                    }
                }
            }
            if let LOp::WAdd(base, off) = low.ops[i] {
                if let Some(&bytes) = literals.get(&off) {
                    if op.tail == [0x01] && op.req == [base, off] && op.wit == Some(i as u32) {
                        op.req.pop();
                        op.commutes = false;
                        op.tail = push_bytes(bytes);
                        op.tail.push(0x01);
                        op.gas += if bytes.is_zero() { 2 } else { 3 };
                        witnesses.insert(i as u32, off);
                    }
                }
            }
            keep.extend(op.values());
        }
    }
    for addr in direct.keys() {
        if !keep.contains(addr) {
            ops[*addr as usize].clear();
            witnesses.remove(addr);
        }
    }
    for &off in witnesses.values() {
        if !keep.contains(&off) { ops[off as usize].clear(); }
    }
    witnesses
}

/// Reuse a scaled induction variable for constant displacements. Stay
/// within one region or use a definition before the first branch, so
/// the shift dominates the add. Keep the index witness for nextOff.
pub(super) fn reduce_offsets(low: &Lowered, places: &Places, order: &[usize], region: &[usize], ops: &mut [Vec<Op>]) {
    let mut scaled = HashMap::new();
    let mut before = HashMap::new();
    let mut entry = true;
    for &id in order {
        entry &= region[id] == 0 && !matches!(low.ops[id], LOp::Ite(..) | LOp::LoopOut(..));
        let Some(&offset) = places.offsets.get(&(id as u32)) else { continue };
        let LOp::ShlBy(_, index) = low.ops[id] else { continue };
        if let LOp::Num(k) = low.ops[index as usize] {
            let [op] = ops[id].as_mut_slice() else { continue };
            if k > U256::ZERO && k <= U256::from(u32::MAX) && op.req == [IMM, IMM | 1] && op.wit.is_some() {
                op.req.clear();
                op.imms.clear();
                op.places.clear();
                op.tail = push_bytes(k << 5);
            }
            continue;
        }
        if !offset { continue; }
        scaled.insert((region[id], index), id as u32);
        if entry { before.insert(index, id as u32); }
        let LOp::WAdd(i, k) = low.ops[index as usize] else { continue };
        let LOp::Num(d) = low.ops[k as usize] else { continue };
        let Some(&prev) = scaled.get(&(region[id], i)).or_else(|| before.get(&i)) else { continue };
        // SHL and ADD cost the same. Extending the scaled value's
        // lifetime only pays when the unscaled increment goes away.
        if low.outputs.contains(&index) || low.stop_at == Some(index)
            || low.requires.iter().any(|(v, _, data)| *v == index || data.contains(&index))
            || low.loops.iter().any(|lp| lp.init.contains(&index) || lp.count == Some(index)) {
            continue;
        }
        // A direct counter with just a local range check still dies
        // at that check. Neither displacement crosses a back edge.
        let mut dead = true;
        let checked = low.ops.iter().enumerate().all(|(j, op)| {
            if j == id || !op.reads(false).iter().any(|&(v, _)| v == index) { return true; }
            dead = false;
            matches!(low.ops[i as usize], LOp::Turns) && matches!(op, LOp::Lt(x, _) if *x == index)
        });
        if !checked || dead && !matches!(ops[index as usize].as_slice(), [add] if add.tail == [0x01] && add.result == Some(index)) {
            continue;
        }
        // nextOff checks the displacement modulo 2^256. Keep
        // even a wrapped displacement if it fits an ordinary short
        // literal (no synthesized arithmetic or pool load).
        let bytes: U256 = d << 5;
        if bytes.byte_len() > 5 { continue; }
        let [op] = ops[id].as_mut_slice() else { continue };
        if op.tail != [0x1b] || op.req != [index, IMM] || op.wit.is_none() { continue; }
        // nextOff needs a literal on top of the offset. Keep the
        // pair together even when a scheduler would pool the constant.
        op.req = vec![prev];
        op.imms.clear();
        op.places.clear();
        op.tail = push_bytes(bytes);
        op.tail.push(0x01);
        op.gas += if bytes.is_zero() { 2 } else { 3 };
        if dead { ops[index as usize].clear(); }
    }
}

/// Stage the common leading slices of the first hashes of sibling
/// cases. A leading scalar arm can leave a shared prefix computation
/// between tests. Move its constant-cost dependencies with the stores.
/// Builder::held tracks other writes, including overlapping tails.
pub(super) fn switch_prefix(b: &mut Builder, switch: &Switch, order: &[usize], region: &[usize], ops: &mut Vec<Op>) {
    let mut rows = Vec::new();
    for side in switch.links.iter().map(|l| l.2).chain([switch.default]) {
        // A scalar arm cannot observe the staged scratch bytes. Reject
        // nested branches (their children have other region IDs) and
        // memory effects outside hash scratch, including read-only loads.
        let first = order.iter().copied().find(|&id| {
            if region[id] != side { return false; }
            let op = b.low.ops[id];
            let t = op.traits();
            b.writes(id) || matches!(op, LOp::Ite(..)) || t.writes != MemDomain::NONE
                || !matches!(t.reads, MemDomain::NONE | MemDomain::CALLDATA)
        });
        let Some(id) = first else { continue };
        let LOp::HashOf(parts) = b.low.ops[id] else { return };
        rows.push(parts);
    }
    if rows.len() < 2 { return; }
    let (words, cuts) = (rows[0].words(), rows[0].cuts());
    let (start, at) = window(&cuts);
    if start != 0 || rows.iter().any(|row| row.cuts() != cuts) { return; }
    let here = region[switch.links[0].0];
    let movable = |id| switch.before.iter().any(|&(i, _)| i == id);
    if switch.before.iter().any(|&(id, _)| b.writes(id)) { return; }
    let mut held = b.held.remove(&here).unwrap_or_default();
    for (i, &(from, len)) in cuts.iter().enumerate() {
        let word = words[i];
        if len == 0 { continue; }
        if (from != 0 && (from,len) != (31,1)) || !(matches!(b.low.ops[word as usize], LOp::Num(_) | LOp::Var(_))
            || movable(word as usize)
            || region[word as usize] == here && order.iter().take_while(|&&id| id != switch.links[0].0).any(|&id| id == word as usize))
            || rows.iter().any(|row| row.words()[i] != word) { break; }
        let to = at[i];
        held.resize(held.len().max(to + 32), None);
        if (0..len).all(|j| held[to + j as usize] == Some((word, from + j))) { continue; }
        if (from,len) == (31,1) {
            b.emit(ops, &[word], false, false, None, 0x53, 3, Some(U256::from(to)));
            held[to] = Some((word, 31));
            continue;
        }
        b.emit(ops, &[word], false, false, None, 0x52, 3, Some(U256::from(to)));
        for j in 0..32 { held[to + j] = Some((word, j as u8)); }
    }
    b.held.insert(here, held);
}

/// Keep a private shift and mask adjacent to dispatch. Otherwise a
/// preceding switch can leave the selector live across its join, hiding
/// the extraction from the dispatch planner. Move only the two scalar operations.
fn defer_selector(b: &Builder, sw: &Switch, region: &[usize], ops: &mut [Vec<Op>], made: &mut Vec<Op>) {
    let low = b.low;
    let sel = sw.sel as usize;
    let LOp::And(s, _) = low.ops[sel] else { return };
    let shift = s as usize;
    if !matches!(low.ops[shift], LOp::ShrBy(..)) || !sw.ordered(low)
        || b.uses[shift] != 1 || b.uses[sel] as usize != sw.links.len() { return; }
    for id in [shift, sel] {
        let [op] = ops[id].as_slice() else { return };
        if region[id] != region[sw.links[0].0] || op.result != Some(id as u32)
            || b.writes(id) || low.stop_at == Some(id as u32)
            || low.requires.iter().any(|(v, _, args)| *v as usize == id || args.contains(&(id as u32)))
            || low.loops.iter().any(|lp| lp.init.contains(&(id as u32))) { return; }
    }
    made.append(&mut ops[shift]);
    made.append(&mut ops[sel]);
}

/// The stack operations of each operation of `region`, in the order they
/// run, its branches' sides first. A side starts with what the bytes hashes
/// take held before the branch, and after it they hold what neither side
/// changed.
#[allow(clippy::too_many_arguments)]
pub(super) fn build_ops(switches: &HashMap<usize, Switch>, b: &mut Builder, low: &Lowered, order: &[usize], region: &[usize], arms: &HashMap<usize, (usize, usize)>, which: usize, ops: &mut Vec<Vec<Op>>) -> Result<(), String> {
    for &id in order.iter().filter(|&&id| region[id] == which) {
        let mut made = Vec::new();
        let switch = switches.get(&id);
        if let Some(sw) = switch { switch_prefix(b, sw, order, region, &mut made); }
        if let Some(&(taken, other)) = arms.get(&id) {
            let before = b.held.get(&which).cloned();
            for side in [other, taken] {
                match &before {
                    Some(held) => b.held.insert(side, held.clone()),
                    None => b.held.remove(&side),
                };
                build_ops(switches, b, low, order, region, arms, side, ops)?;
            }
            if let Some(before) = before {
                let same = |side: usize, k: usize| b.held.get(&side).and_then(|held| held.get(k)) == Some(&before[k]);
                let kept: Vec<Option<(u32, u8)>> = (0..before.len()).map(|k| before[k].filter(|_| same(other, k) && same(taken, k))).collect();
                b.held.insert(which, kept);
            }
            // The checker knows nothing of memory where the sides meet.
            if b.joins.contains(&id) { b.held.remove(&which); }
        }
        if let Some(sw) = switch {
            // find_switches lists speculatable, constant-cost operations
            // in dependency order (outer tests first, then by node ID).
            // Pull just the inputs of the staged stores out of the arms.
            if !made.is_empty() && !sw.before.is_empty() {
                let mut needed: HashSet<_> = made.iter().flat_map(Op::values).collect();
                for &(i, _) in sw.before.iter().rev() {
                    if needed.contains(&(i as u32)) {
                        needed.extend(ops[i].iter().flat_map(Op::values));
                    }
                }
                let mut setup = Vec::new();
                for &(i, _) in &sw.before {
                    if needed.contains(&(i as u32)) { setup.append(&mut ops[i]); }
                }
                setup.append(&mut made);
                made = setup;
            }
            defer_selector(b, sw, region, ops, &mut made);
        }
        // A branch's test that is a word of the call as it is, read by
        // nothing before, is loaded for the branch (`fork`).
        if let LOp::Ite(c, ..) = low.ops[id] {
            b.load(c, &mut made);
        }
        b.node(id, &mut made)?;
        ops[id] = made;
    }
    Ok(())
}

/// A register-only exchange does not touch memory. When a hash immediately
/// follows it, the stores independent of both results can run before the
/// branch. Move the initial stores only, retaining their overlap order.
pub(super) fn before_exchange(low: &Lowered, order: &[usize], groups: &[Vec<usize>], arms: &HashMap<usize, (usize, usize)>, region: &[usize], ops: &mut [Vec<Op>]) {
    for group in groups {
        let &[left, right] = group.as_slice() else { continue };
        let (LOp::Ite(c, a, b), LOp::Ite(d, x, y)) = (low.ops[left], low.ops[right]) else { continue };
        if (c, a, b) != (d, y, x) || a == b { continue; }
        let (t, f) = arms[&left];
        if region.contains(&t) || region.contains(&f) { continue; }
        let Some(window) = order.windows(3).find(|w| w[..2] == [left, right]) else { continue };
        let hash = window[2];
        if region[hash] != region[left] || !matches!(low.ops[hash], LOp::HashOf(_)) { continue; }
        let early = ops[hash].iter().take_while(|op| {
            op.tail == [0x52] && op.values().all(|v| v as usize != left && v as usize != right)
        }).count();
        let stores: Vec<_> = ops[hash].drain(..early).collect();
        ops[left].extend(stores);
    }
}

/// Each store of a hash is run as soon as the last value it reads is
/// made, before the operation of `mine` that follows, and not at the hash:
/// the word does not lie on the stack till then. `mine` is the operations
/// of one stretch that runs in order, a region of the kernel or a loop's
/// body. A store goes no further back than the last operation before its
/// hash that writes or reads such memory (`Builder::writes`) or that
/// `stays` names, a branch or a requirement, so it is run on the same ways
/// through the code as before and memory holds at each hash what it held;
/// and the stores of one hash keep their order, one that runs over what
/// another is to hold coming first as `hash_of` put it. The checker has
/// no rule for this: its memory is the writes made, in the order they
/// are made.
pub(super) fn stores_early(cascade: bool, b: &Builder, mine: &[usize], stays: &dyn Fn(usize) -> bool, ops: &mut [Vec<Op>]) {
    for (at, &hash) in mine.iter().enumerate() {
        let Some(&(first, count)) = b.stores.get(&hash) else { continue };
        // A hash with memory of its own: only what may write there holds
        // a store back, and a loop laid out here does not.
        let feed = b.feeds.iter().find(|(fed, _)| fed.hash == hash);
        let own = feed.map(|(fed, base)| (*base, base + fed.size));
        let holds = |k: usize| match own {
            Some(span) => b.writes_in(mine[k], span),
            None => b.writes(mine[k]),
        };
        // Stream the inlined suffix after the final call. Keep the
        // overlap order checked by fed_hashes, including the first
        // store that repairs the tail of the last landed word.
        let stream = cascade && own.is_some() && b.low.loops.iter().all(|lp| lp.count.is_none())
            && b.low.ops.iter().enumerate().all(|(i, op)| !matches!(op, LOp::LoopOut(..)) || mine.contains(&i));
        if !stream && feed.is_some_and(|(fed, _)| !fed.calls.is_empty()) { continue; }
        let floor = (0..at).rev().find(|&k| (stays(mine[k]) && !stream) || holds(k)
            || stream && matches!(b.low.ops[mine[k]], LOp::LoopOut(..))).map_or(0, |k| k + 1);
        let made = |v: u32| mine[..at].iter().position(|&id| id == v as usize).map_or(0, |k| k + 1);
        let (mut place, mut go, mut stay) = (floor, Vec::new(), Vec::new());
        for op in ops[hash].drain(first..first + count).collect::<Vec<Op>>() {
            place = op.values().map(made).fold(place, usize::max);
            if stream {
                while place < at && matches!(b.low.ops[mine[place]], LOp::Ite(..)) { place += 1; }
            }
            if place < at && stay.is_empty() {
                go.push((place, op));
            } else {
                stay.push(op);
            }
        }
        ops[hash].splice(first..first, stay);
        // At the head of the operation each goes before, in their order;
        // but the end of a loop laid out here is stored at the loop's
        // end, and not after the loop that may follow.
        let ended = |k: usize| own.is_some() && k > 0 && matches!(b.low.ops[mine[k - 1]], LOp::LoopOut(l, _) if b.low.loops[l as usize].count.is_some());
        let (after, before): (Vec<(usize, Op)>, Vec<(usize, Op)>) = go.into_iter().partition(|&(k, _)| ended(k));
        for (k, op) in after {
            ops[mine[k - 1]].push(op);
        }
        for (k, op) in before.into_iter().rev() {
            ops[mine[k]].insert(0, op);
        }
    }
}

/// Count live uses once, then propagate removals only through operations
/// that lose their last reader. This avoids two full walks per branch.
pub(super) struct Reads<'a> {
    low: &'a Lowered,
    /// Each operation reads `all[from[id]..from[id + 1]]`. A choice reads
    /// its test, then its true and false operands.
    all: Vec<u32>,
    from: Vec<usize>,
    /// Live incoming edges, including the roots of the graph.
    uses: Vec<u32>,
    /// Edges to remove, then restore before the next query.
    gone: Vec<u32>,
}

impl<'a> Reads<'a> {
    /// `reached` is what `reach` finds with every edge.
    pub(super) fn of(low: &'a Lowered, reached: &[bool]) -> Self {
        debug_assert_eq!(reached, reach(low, &[]));
        let (mut all, mut from) = (Vec::new(), vec![0]);
        for op in &low.ops {
            match *op {
                LOp::Ite(c, x, y) => all.extend([c, x, y]),
                LOp::LoopOut(l, _) => all.extend(low.loops[l as usize].init.iter().chain(&low.loops[l as usize].count)),
                op => all.extend(op.reads(false).into_iter().map(|(x, _)| x)),
            }
            from.push(all.len());
        }
        let mut uses: Vec<u32> = reach_from(low).into_iter().map(u32::from).collect();
        for id in (0..low.ops.len()).filter(|&id| reached[id]) {
            all[from[id]..from[id + 1]].iter().for_each(|&x| uses[x as usize] += 1);
        }
        Reads { low, all, from, uses, gone: Vec::new() }
    }

    /// Operations that become unreachable after removing the distinct
    /// choice edges in `skip`, sorted as in the original reachability walk.
    pub(super) fn lost(&mut self, reached: &[bool], skip: &[(usize, bool)]) -> Vec<usize> {
        let mut lost = Vec::new();
        let gone = &mut self.gone;
        gone.clear();
        for &(id, taken) in skip.iter().filter(|edge| reached[edge.0]) {
            gone.push(self.all[self.from[id] + if taken { 1 } else { 2 }]);
        }
        let mut at = 0;
        while at < gone.len() {
            let id = gone[at] as usize;
            at += 1;
            self.uses[id] -= 1;
            if self.uses[id] > 0 { continue; }
            lost.push(id);
            // A skipped edge was removed up front, even if its source
            // subsequently loses its last reader.
            let choice = matches!(self.low.ops[id], LOp::Ite(..));
            for (k, &x) in self.all[self.from[id]..self.from[id + 1]].iter().enumerate() {
                if !(choice && k > 0 && skip.contains(&(id, k == 1))) { gone.push(x); }
            }
        }
        gone.iter().for_each(|&id| self.uses[id as usize] += 1);
        lost.sort_unstable();
        lost
    }
}

/// The region of each operation, and the two sides of each branch by its
/// first choice: (taken where nonzero, the other). A side is what the
/// outputs reach only through that edge of the branch's choices, and an
/// operation in several sides belongs to the smallest, the innermost.
pub(super) fn sides(low: &Lowered, all: &[bool], groups: &[Vec<usize>], pairs: &[(usize, usize)]) -> (Vec<usize>, HashMap<usize, (usize, usize)>) {
    let n = low.ops.len();
    let mut region = vec![0usize; n];
    let mut size = vec![usize::MAX; n];
    let mut arms = HashMap::new();
    let mut regions = 1;
    let mut reads = Reads::of(low, all);
    for group in groups {
        for taken in [true, false] {
            let skip: Vec<(usize, bool)> = group.iter().map(|&id| (id, taken)).collect();
            let arm = reads.lost(all, &skip);
            for &i in &arm {
                if arm.len() < size[i] {
                    size[i] = arm.len();
                    region[i] = regions;
                }
            }
            regions += 1;
        }
        arms.insert(group[0], (regions - 2, regions - 1));
    }
    // What only the taken sides of two tests reach, through either, is
    // the taken side of the first: the block both lead to.
    for &(first, second) in pairs {
        let skip: Vec<(usize, bool)> = groups[first].iter().chain(&groups[second]).map(|&id| (id, true)).collect();
        let block = reads.lost(all, &skip);
        for &i in &block {
            if block.len() < size[i] {
                size[i] = block.len();
                region[i] = arms[&groups[first][0]].0;
            }
        }
    }
    (region, arms)
}

/// An effect used by several choices on the same condition may look
/// unconditional when the choices are laid out separately. Remove all
/// corresponding edges together to recover the original guard.
pub(super) fn check_shared_guards(low: &Lowered, all: &[bool], groups: &[Vec<usize>], region: &[usize], arms: &HashMap<usize, (usize, usize)>) -> Result<(), String> {
    let mut choices = BTreeMap::<u32, Vec<usize>>::new();
    let mut owner = vec![0; 1 + arms.len() * 2];
    for group in groups {
        let LOp::Ite(test, ..) = low.ops[group[0]] else { unreachable!() };
        choices.entry(test).or_default().push(group[0]);
        let (a, b) = arms[&group[0]];
        owner[a] = group[0];
        owner[b] = group[0];
    }
    choices.retain(|_, leaders| leaders.len() > 1);
    if choices.is_empty() { return Ok(()); }
    let mut reads = Reads::of(low, all);
    for (test, leaders) in choices {
        for taken in [true, false] {
            let skip: Vec<_> = groups.iter().filter(|g| leaders.contains(&g[0]))
                .flatten().map(|&id| (id, taken)).collect();
            for i in reads.lost(all, &skip) {
                let op = &low.ops[i];
                // The first scratch address is a literal PUSH. Sibling
                // precompiles can share it without sharing either call.
                if op.traits().speculatable || matches!(op, LOp::Base(None)) { continue; }
                let mut side = region[i];
                loop {
                    if side == 0 { return Err(format!("operation {i} requires grouped test {test}")); }
                    let branch = owner[side];
                    if leaders.contains(&branch) && (arms[&branch].0 == side) == taken { break; }
                    side = region[branch];
                }
            }
        }
    }
    Ok(())
}

/// The branches, two and two by their places in `groups`, whose taken
/// sides are one block: each choice of the first has on its other side
/// a choice of the second, read by nothing else, and the two have the
/// same value on the side taken. A test taken a side at a time comes
/// so: `Ite(a, s, Ite(b, s, r))`. The block that computes `s` is then
/// laid out once, in the first's taken side, and the second's taken
/// side goes on into it (`Emitter::fork`). No branch is in two pairs.
pub(super) fn shared_pairs(low: &Lowered, all: &[bool], groups: &[Vec<usize>]) -> Vec<(usize, usize)> {
    let n = low.ops.len();
    let mut uses = vec![0usize; n];
    for id in (0..n).filter(|&id| all[id]) {
        match low.ops[id] {
            LOp::Ite(c, x, y) => [c, x, y].iter().for_each(|&v| uses[v as usize] += 1),
            LOp::LoopOut(l, _) => low.loops[l as usize].init.iter().chain(&low.loops[l as usize].count).for_each(|&v| uses[v as usize] += 1),
            op => op.reads(false).iter().for_each(|&(v, _)| uses[v as usize] += 1),
        }
    }
    for &v in low.outputs.iter().chain(low.requires.iter().flat_map(|q| std::iter::once(&q.0).chain(&q.2))).chain(&low.stop_at) {
        uses[v as usize] += 1;
    }
    let sides = |id: usize| match low.ops[id] {
        LOp::Ite(_, x, y) => (x, y as usize),
        _ => unreachable!("a choice"),
    };
    let (mut pairs, mut paired) = (Vec::new(), HashSet::new());
    for first in 0..groups.len() {
        for second in 0..groups.len() {
            if first == second || paired.contains(&first) || paired.contains(&second) || groups[first].len() != groups[second].len() {
                continue;
            }
            let mut met = HashSet::new();
            let fits = groups[first].iter().all(|&id| {
                let (value, rest) = sides(id);
                groups[second].contains(&rest) && sides(rest).0 == value && uses[rest] == 1 && met.insert(rest)
            });
            if fits {
                pairs.push((first, second));
                paired.extend([first, second]);
            }
        }
    }
    pairs
}

// The scratch cursor may be reused by a later allocation. A memory
// argument may pass a store only when their allocation roots differ.
fn crosses(low: &Lowered, id: usize, other: usize) -> bool {
    let (a, b) = (low.ops[id], low.ops[other]);
    let (t, u) = (low.op_traits(id), low.op_traits(other));
    if let LOp::Pre(_, _, _, args, slot) = a {
        if let LOp::Pre(_, _, _, _, next) = b { return slot == next; }
        if let LOp::MStore(_, _, base) = b {
            if !t.reads.intersects(MemDomain::ARRAYS) { return true; }
            let root = |mut x: u32| {
                while let LOp::MStore(_, _, parent) = low.ops[x as usize] { x = parent; }
                matches!(low.ops[x as usize], LOp::Reserve(..) | LOp::Base(_)).then_some(x)
            };
            return matches!((root(args.words()[0]), root(base)), (Some(a), Some(b)) if a != b);
        }
        if u.writes.intersects(MemDomain::ARRAYS) { return false; }
    }
    !t.conflicts(u)
}

/// Projections execute together, even if the first projection is dead.
/// Grouping may be provisional. Validate placement only after grouping
/// has converged, when all choices of a common test share their arms.
pub(super) fn settled(low: &Lowered, all: &[bool], mut region: Vec<usize>, arms: &HashMap<usize, (usize, usize)>) -> Vec<usize> {
    if arms.is_empty() { return region; }
    let n = low.ops.len();
    let owner: HashMap<usize, usize> = arms.iter().flat_map(|(&ite, &(taken, other))| [(taken, ite), (other, ite)]).collect();
    let up = |from: usize, region: &[usize]| -> Vec<usize> {
        let mut chain = vec![from];
        while let Some(&ite) = owner.get(chain.last().expect("it starts with one")) {
            chain.push(region[ite]);
        }
        chain
    };
    let within = |a: usize, b: usize, region: &[usize]| -> usize {
        let above = up(b, region);
        up(a, region).into_iter().find(|r| above.contains(r)).expect("region 0 holds every other")
    };
    // A loop or STATICCALL executes at the first projection, even
    // when only a later lane has readers. Revisit both kinds when
    // moving dependencies changes a lane's enclosing region.
    let mut calls = HashMap::new();
    for (id, op) in low.ops.iter().enumerate() {
        if let Some(key) = op.invocation() {
            calls.entry(key).or_insert_with(Vec::new).push(id);
        }
    }
    let place_calls = |region: &mut [usize]| {
        let mut changed = false;
        for lanes in calls.values() {
            let home = lanes.iter().filter(|&&i| all[i]).map(|&i| region[i])
                .reduce(|a, b| within(a, b, region)).unwrap_or(0);
            for &i in lanes { changed |= std::mem::replace(&mut region[i], home) != home; }
        }
        changed
    };
    let mut moved = place_calls(&mut region);
    while moved {
        moved = false;
        for id in (0..n).rev().filter(|&id| all[id]) {
            let reads: Vec<u32> = match low.ops[id] {
                LOp::Ite(c, ..) => vec![c],
                LOp::LoopOut(l, _) => low.loops[l as usize].init.iter().copied().chain(low.loops[l as usize].count).collect(),
                op => op.reads(low.word[id]).into_iter().map(|(x, _)| x).collect(),
            };
            for x in reads {
                let home = within(region[x as usize], region[id], &region);
                if home != region[x as usize] {
                    region[x as usize] = home;
                    moved = true;
                }
            }
        }
        moved |= place_calls(&mut region);
    }
    region
}

/// Reject a schedule that would delay a memory effect past a conflicting
/// one. Operations in the same subtree retain their order, and the
/// opposite side of any enclosing branch cannot execute on this path.
pub(super) fn check_order(low: &Lowered, all: &[bool], region: &[usize], arms: &HashMap<usize, (usize, usize)>) -> Result<(), String> {
    if arms.is_empty() { return Ok(()); }
    let mut owner = vec![(0, 0); 1 + arms.len() * 2];
    for (&branch, &(a, b)) in arms {
        owner[a] = (branch, b);
        owner[b] = (branch, a);
    }
    let above = |mut side: usize, ancestor| {
        while side != 0 {
            if side == ancestor { return true; }
            side = region[owner[side].0];
        }
        false
    };
    for (id, op) in low.ops.iter().enumerate() {
        if !on_array(op) || op.traits().pure { continue; }
        let mut side = region[id];
        let mut siblings = Vec::new();
        while side != 0 {
            let (branch, sibling) = owner[side];
            siblings.push(sibling);
            side = region[branch];
        }
        side = region[id];
        while side != 0 {
            let branch = owner[side].0;
            for y in id + 1..branch {
                if (!all[y] && low.ops[y].invocation().is_none()) || above(region[y], side) || siblings.iter().any(|&s| above(region[y], s)) { continue; }
                if !crosses(low, id, y) {
                    return Err(format!("arm would reorder memory operations {id} and {y}"));
                }
            }
            side = region[branch];
        }
    }
    Ok(())
}

/// The choices of one test in one region as one branch, laid where the
/// first of them is: a choice joins the first group of its test and region
/// whose leader comes after everything its sides read of that region. The
/// regions are those the groups so far give, with each call where it is
/// made (`settled`: a side that is a call's result made outside reads it
/// there), so this is done again till the groups stay; none where they do
/// not, or do not end in one region each.
///
/// A group that only requirements read (`asked_only`) waits for a choice
/// that cannot join it: the later one leads, and the branch is laid where
/// it is. This also joins an adjacent requirement with the values of
/// the same test when neither arm has a path-dependent access.
pub(super) fn grouped(low: &Lowered, all: &[bool], alone: Vec<Vec<usize>>) -> Option<Vec<Vec<usize>>> {
    let n = low.ops.len();
    // A choice nothing reads but requirements: itself required, or the
    // side of such a choice.
    let mut asked_only = vec![false; n];
    if !low.requires.is_empty() {
        // From the requirements down: a side is read by the choice above.
        let mut todo: Vec<usize> = low.requires.iter().map(|&(node, _, _)| node as usize).collect();
        while let Some(id) = todo.pop() {
            let LOp::Ite(_, x, y) = low.ops[id] else { continue };
            let readers = (0..n).filter(|&by| all[by] && by != id).filter(|&by| match low.ops[by] {
                LOp::Ite(c, x, y) => c as usize == id || (!asked_only[by] && (x as usize == id || y as usize == id)),
                LOp::LoopOut(l, _) => low.loops[l as usize].init.iter().chain(&low.loops[l as usize].count).any(|&v| v as usize == id),
                op => op.reads(low.word[by]).iter().any(|(v, _)| *v as usize == id),
            }).count();
            if readers == 0 && !asked_only[id] && !low.outputs.contains(&(id as u32)) && low.stop_at != Some(id as u32) {
                asked_only[id] = true;
                todo.extend([x as usize, y as usize]);
            }
        }
    }
    let mut groups = alone;
    for _ in 0..8 {
        let (region, arms) = sides(low, all, &groups, &[]);
        let region = settled(low, all, region, &arms);
        let owner: HashMap<usize, usize> = arms.iter().flat_map(|(&ite, &(taken, other))| [(taken, ite), (other, ite)]).collect();
        let mut next: Vec<Vec<usize>> = Vec::new();
        let mut open: HashMap<(usize, u32), Vec<usize>> = HashMap::new();
        for id in (0..low.ops.len()).filter(|&id| all[id]) {
            let LOp::Ite(c, x, y) = low.ops[id] else { continue };
            let home = region[id];
            let mut above = vec![home];
            while let Some(&ite) = owner.get(above.last().expect("it starts with one")) {
                above.push(region[ite]);
            }
            // The latest operation of its region that its sides read: what
            // lies deeper is theirs, and what lies above is there already.
            let (mut latest, mut seen, mut todo) = (None, HashSet::new(), vec![c, x, y]);
            while let Some(v) = todo.pop() {
                if !seen.insert(v) {
                    continue;
                }
                if region[v as usize] == home {
                    latest = latest.max(Some(v as usize));
                } else if !above.contains(&region[v as usize]) {
                    match low.ops[v as usize] {
                        LOp::Ite(c, x, y) => todo.extend([c, x, y]),
                        LOp::LoopOut(l, _) => todo.extend(low.loops[l as usize].init.iter().chain(&low.loops[l as usize].count)),
                        op => todo.extend(op.reads(low.word[v as usize]).into_iter().map(|(x, _)| x)),
                    }
                }
            }
            let found = open.entry((home, c)).or_default();
            // A requirement-only group has no value consumer to keep it
            // early. Move its leader forward as dependencies arrive, until
            // the first value choice anchors it. Splitting here strands
            // previous guards outside the branch and repeats dispatch.
            // Asking::lay still enforces failure order and loop barriers.
            // A later array can depend on the previous guard. Close
            // groups at its base, keeping independent groups on either
            // side available for the remaining dispatch lanes.
            let eligible = |g: usize| !low.ops[next[g][0]..id].iter().any(|op| matches!(op, LOp::Base(Some(_))));
            let waits = found.iter().copied().find(|&g| asked_only[next[g][0]] && eligible(g));
            match waits.map(Err).or_else(|| found.iter().copied().find(|&g| eligible(g) && latest.is_none_or(|latest| latest < next[g][0])).map(Ok)) {
                Some(Err(g)) => {
                    next[g].push(id);
                    let last = next[g].len() - 1;
                    next[g].swap(0, last);
                }
                Some(Ok(g)) => next[g].push(id),
                None => {
                    found.push(next.len());
                    next.push(vec![id]);
                }
            }
        }
        if next == groups {
            return groups.iter().all(|group| group.iter().all(|&id| region[id] == region[group[0]])).then_some(groups);
        }
        groups = next;
    }
    None
}

/// How a requirement is tested in a region of the code.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Ask {
    /// Here, once the operation at this place in the order is done; where
    /// none, from the region's start.
    Here(Option<usize>),
    /// Inside the sides of the branch this choice leads.
    Inside(usize),
}

/// Each region's requirements in their order: the requirement's place
/// among the kernel's, the value tested for it, and how.
pub(super) type Asks = HashMap<usize, Vec<(usize, u32, Ask)>>;

/// Where each requirement is tested (`lay`).
pub(super) struct Asking<'a> {
    pub(super) low: &'a Lowered,
    pub(super) region: &'a [usize],
    pub(super) arms: &'a HashMap<usize, (usize, usize)>,
    pub(super) members: &'a HashMap<usize, Vec<usize>>,
    pub(super) led: &'a HashSet<usize>,
    pub(super) order: &'a [usize],
    /// Whether a side of a branch may test a requirement.
    pub(super) inside: bool,
    pub(super) array_proof: bool,
    pub(super) asks: Asks,
}

impl Asking<'_> {
    /// The requirements of `queue`, each with the value region `which`
    /// would test for it, in the order they must be tested. One is tested
    /// once its value is made and those before it are tested. Where the
    /// next to be tested are choices of a branch about to be laid, each
    /// with sides that are a value or a number that is not zero, the sides
    /// test them: the side with a value tests that, and the side with the
    /// number has nothing to test. A requirement that another, no choice
    /// of the branch, comes before is tested after the branch, on the
    /// value the join gives it.
    pub(super) fn lay(&mut self, which: usize, queue: Vec<(usize, u32)>) -> Result<(), String> {
        let (order, members, region) = (self.order, self.members, self.region);
        let place = |id: usize| order.iter().position(|&at| at == id).expect("an operation of the order");
        // Where a value is made: by its own operation, or its branch.
        let made = |v: u32| {
            let leader = members.iter().find(|(_, group)| group.contains(&(v as usize))).map_or(v as usize, |(&leader, _)| leader);
            (region[v as usize] == which).then(|| place(leader))
        };
        // A loop can revert as soon as its first projection is emitted.
        // Only schedule a direct test in the interval between its preceding
        // and following failing loops. Discard variants that cross a barrier.
        let mut barriers = Vec::new();
        if which == 0 {
            for &(index, l) in &self.low.ran {
                let first = self.low.ops.iter().position(|op| matches!(op, LOp::LoopOut(of, _) if *of == l)).ok_or("missing required loop")?;
                let pos = place(first);
                if region[first] != which || barriers.last().is_some_and(|&(_, prev)| prev > pos) {
                    return Err("nested loop cannot execute in requirement order".into());
                }
                barriers.push((index, pos));
            }
        }
        let ready = |k: usize, upto: Option<usize>| barriers.iter().all(|&(i,p)| k < i || upto.is_some_and(|u| u >= p));
        let (mut out, mut next) = (Vec::new(), 0);
        let here = |next: &mut usize, out: &mut Vec<(usize, u32, Ask)>, upto: Option<usize>| {
            while *next < queue.len() && ready(queue[*next].0, upto) &&
                std::iter::once(&queue[*next].1).chain(&self.low.requires[queue[*next].0].2)
                    .all(|&v| made(v).is_none_or(|pos| upto.is_some_and(|p| pos <= p))) {
                out.push((queue[*next].0, queue[*next].1, Ask::Here(upto)));
                *next += 1;
            }
        };
        here(&mut next, &mut out, None);
        let mine: Vec<usize> = order.iter().copied().filter(|&id| region[id] == which).collect();
        for id in mine {
            if barriers.iter().any(|&(i,p)| p == place(id) && next < i) {
                return Err("nested failure precedes an earlier required test".into());
            }
            if self.led.contains(&id) {
                continue;
            }
            // A successful requirement can open the next array region.
            // Both arms must reach the join with the same allocations, so
            // test the joined value when another base is still pending.
            let allocates = self.array_proof && self.low.ops[id..].iter().any(|op| matches!(op, LOp::Base(Some(_))));
            if let (true, Some(group)) = (self.inside && !allocates, members.get(&id)) {
                let (taken, other) = self.arms[&id];
                let (mut in_taken, mut in_other) = (Vec::new(), Vec::new());
                let (mut skipped_taken, mut skipped_other) = (false, false);
                while next < queue.len() {
                    let (k, v) = queue[next];
                    if !self.low.requires[k].2.is_empty() || !ready(k, Some(place(id))) { break; }
                    let LOp::Ite(_, x, y) = self.low.ops[v as usize] else { break };
                    let (Some(x), Some(y)) = (self.side_asks(x), self.side_asks(y)) else { break };
                    if !group.contains(&(v as usize)) {
                        break;
                    }
                    // GenArr needs an explicit fact for every previous
                    // requirement to prove the first failing test. A
                    // constant-true side gains that fact only at the join.
                    if self.array_proof && !self.low.ops.iter().any(|op| matches!(op, LOp::Pre(..))) && (skipped_taken && x.is_some() || skipped_other && y.is_some()) {
                        break;
                    }
                    skipped_taken |= x.is_none();
                    skipped_other |= y.is_none();
                    in_taken.extend(x.map(|x| (k, x)));
                    in_other.extend(y.map(|y| (k, y)));
                    out.push((k, v, Ask::Inside(id)));
                    next += 1;
                }
                self.lay(taken, in_taken)?;
                self.lay(other, in_other)?;
            }
            here(&mut next, &mut out, Some(place(id)));
        }
        if next < queue.len() {
            return Err("a requirement is asked of a value its side does not make".into());
        }
        if !out.is_empty() {
            self.asks.insert(which, out);
        }
        Ok(())
    }

    /// What a side tests for a requirement whose value there is `value`:
    /// nothing where that is a number other than zero, else the value. None
    /// for a zero: such a requirement is no side's to test.
    fn side_asks(&self, value: u32) -> Option<Option<u32>> {
        match self.low.ops[value as usize] {
            LOp::Num(c) => (!c.is_zero()).then_some(None),
            LOp::Const(c) => (!c.is_zero() && c < self.low.modulus).then_some(None),
            _ => Some(Some(value)),
        }
    }
}
