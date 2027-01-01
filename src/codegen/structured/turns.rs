//! Loops of ordered effects. Every arm ends the frame or a turn, so a turn
//! is an arm of the fork after `Head` that ends in `Next`. The words live
//! at the head keep their slots around a turn, and only the index and the
//! carried words take new values. Memory keeps what no turn writes over
//! (`Builder::enter_turns`), including parked words that no turn binds.
//!
//! An arm that ends in `Quit` leaves the loop: it goes to where the code
//! after the loop starts, with the stack that the fork leaves there.
use super::*;
use crate::graph::Effect::{Carry, Head, Next, Quit, Select};
use crate::graph::Parts;
use crate::codegen::builder::Turns;

/// Where a turn starts, and the stack there.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Turn {
    pub(super) label: usize,
    stack: Vec<u32>,
    parked: HashMap<u32, usize>,
    foot: Option<Foot>,
    /// What the way to it costs.
    cost: u32,
}

impl Turn {
    pub(super) fn moved(&self, label: impl Fn(usize) -> usize, cost: impl Fn(u32) -> u32) -> Self {
        let mut turn = self.clone();
        turn.label = label(turn.label);
        turn.cost = cost(turn.cost);
        if let Some(foot) = &mut turn.foot {
            foot.body = label(foot.body);
            foot.exit = label(foot.exit);
        }
        turn
    }

    /// Use the index as key so moving code cannot invalidate a hint.
    pub(super) fn hint(&self, head: &LOp, position: &[u32]) -> Option<Vec<u32>> {
        let LOp::Effect(Head, first, _) = head else { return None };
        std::iter::once(first.words().first().copied()?).chain(self.stack.iter().rev().copied())
            .map(|v| position.get(v as usize).copied()).collect()
    }

    pub(super) fn tests_at_foot(&self) -> bool { self.foot.is_some() }
}

#[derive(Clone, PartialEq, Eq)]
struct Foot {
    index: u32,
    dynamic: bool,
    test: Vec<u8>,
    word: u32,
    positive: bool,
    body: usize,
    exit: usize,
}

/// A branch selected once per period of the loop index cannot amortize
/// a second copy of the guard when the period exceeds the estimated turns.
/// Keep its ordinary jump to the head. Other arms can still skip that jump.
fn infrequent(ops: &[LOp], index: u32, path: &[(u32, bool)], trips: u64) -> bool {
    let periodic = |v: u32| {
        let Some(&LOp::WMod(i, m)) = ops.get(v as usize) else { return false };
        index == i && matches!(ops[m as usize], LOp::Num(n) if n > U256::from(trips))
    };
    path.iter().any(|&(test, taken)| taken && match ops.get(test as usize) {
        Some(&LOp::Eq(x, y)) => (periodic(x) && matches!(ops[y as usize], LOp::Num(_)))
            || (periodic(y) && matches!(ops[x as usize], LOp::Num(_))),
        Some(&LOp::IsZero(x)) => periodic(x),
        _ => false,
    })
}

/// Where the code after a loop starts, for the turns that leave it.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Exit {
    pub(super) label: usize,
    stack: Vec<u32>,
    parked: HashMap<u32, usize>,
    /// What the way to it costs, before its JUMPDEST.
    cost: u32,
}

impl Exit {
    pub(super) fn moved(&self, label: impl Fn(usize) -> usize, cost: impl Fn(u32) -> u32) -> Self {
        Self { label: label(self.label), cost: cost(self.cost), ..self.clone() }
    }
}

/// The index of the loop of `Head` and the words it carries, of those that `plan`
/// has it keep. The words of a loop around it are effects from before its index.
fn own(low: &Lowered, first: &Parts) -> Vec<u32> {
    let words = first.words();
    words.iter().copied().filter(|&v| v >= words[0] && matches!(low.ops[v as usize], LOp::Effect(Carry, ..))).collect()
}

/// A projection names the call rather than its operands. Include its
/// actual arguments when computing liveness across an ordered loop.
fn inputs(loops: &[crate::lower::LoopLow], op: &LOp) -> Vec<u32> {
    match *op {
        LOp::LoopOut(l, _) => {
            let call = &loops[l as usize];
            call.init.iter().copied().chain(call.count).collect()
        }
        _ => op.reads(false).into_iter().map(|(v, _)| v).collect(),
    }
}

/// Name each turn's head, and have the head and the turn read what the loop
/// or the code after it reads of what was there before: such a value is
/// then computed once, ahead of the loop, and kept through every turn.
pub(super) fn plan(low: &mut Lowered) {
    let words = |op: &LOp| -> Vec<u32> {
        match op {
            LOp::Effect(_, xs, prev) => xs.words().into_iter().chain(*prev).collect(),
            op => inputs(&low.loops, op),
        }
    };
    let n = low.ops.len();
    let mut used = vec![false; n];
    low.outputs.iter().for_each(|&v| used[v as usize] = true);
    for id in (0..n).rev() {
        if used[id] { words(&low.ops[id]).into_iter().for_each(|v| used[v as usize] = true); }
    }
    // The fork of a loop is the last whose predecessor is its head.
    let forks: BTreeMap<usize, usize> = (0..n).filter_map(|id| match low.ops[id] {
        LOp::Effect(Select, _, Some(prev)) if matches!(low.ops[prev as usize], LOp::Effect(Head, ..)) => Some((prev as usize, id)),
        _ => None,
    }).collect();
    for (&head, &fork) in &forks {
        let LOp::Effect(_, first, prev) = low.ops[head] else { unreachable!() };
        let mut varies = vec![false; n];
        for id in 0..head {
            varies[id] = first.words().contains(&(id as u32)) || words(&low.ops[id]).iter().any(|&v| varies[v as usize]);
        }
        // The predecessor of an effect is no value.
        let mut live: Vec<u32> = (head + 1..fork).filter(|&id| used[id]).flat_map(|id| match low.ops[id] {
            LOp::Effect(_, xs, _) => xs.words(),
            ref op => words(op),
        }).filter(|&v| match low.ops[v as usize] {
            // A wide constant may live on the stack (`Builder::pinned`).
            LOp::Num(c) | LOp::Const(c) => c.byte_len() >= 8,
            // A word of the call is loaded where it is first read, whatever
            // its place: in a turn it would be loaded again and again.
            LOp::Input(_) | LOp::Word(_) => !first.words().contains(&v),
            _ => (v as usize) < head && !varies[v as usize],
        }).collect();
        live.sort_unstable();
        live.dedup();
        let with = |xs: Parts| {
            let all: Vec<u32> = xs.words().into_iter().chain(live.iter().copied()).collect();
            Parts::new(&all, &vec![(0, 32); all.len()])
        };
        low.ops[head] = LOp::Effect(Head, with(first), prev);
        // The turns of this head: the arms of its fork but those inside of
        // another loop, which go back to that one.
        let LOp::Effect(_, arms, _) = low.ops[fork] else { unreachable!() };
        let mut todo = vec![arms.words()[1]];
        while let Some(id) = todo.pop() {
            match low.ops[id as usize] {
                LOp::Effect(Select, xs, prev) => {
                    let inner = prev.is_some_and(|prev| forks.get(&(prev as usize)) == Some(&(id as usize)));
                    todo.extend(&xs.words()[if inner { 2 } else { 1 }..]);
                }
                LOp::Effect(Next(_), xs, prev) => {
                    low.ops[id as usize] = LOp::Effect(Next(head as u32), with(xs), prev);
                }
                // The index stays as it is.
                LOp::Effect(Quit(_), xs, prev) => {
                    let all: Vec<u32> = first.words()[..1].iter().copied().chain(xs.words()).collect();
                    low.ops[id as usize] = LOp::Effect(Quit(head as u32), with(Parts::new(&all, &vec![(0, 32); all.len()])), prev);
                }
                _ => {}
            }
        }
    }
}

/// `order` with each word that is made of what a loop starts from, and that
/// the turn and the code after the loop both read, right behind the head: it
/// is another in every turn. The place of a word in a buffer is one.
pub(super) fn behind_heads(low: &Lowered, region: &[usize], mut order: Vec<usize>) -> Vec<usize> {
    for head in 0..low.ops.len() {
        let LOp::Effect(Head, first, _) = low.ops[head] else { continue };
        let mut varies: HashSet<u32> = own(low, &first).into_iter().collect();
        let mut late = Vec::new();
        for id in 0..head {
            if !matches!(low.ops[id], LOp::Effect(..)) && inputs(&low.loops, &low.ops[id]).iter().any(|v| varies.contains(v)) {
                varies.insert(id as u32);
                if region[id] == region[head] { late.push(id); }
            }
        }
        if late.is_empty() { continue; }
        order.retain(|id| !late.contains(id));
        let at = order.iter().position(|&id| id == head).expect("the head of a loop") + 1;
        order.splice(at..at, late);
    }
    order
}

// A branch's two arms belong to the region of the branch. Mark a
// whole subtree once instead of walking the parents of every operation.
// Region numbers are dense but need not follow the nesting order.
fn subtree(children: &[Vec<usize>], arm: usize) -> Vec<bool> {
    let mut inside = vec![false; children.len()];
    let mut stack = vec![arm];
    while let Some(next) = stack.pop() {
        if inside[next] { continue; }
        inside[next] = true;
        stack.extend(&children[next]);
    }
    inside
}

/// What each loop does between its head and its ends, after `plan`: the arms
/// of the first branch after the head are its turn and what follows it.
pub(super) fn memory(low: &Lowered, region: &[usize], arms: &HashMap<usize, (usize, usize)>) -> HashMap<usize, Turns> {
    let n = low.ops.len();
    if !low.ops.iter().any(|op| matches!(op, LOp::Effect(Head, ..))) { return HashMap::new(); }
    let mut children = vec![Vec::new(); 1 + 2 * arms.len()];
    for (&id, &(a, b)) in arms { children[region[id]].extend([a, b]); }
    let mut found = HashMap::new();
    for head in 0..n {
        let LOp::Effect(Head, first, _) = low.ops[head] else { continue };
        let Some(fork) = (head + 1..n).find(|&id| region[id] == region[head] && arms.contains_key(&id)) else { continue };
        let (taken, other) = arms[&fork];
        let inside = subtree(&children, taken);
        let (inside, rest) = if low.ops.iter().enumerate().any(|(id, op)|
            matches!(op, LOp::Effect(Next(h), ..) if *h as usize == head) && inside[region[id]]) {
            (inside, other)
        } else {
            (subtree(&children, other), taken)
        };
        // The index and what is carried are effects before the head.
        let carried = own(low, &first).into_iter().min();
        let mut ops: Vec<usize> = (0..n).filter(|&id| inside[region[id]]).collect();
        // The test runs once more than the turns do.
        ops.extend((head + 1..fork).filter(|&id| region[id] == region[head]));
        let after = (0..n).filter(|&id| region[id] == rest).collect();
        found.insert(head, Turns { ops, after, steady: carried.unwrap_or(0) });
    }
    found
}

/// What operation `id` reads, beside what a loop keeps.
fn read_by(low: &Lowered, id: usize) -> Vec<u32> {
    match low.ops[id] {
        LOp::Effect(Head | Next(_) | Quit(_), ..) => Vec::new(),
        LOp::Effect(_, xs, _) => xs.words(),
        LOp::Ite(c, ..) => vec![c],
        ref op => inputs(&low.loops, op),
    }
}

/// The words that the turns of each loop read, beside what they keep.
pub(super) fn reads(low: &Lowered, turns: &HashMap<usize, Turns>) -> HashMap<usize, HashSet<u32>> {
    turns.iter().map(|(&head, turn)| (head, turn.ops.iter().flat_map(|&id| read_by(low, id)).collect())).collect()
}

/// The words named for a loop or for the end of a turn that neither it nor
/// anything else reads: the one that says whether a turn leaves has a node for
/// the proof, and the code goes to another place instead.
pub(super) fn unread(low: &Lowered) -> Vec<usize> {
    let mut named = BTreeSet::new();
    for op in &low.ops {
        let LOp::Effect(Head | Next(_) | Quit(_), _, mut prev) = *op else { continue };
        while let Some(id) = prev {
            let LOp::Effect(Carry, _, before) = low.ops[id as usize] else { break };
            named.insert(id as usize);
            prev = before;
        }
    }
    if named.is_empty() { return Vec::new(); }
    for op in &low.ops {
        match op {
            LOp::Effect(_, xs, _) => xs.words().into_iter().for_each(|v| { named.remove(&(v as usize)); }),
            op => inputs(&low.loops, op).into_iter().for_each(|v| { named.remove(&(v as usize)); }),
        }
    }
    named.into_iter().collect()
}

/// The operations that read each word, in order.
pub(super) fn readers(low: &Lowered) -> Vec<Vec<u32>> {
    let mut found = vec![Vec::new(); low.ops.len()];
    for id in 0..low.ops.len() {
        for v in read_by(low, id) { found[v as usize].push(id as u32); }
    }
    found
}

/// For each `Quit`, after `plan`, the words made between the head of its loop
/// and the fork that the code after the loop reads. They lie on the stack
/// there, so none may be made of a word that the way out has another value for.
pub(super) fn quits(low: &Lowered, region: &[usize], turns: &HashMap<usize, Turns>) -> Result<BTreeMap<usize, Vec<u32>>, String> {
    let mut found = BTreeMap::new();
    for (id, op) in low.ops.iter().enumerate() {
        let LOp::Effect(Quit(head), ..) = *op else { continue };
        let LOp::Effect(Head, from, _) = low.ops[head as usize] else { return Err("a way out of no loop".into()) };
        let turn = turns.get(&(head as usize)).ok_or("a way out of a loop with no turn")?;
        let first = from.words();
        let carried = own(low, &from);
        let mut varies: HashSet<u32> = carried[1..].iter().copied().collect();
        for (v, op) in low.ops.iter().enumerate() {
            if !matches!(op, LOp::Effect(..)) && inputs(&low.loops, op).iter().any(|x| varies.contains(x)) { varies.insert(v as u32); }
        }
        let inside: HashSet<usize> = turn.ops.iter().copied().collect();
        let own = |v: u32| region[v as usize] == region[head as usize] && !matches!(low.ops[v as usize], LOp::Num(_) | LOp::Const(_));
        // What neither a turn nor the head does, and reads a word from there.
        let mut words: Vec<u32> = (0..low.ops.len()).filter(|k| !inside.contains(k) && region[*k] != region[head as usize]).flat_map(|k| match low.ops[k] {
            LOp::Effect(_, xs, _) => xs.words(),
            LOp::Ite(c, ..) => vec![c],
            ref op => inputs(&low.loops, op),
        }).filter(|&v| own(v) && !first.contains(&v)).collect();
        words.sort_unstable();
        words.dedup();
        if words.iter().any(|v| varies.contains(v)) {
            return Err("a word made of what a loop carries is made once for a turn that leaves and for what follows".into());
        }
        found.insert(id, words);
    }
    Ok(found)
}

/// Whether a loop keeps more words than a SWAP reaches. A turn then moves words
/// through memory in any order of the stack. Without such a loop a schedule that
/// leaves them all on the stack may still be found, and it costs a call less.
pub(super) fn crowded(low: &Lowered) -> bool {
    low.ops.iter().any(|op| matches!(op, LOp::Effect(Head, xs, _)
        if xs.words().into_iter().filter(|&v| !matches!(low.ops[v as usize], LOp::Num(_) | LOp::Const(_))).collect::<HashSet<_>>().len() > 16))
}

/// Whether `v` is a word of the call.
fn input(low: &Lowered, v: u32) -> bool {
    matches!(low.ops[v as usize], LOp::Input(_) | LOp::Word(_))
}

/// Reload immutable calldata at its readers instead of carrying it
/// through a deep loop. Rewrite the entire live range: an operation
/// earlier in graph order can run in the continuation of a later head.
/// Reads implicit in control flow must still have their original slot.
pub(super) fn reload(low: &Lowered, ops: &mut [Vec<Op>], prologue: &mut Vec<Op>, values: &mut u32) -> HashSet<u32> {
    let mut found: HashSet<u32> = low.ops.iter().filter_map(|op| match *op {
        LOp::Effect(Head, first, _) => Some(first.words()),
        _ => None,
    }).flatten().filter(|&v| input(low, v)).collect();
    for op in &low.ops {
        match *op {
            LOp::Ite(c, x, y) => {
                for v in [c, x, y] { found.remove(&v); }
            }
            LOp::Effect(Next(head) | Quit(head), xs, _) => {
                let LOp::Effect(_, first, _) = low.ops[head as usize] else { continue };
                for v in xs.words().into_iter().take(own(low, &first).len()) { found.remove(&v); }
            }
            _ => {}
        }
    }
    for x in low.outputs.iter().chain(low.requires.iter().flat_map(|q| std::iter::once(&q.0).chain(&q.2))) {
        found.remove(x);
    }
    for lp in low.loops.iter().filter(|lp| lp.count.is_some()) {
        for x in lp.init.iter().chain(lp.count.iter()) { found.remove(x); }
    }
    let idle = |op: &Op| op.tail == [0x35] && op.result.is_some_and(|v| found.contains(&v));
    for block in ops.iter_mut().chain([prologue]) {
        block.retain(|op| !idle(op));
        if !block.iter().any(|op| op.values().any(|v| found.contains(&v))) { continue; }
        for mut op in std::mem::take(block) {
            let loads: BTreeSet<_> = op.values().filter(|v| found.contains(v)).collect();
            for v in loads {
                let (LOp::Input(offset) | LOp::Word(offset)) = low.ops[v as usize] else { unreachable!() };
                block.push(Op { req: vec![IMM], imms: vec![U256::from(offset)], commutes: false, result: Some(*values), tail: vec![0x35], gas: 3, wit: None, places: vec![], more: vec![], traits: None, call: None });
                op.req.iter_mut().filter(|x| **x == v).for_each(|x| *x = *values);
                *values += 1;
            }
            block.push(op);
        }
    }
    found
}

/// How many words a turn may well have above those of its head.
const ROOM: usize = 8;

/// GenArr.inParkingWindow recognizes at most this many words per frame.
pub(super) const MAX_PARKED: usize = 128;

impl Emitter<'_> {
    /// What `Head`, `Next` and `Quit` keep, for the count of the reads ahead.
    pub(super) fn kept(&self, id: usize) -> Vec<u32> {
        match self.low.ops[id] {
            LOp::Effect(Head | Next(_) | Quit(_), xs, _) => xs.words().into_iter().chain(self.quits.get(&id).into_iter().flatten().copied())
                .filter(|v| (!self.number(*v) || self.pins.contains(v)) && !self.reloaded.contains(v)).collect(),
            _ => Vec::new(),
        }
    }

    /// The loop whose turns and what follows it are the sides of branch
    /// `id`, where a turn leaves it, and whether what follows is the side
    /// taken.
    pub(super) fn left_by(&self, id: usize) -> Option<(usize, bool)> {
        let (taken, other) = *self.arms.get(&id)?;
        self.quits.keys().find_map(|&quit| {
            let LOp::Effect(Quit(head), ..) = self.low.ops[quit] else { return None };
            if self.region[head as usize] != self.region[id] || !self.heads.contains_key(&(head as usize)) { return None; }
            let mut at = self.region[quit];
            while at != taken && at != other {
                at = self.region[*self.arms.iter().find(|(_, sides)| sides.0 == at || sides.1 == at)?.0];
            }
            Some((head as usize, at == other))
        })
    }

    /// What follows the loop of `head` starts at `label`, from the state `at`
    /// that the fork leaves.
    pub(super) fn exit(&mut self, head: usize, label: usize, at: &LiveState) -> Result<(), LayoutError> {
        if !at.mem.is_empty() {
            return Err(LayoutError::StackDepth("a word is in memory where a turn leaves its loop".into()));
        }
        self.exits.insert(head, Exit { label, stack: at.stack.clone(), parked: at.parked.clone(), cost: at.cost + 13 });
        Ok(())
    }

    /// The end of a turn that leaves its loop: on to what follows it.
    pub(super) fn turn_out(&mut self, id: usize, at: LiveState, need: &mut [u32]) -> Result<u32, LayoutError> {
        let LOp::Effect(Quit(head), last, _) = self.low.ops[id] else { return Err("not a way out of a loop".into()) };
        let exit = self.exits.get(&(head as usize)).cloned().ok_or("a turn leaves a loop before its fork")?;
        let LOp::Effect(Head, first, _) = self.low.ops[head as usize] else { return Err("a turn without a head".into()) };
        let (first, last) = (first.words(), last.words());
        let own = self.quits.get(&id).cloned().unwrap_or_default();
        let target: Vec<u32> = exit.stack.iter()
            .map(|v| first.iter().position(|x| x == v).map(|j| last[j]).or((own.contains(v) || !self.met.is_empty() && need[*v as usize] > 0).then_some(*v)).ok_or("a word after a loop that a turn that leaves does not have"))
            .collect::<Result<_, _>>()?;
        need.fill(0);
        target.iter().for_each(|&v| need[v as usize] = 1);
        let at = self.edge(at, &exit.parked, need, &target)?;
        self.push_label(exit.label);
        self.code.push(0x56);
        self.steps += 1;
        self.cut("SEG");
        // A call that leaves here pays for this beside what follows the loop.
        self.heat.latches.push(head as usize);
        self.whole.turns.push(at.cost + 11 - exit.cost);
        Ok(at.cost + 11)
    }

    /// The words no turn needs go before the loop's first words come on top
    /// of them. Those that are constants are left in `pending`.
    pub(super) fn before_head(&mut self, id: usize, pending: &mut Vec<Op>, at: LiveState, need: &mut Vec<u32>) -> Result<LiveState, LayoutError> {
        let kept = self.kept(id);
        let first = pending.iter().rposition(|op| !(op.req.iter().all(|&v| v & IMM != 0) && op.result.is_some_and(|v| kept.contains(&v)))).map_or(0, |i| i + 1);
        let last = pending.split_off(first);
        // From the head on some lie too deep for a SWAP.
        let at = if self.sweeps { self.lift_read(id, at) } else { at };
        let at = self.run_with(&std::mem::replace(pending, last), at, need, false, false)?;
        let left = need.to_vec();
        let mut seen = HashSet::new();
        if !at.stack.iter().any(|&v| left[v as usize] == 0 || !seen.insert(v)) { return Ok(at); }
        self.settle(at, &left, |stack| stack.iter().all(|&v| left[v as usize] > 0 && stack.iter().filter(|&&s| s == v).count() == 1), None)
    }

    /// The deepest words that a turn of `head` reads, each in the place of a
    /// word above that no turn does.
    fn lift_read(&mut self, head: usize, mut at: LiveState) -> LiveState {
        let Some(read) = self.reads_in.get(&head) else { return at };
        let top = at.stack.len().saturating_sub(1);
        let mut bytes = Vec::new();
        for low in top.saturating_sub(16)..(top + ROOM).saturating_sub(16).min(top) {
            if !read.contains(&at.stack[low]) { continue; }
            let Some(to) = (low + 1..=top).rev().find(|&i| !read.contains(&at.stack[i])) else { break };
            let deep = |i: usize| (i < top).then(|| 0x8f + (top - i) as u8);
            bytes.extend([deep(to), deep(low), deep(to)].into_iter().flatten());
            at.stack.swap(low, to);
        }
        at.cost += 3 * bytes.len() as u32;
        self.steps += bytes.len();
        self.code.extend(bytes);
        at
    }

    /// The words at `head` with those below that every turn leaves as they are,
    /// and on top those that it carries: a turn ends with the words in their
    /// places, and what lies below stays where it is. Of each kind the one
    /// that the fewest operations read is the deepest.
    fn steady_below(&self, head: usize, stack: &[u32]) -> Vec<u32> {
        let carried = match self.low.ops[head] {
            LOp::Effect(Head, first, _) => own(self.low, &first),
            _ => Vec::new(),
        };
        // A read in a nested turn pays for a reload on every visit. Keep
        // these words above cold ones when a deep stack needs spill slots.
        let reads = |v: u32| self.read_at.get(v as usize).map_or(0, |at| {
            at.iter().filter(|&&by| by as usize > head).fold(0u64, |n, &by| n.saturating_add(self.heat.at(by as usize)))
        });
        let mut order = stack.to_vec();
        order.sort_by_key(|&v| (carried.contains(&v), reads(v)));
        order
    }

    /// The words live before a buffer in the order that the loop at `head` wants,
    /// where more lie out of a SWAP's reach than can wait below the buffer. From
    /// its start on no other memory is free.
    pub(super) fn settle_ahead(&mut self, head: usize, at: LiveState, need: &[u32]) -> LiveState {
        let free = self.asides.get(&head).map_or(0, |slots| slots.len());
        let LOp::Effect(Head, first, _) = self.low.ops[head] else { return at };
        if at.stack.len() + own(self.low, &first).len() <= 17 + free { return at; }
        let mut target: Vec<u32> = Vec::new();
        for &v in &at.stack {
            if v & IMM == 0 && need[v as usize] > 0 && !target.contains(&v) { target.push(v); }
        }
        // What nothing reads from the head on is dropped before it: from the top.
        let kept = self.kept(head);
        let later = |v: &u32| kept.contains(v) || self.read_at.get(*v as usize).is_some_and(|at| at.iter().any(|&by| by as usize > head));
        let (stays, goes): (Vec<u32>, Vec<u32>) = target.into_iter().partition(later);
        let target = [self.steady_below(head, &stays), goes].concat();
        self.settle(at.clone(), need, |stack| stack == target, Some(&target)).unwrap_or(at)
    }

    /// An inner loop may have parked a word that an outer loop expects
    /// back on its stack. Restore only those words, and check that all
    /// inherited slots still denote the agreed values on this edge.
    fn edge(&mut self, mut at: LiveState, parked: &HashMap<u32, usize>, need: &[u32], target: &[u32])
        -> Result<LiveState, LayoutError> {
        if parked.iter().any(|(v, addr)| at.parked.get(v) != Some(addr)) {
            return Err("a turn overwrote an inherited word".into());
        }
        for v in target {
            if at.stack.contains(v) { continue; }
            if let Some(&addr) = at.parked.get(v) {
                self.code.extend(push_bytes(U256::from(addr)));
                self.code.push(0x51);
                self.steps += 2;
                at.cost += if addr == 0 { 5 } else { 6 };
                at.stack.push(*v);
            }
        }
        self.settle(at, need, |stack| stack == target, Some(target))
    }

    /// The lowered head includes synthetic reads so words needed only
    /// after the loop stay live. Prefer those to words read every turn.
    fn park_invariants(&mut self, head: usize, at: &mut LiveState) {
        let LOp::Effect(Head, first, _) = self.low.ops[head] else { return };
        let Some(&bound) = first.words().first() else { return };
        let deep = at.stack.len() > 16;
        let requested = |v| self.requested.contains(&(head, v));
        let mut raised = None;
        let read = self.reads_in.get(&head);
        let (readers, heat) = (&self.read_at, &self.heat);
        let frequency = |v: u32| readers.get(v as usize).into_iter().flatten()
            .map(|&use_| heat.at(use_ as usize)).fold(0u64, u64::saturating_add);
        // Leave room for the intermediate values above the invariants.
        while !at.stack.is_empty() {
            let thin = deep && at.stack.len() > 16 - ROOM;
            let top = at.stack.len() - 1;
            let Some((i, &v)) = at.stack.iter().enumerate().rev().take(17)
                .filter(|&(_, &v)| requested(v) || thin && v < bound && v != self.p && self.return_slot != Some(v)
                    && !matches!(self.low.ops[v as usize], LOp::Effect(Carry, ..)))
                .min_by_key(|&(i, &v)| (!requested(v), read.is_some_and(|r| r.contains(&v)), frequency(v), top - i)) else { break };
            let Some(slot) = self.head_slots.clone().step_by(32)
                .find(|addr| !at.parked.values().any(|other| other == addr)) else { break };
            let end = MemoryMap::slot(slot, 1);
            if let Some(buffer) = self.buffers.get(&head) {
                if end + buffer.lead > buffer.base && !self.opt.under { break; }
                raised = Some((buffer.start, end + buffer.lead));
            }
            if i != top {
                self.code.push(0x8f + (top - i) as u8);
                self.steps += 1;
                at.cost += 3;
            }
            at.stack.swap_remove(i);
            self.code.extend(push_bytes(U256::from(slot)));
            self.code.push(0x52);
            self.steps += 2;
            at.cost += if slot == 0 { 5 } else { 6 };
            at.parked.insert(v, slot);
            self.park_slots = self.park_slots.max((end - self.head_slots.start) / 32);
            self.inner_end = self.inner_end.max(end);
        }
        if let Some((start, base)) = raised { self.raise(start, base); }
    }

    /// Where every turn starts: one copy of each word live there.
    pub(super) fn head(&mut self, id: usize, at: LiveState, need: &mut [u32]) -> Result<LiveState, LayoutError> {
        let kept = self.kept(id);
        kept.iter().for_each(|&v| need[v as usize] -= 1);
        let after = need.to_vec();
        let clean = |stack: &[u32]| stack.iter().all(|&v| after[v as usize] > 0 && stack.iter().filter(|&&s| s == v).count() == 1);
        let mut at = self.settle(at, &after, clean, None)?;
        if kept.iter().any(|&v| after[v as usize] > 0 && !at.stack.contains(&v) && !at.parked.contains_key(&v)) {
            return Err(LayoutError::StackDepth("a word a loop keeps is not on the stack at its head".into()));
        }
        at.mem.clear();
        if self.head_slots.is_empty() {
            at.parked.clear();
        } else {
            self.park_invariants(id, &mut at);
        }
        if self.opt.mends && at.stack.len() > 16 {
            let target = match self.asides.get(&id) {
                None => self.steady_below(id, &at.stack),
                // Below what the moves reach with the slots there are, each
                // word stays where it is.
                Some(free) => {
                    let deep = at.stack.len().saturating_sub(17);
                    (deep.saturating_sub(free.len())..=deep)
                        .map(|low| [&at.stack[..low], &self.steady_below(id, &at.stack[low..])].concat())
                        .find(|target| dug_out(&at.stack, target, |i| free.get(i).copied()).is_some())
                        .unwrap_or_else(|| at.stack.clone())
                }
            };
            at = self.settle(at, &after, |stack| stack == target, Some(&target))?;
        } else if self.sweeps { at = self.lift_read(id, at); }
        // A test on a buried count would spill on every turn. A break
        // reaches the same exit without executing those spill stores.
        if at.stack.len() > 16 && self.quits.keys().any(|&k| matches!(self.low.ops[k], LOp::Effect(Quit(h), ..) if h as usize == id)) {
            // Select has already become an Ite. The loop test still
            // names its head in the placement map.
            if let Some(limit) = self.feet.iter().find_map(|(&test, &(head, _, _))| match self.low.ops[test as usize] {
                LOp::Lt(_, limit) if head == id => Some(limit),
                _ => None,
            }) {
                if at.stack[..at.stack.len() - 15].contains(&limit) {
                    let mut target = at.stack.clone();
                    target.sort_by_key(|&v| v == limit);
                    at = self.settle(at, &after, |stack| stack == target, Some(&target))?;
                }
            }
        }
        if let Some(&rom::Cache { table, dst, len }) = self.caches.get(&id) {
            self.code.extend(push2(len)?);
            self.relocs.push(RelocSite { at: self.code.len(), len: 3, kind: RelocKind::RomTable(table), frame: 0 });
            self.code.extend([0x61, 0, 0]);
            self.code.extend(push2(dst)?);
            self.code.push(0x39);
            self.steps += 4;
            at.cost += 12 + 3 * len.div_ceil(32) as u32;
            // The last packed MLOAD may extend beyond the last byte.
            self.inner_end = self.inner_end.max(dst + len + 32 - rom_width(&self.low.tables[table]));
        }
        let label = self.label();
        self.cut("SEG");
        self.place(label);
        at.cost += 1;
        self.heads.insert(id, Turn { label, foot: None, stack: at.stack.clone(), parked: at.parked.clone(), cost: at.cost });
        Ok(at)
    }

    /// A break already needs a landing pad. Without a break, charge for
    /// the extra JUMPDEST on exit, including the zero-turn path.
    pub(super) fn repeat_test(&mut self, test: u32, body: usize, exit: Option<(usize, usize)>, at: &LiveState) -> Option<usize> {
        let &(head, up, word) = self.feet.get(&test)?;
        if exit.is_some_and(|(h, _)| h != head) { return None; }
        let LOp::Lt(index, count) = self.low.ops[test as usize] else { return None };
        let LOp::Effect(Head, first, _) = self.low.ops[head] else { return None };
        let turn = self.heads.get(&head)?;
        if self.opt.small || first.words().first() != Some(&index) || turn.stack != at.stack { return None; }
        let start = self.labels[turn.label] - self.base + 1;
        let test = self.code.get(start..self.code.len().checked_sub(4)?)?;
        // Two non-destructive reads followed by LT. A literal may span
        // several bytes. A permutation or a reload needs a different proof.
        let [op, .., 0x80..=0x8f, 0x10] = *test else { return None };
        let width = match op {
            0x60..=0x7f => usize::from(op - 0x5f),
            0x80..=0x8f => 0,
            _ => return None,
        };
        if test.len() != width + 3 { return None; }
        // Each turn skips PUSH, JUMP and the head JUMPDEST. Exhaustion
        // takes one jump. Charge for all copies and full-width labels.
        let positive = matches!(self.low.ops[count as usize], LOp::Num(n) if !n.is_zero());
        let turns = self.heat.trips(head);
        let mut ends = 0;
        for op in &self.low.ops {
            let LOp::Effect(Next(h), next, _) = *op else { continue };
            if h as usize != head { continue; }
            let LOp::Effect(Carry, arg, _) = self.low.ops[*next.words().first()? as usize] else { return None };
            if arg.words().first() != Some(&up) { return None; }
            ends += 1;
        }
        let bytes = ends * (test.len() + 4) + usize::from(exit.is_none());
        let saved = (12 * u128::from(turns)).saturating_sub(11 + u128::from(exit.is_none()));
        let by = Objective::gas(self.opt).at(self.opt.deployment_byte_gas.unwrap_or(self.opt.byte_gas).into());
        let entries = self.heat.visits(head) / turns.max(1);
        let saved = saved.saturating_mul(entries.into());
        if ends == 0 || self.heat.price(&by, bytes, 0) >= self.heat.price(&by, 0, saved) { return None; }
        let test = test.to_vec();
        let label = exit.map_or_else(|| self.label(), |(_, label)| label);
        self.heads.get_mut(&head)?.foot = Some(Foot {
            index, dynamic: !matches!(self.low.ops[count as usize], LOp::Num(_)),
            test, word, positive, body, exit: label,
        });
        Some(label)
    }

    /// With a positive literal bound the guard always enters the body.
    /// Move the exit jump to the guard's unused side and put the exit
    /// after the first back edge. Other ends can still jump there.
    /// A dynamic bound keeps the zero-turn path free of an extra jump.
    pub(super) fn fall_into_exits(&mut self) {
        let mut exits: Vec<_> = self.heads.values().filter_map(|turn| {
            let foot = turn.foot.as_ref()?;
            foot.positive.then_some((foot.exit, foot.body))
        }).collect();
        exits.sort_unstable();
        for (exit, body) in exits {
            let (start, entry) = (self.labels[exit] - self.base, self.labels[body] - self.base);
            if start >= entry || entry >= self.code.len() || self.code[start] != 0x5b || self.code[entry] != 0x5b { continue; }
            // The fixups point just past PUSH2. Move whole instructions
            // before linking or shortening any of the destinations.
            let Some(jump) = self.fixups.windows(2).find_map(|pair| {
                let [(a, to), (b, out)] = *pair else { unreachable!() };
                (to == body && out == exit && a > entry && b == a + 4 &&
                    self.code[a+2] == 0x57 && self.code[b+2] == 0x56).then_some(b - 1)
            }) else { continue };
            // [exit, body, jump] becomes [jump, body, exit].
            self.code[start..jump+4].rotate_right(4);
            self.code[start+4..jump+4].rotate_left(entry - start);
            let moved = |pc: usize| {
                if pc < start || pc >= jump + 4 { pc }
                else if pc < entry { pc + (jump - entry) + 4 }
                else if pc < jump { start + 4 + (pc - entry) }
                else { start + (pc - jump) }
            };
            for pc in &mut self.labels {
                if *pc != usize::MAX { *pc = self.base + moved(*pc - self.base); }
            }
            for (at, _) in self.fixups.iter_mut().chain(&mut self.calls).chain(&mut self.refs) { *at = moved(*at); }
            for (at, ..) in &mut self.ways { *at = moved(*at); }
            for (at, _) in &mut self.marks { *at = moved(*at); }
            for (at, _) in &mut self.loops_at { *at = moved(*at); }
            for at in &mut self.rets { *at = moved(*at); }
            for site in &mut self.relocs { site.at = moved(site.at); }
            self.relocs.sort_by_key(|r| r.at);
            self.fixups.sort_unstable();
        }
    }

    /// The end of a turn: back to its head with the next words in place.
    pub(super) fn turn_back(&mut self, id: usize, at: LiveState, need: &mut [u32]) -> Result<u32, LayoutError> {
        let LOp::Effect(Next(head), next, _) = self.low.ops[id] else { return Err("not the end of a turn".into()) };
        let turn = self.heads.get(&(head as usize)).cloned().ok_or("a turn ends before its head")?;
        let LOp::Effect(Head, first, _) = self.low.ops[head as usize] else { return Err("a turn without a head".into()) };
        let (first, next) = (first.words(), next.words());
        let target: Vec<u32> = turn.stack.iter()
            // Around a loop in a side of a join lies what is read after both.
            .map(|&v| {
                if let Some(j) = first.iter().position(|&x| x == v) { return Ok(next[j]); }
                if (!self.met.is_empty() || self.return_slot == Some(v)) && need[v as usize] > 0 {
                    return Ok(v);
                }
                Err(format!("turn {id} does not keep word {v} ({:?}) from head {head}, reads left {}, present {}",
                    self.low.ops.get(v as usize), need[v as usize], at.stack.contains(&v)))
            })
            .collect::<Result<_, _>>()?;
        need.fill(0);
        target.iter().for_each(|&v| need[v as usize] = 1);
        // finish_spills appended transient reloads in stack order. edge
        // will also restore words an inner loop moved off the stack.
        // Exclude this loop's own carries even on a pass-through arm.
        if at.restored != 0 || !at.parked.is_empty() {
            let loaded = &at.stack[at.stack.len() - usize::from(at.restored)..];
            for (&v, &to) in turn.stack.iter().zip(&target) {
                if self.requested.len() + self.feedback.len() >= MAX_PARKED { break; }
                if v != to || v == self.p || self.return_slot == Some(v) { continue; }
                let Some(op) = self.low.ops.get(v as usize) else { continue };
                if matches!(op, LOp::Effect(Carry, ..)) && first.first().is_none_or(|&bound| v >= bound) { continue; }
                let restored = loaded.contains(&v) || at.parked.contains_key(&v) && !at.stack.contains(&v);
                let pair = (head as usize, v);
                if restored && !self.requested.contains(&pair) && !self.feedback.contains(&pair) {
                    self.feedback.push(pair);
                }
            }
        }
        let at = self.edge(at, &turn.parked, need, &target)?;
        self.heat.latches.push(head as usize);
        if let Some(foot) = turn.foot.filter(|f| !f.dynamic || !infrequent(&self.low.ops, f.index, &at.path, self.heat.trips(head as usize))) {
            self.code.extend(foot.test);
            self.steps += 3;
            self.wit.push(self.position.len() as u32);
            self.position.push(foot.word);
            self.push_label(foot.body);
            self.cut("SEG");
            self.position.pop();
            self.code.push(0x57);
            self.push_label(foot.exit);
            self.code.push(0x56);
            self.steps += 1;
            self.cut("SEG");
            // The test now belongs to the preceding turn. A continued
            // turn skips the head and its jump. On exhaustion the exit
            // jump still costs 11, less the skipped head JUMPDEST.
            self.whole.turns.push(at.cost - turn.cost);
            return Ok(at.cost + 10);
        }
        self.push_label(turn.label);
        self.code.push(0x56);
        self.steps += 1;
        self.cut("SEG");
        // The turn begins at its head's JUMPDEST.
        self.whole.turns.push(at.cost + 12 - turn.cost);
        Ok(at.cost + 11)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn turn_membership_follows_nested_arms_in_either_numbering_order() {
        let children = [vec![3, 4], vec![5, 6], vec![], vec![1, 2], vec![], vec![], vec![]];
        assert_eq!(subtree(&children, 3), [false, true, true, true, false, true, true]);
        assert_eq!(subtree(&children, 1), [false, true, false, false, false, true, true]);
        assert_eq!(subtree(&children, 4), [false, false, false, false, true, false, false]);
    }

    #[test]
    fn only_the_periodic_arm_reuses_the_head() {
        use LOp::*;
        let ops = [Num(U256::from(TURNS + 1)), Num(U256::from(1)), WMod(7, 0),
            Eq(2, 1), Eq(1, 2), IsZero(2), WMod(7, 1), Eq(6, 1)];
        for test in [3, 4, 5] {
            assert!(infrequent(&ops, 7, &[(test, true)], TURNS));
            assert!(!infrequent(&ops, 7, &[(test, false)], TURNS));
            assert!(!infrequent(&ops, 8, &[(test, true)], TURNS));
        }
        assert!(!infrequent(&ops, 7, &[(7, true)], TURNS));
    }
}
