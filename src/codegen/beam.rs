use super::structured::arm_cache::Uses;
use super::stack::{arrangements, droppable, legal, matches, swapped_up};
use super::{
    cleared, push_bytes, schedule, work_done, LayoutError, MemoryMap, Op, Options, TailSite, IMM,
    WORK,
};
use ruint::aliases::U256;
use rustc_hash::FxHashMap;
use std::cell::RefCell;
use std::hash::{BuildHasher, DefaultHasher, Hash, Hasher};
use std::rc::Rc;

/// Linked list of emitted chunks, shared between search states.
pub(super) struct Chunk {
    /// Leading scheduler moves. Never rewrite a witnessed memory
    /// operation, a compound tail or a relocation as scratch access.
    pub(super) moves: usize,
    /// Only the final, post-scheduling chunk restores a stack suffix.
    pub(super) restored: u16,
    pub(super) prev: Option<Rc<Chunk>>,
    pub(super) bytes: Vec<u8>,
    pub(super) wit: Option<u32>,
    pub(super) call: Option<TailSite>,
}

#[derive(Clone)]
pub(super) struct State {
    pub(super) stack: Vec<u32>,
    pub(super) cost: u32,
    pub(super) code: Option<Rc<Chunk>>,
    /// The values kept in memory, each with its place, in the order of
    /// the values: a place is the number of a word from `Options::kept_from`.
    pub(super) mem: Vec<(u32, u16)>,
    /// How many places this path has used at once, at most.
    pub(super) top: u16,
    /// Those of them, counted from the first, that hold words while a buffer is
    /// open or as it opens.
    pub(super) below: u16,
}

/// Where a value may be kept in memory until it is read for the last time.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kept {
    Anywhere,
    /// At one of the first so many places: those are below a buffer.
    Below(u16),
    /// Nowhere: an instruction forgets memory before.
    Nowhere,
}

/// Every spill constraint admits a prefix of the same slots. Find the
/// first hole once per eviction, then test it against each operand's limit.
/// The first free slot cannot exceed the number of occupied slots.
fn first_free(mem: &[(u32, u16)]) -> Option<u16> {
    let mut local = [0u64; 4];
    let mut large;
    let groups = mem.len() / 64 + 1;
    let used = if groups <= local.len() {
        &mut local[..groups]
    } else {
        large = vec![0u64; groups];
        &mut large[..]
    };
    for &(_, slot) in mem {
        if let Some(bits) = used.get_mut(usize::from(slot) / 64) {
            *bits |= 1 << (slot % 64);
        }
    }
    let group = used.iter().position(|&bits| bits != u64::MAX)?;
    let slot = group * 64 + used[group].trailing_ones() as usize;
    (slot < usize::from(u16::MAX)).then_some(slot as u16)
}

impl Kept {
    fn allows(self, slot: u16) -> bool {
        match self {
            Kept::Anywhere => true,
            Kept::Below(n) => slot < n,
            Kept::Nowhere => false,
        }
    }
}

impl State {
    /// The state with no copy left on its stack that nothing reads, of those
    /// that a SWAP reaches.
    fn swept(mut self, need: &[u32]) -> State {
        let (stack, cost, bytes) = cleared(&self.stack, need);
        if !bytes.is_empty() {
            self.cost += cost;
            self.code = Some(Rc::new(Chunk { restored: 0, moves: bytes.len(), prev: self.code.take(), bytes, wit: None, call: None }));
        }
        self.stack = stack;
        self
    }

    /// The state with `v`, which lies too deep for operation `i`, in the place
    /// of the word above it that is read last or not at all from there on, and
    /// that word where `v` was. A word made on the way came to lie so deep in
    /// place of another: then it is the deepest word that is read before `i`.
    /// None where a SWAP does not reach it, or no word above it is read later.
    fn raised(&self, v: u32, i: usize, plan: &[Op]) -> Option<State> {
        let top = self.stack.len().checked_sub(1)?;
        let first = |x: u32, from: usize| plan[from..].iter().position(|op| op.values().any(|y| y == x)).map_or(plan.len(), |n| from + n);
        let (v, i) = if self.stack.contains(&v) { (v, i) } else {
            self.stack.iter().map(|&x| (x, first(x, 0))).find(|&(_, read)| read < i)?
        };
        let at = self.stack.iter().position(|&x| x == v).filter(|at| top - at <= 16)?;
        let next = |x: u32| (first(x, i), AHEAD.with(|ahead| ahead.borrow().get(&x).copied().unwrap_or(0)));
        let to = (at + 1..=top).filter(|&i| self.stack[i] & IMM == 0 && next(self.stack[i]).0 > next(v).0).max_by_key(|&i| (next(self.stack[i]), i))?;
        let mut state = self.clone();
        state.stack.swap(at, to);
        let deep = |i: usize| (i < top).then(|| 0x8f + (top - i) as u8);
        let bytes: Vec<u8> = deep(to).into_iter().chain(deep(at)).chain(deep(to)).collect();
        state.cost += 3 * bytes.len() as u32;
        state.code = Some(Rc::new(Chunk { restored: 0, moves: bytes.len(), prev: state.code.take(), bytes, wit: None, call: None }));
        Some(state)
    }

    pub(super) fn byte_len(&self) -> usize {
        let mut len = 0;
        let mut cursor = self.code.as_deref();
        while let Some(chunk) = cursor {
            len += chunk.bytes.len();
            cursor = chunk.prev.as_deref();
        }
        len
    }

    pub(super) fn bytes(&self) -> Vec<u8> {
        let mut chunks = Vec::new();
        let mut cursor = self.code.clone();
        while let Some(chunk) = cursor {
            chunks.push(chunk.bytes.clone());
            cursor = chunk.prev.clone();
        }
        chunks.into_iter().rev().flatten().collect()
    }

    /// The pieces of code along this path, in order: the bytes of each
    /// operation with the moves before it, the node the checker takes for
    /// it, and the function it calls.
    pub(super) fn chunks(&self) -> Vec<&Chunk> {
        let mut out = Vec::new();
        let mut cursor = self.code.as_deref();
        while let Some(chunk) = cursor {
            out.push(chunk);
            cursor = chunk.prev.as_deref();
        }
        out.reverse();
        out
    }
}

/// Before `op`, a stack longer than `Options::places` sends away what it
/// can of the slots a SWAP reaches that `op` does not read, until it is
/// not: a copy nothing reads is dropped, and else the value whose next
/// read (`next`) is furthest ahead goes to the lowest free place. The
/// release-first trial discounts distance by the price of the spill.
/// So what the operations soon read stays within a DUP's reach. `kept` says
/// where a value can lie, by what runs before its last read.
fn evict(
    mut state: State,
    op: &Op,
    need: &[u32],
    next: &dyn Fn(u32) -> (usize, bool),
    kept: &dyn Fn(u32) -> Kept,
    opt: &Options,
) -> Result<State, LayoutError> {
    let (mut cost, mut bytes) = (0, Vec::new());
    while state.stack.len() > opt.places {
        let len = state.stack.len();
        let free = |at: usize| state.stack[at] & IMM == 0 && !op.req.contains(&state.stack[at]);
        let stored = |v: u32| state.mem.iter().any(|&(k, _)| k == v);
        let dead = |at: usize| {
            let v = state.stack[at];
            need[v as usize] == 0 || state.stack[..at].contains(&v) || stored(v)
        };
        let reach = (0..len.min(17))
            .map(|depth| len - 1 - depth)
            .filter(|&at| free(at));
        let gone = reach.clone().find(|&at| dead(at));
        let free_slot = if gone.is_none() { first_free(&state.mem) } else { None };
        let victim = |at: usize| {
            let v = state.stack[at];
            let slot = free_slot.filter(|&slot| kept(v).allows(slot))?;
            // A distant read gives the slot on the stack to more intervening
            // instructions. Charge repeated reloads against that benefit.
            let (distance, restore) = next(v);
            let price = super::objective::Residency(opt);
            let addr = MemoryMap::slot(opt.kept_from, slot.into());
            let penalty = if opt.price_spills {
                price.spill(addr, need[v as usize])
            } else { 1 };
            // A word live across Next must also regain its stack slot.
            // Charge a load even if no later instruction reads it here.
            let penalty = if restore {
                penalty.saturating_add(if opt.price_spills { price.memory(addr) } else { 1 })
            } else { penalty };
            Some(((distance as u128 * u128::from(u64::MAX)) / penalty.max(1), std::cmp::Reverse(penalty), distance, at))
        };
        let Some(at) = gone.or_else(|| reach.filter_map(victim).max().map(|key| key.3)) else { break };
        if at < len - 1 {
            state.stack.swap(at, len - 1);
            bytes.push(0x8f + (len - 1 - at) as u8);
            cost += 3;
        }
        let v = state.stack.pop().expect("the stack is longer than none");
        if gone.is_some() {
            bytes.push(0x50);
            cost += 2;
            continue;
        }
        let place = free_slot
            .ok_or_else(|| LayoutError::StackDepth("spill slot limit exceeded".into()))?;
        let push = push_bytes(U256::from(MemoryMap::slot(opt.kept_from, place as usize)));
        cost += if push[0] == 0x5f { 5 } else { 6 };
        bytes.extend(push);
        bytes.push(0x52);
        state.mem.push((v, place));
        state.mem.sort();
        state.top = state.top.max(place + 1);
        if kept(v) != Kept::Anywhere { state.below = state.below.max(place + 1); }
    }
    if !bytes.is_empty() {
        state.cost += cost;
        state.code = Some(Rc::new(Chunk {
            restored: 0,
            moves: bytes.len(),
            prev: state.code.take(),
            bytes,
            wit: None,
            call: None,
        }));
    }
    Ok(state)
}

/// Estimated future cost of what is on the stack: copies nothing will read.
pub(super) fn debt(stack: &[u32], need: &[u32], soon: &[u32], idle: bool) -> u32 {
    let mut debt = 0;
    // Scan short stacks in place. Keep deep stacks linear in their length.
    let mut left = FxHashMap::default();
    for (depth, &slot) in stack.iter().rev().enumerate() {
        let reads = need[slot as usize];
        let dead = if stack.len() <= 32 {
            let above = &stack[stack.len() - depth..];
            match reads {
                0 => true,
                1 => above.contains(&slot),
                n if n as usize > depth => false,
                n => above.iter().filter(|&&s| s == slot).nth(n as usize - 1).is_some(),
            }
        } else {
            let remaining = left.entry(slot).or_insert(reads);
            let dead = *remaining == 0;
            *remaining = remaining.saturating_sub(1);
            dead
        };
        if dead { debt += if idle { 0 } else if depth == 0 { 2 } else { 5 }; }
    }
    for &v in soon {
        if stack.contains(&v) && !stack.iter().rev().take(16).any(|&s| s == v) {
            debt += 100_000;
        }
    }
    debt
}

/// Estimate one move at the next instruction. A ready operand pair
/// costs nothing in either legal orientation, but a last copy still
/// needed afterwards must be duplicated. A top dead slot can be popped.
pub(super) fn next_move(stack: &[u32], op: &Op, need: &[u32], mem: &[(u32, u16)]) -> u32 {
    if matches(stack, op) && legal(stack, op, need, mem) {
        0
    } else if droppable(stack, need) {
        // The POP is already charged in debt.
        0
    } else if op.imms.contains(&U256::ZERO) {
        2
    } else {
        3
    }
}

/// Schedule `ops` from every state in `beam`. `need` counts the reads still ahead
/// of each value and is advanced past `ops`.
pub(super) fn run(
    ops: &[Op],
    beam: Vec<State>,
    need: &mut Vec<u32>,
    p: u32,
    opt: &Options,
) -> Result<Vec<State>, String> {
    run_with(ops, beam, need, p, opt, false).map_err(String::from)
}

thread_local! {
    /// Where the frame reads each word on the stack next, past the stretch that
    /// is scheduled, of a frame that says so: the number of the operation.
    static AHEAD: RefCell<FxHashMap<u32, u32>> = RefCell::default();
}

/// Sets `AHEAD` for the stretches that follow.
pub(super) fn look_ahead(words: FxHashMap<u32, u32>) {
    AHEAD.with(|ahead| *ahead.borrow_mut() = words);
}

thread_local! {
    /// The runs of operations that were scheduled, each with the states it
    /// ended in and the work that took, and how large they are together. The
    /// layouts of one frame differ in a few arms, and every other arm asks for
    /// the same again. What is found here counts as the work it took, so it
    /// changes no build.
    static FOUND: RefCell<(FxHashMap<(u64, u64), Found>, usize)> = RefCell::default();
}

pub(super) type Found = (Result<Vec<State>, LayoutError>, u64, Uses);

/// Per thread. Morpho Blue retained 229 MiB when a sibling held the
/// other slot and the simplified variant reused the caller's table.
/// Charge shared prefixes once per entry and never admit a partial result.
const FOUND_LIMIT: usize = 256 << 20;

/// All that the search of `ops` from `beam` depends on, as two hashes. Which
/// form another arm has is no part of it, nor what the layout does later.
fn asked(ops: &[Op], beam: &[State], need: &[u32], p: u32, opt: &Options, tidy: bool) -> (u64, u64) {
    let opt = Options { arm_forms: [0; super::ARMS], sweep_arms: 0, bare: false, sink: false, trim: false, ..*opt };
    let held = beam.iter().flat_map(|s| s.stack.iter().copied().chain(s.mem.iter().map(|m| m.0)));
    let made = ops.iter().flat_map(|op| op.result.iter().chain(&op.more).copied());
    let left: Vec<u32> = ops.iter().flat_map(Op::values).chain(held).chain(made).filter(|v| v & IMM == 0).map(|v| need[v as usize]).collect();
    let ahead: Vec<Option<u32>> = if opt.sweep { AHEAD.with(|ahead| beam.iter().flat_map(|s| &s.stack).map(|v| ahead.borrow().get(v).copied()).collect()) } else { Vec::new() };
    let hash = |seed: u64| {
        let mut to = DefaultHasher::new();
        (seed, p, tidy, need.len(), need.get(p as usize), &opt, ops, &left, &ahead).hash(&mut to);
        beam.iter().for_each(|s| (&s.stack, s.cost, &s.mem, s.top, s.below).hash(&mut to));
        to.finish()
    };
    (hash(0), hash(1))
}

/// With `tidy`, an operand nothing reads afterwards is moved and never
/// copied, so that no dead copy of it stays on the stack: for where what is
/// left under the operands cannot be popped later. A word that is read after
/// a call stays on the stack if it can, since what is in memory comes back
/// for a load each.
pub(super) fn run_with(
    ops: &[Op],
    beam: Vec<State>,
    need: &mut Vec<u32>,
    p: u32,
    opt: &Options,
    tidy: bool,
) -> Result<Vec<State>, LayoutError> {
    // A limit counts from the work done before, which is no part of the question.
    let key = (ops.len() > 1 && opt.limit == u64::MAX && beam.iter().all(|s| s.code.is_none()))
        .then(|| asked(ops, &beam, need, p, opt, tidy));
    if let Some((found, spent, used)) = key.and_then(|key| FOUND.with(|found| found.borrow().0.get(&key).cloned())) {
        used.merge();
        WORK.with(|work| work.set(work.get() + spent));
        if found.is_ok() { ops.iter().flat_map(Op::values).for_each(|v| need[v as usize] -= 1); }
        return found;
    }
    let disk = (key.is_some() && ops.len() >= 4 && !crate::effort::limited() && crate::store::store().is_some())
        .then(|| AHEAD.with_borrow(|ahead| super::canon::Canon::new(ops, &beam, need, p, opt, tidy, ahead)));
    let hit = disk.as_ref().and_then(|d| d.lookup());
    let verify = hit.is_some() && std::env::var("TARN_CACHE_VERIFY").as_deref() == Ok("1");
    let before = work_done();
    let replay = if verify { None } else { hit.as_ref() };
    if let Some((found, spent, used)) = replay {
        used.merge();
        WORK.with(|work| work.set(work.get() + spent));
        if found.is_ok() { ops.iter().flat_map(Op::values).for_each(|v| need[v as usize] -= 1); }
    }
    let search = || if opt.sweep && !opt.pressure {
        run_swept(ops, beam, need, p, opt, tidy)
    } else {
        run_anew(ops, beam, need, p, opt, tidy)
    };
    if let Some(key) = key {
        let (found, used) = match replay {
            Some((found, _, used)) => (found.clone(), *used),
            None => Uses::record(search),
        };
        let entry = (found.clone(), work_done() - before, used);
        if let Some(disk) = disk {
            if verify { disk.check(hit.as_ref().unwrap(), &entry); }
            if hit.is_none() { disk.save(&entry); }
        }
        FOUND.with(|runs| {
            let (runs, size) = &mut *runs.borrow_mut();
            let charge = bytes(&entry);
            if charge > FOUND_LIMIT { return; }
            if *size + charge > FOUND_LIMIT {
                runs.clear();
                *size = 0;
            }
            if let Some(old) = runs.insert(key, entry) { *size -= bytes(&old); }
            *size += charge;
        });
        found
    } else {
        search()
    }
}

/// How many words of a stretch that has no layout may change places first.
const EXCHANGES: usize = 6;

/// With `Options::sweep`, a stretch where a word lies too deep is laid out from
/// a stack with no dead word. Then, as often as that takes, the word that is
/// too deep has the place of one that is read later.
fn run_swept(ops: &[Op], beam: Vec<State>, need: &mut Vec<u32>, p: u32, opt: &Options, tidy: bool) -> Result<Vec<State>, LayoutError> {
    let all = need.clone();
    let found = run_with(ops, beam.clone(), need, p, &Options { sweep: false, ..*opt }, tidy);
    if !matches!(found, Err(LayoutError::StackDepth(_))) { return found; }
    let mut from: Vec<State> = beam.into_iter().map(|state| state.swept(&all)).collect();
    for _ in 0..EXCHANGES {
        let (mut left, mut stuck) = (all.clone(), None);
        if let Ok(states) = run_past(ops, from.clone(), &mut left, p, opt, tidy, true, &mut stuck) {
            *need = left;
            return Ok(states);
        }
        let raised = stuck.and_then(|(at, v)| from.iter().map(|state| state.raised(v, at, ops)).collect());
        let Some(raised) = raised else { break };
        from = raised;
    }
    found
}

/// The search itself.
pub(super) fn run_anew(
    ops: &[Op],
    beam: Vec<State>,
    need: &mut Vec<u32>,
    p: u32,
    opt: &Options,
    tidy: bool,
) -> Result<Vec<State>, LayoutError> {
    if opt.places > 0 && ops.iter().any(Op::calls_out) {
        let mut left = need.clone();
        match run_past(ops, beam.clone(), &mut left, p, opt, tidy, false, &mut None) {
            Err(LayoutError::StackDepth(_)) => {}
            done => {
                *need = left;
                return done;
            }
        }
    }
    run_past(ops, beam, need, p, opt, tidy, true, &mut None)
}

/// `across`: words may be in memory during a call. `stuck` is the operation
/// that had no arrangement and the deepest word that it reads.
#[allow(clippy::too_many_arguments)]
fn run_past(
    ops: &[Op],
    mut beam: Vec<State>,
    need: &mut Vec<u32>,
    p: u32,
    opt: &Options,
    tidy: bool,
    across: bool,
    stuck: &mut Option<(usize, u32)>,
) -> Result<Vec<State>, LayoutError> {
    if opt.beam == 0 || beam.is_empty() {
        return Err("empty scheduling beam".into());
    }
    if opt.pressure && ops.len() >= 3 {
        // The pressure scheduler has a string API and calls back into this
        // beam with pressure off. Recover its category at that boundary.
        return schedule::schedule(ops, beam, need, p, opt, tidy).map_err(|why| {
            if work_done() > opt.limit {
                LayoutError::BudgetExceeded(why)
            } else {
                LayoutError::StackDepth(why)
            }
        });
    }
    // Where each value is read, for what is sent to memory.
    let mut reads: FxHashMap<u32, Vec<usize>> = FxHashMap::default();
    if opt.places > 0 {
        for (i, op) in ops.iter().enumerate() {
            op.values()
                .for_each(|v| reads.entry(v).or_default().push(i));
        }
    }
    // The instructions no word is spilled over, and those where a buffer is
    // open with the places that it leaves.
    let losses: Vec<(usize, u16)> = ops.iter().enumerate().filter(|_| opt.places > 0)
        .filter_map(|(i, op)| match op.buffers().map(|buffer| buffer.places).min() {
            _ if op.forgets() || !across && op.calls_out() => Some((i, 0)),
            places => Some((i, places?)),
        }).collect();
    let mut best: hashbrown::HashTable<State> = hashbrown::HashTable::new();
    let mut ranked = Vec::new();
    let mut soon = Vec::new();
    let mut dup_ok = vec![false; need.len()];
    let mut strict_ok = vec![false; need.len()];
    for (i, op) in ops.iter().enumerate() {
        if WORK.with(|work| work.get()) > opt.limit {
            return Err(LayoutError::BudgetExceeded(
                "past the limit on its work".into(),
            ));
        }
        // Operands of this operation may be copied; p may also be placed ahead of time.
        if i>0 {
            for v in ops[i-1].values() {
                dup_ok[v as usize]=false;
                strict_ok[v as usize]=false;
            }
            if let Some(slot)=dup_ok.get_mut(p as usize) { *slot=false; }
            if let Some(slot)=strict_ok.get_mut(p as usize) { *slot=false; }
        }
        for v in op.values() {
            let used = op.req.iter().filter(|&&r| r == v).count() as u32;
            // An operation that takes a value twice needs its copy.
            dup_ok[v as usize] = !tidy || need[v as usize] > used || used > 1;
        }
        if ops[i..ops.len().min((i + 1).saturating_add(opt.lookahead))]
            .iter()
            .any(|o| o.req.contains(&p))
        {
            dup_ok[p as usize] = true;
        }
        // Which of them `v` is read after. `need` counts the reads from here
        // on, those past this segment too.
        let losses = &losses[losses.partition_point(|&(at, _)| at < i)..];
        let kept = |v: u32| {
            if losses.is_empty() { return Kept::Anywhere; }
            let here = reads.get(&v).map_or(&[][..], |at| &at[at.partition_point(|&at| at < i)..]);
            let last = if need[v as usize] as usize > here.len() { usize::MAX } else { here.last().copied().unwrap_or(0) };
            let mut kept = Kept::Anywhere;
            for &(_, places) in losses.iter().take_while(|&&(at, _)| at < last) {
                kept = match kept {
                    _ if places == 0 => return Kept::Nowhere,
                    Kept::Below(n) => Kept::Below(n.min(places)),
                    _ => Kept::Below(places),
                };
            }
            kept
        };
        soon.clear();
        if let Some(op) = ops.get(i+1) { soon.extend(op.values()); }

        // With `strict`, the arrangements that copy no value read for the
        // last time come first, then those of the search as given. Not for
        // a call of many arguments, whose search without a copy goes as
        // deep as a call's may.
        let may_copy = !tidy && !(op.is_call() && op.req.len() > 4);
        if may_copy { Uses::strict(); }
        let mut different = false;
        if opt.strict && may_copy {
            if let Some(slot)=strict_ok.get_mut(p as usize) { *slot=dup_ok[p as usize]; }
            for v in op.values().filter(|&v| v != p) {
                let used = op.req.iter().filter(|&&r| r == v).count() as u32;
                strict_ok[v as usize] = need[v as usize] > used || used > 1;
                different |= strict_ok[v as usize] != dup_ok[v as usize];
            }
        }
        let strict = different.then_some(strict_ok.as_slice());

        let next = |v: u32| {
            let at = reads.get(&v).map_or(&[][..], Vec::as_slice);
            let later = &at[at.partition_point(|&x| x <= i)..];
            let restore = opt.back_edge && need[v as usize] as usize > later.len();
            (later.first().map_or(usize::MAX, |at| at - i), restore)
        };
        if opt.places > 0 {
            beam = beam
                .into_iter()
                .map(|state| evict(state, op, need, &next, &kept, opt))
                .collect::<Result<_, _>>()?;
        }
        // Ranking breaks every tie by the complete key (stack, memory).
        let offer = |best: &mut hashbrown::HashTable<State>,
                     from: &State,
                     stack: Vec<u32>,
                     cost: u32,
                     mut bytes: Vec<u8>| {
            // In multi-loop shape search an entry shuffle can change the
            // entire next loop. Preserve beam ordering until emission.
            let cost = if op.tail.len() != 1
                || op.call.is_some()
                || opt.shapes && opt.deep_entry && opt.array_base == 0
            {
                cost
            } else {
                cost - Op::orient(&mut bytes, op.commutes)
            };
            // The state itself owns the key. Check equality on every
            // hash collision, and clone memory only for a new key.
            let hash = rustc_hash::FxBuildHasher.hash_one((&stack,&from.mem));
            let old = best.find_mut(hash, |s| s.stack == stack && s.mem == from.mem);
            if old.as_ref().is_some_and(|s|s.cost<=cost) { return; }
            let moves = if op.scratch_access() {
                bytes.len()
            } else {
                bytes.len() - op.tail.len()
            };
            let code = Some(Rc::new(Chunk {
                restored: 0,
                moves,
                prev: from.code.clone(),
                bytes,
                wit: op.wit,
                call: op.call,
            }));
            if let Some(state) = old {
                debug_assert_eq!((&state.stack,&state.mem),(&stack,&from.mem));
                state.cost = cost;
                state.code = code;
                state.top = from.top;
                state.below = from.below;
            } else {
                let state = State { stack, cost, code, mem:from.mem.clone(), top:from.top, below:from.below };
                best.insert_unique(hash,state,|s|rustc_hash::FxBuildHasher.hash_one((&s.stack,&s.mem)));
            }
        };
        // An operation that is no instruction, a new name for its one
        // operand (the end of a branch's side): where the operand is read
        // for the last time and lies once on the stack, it takes the name
        // where it lies, and is not brought to the top for it.
        let named = op.req.len() == 1
            && op.req[0] != IMM
            && op.tail.is_empty()
            && op.more.is_empty()
            && !op.is_call()
            && op.gas == 0;
        for state in &beam {
            if let Some(result) = op.result.filter(|_| {
                named
                    && need[op.req[0] as usize] == 1
                    && state.stack.iter().filter(|&&v| v == op.req[0]).count() == 1
            }) {
                let stack: Vec<u32> = state
                    .stack
                    .iter()
                    .map(|&v| if v == op.req[0] { result } else { v })
                    .collect();
                offer(&mut best, state, stack, state.cost, Vec::new());
            }
            let moved = strict.map_or(Vec::new(), |strict| {
                arrangements(&state.stack, op, need, strict, opt, false, &state.mem)
            });
            let given = arrangements(&state.stack, op, need, &dup_ok, opt, false, &state.mem);
            for (mut stack, moves_cost, mut bytes) in moved.into_iter().chain(given) {
                stack.truncate(stack.len() - op.req.len());
                if let Some(result) = op.result {
                    stack.push(result);
                }
                stack.extend(&op.more);
                bytes.extend_from_slice(&op.tail);
                offer(
                    &mut best,
                    state,
                    stack,
                    state.cost + moves_cost + op.gas,
                    bytes,
                );
            }
        }
        // Pushing the first argument can bury the last one below DUP16.
        // Only retry a failed beam. Evict non-operands until even the
        // deepest input can be copied after the other operands are pushed.
        // The ordinary slot allocator and segment reloads own these spills.
        if best.is_empty()
            && opt.deep_operands
            && opt.places > 0
            && (1..=16).contains(&op.req.len())
        {
            let room = Options {
                places: opt.places.min(17 - op.req.len()),
                ..*opt
            };
            for from in &beam {
                let state = evict(from.clone(), op, need, &next, &kept, &room)?;
                if let Some((mut stack, gas, mut bytes)) =
                    swapped_up(&state.stack, op, need, opt, &state.mem)
                {
                    stack.truncate(stack.len() - op.req.len());
                    stack.extend(op.result);
                    stack.extend(&op.more);
                    bytes.extend_from_slice(&op.tail);
                    offer(&mut best, &state, stack, state.cost + gas + op.gas, bytes);
                }
            }
        }
        // Where none is within reach, the copies nothing reads are dropped
        // first and the search is made again from there: the search for
        // one operation's operands takes the cheapest moves and leaves
        // what it copied for the last time where it lay, and under enough
        // of those a value still to be read lies past a DUP16. Only then:
        // a build that found an arrangement keeps it.
        if best.is_empty() {
            for state in &beam {
                let (stack, spent, dropped) = cleared(&state.stack, need);
                if spent == 0 {
                    continue;
                }
                for (mut stack, moves_cost, moves) in
                    arrangements(&stack, op, need, &dup_ok, opt, false, &state.mem)
                {
                    stack.truncate(stack.len() - op.req.len());
                    if let Some(result) = op.result {
                        stack.push(result);
                    }
                    stack.extend(&op.more);
                    let bytes: Vec<u8> = dropped
                        .iter()
                        .chain(&moves)
                        .chain(&op.tail)
                        .copied()
                        .collect();
                    offer(
                        &mut best,
                        state,
                        stack,
                        state.cost + spent + moves_cost + op.gas,
                        bytes,
                    );
                }
            }
        }
        // Where no arrangement is within the moves allowed for the state a
        // loop starts from (`tidy`) in a kernel of several loops, where it
        // lies as the loop before left it: the search goes as deep as a
        // call's does. Not elsewhere: a build that cannot be laid out has
        // to fail soon, and one that could not be must not come to be.
        if best.is_empty() && !op.is_call() && tidy && opt.deep_entry {
            for state in &beam {
                for (mut stack, moves_cost, mut bytes) in
                    arrangements(&state.stack, op, need, &dup_ok, opt, true, &state.mem)
                {
                    stack.truncate(stack.len() - op.req.len());
                    if let Some(result) = op.result {
                        stack.push(result);
                    }
                    stack.extend(&op.more);
                    bytes.extend_from_slice(&op.tail);
                    offer(
                        &mut best,
                        state,
                        stack,
                        state.cost + moves_cost + op.gas,
                        bytes,
                    );
                }
            }
        }
        if best.is_empty() {
            // Preserve evicted values in their slots. Use the free slots
            // for a deterministic permutation when even the operand set
            // alone exceeds DUP16 (e.g. a wide internal call). Over a buffer
            // with bytes the slots are those below it.
            if opt.deep_operands && opt.places > 0 {
                let over = op.buffer().filter(|buffer| buffer.filled);
                for state in &beam {
                    let mut imms = op.imms.clone();
                    let mut places = op.places.clone();
                    places.resize(imms.len(), None);
                    let mut stack: Vec<_> = state
                        .stack
                        .iter()
                        .copied()
                        .enumerate()
                        .filter_map(|(i, v)| {
                            (need[v as usize] as usize > op.req.iter().filter(|&&x| x == v).count()
                                && !state.stack[..i].contains(&v)
                                && !state.mem.iter().any(|&(x, _)| x == v))
                            .then_some(v)
                        })
                        .collect();
                    let mut target = stack.clone();
                    for &v in &op.req {
                        if let Some(&(_, slot)) = state.mem.iter().find(|&&(x, _)| x == v) {
                            target.push(IMM | imms.len() as u32);
                            imms.push(U256::ZERO);
                            places.push(Some(MemoryMap::slot(opt.kept_from, slot as usize)));
                        } else {
                            target.push(v);
                        }
                    }
                    let Some((cost, mut bytes, end)) = MemoryMap::restack_in(
                        opt.kept_from, &state.stack, &target, &imms, &places, &state.mem,
                    ) else { continue };
                    if over.is_some_and(|buffer| end > buffer.places) { continue; }
                    let mut from = state.clone();
                    from.top = from.top.max(end);
                    if over.is_some() { from.below = from.below.max(end); }
                    stack.extend(op.result);
                    stack.extend(&op.more);
                    bytes.extend_from_slice(&op.tail);
                    offer(&mut best, &from, stack, state.cost + cost + op.gas, bytes);
                }
            }
        }
        if best.is_empty() {
            // What the operation reads, as the first layout tried has it.
            let stack = beam.first().map_or(&[][..], |state| &state.stack[..]);
            let depth = |v: u32| {
                stack
                    .iter()
                    .rposition(|&s| s == v)
                    .map(|at| stack.len() - at)
            };
            *stuck = op.values().filter_map(|v| Some((depth(v)?, v))).max().map(|(_, v)| (i, v));
            let reads = match op.values().map(depth).collect::<Option<Vec<usize>>>() {
                None => format!(
                    "it reads a value that is not among the {} on the stack",
                    stack.len()
                ),
                Some(depths) => format!(
                    "what it reads lies up to {} deep among the {} values on the stack",
                    depths.iter().max().unwrap_or(&0),
                    stack.len()
                ),
            };
            let missing: Vec<_> = op
                .values()
                .filter(|v| !stack.contains(v) && !beam[0].mem.iter().any(|x| x.0 == *v))
                .collect();
            let held = (0..stack.len())
                .filter(|&at| stack[at] & IMM == 0 && !stack[..at].contains(&stack[at]) && kept(stack[at]) == Kept::Nowhere)
                .count();
            let past = if held == 0 { String::new() } else {
                format!("; {held} of them are read again after a call or a copy, which no word kept in memory outlives")
            };
            return Err(LayoutError::StackDepth(format!("operation {i}: no stack arrangement within reach: {reads}{past} (arity {}, tidy {tidy}, slots {}, missing {missing:?})", op.req.len(), opt.places)));
        }
        for v in op.values() {
            need[v as usize] -= 1;
        }
        let next = ops.get(i + 1).filter(|_| opt.deep_hot && opt.hot);
        // Debt can affect only the order, never a lone candidate.
        if best.len() > 1 { Uses::idle(); }
        ranked.extend(best.drain()
            .map(|s| {
                let moves = next.map_or(0, |op| next_move(&s.stack, op, need, &s.mem));
                (s.cost + debt(&s.stack, need, &soon, opt.idle) + moves, s)
            }));
        keep_best(&mut ranked, opt.beam);
        // A place is free once its value was read for the last time.
        ranked
            .iter_mut()
            .for_each(|(_, s)| s.mem.retain(|&(v, _)| need[v as usize] > 0));

        beam.clear();
        beam.extend(ranked.drain(..).map(|(_,s)| s));
    }
    Ok(beam)
}

pub(super) fn count_reads(lists: &[&[Op]], values: usize) -> Vec<u32> {
    let mut need = vec![0u32; values];
    for op in lists.iter().flat_map(|ops| ops.iter()) {
        for v in op.values() {
            need[v as usize] += 1;
        }
    }
    need
}

#[test]
fn spill_candidates_share_the_first_free_slot_below_their_limit() {
    for count in [0, 1, 63, 64, 65, 255, 256, 512, u16::MAX] {
        let mut mem: Vec<_> = (0..count).rev().enumerate().map(|(i, n)| (i as u32, n)).collect();
        assert_eq!(first_free(&mem), (count < u16::MAX).then_some(count));
        if count == 0 { continue; }
        let (_, hole) = mem.remove(usize::from(count) / 2);
        assert_eq!(first_free(&mem), Some(hole));
        assert!(Kept::Anywhere.allows(hole));
        assert!(Kept::Below(hole + 1).allows(hole));
        assert!(!Kept::Below(hole).allows(hole));
        assert!(!Kept::Nowhere.allows(hole));
    }
}

/// Stack prefixes shared by several final states are charged once.
fn bytes(found:&Found) -> usize {
    let mut n=size_of::<((u64,u64),Found)>();
    let states=match &found.0 {
        Err(e)=>return n+e.to_string().len(),
        Ok(states)=>states,
    };
    n+=states.capacity()*size_of::<State>();
    let mut seen=rustc_hash::FxHashSet::default();
    for s in states {
        n+=s.stack.capacity()*4+s.mem.capacity()*size_of::<(u32,u16)>();
        let mut rest=s.code.as_deref();
        while let Some(c)=rest {
            if !seen.insert(std::ptr::from_ref(c)) {break;}
            n+=size_of::<Chunk>()+2*size_of::<usize>()+c.bytes.capacity();
            rest=c.prev.as_deref();
        }
    }
    n
}

pub fn found_bytes() -> usize {
    FOUND.with_borrow(|(_, size)| *size)
}

// One state per (stack, memory), so the comparison is total. Memory
// places are released only after selection because they break ties.
fn keep_best(ranked:&mut Vec<(u32,State)>, width:usize) {
    let order = |a:&(u32,State),b:&(u32,State)| {
        a.0.cmp(&b.0).then_with(||a.1.stack.cmp(&b.1.stack)).then_with(||a.1.mem.cmp(&b.1.mem))
    };
    if width>0 && ranked.len()>width {ranked.select_nth_unstable_by(width-1,order);}
    ranked.truncate(width);
    ranked.sort_unstable_by(order);
}

#[cfg(test)]
#[test]
fn selection_keeps_the_sorted_prefix_including_memory_ties() {
    let mut seed = 23u32;
    let mut all = Vec::new();
    for i in 0..300 {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        all.push((seed%4,State{stack:vec![seed%7],cost:i,code:None,mem:vec![(i,0)],top:0,below:0}));
    }
    let mut reference = all.clone();
    reference.sort_by_key(|(score,s)|(*score,s.stack.clone(),s.mem.clone()));
    for width in [0,1,2,5,16,24,99,300,301] {
        let mut trial=all.clone();
        keep_best(&mut trial,width);
        assert!(trial.iter().map(|x|x.1.cost).eq(reference.iter().take(width).map(|x|x.1.cost)));
    }
}

#[test]
fn debt_matches_the_remaining_reads_map() {
    let mut r = 7u32;
    let mut next = || {r=r.wrapping_mul(1664525).wrapping_add(1013904223);r>>8};
    for len in 0..=64 {
        for _ in 0..100 {
            let stack:Vec<_>=(0..len).map(|_| next()%16).collect();
            let need:Vec<_>=(0..16).map(|_|next()%5).collect();
            let soon = [next()%16,next()%16];
            for idle in [false,true] {
                let mut left = FxHashMap::default();
                let mut expected=0;
                for (depth,&v) in stack.iter().rev().enumerate() {
                    let reads=left.entry(v).or_insert(need[v as usize]);
                    if *reads==0 && !idle {expected+=if depth==0 {2} else {5};}
                    *reads=reads.saturating_sub(1);
                }
                for v in soon {
                    if stack.iter().rev().position(|&x|x==v).is_some_and(|n|n>=16) {expected+=100_000;}
                }
                assert_eq!(debt(&stack,&need,&soon,idle),expected);
            }
        }
    }
}
