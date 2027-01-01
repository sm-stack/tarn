//! Reuse an ordered method before linking. The dispatch and the final
//! narrowing pass still see every byte, jump, witness and cost in order.
use super::*;
use std::sync::{Arc, Mutex};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

// A trial may differ in an option whose decision point the arm never
// reaches. Record those decisions on this worker, including failed inner
// searches. Nested method lookups are disabled for the whole recording.
#[derive(Clone, Copy, Default)]
pub(in crate::codegen) struct Uses {
    remat: bool,
    trim: bool,
    either: bool,
    ahead: bool,
    idle: bool,
    strict: bool,
    swap: usize,
}

thread_local! {
    static RECORD: std::cell::Cell<Option<Uses>> = const { std::cell::Cell::new(None) };
}

impl Uses {
    pub(in crate::codegen) fn parts(self) -> (u8, usize) {
        let flags = [self.remat, self.trim, self.either, self.ahead, self.idle, self.strict];
        (flags.into_iter().enumerate().fold(0, |n,(i,f)| n | ((f as u8) << i)), self.swap)
    }

    pub(in crate::codegen) fn from_parts(flags: u8, swap: usize) -> Option<Self> {
        let [remat, trim, either, ahead, idle, strict] = [1,2,4,8,16,32].map(|bit| flags & bit != 0);
        (flags < 64).then_some(Self { remat, trim, either, ahead, idle, strict, swap })
    }

    pub(in crate::codegen) fn record<T>(f: impl FnOnce() -> T) -> (T, Self) {
        struct Restore(Option<Uses>);
        impl Drop for Restore {
            fn drop(&mut self) { RECORD.set(self.0); }
        }
        let restore = Restore(RECORD.replace(Some(Self::default())));
        let result = f();
        let used = RECORD.get().expect("recording a layout");
        drop(restore);
        used.merge();
        (result, used)
    }

    // The beam can itself cache a stretch, including a nested pressure
    // schedule. Its decisions count on both a fresh run and a replay.
    pub(in crate::codegen) fn merge(self) {
        Self::note(|u| {
            u.remat |= self.remat;
            u.trim |= self.trim;
            u.either |= self.either;
            u.ahead |= self.ahead;
            u.idle |= self.idle;
            u.strict |= self.strict;
            u.swap = u.swap.max(self.swap);
        });
    }

    pub(in crate::codegen) fn needs_remat() -> bool {
        RECORD.get().is_some_and(|u| !u.remat)
    }

    fn note(update: impl FnOnce(&mut Self)) {
        if let Some(mut uses) = RECORD.get() {
            update(&mut uses);
            RECORD.set(Some(uses));
        }
    }

    pub(in crate::codegen) fn remat() { Self::note(|u| u.remat = true); }
    pub(in crate::codegen) fn strict() { Self::note(|u| u.strict = true); }
    pub(in crate::codegen) fn swap(depth: usize) { Self::note(|u| u.swap = u.swap.max(depth)); }
    pub(in crate::codegen) fn idle() { Self::note(|u| u.idle = true); }
    pub(super) fn trim() { Self::note(|u| u.trim = true); }
    pub(super) fn either() { Self::note(|u| u.either = true); }
    pub(super) fn ahead() { Self::note(|u| u.ahead = true); }
}

#[derive(Clone, Copy)]
struct Choices {
    remat: bool,
    trim: bool,
    either: bool,
    ahead: bool,
    idle: bool,
    strict: bool,
    swap: usize,
}

impl Choices {
    fn take(opt: &mut Options) -> Self {
        use std::mem::take;
        Self {
            remat: take(&mut opt.remat), trim: take(&mut opt.trim),
            either: take(&mut opt.either), ahead: take(&mut opt.ahead),
            idle: take(&mut opt.idle), strict: take(&mut opt.strict),
            swap: take(&mut opt.max_swap),
        }
    }

    fn matches(self, other: Self, used: Uses) -> bool {
        (!used.remat || self.remat == other.remat)
            && (!used.trim || self.trim == other.trim)
            && (!used.either || self.either == other.either)
            && (!used.ahead || self.ahead == other.ahead)
            && (!used.idle || self.idle == other.idle)
            && (!used.strict || self.strict == other.strict)
            && self.swap.min(used.swap) == other.swap.min(used.swap)
    }
}

struct Entry {
    choices: Choices,
    used: Uses,
    result: Result<Block, (LayoutError, u64)>,
}

type Slot = Arc<Mutex<Vec<Entry>>>;

fn lock(slot: &Slot) -> Result<std::sync::MutexGuard<'_, Vec<Entry>>, LayoutError> {
    // The worker that failed owns the panic. Its join will propagate it.
    // Do not run the same failing search again or read a partial result.
    slot.lock().map_err(|_| "another worker failed while laying out this arm".into())
}

#[derive(Default)]
struct Table {
    regions: HashMap<usize, Vec<(Key, Slot)>>,
    words: usize,
}

#[derive(Default)]
pub(super) struct Cache {
    // Hold the table lock only to find a slot. Different forms can be
    // scheduled concurrently, even when they are for the same region.
    table: Mutex<Table>,
    hits: AtomicUsize,
    misses: AtomicUsize,
}

impl Cache {
    pub(super) fn counts(&self) -> (usize, usize) {
        (self.hits.load(Relaxed), self.misses.load(Relaxed))
    }

    fn slot(&self, region: usize, key: Key) -> Option<Slot> {
        let mut table = self.table.lock().ok()?;
        let Table { regions, words } = &mut *table;
        let bucket = regions.entry(region).or_default();
        if let Some((_, slot)) = bucket.iter().find(|(other, _)| *other == key) {
            return Some(slot.clone());
        }
        // Bound both the number of entries and the total graph words they
        // cover. Saturation only causes ordinary uncached emission.
        let charge = 512 + key.values;
        if *words + charge > 32_000_000 { return None; }
        *words += charge;
        let slot = Slot::default();
        bucket.push((key, slot.clone()));
        Some(slot)
    }
}

// The graph, places, profile and base belong to MethodSearch. Frame options
// determine preparation (pins, memory, sunk operands), the effective options
// determine scheduling. Dispatch pressure has already produced the live
// state. DROPS has already settled it. Other arms' forms are never consulted.
#[derive(PartialEq, Eq)]
#[cfg_attr(test, derive(Clone))]
struct Key {
    frame: Options,
    schedule: Options,
    sweeps: bool,
    selector: Option<u32>,
    start: LiveState,
    values: usize,
    need: Vec<(usize, u32)>,
    falls: bool,
    spine: (Vec<usize>, usize),
    state: Context,
}

// These are inputs, not snapshots to restore. A live witness prefix is
// consumed by the first cut. Memory height feeds beam ranking and buffers.
// Earlier labels for shared payloads may move, their bytes and order matter.
#[derive(PartialEq, Eq)]
#[cfg_attr(test, derive(Clone))]
struct Context {
    here: Option<(usize, bool)>,
    steps: usize,
    wit: Vec<u32>,
    mem_top: u16,
    asked: HashMap<usize, usize>,
    sunk: BTreeSet<usize>,
    failure: bool,
    stubs: Vec<Vec<u8>>,
    reverts: Vec<Vec<u8>>,
}

impl Context {
    fn capture(e: &Emitter<'_>, region: usize) -> Self {
        // steps_of overwrites here and settles at the first ordinary node,
        // unless a pending requirement or loop entry can run before it.
        let fresh = !e.asks.contains_key(&region) && e.laid.get(region)
            .and_then(|laid| laid.first()).is_some_and(|&(_, id)|
                !e.led.contains(&id) && !e.eves.contains_key(&id) && !e.arms.contains_key(&id)
                    && !matches!(e.low.ops[id], LOp::Ite(..)));
        let mut state = Self {
            here: (!fresh).then_some((e.here, e.settles)),
            steps: e.steps, wit: e.wit.clone(), mem_top: e.mem_top,
            asked: HashMap::new(), sunk: BTreeSet::new(), failure: e.failure.is_some(),
            stubs: e.stubs.iter().map(|p| p.0.clone()).collect(),
            reverts: e.reverts.iter().map(|p| p.0.clone()).collect(),
        };
        if !e.asked.is_empty() || !e.sunk.is_empty() {
            let mut pending = vec![region];
            while let Some(r) = pending.pop() {
                if let Some(&done) = e.asked.get(&r) { state.asked.insert(r, done); }
                if e.sunk.contains_key(&r) { state.sunk.insert(r); }
                for id in e.within(r) {
                    if let Some(&(a, b)) = e.arms.get(id) { pending.extend([a, b]); }
                }
            }
        }
        state
    }
}

// Write-only high-water marks accumulate by maximum or union. Isolate the
// contribution of this arm even if an earlier arm had a higher maximum.
#[derive(Default, Clone)]
struct Bounds {
    inner_end: usize,
    least: BTreeMap<usize, usize>,
    crossed: BTreeSet<usize>,
}

impl Bounds {
    fn take(e: &mut Emitter<'_>) -> Self {
        Self {
            inner_end: std::mem::take(&mut e.inner_end),
            least: std::mem::take(&mut e.least),
            crossed: std::mem::take(&mut e.crossed),
        }
    }

    fn merge(&self, e: &mut Emitter<'_>) {
        e.inner_end = e.inner_end.max(self.inner_end);
        for (&id, &end) in &self.least {
            let least = e.least.entry(id).or_default();
            *least = (*least).max(end);
        }
        e.crossed.extend(&self.crossed);
    }
}

// Only new loop heads can be referenced by a terminal arm (see ends).
// Save local effects, never another arm's loop map or consumed operands.
struct Effects {
    here: usize,
    settles: bool,
    steps: usize,
    wit: Vec<u32>,
    mem_top: u16,
    bounds: Bounds,
    heads: Vec<(usize, turns::Turn)>,
    exits: Vec<(usize, turns::Exit)>,
    bodies: Vec<(usize, usize)>,
    asked: Vec<(usize, usize)>,
    consumed: Vec<usize>,
    failure: Option<usize>,
    stubs: Vec<(Vec<u8>, usize)>,
    reverts: Vec<(Vec<u8>, usize)>,
}

impl Effects {
    fn capture(e: &Emitter<'_>, start: &Start) -> Self {
        let local = |label: usize| label >= start.labels;
        Self {
            here: e.here, settles: e.settles, steps: e.steps, wit: e.wit.clone(),
            mem_top: e.mem_top,
            bounds: Bounds { inner_end: e.inner_end, least: e.least.clone(), crossed: e.crossed.clone() },
            heads: e.heads.iter().filter(|(_, t)| local(t.label)).map(|(&h, t)| (h, t.clone())).collect(),
            exits: e.exits.iter().filter(|(_, t)| local(t.label)).map(|(&h, t)| (h, t.clone())).collect(),
            bodies: e.heat.heads.iter().filter_map(|(&h, lp)| Some((h, lp.body.filter(|&l| local(l))?))).collect(),
            asked: e.asked.iter().filter(|(r, n)| start.asked.get(r) != Some(n)).map(|(&r, &n)| (r, n)).collect(),
            consumed: start.sunk.iter().copied().filter(|r| !e.sunk.contains_key(r)).collect(),
            failure: e.failure.filter(|&l| local(l)),
            stubs: e.stubs[start.stubs..].to_vec(), reverts: e.reverts[start.shared..].to_vec(),
        }
    }

    fn apply(&self, e: &mut Emitter<'_>, label: impl Fn(usize) -> usize, cost: impl Fn(u32) -> u32) {
        e.here = self.here;
        e.settles = self.settles;
        e.steps = self.steps;
        e.wit.clone_from(&self.wit);
        e.mem_top = self.mem_top;
        self.bounds.merge(e);
        for (h, t) in &self.heads { e.heads.insert(*h, t.moved(&label, &cost)); }
        for (h, t) in &self.exits { e.exits.insert(*h, t.moved(&label, &cost)); }
        for &(h, body) in &self.bodies { e.heat.heads.get_mut(&h).unwrap().body = Some(label(body)); }
        e.asked.extend(self.asked.iter().copied());
        for r in &self.consumed { e.sunk.remove(r); }
        if let Some(l) = self.failure { e.failure = Some(label(l)); }
        e.stubs.extend(self.stubs.iter().map(|(code, l)| (code.clone(), label(*l))));
        e.reverts.extend(self.reverts.iter().map(|(code, l)| (code.clone(), label(*l))));
    }
}

struct Start {
    entry: u32,
    asked: HashMap<usize, usize>,
    sunk: Vec<usize>,
    stubs: usize,
    shared: usize,
    pc: usize,
    labels: usize,
    placed: usize,
    fixups: usize,
    calls: usize,
    relocs: usize,
    marks: usize,
    plan: usize,
    paths: usize,
    costs: usize,
    turns: usize,
    reverts: usize,
    latches: usize,
    work: u64,
}

enum Destination {
    Local(usize),
    Shared(usize),
    Pending,
}

#[derive(Clone, Copy)]
enum Target {
    Local(usize),
    Stub(usize),
    Failure,
}

struct Block {
    first: usize,
    entry: u32,
    code: Vec<u8>,
    labels: Vec<Destination>,
    placed: Vec<(usize, usize)>,
    fixups: Vec<(usize, Target)>,
    calls: Vec<(usize, usize)>,
    relocs: Vec<RelocSite>,
    marks: Vec<(usize, Mark)>,
    plan: Vec<PlanLine>,
    trace: Vec<Step>,
    paths: Vec<u32>,
    costs: Vec<u32>,
    turns: Vec<u32>,
    reverts: Vec<usize>,
    latches: Vec<usize>,
    effects: Effects,
    work: u64,
}

impl Start {
    fn at(e: &Emitter<'_>, join: &Join, entry: u32) -> Self {
        Self {
            entry, asked: e.asked.clone(), sunk: e.sunk.keys().copied().collect(),
            stubs: e.stubs.len(), shared: e.reverts.len(),
            pc: e.code.len(), labels: e.labels.len(), placed: e.placed.len(),
            fixups: e.fixups.len(), calls: e.calls.len(), relocs: e.relocs.len(), marks: e.marks.len(),
            plan: e.plan.len(), paths: e.paths.len(), costs: join.costs.len(),
            turns: e.whole.turns.len(), reverts: e.whole.reverts.len(),
            latches: e.heat.latches.len(), work: work_done(),
        }
    }

    fn finish(self, e: &Emitter<'_>, join: &Join) -> Option<Block> {
        // A shared revert can point backwards into another arm, whose PC
        // may change on replay. Remember its symbolic label instead.
        let labels = e.labels[self.labels..].iter().map(|&pc| {
            Some(if pc == usize::MAX { Destination::Pending }
            else if pc >= e.base + self.pc { Destination::Local(pc - e.base - self.pc) }
            else {
                let index = e.reverts[..self.shared].iter().position(|&(_, l)| e.labels[l] == pc)?;
                Destination::Shared(index)
            })
        }).collect::<Option<_>>()?;
        let fixups = e.fixups[self.fixups..].iter().map(|&(pc, l)| {
            let target = if l >= self.labels { Target::Local(l) }
                else if Some(l) == e.failure { Target::Failure }
                else { Target::Stub(e.stubs[..self.stubs].iter().position(|p| p.1 == l)?) };
            Some((pc - self.pc, target))
        }).collect::<Option<_>>()?;
        fn relative(steps: &mut [Step], entry: u32) {
            for step in steps {
                match step {
                    Step::Revert { upto, .. } => *upto -= entry,
                    Step::Fork { taken, other, .. } => { relative(taken, entry); relative(other, entry); }
                    Step::Ways => {}
                }
            }
        }
        let mut trace = e.trace.last()?.clone();
        relative(&mut trace, self.entry);
        Some(Block {
            first: self.labels, entry: self.entry, fixups, trace,
            code: e.code[self.pc..].to_vec(), labels,
            placed: e.placed[self.placed..].iter().map(|&(l, pc)| (l, pc - self.pc)).collect(),
            calls: e.calls[self.calls..].iter().map(|&(pc, f)| (pc - self.pc, f)).collect(),
            relocs: e.relocs[self.relocs..].iter().map(|r| RelocSite { at: r.at - self.pc, ..*r }).collect(),
            marks: e.marks[self.marks..].iter().map(|(pc, m)| (pc - self.pc, m.clone())).collect(),
            plan: e.plan[self.plan..].to_vec(),
            paths: e.paths[self.paths..].to_vec(), costs: join.costs[self.costs..].to_vec(),
            turns: e.whole.turns[self.turns..].to_vec(), reverts: e.whole.reverts[self.reverts..].iter().map(|i| i - self.costs).collect(),
            latches: e.heat.latches[self.latches..].to_vec(),
            effects: Effects::capture(e, &self), work: work_done() - self.work,
        })
    }
}

impl Block {
    fn append(&self, e: &mut Emitter<'_>, join: &mut Join, entry: u32) {
        // Branch discounts and loop gas are differences. Only absolute
        // path costs, including those inside nested revert traces, move.
        let cost = |c: u32| entry + (c - self.entry);
        let delta = i64::from(entry) - i64::from(self.entry);
        let from = e.code.len();
        let labels = e.labels.len();
        let label = |l: usize| labels + (l - self.first);
        e.code.extend_from_slice(&self.code);
        for dest in &self.labels {
            e.labels.push(match *dest {
                Destination::Local(pc) => e.base + from + pc,
                Destination::Shared(i) => e.labels[e.reverts[i].1],
                Destination::Pending => usize::MAX,
            });
        }
        e.placed.extend(self.placed.iter().map(|&(l, pc)| (label(l), from + pc)));
        for &(pc, target) in &self.fixups {
            let l = match target {
                Target::Local(l) => label(l),
                Target::Stub(i) => e.stubs[i].1,
                Target::Failure => e.failure.expect("shared failure in the key"),
            };
            e.fixups.push((from + pc, l));
        }
        e.calls.extend(self.calls.iter().map(|&(pc, f)| (from + pc, f)));
        e.relocs.extend(self.relocs.iter().map(|r| r.moved(from)));
        e.marks.extend(self.marks.iter().map(|(pc, m)| (from + pc, match *m {
            Mark::Fail(c, tail) => Mark::Fail(c + delta, tail),
            Mark::Revert(c, tail) => Mark::Revert(c + delta, tail),
            _ => m.clone(),
        })));
        e.plan.extend_from_slice(&self.plan);
        let trace = e.trace.last_mut().unwrap();
        let start = trace.len();
        trace.extend_from_slice(&self.trace);
        raise(&mut trace[start..], entry);
        e.paths.extend(self.paths.iter().copied().map(cost));
        let ways = join.costs.len();
        join.costs.extend(self.costs.iter().copied().map(cost));
        e.whole.turns.extend_from_slice(&self.turns);
        e.whole.reverts.extend(self.reverts.iter().map(|i| ways + i));
        e.heat.latches.extend_from_slice(&self.latches);
        self.effects.apply(e, label, cost);
        WORK.set(work_done() + self.work);
    }
}

impl<'a> Emitter<'a> {
    // Only whole terminal methods have private read counts and no live
    // continuation. Nested joins within one such method are self-contained.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn method_side(&mut self, arm: Option<usize>, region: usize, at: LiveState,
        need: &mut Vec<u32>, tail: Vec<Op>, join: &mut Join, falls: bool,
    ) -> Result<(), LayoutError> {
        let cache = self.arm_cache.filter(|_| arm.is_some() && tail.is_empty()
            && self.met.is_empty() && self.strays.is_empty() && self.adrift.is_empty()
            && join.into.is_none() && join.meet.is_none() && self.switches.is_empty()
            && (self.heads.is_empty() || self.ends(region)));
        let Some((cache, original)) = cache else {
            return self.side(region, at, need, vec![], tail, join, falls);
        };
        self.cached_side(cache, original, region, at, need, join, falls)
    }

    // Keep the key and the block off the recursive fork path.
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn cached_side(&mut self, cache: &'a Cache, original: &'a Options, region: usize,
        at: LiveState, need: &mut Vec<u32>, join: &mut Join, falls: bool,
    ) -> Result<(), LayoutError> {
        let arm = IN_ARM.get();
        // Bare only changes which literals are pinned. Sinking has no
        // effect without pins. The sweep mask also controls whether the
        // frame prepared read positions for mending a deep stack.
        let options = |opt: Options| Options {
            arm_forms: [0; ARMS], sweep_arms: u128::from(opt.mends && opt.sweep_arms != 0),
            bare: self.pins.is_empty(), sink: opt.sink && !self.pins.is_empty(), ..opt
        };
        let mut schedule = options(*self.opt);
        let choices = Choices::take(&mut schedule);
        let mut start = at.clone();
        start.cost = 0;
        // Frame remat affects pinning. Other scheduling decisions are
        // already represented by the effective form and the live state.
        let mut frame = options(*original);
        Choices::take(&mut frame);
        frame.remat = original.remat;
        frame.pressure = false;
        let key = Key {
            frame, schedule, sweeps: self.sweeps, selector: self.heat.active,
            start, values: need.len(), falls,
            need: need.iter().copied().enumerate().filter(|&(_, n)| n != 0).collect(),
            spine: self.spine.clone(), state: Context::capture(self, region),
        };
        let Some(slot) = cache.slot(region, key) else {
            return self.side(region, at, need, vec![], vec![], join, falls);
        };
        // Lock just this key through its first layout. Disable lookup in
        // nested forks so no worker can wait on a second slot.
        let mut saved = lock(&slot)?;
        if let Some(entry) = saved.iter().find(|e| choices.matches(e.choices, e.used)) {
            cache.hits.fetch_add(1, Relaxed);
            return match &entry.result {
                Ok(block) => { block.append(self, join, at.cost); Ok(()) }
                Err((why, work)) => {
                    WORK.set(work_done() + work);
                    Err(why.clone())
                }
            };
        }
        cache.misses.fetch_add(1, Relaxed);
        // Charge each additional variant against the same per-search cap.
        if !saved.is_empty() {
            let reserve = cache.table.lock().is_ok_and(|mut table| {
                let charge = 512 + need.len();
                if table.words + charge > 32_000_000 { return false; }
                table.words += charge;
                true
            });
            if !reserve {
                drop(saved);
                return self.side(region, at, need, vec![], vec![], join, falls);
            }
        }
        let feedback = self.feedback.len();
        let start = Start::at(self, join, at.cost);
        let prior = Bounds::take(self);
        let spine = self.spine.clone();
        self.arm_cache = None;
        let (result, used) = Uses::record(|| self.side(region, at, need, vec![], vec![], join, falls));
        self.arm_cache = Some((cache, original));
        // A cached block cannot replay requests to change its own entry.
        if self.spine == spine && self.feedback.len() == feedback && feedback < turns::MAX_PARKED {
            let found = match &result {
                Ok(()) if self.strays.is_empty() && self.adrift.is_empty() && join.meet.is_none() =>
                    start.finish(self, join).map(Ok),
                // Swept retries discard the entire emitter on failure. Keep
                // the failing arm (IN_ARM) and its original work charge.
                Err(why @ (LayoutError::StackDepth(_) | LayoutError::JoinDivergence(_)))
                    if IN_ARM.get() == arm => Some(Err((why.clone(), work_done() - start.work))),
                _ => None,
            };
            if let Some(result) = found { saved.push(Entry { choices, used, result }); }
        }
        prior.merge(self);
        result
    }
}

#[test]
fn each_method_key_distinguishes_entry_stacks_and_read_counts() {
    // Arrange: take an actual request for a method from the dispatch.
    let (low, words) = super::tests::alike(3, 2);
    let analysis = Analysis::new(low);
    let opt = Options { shapes: false, ..Options::default() };
    analysis.emit(&words.places, &opt, 0).unwrap();
    let search = analysis.methods(&words.places, 0);
    search.emit(&opt).unwrap();
    let cache = &search.cache;
    let (region, key, slot) = {
        let table = cache.table.lock().unwrap();
        let region = *table.regions.keys().min().unwrap();
        let (key, slot) = &table.regions[&region][0];
        (region, key.clone(), slot.clone())
    };

    // Act
    let mut deeper = key.clone();
    deeper.start.stack.push(0);
    let mut more = key.clone();
    more.need[0].1 += 1;
    let mut shared = key.clone();
    shared.state.stubs.push(vec![0x5f, 0x5f, 0xfd]);
    let mut pending = key.clone();
    pending.state.steps += 1;

    // Assert
    assert!(Arc::ptr_eq(&slot, &cache.slot(region, key).unwrap()));
    assert!(!Arc::ptr_eq(&slot, &cache.slot(region, deeper).unwrap()));
    assert!(!Arc::ptr_eq(&slot, &cache.slot(region, more).unwrap()));
    assert!(!Arc::ptr_eq(&slot, &cache.slot(region, shared).unwrap()));
    assert!(!Arc::ptr_eq(&slot, &cache.slot(region, pending).unwrap()));
}

#[test]
fn each_method_same_key_panic_only_unwinds_the_original_worker() {
    // Arrange: two workers share the slot from a real method search.
    let (low, words) = super::tests::alike(3, 2);
    let analysis = Analysis::new(low);
    let opt = Options { shapes: false, ..Options::default() };
    analysis.emit(&words.places, &opt, 0).unwrap();
    let search = analysis.methods(&words.places, 0);
    search.emit(&opt).unwrap();
    let cache = &search.cache;
    let (region, key) = {
        let table = cache.table.lock().unwrap();
        let region = *table.regions.keys().min().unwrap();
        (region, table.regions[&region][0].0.clone())
    };
    let ready = std::sync::Barrier::new(2);

    // Act: the second worker can only lock after the first unwinds.
    std::thread::scope(|scope| {
        let owner = scope.spawn(|| {
            let slot = cache.slot(region, key.clone()).unwrap();
            let _guard = lock(&slot).unwrap();
            ready.wait();
            panic!("original layout failure");
        });
        let waiter = scope.spawn(|| {
            let slot = cache.slot(region, key.clone()).unwrap();
            ready.wait();
            let failed = matches!(lock(&slot), Err(LayoutError::Other(_)));
            failed
        });

        // Assert: the peer stops cleanly and the original payload survives.
        assert!(waiter.join().unwrap());
        assert_eq!(owner.join().unwrap_err().downcast_ref::<&str>(), Some(&"original layout failure"));
    });
    let _ = std::panic::catch_unwind(|| {
        let _guard = cache.table.lock().unwrap();
        panic!("failed table update");
    });
    assert!(cache.slot(region, key).is_none());
}

#[test]
fn each_method_only_ignores_schedule_choices_unobserved_by_the_arm() {
    let mut opt = Options::default();
    let plain = Choices::take(&mut opt);
    let changed = Choices { swap: plain.swap + 1, remat: !plain.remat, ..plain };
    let (_, shallow) = Uses::record(|| Uses::swap(plain.swap));
    let (_, deep) = Uses::record(|| Uses::swap(changed.swap));
    let (_, split) = Uses::record(Uses::remat);
    assert!(plain.matches(changed, shallow));
    assert!(!plain.matches(changed, deep));
    assert!(!plain.matches(changed, split));
}

#[test]
fn each_method_keeps_decisions_from_a_warm_beam() {
    // Arrange: two operations so the beam memoizes the stretch.
    let op = |a, b, id| Op {
        req: vec![a, b], imms: vec![], commutes: true, result: Some(id),
        tail: vec![1], gas: 3, wit: Some(id), places: vec![], more: vec![],
        traits: None, call: None,
    };
    let ops = [op(0, 1, 3), op(3, 2, 4)];
    let opt = Options { pressure: false, ..Options::default() };
    let run = || Uses::record(|| {
        let from = State { stack: vec![2, 0, 1], cost: 0, code: None, mem: vec![], top: 0, below: 0 };
        crate::codegen::beam::run_with(&ops, vec![from], &mut vec![1, 1, 1, 1, 1, 0], 5, &opt, false).unwrap();
    }).1;

    // Act
    let fresh = run();
    let warm = run();

    // Assert: even a cached beam saw the last-read and SWAP decisions.
    assert!(fresh.strict && warm.strict);
    assert!(fresh.swap > 0);
    assert_eq!(fresh.swap, warm.swap);
    assert_eq!(fresh.idle, warm.idle);
}
