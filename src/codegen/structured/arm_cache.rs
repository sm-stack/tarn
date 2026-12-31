//! Reuse an ordered method before linking. The dispatch and the final
//! narrowing pass still see every byte, jump, witness and cost in order.
use super::*;
use std::sync::{Arc, Mutex};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

type Slot = Arc<Mutex<Option<Result<Block, (LayoutError, u64)>>>>;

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
        let mut table = self.table.lock().unwrap();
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
    labels: usize,
    ways: usize,
    spine: (Vec<usize>, usize),
    state: Context,
}

// Non-append-only state read or written by an ordered terminal side.
// Labels are symbolic until the entire frame has been assembled.
#[derive(PartialEq, Eq)]
#[cfg_attr(test, derive(Clone))]
struct Context {
    here: usize,
    settles: bool,
    steps: usize,
    wit: Vec<u32>,
    mem_top: u16,
    inner_end: usize,
    least: BTreeMap<usize, usize>,
    crossed: BTreeSet<usize>,
    heads: HashMap<usize, turns::Turn>,
    exits: HashMap<usize, turns::Exit>,
    bodies: Vec<(usize, Option<usize>)>,
    asked: HashMap<usize, usize>,
    sunk: BTreeSet<usize>,
    failure: Option<usize>,
    stubs: Vec<(Vec<u8>, usize)>,
    reverts: Vec<(Vec<u8>, usize)>,
}

impl Context {
    fn capture(e: &Emitter<'_>) -> Self {
        Self {
            here: e.here, settles: e.settles, steps: e.steps, wit: e.wit.clone(),
            mem_top: e.mem_top, inner_end: e.inner_end,
            least: e.least.clone(), crossed: e.crossed.clone(),
            heads: e.heads.clone(), exits: e.exits.clone(),
            bodies: e.heat.heads.iter().map(|(&h, lp)| (h, lp.body)).collect(),
            asked: e.asked.clone(), sunk: e.sunk.keys().copied().collect(),
            failure: e.failure, stubs: e.stubs.clone(), reverts: e.reverts.clone(),
        }
    }

    fn restore(&self, e: &mut Emitter<'_>) {
        e.here = self.here;
        e.settles = self.settles;
        e.steps = self.steps;
        e.wit.clone_from(&self.wit);
        e.mem_top = self.mem_top;
        e.inner_end = self.inner_end;
        e.least.clone_from(&self.least);
        e.crossed.clone_from(&self.crossed);
        e.heads.clone_from(&self.heads);
        e.exits.clone_from(&self.exits);
        for &(h, body) in &self.bodies { e.heat.heads.get_mut(&h).unwrap().body = body; }
        e.asked.clone_from(&self.asked);
        e.sunk.retain(|k, _| self.sunk.contains(k));
        e.failure = self.failure;
        e.stubs.clone_from(&self.stubs);
        e.reverts.clone_from(&self.reverts);
    }
}

struct Start {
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

struct Block {
    code: Vec<u8>,
    labels: Vec<Destination>,
    placed: Vec<(usize, usize)>,
    fixups: Vec<(usize, usize)>,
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
    state: Context,
    work: u64,
}

impl Start {
    fn at(e: &Emitter<'_>, join: &Join) -> Self {
        Self {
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
                let &(_, label) = e.reverts.iter().find(|&&(_, l)| l < self.labels && e.labels[l] == pc)?;
                Destination::Shared(label)
            })
        }).collect::<Option<_>>()?;
        Some(Block {
            code: e.code[self.pc..].to_vec(), labels,
            placed: e.placed[self.placed..].iter().map(|&(l, pc)| (l, pc - self.pc)).collect(),
            fixups: e.fixups[self.fixups..].iter().map(|&(pc, l)| (pc - self.pc, l)).collect(),
            calls: e.calls[self.calls..].iter().map(|&(pc, f)| (pc - self.pc, f)).collect(),
            relocs: e.relocs[self.relocs..].iter().map(|r| RelocSite { at: r.at - self.pc, ..*r }).collect(),
            marks: e.marks[self.marks..].iter().map(|(pc, m)| (pc - self.pc, m.clone())).collect(),
            plan: e.plan[self.plan..].to_vec(), trace: e.trace.last()?.clone(),
            paths: e.paths[self.paths..].to_vec(), costs: join.costs[self.costs..].to_vec(),
            turns: e.whole.turns[self.turns..].to_vec(), reverts: e.whole.reverts[self.reverts..].to_vec(),
            latches: e.heat.latches[self.latches..].to_vec(),
            state: Context::capture(e), work: work_done() - self.work,
        })
    }
}

impl Block {
    fn append(&self, e: &mut Emitter<'_>, join: &mut Join) {
        let from = e.code.len();
        e.code.extend_from_slice(&self.code);
        for dest in &self.labels {
            e.labels.push(match *dest {
                Destination::Local(pc) => e.base + from + pc,
                Destination::Shared(l) => e.labels[l],
                Destination::Pending => usize::MAX,
            });
        }
        e.placed.extend(self.placed.iter().map(|&(l, pc)| (l, from + pc)));
        e.fixups.extend(self.fixups.iter().map(|&(pc, l)| (from + pc, l)));
        e.calls.extend(self.calls.iter().map(|&(pc, f)| (from + pc, f)));
        e.relocs.extend(self.relocs.iter().map(|r| r.moved(from)));
        e.marks.extend(self.marks.iter().map(|(pc, m)| (from + pc, m.clone())));
        e.plan.extend_from_slice(&self.plan);
        e.trace.last_mut().unwrap().extend_from_slice(&self.trace);
        e.paths.extend_from_slice(&self.paths);
        join.costs.extend_from_slice(&self.costs);
        e.whole.turns.extend_from_slice(&self.turns);
        e.whole.reverts.extend_from_slice(&self.reverts);
        e.heat.latches.extend_from_slice(&self.latches);
        self.state.restore(e);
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
        let key = Key {
            frame: Options { pressure: false, ..options(*original) },
            schedule: options(*self.opt), sweeps: self.sweeps, selector: self.heat.active,
            start: at.clone(), values: need.len(), falls, labels: self.labels.len(),
            need: need.iter().copied().enumerate().filter(|&(_, n)| n != 0).collect(),
            ways: join.costs.len(), spine: self.spine.clone(), state: Context::capture(self),
        };
        let Some(slot) = cache.slot(region, key) else {
            return self.side(region, at, need, vec![], vec![], join, falls);
        };
        // Lock just this key through its first layout. Disable lookup in
        // nested forks so no worker can wait on a second slot.
        let mut saved = slot.lock().unwrap();
        if let Some(result) = saved.as_ref() {
            cache.hits.fetch_add(1, Relaxed);
            return match result {
                Ok(block) => { block.append(self, join); Ok(()) }
                Err((why, work)) => {
                    WORK.set(work_done() + work);
                    Err(why.clone())
                }
            };
        }
        cache.misses.fetch_add(1, Relaxed);
        let start = Start::at(self, join);
        let spine = self.spine.clone();
        self.arm_cache = None;
        let result = self.side(region, at, need, vec![], vec![], join, falls);
        self.arm_cache = Some((cache, original));
        if self.spine == spine {
            *saved = match &result {
                Ok(()) if self.strays.is_empty() && self.adrift.is_empty() && join.meet.is_none() =>
                    start.finish(self, join).map(Ok),
                // Swept retries discard the entire emitter on failure. Keep
                // the failing arm (IN_ARM) and its original work charge.
                Err(why @ (LayoutError::StackDepth(_) | LayoutError::JoinDivergence(_)))
                    if IN_ARM.get() == arm => Some(Err((why.clone(), work_done() - start.work))),
                _ => None,
            };
        }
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

    // Assert
    assert!(Arc::ptr_eq(&slot, &cache.slot(region, key).unwrap()));
    assert!(!Arc::ptr_eq(&slot, &cache.slot(region, deeper).unwrap()));
    assert!(!Arc::ptr_eq(&slot, &cache.slot(region, more).unwrap()));
}
