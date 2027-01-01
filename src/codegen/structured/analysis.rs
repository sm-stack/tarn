//! Facts shared by the schedules of one ordered frame.
use super::*;
use std::sync::OnceLock;
use crate::{effort, graph::Parts};
use crate::codegen::{order_untried, repeats, slots, untried, worked};

/// Shared by all copies of one entry. The key is the ordinal of the Head
/// in the source graph. Both the lowered indices and PCs change by schedule.
#[derive(Clone, Default)]
pub struct HeatProfile {
    // Unset only until the first serial probe finishes. An empty map
    // records an unavailable sample and can never be replaced by a worker.
    samples: std::sync::Arc<OnceLock<BTreeMap<usize, u64>>>,
    file: std::path::PathBuf,
}

impl HeatProfile {
    pub fn ready(&self) -> bool { self.samples.get().is_some() }
    pub fn new(file: std::path::PathBuf) -> Self { Self { file, ..Default::default() } }

    pub(super) fn cases(&self) -> Vec<(u64, String, String)> {
        std::fs::File::open(&self.file).ok()
            .and_then(|file| serde_json::from_reader(file).ok()).unwrap_or_default()
    }

    fn measure(&self, built: &Structured, keys: &BTreeMap<usize, usize>) -> BTreeMap<usize, u64> {
        let mut sites = HashMap::new();
        for (&head, lp) in &built.heat.heads {
            if lp.trips.is_some() { continue; }
            let (Some(&key), Some(body)) = (keys.get(&head), lp.body) else { continue };
            sites.insert(lp.header, (key, false));
            sites.insert(body, (key, true));
        }
        if sites.is_empty() { return BTreeMap::new(); }
        let cases = self.cases();
        let code = built.linked();
        let mut counts = BTreeMap::<usize, [u128; 2]>::new();
        for (weight, value, data) in cases {
            if weight == 0 || !data.bytes().all(|b| b.is_ascii_hexdigit()) { continue; }
            let Ok(value) = value.parse::<U256>() else { continue };
            if value > U256::MAX >> 1 { continue; }
            let data = evmrun::from_hex(&data);
            let world = evmrun::World::new(&code).sending(value);
            if !world.affords(&data) { continue; }
            let (out, trace) = world.profile(&data);
            if out.error.is_some() || trace.starved { continue; }
            let mut previous = None;
            for (i, call) in trace.calls.iter().enumerate() {
                if call.depth != trace.calls[0].depth || call.code != evmrun::TARGET { continue; }
                let end = trace.calls.get(i+1).map_or(trace.steps.len(), |next| next.step);
                for &(pc, op, _) in &trace.steps[call.step..end] {
                    if let Some(&(key, body)) = sites.get(&pc) {
                        // Only a Next jumps back to the dedicated head.
                        // A foot test jumps to the body instead. Count both
                        // kinds of body visit, but only fresh entries.
                        if body || previous != Some(0x56) {
                            counts.entry(key).or_default()[usize::from(body)] += u128::from(weight);
                        }
                    }
                    previous = Some(op);
                }
            }
        }
        counts.into_iter().filter_map(|(key, [entries, turns])| {
            (entries != 0).then(|| (key, ((turns + entries / 2) / entries) as u64))
        }).collect()
    }
}

/// Keep the source and its projection together. Only the projection gets
/// cached regions. Turns, subfunctions and rewritten array graphs have their
/// own inputs even when they have the same number of operations.
pub struct Analysis {
    /// Execution charge per local array call, indexed like Places.updates.
    pub(super) local_costs: Vec<u32>,
    pub(super) low: Lowered,
    profile: Option<(HeatProfile, BTreeMap<usize, usize>)>,
    pub(super) tree: OnceLock<Result<Lowered, LayoutError>>,
    pub(super) regions: [OnceLock<Result<layout::Regions, LayoutError>>; 2],
    pub(super) jumps: narrow::Placements,
}

/// All dispatches and mixes of one search use the same ordered projection,
/// witness numbering and base. Nothing cached escapes this borrow.
pub struct MethodSearch<'a> {
    analysis: &'a Analysis,
    places: &'a Places,
    base: usize,
    pub(super) cache: arm_cache::Cache,
}

impl MethodSearch<'_> {
    pub fn low(&self) -> &Lowered { self.analysis.low() }

    pub fn uniform(&self, trials: &[Options]) -> Vec<Option<Structured>> {
        self.analysis.uniform_with(self.places, trials, self.base, Analysis::workers(), Some(&self.cache))
    }

    pub fn emit(&self, opt: &Options) -> Result<Structured, String> {
        self.analysis.emit_cached(self.places, opt, self.base, Some(&self.cache)).map_err(String::from)
    }

    pub fn counts(&self) -> (usize, usize) { self.cache.counts() }
}

impl Analysis {
    pub fn methods<'a>(&'a self, places: &'a Places, base: usize) -> MethodSearch<'a> {
        MethodSearch { analysis: self, places, base, cache: Default::default() }
    }

    /// The most layouts at once, in all processes of a build together
    /// (`slots`).
    pub fn workers() -> usize {
        std::env::var("TARN_JOBS").ok().and_then(|n| n.parse::<usize>().ok()).filter(|&n| n > 0)
            .unwrap_or_else(slots::default_workers).min(8)
    }

    pub fn new(low: Lowered) -> Self {
        Self { low, local_costs: Vec::new(), profile: None, tree: OnceLock::new(), regions: Default::default(), jumps: Default::default() }
    }

    pub fn with_profile(mut self, profile: &HeatProfile, source: &crate::graph::FGraph, copy: &crate::words::Shared) -> Self {
        use crate::graph::{Effect::Head, FNode};
        let heads = source.nodes.iter().enumerate().filter(|(_, op)| matches!(op, FNode::Effect(Head, ..)));
        let mut keys = BTreeMap::new();
        for (key, (id, _)) in heads.enumerate() {
            let Some(&origin) = copy.to.get(id) else { continue };
            let origin = copy.same.get(origin as usize).copied().unwrap_or(origin);
            if let Some(head) = self.low.origin.iter().position(|&v| v == origin) {
                keys.insert(head, key);
            }
        }
        self.profile = Some((profile.clone(), keys));
        self
    }

    /// Factoring removes operations before a loop. Carry the source ordinals
    /// through the surviving graph nodes and reuse the original measurements.
    pub(super) fn relowered(&self, low: Lowered) -> Self {
        let mut next = Self::new(low);
        next.local_costs.clone_from(&self.local_costs);
        if let Some((profile, keys)) = &self.profile {
            let heads = keys.iter().filter_map(|(&head, &key)| {
                let &node = self.low.origin.get(head)?;
                if node == u32::MAX { return None; }
                let id = next.low.at(node)? as usize;
                (next.low.origin[id] == node).then_some((id, key))
            }).collect();
            next.profile = Some((profile.clone(), heads));
        }
        next
    }

    pub(super) fn measured(&self, head: usize) -> Option<u64> {
        let (profile, keys) = self.profile.as_ref()?;
        profile.samples.get()?.get(keys.get(&head)?).copied()
    }

    pub fn low(&self) -> &Lowered { &self.low }

    pub fn emit(&self, places: &Places, opt: &Options, base: usize) -> Result<Structured, String> {
        self.emit_cached(places, opt, base, None).map_err(String::from)
    }

    pub(super) fn emit_cached(&self, places: &Places, opt: &Options, base: usize, cache: Option<&arm_cache::Cache>) -> Result<Structured, LayoutError> {
        let cache = cache.filter(|_| self.ready() && opt.limit == u64::MAX);
        let mut result = emit_frame(Frame { cache, ..Frame::from(self) }, places, opt, base);
        if let Some((profile, keys)) = self.profile.as_ref().filter(|(p, _)| !p.ready()) {
            // Only the serial probe may publish heat. A failed, relocated
            // or scratch-dependent frame cannot be executed as the entry.
            if let Some(built) = result.as_mut().ok().filter(|b| base == 0 && b.under.is_empty() && !b.heat.heads.is_empty()) {
                profile.samples.get_or_init(|| profile.measure(built, keys));
                for (&head, lp) in &mut built.heat.heads {
                    lp.trips = lp.trips.or_else(|| self.measured(head));
                }
                built.price_turns();
            } else {
                profile.samples.get_or_init(BTreeMap::new);
            }
        }
        result
    }

    /// Only uniform schedules are independent. The caller compares them,
    /// constructs mixes and reports decisions in the original form order.
    pub fn uniform(&self, places: &Places, trials: &[Options], base: usize) -> Vec<Option<Structured>> {
        self.uniform_with(places, trials, base, Self::workers(), None)
    }

    // Project frames and relocations belong to each emission. The ordered
    // tree must have interned its parts before workers take their snapshots.
    // Keep budgets on the caller and sample loop heat in form order.
    fn ready(&self) -> bool {
        !effort::limited() && self.tree.get().is_some() && self.profile.as_ref().is_none_or(|(p, _)| p.ready())
    }

    pub(super) fn uniform_jobs(&self, workers: usize) -> usize {
        if self.ready() { workers } else { 1 }
    }

    pub(super) fn uniform_with(&self, places: &Places, trials: &[Options], base: usize, workers: usize, cache: Option<&arm_cache::Cache>) -> Vec<Option<Structured>> {
        self.ordered_trials(trials, workers, |opt| worked(|| self.emit_cached(places, opt, base, cache)).0.ok())
    }

    /// Only return finished layouts or diagnostics. Thread-local Parts
    /// indices cannot escape with a trial's intermediate graph.
    pub(super) fn ordered_trials<T: Sync, R: Send>(
        &self, trials: &[T], workers: usize, emit: impl Fn(&T) -> R + Sync,
    ) -> Vec<R> {
        let jobs = self.uniform_jobs(workers).min(trials.len());
        if jobs < 2 { return trials.iter().map(emit).collect(); }

        let parts = Parts::since(0);
        let count = repeats::counting();
        let kept = repeats::Kept::snapshot();
        // Schedule from the end, where the wider forms usually occur.
        // Results and interning still follow the caller's preference order.
        let left = slots::Trials::new(trials.len());
        let mut additions = Vec::with_capacity(jobs);
        let mut results = std::thread::scope(|scope| {
            let left = &left;
            // Starting a thread or taking its results can fail as well.
            let _alarm = left.alarm();
            let run = |lane| {
                let _alarm = left.alarm();
                Parts::intern(&parts);
                repeats::Kept::inherit(&kept);
                if count { repeats::start_counting(); }
                let mut next = parts.len();
                let mut results = Vec::new();
                while let Some((index, _slot)) = left.next(lane) {
                    let built = emit(&trials[index]);
                    let added = Parts::since(next);
                    next += added.len();
                    results.push((index, built, added));
                }
                (results, effort::done(), order_untried(), repeats::take_counts(), repeats::Kept::additions())
            };
            let handles: Vec<_> = (0..jobs).map(|lane| {
                std::thread::Builder::new().stack_size(8 << 20).spawn_scoped(scope, move || run(lane)).unwrap()
            }).collect();
            let mut all = Vec::with_capacity(trials.len());
            for handle in handles {
                let (batch, done, retry, counts, added) = handle.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic));
                additions.push(added);
                effort::layouts(done.layouts);
                effort::sums(done.sums);
                if retry { untried(); }
                if let Some(counts) = counts { counts.merge(); }
                all.extend(batch);
            }
            all
        });
        repeats::Kept::restore(kept, additions);
        results.sort_unstable_by_key(|r| r.0);
        // Structured holds bytes and witness records, no local Parts IDs.
        results.into_iter().map(|(_, built, added)| {
            Parts::intern(&added);
            built
        }).collect()
    }
}

#[derive(Clone, Copy)]
pub(super) struct Frame<'a> {
    pub low: &'a Lowered,
    pub analysis: Option<&'a Analysis>,
    pub cache: Option<&'a arm_cache::Cache>,
    // Array projections can reuse loop samples, but have their own
    // scratch placement and cannot reuse the cached ordered tree.
    pub heat: Option<&'a Analysis>,
}

impl<'a> From<&'a Analysis> for Frame<'a> {
    fn from(a: &'a Analysis) -> Self { Self { low: &a.low, analysis: Some(a), heat: Some(a), cache: None } }
}

impl<'a> From<&'a Lowered> for Frame<'a> {
    fn from(low: &'a Lowered) -> Self { Self { low, analysis: None, heat: None, cache: None } }
}

impl Drop for Analysis {
    fn drop(&mut self) {
        crate::codegen::stack::finish_frame();
    }
}
