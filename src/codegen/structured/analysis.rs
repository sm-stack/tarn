//! Facts shared by the schedules of one ordered frame.
use super::*;
use std::sync::OnceLock;
use crate::{effort, graph::Parts};
use crate::codegen::{order_untried, repeats, slots, untried, worked};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

/// Keep the source and its projection together. Only the projection gets
/// cached regions. Turns, subfunctions and rewritten array graphs have their
/// own inputs even when they have the same number of operations.
pub struct Analysis {
    pub(super) low: Lowered,
    pub(super) tree: OnceLock<Result<Lowered, LayoutError>>,
    pub(super) regions: [OnceLock<Result<layout::Regions, LayoutError>>; 2],
    pub(super) jumps: narrow::Placements,
}

impl Analysis {
    /// The most layouts at once, in all processes of a build together
    /// (`slots`).
    pub fn workers() -> usize {
        ["TARN_JOBS", "RAYON_NUM_THREADS"].into_iter()
            .find_map(|name| std::env::var(name).ok()?.parse::<usize>().ok().filter(|&n| n > 0))
            .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get().min(4))).min(8)
    }

    pub fn new(low: Lowered) -> Self {
        Self { low, tree: OnceLock::new(), regions: Default::default(), jumps: Default::default() }
    }

    pub fn low(&self) -> &Lowered { &self.low }

    pub fn emit(&self, places: &Places, opt: &Options, base: usize) -> Result<Structured, String> {
        emit_frame(Frame { low: &self.low, analysis: Some(self) }, places, opt, base)
    }

    /// Only uniform schedules are independent. The caller compares them,
    /// constructs mixes and reports decisions in the original form order.
    pub fn uniform(&self, places: &Places, trials: &[Options], base: usize) -> Vec<Option<Structured>> {
        let jobs = Self::workers().min(trials.len());
        let emit = |opt| worked(|| self.emit(places, opt, base)).0.ok();
        // Keep a process-wide budget on its original thread. The ordered
        // tree must already have interned its parts before taking a snapshot.
        if jobs < 2 || effort::limited() || self.tree.get().is_none() || trials.iter().any(|o| o.project) {
            return trials.iter().map(emit).collect();
        }

        let parts = Parts::since(0);
        let count = repeats::counting();
        let kept = repeats::Kept::snapshot();
        // The widest forms are the last of the trials and take the longest, so
        // they go first and no worker is left alone with one.
        let begun = AtomicUsize::new(0);
        let mut additions = Vec::with_capacity(jobs);
        let mut results = std::thread::scope(|scope| {
            let begun = &begun;
            let run = |lane| {
                Parts::intern(&parts);
                repeats::Kept::inherit(&kept);
                if count { repeats::start_counting(); }
                let mut next = parts.len();
                let mut results = Vec::new();
                // The first worker has the slot of the process.
                while let Some(_slot) = if lane == 0 { Some(None) } else { slots::wait(|| begun.load(Relaxed) >= trials.len()) } {
                    let Some(index) = trials.len().checked_sub(1 + begun.fetch_add(1, Relaxed)) else { break };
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
                let (batch, done, retry, counts, added) = handle.join().unwrap();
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
}

impl<'a> From<&'a Lowered> for Frame<'a> {
    fn from(low: &'a Lowered) -> Self { Self { low, analysis: None } }
}
