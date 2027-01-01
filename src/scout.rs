//! Whether the code of an ordered frame is far over the limit of a deployed
//! code, from a few layouts of each copy and not from the full search.
//!
//! Check the first layout, then a few schedules for size when needed.
//! Keep the full search if any probe is close to fitting or none succeeds.
//! The only outputs of an early split are size estimates for the router.

use super::{codegen, fit_limit, for_split, given_graph, loop_algebra, Copies, Kernel, Phase};
use tarn::codegen::{Objective, Structured, Unshared};
use tarn::graph::Parts;

struct Cutoffs {
    shared: usize,
    unified: usize,
}

impl Cutoffs {
    /// Gas builds can share identical copies to fit. Unifying differently
    /// scheduled copies to rescue a layout that still doesn't fit is a last
    /// resort for size. Allow 10% for that probe (the scout has overestimated
    /// by up to 9%). Explicit size builds keep the full 25% on both probes.
    fn of(opt: &codegen::Options) -> Self {
        let limit = fit_limit(&codegen::Options { fit: opt.scout, ..*opt });
        let shared = limit.saturating_add(limit / 4);
        let unified = if opt.small || opt.fit == 0 { shared } else { limit.saturating_add(limit / 10) };
        Self { shared, unified }
    }

    /// The split report pairs its size with the ordinary sharing cutoff.
    fn over(&self, shared: usize, unified: usize) -> Option<usize> {
        if shared <= self.shared || unified <= self.unified { return None; }
        Some(if self.unified == self.shared { unified } else { shared })
    }
}

/// What the layouts say of a code.
#[derive(Debug, PartialEq, Eq)]
enum Said {
    /// One of them is within the cutoff.
    Within,
    /// None is. The fewest bytes of any: after sharing, which says that
    /// it is too large, and with nothing shared, which says what has to leave
    /// it: a router that shares code to fit has every method pay for that. The
    /// text has the bytes of each method in that second layout.
    Over { least: usize, alone: usize, methods: String },
    /// There is none.
    Nothing,
}

/// A graph that is searched for a build that may be split, and where the build
/// goes.
pub struct Scout {
    path: String,
    outdir: String,
    name: String,
    share: Copies,
    checked: std::sync::OnceLock<()>,
}

impl Scout {
    /// What a build before said of its code is out of date.
    pub fn new(path: &str, outdir: &str, name: &str, share: Copies) -> Self {
        super::remove(&format!("{outdir}/{name}.scout"));
        Scout { path: path.into(), outdir: outdir.into(), name: name.into(), share, checked: std::sync::OnceLock::new() }
    }

    /// After the first layout of the full search, which has `first` bytes if it
    /// has any. If the code is too large the process ends here with `write`, and
    /// else the search goes on as if nothing had been asked.
    pub fn after(&self, kernel: &Kernel, first: Option<usize>, opt: &codegen::Options) {
        // The fast loop-helper trial and the full search share this kernel.
        if self.checked.set(()).is_err() || first.is_some_and(|bytes| bytes <= Cutoffs::of(opt).shared) { return; }
        let said = Parts::apart(|| run(kernel, &self.path, None, opt, self.share))
            .unwrap_or_else(|why| super::refuse(format!("cannot start a thread: {why}")));
        if self.write(&said, opt) { tarn::store::flush(); std::process::exit(0); }
    }

    /// `<name>.scout` of a code that is too large, for TxExport.lean and
    /// TxSplit.lean: the fewest bytes after sharing, the cutoff that
    /// they are over, and the fewest with nothing shared. `<name>.price` then has
    /// its methods, as after a full search. Of any other code there is no such
    /// file, and this is false.
    fn write(&self, said: &Said, opt: &codegen::Options) -> bool {
        let Said::Over { least, alone, methods } = said else { return false };
        let file = |ext: &str| format!("{}/{}.{ext}", self.outdir, self.name);
        super::write(file("scout"), format!("{least} {} {alone}\n", Cutoffs::of(opt).shared));
        super::write(file("price"), methods);
        true
    }
}

/// The same of a frame whose methods enter the region at `region`, and nothing
/// else: the search without the region goes first and ends in `Scout::after`.
pub fn region(path: &str, region: &str, outdir: &str, name: &str, opt: &codegen::Options, share: Copies) {
    super::make_dir(outdir);
    let scout = Scout::new(path, outdir, name, share);
    scout.write(&entered(path, region, opt, share), opt);
}

fn entered(path: &str, region: &str, opt: &codegen::Options, share: Copies) -> Said {
    let Ok(kernel) = Kernel::try_of(given_graph(path), share) else { return Said::Nothing };
    run(&kernel, path, Some(region), opt, share)
}

/// TxExport strips --scout before comparing regions. A recovery export
/// must also bypass this independent probe in the child optimizer.
pub const FULL_SEARCH: &str = "TARN_FULL_SEARCH";
pub const SKIPPED_REGION: &str = "  [region] not kept: scout ";

/// An oversized incumbent only warrants a probe. The region may bring it
/// within reach. Keep the full search on an inconclusive probe and isolate
/// its caches so even work-based scheduling decisions stay unchanged.
pub fn far_region(path: &str, region: &str, bytes: usize, opt: &codegen::Options, share: Copies) -> bool {
    let opt = &codegen::Options { scout: opt.fit, ..*opt };
    if opt.fit == 0 || bytes <= Cutoffs::of(opt).shared || std::env::var(FULL_SEARCH).as_deref() == Ok("1") { return false; }
    let said = Parts::apart(|| entered(path, region, opt, share))
        .unwrap_or_else(|why| super::refuse(format!("cannot start a thread: {why}")));
    let Said::Over { least, .. } = said else { return false };
    println!("{SKIPPED_REGION}{least} B over {} B", Cutoffs::of(opt).shared);
    true
}

/// The layouts of a copy, the one that is small most often first: where a code
/// fits, the first of all is the only one that is made.
fn ways(opt: &codegen::Options) -> [(&'static str, codegen::Options); 4] {
    [
        ("the fewest words at a time", codegen::Options { pressure: true, remat: true, pin_wide: false, shapes: false, ..*opt }),
        ("form 6 of each method", codegen::Options { pressure: true, bare: true, shapes: false, arm_forms: [6; codegen::ARMS], ..*opt }),
        ("as given", *opt),
        ("constants below the forks", codegen::Options { pressure: true, sink: true, trim: true, shapes: false, arm_forms: [codegen::EITHER + codegen::IDLE; codegen::ARMS], ..*opt }),
    ]
}

/// Have `take` look at the layouts of `kernel`, for size, until it has seen
/// enough: then this is false. Copies with sums at once are left out, since
/// they take some bytes in a hundred thousand less.
fn layouts(kernel: &Kernel, words: &str, opt: &codegen::Options, take: &mut impl FnMut(&str, Structured) -> bool) -> bool {
    let opt = &codegen::Options { deployment_byte_gas: Some(opt.byte_gas), byte_gas: opt.byte_gas.min(codegen::OSAKA_BYTE), small: true, max_regress: 0, ..*opt };
    for copy in kernel.copies.iter().filter(|copy| !copy.at_once) {
        let low = kernel.lowered(&copy.shared, false);
        let Ok(places) = kernel.words(&copy.shared, &low).map(|words| words.places) else { continue };
        let analysis = codegen::Analysis::new(low);
        for (way, opt) in ways(opt) {
            // One with buffers that start higher is of another graph.
            let Some(built) = analysis.emit(&places, &opt, 0).ok().filter(|built| built.under.is_empty()) else { continue };
            if !take(&format!("{words}{}, {way}", copy.how), built) { return false; }
        }
    }
    true
}

/// The same with the words as the source has them, of which `kernel` is, and
/// then with the rewritten ones, as in the full search.
fn both(kernel: &Kernel, path: &str, opt: &codegen::Options, share: Copies, mut take: impl FnMut(&str, Structured) -> bool) {
    if !layouts(kernel, "", opt, &mut take) || !share.simplify || !tarn::simplify::eligible(&kernel.source) { return; }
    let mut other = given_graph(path);
    let algebra = loop_algebra(&other, share.algebra);
    if tarn::simplify::rewrite_inner(&mut other, false, false, algebra).is_empty() { return; }
    if let Ok(other) = Kernel::try_of(other, share) { layouts(&other, "simplified, ", opt, &mut take); }
}

/// None where a layout has a form that no region may have, since another one may
/// do. Code that does not read back is a bug, here as in a build.
fn regional<T>(done: Result<T, Unshared>) -> Result<Option<T>, Unshared> {
    match done {
        Ok(done) => Ok(Some(done)),
        Err(Unshared::Region(_)) => Ok(None),
        Err(why) => Err(why),
    }
}

/// What the layouts say of the frame `kernel`, whose graph is at `path`, with
/// the region at `region` if its methods enter one.
fn run(kernel: &Kernel, path: &str, region: Option<&str>, opt: &codegen::Options, share: Copies) -> Said {
    let phase = Phase::start("scout");
    let telling = phase.is_some();
    let cutoffs = Cutoffs::of(opt);
    let opt = codegen::Options { fit: cutoffs.shared.saturating_add(opt.image), ..*opt };
    let mut callee: Option<(Structured, codegen::Callee)> = None;
    if let Some(region) = region {
        let Ok(kernel) = Kernel::try_of(given_graph(region), share) else { return Said::Nothing };
        let args = kernel.source.graph.nodes.iter().filter(|n| matches!(n, tarn::graph::FNode::Effect(tarn::graph::Effect::Param(_), ..))).count();
        both(&kernel, region, &opt, share, |_, built| {
            let smaller = callee.as_ref().is_none_or(|(old, _)| built.code.len() < old.code.len());
            let entry = regional(built.callee(args)).unwrap_or_else(|why| super::unshared(why));
            if let (true, Some(entry)) = (smaller, entry) { callee = Some((built, entry)); }
            true
        });
        if callee.is_none() { return Said::Nothing; }
    }
    let opt = codegen::Options { region: callee.as_ref().map(|(_, entry)| *entry), ..opt };
    let mut said = Said::Nothing;
    let objective = Objective::gas(&opt);
    both(kernel, path, &opt, share, |what, built| {
        let before = built.linked().len();
        let sizes = built.scout_sizes(&objective, cutoffs.shared, opt.unify, callee.as_ref().map(|(code, entry)| (code, *entry)));
        let Some((alike, unified)) = regional(sizes).unwrap_or_else(|why| super::unshared(why)) else { return true };
        if telling { println!("  [scout] {what}: {before} B, {alike} B shared, {unified} B with unification"); }
        let Some(least) = cutoffs.over(alike, unified) else {
            said = Said::Within;
            return false;
        };
        let methods = for_split(false, &built.methods);
        said = match std::mem::replace(&mut said, Said::Nothing) {
            Said::Over { least: old, alone, methods } if alone <= before => Said::Over { least: old.min(least), alone, methods },
            Said::Over { least: old, .. } => Said::Over { least: old.min(least), alone: before, methods },
            _ => Said::Over { least, alone: before, methods },
        };
        true
    });
    said
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gas_scout_checks_ordinary_and_last_resort_sizes_separately() {
        let opt = codegen::Options { fit: 24_576, scout: 24_576, image: 224, ..Default::default() };
        let gas = Cutoffs::of(&opt);
        assert_eq!(gas.over(35_981, 29_033), Some(35_981));
        assert_eq!(gas.over(35_365, 28_415), Some(35_365));
        assert_eq!(gas.over(30_440, 30_440), None);
        assert_eq!(gas.over(35_981, 26_787), None);
        assert_eq!(gas.over(30_441, 26_788), Some(30_441));
        assert_eq!(gas.over(35_981, 24_352), None);
        let size = Cutoffs::of(&codegen::Options { small: true, ..opt });
        assert_eq!(size.over(35_981, 30_440), None);
        assert_eq!(size.over(35_981, 30_441), Some(30_441));
    }

    #[test]
    fn a_region_that_does_not_read_back_is_no_region_that_is_left_out() {
        // Arrange: a region with one argument, which it writes.
        let tmp = tempfile::tempdir().unwrap();
        let path = tmp.path().join("entry.graph");
        std::fs::write(&path, "effect Param(0) -\nW 4\nU 0\neffect SStore 0 1 2\neffect Back 3\nO 4\n").unwrap();
        let share = super::super::sharing(&[]);
        let kernel = Kernel::try_of(given_graph(path.to_str().unwrap()), share).unwrap();
        let mut made = None;
        layouts(&kernel, "", &codegen::Options::default(), &mut |_, built| { made = Some(built); false });
        let built = made.unwrap();
        let [mut dear, mut broken] = [built.clone(), built.clone()];
        dear.gas = u64::MAX;
        broken.code = vec![0x01];

        // Act
        let [built, dear, broken] = [built, dear, broken].map(|code| regional(code.callee(1)).map(|callee| callee.is_some()));

        // Assert
        assert!(matches!(built, Ok(true)), "{built:?}");
        assert!(matches!(dear, Ok(false)), "{dear:?}");
        assert!(matches!(broken, Err(Unshared::Broken(_))), "{broken:?}");
    }
}
