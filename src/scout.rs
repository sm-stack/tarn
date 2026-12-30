//! Whether the code of an ordered frame is far over the limit of a deployed
//! code, from a few layouts of each copy and not from the full search.
//!
//! A build that has to be a router and facets looked for the smallest code
//! first, which takes longest of all, and then took none of it. These layouts
//! come close to what that search finds, and only a code that is over the limit
//! by `MARGIN` with everything shared is called too large. Any other one, and
//! one that is not laid out here, is for the full search to decide. That has made
//! its first layout by then, and where that is small enough none of these is made.
//! Nothing here writes a code.

use super::{codegen, fit_limit, for_split, given_graph, share_code, Copies, Kernel, Phase};
use tarn::codegen::{Fitted, Structured, Unshared};
use tarn::graph::Parts;

/// A code is split without the full search past so many hundredths of what it
/// may have. The scout has found up to 9 more for each hundred of the full search.
const MARGIN: usize = 125;

/// The bytes past which a code is split, for a limit of `opt.scout` that the
/// image is a part of.
fn cutoff(opt: &codegen::Options) -> usize {
    fit_limit(&codegen::Options { fit: opt.scout, ..*opt }) * MARGIN / 100
}

/// What the layouts say of a code.
#[derive(Debug, PartialEq, Eq)]
enum Said {
    /// One of them is within the cutoff.
    Within,
    /// None is. The fewest bytes of any: with everything shared, which says that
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
}

impl Scout {
    /// What a build before said of its code is out of date.
    pub fn new(path: &str, outdir: &str, name: &str, share: Copies) -> Self {
        super::remove(&format!("{outdir}/{name}.scout"));
        Scout { path: path.into(), outdir: outdir.into(), name: name.into(), share }
    }

    /// After the first layout of the full search, which has `first` bytes if it
    /// has any. If the code is too large the process ends here with `write`, and
    /// else the search goes on as if nothing had been asked.
    pub fn after(&self, kernel: &Kernel, first: Option<usize>, opt: &codegen::Options) {
        if first.is_some_and(|bytes| bytes <= cutoff(opt)) { return; }
        let said = Parts::apart(|| run(kernel, &self.path, None, opt, self.share))
            .unwrap_or_else(|why| super::refuse(format!("cannot start a thread: {why}")));
        if self.write(&said, opt) { std::process::exit(0); }
    }

    /// `<name>.scout` of a code that is too large, for TxExport.lean and
    /// TxSplit.lean: the fewest bytes with everything shared, the cutoff that
    /// they are over, and the fewest with nothing shared. `<name>.price` then has
    /// its methods, as after a full search. Of any other code there is no such
    /// file, and this is false.
    fn write(&self, said: &Said, opt: &codegen::Options) -> bool {
        let Said::Over { least, alone, methods } = said else { return false };
        let file = |ext: &str| format!("{}/{}.{ext}", self.outdir, self.name);
        super::write(file("scout"), format!("{least} {} {alone}\n", cutoff(opt)));
        super::write(file("price"), methods);
        true
    }
}

/// The same of a frame whose methods enter the region at `region`, and nothing
/// else: the search without the region goes first and ends in `Scout::after`.
pub fn region(path: &str, region: &str, outdir: &str, name: &str, opt: &codegen::Options, share: Copies) {
    super::make_dir(outdir);
    let scout = Scout::new(path, outdir, name, share);
    let Ok(kernel) = Kernel::try_of(given_graph(path), share) else { return };
    scout.write(&run(&kernel, path, Some(region), opt, share), opt);
}

/// The layouts of a copy, the one that is small most often first: where a code
/// fits, the first of all is the only one that is made.
fn ways(opt: &codegen::Options) -> [(&'static str, codegen::Options); 4] {
    [
        ("the fewest words at a time", codegen::Options { pressure: true, remat: true, shapes: false, ..*opt }),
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
    if tarn::simplify::rewrite_inner(&mut other, false, false, share.algebra).is_empty() { return; }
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
    let most = cutoff(opt);
    // `share_code` takes the image off.
    let opt = codegen::Options { fit: most + opt.image, ..*opt };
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
    both(kernel, path, &opt, share, |what, mut built| {
        let before = built.linked().len();
        let methods = for_split(false, &built.methods);
        let done = share_code(&mut built, &codegen::Options { small: true, ..opt }, callee.as_ref().map(|(code, entry)| (code, *entry)));
        let least = match regional(done).unwrap_or_else(|why| super::unshared(why)) {
            Some(Fitted::TooLarge(least)) => least.bytes,
            None => return true,
            Some(_) => {
                if telling { println!("  [scout] {what}: {before} B before any is shared, within {most} B with it"); }
                said = Said::Within;
                return false;
            }
        };
        if telling { println!("  [scout] {what}: {before} B, {least} B at the least"); }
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
