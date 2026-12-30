//! Which layout of a search a build takes: the cheapest, or where the proof
//! is checked the cheapest that has one. A layout is made in a directory of
//! its own, and only one that is taken goes to `out/`. Nothing here prices a
//! layout or proves one.
use super::sets::Held;
use super::*;
use std::collections::{BTreeSet, VecDeque};

/// One layout that a build may end with.
pub(super) enum Layout {
    Whole(Candidate),
    Split(SplitCandidate),
}

impl Layout {
    /// What the build says of its price, and the bytes of all its runtimes.
    fn cost(&self) -> (u128, usize) {
        match self {
            Self::Whole(c) => (if c.price > 0 { c.price } else { c.gas.into() }, c.code.len()),
            Self::Split(c) => (c.partition.price, c.partition.bundle.bytes()),
        }
    }

    pub fn plan(&self) -> &ExportPlan {
        match self {
            Self::Whole(c) => &c.plan,
            Self::Split(c) => &c.plan,
        }
    }

    /// Where its trial left it.
    fn trial(&self) -> Option<&Path> {
        match self {
            Self::Whole(c) => c.path.parent(),
            Self::Split(c) => c.path.parent(),
        }
    }
}

/// The layouts of a search, the cheapest first.
pub(super) struct Ranking {
    pub layouts: VecDeque<Layout>,
    /// What a build says of the one it takes.
    pub report: Report,
    /// Where their files are.
    pub tmp: tempfile::TempDir,
}

#[derive(Default)]
pub(super) struct Report {
    /// The settings of the build and its time: `200 runs, 1.2s`.
    pub how: String,
    /// The workload, and how many layouts passed it.
    pub cases: Vec<Case>,
    pub passed: usize,
    /// The layouts of the cascade trials.
    pub cascades: Vec<PathBuf>,
    /// The best of the source's form and of the library's, where they competed.
    pub scores: Option<[Option<(u128, usize)>; 2]>,
    /// The price of a bundle before the trials that specialize it.
    pub initial: u128,
}

/// The file beside the bytes in `out/` that says they have no proof yet.
pub(in crate::project) const UNVERIFIED: &str = "unverified";

/// The outcome of a build that tried another set of frames, beside that of the
/// cheapest layout and of the cheapest with a proof.
const RACED: usize = 2;

/// What a build has tried: each layout by its files, and why the first of
/// those without a proof has none.
#[derive(Default)]
pub(super) struct Attempts {
    tried: BTreeSet<String>,
    why: Option<Box<dyn std::error::Error>>,
}

impl Attempts {
    /// Note a proof that was refused. Any other failure ends the build.
    fn refused(&mut self, stats: &mut Trials, trial: Option<&Path>, error: Box<dyn std::error::Error>) -> Result<()> {
        let error = stats.unproved(error)?;
        if let (None, Some(out)) = (&self.why, trial) {
            keep::failed(out, &error.to_string());
        }
        self.why.get_or_insert(error);
        Ok(())
    }

    /// Why no layout was taken.
    fn failed(self) -> Box<dyn std::error::Error> {
        let why = self.why.unwrap_or_else(|| "the search left no layout".into());
        match self.tried.len() {
            0 | 1 => why,
            n => format!("{why}\nThe other {} layouts of the search have no proof either", n - 1).into(),
        }
    }
}

/// How much dearer the layout taken is than the cheapest, which had no proof.
/// `make check` looks for the first words of it.
fn dearer((gas, bytes): (u128, usize), (more, larger): (u128, usize)) -> String {
    format!("Not the cheapest layout · {gas} → {more} gas, {bytes} → {larger} B")
}

/// Merge two lists in the order in which `winner` takes from them.
pub(super) fn merge(a: Vec<Candidate>, b: Vec<Candidate>, measured: bool) -> Vec<Candidate> {
    let (mut a, mut b) = (VecDeque::from(a), VecDeque::from(b));
    let mut all = Vec::with_capacity(a.len() + b.len());
    loop {
        let next = match (a.front(), b.front()) {
            (Some(x), Some(y)) if y.wins(x, measured) => b.pop_front(),
            (Some(_), _) => a.pop_front(),
            (None, _) => b.pop_front(),
        };
        match next {
            Some(c) => all.push(c),
            None => return all,
        }
    }
}

/// Copy the files of a layout from one directory to another.
pub(super) fn files_to(from: &Path, to: &Path) -> Result<()> {
    for file in cache::files(from)? {
        fs::copy(&file, to.join(file.file_name().unwrap()))?;
    }
    Ok(())
}

/// The digest of what a proof of the layout in `dir` may read.
fn files(dir: &Path) -> Result<String> {
    let mut key = cache::Key::default();
    for path in cache::files(dir)? {
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if verify::proof_reads(name) {
            key.add(name);
            key.add(fs::read(&path)?);
        }
    }
    Ok(key.digest())
}

impl Project {
    /// A directory for one layout, in which nothing else is.
    pub(super) fn stage(&self) -> Result<tempfile::TempDir> {
        Ok(tempfile::Builder::new().prefix("stage-").tempdir_in(".")?)
    }

    /// Put the bytes and the witness of `layout` in `dir`.
    pub(super) fn place(&self, layout: &Layout, dir: &Path) -> Result<Vec<u8>> {
        let dir = dir.to_str().ok_or("invalid trial directory")?;
        match layout {
            Layout::Whole(c) => {
                c.publish(dir, &self.name)?;
                split::clear(dir, &self.name)?;
                spans::save(&Path::new(dir).join(&self.name), c.plan.module(), &self.entry, &c.code)?;
                Ok(c.code.clone())
            }
            Layout::Split(c) => {
                if c.plan != self.plan(Form::Plain) {
                    self.export(&c.plan)?;
                }
                Candidate::publish_plan(&c.path, dir, &self.name, &c.plan)?;
                c.partition.bundle.publish(self, dir, c.plan.module())
            }
        }
    }

    /// Make `out/` that of no build.
    fn clear_out(&self) -> Result<()> {
        let out = Path::new("../out");
        fs::create_dir_all(out)?;
        split::clear("../out", &self.name)?;
        let contract = foundry::contract_name(&self.name);
        for file in cache::files(out)? {
            let name = file.file_name().unwrap().to_string_lossy();
            if name.strip_prefix(&self.name).is_some_and(|ext| ext.starts_with('.'))
                || *name == format!("I{contract}.sol") || *name == format!("{contract}Deploy.sol")
            {
                fs::remove_file(&file)?;
            }
        }
        Ok(())
    }

    /// Make the layout in `stage` that of `out/`, with what deploys it.
    pub(super) fn promote(&self, stage: &Path, code: &[u8], proved: bool) -> Result<()> {
        self.clear_out()?;
        let base = Path::new("../out").join(&self.name);
        if !proved {
            write_new(base.with_extension(UNVERIFIED), "No proof of these bytes was checked. 'tarn build --proof-only' checks one\n")?;
        }
        for file in cache::files(stage)? {
            fs::rename(&file, Path::new("../out").join(file.file_name().unwrap()))?;
        }
        let module = ExportPlan::load(&base)?.module();
        let signatures = self.abi(module)?;
        if let Some(bundle) = split::Bundle::load("../out", code)? {
            return bundle.deployable(self, module, &signatures);
        }
        let rom = self.rom("../out")?;
        let dependencies: Vec<_> = rom.iter().map(|r| r.code.as_slice()).collect();
        self.artifacts(module, code, &signatures, &dependencies)?;
        if rom.is_some() && code.len() <= CODE_LIMIT {
            self.main_script(code, rom.as_ref())?;
        }
        Ok(())
    }

    /// Build into `out/`, by the cache where it has the outcome. With `prove`
    /// only a layout that has a proof gets there. Where the manifest leaves the
    /// frames open, another set of them is tried after that.
    pub(super) fn build_out(&self, fast: bool, runs: u64, prove: bool, stats: &mut Trials) -> Result<Vec<u8>> {
        let races = self.races(fast, prove);
        let mut held = None;
        let code = self.build_set(fast, runs, prove, races, stats, &mut held)?;
        let Some((mut held, key)) = held else { return Ok(code) };
        // What ends the build here leaves no bytes, as any other error does.
        let (won, plans) = match self.race(runs, &mut held) {
            Ok(raced) => raced,
            Err(e) => {
                self.clear_out()?;
                return Err(e);
            }
        };
        if let (Some((search, key)), Some(plans)) = (key, plans) {
            search.save(self, plans, held.dir.path())?;
            self.products(&key)?.save(&stamp(&key))?;
        }
        Ok(won.unwrap_or(code))
    }

    /// The layout of the manifest's set of frames, or with `races` the outcome
    /// of a build that also tried another, where the cache has it. Without it
    /// `held` gets what the other set runs against, and what keeps the outcome.
    fn build_set(
        &self, fast: bool, runs: u64, prove: bool, races: bool, stats: &mut Trials,
        held: &mut Option<(Held, Option<(reuse::Search, cache::Key)>)>,
    ) -> Result<Vec<u8>> {
        let start = std::time::Instant::now();
        // A non-strict winner may have skipped a failing candidate.
        let mut options = vec![fast as u8, strict_candidates() as u8, self.strict_trials as u8, self.keep_failed as u8];
        options.extend(runs.to_le_bytes());
        if self.allow_oversize {
            options.push(1);
        }
        // Two outcomes are kept: the cheapest layout, and the one taken where
        // that had no proof. A build that proves nothing takes the first. The
        // third is that of a build that tries another set of frames.
        let options = [options.clone(), [&options[..], b"proved"].concat(), [&options[..], b"frames"].concat()];
        let kinds: &[usize] = if races { &[RACED, 1, 0] } else if prove { &[1, 0] } else { &[0] };
        let keys = if self.no_cache {
            None
        } else {
            let project = cache::Key::project(self)?;
            Some(options.each_ref().map(|options| {
                let mut key = project.clone();
                key.add(options);
                key
            }))
        };
        let mut attempts = Attempts::default();
        for key in kinds.iter().filter(|&&kind| !races || kind == RACED).filter_map(|&kind| Some(&keys.as_ref()?[kind])) {
            if self.products(key).is_ok_and(|sum| sum.matches(stamp(key))) {
                let out = Path::new("../out");
                let code = self.reused("cache hit", out)?;
                attempts.tried.insert(files(out)?);
                let held = self.holds(out, prove, None, &mut attempts, stats);
                if !matches!(held, Ok(true)) {
                    // Bytes without a proof do not stay, whatever ends the build.
                    self.clear_out()?;
                }
                if held? {
                    return Ok(code);
                }
                break;
            }
        }
        self.export(&self.plan(Form::Plain))?;
        let kept = match &keys {
            Some(keys) => {
                let [cheapest, proved, raced] = options.each_ref().map(|options| reuse::Search::of(self, options));
                Some([(&keys[0], cheapest?), (&keys[1], proved?), (&keys[RACED], raced?)])
            }
            None => None,
        };
        let raced = kept.as_ref().map(|kept| (kept[RACED].1.clone(), kept[RACED].0.clone()));
        for (kind, (key, search)) in kinds.iter().filter_map(|&kind| Some((kind, &kept.as_ref()?[kind]))) {
            let stage = self.stage()?;
            let Some(plans) = search.restore(self, stage.path())? else { continue };
            if !attempts.tried.insert(files(stage.path())?) {
                continue;
            }
            let code = self.reused("same graph, search reused", stage.path())?;
            if self.holds(stage.path(), prove, None, &mut attempts, stats)? {
                if races && kind != RACED {
                    *held = Some((Held::of(self, stage.path(), Some(plans))?, raced));
                }
                self.promote(stage.path(), &code, prove)?;
                self.products(key)?.save(&stamp(key))?;
                return Ok(code);
            }
        }
        self.plans.lock().unwrap().clear();
        let Ranking { layouts, report, tmp } = self.lay_out(fast, runs, stats, start)?;
        let plans = std::mem::take(&mut *self.plans.lock().unwrap());
        let kept = match reuse::State::of(plans, stats.unanswered()) {
            reuse::State::Complete(plans) => kept.map(|kept| (kept, plans)),
            reuse::State::Partial(missing) => {
                if kept.is_some() {
                    eprintln!("Search not complete · {missing} without an answer, and this is the best of the others. The next build tries them again");
                }
                None
            }
        };
        let mut kind = 0;
        let whole = kept.as_ref().map(|(_, plans)| plans.clone());
        let mut without_generator = BTreeSet::new();
        let cheapest = layouts.front().map(Layout::cost);
        let mut record = Record::of(self, &layouts)?;
        for (at, layout) in layouts.into_iter().enumerate() {
            let stage = self.stage()?;
            let code = self.place(&layout, stage.path())?;
            let files = files(stage.path())?;
            if !attempts.tried.insert(files.clone()) {
                // The cache had it, and its proof was refused above.
                kind |= usize::from(!without_generator.contains(&files));
                record.refused(at);
                continue;
            }
            if !self.generates(&layout, tmp.path(), &mut attempts, stats)? {
                without_generator.insert(files);
                record.refused(at);
                continue;
            }
            record.save(at, &layout, &stage.path().join(&self.name))?;
            if kind == 0 {
                self.announce(&layout, &report, "../out");
            } else {
                println!("Trying the next layout · {} B", code.len());
            }
            // The cheapest is kept before its proof, which may be stopped.
            let keep = |kind: usize| match &kept {
                Some((kept, plans)) => kept[kind].1.save(self, plans.clone(), stage.path()),
                None => Ok(()),
            };
            if kind == 0 {
                keep(0)?;
            }
            if self.holds(stage.path(), prove, layout.trial(), &mut attempts, stats)? {
                if kind == 1 {
                    keep(1)?;
                    self.announce(&layout, &report, "../out");
                }
                if let Some(cheapest) = cheapest.filter(|_| at > 0) {
                    println!("  {}", dearer(cheapest, layout.cost()));
                }
                if races {
                    *held = Some((Held::of(self, stage.path(), whole)?, raced));
                }
                self.promote(stage.path(), &code, prove)?;
                if let Some((kept, _)) = &kept {
                    let key = kept[kind].0;
                    self.products(key)?.save(&stamp(key))?;
                }
                return Ok(code);
            }
            kind = 1;
            record.refused(at);
        }
        Err(attempts.failed())
    }

    /// Build into `dir`, for a run of the tests. No proof is checked.
    pub(super) fn build_aside(&self, fast: bool, runs: u64, dir: &str, stats: &mut Trials) -> Result<Vec<u8>> {
        let start = std::time::Instant::now();
        self.export(&self.plan(Form::Plain))?;
        let Ranking { layouts, report, tmp } = self.lay_out(fast, runs, stats, start)?;
        let mut attempts = Attempts::default();
        let cheapest = layouts.front().map(Layout::cost);
        for (at, layout) in layouts.into_iter().enumerate() {
            let code = self.place(&layout, Path::new(dir))?;
            attempts.tried.insert(files(Path::new(dir))?);
            if self.generates(&layout, tmp.path(), &mut attempts, stats)? {
                self.announce(&layout, &report, dir);
                if let Some(cheapest) = cheapest.filter(|_| at > 0) {
                    println!("  {}", dearer(cheapest, layout.cost()));
                }
                return Ok(code);
            }
        }
        Err(attempts.failed())
    }

    /// Whether the build may take the layout in `dir`: any without `prove`,
    /// else one whose proof is generated and then checked by the kernel.
    fn holds(&self, dir: &Path, prove: bool, trial: Option<&Path>, attempts: &mut Attempts, stats: &mut Trials) -> Result<bool> {
        if !prove {
            return Ok(true);
        }
        stats.report();
        if dir != Path::new("../out") {
            // What is there is of another source, or has no proof.
            self.clear_out()?;
        }
        match self.check_proof(false, dir) {
            Ok(_) => Ok(true),
            Err(e) => attempts.refused(stats, trial, diag::placed(self, dir, e)).map(|_| false),
        }
    }

    /// Whether a bundle has a proof as far as the generator goes. A build
    /// that proves nothing takes no other bundle either.
    fn generates(&self, layout: &Layout, tmp: &Path, attempts: &mut Attempts, stats: &mut Trials) -> Result<bool> {
        let Layout::Split(bundle) = layout else { return Ok(true) };
        match self.generate_partition(bundle, tmp) {
            Ok(()) => {
                stats.accepted += 1;
                Ok(true)
            }
            Err(e) => attempts.refused(stats, layout.trial(), e).map(|_| false),
        }
    }

    /// The digest of `out/` and of the export it is of, under `key`.
    fn products(&self, key: &cache::Key) -> Result<cache::Key> {
        let mut result = key.clone();
        let base = Path::new("../out").join(&self.name);
        for file in cache::files(Path::new("../out"))? {
            if file != base.with_extension(UNVERIFIED) {
                result.file(file)?;
            }
        }
        let plan = ExportPlan::load(&base)?;
        for ext in ["lean", "source", "graph", "frames"] {
            result.file(format!("{}.{ext}", plan.module()))?;
        }
        Ok(result)
    }

    /// The code in `dir`, which the cache had.
    fn reused(&self, how: &str, dir: &Path) -> Result<Vec<u8>> {
        let base = dir.join(&self.name);
        let code = bytes(fs::read_to_string(base.with_extension("hex"))?.trim())?;
        println!("Built {} ({how}, {} B) · out/{}.hex", self.name, code.len(), self.name);
        if tracing() {
            profile::dispatch(&fs::read_to_string(base.with_extension("gas")).unwrap_or_default());
        }
        Ok(code)
    }

    /// Say which layout is taken, unless its proof is refused after this.
    pub(super) fn announce(&self, layout: &Layout, report: &Report, dir: &str) {
        match layout {
            Layout::Whole(c) => self.announce_whole(c, report, dir),
            Layout::Split(c) => {
                if c.plan.form != Form::Plain {
                    println!("  Selected inlining · {}", c.plan.form.placement());
                }
                let price = c.partition.price;
                if price < report.initial {
                    println!("  Improved bundle · {} → {price} gas", report.initial);
                }
                println!("  Selected bundle · {price} gas · {} deployment gas", c.partition.deploy);
                if dir == "../out" {
                    c.partition.bundle.announce(&self.name);
                }
            }
        }
    }

    fn announce_whole(&self, c: &Candidate, report: &Report, dir: &str) {
        let name = &self.name;
        let external_rom = c.path.with_extension("rom.hex").exists();
        if report.cascades.contains(&c.path) {
            println!("  Selected cascade (--cascade 1)");
        }
        if let Some(scores) = report.scores {
            for (label, score) in ["spec", "library"].into_iter().zip(scores) {
                if let Some((gas, bytes)) = score {
                    println!("  {label} · {gas} revm gas · {bytes} B");
                }
            }
            println!("  Selected {}", if c.plan.form == Form::Refined { "library" } else { "spec" });
        }
        if tracing() {
            profile::dispatch(&fs::read_to_string(c.path.with_extension("gas")).unwrap_or_default());
            for case in report.cases.iter().filter(|_| !external_rom) {
                if let Ok(out) = case.measure(&c.code, "", None) {
                    eprintln!("opt selected case={} gas={}", case.name, out.gas);
                }
            }
        }
        if dir == "../out" {
            if let Ok(Some(rom)) = Rom::load(&c.path) {
                println!("  ROM {} B at 0x{}", rom.code.len(), rom.address());
            }
            if c.code.len() <= CODE_LIMIT {
                println!("  out/{name}.abi.json · out/{name}.creation.hex");
            }
        }
        println!("Built {name} ({})", report.how);
        println!(
            "  Runtime {} · modelled gas {} (one turn per loop{})",
            headroom(c.code.len()), c.gas, if external_rom { ", warm ROM" } else { "" }
        );
        if !report.cases.is_empty() {
            let kind = if self.profiled.is_empty() { "tests" } else { "weighted profile cases" };
            println!("  Measured revm gas {} total · {} {kind} · {} passing candidates", c.price, report.cases.len(), report.passed);
        }
        println!("  {dir}/{name}.hex");
    }
}

fn stamp(key: &cache::Key) -> PathBuf {
    Path::new("cache/build").join(key.digest())
}

/// Whether the build says more of what it chose.
fn tracing() -> bool {
    env::var("TARN_OPT_DIAG").as_deref() == Ok("1") || env::var_os("TARN_BUILD_TRACE").is_some()
}
