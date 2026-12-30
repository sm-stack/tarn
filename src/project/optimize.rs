use super::*;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::{Arc, Condvar, Mutex};
use tarn::effort::Effort;

mod ranking;
mod record;
mod sets;
use ranking::{merge, Layout, Ranking, Report};
use record::Record;
pub(super) use ranking::UNVERIFIED;

const TRIAL_PREFIX: &str = "TARN_TRIAL_DIAG:";
/// The rule of a process that took all the memory it may.
const MEMORY: &str = "memory";
/// The rule of a proof on which the kernel did all the work it may.
const KERNEL: &str = "kernel_timeout";

#[derive(Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum TrialFailure {
    /// There is no such layout or proof: the source or the options do not
    /// allow it, or it is over a limit of the EVM.
    #[serde(rename = "expected")]
    Refused,
    /// It takes more work than Tarn or Lean gives it. That is counted and not
    /// timed, so it does on every machine and at every try.
    Budget,
    /// It takes more memory than this build gives a trial (`capacity.rs`). The
    /// build goes on as after a budget. The next one may give it more or
    /// find it to take less, so it tries again.
    Memory,
    /// It did not run to its end, through nothing of its own (`Unfinished`).
    Environment,
    /// A pass, the reader or a prover failed where it should not.
    Internal,
    /// The manifest contradicts the source: no layout can satisfy it.
    Workload,
    /// The compiler's own check of a layout failed (`verify_ir::hold`).
    Broken,
    /// A runtime ran to its end and answered what the source does not.
    Miscompile,
}

impl TrialFailure {
    /// Whether the trial has its answer, which the next one would give again.
    fn settled(self) -> bool {
        matches!(self, Self::Refused | Self::Budget)
    }

    /// Whether the build goes on without it, strict or not.
    fn expected(self) -> bool {
        self.settled() || self == Self::Memory
    }

    /// Whether it ends a build, strict or not. Another layout that passes
    /// would only hide it.
    fn fatal(self) -> bool {
        matches!(self, Self::Workload | Self::Broken | Self::Miscompile)
    }
}

#[derive(Debug, Deserialize, Serialize)]
pub(super) struct TrialDiagnostic {
    kind: TrialFailure,
    stage: String,
    rule: String,
    node: Option<u64>,
    // Start PC of the segment in the current module.
    segment: Option<u64>,
    detail: String,
    /// The calldata it failed on, in hex.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    input: Option<String>,
}

impl TrialDiagnostic {
    pub(super) fn new(kind: TrialFailure, stage: &str, rule: &str, detail: String) -> Self {
        Self { kind, stage: stage.into(), rule: rule.into(), node: None, segment: None, detail, input: None }
    }

    #[cfg(test)]
    pub(super) fn kind(&self) -> TrialFailure {
        self.kind
    }

    pub(super) fn calling(mut self, data: &[u8]) -> Self {
        self.input = Some(evmrun::to_hex(data));
        self
    }

    /// The one line in which it crosses processes and threads.
    pub(super) fn wire(&self) -> String {
        format!("{TRIAL_PREFIX}{}", serde_json::to_string(self).expect("a diagnostic has string keys"))
    }

    fn parse(line: &str) -> Option<std::result::Result<Self, serde_json::Error>> {
        let payload = line.trim_start().strip_prefix(TRIAL_PREFIX).or_else(|| {
            line.split_once("error: ")?.1.strip_prefix(TRIAL_PREFIX)
        })?;
        Some(serde_json::from_str(payload))
    }

    /// Whether Lean's kernel ran out of work, which half of a plan may not.
    fn splits(&self) -> bool {
        self.kind == TrialFailure::Budget && self.rule == KERNEL
    }

    fn location(&self) -> String {
        let mut place = format!("{}/{}", self.stage, self.rule);
        if let Some(pc) = self.segment {
            place.push_str(&format!(" segment {pc}"));
        }
        place
    }
}

impl std::fmt::Display for TrialDiagnostic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.location())?;
        if let Some(node) = self.node {
            write!(f, " node {node}")?;
        }
        write!(f, " · {}", self.detail)
    }
}

// Use the same wire format for in-process split trials and __candidate.
pub(crate) fn refusal(stage: &str, rule: &str, detail: impl std::fmt::Display) -> String {
    TrialDiagnostic::new(TrialFailure::Refused, stage, rule, detail.to_string()).wire()
}

/// The line of a trial that did all the work it may.
pub(crate) fn exhausted(rule: &str, detail: impl std::fmt::Display) -> String {
    TrialDiagnostic::new(TrialFailure::Budget, "layout", rule, detail.to_string()).wire()
}

/// The line of a process that was ended at `most` MB.
pub(crate) fn over_memory(most: usize) -> String {
    TrialDiagnostic::new(TrialFailure::Memory, "frames", MEMORY,
        format!("a process takes over {most} MB with these frames. tarn build --trial-memory gives it more")).wire()
}

/// The line of a trial that something outside it stopped.
pub(crate) fn unfinished(detail: impl std::fmt::Display) -> String {
    TrialDiagnostic::new(TrialFailure::Environment, "system", "unfinished", detail.to_string()).wire()
}

/// An error as the text in which it crosses threads. Its type is lost there,
/// so what the type says goes into a diagnostic.
pub(super) fn told(error: impl Into<Box<dyn std::error::Error>>) -> String {
    let error = error.into();
    if error.is::<Unfinished>() || error.is::<std::io::Error>() {
        return unfinished(error);
    }
    error.to_string()
}

/// With TARN_STRICT_CANDIDATES a layout that fails in any other way than by a
/// refusal is a bug that ends the build.
pub(super) fn strictly(error: String) -> String {
    let bug = strict_candidates() && classify_trial(&error).kind == TrialFailure::Internal;
    if bug { broken(&error) } else { error }
}

/// Whether the next try would fail as this one did.
pub(super) fn settled(error: &str) -> bool {
    classify_trial(error).kind.settled()
}

/// Whether a build goes on without what failed, although the next try may not
/// fail.
pub(super) fn expected(error: &str) -> bool {
    classify_trial(error).kind.expected()
}

/// Whether nothing was learned of what failed, so that no other may be taken
/// in its place without a word.
pub(super) fn unknown(error: &str) -> bool {
    classify_trial(error).kind == TrialFailure::Environment
}

/// The line of a trial whose own check found a bug of the compiler.
pub(crate) fn broken(detail: &str) -> String {
    TrialDiagnostic::new(TrialFailure::Broken, "layout", "check", detail.into()).wire()
}

/// The failure in a message that no other trial may hide, if there is one.
pub(super) fn fatal(message: &str) -> Option<TrialDiagnostic> {
    message
        .lines()
        .filter_map(|line| TrialDiagnostic::parse(line)?.ok())
        .filter(|d| d.kind.fatal())
        .max_by_key(|d| d.kind)
}

/// The diagnostic in an error of a trial: a fatal one anywhere in it, or the
/// one line that the error is.
pub(super) fn diagnosed(error: &str) -> Option<TrialDiagnostic> {
    fatal(error).or_else(|| TrialDiagnostic::parse(error)?.ok())
}

/// An error with what was being done when it came, inside the diagnostic
/// where it is one: text before the line would hide it.
pub(super) fn within(context: &str, error: &str) -> String {
    match diagnosed(error) {
        Some(mut d) => {
            d.detail = format!("{context}: {}", d.detail);
            d.wire()
        }
        None => format!("{context}: {error}"),
    }
}

/// An error as a person reads it.
pub(super) fn plain(error: &str) -> String {
    diagnosed(error).map_or_else(|| error.to_owned(), |d| d.detail)
}

/// `text` with `by` applied to what it says: to the detail of each
/// diagnostic line, and to any other line as it is. A diagnostic leaves its
/// numbers behind, since the detail then names their place.
pub(super) fn reword(text: &str, by: impl Fn(&str) -> String) -> String {
    let lines = text.lines().map(|line| match TrialDiagnostic::parse(line) {
        Some(Ok(mut d)) => {
            if tarn::site::marked(&d.detail) {
                d.detail = by(&d.detail);
                (d.node, d.segment) = (None, None);
            }
            d.wire()
        }
        _ => by(line),
    });
    lines.collect::<Vec<_>>().join("\n")
}

/// The same error for a person: each diagnostic line as its stage, its rule
/// and what it says.
fn readable(message: &str) -> String {
    let lines = message.lines().map(|line| match TrialDiagnostic::parse(line) {
        Some(Ok(d)) => tarn::site::plain(&d.to_string()),
        _ => tarn::site::plain(line),
    });
    lines.collect::<Vec<_>>().join("\n")
}

/// Whether a trial failed through a bug of the compiler.
pub(super) fn is_bug(error: &str) -> bool {
    matches!(classify_trial(error).kind, TrialFailure::Internal | TrialFailure::Broken | TrialFailure::Miscompile)
}

/// Whether a call of the workload failed by `rule`, with no one to blame yet.
pub(super) fn is_open(error: &str, rule: &str) -> bool {
    diagnosed(error).is_some_and(|d| d.stage == "workload" && d.rule == rule)
}

/// Whether a runtime was made and a call of the workload failed on it.
pub(super) fn in_workload(error: &str) -> bool {
    diagnosed(error).is_some_and(|d| d.stage == "workload")
}

/// The diagnostic of a trial that ended at the limit on its work. `error` may
/// start with the command that ran.
pub(super) fn past_limit(error: &str) -> Option<String> {
    let d = classify_trial(error);
    (d.kind == TrialFailure::Budget && d.rule == crate::EFFORT).then(|| d.wire())
}

pub(super) fn failing_input(error: &str) -> Option<String> {
    diagnosed(error)?.input
}

/// What the command line says of an error that crossed as a diagnostic.
pub(super) fn surface(error: Box<dyn std::error::Error>) -> Box<dyn std::error::Error> {
    let bug = |class, d: TrialDiagnostic| diag::Failure::new(class, format!(
        "{}\n  This is a bug of Tarn and not of your source. Please report it, with the trial if one was kept.", d.detail)).into();
    match diagnosed(&error.to_string()) {
        Some(d) if d.kind == TrialFailure::Miscompile => bug(diag::Class::Miscompile, d),
        Some(d) if d.kind == TrialFailure::Broken => bug(diag::Class::Internal, d),
        Some(d) if d.stage == "workload" => diag::Failure::new(diag::Class::Workload, d.detail).into(),
        Some(d) if d.kind == TrialFailure::Environment => d.detail.into(),
        // Every refusal is resolved where it is made. What has a marker left
        // was made without sources.
        _ if error.to_string().contains(TRIAL_PREFIX) || tarn::site::marked(&error.to_string()) => {
            readable(&error.to_string()).into()
        }
        _ => error,
    }
}

/// Why no layout was left, by the last that failed the workload.
fn none_passed(last: &str) -> String {
    let why = if is_open(last, cases::STARVED) {
        ". The last ran out of gas: the input needs more than a transaction has, or the compiler made code that does not end"
    } else if is_open(last, cases::UNDECIDED) {
        ". Either Tarn.toml or the compiler is wrong, and Lean could not tell which"
    } else {
        ""
    };
    format!("no candidate passed the configured tests{why}\n{}", plain(last))
}

// Splitting a plan is safe only where the kernel ran out of work. An
// independent error takes precedence over all refusals, regardless of
// subprocess output order.
fn classify_trial(message: &str) -> TrialDiagnostic {
    let raw = |kind, rule: &str| TrialDiagnostic::new(kind, "lean", rule, message.to_owned());
    if let Some(d) = fatal(message) {
        return d;
    }
    let mut best: Option<TrialDiagnostic> = None;
    for line in message.lines() {
        let diag = if let Some(parsed) = TrialDiagnostic::parse(line) {
            match parsed {
                Ok(d) if !d.stage.is_empty() && !d.rule.is_empty() => d,
                _ => return raw(TrialFailure::Internal, "invalid diagnostic"),
            }
        } else {
            // Lean can stop before Gen runs. Never infer layout refusals
            // from prose, or inspect the free text inside a JSON detail.
            let line = line.to_ascii_lowercase();
            if line.contains("type mismatch") || line.contains("panicked at")
                || line.contains("stack overflow")
                || line.contains("segmentation fault") || line.contains("unknown identifier")
            {
                return raw(TrialFailure::Internal, "error");
            }
            // Lean gives this at the cap of its `-M` alone.
            if line.contains("excessive memory consumption detected") {
                raw(TrialFailure::Memory, MEMORY)
            } else if ["out of memory", "memory allocation of ", "cannot allocate memory", "no space left on device",
                "too many open files", "resource temporarily unavailable"].iter().any(|s| line.contains(s))
            {
                raw(TrialFailure::Environment, "system")
            } else if line.contains("lean's kernel did not finish an equation in ")
                || line.contains("(kernel) deterministic timeout")
            {
                raw(TrialFailure::Budget, KERNEL)
            } else if line.contains("(kernel)") {
                return raw(TrialFailure::Internal, "kernel");
            } else if line.contains("maximum number of heartbeats")
                || line.contains("timeout at ") || line.contains("deterministic timeout")
                || line.contains("maxheartbeats exceeded") || line.trim() == "timeout"
            {
                raw(TrialFailure::Budget, "timeout")
            } else if line.contains("error:") && !line.ends_with("build failed") && !line.starts_with("error: lean exited with code ") {
                return raw(TrialFailure::Internal, "error");
            } else {
                continue;
            }
        };
        if best.as_ref().is_none_or(|prior| (diag.kind, diag.splits()) > (prior.kind, prior.splits())) {
            best = Some(diag);
        }
    }
    best.unwrap_or_else(|| raw(TrialFailure::Internal, "unclassified"))
}

/// The stages of the proof generators. Each answers of the one layout that it
/// was given.
const GENERATORS: &[&str] = &["Gen", "GenArr", "CheckLayout"];

/// Why a layout has no proof, where the error says so: its generator ran to
/// its end and found none, or Lean did all the work or took all the memory
/// that it may. A layout should have a proof, so the generator calls most of
/// these internal. That is of the build, which `Trials::unproved` holds to it.
/// An error of anything else, such as a generator that died or a kernel that
/// refuses what was generated, is no answer about the layout.
fn no_proof(error: &str) -> Option<TrialDiagnostic> {
    let mut bug = false;
    let lines = error.lines().filter(|line| !line.ends_with("error: proof generation failed"));
    let text = reword_kinds(lines, |d| {
        if d.kind == TrialFailure::Internal && GENERATORS.contains(&d.stage.as_str()) {
            (d.kind, bug) = (TrialFailure::Refused, true);
        }
    });
    let mut diag = classify_trial(&text);
    if !diag.kind.expected() {
        return None;
    }
    if bug {
        diag.kind = TrialFailure::Internal;
    }
    Some(diag)
}

fn reword_kinds<'a>(lines: impl Iterator<Item = &'a str>, mut by: impl FnMut(&mut TrialDiagnostic)) -> String {
    lines.map(|line| match TrialDiagnostic::parse(line) {
        Some(Ok(mut d)) => {
            by(&mut d);
            d.wire()
        }
        _ => line.to_owned(),
    }).collect::<Vec<_>>().join("\n")
}

#[derive(Default)]
struct Trials {
    /// What `report` has said of the fields below.
    reported: Option<String>,
    strict: bool,
    accepted: usize,
    expected: usize,
    internal: usize,
    /// Layouts whose proof a generator refused without expecting to: a gap in
    /// the proofs, and not a rule of theirs.
    unproved: usize,
    /// Those that something outside them stopped.
    unfinished: usize,
    /// Those of the expected that took too much memory.
    over: usize,
    refusals: BTreeMap<String, usize>,
}

impl Trials {
    fn expected_skip(&mut self, location: &str) {
        self.expected += 1;
        *self.refusals.entry(location.into()).or_default() += 1;
    }

    /// The same for one with its diagnosis.
    fn without(&mut self, diag: &TrialDiagnostic) {
        self.over += usize::from(diag.kind == TrialFailure::Memory);
        self.expected_skip(&diag.location());
    }

    fn internal_error(&mut self, stage: &str, err: impl std::fmt::Display) -> Result<()> {
        self.internal += 1;
        let error = format!("internal compiler error in {stage} · {err}");
        if self.strict {
            return Err(diag::Failure::new(diag::Class::Internal, error).into());
        }
        eprintln!("Skipping trial · {error}");
        Ok(())
    }

    /// Count a layout that failed its workload. A strict build takes none that
    /// misses a test, although want of gas is no error of the compiler's.
    fn unmeasured(&mut self, stage: &str, err: &str) -> Result<()> {
        let diag = classify_trial(err);
        if self.strict && diag.kind.settled() {
            return self.internal_error(stage, diag);
        }
        self.skip(stage, err).map(drop)
    }

    /// Count a failed trial. A fatal one is an error in either mode, and a
    /// strict build takes none that did not finish.
    fn skip(&mut self, stage: &str, err: impl Into<Box<dyn std::error::Error>>) -> Result<TrialDiagnostic> {
        let diag = classify_trial(&told(err));
        match diag.kind {
            TrialFailure::Refused | TrialFailure::Budget | TrialFailure::Memory => {
                self.without(&diag);
                eprintln!("Skipping {stage} (expected) · {diag}");
            }
            TrialFailure::Environment => {
                *self.refusals.entry(diag.location()).or_default() += 1;
                self.unfinished += 1;
                if self.strict || strict_candidates() {
                    return Err(within(stage, &diag.wire()).into());
                }
                eprintln!("Not finished · {stage} · {diag}");
            }
            TrialFailure::Internal => {
                *self.refusals.entry(diag.location()).or_default() += 1;
                self.internal_error(stage, &diag)?;
            }
            TrialFailure::Workload | TrialFailure::Broken | TrialFailure::Miscompile => {
                *self.refusals.entry(diag.location()).or_default() += 1;
                return Err(within(stage, &diag.wire()).into());
            }
        }
        Ok(diag)
    }

    /// Count a layout without a proof and give its error back. It is an error
    /// of the build where it is no such answer, and in a strict build where
    /// the generator does not expect it.
    fn unproved(&mut self, error: Box<dyn std::error::Error>) -> Result<Box<dyn std::error::Error>> {
        let strict = self.strict || strict_candidates();
        let text = if error.is::<Unfinished>() || error.is::<std::io::Error>() { unfinished(&error) } else { error.to_string() };
        match no_proof(&text) {
            Some(diag) if diag.kind.expected() => {
                self.without(&diag);
                eprintln!("No proof of this layout (expected) · {diag}");
                Ok(error)
            }
            Some(diag) => {
                self.unproved += 1;
                *self.refusals.entry(diag.location()).or_default() += 1;
                eprintln!("No proof of this layout (unexpected) · {diag}");
                if strict { Err(error) } else { Ok(error) }
            }
            None => Err(error),
        }
    }

    // Acceptance means this stage produced a usable result. Price ranking
    // among successful alternatives is a separate decision.
    fn record<T, E: Into<Box<dyn std::error::Error>>>(
        &mut self,
        stage: &str,
        result: std::result::Result<T, E>,
    ) -> Result<Option<T>> {
        match result {
            Ok(value) => {
                self.accepted += 1;
                Ok(Some(value))
            }
            Err(e) => {
                self.skip(stage, e)?;
                Ok(None)
            }
        }
    }

    /// How many trials gave no answer that the next build could rely on.
    fn unanswered(&self) -> usize {
        self.failed() + self.over
    }

    /// How many of them failed in a way that no limit or rule explains.
    fn failed(&self) -> usize {
        self.internal + self.unfinished
    }

    /// Say what the trials came to, and nothing where that was said.
    fn report(&mut self) {
        let summary = self.summary();
        if self.reported.as_ref() != Some(&summary) {
            eprintln!("{summary}");
            self.reported = Some(summary);
        }
        keep::report();
    }

    fn summary(&self) -> String {
        let mut text = format!(
            "Trials · {} attempted · {} accepted · {} expected skips · {} internal errors",
            self.accepted + self.expected + self.internal + self.unproved + self.unfinished, self.accepted, self.expected, self.internal
        );
        if self.unproved > 0 {
            text.push_str(&format!(" · {} unexpected proof refusals", self.unproved));
        }
        if self.unfinished > 0 {
            text.push_str(&format!(" · {} not finished", self.unfinished));
        }
        for (place, count) in &self.refusals {
            text.push_str(&format!("\n  {place} · {count}"));
        }
        text
    }
}

const FAST: &str = "--beam 1 --moves 1 --swap 1 --again 0 --hot 0";
// A single move sometimes cannot even bring both operands to the top.
// Retry only a failed layout in development. Keep that result in the
// deployment competition as well, so optimizing cannot make it dearer.
const DEV: &[&str] = &[FAST, "--beam 2 --moves 5 --swap 6 --again 0 --hot 0"];
const SEARCH: &[&str] = &[
    // Also compete with the low-level compiler at its normal search width.
    "--hot 0",
    "--hot 1",
    "--hot 1 --pin 1",
    "--hot 1 --stride-bounds 1",
    "--hot 1 --lanes 1 --lazy-mod 1",
    "--hot 1 --align-turns 1 --fuse-count 1 --deep-operands 1",
];
// Relocatable units need a free stack window for their continuation,
// scratch cursor and deep copies at joins.
const BOUNDED_OBJECTS: &str = "--beam 2 --moves 3 --swap 6 --again 0 --turn-jumps 1 --bounded-joins 1 --places 14 --word-bounds 1 --stride-bounds 1 --deep-operands 1 --shapes 0 --objects 1 --land 0";
// Expanded loop bodies expose repeated literals and address arithmetic.
const INLINE_OBJECTS: &str = "--pin 1 --immediate-offsets 1 --fuse-count 1 --align-turns 1";
const CASCADE: &str = "--hot 1 --cascade 1";
const FACTORED: &str = "--hot 1 --cascade 1 --factor 1";
const PACKED: &str = "--hot 1 --cascade 1 --factor 1 --table-only 1";
// Large structured kernels can spend most of the build trying the same
// loop order for each individual optimization. Group those trials when
// the project asks for a bounded search. Keep the plain layout in DEV.
const BOUNDED_SEARCH: &[&str] = &[
    "--hot 1 --align-turns 1 --fuse-count 1",
    "--hot 1 --pin 1 --stride-bounds 1 --lanes 1 --lazy-mod 1 --cascade 1",
];

// Preserve the cheaper single-pass options when a combination loses.
// These combinations get the local strict beam. Keep earlier trials
// intact so measured gas can reject a change in guard or stack layout.
const COMBINED: &[&str] = &[
    "--hot 1 --stride-bounds 1 --align-turns 1 --fuse-count 1 --deep-operands 1 --literal-turns 1 --immediate-offsets 1",
    "--hot 1 --pin 1 --stride-bounds 1 --lanes 1 --lazy-mod 1 --align-turns 1 --fuse-count 1 --deep-operands 1 --literal-turns 1 --immediate-offsets 1 --cascade 1",
    "--hot 1 --stride-bounds 1 --align-turns 1 --fuse-count 1 --deep-operands 1 --literal-turns 1 --immediate-offsets 1 --word-bounds 1 --static-entries 1 --read-schedule 1 --entry-cost 1 --keep-spills 1",
    "--hot 1 --pin 1 --stride-bounds 1 --lanes 1 --lazy-mod 1 --align-turns 1 --fuse-count 1 --deep-operands 1 --literal-turns 1 --immediate-offsets 1 --cascade 1 --word-bounds 1 --static-entries 1 --read-schedule 1 --entry-cost 1 --keep-spills 1",
];

const INLINE_LIMIT: usize = CODE_LIMIT - 512;
// For the static cost model and projects with no test workload. The
// measured planner uses entry counts directly, irrespective of this prior.
const MODEL_TURNS: u64 = 8;

// Outer loop totals include their children. Rank leaf loops only, by
// measured gas or, without tests, by nesting depth. Source IDs change
// on re-export, so do this independently for each form.
fn hot_bodies(graph: &tarn::graph::Parsed, sample: Option<&profile::Sample>) -> Vec<usize> {
    let mut depth = vec![0u64; graph.bodies.len()];
    let mut ranked = vec![];
    for i in (0..=graph.bodies.len()).rev() {
        let g = graph.bodies.get(i).map_or(&graph.graph, |b| &b.graph);
        let d = depth.get(i).copied().unwrap_or(0);
        for lp in g.loops.iter().filter(|lp| lp.count.is_some()) {
            let id = lp.body as usize;
            depth[id] = depth[id].max(d + 1);
        }
    }
    for (id, body) in graph.bodies.iter().enumerate() {
        if depth[id] == 0 || body.graph.loops.iter().any(|lp| lp.count.is_some()) {
            continue;
        }
        let score = sample.map_or(depth[id], |s| s.gas.get(&id).copied().unwrap_or(0));
        if score > 0 {
            ranked.push((std::cmp::Reverse(score), id));
        }
    }
    ranked.sort_unstable();
    ranked.into_iter().take(3).map(|(_, id)| id).collect()
}

// Fully unrolling an array builder can expose fixed entries even when
// the profile preferred dynamic addressing for the original loop.
fn exposes_stores(before: &tarn::graph::Parsed, after: &tarn::graph::Parsed) -> bool {
    let stores = |g: &tarn::graph::FGraph| {
        g.nodes.iter().filter(|n| matches!(n, tarn::graph::FNode::ASet(..))).count()
    };
    stores(&after.graph) > stores(&before.graph)
        || before.bodies.iter().zip(&after.bodies).any(|(a,b)| stores(&b.graph) > stores(&a.graph))
}

fn searches(bounded: bool) -> impl Iterator<Item = &'static str> {
    let (variants, last) = if bounded {
        (BOUNDED_SEARCH, None)
    } else {
        (SEARCH, Some(CASCADE))
    };
    DEV.iter()
        .chain(variants)
        .copied()
        .chain(last)
        .chain(COMBINED.iter().copied())
}

/// What a trial may do: so many times the work of the trial of the
/// development that was laid out, and in any case the floor. The floor alone
/// is for that trial, and for a build in which there is none.
///
/// The trials that win in this repository set the layouts: they do at most 9
/// times those of their first trial where that did 16 million or more, and
/// 110 million where it did less. The first trials set the sums: that of
/// Broadcaster does 117 million, and no trial that wins over 12 million.
/// A layout takes 20 to 250 ns and a sum about 130, or nothing where another
/// trial did it (`bounds::memo`), so a trial at the floor ends after at most 3
/// minutes.
const LAYOUT_TIMES: u64 = 32;
const LAYOUT_FLOOR: u64 = 1 << 29;
const SUM_TIMES: u64 = 4;
const SUM_FLOOR: u64 = 1 << 28;

fn most(first: Option<Effort>) -> Effort {
    let first = first.unwrap_or(Effort { layouts: 0, sums: 0 });
    Effort {
        layouts: first.layouts.saturating_mul(LAYOUT_TIMES).max(LAYOUT_FLOOR),
        sums: first.sums.saturating_mul(SUM_TIMES).max(SUM_FLOOR),
    }
}

/// The work of the layout in `out`.
fn work(out: &Path) -> Result<Effort> {
    Ok(fs::read_to_string(out.join(crate::WORK_FILE))?.parse()?)
}

/// So many trials of one search in a row past their limit end that search.
const GIVE_UP: usize = 3;

/// Whether a search ends within `done`, its next trials in order, after `row`
/// in a row past their limit. One that is not known yet counts as within it.
fn gives_up(row: usize, done: &[Option<bool>]) -> bool {
    done.iter().scan(row, |row, past| {
        *row = if *past == Some(true) { *row + 1 } else { 0 };
        Some(*row)
    }).any(|row| row >= GIVE_UP)
}

/// Past so many frames, a project with arrays starts as a bundle, and other
/// searches run only where none is found. Its ordinary layout can exhaust the
/// stack before it says that the code is too large. A project just past it can
/// come out other than one just below: `[build] split = "never"` keeps it one
/// contract.
const BUNDLE_FRAMES: usize = 32;

/// Wide joins in a fixed order, with room for the deep operands of array loops.
const BOUNDED_JOINS: &[&str] = &["--bounded-joins", "1", "--places", "32", "--deep-operands", "1"];
/// No search over the shapes of the stack at a join.
const FIXED_SHAPES: &[&str] = &["--shapes", "0"];

/// How a trial searches for its layout, and what its graph gives it to try.
/// A bounded one tries the combined options alone.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Scope {
    bounded: bool,
    /// Equal arms of straight code can be written once.
    factor: bool,
    /// A hash is fed by more simultaneous branches than DUP16 can reach. It
    /// needs streamed stores even in the development layout.
    wide_switch: bool,
    /// Two frames of scalars or more, whose arguments can be ordered.
    orders: bool,
    /// The scalar map and the pointer edit of a product, each on its own.
    /// Bounded split builds run these on their relocatable objects.
    products: bool,
}

impl Scope {
    const BOUNDED: Self = Self { bounded: true, factor: false, wide_switch: false, orders: false, products: false };

    fn full(graph: &tarn::graph::Parsed, looped: bool, measured: bool, external_rom: bool, eligible: bool) -> Self {
        let straight = !external_rom && !looped;
        let factor = straight && tarn::simplify::can_factor(graph);
        Self {
            bounded: false,
            factor,
            wide_switch: factor && tarn::simplify::streams_switches(graph),
            orders: measured && straight && !graph.graph.needs_regions(&graph.bodies) && graph.bodies.len() >= 2,
            products: measured && eligible && std::iter::once(&graph.graph)
                .chain(graph.bodies.iter().map(|b| &b.graph))
                .flat_map(|g| &g.loops)
                .filter(|lp| lp.count.is_some())
                .any(|lp| graph.bodies[lp.body as usize].graph.nodes.iter()
                    .any(|op| matches!(op, tarn::graph::FNode::WMul(..)))),
        }
    }

    /// The trials in the order that decides ties.
    fn trials(self, measured: bool) -> impl Iterator<Item = Trial> {
        let only = |on: bool, flags: &'static [&'static str]| flags.iter().copied().filter(move |_| on);
        searches(self.bounded)
            .chain(only(self.products, &["--hot 1 --products 1", "--hot 1 --products 2"]))
            .chain(only(self.factor, &[PACKED, FACTORED]))
            .chain(only(self.orders, &["--hot 1 --cascade 1 --frame-order 1",
                                       "--hot 1 --cascade 1 --frame-order 2",
                                       "--hot 1 --cascade 1 --frame-order 3",
                                       "--hot 1 --cascade 1 --frame-order 4"]))
            .map(|base| (base, 0))
            .chain((1..=8).filter(move |_| measured).map(|mode| ("", mode)))
            .enumerate()
            .map(move |(i, (base, mode))| Trial { scope: self, dev: i < DEV.len(), base, mode })
    }

    /// The width of the search. `wide` and `many_calls` are of the graph.
    fn width(self, wide: bool, many_calls: bool, dev: bool, flags: &str) -> Vec<&'static str> {
        let mut args = vec![];
        if self.bounded {
            args.extend(BOUNDED_JOINS);
        }
        if wide || self.bounded {
            args.extend(FIXED_SHAPES);
        }
        // On wide graphs this is the wrapper beam. Selected loop
        // bodies compete with a wider strict search in segment().
        if (wide || many_calls || self.bounded) && !dev {
            args.extend(["--beam", "3", "--moves", "3", "--swap", "6", "--again", "0"]);
        } else if !dev && flags != "--hot 0" {
            args.extend(["--beam", "6", "--moves", "4", "--swap", "6", "--again", "0"]);
        }
        args
    }
}

/// One layout to try. `mode` is an edit of the cheapest seed, 0 for none.
#[derive(Clone, Copy, Debug)]
struct Trial {
    scope: Scope,
    /// It is built with --fast too, until one of these has a layout.
    dev: bool,
    base: &'static str,
    mode: u32,
}

/// What the trials of one search have found on one export.
#[derive(Clone)]
struct Found {
    /// The cheapest measured settings, which the edits start from. Test
    /// edits independently so that a costly layout cannot displace it.
    seed: (u128, usize, &'static str),
    group: (u128, usize, u32),
    motion: u128,
    static_unroll: Option<String>,
    /// Whether a trial of the development was laid out.
    dev_built: bool,
    /// How many trials in a row ran past their limit up to now.
    row: usize,
}

impl Found {
    fn new() -> Self {
        Self { seed: (u128::MAX, usize::MAX, COMBINED[2]), group: (u128::MAX, usize::MAX, 0), motion: u128::MAX, static_unroll: None, dev_built: false, row: 0 }
    }
}

/// The layouts of one search by `Candidate::rank`, with `--cascade 1` apart.
#[derive(Default)]
struct Kept {
    best: Vec<Candidate>,
    cascade: Vec<Candidate>,
}

// Each table belongs to a single immutable export. Its source graph is
// common to all keys. A rewrite certificate contains the complete rewritten
// graphs and old-to-new node maps, including all bodies. Hash it by value
// with the remaining options, retaining equality checks on hash collisions.
#[derive(PartialEq, Eq, Hash)]
struct LayoutKey {
    options: tarn::codegen::Options,
    copies: crate::Copies,
    rewrite: Arc<[String]>,
    limit: Effort,
}

struct LayoutInputs<'a> {
    graph: &'a tarn::graph::Parsed,
    regions: bool,
    counted: bool,
    eligible: bool,
    rewrites: HashMap<tarn::simplify::Algebra, Arc<[String]>>,
}

impl<'a> LayoutInputs<'a> {
    fn new(graph: &'a tarn::graph::Parsed, counted: bool) -> Self {
        Self {
            graph,
            regions: tarn::graph::has_payloads(&graph.requires, &graph.bodies)
                || graph.graph.needs_regions(&graph.bodies),
            counted,
            eligible: tarn::simplify::eligible(graph),
            rewrites: HashMap::new(),
        }
    }

    fn key(&mut self, spec: &Spec) -> LayoutKey {
        let args = &spec.args();
        let mut options = crate::options(args).expect("the options of a trial");
        let mut copies = crate::sharing(args);
        let mut rewrite = Arc::default();
        if !self.eligible || !copies.simplify {
            copies.algebra = Default::default();
        } else if copies.products > 0 {
            rewrite = vec![tarn::simplify::products(&mut self.graph.clone(), copies.products == 2)].into();
            copies.products = 0;
        } else if copies.expand == 0 {
            // As in lean(), include every possible alternative and retry.
            // Expanded trials retain the full edit, budget and algebra.
            rewrite = self.rewrites.entry(copies.algebra).or_insert_with(|| {
                let run = |forward, detach| tarn::simplify::rewrite_inner(
                    &mut self.graph.clone(), forward, detach, copies.algebra,
                );
                let mut proofs = vec![run(false, false)];
                if self.regions && std::iter::once(&self.graph.graph)
                    .chain(self.graph.bodies.iter().map(|b| &b.graph))
                    .any(|g| g.nodes.iter().any(|n| matches!(n, tarn::graph::FNode::ANew(..))))
                {
                    proofs.push(run(true, false));
                }
                if self.graph.graph.has_arrays() && !self.graph.graph.loops.is_empty() {
                    proofs.push(run(false, true));
                }
                proofs.into()
            }).clone();
            copies.algebra = Default::default();
        }
        if !self.regions {
            copies.stride_bounds = false;
            copies.word_bounds = false;
            options.immediate_offsets = false;
            options.static_entries = false;
        }
        if !self.counted {
            options.align_turns = false;
            options.entry_cost = false;
            options.fuse_count = false;
            options.literal_turns = false;
        }
        LayoutKey { options, copies, rewrite, limit: spec.limit() }
    }
}

fn run_layout(
    job: &Job,
    cache: Option<&cache::Key>,
) -> (std::time::Duration, std::result::Result<Vec<u8>, String>) {
    let clock = std::time::Instant::now();
    let result = cache::layout(job, cache).map_err(told);
    (clock.elapsed(), result)
}

// Workload is fixed within a form. Runtime and optional ROM bytes
// identify everything that can affect its execution and result.
type Prices = HashMap<(Vec<u8>, Option<Vec<u8>>), std::result::Result<u128, String>>;

struct Candidate {
    path: PathBuf,
    code: Vec<u8>,
    gas: u64,
    price: u128,
    plan: ExportPlan,
}

// Count executed swaps across the whole linked program, including
// argument preparation, entry, return and continuation at every call.
struct FrameCost {
    swaps: u128,
    gas: Vec<u64>,
}

impl FrameCost {
    fn no_slower_than(&self, prior: &Self) -> bool {
        self.gas.len() == prior.gas.len() && self.gas.iter().zip(&prior.gas).all(|(a, b)| a <= b)
    }

    fn improves_order(&self, prior: &Self) -> bool {
        self.swaps < prior.swaps && self.no_slower_than(prior)
    }
}

fn frame_cost(code: &[u8], cases: &[Case]) -> Result<FrameCost> {
    let mut swaps = 0u128;
    let mut gas = Vec::new();
    for case in cases {
        let (out, trace) = case.profile(code, "", None)?;
        gas.push(out.gas);
        let n = trace.steps.iter().filter(|(_, op, _)| (0x90..=0x9f).contains(op)).count();
        swaps += 3 * n as u128 * u128::from(case.weight());
    }
    Ok(FrameCost { swaps, gas })
}

// Count the relocated JUMP for each call rather than the destination,
// which may be shared by sites on different branches of the caller.
fn backend_trials(
    c: &Candidate,
    graph: &tarn::graph::Parsed,
    sample: &profile::Sample,
    workload: &[Case],
    trace: bool,
) -> Result<(Vec<Vec<tarn::simplify::Site>>, Option<crate::frame_plan::Stream>)> {
    let plan = fs::read_to_string(c.path.with_extension("plan"))?;
    let facts = fs::read_to_string(c.path.with_extension("facts"))?;
    let reloc = c.path.with_extension("reloc");
    let mut hits = BTreeMap::new();
    let mut size = c.code.len();
    if reloc.exists() {
        let (end, _, calls, _): (usize, Vec<usize>, Vec<(usize, usize)>, Vec<(usize, usize)>) =
            serde_json::from_slice(&fs::read(reloc)?)?;
        // Exclude linked literal data from the last FN's extent while
        // reserving those bytes in the deployment budget.
        size = end.min(size);
        if !workload.is_empty() && !c.path.with_extension("rewrite").exists() {
            let jumps = crate::frame_plan::site_jumps(graph, &plan, &facts, &calls);
            for &site in jumps.values() {
                hits.insert(site, 0u64);
            }
            if !jumps.is_empty() {
                for case in workload {
                    let (_, execution) = case.profile(&c.code, "", None)?;
                    for (pc, op, _) in execution.steps {
                        if op == 0x56 {
                            if let Some(site) = jumps.get(&pc) {
                                let count = hits.get_mut(site).unwrap();
                                *count = count.saturating_add(case.weight());
                            }
                        }
                    }
                }
            }
            if trace {
                eprintln!("IR site hits {hits:?}");
            }
        }
    }
    Ok(crate::frame_plan::backend_plans(
        graph,
        &plan,
        &facts,
        size,
        CODE_LIMIT.saturating_sub(c.code.len() - size),
        &sample.calls,
        workload
            .iter()
            .fold(0u64, |s, c| s.saturating_add(c.weight())),
        &hits,
    ))
}

impl Candidate {
    fn read(path: PathBuf, runs: u64, plan: &ExportPlan) -> Result<Self> {
        let code = bytes(fs::read_to_string(path.with_extension("hex"))?.trim())?;
        let model = fs::read_to_string(path.with_extension("gas"))?;
        let gas = model
            .lines()
            .next()
            .and_then(|s| s.strip_prefix("gas "))
            .ok_or("missing gas model")?
            .parse()?;
        // Structured::hot_cost includes nested turns. A straight-line
        // witness already accounts for every iteration in its gas.
        let price = if path.with_extension("plan").exists() {
            fs::read_to_string(path.with_extension("cost"))?.parse()?
        } else {
            crate::cost(gas, code.len(), &tarn::codegen::Options { runs, ..Default::default() })
        };
        Ok(Self {
            path,
            code,
            gas,
            price,
            plan: plan.clone(),
        })
    }

    // Keep a single objective throughout a competition. The model price
    // survives only for builds without a workload.
    fn measure(&mut self, cases: &[Case]) -> Result<()> {
        self.price = self.execution_price(cases, Rom::load(&self.path)?.as_ref())?;
        Ok(())
    }

    fn measure_once(&mut self, cases: &[Case], prices: &mut Prices) -> Result<()> {
        let rom = Rom::load(&self.path)?;
        let key = (self.code.clone(), rom.as_ref().map(|r| r.code.clone()));
        let price = prices.entry(key).or_insert_with(|| {
            self.execution_price(cases, rom.as_ref()).map_err(told)
        });
        self.price = price.as_ref().copied().map_err(Clone::clone)?;
        Ok(())
    }

    /// Bytes of a table that `Verified.copies` would refuse.
    fn unknown_copy(&self) -> Result<Option<usize>> {
        let rom = Rom::load(&self.path)?;
        Ok(tarn::copies::unknown_copy(&self.code, rom.as_ref().map(Rom::account).as_slice()))
    }

    fn check_unpriced(&self, checks: &[Case]) -> Result<()> {
        if !checks.is_empty() {
            let rom = Rom::load(&self.path)?;
            for case in checks {
                case.measure(&self.code, "", rom.as_ref()).map_err(|e| self.failed(
                    &format!("optimizer candidate {} test '{}' failed in revm", self.path.display(), case.name), &e))?;
            }
        }
        Ok(())
    }

    fn execution_price(&self, cases: &[Case], rom: Option<&Rom>) -> Result<u128> {
        let mut total = 0u128;
        for case in cases {
            let out = case
                .measure(&self.code, "", rom)
                .map_err(|e| self.failed(&format!("test '{}' failed in revm", case.name), &e))?;
            total = total.checked_add(case.cost(out.gas)).ok_or("weighted gas overflow")?;
        }
        Ok(total)
    }

    fn failed(&self, context: &str, error: &dyn std::fmt::Display) -> String {
        let error = within(context, &error.to_string());
        if let Some(out) = self.path.parent() {
            keep::failed(out, &error);
        }
        error
    }

    // On an exact tie retain an ordinary export, including across cascades.
    fn rank(&self) -> (u128, usize, bool) {
        (self.price, self.code.len(), self.plan.form == Form::Refined)
    }

    // Preserve the strict model improvement rule for cascade. With measurements
    // every layout competes on execution gas, then runtime size.
    /// Whether it is taken before `other`, which comes first otherwise.
    fn wins(&self, other: &Self, measured: bool) -> bool {
        self.price < other.price || (measured && self.rank() < other.rank())
    }

    fn publish(&self, dir: &str, name: &str) -> Result<()> {
        Self::publish_plan(&self.path, dir, name, &self.plan)?;
        write_new(Path::new(dir).join(name).with_extension("hex"), evmrun::to_hex(&self.code))?;
        Ok(())
    }

    fn publish_plan(path: &Path, dir: &str, name: &str, plan: &ExportPlan) -> Result<()> {
        fs::create_dir_all(dir)?;
        let dst = Path::new(dir).join(name);
        for ext in [
            "ir", "facts", "gas", "low", "rewrite", "plan", "wit", "rom.hex",
        ] {
            let from = path.with_extension(ext);
            let to = dst.with_extension(ext);
            if from.exists() {
                fs::copy(from, to)?;
            } else if to.exists() {
                fs::remove_file(to)?;
            }
        }
        let creation = dst.with_extension("rom.creation.hex");
        if let Some(rom) = Rom::load(&dst)? {
            write_new(creation, evmrun::to_hex(&rom.init))?;
        } else if creation.exists() {
            fs::remove_file(creation)?;
        }
        plan::Record::of(plan, plan.module())?.save(&dst)
    }
}

/// Put `c` in its place, after those of the same rank.
fn consider(kept: &mut Vec<Candidate>, c: Candidate) {
    if (1..=CODE_LIMIT).contains(&c.code.len()) {
        let at = kept.partition_point(|b| b.rank() <= c.rank());
        kept.insert(at, c);
    }
}

// Compare each caller's exclusive gas after crediting the removed
// calls at their measured per-entry leaf cost. The combined plan still
// has to beat every complete bundle under revm.
#[derive(Default)]
struct Rollback {
    baseline: BTreeMap<String, u64>,
    costs: BTreeMap<String, u64>,
    winners: BTreeMap<String, (i128, Vec<String>)>,
}

impl Rollback {
    fn groups(plan: &str) -> BTreeMap<&str, Vec<&str>> {
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        for pair in plan.split(',') {
            if let Some((_, caller)) = pair.split_once('@') {
                groups.entry(caller).or_default().push(pair);
            }
        }
        groups
    }

    fn record(&mut self, plan: &str, exclusive: &BTreeMap<String, u64>) {
        for (caller, pairs) in Self::groups(plan) {
            let (Some(old), Some(new)) = (self.baseline.get(caller), exclusive.get(caller)) else {
                continue;
            };
            let removed: i128 = pairs
                .iter()
                .map(|p| i128::from(self.costs.get(*p).copied().unwrap_or(0)))
                .sum();
            let delta = i128::from(*new) - i128::from(*old) - removed;
            if delta < 0
                && self
                    .winners
                    .get(caller)
                    .is_none_or(|(best, _)| delta < *best)
            {
                self.winners.insert(
                    caller.into(),
                    (delta, pairs.into_iter().map(String::from).collect()),
                );
            }
        }
    }

    fn probe(&self, plan: &str) -> String {
        let mut pairs = vec![];
        for mut group in Self::groups(plan).into_values().filter(|g| g.len() > 1) {
            group.sort_by_key(|p| self.costs.get(*p).copied().unwrap_or(0));
            group.pop();
            pairs.extend(group);
        }
        pairs.sort_unstable();
        pairs.join(",")
    }

    fn plan(&self) -> String {
        let mut pairs: Vec<_> = self
            .winners
            .values()
            .flat_map(|(_, v)| v)
            .map(String::as_str)
            .collect();
        pairs.sort_unstable();
        pairs.join(",")
    }
}

// An equation timeout can point at the shared export command. Keep each
// caller intact so rollback can still measure its exclusive gas. Restore
// the planner's site order for deduplication and the export cache.
fn split_inline_plan(plan: &str) -> Option<[String; 2]> {
    let groups = Rollback::groups(plan);
    if groups.len() < 2 {
        return None;
    }
    let mut halves = [Vec::new(), Vec::new()];
    let mid = groups.len() / 2;
    for (i, sites) in groups.into_values().enumerate() {
        halves[usize::from(i >= mid)].extend(sites);
    }
    Some(halves.map(|mut sites| {
        sites.sort_unstable();
        sites.join(",")
    }))
}

#[derive(Default)]
struct InlineTrials {
    tried: BTreeSet<String>,
    splits: usize,
}

impl InlineTrials {
    // Share the cap across initial plans, rollback and cold placement.
    // Process parallel results in submission order before scheduling retries.
    fn run<T: Send>(
        &mut self,
        stats: &mut Trials,
        jobs: usize,
        mut pending: Vec<String>,
        label: &str,
        inline: impl Fn(&str) -> Result<T> + Sync,
    ) -> Result<Vec<T>> {
        const MAX_SPLITS: usize = 3;
        let mut accepted = vec![];
        while !pending.is_empty() {
            pending.retain(|p| !p.is_empty() && self.tried.insert(p.clone()));
            let results = parallel(jobs, std::mem::take(&mut pending), |plan| {
                let result = inline(&plan).map_err(told);
                (plan, result)
            });
            for (plan, result) in results {
                println!("  {label} · {plan}");
                match result {
                    Ok(candidate) => {
                        stats.accepted += 1;
                        accepted.push(candidate);
                    }
                    Err(err) => {
                        if !stats.skip(label, err)?.splits() || self.splits == MAX_SPLITS {
                            continue;
                        }
                        if let Some(halves) = split_inline_plan(&plan) {
                            self.splits += 1;
                            pending.extend(halves);
                        }
                    }
                }
            }
        }
        Ok(accepted)
    }
}

// Partition trials interleave Rust work with Lean exports and checks.
// Limit only the Lean sections, even if many Rust workers are active.
struct LeanSlots(Mutex<usize>, Condvar);
struct LeanJob<'a>(&'a LeanSlots);

impl LeanSlots {
    fn acquire(&self) -> LeanJob<'_> {
        let mut free = self.1.wait_while(self.0.lock().unwrap(), |n| *n == 0).unwrap();
        *free -= 1;
        LeanJob(self)
    }
}

impl Drop for LeanJob<'_> {
    fn drop(&mut self) {
        let slots = self.0;
        *slots.0.lock().unwrap() += 1;
        slots.1.notify_one();
    }
}

struct SplitCandidate {
    partition: split::Partition,
    path: PathBuf,
    plan: ExportPlan,
    module: String,
}

// Always retain the bounded object as the first entry. Replaying the
// competition in submission order also gives a deterministic runner-up
// if the generator rejects a layout.
fn split_winner(trials: &[SplitCandidate], runs: u64, weight: u128) -> usize {
    (1..trials.len()).fold(0, |best, i| {
        if trials[i]
            .partition
            .beats(&trials[best].partition, runs, weight)
        {
            i
        } else {
            best
        }
    })
}

// Preserve the three existing frame searches. Also compete whole-bundle
// schedules, including one without hot-frame specialization: removing the
// scratch cursor of a leaf can prevent a profitable cut.
const WIDE_OBJECTS: &str = "--beam 6 --moves 4 --places 32 --lanes 1 --deep-hot 1";

fn split_layouts(graph: &tarn::graph::Parsed, p: &split::Partition, runs: u64, base: &Spec) -> Vec<Spec> {
    let units = || std::iter::once(&graph.graph).chain(graph.bodies.iter().map(|b| &b.graph));
    let counted = units().any(|g| g.loops.iter().any(|l| l.count.is_some()));
    let mut inputs = LayoutInputs::new(graph, counted);
    let mut unique = std::collections::HashSet::new();
    let mut trials = vec![];
    let mut add = |options: &str, hot: &[usize]| {
        let mut spec = base.clone().and(options);
        for id in hot {
            spec = spec.and(&format!("--hot-frame {id}"));
        }
        if unique.insert(inputs.key(&spec)) {
            trials.push(spec);
        }
    };
    let hot = &p.hot;
    add("--simplify 0", hot);
    add("--products 1", hot);
    add("--products 2", hot);
    add("--lanes 1", hot);
    add("--lanes 1 --deep-hot 1", hot);
    // Hot scheduling can remove a cursor needed by a remote call.
    // Try one narrower prefix as well as the full backend capacity.
    if hot.len() > 6 {
        add("--lanes 1 --deep-hot 1", &hot[..6]);
    }
    // On long-lived bundles also compete a deeper stack. Keep the
    // conservative trial above in case a join needs its free window.
    if runs >= 10_000 {
        add(WIDE_OBJECTS, hot);
    }
    add(
        "--hot 1 --beam 4 --moves 5 --cascade 1 --lanes 1 --lazy-mod 1",
        hot,
    );
    add("--beam 6 --moves 5 --read-schedule 1 --entry-cost 1 --keep-spills 1 --static-entries 1 --lanes 1 --lazy-mod 1", &[]);
    if units().any(|g| {
        g.nodes
            .iter()
            .any(|n| matches!(n, tarn::graph::FNode::ASet(..)))
    }) {
        add(
            "--beam 4 --moves 4 --lanes 1 --lazy-mod 1 --forward 1 --static-entries 1",
            &[],
        );
    }
    // One combined schedule for the highest-ranked feasible edit.
    // Expansion keeps the scratch cursor even with hot scheduling.
    let mut combined = true;
    for batch in &p.expand {
        for edit in [1, 4, 2] {
            if tarn::simplify::expand_selected(
                &mut graph.clone(),
                edit,
                &batch.bodies,
                batch.budget,
            )
            .is_none()
            {
                continue;
            }
            let mut flags = format!(
                "--lanes 1 --deep-hot 1 --expand {edit} --budget {}",
                batch.budget
            );
            for id in &batch.bodies {
                flags.push_str(&format!(" --hot-body {id}"));
            }
            add(&flags, hot);
            if combined {
                add(&format!("{flags} --hot 1 --beam 6 --moves 5 --cascade 1 --lazy-mod 1 --read-schedule 1 --static-entries 1"), hot);
                combined = false;
            }
        }
    }
    trials
}

impl Project {
    /// The refusal of a copy at byte `at` of the code at `path`.
    fn unknown_copy(&self, module: &str, path: &Path, at: usize) -> String {
        let why = tarn::site::Site::pc(at).mark(tarn::copies::refusal(at));
        spans::resolve(module, &self.entry, Some(path), &why)
    }

    // Run the complete generator only for a potential winner, whose export is
    // the current one. Its output names are fixed, so change directory inside
    // the child process after imports. Never overwrite the user's proof
    // modules during search.
    fn generate_partition(&self, trial: &SplitCandidate, tmp: &Path) -> Result<()> {
        let module = trial.plan.module();
        let staging = tempfile::tempdir_in(tmp)?;
        let dir = staging.path().to_str().ok_or("invalid trial directory")?;
        Candidate::publish_plan(&trial.path, dir, &self.name, &trial.plan)?;
        trial.partition.bundle.publish(self, dir, module)?;
        let request = worker::Request {
            module,
            entry: &self.lean_entry(module)?,
            base: &self.name,
            bundle: Some(&trial.partition.bundle),
            limit: self.proof_limit(),
            mode: "bundle",
            split: true,
            tree: false,
            rom: None,
        };
        let run = || request.trial(self.workers.as_ref(), Path::new("."), staging.path());
        if trial.plan.rival { capacity::within(self.trial_memory, run) } else { run() }
    }

    #[allow(clippy::too_many_arguments)]
    fn choose_partition(
        &self,
        stats: &mut Trials,
        mut best: split::Partition,
        fast: bool,
        path: PathBuf,
        tmp: tempfile::TempDir,
        runs: u64,
        (plain, main): (&ExportPlan, &str),
    ) -> Result<Ranking> {
        // Relocatable objects are scheduled by gas alone. Price deployment
        // after linking, sharing codegen across runs.
        let base = Spec::new(most(Some(work(path.parent().ok_or("a layout without a directory")?)?)))
            .and(&format!("--turns {MODEL_TURNS} {BOUNDED_OBJECTS} {INLINE_OBJECTS}"));
        let cases = self.workload("Export")?;
        let weight = cases.iter().map(|case| u128::from(case.weight())).sum();
        let library = cache::Key::library(self)?;
        let layout_cache = (!self.no_cache).then_some(&library);
        let project = self.plan_key()?;
        let prior = best.hits.clone();
        let lean = LeanSlots(Mutex::new(if plain.rival { 1 } else { self.jobs.min(2) }), Condvar::new());
        let trial = |plan: &ExportPlan, module: &str, spec: Spec| -> Result<SplitCandidate> {
            let out = tempfile::tempdir_in(tmp.path())?.keep();
            cache::layout(&Job::new(format!("{module}.graph"), &out, spec), layout_cache)?;
            let path = out.join("code");
            let objects = fs::read(path.with_extension("obj"))?;
            let partition =
                split::partition(&path, &objects, self, module, runs, false, Some(&prior))?;
            Ok(SplitCandidate {
                partition,
                path,
                plan: plan.clone(),
                module: module.to_owned(),
            })
        };
        let inline = |placement: &str| -> Result<SplitCandidate> {
            let plan = plain.with(Form::placed(placement));
            let module = {
                let _job = lean.acquire();
                self.trial_export(&plan, &project)?
            };
            trial(&plan, &module, base.clone().and("--simplify 0"))
        };
        let joint = best.joint.take();
        let mut plans = std::mem::take(&mut best.plans);
        let mut rollback = Rollback {
            baseline: best.exclusive.clone(),
            costs: best.leaf_cost.clone(),
            ..Default::default()
        };
        let mut trials = vec![SplitCandidate {
            partition: best,
            path,
            plan: plain.clone(),
            module: main.into(),
        }];
        let mut search = InlineTrials::default();
        let mut accepted = String::new();
        // Probe each multi-leaf caller and recombine the measured subsets.
        for stage in 0..3 {
            let (label, pending) = match stage {
                0 => ("Inline trial", std::mem::take(&mut plans)),
                1 => ("Per-caller rollback", vec![rollback.probe(&accepted)]),
                _ => ("Per-caller rollback", vec![rollback.plan()]),
            };
            for candidate in search.run(stats, self.opt_jobs, pending, label, &inline)? {
                let plan = candidate.plan.form.placement();
                if plan.split(',').count() > accepted.split_terminator(',').count() {
                    accepted = plan.to_owned();
                }
                rollback.record(plan, &candidate.partition.exclusive);
                trials.push(candidate);
            }
        }
        // Always compete the original export too. A frame which wins
        // before unrolling can lose after it. Never mix frame IDs, graph
        // side files or rewrite certificates between placements.
        let winner = split_winner(&trials, runs, weight);
        let mut finalists = vec![0];
        if winner != 0 {
            finalists.push(winner);
        }
        if let Some(plan) = joint {
            for candidate in search.run(
                stats,
                self.opt_jobs,
                vec![plan],
                "Cold split inline trial",
                &inline,
            )? {
                finalists.push(trials.len());
                trials.push(candidate);
            }
        }
        if !fast {
            for index in finalists {
                let seed = &trials[index];
                if !cases.is_empty() && seed.partition.hot.is_empty() {
                    continue;
                }
                let module = &seed.module;
                let graph = crate::read_graph(&format!("{module}.graph"));
                let layouts = split_layouts(&graph, &seed.partition, runs, &base);
                println!(
                    "  Split {} · {} distinct layouts · hot frames {:?}",
                    if cases.is_empty() { "static" } else { "PGO" },
                    layouts.len(),
                    seed.partition.hot
                );
                let results = parallel(self.opt_jobs, layouts, |spec| {
                    let flags = spec.to_string();
                    (flags, trial(&seed.plan, module, spec).map_err(told))
                });
                for (flags, result) in results {
                    if let Some((_, edit)) = flags.split_once("--expand ") {
                        println!("  Bundle --expand {edit}");
                    }
                    if let Some(candidate) = stats.record("split layout", result)? {
                        if !candidate
                            .partition
                            .beats(&trials[0].partition, runs, weight)
                        {
                            continue;
                        }
                        trials.push(candidate);
                    }
                }
            }
        }
        if self.workers.is_none() {
            lake(&["build", "+Tarn.Gen.GenBundle"])?;
        }
        let report = Report { initial: trials[0].partition.price, ..Default::default() };
        let mut layouts = std::collections::VecDeque::new();
        while !trials.is_empty() {
            layouts.push_back(Layout::Split(trials.remove(split_winner(&trials, runs, weight))));
        }
        Ok(Ranking { layouts, report, tmp })
    }

    /// Build the cheapest layout into `dir`, with no proof of it.
    pub(super) fn build(&self, fast: bool, runs: u64, dir: &str) -> Result<Vec<u8>> {
        self.building(fast, |stats| if dir == "../out" {
            self.build_out(fast, runs, false, stats)
        } else {
            self.build_aside(fast, runs, dir, stats)
        })
    }

    /// Build into `out/` the cheapest layout that has a proof, and check it.
    pub(super) fn build_proved(&self, fast: bool, runs: u64) -> Result<Vec<u8>> {
        self.building(fast, |stats| self.build_out(fast, runs, true, stats))
    }

    fn building(&self, fast: bool, build: impl FnOnce(&mut Trials) -> Result<Vec<u8>>) -> Result<Vec<u8>> {
        if let Some(line) = self.ranking().filter(|_| !fast) {
            eprintln!("{line}");
        }
        let mut stats = Trials { strict: self.strict_trials, ..Default::default() };
        let result = build(&mut stats);
        stats.report();
        result
    }

    /// The layouts to deploy or, where there is none and `--allow-oversize`
    /// says so, those over the EIP-170 limit to look at.
    fn lay_out(&self, fast: bool, runs: u64, stats: &mut Trials, start: std::time::Instant) -> Result<Ranking> {
        let _phase = crate::Phase::start("Rust layout");
        match self.compete(fast, runs, stats, start) {
            // A bug, a failed test or a mistake in the manifest stays one.
            Err(e) if self.allow_oversize && !e.is::<diag::Failure>() && fatal(&e.to_string()).is_none() => {
                self.oversize(fast, runs, stats, start, e)
            }
            done => done,
        }
    }

    /// One runtime with every frame in it, by the ordinary flags of the search.
    /// It is never split, and `why` stands where it would fit the limit after
    /// all: then something else is wrong.
    fn oversize(&self, fast: bool, runs: u64, stats: &mut Trials, start: std::time::Instant, why: Box<dyn std::error::Error>) -> Result<Ranking> {
        let library = (!self.no_cache).then(|| cache::Key::library(self)).transpose()?;
        let tmp = tempfile::tempdir_in(".")?;
        let workload = if fast { vec![] } else { self.workload("Export")? };
        let flags: Vec<_> = DEV.iter().map(|flags| (flags, false)).chain(DEV.iter().map(|flags| (flags, true)))
            .chain(SEARCH.iter().chain([&CASCADE]).filter(|_| !fast).map(|flags| (flags, true))).collect();
        let layout = |(i, (flags, bounded)): (usize, (&&str, bool))| {
            let out = tmp.path().join(format!("oversize-{i}"));
            let mut spec = Spec::new(most(None)).and(&format!("--runs {runs} --turns {MODEL_TURNS} --allow-oversize 1 {flags}"));
            if self.build.external_rom {
                spec = spec.and("--external-rom 1");
            }
            if bounded {
                spec = spec.with(BOUNDED_JOINS.iter().chain(FIXED_SHAPES).copied());
            }
            cache::layout(&Job::new("Export.graph", &out, spec), library.as_ref())?;
            Candidate::read(out.join("code"), runs, &self.plan(Form::Plain))
        };
        let (mut kept, mut last) = (Vec::<Candidate>::new(), String::new());
        let made = parallel(self.opt_jobs, flags.iter().copied().enumerate().collect(), |job| layout(job).map_err(told));
        for candidate in made {
            let Some(mut candidate) = stats.record("oversize layout", candidate.inspect_err(|e| last = plain(e)))? else { continue };
            if candidate.code.len() <= CODE_LIMIT || candidate.unknown_copy()?.is_some() {
                continue;
            }
            if !workload.is_empty() {
                if let Err(e) = candidate.measure(&workload) {
                    stats.unmeasured("oversize layout", &e.to_string())?;
                    continue;
                }
            }
            let at = kept.partition_point(|b| b.rank() <= candidate.rank());
            kept.insert(at, candidate);
        }
        if kept.is_empty() {
            return Err(if last.is_empty() { why } else { format!("{why}\nWith --allow-oversize: {last}").into() });
        };
        let report = Report { how: described(fast, runs, start), cases: workload, passed: stats.accepted, ..Default::default() };
        Ok(Ranking { layouts: kept.into_iter().map(Layout::Whole).collect(), report, tmp })
    }

    // The plain export is made. It is part of the time since `start`.
    fn compete(&self, fast: bool, runs: u64, stats: &mut Trials, start: std::time::Instant) -> Result<Ranking> {
        // The last of the manifest that a trial would trip over.
        self.resolve_cases("Export").map_err(|e| diag::Failure::new(diag::Class::Config, e.to_string()))?;
        let mut plan = self.plan(Form::Plain);
        if plan.set == FrameSet::Discover && self.build.can_split() {
            let graph = crate::read_graph("Export.graph");
            let names = spans::frames("Export", &graph)?;
            let large = names.iter().filter(|n| *n != "-").count() > BUNDLE_FRAMES;
            if let Some(stages) = crate::frame_plan::regions(&graph, &names, large) {
                let selected = stages.into_iter().map(str::to_owned).collect::<Vec<_>>();
                plan.set = FrameSet::of(Some(&selected));
                // The search key covers the discovery graph. Record the
                // selected export too, so a warm build can replay the winner.
                let module = self.export(&plan)?;
                reuse::note(&self.plans, &plan, &Ok(module.to_owned()));
            }
        }
        self.compete_in(&plan, "Export", fast, runs, stats, start)
    }

    /// Start as a bundle where the plain export of one set has many frames.
    /// None where the ordinary search of that set has to run, since its object
    /// fits or no cut was found.
    fn bundle_first(&self, module: &str, fast: bool, runs: u64, stats: &mut Trials, tmp: &Path) -> Result<Option<(split::Partition, PathBuf)>> {
        let frames = fs::read_to_string(format!("{module}.frames"))?.lines().count();
        let input = format!("{module}.graph");
        if !self.build.can_split() || frames <= BUNDLE_FRAMES || !crate::read_graph(&input).graph.has_arrays() {
            return Ok(None);
        }
        let library = (!self.no_cache).then(|| cache::Key::library(self)).transpose()?;
        let mut seeds = vec![("bounded", "--simplify 0".to_owned())];
        let mut limit = most(None);
        while let Some((label, extra)) = seeds.pop() {
            let out = tmp.join(label);
            let spec = Spec::new(limit).and(&format!("--turns {MODEL_TURNS} {BOUNDED_OBJECTS} {extra}"));
            let path = out.join("code");
            let layout = cache::layout(&Job::new(&input, &out, spec), library.as_ref()).and_then(|_| {
                path.with_extension("obj").exists().then_some(()).ok_or_else(|| refusal("layout", "objects", "no layout object").into())
            });
            if stats.record("bounded layout", layout)?.is_none() {
                // Some loops need the non-branching turn layout.
                if label == "bounded" {
                    seeds.push(("linear", format!("{FAST} --turn-jumps 0 --places 32")));
                }
                continue;
            }
            limit = most(Some(work(&out)?));
            let objects = fs::read(path.with_extension("obj"))?;
            if !self.build.exceeds(&path, &objects)? {
                break;
            }
            let partition = split::partition(&path, &objects, self, module, runs, !fast, None);
            if let Some(bundle) = stats.record("bounded partition", partition)? {
                return Ok(Some((bundle, path)));
            }
            if label == "bounded" || label == "linear" {
                let pilot = split::pilot_hot(&path, &objects, self, module, runs);
                if let Some(hot) = stats.record("split profile", pilot)? {
                    if !hot.is_empty() {
                        println!("  Profiling only · hot frames {hot:?}");
                        let mut flags = format!("{INLINE_OBJECTS} --lanes 1 --deep-hot 1");
                        for id in hot {
                            flags.push_str(&format!(" --hot-frame {id}"));
                        }
                        seeds.push(("hot", flags));
                    }
                }
            }
        }
        Ok(None)
    }

    /// The layouts of one set of frames, that of the plain export `set`, whose
    /// files are at `main`. A
    /// bundle found first ends this search and says nothing of another set:
    /// the count of frames is of this one alone.
    fn compete_in(&self, set: &ExportPlan, main: &str, fast: bool, runs: u64, stats: &mut Trials, start: std::time::Instant) -> Result<Ranking> {
        let library = (!self.no_cache).then(|| cache::Key::library(self)).transpose()?;
        let layout_cache = library.as_ref();
        let mut forms = vec![(set.clone(), main.to_owned())];
        let names = fs::read_to_string(format!("{main}.frames"))?;
        let diag = env::var("TARN_OPT_DIAG").as_deref() == Ok("1");
        let trace = env::var_os("TARN_BUILD_TRACE").is_some();

        // Low-level compilation may exit on a layout failure. Run each
        // search independently and retain the complete winning proof input.
        let tmp = tempfile::tempdir_in(".")?;
        // Try relocatable frames first where there are many. Only take this
        // shortcut if the resulting object actually needs partitioning.
        if let Some((bundle, path)) = self.bundle_first(main, fast, runs, stats, tmp.path())? {
            return self.choose_partition(stats, bundle, fast, path, tmp, runs, (set, main));
        }
        // By `Scope::bounded`.
        let mut kept = [Kept::default(), Kept::default()];
        let workload = if fast { Vec::new() } else { self.workload("Export")? };
        let checks = self.strict_checks("Export", workload.len())?;
        let measured = !workload.is_empty();
        let mut measured_count = 0;
        let mut rejected = None;
        let mut oversized = None;
        let mut failure = String::new();
        let mut unknown_copy = None;
        let mut failed_module = main.to_owned();
        // Run the original forms first, retaining them on exact ties.
        let compete = measured
            && !set.rival
            && (self.build.refine
                || fs::read_to_string(format!("{main}.source"))?
                    .lines()
                    .any(|line| line.split_whitespace().nth(1) == Some("impl")));
        if compete {
            let plan = set.with(Form::Refined);
            let refined = self.export(&plan).map(String::from).map_err(told);
            reuse::note(&self.plans, &plan, &refined);
            if stats.record("library refinement", refined)?.is_some() {
                let module = plan.module().to_owned();
                forms.insert(0, (plan, module));
            }
        }
        let mut scores = [None, None];
        let mut export_work = None;
        while let Some((plan, module)) = forms.pop() {
            let (module, shown) = (&module[..], plan.module());
            // Permuting multiple wide loop states can dominate every
            // search. Use the backend's fixed source ordering in that case.
            let graph = crate::read_graph(&format!("{module}.graph"));
            let loops: Vec<_> = std::iter::once(&graph.graph)
                .chain(graph.bodies.iter().map(|b| &b.graph))
                .flat_map(|g| &g.loops)
                .filter(|lp| lp.count.is_some())
                .collect();
            // Each array contributes its base and length after lowering.
            let wide = loops.len() > 1
                && loops
                    .iter()
                    .any(|lp| lp.init.len() + 2 * lp.ainit.len() >= 5);
            // Each precompile emits a status and an output projection. Multiple
            // calls keep wide argument lists live through the layout search.
            let many_calls = std::iter::once(&graph.graph)
                .chain(graph.bodies.iter().map(|b| &b.graph))
                .any(|g| {
                    g.nodes
                        .iter()
                        .filter(|n| matches!(n, tarn::graph::FNode::Pre(..)))
                        .count()
                        > 2
                });
            let mut inputs = LayoutInputs::new(&graph, !loops.is_empty());
            let mut representatives = HashMap::new();
            let mut layouts = HashMap::new();
            let mut prices = HashMap::new();
            let mut skipped = 0;
            let mut baseline = None;
            let mut sample = None;
            let scalar = loops.is_empty()
                && !graph.graph.has_arrays()
                && names.is_empty()
                && module == main;
            // By `Scope::bounded` too.
            let mut found = [Found::new(), Found::new()];
            // The work of the development's layout, by which others are limited.
            let mut first_work = None;
            let mut normal = None;
            let mut packed = None;
            // Neither search is better everywhere. The full one comes first and
            // wins ties, as its trials do among themselves.
            let full = Scope::full(&graph, !loops.is_empty(), measured, self.build.external_rom, inputs.eligible);
            let mut trials = [full, Scope::BOUNDED].into_iter().flat_map(|scope| scope.trials(measured)).enumerate().peekable();
            // DEV decides whether to retry and the first structured layout
            // supplies profiling data. Freeze that profile before batching
            // the seed search, then freeze the seed for edits 1 through 6.
            // Edit 7 needs the measured results of edits 2, 3 and 4.
            while let Some(&(first, Trial { scope: searching, dev: developing, mode: phase, .. })) = trials.peek() {
                let mut batch = vec![];
                let mut pending = vec![];
                let limit = most(first_work);
                // With --fast one layout is enough, by whichever search.
                let enough = fast && found.iter().any(|found| found.dev_built);
                let Found { seed, group, motion, static_unroll, dev_built, row } = &mut found[usize::from(searching.bounded)];
                while let Some(&(i, trial)) = trials.peek() {
                    let Trial { scope, dev, base, mode } = trial;
                    if i != first
                        && (developing || scope != searching
                            || (phase == 0 && mode != 0)
                            // Only combined seeds with counted loops read
                            // the baseline profile. Wait at that boundary.
                            || (phase == 0 && baseline.is_none() && !loops.is_empty()
                                && COMBINED.contains(&base))
                            || mode == 7)
                    {
                        break;
                    }
                    trials.next();
                    if *row >= GIVE_UP { continue; }
                    let mut flags = base.to_owned();
                    if scope.wide_switch && i == 0 {
                        flags = format!("{FACTORED} --beam 1 --moves 3 --swap 6 --again 0");
                    }
                    if scope.wide_switch && *dev_built && !dev && mode == 0 && !base.contains("--factor") && !base.contains("--frame-order") {
                        continue;
                    }
                    if scope.factor && flags.contains("--frame-order") { flags.push_str(" --factor 1"); }
                    if mode == 8 {
                        let Some(extra) = static_unroll.take() else {
                            continue;
                        };
                        flags = extra;
                    } else if mode != 0 {
                        if seed.0 == u128::MAX || !tarn::simplify::eligible(&graph) {
                            continue;
                        }
                        let budget = INLINE_LIMIT.saturating_sub(seed.1);
                        let nodes = || {
                            std::iter::once(&graph.graph)
                                .chain(graph.bodies.iter().map(|b| &b.graph))
                                .flat_map(|g| &g.nodes)
                        };
                        use tarn::graph::FNode::*;
                        // At most one extra layout. Only compose edits that
                        // individually saved gas on this form and seed.
                        let edit = if mode == 7 {
                            if *motion >= seed.0 || group.0 >= seed.0 {
                                continue;
                            }
                            30 + group.2
                        } else {
                            mode
                        };
                        match edit {
                            5 if nodes().any(|n| matches!(n, ASet(..)))
                                && nodes().any(|n| matches!(n, AGet(..))) =>
                            {
                                flags = format!("{} --forward 1", seed.2)
                            }
                            6 if nodes().any(|n| {
                                matches!(n, ALit(_) | WDiv(..) | WMul(..) | ShlBy(..) | ShrBy(..))
                            }) =>
                            {
                                flags = format!("{} --reduce-words 1", seed.2)
                            }
                            1..=4 | 32 | 34 if !loops.is_empty() => {
                                let hot = hot_bodies(&graph, sample.as_ref());
                                let mut expanded = graph.clone();
                                if tarn::simplify::expand(&mut expanded, edit, &hot, budget)
                                    .is_none()
                                {
                                    continue;
                                }
                                flags = format!("{} --expand {edit} --budget {budget}", seed.2);
                                if edit == 1
                                    && !flags.contains("--static-entries")
                                    && exposes_stores(&graph, &expanded)
                                {
                                    *static_unroll = Some(format!("{flags} --static-entries 1"));
                                }
                            }
                            _ => continue,
                        }
                    }
                    let flags = flags.as_str();
                    if (dev && *dev_built) || (!dev && fast) || enough {
                        continue;
                    }
                    let combined = mode != 0 || COMBINED.contains(&flags);
                    if mode == 0 && combined && scalar {
                        continue;
                    }
                    let out = tmp.path().join(format!("{shown}-{i}"));
                    let mut spec = Spec::new(limit).and(&format!("--runs {runs} --turns {MODEL_TURNS} {flags}"));
                    if self.build.external_rom {
                        spec = spec.and("--external-rom 1");
                    }
                    if combined {
                        for body in hot_bodies(&graph, sample.as_ref().filter(|_| measured)) {
                            spec = spec.and(&format!("--hot-body {body}"));
                        }
                    }
                    spec = spec.with(scope.width(wide, many_calls, dev, flags));
                    let id = *representatives.entry(inputs.key(&spec)).or_insert_with(|| {
                        pending.push((i, Job::new(format!("{module}.graph"), out, spec)));
                        i
                    });
                    skipped += usize::from(id != i);
                    batch.push((i, trial, flags.to_owned(), id));
                }
                // Replay every logical trial, including refusals, in input
                // order. Its own flags still decide seed and cascade ties.
                // One after a search has given up is not in the replay, so
                // whether it still ran, beside others, changes nothing.
                let past = Mutex::new(vec![None; pending.len()]);
                let before = *row;
                layouts.extend(parallel(self.opt_jobs, pending.into_iter().enumerate().collect(), |(n, (i, job))| {
                    if gives_up(before, &past.lock().unwrap()[..n]) {
                        return (i, (job.out, (Default::default(), Err("not tried".into()))));
                    }
                    let (elapsed, result) = run_layout(&job, layout_cache);
                    past.lock().unwrap()[n] = Some(result.as_ref().is_err_and(|e| past_limit(e).is_some()));
                    (i, (job.out, (elapsed, result)))
                }));
                for (i, trial, flags, id) in batch {
                    if *row >= GIVE_UP { continue; }
                    let Trial { scope, dev, base, mode } = trial;
                    let (out, (elapsed, result)) = &layouts[&id];
                    let combined = mode != 0 || COMBINED.contains(&flags.as_str());
                    // A duplicate replays its representative without another attempt.
                    let log = match result {
                        Ok(log) => log,
                        Err(e) => {
                            if i == id {
                                let name = if scope.bounded { "bounded" } else { "full" };
                                let past = past_limit(e).is_some();
                                *row = if past { *row + 1 } else { 0 };
                                stats.skip(&if past { format!("{shown} {name} [{flags}]") } else { "layout".into() }, spans::resolve(module, &self.entry, None, e))?;
                                if *row >= GIVE_UP {
                                    eprintln!("Ending the {name} search of {shown}: {GIVE_UP} trials in a row ran past their limit");
                                }
                            }
                            failed_module = module.to_owned();
                            // Keep source diagnosis and stack hints free of JSON escaping.
                            failure = e.lines().map(|line| {
                                match TrialDiagnostic::parse(line) {
                                    Some(Ok(diag)) => diag.detail,
                                    _ => line.to_owned(),
                                }
                            }).collect::<Vec<_>>().join("\n");
                            continue;
                        }
                    };
                    if i == id { *row = 0; }
                    if diag {
                        let mut counts = BTreeMap::new();
                        for line in String::from_utf8_lossy(log).lines().filter_map(|s| s.strip_prefix("opt switch=")) {
                            if let Some((_, info)) = line.split_once(' ') { *counts.entry(info.to_owned()).or_insert(0) += 1; }
                        }
                        for (info, count) in counts { eprintln!("opt trial={i} attempts={count} {info}"); }
                    }
                    let mut emitted = false;
                    let mut refused = "no-output";
                    let mut usable = false;
                    let mut failed = false;
                    for stem in ["code", "code-loop"] {
                        let path = out.join(stem);
                        if let Ok(meta) = path.with_extension("obj").metadata() {
                            emitted = true;
                            refused = "not-measured-here";
                            oversized = Some(meta.len() as usize);
                            *dev_built |= dev;
                            continue;
                        }
                        if path.with_extension("hex").exists() {
                            emitted = true;
                            if self.build.external_rom && !path.with_extension("rom.hex").exists() {
                                refused = "format";
                                failure =
                                    "external_rom requires a live literal array lookup".into();
                                continue;
                            }
                            let mut candidate = Candidate::read(path, runs, &plan)?;
                            let limit = if mode == 0 { CODE_LIMIT } else { INLINE_LIMIT };
                            if self.build.exceeds(&candidate.path, &candidate.code)? {
                                refused = "size";
                                oversized = Some(candidate.code.len());
                                *dev_built |= dev;
                                continue;
                            }
                            if !(1..=limit).contains(&candidate.code.len()) {
                                refused = "size";
                                failed_module = module.to_owned();
                                failure = format!(
                                    "invalid runtime size ({} bytes)",
                                    candidate.code.len()
                                );
                                continue;
                            }
                            if let Some(at) = candidate.unknown_copy()? {
                                refused = "format";
                                unknown_copy = Some(self.unknown_copy(module, &candidate.path, at));
                                continue;
                            }
                            candidate.check_unpriced(&checks)?;
                            if measured {
                                if let Err(e) = candidate.measure_once(&workload, &mut prices) {
                                    let e = e.to_string();
                                    if (i == id && !failed) || fatal(&e).is_some() {
                                        stats.unmeasured(&format!("optimizer candidate {shown} [{flags}]"), &e)?;
                                        failed = true;
                                    }
                                    if strict_candidates() {
                                        return Err(format!("optimizer candidate {shown} [{flags}] failed: {}", plain(&e)).into());
                                    }
                                    rejected = Some(e);
                                    continue;
                                }
                            }
                            usable = true;
                            if measured {
                                // Compare like-for-like on the same export. If the
                                // reference failed, never guess a SWAP improvement.
                                if flags == PACKED {
                                    packed = Some(frame_cost(&candidate.code, &workload)?);
                                } else if flags == FACTORED || (scope.orders && !scope.factor && flags == CASCADE) {
                                    let cost = frame_cost(&candidate.code, &workload)?;
                                    if packed.as_ref().is_some_and(|p| !cost.no_slower_than(p)) {
                                        continue;
                                    }
                                    normal = Some(cost);
                                } else if flags.contains("--frame-order") {
                                    let Some(prior) = &normal else { continue };
                                    let cost = frame_cost(&candidate.code, &workload)?;
                                    if trace {
                                        eprintln!("{flags} · weighted SWAP gas {} → {}", prior.swaps, cost.swaps);
                                    }
                                    if !cost.improves_order(prior) { continue; }
                                }
                                if mode == 0
                                    && (combined || (scalar && flags.starts_with("--hot 1")))
                                {
                                    *seed = (*seed).min((candidate.price, candidate.code.len(), base));
                                }
                                if matches!(mode, 2 | 4) {
                                    *group = (*group).min((candidate.price, candidate.code.len(), mode));
                                } else if mode == 3 {
                                    *motion = (*motion).min(candidate.price);
                                }
                                let score = &mut scores[usize::from(plan.form == Form::Refined)];
                                let key = (candidate.price, candidate.code.len());
                                *score = Some(score.map_or(key, |prev| key.min(prev)));
                                measured_count += 1;
                            }
                            if trace {
                                let inside =
                                    std::fs::read_to_string(candidate.path.with_extension("facts"))
                                        .map(|facts| {
                                            facts
                                                .lines()
                                                .filter(|line| {
                                                    line.starts_with("A ")
                                                        && line.split_whitespace().nth(3)
                                                            == Some("inside")
                                                })
                                                .count()
                                        })
                                        .unwrap_or_default();
                                eprintln!(
                                    "{shown}-{i} {:?} · {} B · price {} · inside {inside} · {flags}",
                                    elapsed,
                                    candidate.code.len(),
                                    candidate.price
                                );
                            }
                            if !fast
                                && baseline.is_none()
                                && candidate.path.with_extension("plan").exists()
                            {
                                baseline = Some(candidate.code.len());
                                if let Some(s) = stats.record("layout profile", profile::sample(
                                    &candidate.path,
                                    &candidate.code,
                                    &workload,
                                    INLINE_LIMIT,
                                ))? {
                                    if trace {
                                        eprintln!(
                                            "Frame calls {:?} · loop gas {:?} · cascade {:?}",
                                            s.calls, s.gas, s.cascade
                                        );
                                    }
                                    sample = Some(s);
                                }
                            }
                            *dev_built |= dev;
                            if dev && first_work.is_none() {
                                first_work = Some(work(out)?);
                                if module == main { export_work = first_work; }
                            }
                            // A combined trial may add options after cascade.
                            let kept = &mut kept[usize::from(scope.bounded)];
                            consider(if flags.contains("--cascade 1") { &mut kept.cascade } else { &mut kept.best }, candidate);
                        }
                    }
                    // A successful subprocess can still report only refusals
                    // or produce an oversized object for a later split.
                    if i == id && !failed {
                        if usable {
                            stats.accepted += 1;
                        } else {
                            // An object is linked and measured by the split later.
                            let stage = if refused == "not-measured-here" { "bundle" } else { "layout" };
                            stats.expected_skip(&format!("{stage}/{refused}"));
                            keep::failed(out, &refusal(stage, refused, &failure));
                        }
                    }
                    if !emitted {
                        failed_module = module.to_owned();
                        failure = String::from_utf8_lossy(log).into_owned();
                    }
                }
            }
            if trace {
                eprintln!("{shown} · {} distinct layouts · {skipped} duplicate codegens skipped · {} distinct measurements", layouts.len(), prices.len());
            }
            let Kept { best, cascade } = &mut kept[0];
            let eligible = module == main
                && !fast
                && !self.build.external_rom
                && tarn::simplify::backend_supported(&graph)
                && !fs::read_to_string(format!("{main}.graph"))?
                    .lines()
                    .any(|s| ["DYNAMIC_RETURN", "PAIR_RETURN", "RAW_RETURN"].iter().any(|kind| s.starts_with(kind)));
            let backend = eligible && sample.is_some();
            if eligible {
                let mut plans = vec![vec![]];
                let mut stream = None;
                if let (Some(c), Some(profile)) =
                    (cascade.first().or(best.first()), sample.as_ref())
                {
                    if c.path.with_extension("plan").exists() {
                        let (ordinary, suffix) = backend_trials(c, &graph, profile, &workload, trace)?;
                        plans.extend(ordinary);
                        stream = suffix;
                    }
                }
                // Probe a single site before growing the set. A loss larger
                // than the remaining call overhead indicates a layout change
                // (e.g. a shared jump table became separate switch trees).
                let mut declined = Vec::new();
                let base_price = cascade
                    .iter()
                    .chain(best.iter())
                    .map(|c| c.price)
                    .min()
                    .unwrap_or(u128::MAX);
                let mut seed = vec![];
                let mut i = 0;
                let mut linked = false;
                loop {
                    let refining = i >= plans.len();
                    let suffix;
                    let sites = if refining {
                        let size = cascade.first().or(best.first()).map_or(0, |c| c.code.len());
                        let Some(next) = stream.as_mut().and_then(|s| s.next(&seed, CODE_LIMIT.saturating_sub(size), linked)) else { break };
                        suffix = next;
                        &suffix
                    } else {
                        &plans[i]
                    };
                    i += 1;
                    linked = false;
                    let miss = |reason: &str| {
                        if diag { eprintln!("opt inline={i} sites={} reason={reason}", sites.len()); }
                    };
                    if !refining && declined
                        .iter()
                        .any(|prefix: &Vec<_>| sites.starts_with(prefix))
                    {
                        miss("unprofitable-prefix");
                        continue;
                    }
                    let Some((text, proof, specialize)) = tarn::simplify::inline_layout(&graph, sites, true)
                    else {
                        miss("no-applicable-edit");
                        continue;
                    };
                    let input = tmp.path().join(format!("inline-{i}.graph"));
                    let out = tmp.path().join(format!("inline-{i}"));
                    write_new(&input, text)?;
                    let mut spec = Spec::new(most(first_work)).and(&format!(
                        "--runs {runs} --turns {MODEL_TURNS} --hot 1 --cascade 1 --beam 3 --moves 3 --swap 6 --again 0"));
                    if full.wide_switch || specialize { spec = spec.and("--factor 1"); }
                    if full.orders {
                        spec = spec.and(if full.wide_switch { "--frame-order 2" } else { "--frame-order 3" });
                    }
                    if let Err(e) = cache::layout(&Job::new(input, &out, spec), layout_cache) {
                        stats.skip("IR layout", e)?;
                        miss("layout-failed");
                        continue;
                    }
                    let path = out.join("code");
                    if !path.with_extension("hex").exists() {
                        stats.expected_skip("IR/no-linked-runtime");
                        miss("no-linked-runtime");
                        if !sites.is_empty() && path.with_extension("obj").exists() {
                            declined.push(sites.clone());
                        }
                        continue;
                    }
                    // Only the structured proof format consumes EDIT records.
                    if !path.with_extension("plan").exists() {
                        stats.expected_skip("IR/no-structured-plan");
                        miss("no-structured-plan");
                        continue;
                    }
                    let mut candidate = Candidate::read(path, runs, &plan)?;
                    if !(1..=CODE_LIMIT).contains(&candidate.code.len())
                        || self.build.exceeds(&candidate.path, &candidate.code)?
                    {
                        stats.expected_skip("IR/size-limit");
                        miss("size-limit");
                        continue;
                    }
                    if candidate.unknown_copy()?.is_some() {
                        stats.expected_skip("IR/copies");
                        miss("copies");
                        continue;
                    }
                    linked = true;
                    candidate.check_unpriced(&checks)?;
                    if measured {
                        if let Err(e) = candidate.measure_once(&workload, &mut prices) {
                            let e = e.to_string();
                            stats.unmeasured(&format!("IR optimizer candidate {sites:?}"), &e)?;
                            if strict_candidates() {
                                return Err(plain(&e).into());
                            }
                            miss("workload-failed");
                            rejected = Some(e);
                            continue;
                        }
                        if candidate.price > base_price { miss("more-expensive"); }
                        if !sites.is_empty()
                            && candidate.price > base_price.saturating_add(base_price / 20)
                        {
                            declined.push(sites.clone());
                        }
                        let score = (candidate.price, candidate.code.len());
                        scores[0] = Some(scores[0].map_or(score, |prev| score.min(prev)));
                        measured_count += 1;
                    }
                    stats.accepted += 1;
                    let file = candidate.path.with_extension("rewrite");
                    let post = if file.exists() {
                        fs::read_to_string(&file)?
                    } else {
                        String::new()
                    };
                    if trace {
                        eprintln!(
                            "IR sites {sites:?} · PrefixMul {} · {} B · price {}",
                            proof
                                .lines()
                                .filter(|l| l.starts_with("SITE ") && l.ends_with(" 6 0"))
                                .count(),
                            candidate.code.len(),
                            candidate.price
                        );
                    }
                    write_new(file, proof + &post)?;
                    if !refining && cascade.first().is_none_or(|prev| candidate.rank() < prev.rank()) {
                        seed = sites.clone();
                    }
                    consider(cascade, candidate);
                }
            }
            if module == main && !fast && (!backend || names.is_empty()) {
                // The expanded form competes first. With no explicit frames,
                // try sharing repeated local arithmetic in a second export.
                let budget = INLINE_LIMIT.saturating_sub(baseline.unwrap_or(INLINE_LIMIT));
                let placed = if names.is_empty() {
                    crate::frame_plan::outline(&fs::read_to_string(format!("{main}.source"))?)
                } else {
                    let mut frames: Vec<_> = names.split_whitespace().collect();
                    if graph.graph.has_arrays() {
                        frames = split::array_names(&graph, &frames);
                    }
                    crate::frame_plan::guided(
                        &graph,
                        &frames,
                        budget,
                        MODEL_TURNS,
                        sample.as_ref().filter(|_| measured).map(|s| &s.calls),
                        sample.as_ref().map_or(&[], |s| s.cascade.as_slice()),
                    )
                };
                if !placed.is_empty() {
                    if trace {
                        eprintln!("Frame budget {budget} B · {placed}");
                    }
                    let plan = plan.with(Form::placed(&placed));
                    // Another set leaves the files of the manifest's alone.
                    let placed = if set.rival {
                        self.plan_key().and_then(|key| self.trial_export(&plan, &key))
                    } else {
                        self.stage_plan(&plan).map(|()| plan.module().to_owned())
                    };
                    if let Some(module) = stats.record("frame placement", placed)? {
                        if !matches!(plan.form, Form::Outline(_))
                            || !fs::read_to_string(format!("{module}.frames"))?.is_empty()
                        {
                            forms.push((plan, module));
                        }
                    }
                }
            }
        }
        let cascades = kept.iter().flat_map(|kept| &kept.cascade).map(|c| c.path.clone()).collect();
        let [full, bounded] = kept.map(|kept| merge(kept.best, kept.cascade, measured));
        let mut layouts = merge(full, bounded, measured);
        // A table can make an otherwise local layout exceed the limit, or
        // its literal bytes can fail copiesKnown. Try a pinned data account
        // before splitting executable frames. Never retry a workload failure.
        if layouts.is_empty() && rejected.is_none() && self.build.can_split()
            && (oversized.is_some() || unknown_copy.is_some())
            && remote::has_tables(&crate::read_graph(&format!("{main}.graph")))
        {
            for (i, flags) in DEV.iter().enumerate() {
                let out = tmp.path().join(format!("rom-{i}"));
                let spec = Spec::new(most(export_work))
                    .and(&format!("--runs {runs} --turns {MODEL_TURNS} {flags} --external-rom 1"));
                let job = Job::new(format!("{main}.graph"), &out, spec);
                if stats.record("remote table", cache::layout(&job, layout_cache))?.is_none() {
                    continue;
                }
                let path = out.join("code");
                if !path.with_extension("hex").exists() || !path.with_extension("rom.hex").exists() {
                    continue;
                }
                let mut candidate = Candidate::read(path, runs, set)?;
                if self.build.exceeds(&candidate.path, &candidate.code)? || candidate.unknown_copy()?.is_some() {
                    continue;
                }
                candidate.check_unpriced(&checks)?;
                if measured {
                    candidate.measure(&workload)?;
                    measured_count += 1;
                }
                layouts.push(candidate);
                if fast { break; }
            }
            layouts.sort_by_key(Candidate::rank);
        }
        if layouts.is_empty() && rejected.is_none() {
            if let Some(size) = oversized {
                self.build.allow_split(size)?;
                let graph = crate::read_graph(&format!("{main}.graph"));
                // Modexp consumes six packed operands plus the scratch pointer.
                let pre = std::iter::once(&graph.graph)
                    .chain(graph.bodies.iter().map(|b| &b.graph))
                    .any(|g| g.nodes.iter().any(|n| matches!(n, tarn::graph::FNode::Pre(..))));
                // Try the no-inlining form before adding any scratch parameters.
                // The second pass keeps source frame IDs and local PCs even
                // when a proof budget forced a cut below the protocol limit.
                let emit = |objects: bool| -> Result<PathBuf> {
                    let out = tmp.path().join(if objects { "objects" } else { "frames" });
                    let mut spec = Spec::new(most(export_work)).and(DEV[1]).and("--simplify 0 --land 0");
                    if pre { spec = spec.and("--moves 7"); }
                    if objects { spec = spec.and("--objects 1"); }
                    cache::layout(&Job::new(format!("{main}.graph"), &out, spec), layout_cache)?;
                    Ok(out.join("code"))
                };
                let path = emit(false)?;
                let candidate = if path.with_extension("obj").exists() {
                    None
                } else {
                    let c = Candidate::read(path, runs, set)?;
                    (!self.build.exceeds(&c.path, &c.code)?).then_some(c)
                };
                let Some(mut candidate) = candidate else {
                    let path = emit(true)?;
                    let objects = fs::read(path.with_extension("obj"))?;
                    let bundle =
                        split::partition(&path, &objects, self, main, runs, !fast, None)
                            .map_err(|e| {
                                let d = classify_trial(&e.to_string());
                                if d.stage == "workload" { d.wire() } else { d.detail }
                            })?;
                    return self.choose_partition(stats, bundle, fast, path, tmp, runs, (set, main));
                };
                if let Some(at) = candidate.unknown_copy()? {
                    return Err(self.unknown_copy(main, &candidate.path, at).into());
                }
                // Disabling inlining can itself bring the frame layout under budget.
                candidate.check_unpriced(&checks)?;
                if measured {
                    candidate.measure(&workload)?;
                    measured_count += 1;
                }
                layouts.push(candidate);
            }
        }
        if layouts.is_empty() {
            if let Some(e) = rejected {
                return Err(diag::Failure::new(diag::Class::Workload, none_passed(&e)).into());
            }
            if let Some(why) = unknown_copy {
                return Err(why.into());
            }
            let reason = spans::diagnostic(&failed_module, &self.entry, &failure);
            let none = format!("no deployable layout (EIP-170 limit {CODE_LIMIT} B)\n{reason}");
            // Of a set that no one asked for that is no error, unless a trial
            // of it failed.
            return Err(if set.rival && stats.failed() == 0 { refusal("layout", "none", none) } else { none }.into());
        }
        let report = Report {
            how: described(fast, runs, start),
            cases: workload,
            passed: measured_count,
            cascades,
            scores: compete.then_some(scores),
            initial: 0,
        };
        Ok(Ranking { layouts: layouts.into_iter().map(Layout::Whole).collect(), report, tmp })
    }
}

/// The settings of a build and how long it took.
fn described(fast: bool, runs: u64, start: std::time::Instant) -> String {
    let how = if fast { "fast".into() } else { format!("{runs} runs") };
    format!("{how}, {:.2?}", start.elapsed())
}

#[cfg(test)]
mod tests {
    use super::*;

    const KERNEL_LIMIT: &str =
        "Planned.lean:311:0: error: Lean's kernel did not finish an equation in 200 million heartbeats (`set_option tarn.kernelHeartbeats`)";

    #[test]
    fn inline_timeout_preserves_callers_and_recovers_successful_subsets() {
        let mut stats = Trials {
            strict: true,
            ..Default::default()
        };
        let mut search = InlineTrials::default();
        let plans = vec!["a@x,b@z,c@y,d@x,e@y".into(), "a@x,d@x".into()];
        let accepted = search
            .run(&mut stats, 2, plans, "inline trial", |plan| {
                if plan.contains("@z") {
                    Err(KERNEL_LIMIT.into())
                } else {
                    Ok(plan.to_owned())
                }
            })
            .unwrap();
        assert_eq!(accepted, ["a@x,d@x", "c@y,e@y"]);
        assert_eq!((stats.accepted, stats.expected, stats.internal), (2, 3, 0));
        assert_eq!(search.tried.len(), 5);
        assert_eq!(split_inline_plan("a@x,b@x"), None);
        assert_eq!(split_inline_plan("a@x"), None);
    }

    #[test]
    fn inline_timeout_splits_are_bounded_across_rounds() {
        let mut stats = Trials::default();
        let mut search = InlineTrials::default();
        for plan in ["a@a,b@b,c@c,d@d,e@e,f@f,g@g,h@h", "x@x,y@y"] {
            search
                .run(&mut stats, 2, vec![plan.into()], "inline trial", |_| {
                    Err::<(), _>(KERNEL_LIMIT.into())
                })
                .unwrap();
        }
        assert_eq!(stats.expected, 2 + 2 * 3);
        assert_eq!(stats.internal, 0);
    }

    #[test]
    fn strict_inline_retry_propagates_kernel_errors() {
        let mut stats = Trials {
            strict: true,
            ..Default::default()
        };
        let mut search = InlineTrials::default();
        let plans = vec!["a@w,b@x,c@y,d@z".into()];
        let error = search
            .run(&mut stats, 1, plans, "inline trial", |plan| match plan {
                "a@w,b@x,c@y,d@z" => Err(KERNEL_LIMIT.into()),
                "a@w,b@x" => Ok(()),
                "c@y,d@z" => Err("(kernel) type mismatch".into()),
                _ => panic!("unexpected retry: {plan}"),
            })
            .unwrap_err();
        assert!(error.to_string().contains("(kernel) type mismatch"));
        assert_eq!((stats.accepted, stats.expected, stats.internal), (1, 1, 1));
    }

    #[test]
    fn inline_trials_never_retry_other_failures() {
        for (diagnostic, internal) in [
            ("timeout at safe.whnf", false),
            ("maximum number of heartbeats", false),
            ("layout budget exceeded", true),
            ("error: (kernel) declaration type mismatch", true),
            (&format!("{KERNEL_LIMIT}\nerror: (kernel) bad proof"), true),
            (&format!("type mismatch\n{KERNEL_LIMIT}"), true),
            (
                &format!("{KERNEL_LIMIT}\nerror: checker rejected proof"),
                true,
            ),
        ] {
            for strict in [false, true] {
                let mut stats = Trials {
                    strict,
                    ..Default::default()
                };
                let mut search = InlineTrials::default();
                let result = search.run(
                    &mut stats,
                    1,
                    vec!["a@x,b@y".into()],
                    "inline trial",
                    |_| Err::<(), _>(diagnostic.into()),
                );
                assert_eq!(result.is_err(), strict && internal, "{diagnostic}");
                assert_eq!(stats.internal, usize::from(internal));
                assert_eq!(stats.expected, usize::from(!internal));
                assert_eq!(search.tried.len(), 1);
            }
        }
    }

    #[test]
    fn trial_failures_separate_refusals_from_compiler_errors() {
        for diagnostic in [
            KERNEL_LIMIT, "error: (kernel) deterministic timeout",
            &format!("{KERNEL_LIMIT}\nerror: build failed"),
            &format!("{KERNEL_LIMIT}\nerror: Lean exited with code 1\nerror: build failed"),
        ] {
            assert!(classify_trial(diagnostic).splits(), "{diagnostic}");
        }
        for diagnostic in ["timeout at safe.whnf", "maximum number of heartbeats (400000) has been reached", &exhausted(crate::EFFORT, "after 7")] {
            let found = classify_trial(diagnostic);
            assert!(found.kind == TrialFailure::Budget && !found.splits(), "{diagnostic}");
        }
        for diagnostic in [
            "out of memory", "INTERNAL PANIC: out of memory", "memory allocation of 1048576 bytes failed",
            "error: No space left on device (os error 28)", &unfinished("ended by signal 9\nerror: type mismatch"),
        ] {
            assert_eq!(classify_trial(diagnostic).kind, TrialFailure::Environment, "{diagnostic}");
            assert!(!is_bug(diagnostic) && fatal(diagnostic).is_none());
        }
        for diagnostic in [
            &refusal("split", "frame", "atomic frame x exceeds module budget"),
            &refusal("layout", "schedule", "no form of the kernel could be laid out"),
        ] {
            assert_eq!(classify_trial(diagnostic).kind, TrialFailure::Refused, "{diagnostic}");
        }
        for diagnostic in [
            // A limit on time is another one at each try.
            "(kernel) time limit exceeded", "(kernel) interrupted",
            "error: (kernel) invalid declaration", "declaration type mismatch",
            "Application type mismatch", "Unknown identifier `x`", "checker rejection",
            "layout budget exceeded\nerror: (kernel) bad proof", "unknown diagnostic",
            "checker rejected layout budget proof", "invalid IR after rewrite",
            "error: Lean exited with code 1\nerror: build failed",
        ] {
            assert_eq!(classify_trial(diagnostic).kind, TrialFailure::Internal, "{diagnostic}");
        }
    }

    #[test]
    fn a_proof_is_refused_by_its_generator_or_by_a_limit_alone() {
        let said = |kind: &str, stage: &str| format!(r#"TARN_TRIAL_DIAG:{{"kind":"{kind}","stage":"{stage}","rule":"run","detail":"the checker refuses the instruction SUB"}}"#);
        let (native, lean) = (
            |line: &str| format!("proof generation failed\n{line}"),
            |line: &str| format!("lake env lean Gen.lean failed\n{line}\nGen.lean:9:0: error: proof generation failed"),
        );
        let limit = "error: Artifact.lean:9:0: (kernel) deterministic timeout\nerror: Lean exited with code 1\nerror: build failed".to_owned();
        // One that the generator does not expect ends a strict build alone.
        for (error, strict) in [
            (native(&said("internal", "GenArr")), false), (lean(&said("internal", "GenArr")), false),
            (lean(&said("internal", "Gen")), false), (native(&said("internal", "CheckLayout")), false),
            (native(&said("expected", "GenArr")), true), (limit, true),
        ] {
            for on in [false, true] {
                let mut trials = Trials { strict: on, ..Default::default() };
                let next = trials.unproved(error.clone().into());
                assert_eq!(next.is_ok(), strict || !on, "{error}");
                assert_eq!(next.unwrap_or_else(|e| e).to_string(), error);
                // The summary tells the two apart, in either mode.
                assert_eq!((trials.expected, trials.unproved), (usize::from(strict), usize::from(!strict)), "{error}");
                assert_eq!(trials.unanswered(), 0);
                assert!(trials.summary().starts_with("Trials · 1 attempted · 0 accepted"));
                assert_eq!(trials.summary().contains(" · 1 unexpected proof refusals\n"), !strict, "{error}");
            }
        }
        // None of these is an answer about the layout.
        let died: Box<dyn std::error::Error> = Unfinished("tarn-gen-worker was ended by signal 9".into()).into();
        let errors = [
            native(&said("internal", "GenWorker")), native(&said("miscompile", "GenArr")),
            lean(&format!("Gen.lean:5:0: error: type mismatch\n{}", said("internal", "GenArr"))),
            "error: Artifact.lean:9:0: (kernel) declaration type mismatch\nerror: build failed".into(),
            "runtime changed during verification".into(), "Gen.lean:9:0: error: proof generation failed".into(),
        ];
        for error in errors.map(Into::into).into_iter().chain([died]) {
            assert!(Trials::default().unproved(error).is_err());
        }
    }

    #[test]
    fn trial_json_survives_lean_locations_and_preserves_context() {
        let log = r#"lake env lean CheckLayout.lean failed
CheckLayout.lean:3:0: error: TARN_TRIAL_DIAG:{"stage":"GenArr","rule":"Select.run","node":18,"segment":72,"kind":"internal","detail":"bad \"word\"\nlayout budget exceeded"}
error: build failed"#;
        let mut trials = Trials { strict: true, ..Default::default() };
        let err = trials.skip("bundle proof", log).unwrap_err().to_string();
        assert!(err.contains("GenArr/Select.run segment 72 node 18"), "{err}");
        assert!(err.contains("bad \"word\"\nlayout budget exceeded"));
        assert!(trials.summary().contains("GenArr/Select.run segment 72 · 1"));
        assert_eq!(trials.internal, 1);

        let msg = refusal("split", "budget", "timeout at safe.whnf\nerror: type mismatch");
        assert_eq!(msg.lines().count(), 1);
        for _ in 0..2 {
            assert_eq!(trials.skip("layout", msg.as_str()).unwrap().kind, TrialFailure::Refused);
        }
        assert!(trials.summary().contains("split/budget · 2"));
    }

    #[test]
    fn malformed_or_unrecognized_trial_messages_fail_closed() {
        for raw in [
            "layout budget exceeded", "precondition not met", "no layout",
            "TARN_TRIAL_DIAG:{", "TARN_TRIAL_DIAG:{}",
            r#"TARN_TRIAL_DIAG:{"kind":"other","stage":"Gen","rule":"step","detail":"timeout"}"#,
            r#"TARN_TRIAL_DIAG:{"kind":"expected","stage":"","rule":"step","detail":"timeout"}"#,
            r#"TARN_TRIAL_DIAG:{"kind":"expected","stage":"Gen","rule":"step","node":-1,"detail":"timeout"}"#,
            "error: unexpected text TARN_TRIAL_DIAG:{}",
        ] {
            assert_eq!(classify_trial(raw).kind, TrialFailure::Internal, "{raw}");
        }
    }

    #[test]
    fn mixed_trial_messages_prioritize_errors_then_kernel_retries() {
        let timeout = r#"TARN_TRIAL_DIAG:{"kind":"budget","stage":"Gen","rule":"kernel_timeout","node":null,"segment":null,"detail":"limit"}"#;
        let expected = refusal("layout", "size", "too large");
        let internal = r#"TARN_TRIAL_DIAG:{"kind":"internal","stage":"Gen","rule":"check","detail":"timeout"}"#;
        for (a, b, kind) in [
            (timeout, expected.as_str(), TrialFailure::Budget),
            (KERNEL_LIMIT, &expected, TrialFailure::Budget),
            (KERNEL_LIMIT, "maximum number of heartbeats", TrialFailure::Budget),
            (internal, timeout, TrialFailure::Internal),
            (internal, &expected, TrialFailure::Internal),
            ("error: (kernel) bad proof", &expected, TrialFailure::Internal),
            ("TARN_TRIAL_DIAG:bad", timeout, TrialFailure::Internal),
            ("stack overflow", timeout, TrialFailure::Internal),
            ("out of memory", &expected, TrialFailure::Environment),
            ("out of memory", timeout, TrialFailure::Environment),
            ("out of memory", "type mismatch", TrialFailure::Internal),
            ("(kernel) excessive memory consumption detected", &expected, TrialFailure::Memory),
            ("(kernel) excessive memory consumption detected", timeout, TrialFailure::Memory),
            ("(kernel) excessive memory consumption detected", "out of memory", TrialFailure::Environment),
        ] {
            for log in [format!("{a}\n{b}"), format!("{b}\n{a}")] {
                let found = classify_trial(&log);
                assert_eq!((found.kind, found.splits()), (kind, kind == TrialFailure::Budget), "{log}");
            }
        }
        assert_eq!(classify_trial("error: maxHeartbeats exceeded").kind, TrialFailure::Budget);
    }

    #[test]
    fn a_trial_over_its_memory_is_skipped_and_never_counts_as_an_answer() {
        // Arrange: what the watch says, and what Lean's kernel says of itself.
        for error in [over_memory(3500), "error: (kernel) excessive memory consumption detected at 'x'".to_owned()] {
            for strict in [false, true] {
                let mut trials = Trials { strict, ..Default::default() };

                // Act
                let read = trials.skip("frames", error.clone()).map(|diag| diag.kind);
                let proved = trials.unproved(error.clone().into());

                // Assert: no build fails for it, and none keeps it.
                assert_eq!(read.unwrap(), TrialFailure::Memory);
                assert_eq!(proved.unwrap().to_string(), error);
                assert_eq!((trials.expected, trials.failed(), trials.unproved, trials.unanswered()), (2, 0, 0, 2));
                assert!(expected(&error) && !settled(&error), "{error}");
            }
        }
        assert!(over_memory(3500).contains("--trial-memory"));
        let refused = refusal("layout", "none", "no");
        assert!(expected(&refused) && settled(&refused) && !expected(&unfinished("ended by signal 9")));
    }

    #[test]
    fn a_strict_build_takes_no_trial_that_something_stopped() {
        for strict in [false, true] {
            // Arrange: what a type says and what a text does.
            let mut trials = Trials { strict, ..Default::default() };
            let missing = || fs::read("/no/such/file").map_err(Box::<dyn std::error::Error>::from);

            // Act
            let read = trials.record("test", missing());
            let killed = trials.record("test", Err::<(), _>(Unfinished("ended by signal 9".into())));

            // Assert
            assert_eq!((trials.expected, trials.internal, trials.unfinished), (0, 0, 2));
            assert!(trials.summary().starts_with(
                "Trials · 2 attempted · 0 accepted · 0 expected skips · 0 internal errors · 2 not finished\n  system/unfinished · 2"));
            assert_eq!((read.is_err(), killed.is_err()), (strict, strict));
            if let Err(e) = killed {
                assert_eq!(surface(e).to_string(), "test: ended by signal 9");
            }
        }
    }

    #[test]
    fn strict_trials_only_fail_on_internal_errors() {
        for strict in [false, true] {
            let mut trials = Trials { strict, ..Default::default() };
            assert_eq!(trials.record("test", Ok::<_, &str>(7)).unwrap(), Some(7));
            assert_eq!(trials.record("test", Err::<(), _>("timeout")).unwrap(), None);
            assert_eq!(trials.record("test", Err::<(), _>("(kernel) bad proof")).is_err(), strict);
            assert!(trials.summary().starts_with(
                "Trials · 3 attempted · 1 accepted · 1 expected skips · 1 internal errors"));
            // A wrong answer ends the build in either mode, and so does a
            // manifest that the source contradicts.
            for kind in [TrialFailure::Miscompile, TrialFailure::Broken, TrialFailure::Workload] {
                let error = TrialDiagnostic::new(kind, "workload", "output", "differs".into()).wire();
                let error = trials.record("test", Err::<(), _>(error)).unwrap_err().to_string();
                assert_eq!(fatal(&error).unwrap().kind, kind, "{error}");
            }
        }
    }

    #[test]
    fn a_fatal_failure_outranks_all_others_and_keeps_its_context() {
        // Arrange
        let wire = |kind| TrialDiagnostic::new(kind, "workload", "output", "timeout".into()).calling(&[1, 2]).wire();
        let miscompile = wire(TrialFailure::Miscompile);
        let log = format!("error: (kernel) bad proof\npanicked at x\n{}\n{miscompile}", wire(TrialFailure::Workload));

        // Act
        let error = within("trial 7", &within("test 'x'", &log));

        // Assert
        let found = classify_trial(&error);
        assert_eq!((found.kind, found.detail.as_str()), (TrialFailure::Miscompile, "trial 7: test 'x': timeout"));
        assert_eq!(failing_input(&error).as_deref(), Some("0102"));
        assert!(is_bug(&error) && !is_bug(&wire(TrialFailure::Workload)) && !is_bug(&refusal("a", "b", "c")));
        let (shown, class) = diag::report(&*surface(error.into()));
        assert_eq!(class, Some(diag::Class::Miscompile));
        assert!(shown.starts_with("miscompile · trial 7: test 'x': timeout\n"), "{shown}");
        assert_eq!(within("trial", "stack too deep"), "trial: stack too deep");
    }

    #[test]
    fn a_failure_with_no_one_to_blame_is_counted_and_not_kept() {
        for (rule, why) in [(cases::STARVED, "ran out of gas"), (cases::UNDECIDED, "Either Tarn.toml or the compiler is wrong")] {
            // Arrange
            let error = within("test 'x'", &refusal("workload", rule, "expected 1, got 2"));
            let (mut trials, mut strict) = (Trials::default(), Trials { strict: true, ..Default::default() });

            // Act
            trials.unmeasured("layout 7", &error).unwrap();
            let refused = strict.unmeasured("layout 7", &error).unwrap_err().to_string();

            // Assert
            assert!(!is_bug(&error) && fatal(&error).is_none());
            assert_eq!((trials.expected, trials.internal), (1, 0));
            assert!(trials.summary().contains(&format!("workload/{rule} · 1")));
            assert!(refused.contains("test 'x': expected 1, got 2") && !refused.contains(TRIAL_PREFIX), "{refused}");
            let last = none_passed(&error);
            assert!(last.contains(why) && last.ends_with("\ntest 'x': expected 1, got 2"), "{last}");
        }
        assert_eq!(none_passed("overflow"), "no candidate passed the configured tests\noverflow");
    }

    #[test]
    fn wide_object_trial_preserves_split_and_hot_options() {
        let mut flags = format!("{BOUNDED_OBJECTS} {INLINE_OBJECTS} {WIDE_OBJECTS}");
        for i in 0..16 {
            flags.push_str(&format!(" --hot-frame {i}"));
        }
        let args: Vec<_> = flags.split_whitespace().map(str::to_owned).collect();
        let opt = crate::options(&args).unwrap();
        assert_eq!((opt.beam, opt.max_moves, opt.places), (6, 4, 32));
        assert!(opt.objects && opt.bounded_joins && opt.deep_hot && !opt.land);
        assert_eq!(opt.hot_frames, std::array::from_fn(Some));
        let graph = tarn::graph::parse("W 4\nU 1\nwadd 0 1\nO 2\n");
        let mut inputs = LayoutInputs::new(&graph, false);
        let spec = |n: usize| Spec::new(most(None)).with(args[..n].iter().map(String::as_str));
        assert!(inputs.key(&spec(args.len())) != inputs.key(&spec(args.len() - 2)));
    }

    #[test]
    fn duplicate_layouts_compare_ir_and_effective_options() {
        let graph = tarn::graph::parse("W 4\nU 1\nwadd 0 1\nO 2\n");
        let mut inputs = LayoutInputs::new(&graph, false);
        let floor = most(None);
        let mut key = |s: &str| inputs.key(&Spec::new(floor).and(s));
        let hot = key("--hot 1");
        assert!(hot == key("--hot 1 --stride-bounds 1 --lanes 1 --lazy-mod 1"));
        assert!(hot == key("--hot 1 --align-turns 1 --fuse-count 1"));
        for extra in ["--pin", "--cascade", "--beam", "--read-schedule", "--external-rom", "--expand"] {
            assert!(hot != key(&format!("--hot 1 {extra} 1")), "{extra}");
        }
        let graph = tarn::graph::parse("B\nAV 0\nU 1\naset 0 1 1\nAN 2\nN\nU 4\nU 0\nanew 0 1\nXL 0 0 a 0 | 2\naget 3 1\nO 4\n");
        let mut inputs = LayoutInputs::new(&graph, true);
        let plain = inputs.key(&Spec::new(floor));
        for flag in ["--stride-bounds", "--word-bounds", "--align-turns", "--keep-spills", "--static-entries"] {
            assert!(plain != inputs.key(&Spec::new(floor).and(&format!("{flag} 1"))), "{flag}");
        }
        // Another limit can end one of two trials that are the same else.
        for limit in [Effort { layouts: 1, ..floor }, Effort { sums: 1, ..floor }] {
            assert!(plain != inputs.key(&Spec::new(limit)), "{limit:?}");
        }
    }

    #[test]
    fn different_rewrite_certificates_are_distinct() {
        let graph = tarn::graph::parse("W 0\nW 32\nU ff\nD 0 2\nD 1 2\nU 61\nwmulmod 3 4 5\nwmulmod 4 4 5\nwaddmod 6 7 5\nO 8\n");
        let mut inputs = LayoutInputs::new(&graph, false);
        let plain = inputs.key(&Spec::new(most(None)));
        let delayed = inputs.key(&Spec::new(most(None)).and("--lazy-mod 1"));
        assert!(plain != delayed);
    }

    #[test]
    fn lean_slots_limit_only_the_export_and_check_sections() {
        use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
        let lean = LeanSlots(Mutex::new(1), Condvar::new());
        let active = AtomicUsize::new(0);
        let together = std::sync::Barrier::new(4);
        let results = parallel(4, (0..4).collect(), |i| {
            together.wait();
            let _job = lean.acquire();
            assert_eq!(active.fetch_add(1, SeqCst), 0);
            std::thread::yield_now();
            active.fetch_sub(1, SeqCst);
            i
        });
        assert_eq!(results, [0, 1, 2, 3]);
    }

    #[test]
    fn unrolling_an_array_builder_exposes_stores() {
        let g = tarn::graph::parse("B\nAV 0\nU 1\naset 0 1 1\nAN 2\nN\nU 4\nU 0\nanew 0 1\nXL 0 0 a 0 | 2\naget 3 1\nO 4\n");
        let mut unrolled = g.clone();
        assert!(!exposes_stores(&g, &unrolled));
        tarn::simplify::expand(&mut unrolled, 1, &[], 1000).unwrap();
        assert!(exposes_stores(&g, &unrolled));
    }

    #[test]
    fn rollback_keeps_the_profitable_subset_per_caller() {
        let mut r = Rollback::default();
        r.baseline.extend([("x".into(), 100), ("y".into(), 100)]);
        r.costs.extend([("a@x".into(), 30), ("b@x".into(), 50), ("b@y".into(), 40)]);
        let plan = "a@x,b@x,b@y";
        r.record(plan, &BTreeMap::from([("x".into(), 183), ("y".into(), 110)]));
        assert_eq!(r.plan(), "b@y");
        let probe = r.probe(plan);
        assert_eq!(probe, "a@x");
        r.record(&probe, &BTreeMap::from([("x".into(), 116)]));
        assert_eq!(r.plan(), "a@x,b@y");
    }

    #[test]
    fn both_searches_have_the_development_candidates() {
        assert!(searches(false).eq(DEV
            .iter()
            .chain(SEARCH)
            .chain([&CASCADE])
            .chain(COMBINED)
            .copied()));
        assert!(searches(true).eq(DEV
            .iter()
            .chain(BOUNDED_SEARCH)
            .chain(COMBINED)
            .copied()));
    }

    #[test]
    fn the_first_layout_limits_the_others_and_has_the_floor_itself() {
        // Arrange
        let floor = Effort { layouts: LAYOUT_FLOOR, sums: SUM_FLOOR };

        // Act and Assert: no first layout, a small one, and one large in sums.
        assert_eq!(most(None), floor);
        assert_eq!(most(Some(Effort { layouts: 1000, sums: 1000 })), floor);
        assert_eq!(most(Some(Effort { layouts: 1000, sums: SUM_FLOOR })), Effort { sums: SUM_TIMES * SUM_FLOOR, ..floor });
        assert_eq!(most(Some(Effort::NONE)), Effort::NONE);
    }

    #[test]
    fn a_search_ends_after_a_row_of_trials_past_their_limit() {
        let (past, within) = (Some(true), Some(false));
        let failed = |rule| past_limit(&format!("\"tarn\" \"__candidate\" failed\nopt switch=1\n{}\n", if rule == crate::EFFORT { exhausted(rule, "no") } else { refusal("layout", rule, "no") })).is_some();
        assert!(failed(crate::EFFORT) && !failed("objects"));

        // Within one batch, and in a row that an earlier batch began.
        assert!(gives_up(0, &[past, past, past, within]));
        assert!(gives_up(2, &[past]));

        // One within its limit, or not known yet, ends the row.
        assert!(!gives_up(2, &[within, past, past]));
        assert!(!gives_up(0, &[past, past, None, past]));
        assert!(!gives_up(2, &[]));
    }

    #[test]
    fn a_trial_carries_how_it_searches() {
        // Arrange: loops without a product, which nothing optional is tried on.
        let graph = tarn::graph::parse("B\nWV 0\nN 0\nB\nWV 0\nWL 0 0 0 0\nN 1\nW 4\nWL 1 0 0 0\nO 1\n");
        let full = Scope::full(&graph, true, true, false, true);
        let kinds = |scope: Scope, measured| scope.trials(measured).map(|t| (t.scope.bounded, t.dev, t.mode)).collect::<Vec<_>>();

        // Act and Assert: each trial of a scope has it, and the edits come last.
        for (scope, variants) in [(Scope::BOUNDED, BOUNDED_SEARCH.len()), (full, SEARCH.len() + 1)] {
            let trials = kinds(scope, true);
            assert_eq!(trials.len(), DEV.len() + variants + COMBINED.len() + 8, "{scope:?}");
            assert!(trials.iter().enumerate().all(|(i, t)| t.0 == scope.bounded && t.1 == (i < DEV.len())));
            assert!(trials.iter().map(|t| t.2).skip(trials.len() - 8).eq(1..=8));
            assert_eq!(kinds(scope, false).len(), trials.len() - 8);
        }

        // A bounded trial is narrow on every graph, a full one on a wide graph.
        let text = |scope: Scope, wide, dev| scope.width(wide, false, dev, "--hot 1").join(" ");
        let fixed = "--bounded-joins 1 --places 32 --deep-operands 1 --shapes 0";
        assert_eq!(text(Scope::BOUNDED, false, true), fixed);
        assert_eq!(text(Scope::BOUNDED, false, false), format!("{fixed} --beam 3 --moves 3 --swap 6 --again 0"));
        assert_eq!(text(full, false, true), "");
        assert_eq!(text(full, false, false), "--beam 6 --moves 4 --swap 6 --again 0");
        assert_eq!(text(full, true, false), "--shapes 0 --beam 3 --moves 3 --swap 6 --again 0");
        assert!(full.width(false, false, false, "--hot 0").is_empty());
    }

    #[test]
    fn refinement_is_opt_in() {
        let default: Project = toml::from_str("name = 'example'").unwrap();
        assert!(!default.build.refine);
    }

    #[test]
    fn inner_turns_do_not_compete_with_inclusive_parent_totals() {
        let graph = tarn::graph::parse("B\nWV 0\nN 0\nB\nWV 0\nWL 0 0 0 0\nN 1\nB\nWV 0\nN 0\nW 4\nWL 1 0 0 0\nWL 2 0 0 1\nO 2\n");
        assert_eq!(hot_bodies(&graph, None), [0, 2]);
        let sample = profile::Sample {
            gas: [(0, 20), (1, 500), (2, 80)].into(),
            calls: Default::default(),
            cascade: vec![],
        };
        assert_eq!(hot_bodies(&graph, Some(&sample)), [2, 0]);
    }

    #[test]
    fn conventions_require_fewer_weighted_swaps_and_no_slower_case() {
        let cases = [1, 4].map(|w| {
            toml::from_str::<Case>(&format!("name = 'stop'\nreturns = []\nweight = {w}")).unwrap()
        });
        // Count the executed SWAP, ignoring PUSH data and dead code.
        let prior = frame_cost(&[0x60, 0x90, 0x5f, 0x90, 0, 0x90], &cases).unwrap();
        assert_eq!(prior.swaps, 15);
        assert_eq!(prior.gas, [8, 8]);
        assert!(!prior.improves_order(&prior));
        assert!(!FrameCost { swaps: 12, gas: vec![9, 5] }.improves_order(&prior));
        assert!(FrameCost { swaps: 12, gas: vec![8, 7] }.improves_order(&prior));
    }

    #[test]
    fn revm_beats_the_model_and_ties_favor_smaller_runtimes() {
        let cases = [toml::from_str::<Case>("name = 'stop'\nreturns = []").unwrap()];
        let measured = |code: &[u8], price| {
            let mut c = Candidate {
                code: code.to_vec(),
                gas: 0,
                price,
                path: PathBuf::new(),
                plan: toml::from_str::<Project>("name = 'example'").unwrap().plan(Form::Plain),
            };
            c.measure(&cases)?;
            Ok::<_, Box<dyn std::error::Error>>(c)
        };
        let mut best = vec![];
        // PUSH0 POP STOP costs 4. STOP with unreachable data costs 0.
        let slow = measured(&[0x5f, 0x50, 0], 1).unwrap();
        assert_eq!(slow.price, 4);
        consider(&mut best, slow);
        consider(&mut best, measured(&[0; 4], 9999).unwrap());
        assert_eq!(best[0].price, 0);
        let cascade = measured(&[0], 9999).unwrap();
        // The others stay behind it, for where it has no proof.
        let all = merge(best, vec![cascade], true);
        assert_eq!(all.iter().map(|c| c.code.len()).collect::<Vec<_>>(), [1, 4, 3]);
        let mut library = measured(&[0], 1).unwrap();
        library.plan.form = Form::Refined;
        let spec = measured(&[0], 9999).unwrap();
        assert_eq!(merge(vec![library], vec![spec], true)[0].plan.form, Form::Plain);
        // A second answer of the same source is a miscompile, not a skip.
        let error = measured(&[0x5f, 0x5f, 0xfd], 0).err().unwrap().to_string();
        assert_eq!(fatal(&error).unwrap().kind, TrialFailure::Miscompile, "{error}");
    }

    #[test]
    fn rejects_regressions_and_enforces_eip170_before_comparing_prices() {
        let make = |size, gas, runs| Candidate {
            code: vec![0; size],
            gas,
            price: crate::cost(gas, size, &tarn::codegen::Options { runs, ..Default::default() }),
            path: PathBuf::new(),
            plan: toml::from_str::<Project>("name = 'example'").unwrap().plan(Form::Plain),
        };
        let gas = |all: &[Candidate]| all.iter().map(|c| c.gas).collect::<Vec<_>>();
        let kept = |layouts: &[(usize, u64)]| {
            let mut kept = vec![];
            layouts.iter().for_each(|&(size, gas)| consider(&mut kept, make(size, gas, 200)));
            kept
        };
        let best = || kept(&[(CODE_LIMIT + 1, 1), (CODE_LIMIT, 100), (CODE_LIMIT - 1, 102)]);
        assert_eq!(gas(&best()), [100, 102]);
        let cascade = kept(&[(CODE_LIMIT + 1, 1), (CODE_LIMIT - 2, 102)]);
        assert_eq!(gas(&merge(best(), cascade, false)), [100, 102, 102]);
        let cascade = kept(&[(CODE_LIMIT - 3, 102)]);
        assert_eq!(gas(&merge(best(), cascade, false)), [102, 100, 102]);
    }
}
