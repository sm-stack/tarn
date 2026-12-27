//! Partition independently emitted FN objects. All addresses and continuations come from
//! backend relocation records, never a search for PUSH patterns in bytecode.
use super::*;

mod search;
use search::Search;
mod graph;
pub(super) use graph::array_names;
use graph::{Relocations, frames};
mod stubs;
use stubs::{push, patch, SCRATCH, ARRAY_ENTER, ARRAY_STUB, stub};
mod link;
mod expansion;

mod bundle;
pub(super) use bundle::clear;
#[cfg(test)]
mod tests;

use tarn::pack::init_code;
use evmrun::{create2_address, keccak, to_hex, PROXY};
use optimize::{broken, fatal, in_workload, plain, settled, strictly, told, within};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default, Deserialize, PartialEq)]
#[serde(rename_all = "lowercase")]
enum Mode {
    #[default]
    Auto,
    Never,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Frames {
    Names(Vec<String>),
    Auto(Auto),
}

#[derive(Deserialize)]
enum Auto {
    #[serde(rename = "auto")]
    Enabled,
}

// Keep omitted frames distinct from an explicit empty list. Projects
// that never opted into splitting keep their original reader behavior.
#[derive(Default, Deserialize)]
pub(super) struct FramePolicy {
    split: Option<Mode>,
    frames: Option<Frames>,
}

impl FramePolicy {
    fn names(&self) -> Option<&[String]> {
        match &self.frames {
            Some(Frames::Names(names)) => Some(names),
            Some(Frames::Auto(_)) => None,
            None if self.split == Some(Mode::Auto) => None,
            None => Some(&[]),
        }
    }

    pub(super) fn iter(&self) -> std::slice::Iter<'_, String> {
        self.names().unwrap_or_default().iter()
    }
}

// Export.lean receives either a list of checked names or JSON null
// for discovery. Never splice unchecked manifest text into Lean.
impl Serialize for FramePolicy {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error> {
        self.names().serialize(serializer)
    }
}

#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Settings {
    #[serde(flatten)]
    pub(super) frames: FramePolicy,
    #[serde(default)]
    pub(super) refine: bool,
    #[serde(default)]
    pub(super) external_rom: bool,
    #[serde(default)]
    inline: Mode,
    max_module_bytes: Option<usize>,
    max_proof_weight: Option<usize>,
    max_contracts: Option<usize>,
}

impl Settings {
    pub fn auto_inline(&self) -> bool {
        self.inline == Mode::Auto
    }
    pub fn can_split(&self) -> bool {
        self.frames.split != Some(Mode::Never) && !self.external_rom
    }
    pub fn project_arrays(&self) -> bool {
        self.can_split() && self.contracts(0) > 1
            && (self.max_module_bytes.is_some() || self.max_proof_weight.is_some())
    }
    fn contracts(&self, runs: u64) -> usize {
        self.max_contracts.unwrap_or(if runs >= 1_000 { 12 } else { 8 })
    }
    pub fn validate(&self) -> Result<()> {
        if self
            .max_module_bytes
            .is_some_and(|b| !(1..=CODE_LIMIT).contains(&b))
            || self.max_proof_weight == Some(0)
            || self.contracts(0) == 0
        {
            return Err(
                "max_module_bytes must be 1..24576, max_contracts and max_proof_weight must be positive".into(),
            );
        }
        Ok(())
    }
    pub fn exceeds(&self, path: &Path, code: &[u8]) -> Result<bool> {
        if self.frames.split == Some(Mode::Never) {
            return Ok(code.len() > CODE_LIMIT);
        }
        if code.len() > self.max_module_bytes.unwrap_or(CODE_LIMIT) {
            return Ok(true);
        }
        let Some(cap) = self.max_proof_weight else {
            return Ok(false);
        };
        // The byte cap includes literal data, but the proof estimate
        // must use the same instruction boundary as the frame planner.
        let reloc = path.with_extension("reloc");
        let end = if reloc.exists() {
            serde_json::from_slice::<Relocations>(&fs::read(reloc)?)?.0
        } else {
            code.len()
        };
        Ok(weight(&code[..end]) > cap)
    }
    pub fn allow_split(&self, size: usize) -> Result<()> {
        if self.external_rom {
            return Err(
                "external ROM requires a single main runtime within the build limits".into(),
            );
        }
        if self.frames.split == Some(Mode::Never) {
            return Err(format!(
                "split = never: runtime {size} B exceeds EIP-170 ({CODE_LIMIT} B)"
            )
            .into());
        }
        Ok(())
    }
}

// One unit per decoded instruction, independent of PUSH immediate width.
fn weight(code: &[u8]) -> usize {
    let (mut i, mut n) = (0, 0);
    while i < code.len() {
        let op = code[i];
        i += 1 + if (0x60..=0x7f).contains(&op) {
            usize::from(op - 0x5f)
        } else {
            0
        };
        n += 1;
    }
    n
}

#[derive(Default, Clone)]
struct Frame {
    name: String,
    id: usize,
    start: usize,
    end: usize,
    inputs: usize,
    outputs: usize,
    work: usize,
    data: Vec<(usize, Vec<u8>)>,
    plan: String,
    landing: Option<[usize; 3]>,
    caller_end: usize,
    local: bool,
    replicate: bool,
    transform: bool,
    slice_words: usize,
    array_words: usize,
    relative: bool,
    lo: Option<usize>,
}
impl Frame {
    fn bytes(&self) -> usize {
        self.end - self.start + self.data.iter().map(|(_, d)| d.len()).sum::<usize>()
    }
    fn wrapper(&self) -> usize {
        if self.transform {
            return 10 + ARRAY_ENTER + 7;
        }
        25 + 4 * self.inputs + 5 * self.outputs - usize::from(self.lo.is_some())
    }
    fn stub(&self) -> usize {
        if self.transform {
            return ARRAY_STUB;
        }
        if self.lo.is_some() {
            return 48
                + 7 * self.inputs
                + 8 * self.outputs
                + 12 * usize::from(self.slice_words != 0);
        }
        55 + 5 * (self.inputs + self.outputs)
    }
}
#[derive(Clone)]
struct Edge {
    from: usize,
    to: usize,
    pc: usize,
    calls: u64,
    floor: u64,
    // Distinct manifest transactions which executed this jump.
    cases: Vec<(usize, u64)>,
}
impl Edge {
    fn frequency(&self) -> u128 {
        u128::from(if self.calls == 0 {
            self.floor
        } else {
            self.calls
        })
    }
}

#[derive(Clone)]
struct Graph {
    nodes: Vec<Frame>,
    edges: Vec<Edge>,
    jumps: Vec<usize>,
    limit: usize,
    cap: usize,
    contracts: usize,
}

fn normalize(mut p: Vec<usize>) -> Vec<usize> {
    let mut ids = BTreeMap::new();
    for x in &mut p {
        let n = ids.len();
        *x = *ids.entry(*x).or_insert(n);
    }
    p
}
fn merge(p: &[usize], a: usize, b: usize) -> Vec<usize> {
    normalize(p.iter().map(|&x| if x == b { a } else { x }).collect())
}

fn memory(words: u128) -> u128 {
    3 * words + words * words / 512
}

fn loop_floor(depth: u32) -> u64 {
    8u64.saturating_pow(depth)
}

// The first access per account and transaction costs 2,600 instead of
// 100. Memory expansion is paid once up to the caller's high-water mark.
#[derive(Default)]
struct Overhead {
    cold: BTreeSet<(usize, usize)>,
    high: BTreeMap<(usize, usize), usize>,
    gas: u128,
}
impl Overhead {
    fn add(&mut self, g: &Graph, e: &Edge, sender: usize, bin: usize) {
        let f = &g.nodes[e.to];
        let base = f.lo.unwrap_or(SCRATCH).div_ceil(32);
        let header = if f.transform {
            2
        } else {
            f.inputs + usize::from(f.lo.is_none())
        };
        let end = base + (header + f.array_words).max(f.outputs);
        // Unobserved calls share a single static transaction.
        for &(case, weight) in if e.cases.is_empty() {
            &[(usize::MAX, 1)][..]
        } else {
            &e.cases
        } {
            if self.cold.insert((case, bin)) {
                self.gas += 2500 * u128::from(weight);
            }
            let high = self.high.entry((case, sender)).or_default();
            if end > *high {
                self.gas += (memory(end as u128) - memory(*high as u128)) * u128::from(weight);
                *high = end;
            }
        }
        self.gas += g.cost(e);
    }
}

#[derive(Serialize, Deserialize, Clone, PartialEq, Debug)]
struct Route {
    id: usize,
    target: usize,
    stub: Option<usize>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    callers: Vec<(usize, usize)>,
}
#[derive(Serialize, Deserialize, Default, PartialEq)]
struct Module {
    functions: Vec<String>,
    routes: Vec<Route>,
    weight: usize,
    bytes: usize,
    address: String,
    keccak256: String,
    #[serde(skip)]
    code: Vec<u8>,
    #[serde(skip)]
    plan: String,
    #[serde(skip)]
    sites: Vec<(usize, usize)>,
    #[serde(skip)]
    ranges: Vec<(usize, usize, usize)>,
}
fn dependencies(satellites: &[Module]) -> Vec<&[u8]> {
    satellites.iter().rev().map(|m| m.code.as_slice()).collect()
}

impl Module {
    fn finish(&mut self, dependencies: &[&[u8]]) -> Result<()> {
        self.bytes = self.code.len();
        let at = create2_address(PROXY, &[0; 32], &deploy::creation(&self.code, dependencies)?);
        self.address = to_hex(at.as_slice());
        self.keccak256 = to_hex(&keccak(&self.code));
        Ok(())
    }
}

#[derive(Serialize, Deserialize, PartialEq)]
pub(super) struct Bundle {
    monolithic_bytes: usize,
    main: Module,
    satellites: Vec<Module>,
    #[serde(default)]
    warnings: Vec<String>,
}

pub(super) struct Partition {
    pub bundle: Bundle,
    pub price: u128,
    pub deploy: u64,
    pub plans: Vec<String>,
    pub joint: Option<String>,
    pub hot: Vec<usize>,
    pub expand: Vec<expansion::Batch>,
    pub exclusive: BTreeMap<String, u64>,
    pub leaf_cost: BTreeMap<String, u64>,
    pub hits: BTreeMap<String, u64>,
}

// Compare weighted totals without rounding the mean execution cost.
// With no samples the graph estimate represents a single invocation.
fn objective(deploy: u64, gas: u128, runs: u64, weight: u128) -> u128 {
    gas.saturating_mul(runs.into())
        .saturating_add(u128::from(deploy).saturating_mul(weight.max(1)))
}

impl Partition {
    pub fn beats(&self, other: &Self, runs: u64, weight: u128) -> bool {
        let rank = |p: &Self| {
            (
                objective(p.deploy, p.price, runs, weight),
                p.price,
                p.bundle.satellites.len(),
            )
        };
        rank(self) < rank(other)
    }
}

impl Graph {
    fn replicate_leaves(&mut self) -> bool {
        let mut changed = false;
        for i in 1..self.nodes.len() {
            let f = &self.nodes[i];
            if f.replicate
                || f.local
                || f.transform
                || f.slice_words != 0
                || f.bytes() >= self.limit / 2
                || self.edges.iter().any(|e| e.from == i)
            {
                continue;
            }
            let callers: BTreeSet<_> = self
                .edges
                .iter()
                .filter(|e| e.to == i && e.calls > 0)
                .map(|e| e.from)
                .collect();
            if callers.len() > 1 {
                self.nodes[i].replicate = true;
                changed = true;
            }
        }
        changed
    }

    fn profile(&self, bundle: &Bundle, cases: &[Case]) -> Result<Vec<u64>> {
        let mut gas = vec![0u64; self.nodes.len()];
        for case in cases {
            let trace = bundle.run(case)?.1;
            for (i, m) in std::iter::once(&bundle.main)
                .chain(&bundle.satellites)
                .enumerate()
            {
                let addr = if i == 0 {
                    evmrun::TARGET
                } else {
                    create2_address(PROXY, &[0; 32], &init_code(&m.code)?)
                };
                for (j, &(start, address)) in trace.contracts.iter().enumerate() {
                    if address != addr {
                        continue;
                    }
                    let end = trace
                        .contracts
                        .get(j + 1)
                        .map_or(trace.steps.len(), |r| r.0);
                    for &(pc, _, cost) in &trace.steps[start..end] {
                        let pos = m.ranges.partition_point(|r| r.0 <= pc);
                        if pos > 0 {
                            let (_, stop, id) = m.ranges[pos - 1];
                            if pc < stop {
                                gas[id] = gas[id].saturating_add(cost.saturating_mul(case.weight()));
                            }
                        }
                    }
                }
            }
        }
        Ok(gas)
    }

    fn ranked(&self, gas: &[u64]) -> Vec<usize> {
        let mut ranked: Vec<_> = (0..self.nodes.len()).filter(|&i| gas[i] > 0).collect();
        ranked.sort_by_key(|&i| std::cmp::Reverse(gas[i]));
        ranked
    }

    fn hot_frames(&self, ranked: &[usize]) -> Vec<usize> {
        ranked
            .iter()
            .take(tarn::codegen::Options::default().hot_frames.len())
            .map(|&i| if i == 0 { usize::MAX } else { self.nodes[i].id })
            .collect()
    }
}

// A cold layout may be too large to profile under a tight cap. Only
// return scheduling hints from this temporary in-memory pilot. Every
// candidate still goes through partition() with the manifest's cap.
pub(super) fn pilot_hot(path: &Path, code: &[u8], p: &Project, runs: u64) -> Result<Vec<usize>> {
    let cases = p.workload("Export")?;
    if cases.is_empty() || p.build.contracts(runs) >= 12 {
        return Ok(vec![]);
    }
    let graph = crate::read_graph("Export.graph");
    let names = fs::read_to_string("Export.frames")?;
    let mut g = frames(path, code, &names, &p.build, &graph, runs)?;
    g.contracts = 12;
    for (_, plan) in g.search()?.best {
        let Ok(bundle) = checked(g.link(code, &plan))? else { continue };
        if let Ok(gas) = checked(g.profile(&bundle, &cases)).map_err(|e| bundle.failed(path, e))? {
            return Ok(g.hot_frames(&g.ranked(&gas)));
        }
    }
    Ok(vec![])
}

/// What a step made of a cut, or why this one cannot be taken.
type Checked<T> = std::result::Result<T, String>;

/// Each step of a cut ends here: linking, the copies, the tests and the
/// workload. Only a refusal of this very cut lets the next one be tried. A
/// wrong answer, a broken invariant and a step that did not finish end the
/// search: the cuts share their code, and the next may only not show it. A
/// strict build takes no cut that misses a case either.
fn checked<T>(result: Result<T>) -> Result<Checked<T>> {
    let error = match result {
        Ok(value) => return Ok(Ok(value)),
        Err(e) => told(e),
    };
    if strict_candidates() && in_workload(&error) && fatal(&error).is_none() {
        return Err(broken(&format!("a cut failed in revm: {}", plain(&error))).into());
    }
    if settled(&error) { Ok(Err(error)) } else { Err(strictly(error).into()) }
}

/// The first cut that links and passes every case, with its plan. `failure`
/// has why the first of the others did not pass.
fn pilot<'a>(
    path: &Path,
    cuts: impl Iterator<Item = (Vec<usize>, Result<Bundle>)>,
    cases: impl Iterator<Item = &'a Case> + Clone,
    entry: &str,
    failure: &mut Option<String>,
) -> Result<Option<(Vec<usize>, Bundle)>> {
    'cuts: for (cut, bundle) in cuts {
        let Ok(bundle) = checked(bundle)? else { continue };
        for case in cases.clone() {
            let entry = failure.is_none().then_some(entry);
            if let Err(e) = checked(bundle.run_with_entry(case, entry)).map_err(|e| bundle.failed(path, e))? {
                failure.get_or_insert_with(|| within("no pilot passed the workload", &e));
                continue 'cuts;
            }
        }
        return Ok(Some((cut, bundle)));
    }
    Ok(None)
}

/// The weighted gas of a cut.
fn cut_gas(path: &Path, bundle: &Bundle, workload: &[Case]) -> Result<Checked<u128>> {
    let mut gas = 0u128;
    for case in workload {
        match checked(bundle.measure(case)).map_err(|e| bundle.failed(path, e))? {
            Ok(used) => gas = gas.checked_add(case.cost(used)).ok_or("weighted gas overflow")?,
            Err(why) => return Ok(Err(why)),
        }
    }
    Ok(Ok(gas))
}

impl Graph {
    /// A cut of `code` through every step up to its proof, with the gas of
    /// the workload.
    fn passes(&self, path: &Path, code: &[u8], cut: &[usize], checks: &[Case], workload: &[Case]) -> Result<Checked<(Bundle, u128)>> {
        let bundle = match checked(self.link(code, cut))? {
            Ok(bundle) => bundle,
            Err(why) => return Ok(Err(why)),
        };
        if let Some(why) = bundle.unknown_copy()? {
            return Ok(Err(refusal("partition", "copies", why)));
        }
        if let Err(why) = cut_gas(path, &bundle, checks)? {
            return Ok(Err(why));
        }
        Ok(cut_gas(path, &bundle, workload)?.map(|gas| (bundle, gas)))
    }
}

/// The objective, the gas and the number of satellites: the least wins, and
/// the first of equal ones.
type Rank = (u128, u128, usize);

/// The cheapest cut that `check` lets pass, and which of `variants` it is of.
/// Each search has its shortlist for each number of contracts, by estimates.
/// `pilot` is a cut of the first variant that ran already. The estimates may
/// have put it past the shortlist, so it is checked in any case.
fn cheapest<T>(
    variants: &mut [(Graph, Search)],
    pilot: Option<&[usize]>,
    automatic: bool,
    mut check: impl FnMut(usize, &Graph, u128, &[usize]) -> Result<Checked<(Rank, T)>>,
) -> Result<(T, usize)> {
    let mut winner: Option<(Rank, T, usize)> = None;
    let mut refused = None;
    let mut pilot = pilot;
    let limit = variants[0].0.contracts.min(variants[0].0.nodes.len());
    let mut offer = |winner: &mut Option<(Rank, T, usize)>, kind: usize, g: &Graph, estimate: u128, cut: &[usize]| -> Result<()> {
        match check(kind, g, estimate, cut)? {
            Ok((rank, made)) => {
                if winner.as_ref().is_none_or(|(best, ..)| rank < *best) {
                    *winner = Some((rank, made, kind));
                }
            }
            Err(why) => {
                println!("  Cut estimate {estimate} rejected · {}", plain(&why));
                refused = Some(why);
            }
        }
        Ok(())
    };
    // Try sharing and replication at the same budget before deciding
    // whether the next contract recovered its deployment cost.
    for count in if automatic { 2..=limit } else { limit..=limit } {
        let previous = winner.as_ref().map(|(rank, ..)| *rank);
        for (kind, (g, search)) in variants.iter_mut().enumerate() {
            let cuts = search.take(count);
            if automatic && count < limit && g.nodes.len() > 14 {
                for (_, plan) in &cuts {
                    search.grow(g, plan, count);
                }
            }
            for ((estimate, _), plan) in cuts {
                if plan.iter().all(|&bin| bin == 0) {
                    continue;
                }
                pilot = pilot.filter(|cut| kind != 0 || *cut != plan.as_slice());
                offer(&mut winner, kind, g, estimate, &plan)?;
            }
        }
        // Infeasible budgets before the first successful cut are not a plateau.
        if let (Some((old, ..)), Some(((new, ..), ..))) = (previous, &winner) {
            if *new >= old {
                break;
            }
        }
    }
    if let Some(cut) = pilot {
        let g = &variants[0].0;
        offer(&mut winner, 0, g, g.score(cut).0, cut)?;
    }
    match winner {
        Some((_, made, kind)) => Ok((made, kind)),
        None => Err(refused.unwrap_or_else(|| "no candidate partition".into()).into()),
    }
}

pub(super) fn partition(
    path: &Path,
    code: &[u8],
    p: &Project,
    module: &str,
    runs: u64,
    plan_inline: bool,
    prior: Option<&BTreeMap<String, u64>>,
) -> Result<Partition> {
    let workload = p.workload(module)?;
    let checks = p.strict_checks(module, workload.len())?;
    let graph = crate::read_graph(&format!("{module}.graph"));
    let names = fs::read_to_string(format!("{module}.frames"))?;
    let mut g = frames(path, code, &names, &p.build, &graph, runs)?;
    let automatic = p.build.max_contracts.is_none();
    // Carry call rates across exports by source pair. Expanded graphs
    // renumber objects and change PCs. A blind pilot can exhaust Osaka's
    // gas cap on a hot boundary before producing any useful samples.
    let key = |nodes: &[Frame], e: &Edge| format!("{}@{}", nodes[e.to].name, nodes[e.from].name);
    if let Some(prior) = prior {
        let mut sites = BTreeMap::new();
        for e in &g.edges {
            *sites.entry(key(&g.nodes, e)).or_insert(0u64) += 1;
        }
        for e in &mut g.edges {
            let pair = key(&g.nodes, e);
            if let Some(hits) = prior.get(&pair) {
                e.calls = hits.div_ceil(sites[&pair]);
            }
        }
    }
    let pilot_counts = automatic && workload.is_empty();
    let mut search = match g.search_counts(pilot_counts) {
        Ok(s) => s,
        Err(_) if g.replicate_leaves() => g.search_counts(pilot_counts)?,
        Err(e) => return Err(e),
    };
    let mut proven = None;
    if !workload.is_empty() {
        // A failing test may reject every layout before the test loop can
        // run. Keep the first case failure and its trace for that path.
        let mut failure = None;
        let mut first = |g: &Graph, search: &Search| {
            let cuts = search.best.iter().map(|(_, cut)| (cut.clone(), g.link(code, cut)));
            pilot(path, cuts, workload.iter().chain(&checks), &p.entry, &mut failure)
        };
        let mut picked = first(&g, &search)?;
        if picked.is_none() && g.replicate_leaves() {
            search = g.search()?;
            picked = first(&g, &search)?;
        }
        let (cut, pilot) = picked
            .ok_or_else(|| failure.unwrap_or_else(|| "no pilot passed the workload".into()))?;
        let mut counts = BTreeMap::<usize, (u64, Vec<(usize, u64)>)>::new();
        let mut lengths = BTreeMap::new();
        let transforms: BTreeMap<_, _> = g
            .edges
            .iter()
            .filter(|e| g.nodes[e.to].transform)
            .map(|e| (e.pc, e.to))
            .collect();
        for (test, case) in workload.iter().enumerate() {
            let trace = pilot.run(case)?.1;
            for (i, m) in std::iter::once(&pilot.main)
                .chain(&pilot.satellites)
                .enumerate()
            {
                let addr = if i == 0 {
                    evmrun::TARGET
                } else {
                    create2_address(PROXY, &[0; 32], &init_code(&m.code)?)
                };
                for &(pc, site) in &m.sites {
                    if let Some(jump) = trace.jumps.get(&(addr, pc)) {
                        if let (Some(&i), Some(n)) = (transforms.get(&site), jump.second) {
                            let len = lengths.entry(i).or_insert(0);
                            *len = (*len).max(n as usize);
                        }
                        let (calls, cases) = counts.entry(site).or_default();
                        *calls = calls.saturating_add(jump.calls.saturating_mul(case.weight()));
                        cases.push((test, case.weight()));
                    }
                }
            }
        }
        for e in &mut g.edges {
            (e.calls, e.cases) = counts.remove(&e.pc).unwrap_or_default();
        }
        for (i, n) in lengths {
            g.nodes[i].array_words = n;
        }
        proven = Some(cut);
        let initial = search;
        search = g.search_counts(automatic).unwrap_or_default();
        for (_, plan) in initial.best {
            search.offer(&g, plan);
        }
        println!(
            "  PGO · {} cases · {} candidates",
            workload.len(),
            search.best.len()
        );
    }
    if search.visits > 0 {
        println!(
            "  Branch-and-bound · {} visits · {}",
            search.visits,
            if search.capped {
                "work cap reached"
            } else {
                "exact surrogate optimum"
            }
        );
    }
    let weight = workload.iter().map(|case| u128::from(case.weight())).sum();
    let mut variants = vec![(g, search)];
    if !workload.is_empty() {
        let mut replica = variants[0].0.clone();
        if replica.replicate_leaves() {
            if let Ok(cuts) = replica.search_counts(automatic) {
                variants.push((replica, cuts));
            }
        }
    }
    let ((bundle, gas, deploy), kind) = cheapest(&mut variants, proven.as_deref(), automatic, |kind, g, estimate, plan| {
        let (mut bundle, mut gas) = match g.passes(path, code, plan, &checks, &workload)? {
            Ok(passed) => passed,
            Err(why) => return Ok(Err(why)),
        };
        if workload.is_empty() {
            // With no samples, price the remaining frame transitions as well
            // as the cut. Otherwise every legal expansion would tie at zero.
            gas = estimate
                + g.edges
                    .iter()
                    .map(|e| {
                        let f = &g.nodes[e.to];
                        u128::from(e.floor) * (24 + 3 * (f.inputs + f.outputs)) as u128
                    })
                    .sum::<u128>();
        } else {
            println!(
                "  Cut estimate {estimate} · revm {gas} gas · {} contracts{}",
                1 + bundle.satellites.len(),
                if kind != 0 { " · leaf replication" } else { "" }
            );
            for e in &g.edges {
                if e.calls == 0 && plan[e.from] != plan[e.to] && !g.nodes[e.to].replicate {
                    bundle.warnings.push(format!(
                        "unexecuted cut {} → {} (site {}, static floor {})",
                        g.nodes[e.from].name, g.nodes[e.to].name, e.pc, e.floor
                    ));
                }
            }
        }
        let (_, deploy) = bundle.deployment_gas()?;
        let rank = (objective(deploy, gas, runs, weight), gas, bundle.satellites.len());
        Ok(Ok((rank, (bundle, gas, deploy))))
    })?;
    let (g, _) = variants.swap_remove(kind);
    let price = gas;
    let gas = g.profile(&bundle, &workload)?;
    let ranked = g.ranked(&gas);
    let hot = g.hot_frames(&ranked);
    let expand = if path.with_extension("low").exists() && tarn::simplify::eligible(&graph) {
        g.loop_batches(&graph, &bundle, &ranked)
    } else {
        vec![]
    };
    let exclusive = g
        .nodes
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.clone(), gas[i]))
        .collect();
    let mut entries = vec![0u64; gas.len()];
    for e in &g.edges {
        entries[e.to] = entries[e.to].saturating_add(e.calls);
    }
    let mut hits = BTreeMap::new();
    let mut leaf_cost = BTreeMap::new();
    for e in &g.edges {
        let key = key(&g.nodes, e);
        *hits.entry(key.clone()).or_default() += e.calls;
        *leaf_cost.entry(key).or_default() +=
            ((gas[e.to] as u128 * e.calls as u128) / entries[e.to].max(1) as u128) as u64;
    }
    let (plans, joint) = if plan_inline && path.with_extension("low").exists() {
        g.expansions(&graph, &bundle, &p.build, !workload.is_empty())
    } else {
        (vec![], None)
    };
    Ok(Partition {
        bundle,
        price,
        deploy,
        plans,
        joint,
        hot,
        expand,
        exclusive,
        leaf_cost,
        hits,
    })
}
