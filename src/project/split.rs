//! Partition independently emitted FN objects. All addresses and continuations come from
//! backend relocation records, never a search for PUSH patterns in bytecode.
use super::*;
use adder::pack::init_code;
use evmrun::{create2_address, keccak, to_hex, PROXY};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default, Deserialize, PartialEq)]
#[serde(rename_all = "lowercase")]
enum Mode {
    #[default]
    Auto,
    Never,
}

#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Settings {
    #[serde(default)]
    split: Mode,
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
        self.split == Mode::Auto && !self.external_rom
    }
    fn contracts(&self) -> usize {
        self.max_contracts.unwrap_or(8)
    }
    pub fn validate(&self) -> Result<()> {
        if self
            .max_module_bytes
            .is_some_and(|b| !(1..=CODE_LIMIT).contains(&b))
            || self.max_proof_weight == Some(0)
            || self.contracts() == 0
        {
            return Err(
                "max_module_bytes must be 1..24576, max_contracts and max_proof_weight must be positive".into(),
            );
        }
        Ok(())
    }
    pub fn exceeds(&self, path: &Path, code: &[u8]) -> Result<bool> {
        if self.split == Mode::Never {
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
        if self.split == Mode::Never {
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
    cases: Vec<usize>,
}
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
        for &case in if e.cases.is_empty() {
            &[0][..]
        } else {
            &e.cases
        } {
            if self.cold.insert((case, bin)) {
                self.gas += 2600 - 100;
            }
            let high = self.high.entry((case, sender)).or_default();
            if end > *high {
                self.gas += memory(end as u128) - memory(*high as u128);
                *high = end;
            }
        }
        self.gas += g.cost(e);
    }
}

const MAX_VISITS: usize = 200_000;
const TOP: usize = 3;

#[derive(Default)]
struct Search {
    best: Vec<((u128, usize), Vec<usize>)>,
    visits: usize,
    capped: bool,
}
impl Search {
    fn offer(&mut self, g: &Graph, p: Vec<usize>) {
        let Some(p) = g.ordered(p) else { return };
        if !g.feasible(&p) {
            return;
        }
        let item = (g.score(&p), p);
        if let Err(i) = self.best.binary_search(&item) {
            if i < TOP {
                self.best.insert(i, item);
                self.best.truncate(TOP);
            }
        }
    }

    // Restricted growth strings enumerate each unlabeled placement once.
    // Decided cuts, cold bins and committed bytes can only grow.
    fn visit(&mut self, g: &Graph, groups: &[usize], p: &mut [usize], at: usize, last: usize) {
        if self.visits == MAX_VISITS {
            self.capped = true;
            return;
        }
        self.visits += 1;
        let mut sizes = [(0usize, 0usize); 14];
        let mut cut = BTreeSet::new();
        let mut wrappers = BTreeSet::new();
        let mut lower = Overhead::default();
        for (i, f) in g.nodes.iter().enumerate() {
            if groups[i] >= at {
                continue;
            }
            let bin = &mut sizes[p[i]];
            if p[i] != 0 && bin.0 == 0 {
                bin.0 += 3;
            }
            bin.0 += f.bytes();
            bin.1 += f.work;
        }
        for e in &g.edges {
            if groups[e.from] >= at || groups[e.to] >= at || p[e.from] == p[e.to] {
                continue;
            }
            let f = &g.nodes[e.to];
            if f.replicate {
                continue;
            }
            if p[e.to] == 0 || f.local {
                return;
            }
            if cut.insert((p[e.from], e.to)) {
                sizes[p[e.from]].0 += f.stub();
            }
            if wrappers.insert(e.to) {
                sizes[p[e.to]].0 += f.wrapper();
            }
            lower.add(g, e, p[e.from], p[e.to]);
        }
        if sizes.iter().any(|&(b, w)| b > g.limit || w > g.cap) {
            return;
        }
        if self.best.len() == TOP && (lower.gas, last) > self.best[TOP - 1].0 {
            return;
        }
        if !groups.contains(&at) {
            self.offer(g, p.to_vec());
            return;
        }
        for bin in 0..=(last + 1).min(g.contracts - 1) {
            for (i, &id) in groups.iter().enumerate() {
                if id == at {
                    p[i] = bin;
                }
            }
            self.visit(g, groups, p, at + 1, last.max(bin));
            if self.capped {
                break;
            }
        }
    }
}

impl Graph {
    // Restricted growth labels follow source order (often leaves first).
    // Order the quotient graph, keeping Main first. A contraction can
    // create a cycle even though the source graph itself is acyclic.
    fn ordered(&self, p: Vec<usize>) -> Option<Vec<usize>> {
        if self
            .edges
            .iter()
            .all(|e| self.nodes[e.to].replicate || p[e.from] <= p[e.to])
        {
            return Some(p);
        }
        let n = 1 + p.iter().max()?;
        let mut degree = vec![0; n];
        let mut children = vec![vec![]; n];
        for e in &self.edges {
            let (a, b) = (p[e.from], p[e.to]);
            if a != b && !self.nodes[e.to].replicate {
                if b == 0 {
                    return None;
                }
                children[a].push(b);
                degree[b] += 1;
            }
        }
        let mut ready: BTreeSet<_> = (0..n).filter(|&i| degree[i] == 0).collect();
        let mut rank = vec![0; n];
        for i in 0..n {
            let b = ready.pop_first()?;
            rank[b] = i;
            for &c in &children[b] {
                degree[c] -= 1;
                if degree[c] == 0 {
                    ready.insert(c);
                }
            }
        }
        Some(p.into_iter().map(|b| rank[b]).collect())
    }

    fn cost(&self, e: &Edge) -> u128 {
        let f = &self.nodes[e.to];
        let words = (f.inputs + f.outputs) as u128;
        let copied = f.array_words as u128;
        // SWAP/PUSH/MSTORE in one VM, PUSH/load in the other. Include
        // dispatch, success branch, warm account and fresh child memory.
        let per_call = 100 + 60 + 15 * words + 6 * copied + memory((f.outputs as u128).max(copied));
        u128::from(e.calls.max(e.floor)) * per_call
    }
    fn score(&self, p: &[usize]) -> (u128, usize) {
        let mut gas = Overhead::default();
        for e in &self.edges {
            if p[e.from] != p[e.to] && !self.nodes[e.to].replicate {
                gas.add(self, e, p[e.from], p[e.to]);
            }
        }
        (gas.gas, *p.iter().max().unwrap())
    }
    fn feasible(&self, p: &[usize]) -> bool {
        p.iter().all(|&b| b < self.contracts) && self.excess(p) == Some((0, 0))
    }

    // Distinguish an illegal edge from a temporary capacity violation.
    // Moving a small function home can save more than its body size in
    // stub bytes, and several such moves may be needed before KL starts.
    fn excess(&self, p: &[usize]) -> Option<(usize, usize)> {
        let mut sizes = vec![(0, 0); p.len()];
        let mut stubs = BTreeSet::new();
        let mut wrappers = BTreeSet::new();
        let mut anchored = vec![false; p.len()];
        for (i, f) in self.nodes.iter().enumerate() {
            let bin = &mut sizes[p[i]];
            if p[i] != 0 && bin.0 == 0 {
                bin.0 += 3;
            }
            bin.0 += f.bytes();
            bin.1 += f.work;
        }
        for e in &self.edges {
            let (a, b) = (p[e.from], p[e.to]);
            if a == b {
                anchored[e.to] = true;
                continue;
            }
            if !stubs.insert((a, e.to)) {
                continue;
            }
            let f = &self.nodes[e.to];
            if f.replicate {
                sizes[a].0 += f.bytes();
                sizes[a].1 += f.work;
            } else {
                if a >= b || f.local {
                    return None;
                }
                sizes[a].0 += f.stub();
                if wrappers.insert(e.to) {
                    sizes[b].0 += f.wrapper();
                }
            }
        }
        if self
            .nodes
            .iter()
            .enumerate()
            .any(|(i, f)| f.replicate && !anchored[i])
        {
            return None;
        }
        Some(sizes.into_iter().fold((0, 0), |(bytes, work), (b, w)| {
            (
                bytes + b.saturating_sub(self.limit),
                work + w.saturating_sub(self.cap),
            )
        }))
    }
    // KL pair exchanges and single moves. Lock a vertex after use in a
    // pass, committing only the best prefix, including across neutral moves.
    fn refine(&self, mut p: Vec<usize>) -> Vec<usize> {
        loop {
            let mut cur = p.clone();
            let mut locked = vec![false; p.len()];
            locked[0] = true;
            let before = self.score(&p);
            for _ in 1..p.len() {
                let mut best = None;
                for i in 1..p.len() {
                    if locked[i] {
                        continue;
                    }
                    let mut try_it = |q: Vec<usize>, j: usize| {
                        let Some(q) = self.ordered(normalize(q)) else {
                            return;
                        };
                        if self.feasible(&q) {
                            let trial = (self.score(&q), i, j, q);
                            if best.as_ref().is_none_or(|b| trial < *b) {
                                best = Some(trial)
                            }
                        }
                    };
                    for j in i + 1..p.len() {
                        if !locked[j] && cur[i] != cur[j] {
                            let mut q = cur.clone();
                            q.swap(i, j);
                            try_it(q, j);
                        }
                    }
                    for b in 0..=*cur.iter().max().unwrap() {
                        if cur[i] != b {
                            let mut q = cur.clone();
                            q[i] = b;
                            try_it(q, i)
                        }
                    }
                }
                let Some((score, i, j, q)) = best else { break };
                locked[i] = true;
                locked[j] = true;
                cur = q;
                if score < self.score(&p) {
                    p = cur.clone()
                }
            }
            if self.score(&p) >= before {
                return p;
            }
        }
    }
    #[cfg(test)]
    fn plan(&self) -> Result<Vec<usize>> {
        Ok(self.search()?.best.remove(0).1)
    }

    // Contracting an edge also contracts all paths between its
    // endpoints. Otherwise a path through a third bin creates a cycle.
    // Use the same closure to repair mandatory groups before packing.
    fn contract_paths(&self, p: &[usize], a: usize, b: usize) -> Vec<usize> {
        let reachable = |start: usize, reverse: bool| {
            let mut seen = vec![false; p.len()];
            seen[start] = true;
            loop {
                let mut changed = false;
                for e in &self.edges {
                    if self.nodes[e.to].replicate {
                        continue;
                    }
                    let (u, v) = if reverse {
                        (p[e.to], p[e.from])
                    } else {
                        (p[e.from], p[e.to])
                    };
                    if seen[u] && !seen[v] {
                        seen[v] = true;
                        changed = true;
                    }
                }
                if !changed {
                    return seen;
                }
            }
        };
        let from = reachable(a, false);
        let to = reachable(b, true);
        normalize(
            p.iter()
                .map(|&i| if from[i] && to[i] { a } else { i })
                .collect(),
        )
    }

    fn dag_seed(&self, mut p: Vec<usize>, hot_first: bool) -> Option<Vec<usize>> {
        if self.ordered(p.clone()).is_none() {
            for i in 0..p.len() {
                p = self.contract_paths(&p, p[i], p[i]);
            }
        }
        p = self.ordered(p)?;
        if hot_first {
            let mut edges: Vec<_> = self
                .edges
                .iter()
                .filter(|e| !self.nodes[e.to].replicate)
                .collect();
            edges.sort_by_key(|e| std::cmp::Reverse(self.cost(e)));
            for e in edges {
                if p[e.from] == p[e.to] {
                    continue;
                }
                let q = self.contract_paths(&p, p[e.from], p[e.to]);
                let trial = self.ordered(q)?;
                if self.excess(&trial) == Some((0, 0)) {
                    p = trial;
                }
            }
        }
        // Adjacent bins can always be contracted in this order without
        // forming a cycle. Retain that order across successful merges.
        let mut bin = 0;
        while bin < *p.iter().max()? {
            let trial = p
                .iter()
                .map(|&b| b - usize::from(b > bin))
                .collect::<Vec<_>>();
            if self.excess(&trial) == Some((0, 0)) {
                p = trial;
            } else {
                bin += 1;
            }
        }
        self.feasible(&p).then_some(p)
    }

    fn search(&self) -> Result<Search> {
        for f in &self.nodes {
            if f.bytes() > CODE_LIMIT || f.bytes() > self.limit || f.work > self.cap {
                return Err(format!("atomic frame {} ({} B, proof weight {}) exceeds module budget ({} B, weight {}, EIP-170 {CODE_LIMIT} B)",f.name,f.bytes(),f.work,self.limit,self.cap).into());
            }
        }
        let mut search = Search::default();
        let mut groups: Vec<_> = (0..self.nodes.len()).collect();
        for e in &self.edges {
            if self.nodes[e.to].local && !self.nodes[e.to].replicate {
                groups = merge(&groups, groups[e.from], groups[e.to]);
            }
        }
        // Source bodies form a DAG. Kahn order also works for shared callees.
        let mut degree = vec![0; self.nodes.len()];
        for e in &self.edges {
            degree[e.to] += 1;
        }
        let mut ready: BTreeSet<_> = (0..degree.len()).filter(|&i| degree[i] == 0).collect();
        let mut order = vec![0; degree.len()];
        for rank in 0..degree.len() {
            let i = ready.pop_first().ok_or("cyclic FN dependency")?;
            order[i] = rank;
            for e in self.edges.iter().filter(|e| e.from == i) {
                degree[e.to] -= 1;
                if degree[e.to] == 0 {
                    ready.insert(e.to);
                }
            }
        }
        for seed in 0..4 {
            if let Some(p) = self.seed(seed, &order) {
                search.offer(self, self.refine(p.clone()));
                search.offer(self, p);
            }
        }
        // Also try contiguous pieces of a topological ordering, including
        // chains too large to fit any star. Merge private dependencies
        // first and anchor a replicated leaf at its busiest caller.
        for i in (1..self.nodes.len()).filter(|&i| self.nodes[i].replicate) {
            let e = self
                .edges
                .iter()
                .filter(|e| e.to == i)
                .max_by_key(|e| e.calls)
                .unwrap();
            groups = merge(&groups, groups[e.from], groups[i]);
        }
        for hot_first in [false, true] {
            if let Some(q) = self.dag_seed(groups.clone(), hot_first) {
                search.offer(self, self.refine(q.clone()));
                search.offer(self, q);
            }
        }
        if *groups.iter().max().unwrap() < 14 {
            search.visit(self, &groups, &mut vec![0; groups.len()], 1, 0);
        } else if search.best.len() < TOP {
            // Converging seeds can leave only one placement. Keep legal
            // neighbors for measurement, including swaps of full bins.
            for (_, p) in search.best.clone() {
                for i in 1..p.len() {
                    for b in 0..=*p.iter().max().unwrap() + 1 {
                        if b != p[i] {
                            let mut q = p.clone();
                            q[i] = b;
                            search.offer(self, normalize(q));
                        }
                    }
                    for j in i + 1..p.len() {
                        if p[i] != p[j] {
                            let mut q = p.clone();
                            q.swap(i, j);
                            search.offer(self, normalize(q));
                        }
                    }
                }
            }
        }
        if search.best.is_empty() {
            return Err("no feasible stateless FN cut including dispatcher and call stubs; raise the module budgets or expose smaller frames".into());
        }
        Ok(search)
    }

    fn seed(&self, seed: usize, order: &[usize]) -> Option<Vec<usize>> {
        let mut p: Vec<usize>;
        let mut edges: Vec<_> = self.edges.iter().collect();
        edges.sort_by_key(|e| {
            let key = match seed {
                0 => u128::MAX - self.cost(e),
                1 => order[e.to] as u128,
                2 => u128::MAX - order[e.to] as u128,
                _ => u128::MAX - self.nodes[e.to].bytes() as u128,
            };
            (key, e.from, e.to, e.pc)
        });
        // Coarsen non-entry callees with their callers. If a component is
        // too large, promote its caller and ancestors to Main and retry.
        let mut home = BTreeSet::from([0]);
        loop {
            p = (0..self.nodes.len())
                .map(|i| if home.contains(&i) { 0 } else { i })
                .collect();
            for e in &edges {
                if !self.nodes[e.to].replicate
                    && (!home.contains(&e.from) || self.nodes[e.to].local)
                {
                    p = merge(&p, p[e.from], p[e.to]);
                }
            }
            for e in &edges {
                if self.nodes[e.to].replicate {
                    p[e.to] = p[e.from];
                }
            }
            p = normalize(p);
            while let Some((bytes, work)) = self.excess(&p) {
                if (bytes, work) == (0, 0) {
                    break;
                }
                let repair = edges
                    .iter()
                    .filter(|e| p[e.from] == 0 && p[e.to] != 0)
                    .filter_map(|e| {
                        let q = merge(&p, 0, p[e.to]);
                        let (b, w) = self.excess(&q)?;
                        (b <= bytes && w <= work && (b, w) != (bytes, work)).then_some((
                            (b, w),
                            self.score(&q),
                            q,
                        ))
                    })
                    .min();
                let Some((_, _, q)) = repair else { break };
                p = q;
            }
            if self.excess(&p) == Some((0, 0)) {
                break;
            }
            let Some(e) = edges
                .iter()
                .find(|e| !home.contains(&e.from) && !home.contains(&e.to))
            else {
                break;
            };
            home.insert(e.from);
            // A newly local function needs all of its callers at home.
            loop {
                let old = home.len();
                for e in &edges {
                    if home.contains(&e.to) {
                        home.insert(e.from);
                    }
                }
                if home.len() == old {
                    break;
                }
            }
        }
        for e in edges {
            let q = merge(&p, p[e.from], p[e.to]);
            if self.excess(&q) == Some((0, 0)) {
                p = q
            }
        }
        if self.excess(&p) != Some((0, 0)) {
            return None;
        }
        // Pack remaining disconnected groups without adding a boundary.
        let mut i = 1;
        while i <= *p.iter().max().unwrap() {
            let mut j = i + 1;
            while j <= *p.iter().max().unwrap() {
                let q = merge(&p, i, j);
                if self.excess(&q) == Some((0, 0)) {
                    p = q
                } else {
                    j += 1
                }
            }
            i += 1;
        }
        self.feasible(&p).then_some(p)
    }
}

type Relocations = (usize, Vec<usize>, Vec<(usize, usize)>, Vec<(usize, usize)>);
// Array frame names enumerate definitions. The graph also numbers
// counted loop bodies, which have no entry in that list.
pub(super) fn array_names<'a>(graph: &adder::graph::Parsed, names: &[&'a str]) -> Vec<&'a str> {
    let calls: BTreeSet<_> = std::iter::once(&graph.graph)
        .chain(graph.bodies.iter().map(|b| &b.graph))
        .flat_map(|g| &g.loops)
        .filter(|lp| lp.count.is_none())
        .map(|lp| lp.body as usize)
        .collect();
    let mut aligned = vec!["-"; graph.bodies.len()];
    if calls.len() == names.len() {
        for (i, name) in calls.into_iter().zip(names) {
            aligned[i] = name;
        }
    }
    aligned
}

// Mirror Dense.safeBelow. A frame may receive its own checked window,
// but all projections reached from it must be independent of calldata.
fn indirect_reads(graph: &adder::graph::Parsed, source: &[usize]) -> Option<Vec<bool>> {
    use adder::graph::FNode::*;
    let mut closed = BTreeSet::new();
    let mut local = Vec::new();
    for &b in source {
        let body = &graph.bodies.get(b)?.graph;
        let indirect = body.loops.iter().any(|lp| !closed.contains(&(lp.body as usize)));
        local.push(indirect);
        if !indirect && !body.nodes.iter().any(|n| matches!(n,
            Word(..) | Input(..) | Read(..) | Size | Value | Pre(_, _, true, ..)
                | HashData(..) | ACopy(..)
        )) {
            closed.insert(b);
        }
    }
    Some(local)
}

fn frames(
    path: &Path,
    code: &[u8],
    names: &str,
    settings: &Settings,
    graph: &adder::graph::Parsed,
) -> Result<Graph> {
    let no_cut = || {
        format!("atomic entry or array-state component ({} B) has no eligible FN cut; EIP-170 limit {CODE_LIMIT} B",code.len())
    };
    let arrays = path.with_extension("low").exists();
    let relative = path.with_extension("obj").exists();
    if !path.with_extension("reloc").exists() {
        return Err(no_cut().into());
    }
    let (end, jumps, calls, mut refs): Relocations =
        serde_json::from_slice(&fs::read(path.with_extension("reloc"))?)?;
    let plan = fs::read_to_string(path.with_extension("plan"))?;
    let facts = fs::read_to_string(path.with_extension("facts"))?;
    let source: Vec<usize> = if arrays {
        (0..graph.bodies.len()).collect()
    } else {
        facts
            .lines()
            .filter_map(|l| l.strip_prefix("B ")?.parse().ok())
            .collect()
    };
    let names: Vec<_> = names.split_whitespace().collect();
    let names = if arrays {
        array_names(graph, &names)
    } else {
        names
    };
    let mut nodes = vec![Frame {
        name: "Main".into(),
        ..Frame::default()
    }];
    for line in plan.lines() {
        if let Some(header) = line.strip_prefix("FN ") {
            let fields = header
                .split_whitespace()
                .map(str::parse::<usize>)
                .collect::<std::result::Result<Vec<_>, _>>()?;
            let [id, start, inputs, outputs] = fields[..] else {
                return Err(no_cut().into());
            };
            let name = source
                .get(id)
                .and_then(|&b| names.get(b))
                .filter(|s| **s != "-")
                .map_or_else(|| format!("FN{id}"), |s| s.to_string());
            nodes.push(Frame {
                name,
                id,
                start,
                inputs,
                outputs,
                ..Frame::default()
            });
        } else {
            let f = nodes.last_mut().unwrap();
            f.plan.push_str(line);
            f.plan.push('\n');
        }
    }
    let lo = if arrays {
        Some(
            plan.lines()
                .next()
                .and_then(|l| l.strip_prefix("REGIONS "))
                .ok_or_else(no_cut)?
                .parse()?,
        )
    } else {
        None
    };
    for i in 0..nodes.len() {
        let stop = nodes.get(i + 1).map_or(end, |f| f.start);
        let f = &mut nodes[i];
        f.end = stop;
        f.relative = relative;
        f.lo = lo;
        f.work = weight(&code[f.start..stop]);
    }
    let owner = |pc| nodes.partition_point(|f| f.start <= pc) - 1;
    // Body numbers decrease along calls. Propagate the deepest enclosing
    // count through wrappers as well as through nested counted bodies.
    let mut nesting = vec![0u32; graph.bodies.len() + 1];
    for i in (0..nesting.len()).rev() {
        let unit = graph.bodies.get(i).map_or(&graph.graph, |b| &b.graph);
        for lp in &unit.loops {
            let depth = nesting[i] + u32::from(lp.count.is_some());
            let child = &mut nesting[lp.body as usize];
            *child = (*child).max(depth);
        }
    }
    let mut edges = vec![];
    for (site, id) in calls {
        let from = owner(site);
        let to = nodes
            .iter()
            .enumerate()
            .skip(1)
            .find(|(_, f)| f.id == id)
            .ok_or_else(no_cut)?
            .0;
        let d = nesting[source[id]];
        edges.push(Edge {
            from,
            to,
            pc: site + 2,
            calls: 0,
            floor: loop_floor(d),
            cases: vec![],
        });
    }
    refs.sort_by_key(|x| x.1);
    let data: Vec<_> = refs
        .iter()
        .enumerate()
        .map(|(i, &(pc, off))| {
            let stop = refs
                .get(i + 1)
                .map_or(code.len(), |r| end + r.1)
                .min(code.len());
            (owner(pc), pc, code[(end + off).min(stop)..stop].to_vec())
        })
        .collect();
    for (i, pc, buf) in data {
        nodes[i].data.push((pc, buf))
    }
    let local = indirect_reads(graph, &source).ok_or_else(no_cut)?;
    // Use the same inclusive allocation bounds as array lowering.
    // A dynamic length with no tighter static estimate gets a prior.
    let mut lengths = BTreeMap::<usize, usize>::new();
    if arrays {
        let units = std::iter::once((&graph.graph, &graph.requires))
            .chain(graph.bodies.iter().map(|b| (&b.graph, &b.requires)));
        for (unit, requires) in units {
            if !unit
                .loops
                .iter()
                .any(|lp| lp.count.is_none() && !lp.ainit.is_empty())
            {
                continue;
            }
            let bounds = adder::arrays::allocation_bounds(unit, &graph.bodies, requires);
            for lp in unit.loops.iter().filter(|lp| lp.count.is_none()) {
                if let [x] = lp.ainit[..] {
                    let words = bounds[x as usize].unwrap_or(256) as usize;
                    let n = lengths.entry(lp.body as usize).or_default();
                    *n = (*n).max(words);
                }
            }
        }
    }
    for (i, f) in nodes.iter_mut().enumerate().skip(1) {
        f.local = *local.get(f.id).ok_or_else(no_cut)?;
        let body = &graph.bodies[source[f.id]];
        use adder::graph::FNode::*;
        let literal = |x: u32| match body.graph.nodes[x as usize] {
            Num(k) => usize::try_from(k).ok(),
            _ => None,
        };
        let mut end = 32 * f.inputs;
        for n in &body.graph.nodes {
            let parts = match *n {
                Word(..) | Input(..) | Read(..) | Size | Value | ACopy(..) => {
                    f.local = true;
                    break;
                }
                Pre(_, _, true, xs, _) => xs.words(),
                HashData(o, n, _) => vec![o, n],
                _ => continue,
            };
            let [o, n] = parts[..] else {
                f.local = true;
                break;
            };
            // Dense.sliceLimit proves the same upper bound for a masked
            // length. Copy the entire bounded window even on a short call.
            let bound = match body.graph.nodes[n as usize] {
                And(a, _) if matches!(body.graph.nodes[a as usize], Num(_)) => literal(a),
                And(_, b) => literal(b),
                _ => literal(n),
            };
            let (Some(off), Some(len)) = (literal(o), bound) else {
                f.local = true;
                break;
            };
            // Leave the ID and argument prefix intact. Keep absolute
            // offsets so the child reads exactly the checked source slice.
            end = end.max(off.saturating_add(len));
            if !arrays || off < 32 * f.inputs || end > 65504 || !body.anext.is_empty() {
                f.local = true;
                break;
            }
            f.slice_words = end.div_ceil(32) - f.inputs;
        }
        if f.slice_words != 0 {
            f.array_words = f.slice_words;
            f.local |= edges.iter().any(|e| e.to == i && e.floor > 1);
        }
        if arrays {
            if let [mut out] = body.anext[..] {
                while let ASet(prev, _, _) = body.graph.nodes[out as usize] {
                    out = prev;
                }
                f.transform = matches!(body.graph.nodes[out as usize], AVar(0))
                    && f.inputs == 3
                    && f.outputs == 2
                    && body.next.is_empty()
                    && body.requires.is_empty();
            }
            if f.transform {
                f.local |= edges.iter().any(|e| e.to == i && e.floor > 1);
                if let Some(&words) = lengths.get(&f.id) {
                    f.array_words = words;
                } else {
                    f.local = true;
                }
                continue;
            }
            // Cursor-free leaves have no valid remote stub ABI.
            let cursor_free = std::iter::once(&graph.graph)
                .chain(graph.bodies.iter().map(|b| &b.graph))
                .flat_map(|g| &g.loops)
                .any(|lp| lp.body as usize == f.id && lp.init.len() == f.inputs);
            // A shared local leaf need not force all its callers into
            // the same bin. There is no stub ABI in this layout.
            f.replicate = cursor_free
                && !f.local
                && f.bytes() < 2048
                && body.graph.loops.is_empty()
                && edges
                    .iter()
                    .filter(|e| e.to == i)
                    .map(|e| e.from)
                    .collect::<BTreeSet<_>>()
                    .len()
                    > 1;
            f.local |= cursor_free;
            f.local |= !(1..=16).contains(&f.inputs)
                || f.outputs > 16
                || !body.anext.is_empty()
                || body
                    .graph
                    .nodes
                    .iter()
                    .any(|n| matches!(n, adder::graph::FNode::AVar(_)));
        }
    }
    Ok(Graph {
        nodes,
        edges,
        jumps,
        limit: settings.max_module_bytes.unwrap_or(CODE_LIMIT),
        contracts: settings.contracts(),
        cap: settings.max_proof_weight.unwrap_or(usize::MAX),
    })
}

fn push(code: &mut Vec<u8>, v: usize) {
    code.push(0x61);
    code.extend(u16::try_from(v).expect("PUSH2 offset").to_be_bytes());
}
fn patch(code: &mut [u8], site: usize, v: usize) {
    code[site..site + 2].copy_from_slice(&u16::try_from(v).expect("PUSH2 offset").to_be_bytes());
}
const SCRATCH: usize = 4096;
// Child clamps untrusted lengths to 32 bits and copies the payload to
// region zero. It returns the transformed region without an ABI header.
const ARRAY_ENTER: usize = 37;
const ARRAY_STUB: usize = 66;

fn array_stub(code: &mut Vec<u8>, id: usize, addr: &[u8]) -> usize {
    let start = code.len();
    code.extend([0x5b, 0x92]);
    push(code, id);
    code.extend([0x81, 0x52, 0x82, 0x60, 32, 0x82, 0x01, 0x52]);
    // d :: base :: count :: return. Pack the payload after the header.
    // Retain the byte length for the call's return buffer.
    code.extend([0x82, 0x60, 32, 0x02, 0x80, 0x83, 0x60, 64, 0x84, 0x01, 0x5e]);
    assert_eq!(code.len(), start + 24);
    code.extend([0x82, 0x81, 0x60, 64, 0x01, 0x83, 0x73]);
    code.extend(addr);
    code.extend([0x5f, 0x19]);
    let pc = code.len();
    code.push(0xfa);
    push(code, pc + 8);
    code.extend([0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x50, 0x90, 0x91, 0x56]);
    assert_eq!(code.len() - start, ARRAY_STUB);
    pc
}

fn stub(code: &mut Vec<u8>, f: &Frame, addr: &[u8]) -> usize {
    if f.transform {
        return array_stub(code, f.id, addr);
    }
    code.push(0x5b);
    if f.lo.is_some() {
        // [return, words..., scratch] → [scratch, id, words..., return]
        code.push(0x8f + f.inputs as u8);
        push(code, f.id);
        code.push(0x90);
        for i in 0..f.inputs {
            code.extend([0x90, 0x81]);
            push(code, 32 * i);
            code.extend([0x01, 0x52]);
        }
        if f.slice_words > 0 {
            push(code, 32 * f.slice_words);
            push(code, 32 * f.inputs);
            code.push(0x82);
            push(code, 32 * f.inputs);
            code.extend([0x01, 0x37]);
        }
        push(code, 32 * f.outputs);
        code.push(0x81);
        push(code, 32 * (f.inputs + f.slice_words));
        code.extend([0x83, 0x73]);
        code.extend(addr);
        code.extend([0x5f, 0x19]);
        let pc = code.len();
        code.push(0xfa);
        push(code, pc + 8);
        code.extend([0x57, 0x5f, 0x5f, 0xfd, 0x5b]);
        for i in (0..f.outputs).rev() {
            code.push(0x80);
            push(code, 32 * i);
            code.extend([0x01, 0x51, 0x91, 0x90]);
        }
        code.extend([0x50, 0x56]);
        return pc;
    }
    push(code, f.id);
    code.push(0x90);
    for i in 0..=f.inputs {
        code.push(0x90);
        push(code, SCRATCH + 32 * i);
        code.push(0x52);
    }
    for v in [32 * f.outputs, SCRATCH, 32 * (f.inputs + 1), SCRATCH] {
        push(code, v)
    }
    code.push(0x73);
    code.extend(addr);
    code.extend([0x5f, 0x19]);
    let pc = code.len();
    code.push(0xfa);
    push(code, pc + 8);
    code.extend([0x57, 0x5f, 0x5f, 0xfd, 0x5b]);
    for i in (0..f.outputs).rev() {
        push(code, SCRATCH + 32 * i);
        code.extend([0x51, 0x90])
    }
    code.push(0x56);
    pc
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
impl Module {
    fn finish(&mut self) -> Result<()> {
        self.bytes = self.code.len();
        let at = create2_address(PROXY, &[0; 32], &init_code(&self.code)?);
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

impl Graph {
    fn link(&self, code: &[u8], p: &[usize]) -> Result<Bundle> {
        let mut satellites: Vec<Module> = (0..*p.iter().max().unwrap())
            .map(|_| Module::default())
            .collect();
        let mut main = Module::default();
        for bin in (0..=satellites.len()).rev() {
            let called: BTreeSet<_> = self
                .edges
                .iter()
                .filter(|e| p[e.from] == bin)
                .map(|e| e.to)
                .collect();
            let mut m = Module::default();
            let mut entries = BTreeMap::new();
            let mut fixups = vec![];
            let mut data = vec![];
            let remote: BTreeSet<_> = self
                .edges
                .iter()
                .filter(|e| p[e.to] == bin && p[e.from] != bin && !self.nodes[e.to].replicate)
                .map(|e| e.to)
                .collect();
            if bin != 0 {
                for &i in &remote {
                    m.code.extend([0x5f, 0x35]);
                    push(&mut m.code, self.nodes[i].id);
                    m.code.push(0x14);
                    push(&mut m.code, 0);
                    m.code.push(0x57);
                }
                m.code.extend([0x5f, 0x5f, 0xfd]);
                for (row, &i) in remote.iter().enumerate() {
                    let f = &self.nodes[i];
                    let target = m.code.len();
                    patch(&mut m.code, 10 * row + 7, target);
                    m.routes.push(Route {
                        id: f.id,
                        target,
                        stub: None,
                        callers: vec![],
                    });
                    m.code.push(0x5b);
                    if f.transform {
                        let lo = f.lo.unwrap();
                        m.code.extend([
                            0x64, 1, 0, 0, 0, 0, 0x60, 32, 0x35, 0x06, 0x80, 0x60, 32, 0x02, 0x80,
                            0x60, 64,
                        ]);
                        push(&mut m.code, lo);
                        m.code.push(0x37);
                        push(&mut m.code, lo);
                        m.code.extend([0x01, 0x90]);
                        push(&mut m.code, lo);
                        let resume = m.code.len() + 7;
                        assert_eq!(resume - target, ARRAY_ENTER);
                        push(&mut m.code, resume);
                        fixups.push((m.code.len() + 1, i));
                        push(&mut m.code, 0);
                        m.code
                            .extend([0x56, 0x5b, 0x90, 0x60, 32, 0x02, 0x90, 0xf3]);
                        continue;
                    }
                    if let Some(lo) = f.lo {
                        push(&mut m.code, lo);
                    }
                    let words = f.inputs - usize::from(f.lo.is_some());
                    for j in (1..=words).rev() {
                        push(&mut m.code, 32 * j);
                        m.code.push(0x35);
                    }
                    let resume = m.code.len() + 7;
                    push(&mut m.code, resume);
                    fixups.push((m.code.len() + 1, i));
                    push(&mut m.code, 0);
                    m.code.extend([0x56, 0x5b, 0x5f]);
                    for j in 0..f.outputs {
                        m.code.push(0x90);
                        push(&mut m.code, 32 * j);
                        m.code.push(0x52)
                    }
                    push(&mut m.code, 32 * f.outputs);
                    m.code.extend([0x5f, 0xf3]);
                    debug_assert_eq!(m.code.len() - target + 10, f.wrapper());
                }
            }
            for (i, f) in self.nodes.iter().enumerate() {
                let start = m.code.len();
                if p[i] == bin || (f.replicate && called.contains(&i)) {
                    entries.insert(i, start);
                    m.ranges.push((start, start + f.end - f.start, i));
                    m.functions.push(f.name.clone());
                    m.weight += f.work;
                    m.code.extend(&code[f.start..f.end]);
                    for &at in self
                        .jumps
                        .iter()
                        .filter(|&&x| (f.start..f.end).contains(&x))
                    {
                        let old = u16::from_be_bytes([code[at], code[at + 1]]) as usize;
                        let old = if f.relative { f.start + old } else { old };
                        if !(f.start..f.end).contains(&old) {
                            return Err("unsupported cross-frame jump".into());
                        }
                        patch(&mut m.code, start + (at - f.start), start + (old - f.start));
                    }
                    for e in self.edges.iter().filter(|e| e.from == i) {
                        m.sites.push((start + (e.pc - f.start), e.pc));
                        fixups.push((start + (e.pc - f.start) - 2, e.to))
                    }
                    for (at, buf) in &f.data {
                        data.push((start + (*at - f.start), buf));
                    }
                    if i > 0 {
                        m.plan += &format!("FN {} {start} {} {}\n", f.id, f.inputs, f.outputs);
                    }
                    m.plan += &f.plan;
                } else if called.contains(&i) {
                    let sat = &mut satellites[p[i] - 1];
                    if let Some(route) = sat.routes.iter_mut().find(|r| r.id == f.id) {
                        entries.insert(i, start);
                        let pc = stub(&mut m.code, f, &bytes(&sat.address)?);
                        if bin == 0 {
                            route.stub = Some(pc)
                        } else {
                            route.callers.push((bin - 1, pc))
                        }
                        debug_assert_eq!(m.code.len() - start, f.stub());
                        m.plan +=
                            &format!("FN {} {start} {} {}\nRET 0 :\n", f.id, f.inputs, f.outputs);
                    }
                }
            }
            for (at, i) in fixups {
                patch(&mut m.code, at, entries[&i]);
            }
            for (at, buf) in data {
                let pos = m.code.len();
                patch(&mut m.code, at, pos);
                m.code.extend(buf);
            }
            if m.code.len() > self.limit {
                return Err(
                    format!("linked module {} B exceeds {} B", m.code.len(), self.limit).into(),
                );
            }
            m.finish()?;
            if bin == 0 {
                main = m
            } else {
                satellites[bin - 1] = m
            }
        }
        if satellites.is_empty() {
            return Err("partition has no remote frames".into());
        }
        Ok(Bundle {
            monolithic_bytes: code.len(),
            warnings: vec![],
            main,
            satellites,
        })
    }
}

fn reserve(room: &mut [usize], spare: &mut usize, owners: impl Iterator<Item = usize>, bytes: usize) -> bool {
    let bins: Vec<_> = owners.collect();
    if bins.is_empty() || bins.contains(&0) && room[0] < bytes {
        return false;
    }
    let deficit = bins.iter().map(|&i| bytes.saturating_sub(room[i])).sum::<usize>();
    if deficit > *spare {
        return false;
    }
    *spare -= deficit;
    for i in bins {
        room[i] = room[i].saturating_sub(bytes);
    }
    true
}

// An object can have many call sites for the same callee, including sites
// in different turns. Expand a caller/callee pair atomically: the reader
// can still abstract the callee in every other frame equation.
impl Graph {
    #[cfg(test)]
    fn expansion_plans(
        &self,
        source: &adder::graph::Parsed,
        bundle: &Bundle,
        settings: &Settings,
        measured: bool,
    ) -> Vec<String> {
        let (mut plans, extra) = self.expansions(source, bundle, settings, measured);
        plans.extend(extra);
        plans
    }

    fn expansions(
        &self,
        source: &adder::graph::Parsed,
        bundle: &Bundle,
        settings: &Settings,
        measured: bool,
    ) -> (Vec<String>, Option<String>) {
        let mut groups = BTreeMap::<_, (usize, u64)>::new();
        let mut totals = vec![0u64; self.nodes.len()];
        for e in &self.edges {
            let hits = if measured { e.calls } else { e.floor };
            totals[e.to] = totals[e.to].saturating_add(hits);
            let group = groups.entry((e.from, e.to)).or_default();
            group.0 += 1;
            group.1 = group.1.saturating_add(hits);
        }
        let mut choices = vec![];
        for ((from, to), (sites, hits)) in groups {
            let caller = &self.nodes[from];
            let f = &self.nodes[to];
            let b = &source.bodies[f.id];
            // Leave the entry and large, branching or stateful callees alone.
            // Array frames pass a scratch cursor in addition to word inputs.
            if from == 0
                || f.inputs > 5
                || f.outputs != 1
                || b.graph.nodes.len() > 64
                || b.graph.has_arrays()
                || !b.graph.loops.is_empty()
                || !b.anext.is_empty()
                || !b.requires.is_empty()
                || !b.ran.is_empty()
                || b.stop.is_some()
                || hits < 8 * sites as u64
            {
                continue;
            }
            // Two jumps, destinations and PUSH2s, plus argument/result moves.
            // A wide leaf may lose literal sharing in the caller's narrower beam.
            let saved = 24 + 3 * (f.inputs + f.outputs);
            let bytes = sites * f.bytes().max(4 * b.graph.nodes.len());
            let benefit = u128::from(hits) * saved as u128;
            let score = benefit * 1024 / bytes.max(1) as u128;
            choices.push((
                std::cmp::Reverse(score),
                std::cmp::Reverse(totals[to]),
                &caller.name,
                &f.name,
                hits / sites as u64,
                bytes,
                sites * b.graph.nodes.len(),
            ));
        }
        choices.sort_unstable();
        let Some(peak) = choices.iter().map(|c| c.4).max() else {
            return (vec![], None);
        };
        let mut plans = vec![];
        // Charge each copy to its actual linked module, including stubs
        // and data. Extra contracts may split a satellite, never Main.
        let bins: Vec<_> = std::iter::once(&bundle.main).chain(&bundle.satellites).collect();
        let limit = settings.max_module_bytes.unwrap_or(CODE_LIMIT);
        let first = bundle.satellites.len() + 1;
        // At the first expanded budget, measure both the high-rate
        // prefix and a wider trial. The latter may overflow an indivisible
        // component even with ample total capacity.
        let budgets = std::iter::once((first, peak / 8, 192))
            .chain([(first + 1, peak / 8, 192), (first + 1, peak / 16, 384)])
            .chain((first + 2..=first + choices.len() + 2).map(|k| (k, 0, usize::MAX)));
        for (k, threshold, per_caller) in budgets.take_while(|b| b.0 <= settings.contracts()) {
            let mut room: Vec<_> = bins.iter().map(|m| limit.saturating_sub(m.bytes)).collect();
            let mut spare = (k - first) * limit;
            let mut selected = vec![];
            let mut added = BTreeMap::<_, usize>::new();
            for &(_, _, caller, callee, rate, bytes, nodes) in &choices {
                let count = added.entry(caller).or_default();
                if rate < threshold || *count + nodes > per_caller {
                    continue;
                }
                let owners = bins.iter().enumerate().filter_map(|(i, m)| m.functions.contains(caller).then_some(i));
                if !reserve(&mut room, &mut spare, owners, bytes) {
                    continue;
                }
                *count += nodes;
                selected.push(format!("{callee}@{caller}"));
            }
            selected.sort();
            let plan = selected.join(",");
            if !plan.is_empty() && !plans.contains(&plan) {
                plans.push(plan);
            }
            if selected.len() == choices.len() {
                break;
            }
        }
        // Keep the compact prefixes intact. In a separate measured trial,
        // debit a new bin for cold Main frames and credit only their net
        // space after a stub. The linker re-solves the DAG after expansion.
        if measured && first < settings.contracts() {
            let mut credit = 0;
            let mut spare = limit;
            for (i, f) in self.nodes.iter().enumerate().skip(1) {
                if !f.local && totals[i] < (peak / 8).max(1) && bundle.main.functions.contains(&f.name)
                    && f.bytes() > f.stub() && f.bytes() + f.wrapper() <= spare {
                    spare -= f.bytes() + f.wrapper();
                    credit += f.bytes() - f.stub();
                }
            }
            if credit > 0 {
                let mut room: Vec<_> = bins.iter().map(|m| limit.saturating_sub(m.bytes)).collect();
                room[0] += credit;
                let mut selected = vec![];
                let mut added = BTreeMap::<_, usize>::new();
                for &(_, _, caller, callee, rate, bytes, nodes) in &choices {
                    let count = added.entry(caller).or_default();
                    if rate < peak / 16 || *count + nodes > 384 { continue; }
                    let owners = bins.iter().enumerate().filter_map(|(i, m)| m.functions.contains(caller).then_some(i));
                    if reserve(&mut room, &mut spare, owners, bytes) {
                        *count += nodes;
                        selected.push(format!("{callee}@{caller}"));
                    }
                }
                selected.sort();
                let plan = selected.join(",");
                if room[0] < credit && !plans.contains(&plan) {
                    return (plans, Some(plan));
                }
            }
        }
        (plans, None)
    }
}

pub(super) struct Partition {
    pub bundle: Bundle,
    pub price: u128,
    pub plans: Vec<String>,
    pub joint: Option<String>,
    pub hot: Vec<usize>,
    pub exclusive: BTreeMap<String, u64>,
    pub leaf_cost: BTreeMap<String, u64>,
    pub hits: BTreeMap<String, u64>,
}

impl Partition {
    pub fn beats(&self, other: &Self, runs: u64, cases: usize) -> bool {
        let rank = |p: &Self| {
            let (gas, satellites, bytes) = p.rank();
            let deploy = 200 * bytes as u128 + 32_000 * satellites as u128;
            (gas.saturating_mul(runs.into()).saturating_add(deploy * cases as u128), gas, satellites, bytes)
        };
        self.price <= other.price && rank(self) < rank(other)
    }

    fn rank(&self) -> (u128, usize, usize) {
        (
            self.price,
            self.bundle.satellites.len(),
            self.bundle.main.bytes
                + self
                    .bundle
                    .satellites
                    .iter()
                    .map(|m| m.bytes)
                    .sum::<usize>(),
        )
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
                || f.bytes() >= 2048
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
        let mut gas = vec![0; self.nodes.len()];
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
                                gas[id] += cost;
                            }
                        }
                    }
                }
            }
        }
        Ok(gas)
    }
}

pub(super) fn partition(
    path: &Path,
    code: &[u8],
    p: &Project,
    module: &str,
    plan_inline: bool,
    prior: Option<&BTreeMap<String, u64>>,
) -> Result<Partition> {
    let graph = crate::read_graph(&format!("{module}.graph"));
    let names = fs::read_to_string(format!("{module}.frames"))?;
    let mut g = frames(path, code, &names, &p.build, &graph)?;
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
    let mut search = match g.search() {
        Ok(s) => s,
        Err(_) if g.replicate_leaves() => g.search()?,
        Err(e) => return Err(e),
    };
    if !p.test.is_empty() {
        let pilot = |g: &Graph, search: &Search| {
            search.best.iter().find_map(|(_, cut)| {
                let b = g.link(code, cut).ok()?;
                p.test.iter().all(|case| b.run(case).is_ok()).then_some(b)
            })
        };
        let pilot = if let Some(b) = pilot(&g, &search) {
            b
        } else {
            if !g.replicate_leaves() {
                return Err("no pilot passed the workload".into());
            }
            search = g.search()?;
            pilot(&g, &search).ok_or("no pilot passed the workload")?
        };
        let mut counts = BTreeMap::<usize, (u64, Vec<usize>)>::new();
        let mut lengths = BTreeMap::new();
        let transforms: BTreeMap<_, _> = g
            .edges
            .iter()
            .filter(|e| g.nodes[e.to].transform)
            .map(|e| (e.pc, e.to))
            .collect();
        for (test, case) in p.test.iter().enumerate() {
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
                        *calls += jump.calls;
                        cases.push(test);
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
        let initial = search;
        search = g.search().unwrap_or_default();
        for (_, plan) in initial.best {
            search.offer(&g, plan);
        }
        println!(
            "  PGO · {} cases · {} candidates",
            p.test.len(),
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
    let mut winner = None;
    // A more expensive cut can run out of forwarded gas even when the
    // pilot passed. Score only cuts that satisfy every manifest case.
    for replicate in [false, true] {
        if replicate {
            if p.test.is_empty() || !g.replicate_leaves() {
                break;
            }
            search = g.search().unwrap_or_default();
        }
        'cuts: for ((estimate, _), plan) in std::mem::take(&mut search.best) {
            let mut bundle = g.link(code, &plan)?;
            // With no samples, price the remaining frame transitions as well
            // as the cut. Otherwise every legal expansion would tie at zero.
            let mut gas = if p.test.is_empty() {
                estimate
                    + g.edges
                        .iter()
                        .map(|e| {
                            let f = &g.nodes[e.to];
                            u128::from(e.floor) * (24 + 3 * (f.inputs + f.outputs)) as u128
                        })
                        .sum::<u128>()
            } else {
                0
            };
            for case in &p.test {
                match bundle.run(case) {
                    Ok((out, _)) => gas += u128::from(out.gas),
                    Err(e) => {
                        eprintln!("  Cut estimate {estimate} rejected · {e}");
                        continue 'cuts;
                    }
                }
            }
            if !p.test.is_empty() {
                println!(
                    "  Cut estimate {estimate} · revm {gas} gas · {} contracts{}",
                    1 + bundle.satellites.len(),
                    if replicate { " · leaf sharing" } else { "" }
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
            let bytes =
                bundle.main.bytes + bundle.satellites.iter().map(|m| m.bytes).sum::<usize>();
            let rank = (gas, bundle.satellites.len(), bytes);
            if winner.as_ref().is_none_or(|(best, _)| rank < *best) {
                winner = Some((rank, bundle));
            }
            if p.test.is_empty() {
                break;
            }
        }
    }
    let ((price, _, _), bundle) = winner.ok_or("no candidate partition")?;
    let gas = g.profile(&bundle, &p.test)?;
    let mut ranked: Vec<_> = (0..g.nodes.len()).filter(|&i| gas[i] > 0).collect();
    ranked.sort_by_key(|&i| std::cmp::Reverse(gas[i]));
    let hot = ranked.into_iter().take(16).map(|i| if i == 0 { usize::MAX } else { g.nodes[i].id }).collect();
    let exclusive = g
        .nodes
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.clone(), gas[i]))
        .collect();
    let mut entries = vec![0u64; gas.len()];
    for e in &g.edges {
        entries[e.to] += e.calls;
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
        g.expansions(&graph, &bundle, &p.build, !p.test.is_empty())
    } else {
        (vec![], None)
    };
    Ok(Partition {
        bundle,
        price,
        plans,
        joint,
        hot,
        exclusive,
        leaf_cost,
        hits,
    })
}

pub(super) fn clear(dir: &str, project: &str) -> Result<()> {
    let path = Path::new(dir);
    for entry in fs::read_dir(path)? {
        let file = entry?.path();
        let name = file.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if name.split('.').next() == Some(project) && name.starts_with("sat_") {
            continue;
        }
        if matches!(name, "bundle.json" | "Deploy.s.sol")
            || name
                .strip_prefix("sat_")
                .and_then(|s| s.split_once('.'))
                .is_some_and(|(n, ext)| {
                    n.parse::<usize>().is_ok() && matches!(ext, "hex" | "plan" | "creation.hex")
                })
        {
            fs::remove_file(file)?
        }
    }
    Ok(())
}

impl Bundle {
    pub fn publish(&self, p: &Project, dir: &str, module: &str) -> Result<Vec<u8>> {
        if (0..self.satellites.len()).any(|i| p.name.eq_ignore_ascii_case(&format!("sat_{i}"))) {
            return Err("project name conflicts with a generated satellite filename".into());
        }
        clear(dir, &p.name)?;
        let base = Path::new(dir).join(&p.name);
        for (name, m) in self
            .satellites
            .iter()
            .enumerate()
            .map(|(i, m)| (format!("sat_{i}"), m))
            .chain([(p.name.clone(), &self.main)])
        {
            let dst = Path::new(dir).join(&name);
            fs::write(dst.with_extension("hex"), to_hex(&m.code))?;
            fs::write(
                dst.with_extension("creation.hex"),
                to_hex(&init_code(&m.code)?),
            )?;
            fs::write(dst.with_extension("plan"), &m.plan)?;
        }
        spans::save(&base, module, &p.entry, &self.main.code)?;
        if dir == "out" {
            let sol = base.with_extension("sol");
            if sol.exists() {
                fs::remove_file(sol)?;
            }
            p.artifacts(&self.main.code, &p.abi(module)?)?;
            self.script(&p.name)?;
        }
        fs::write(
            Path::new(dir).join("bundle.json"),
            serde_json::to_string_pretty(self)?,
        )?;
        if dir == "out" {
            println!(
                "Built {} · {} B monolith → Main + {} satellites",
                p.name,
                self.monolithic_bytes,
                self.satellites.len()
            );
            self.table();
        }
        Ok(self.main.code.clone())
    }
    pub fn load(dir: &str, code: &[u8]) -> Result<Option<Self>> {
        let file = Path::new(dir).join("bundle.json");
        if !file.exists() {
            if Path::new(dir).join("sat_0.plan").exists()
                && !Path::new(dir).join("sat_0.frames").exists()
            {
                return Err("missing bundle.json. Run adder build".into());
            }
            return Ok(None);
        }
        let mut bundle: Self = serde_json::from_slice(&fs::read(file)?)?;
        if bundle.satellites.is_empty() {
            return Err("empty satellite manifest".into());
        }
        bundle.main.code = code.to_vec();
        for (i, m) in bundle.satellites.iter_mut().enumerate() {
            m.code = bytes(fs::read_to_string(format!("{dir}/sat_{i}.hex"))?.trim())?;
        }
        for (i, m) in bundle
            .satellites
            .iter_mut()
            .chain([&mut bundle.main])
            .enumerate()
        {
            let old = (m.bytes, m.address.clone(), m.keccak256.clone());
            m.finish()?;
            if old != (m.bytes, m.address.clone(), m.keccak256.clone()) {
                return Err(format!("bundle runtime mismatch at module {i}: size, CREATE2 address or satellite code hash changed").into());
            }
        }
        Ok(Some(bundle))
    }
    fn table(&self) {
        println!("Partition · runtime bytes · proof weight · functions");
        for (name, m) in self
            .satellites
            .iter()
            .enumerate()
            .map(|(i, m)| (format!("sat_{i}"), m))
            .chain([("Main".into(), &self.main)])
        {
            println!(
                "  {name} · {} B · {} · {}",
                m.bytes,
                m.weight,
                m.functions.join(", ")
            );
        }
    }
    pub fn install(&self, world: &mut evmrun::World) -> Result<()> {
        for m in self.satellites.iter().rev() {
            world.deploy(
                create2_address(PROXY, &[0; 32], &init_code(&m.code)?),
                &m.code,
            )
        }
        Ok(())
    }
    pub fn run(&self, case: &Case) -> Result<(evmrun::Outcome, evmrun::Profile)> {
        let (mut world, data) = case.input(&self.main.code, None)?;
        self.install(&mut world)?;
        let (out, trace) = world.profile(&data);
        case.expect(&out)
            .map_err(|e| format!("{}: {e}", case.name))?;
        Ok((out, trace))
    }
    pub fn profile_deployment(&self) -> Result<()> {
        self.table();
        for warning in &self.warnings {
            println!("  warning: {warning}");
        }
        let mut world = evmrun::World::new(&[]);
        let mut deploy = 0;
        for m in self.satellites.iter().rev().chain([&self.main]) {
            let made = world.create(&[0; 32], &init_code(&m.code)?)?;
            if made.code != m.code {
                return Err("CREATE2 runtime mismatch".into());
            }
            deploy += made.gas;
        }
        println!("  CREATE2 deployment execution gas {deploy}");
        Ok(())
    }
    // A PC is meaningful only in the contract executing it. Attribute the
    // dispatch prefix, Main's stubs and each shared frame separately.
    pub fn profile_frames(&self, project: &str, trace: &evmrun::Profile) -> Result<()> {
        let stubs: BTreeSet<_> = self
            .satellites
            .iter()
            .flat_map(|m| &m.routes)
            .flat_map(|r| {
                r.stub
                    .map(|_| (0, r.id))
                    .into_iter()
                    .chain(r.callers.iter().map(|&(i, _)| (i + 1, r.id)))
            })
            .collect();
        for (i, m) in std::iter::once(&self.main)
            .chain(&self.satellites)
            .enumerate()
        {
            let (address, file) = if i == 0 {
                (evmrun::TARGET, project.to_owned())
            } else {
                (
                    create2_address(PROXY, &[0; 32], &init_code(&m.code)?),
                    format!("sat_{}", i - 1),
                )
            };
            let plan = fs::read_to_string(format!("out/{file}.plan"))?;
            let mut names = m.functions.iter();
            let mut rows = vec![(
                0,
                if i == 0 {
                    names.next().ok_or("missing Main")?.clone()
                } else {
                    format!("{file} dispatcher")
                },
                0u64,
                0u64,
            )];
            for line in plan.lines().filter_map(|l| l.strip_prefix("FN ")) {
                let mut fields = line.split_whitespace();
                let id: usize = fields.next().ok_or("missing FN id")?.parse()?;
                let start: usize = fields.next().ok_or("missing FN entry")?.parse()?;
                if start < rows.last().unwrap().0 || start >= m.bytes {
                    return Err("invalid frame offset".into());
                }
                let name = if stubs.contains(&(i, id)) {
                    format!("stub {id}")
                } else {
                    names.next().ok_or("missing frame name")?.clone()
                };
                rows.push((start, name, 0, 0));
            }
            if names.next().is_some() {
                return Err("missing frame plan".into());
            }
            for (j, &(start, addr)) in trace.contracts.iter().enumerate() {
                if addr != address {
                    continue;
                }
                let end = trace
                    .contracts
                    .get(j + 1)
                    .map_or(trace.steps.len(), |r| r.0);
                for &(pc, _, gas) in &trace.steps[start..end] {
                    let index = rows.partition_point(|r| r.0 <= pc) - 1;
                    let row = &mut rows[index];
                    row.2 += gas;
                    row.3 += u64::from(pc == row.0);
                }
            }
            for (_, name, gas, entries) in rows {
                println!("  {file} · {name} · {entries} entries · {gas} exclusive gas");
            }
        }
        Ok(())
    }

    pub fn profile_calls(&self, trace: &evmrun::Profile) {
        for (i, m) in self.satellites.iter().enumerate() {
            let mut calls = 0;
            let mut gas = 0;
            for pc in m.routes.iter().filter_map(|r| r.stub) {
                if let Some(&(g, n)) = trace.static_calls.get(&(evmrun::TARGET, pc)) {
                    calls += n;
                    gas += g;
                }
            }
            for &(from, pc) in m.routes.iter().flat_map(|r| &r.callers) {
                let source = &self.satellites[from];
                let addr = create2_address(
                    PROXY,
                    &[0; 32],
                    &init_code(&source.code).expect("linked runtime"),
                );
                if let Some(&(g, n)) = trace.static_calls.get(&(addr, pc)) {
                    calls += n;
                    gas += g;
                }
            }
            println!("  sat_{i} · {calls} STATICCALLs · {gas} gas (call overhead)");
        }
    }
    pub fn lean(&self) -> String {
        let mut modules = vec![];
        for (i, m) in self.satellites.iter().enumerate() {
            let routes = m
                .routes
                .iter()
                .map(|r| {
                    format!(
                        "({},{},{},{:?})",
                        r.id,
                        r.target,
                        r.stub.map_or("none".into(), |n| format!("some {n}")),
                        r.callers
                    )
                })
                .collect::<Vec<_>>()
                .join(",");
            modules.push(format!("⟨{i}, 0x{}, [{routes}]⟩", m.address));
        }
        format!("[{}]", modules.join(","))
    }
    pub fn pins(&self) -> (String, String) {
        let mut binders = String::new();
        let mut fields = vec![];
        for (i, m) in self.satellites.iter().enumerate() {
            binders += &format!(
                " (pin{i} : cd.chain.codeAt 0x{} = ArtifactSat{i}.code)",
                m.address
            );
            fields.push(format!("pin{i}"));
        }
        (
            binders,
            format!(
                "  letI : Artifact.Pins cd.chain := ⟨{}⟩\n",
                fields.join(",")
            ),
        )
    }
    pub fn script(&self, name: &str) -> Result<()> {
        script(
            self.satellites
                .iter()
                .enumerate()
                .rev()
                .map(|(i, m)| (format!("sat_{i}"), m.code.as_slice()))
                .chain([(name.to_owned(), self.main.code.as_slice())]),
        )
    }
}

fn script<'a>(modules: impl IntoIterator<Item = (String, &'a [u8])>) -> Result<()> {
    let mut body = String::new();
    for (file, code) in modules {
        let init = init_code(code)?;
        body += &format!(
            "        deployed = install(\"out/{file}.creation.hex\", hex\"{}\", hex\"{}\");\n",
            to_hex(&keccak(&init)),
            to_hex(&keccak(code))
        );
    }
    let source = format!(
        r#"// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.20;
interface Vm {{
    function readFile(string calldata) external view returns (string memory);
    function parseBytes(string calldata) external pure returns (bytes memory);
    function startBroadcast() external;
    function stopBroadcast() external;
}}
contract Deploy {{
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address constant proxy = 0x4e59b44847b379578588920cA78FbF26c0B4956C;
    function install(string memory path, bytes32 initHash, bytes32 runtimeHash) internal returns (address deployedAt) {{
        bytes memory init = vm.parseBytes(string.concat("0x", vm.readFile(path)));
        require(keccak256(init) == initHash, "creation bytes changed");
        deployedAt = address(uint160(uint256(keccak256(abi.encodePacked(hex"ff", proxy, bytes32(0), initHash)))));
        if (deployedAt.code.length == 0) {{
            (bool ok,) = proxy.call(abi.encodePacked(bytes32(0), init));
            require(ok, "CREATE2 failed");
        }}
        require(deployedAt.codehash == runtimeHash, "runtime changed");
    }}
    function run() public returns (address deployed) {{
        require(proxy.codehash == keccak256(hex"{}"), "missing CREATE2 proxy");
        vm.startBroadcast();
{body}        vm.stopBroadcast();
    }}
}}
"#,
        evmrun::PROXY_CODE
    );
    write_changed("out/Deploy.s.sol", &source)?;
    write_changed(
        "foundry.toml",
        r#"[profile.default]
src = "out"
out = "forge-out"
fs_permissions = [{ access = "read", path = "./out" }]
"#,
    )?;
    Ok(())
}

impl Project {
    pub(super) fn main_script(&self, code: &[u8], rom: Option<&Rom>) -> Result<()> {
        script(
            rom.into_iter()
                .map(|r| (format!("{}.rom", self.name), r.code.as_slice()))
                .chain([(self.name.clone(), code)]),
        )
    }

    pub(super) fn deploy(&self, runs: u64, rpc: Option<&str>) -> Result<()> {
        let code = self.verify(runs)?;
        if let Some(b) = Bundle::load("out", &code)? {
            b.script(&self.name)?;
        } else {
            self.main_script(&code, self.rom("out")?.as_ref())?;
        }
        let mut cmd = Command::new("forge");
        cmd.args(["script", "out/Deploy.s.sol:Deploy", "--root", "."]);
        if let Some(url) = rpc {
            cmd.args(["--rpc-url", url, "--broadcast"]);
        }
        if !cmd.status()?.success() {
            return Err("Forge deployment failed".into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn array_stub_round_trips_payload() {
        for n in [0, 1, 8, 64] {
            let data: Vec<u8> = (0..32 * n).map(|i| i as u8).collect();
            // Install the source at zero. Pass scratch, count, base and return PC.
            let mut code = evmrun::from_hex("365f5f37");
            push(&mut code, 2048);
            push(&mut code, n);
            code.push(0x5f);
            let ret = code.len() + 7;
            push(&mut code, ret);
            push(&mut code, ret + 4);
            code.extend([0x56, 0x5b, 0x36, 0x5f, 0xf3]);
            assert_eq!(code.len(), ret + 4);
            array_stub(&mut code, 1, PROXY.as_slice());
            let mut world = evmrun::World::new(&code);
            // Echo the payload following the two header words.
            world.deploy(PROXY, &evmrun::from_hex("6020356020028060405f375ff3"));
            let (out, trace) = world.profile(&data);
            assert!(out.error.is_none(), "{:?}", out.error);
            assert_eq!(out.output, data);
            // The destination may also incur memory expansion.
            assert!(trace.ops["MCOPY"].0 >= 3 + 3 * n as u64);
            assert_eq!(trace.ops["MCOPY"].1, 1);
        }
    }

    #[test]
    fn only_reachable_calldata_taints_a_caller() {
        let graph = adder::graph::parse("B\nW 0\nN 0\nB\nU 1\nN 0\nB\nxcall 1 w 0 |\nN 0\nB\nxcall 0 w 0 |\nN 0\nB\nxcall 3 w 0 |\nN 0\nU 0\nO 0\n");
        assert_eq!(indirect_reads(&graph, &[0, 1, 2, 3, 4]).unwrap(), [false, false, false, true, true]);
    }

    #[test]
    fn a_full_main_preserves_satellite_headroom() {
        let mut room = [1, 15, 5];
        let mut spare = 10;
        assert!(!reserve(&mut room, &mut spare, [0, 1].into_iter(), 3));
        assert!(reserve(&mut room, &mut spare, [1].into_iter(), 15));
        assert!(reserve(&mut room, &mut spare, [2].into_iter(), 12));
        assert_eq!((room, spare), ([1, 0, 0], 3));
    }

    #[test]
    fn array_frame_names_skip_counted_bodies() {
        let graph = adder::graph::parse("B\nWV 0\nN 0\nB\nAV 0\nU 0\naget 0 1\nN 2 1\nU 2\nU 0\nanew 0 1\nxcall 1 w 0 | 2\nO 3\n");
        assert_eq!(array_names(&graph, &["read"]), ["-", "read"]);
    }

    fn star(limit: usize, cap: usize) -> Graph {
        Graph {
            nodes: (0..4)
                .map(|i| Frame {
                    name: format!("f{i}"),
                    id: i,
                    inputs: 1,
                    outputs: 1,
                    end: 100,
                    work: 10,
                    ..Default::default()
                })
                .collect(),
            edges: [1, 8, 1]
                .into_iter()
                .enumerate()
                .map(|(i, calls)| Edge {
                    from: 0,
                    to: i + 1,
                    pc: i,
                    calls,
                    floor: 1,
                    cases: vec![],
                })
                .collect(),
            jumps: vec![],
            limit,
            cap,
            contracts: 8,
        }
    }

    #[test]
    fn expanding_a_pinned_hot_caller_moves_a_cold_sibling() {
        let mut g = star(440, 50);
        g.nodes[1].end = 240;
        g.nodes[2].local = true;
        g.nodes[3].end = 150;
        g.contracts = 2;
        assert!(g.feasible(&[0, 1, 0, 0]));
        // An inlined body grows the pinned caller by 90 bytes. The
        // siblings together would need 461 bytes including dispatch.
        g.nodes[2].end += 90;
        assert!(g.plan().is_err());
        g.contracts = 3;
        let p = g.plan().unwrap();
        assert_eq!(p[0], p[2]);
        assert_ne!(p[0], p[3]);
        assert_ne!(p[1], p[3]);
        assert!(g.feasible(&p));
    }

    #[test]
    fn deployment_must_be_recovered_over_the_expected_calls() {
        let layout = |price, count| Partition {
            price,
            bundle: Bundle {
                main: Module { bytes: 400, ..Default::default() },
                satellites: (0..count).map(|_| Module { bytes: 200, ..Default::default() }).collect(),
                monolithic_bytes: 600,
                warnings: vec![],
            },
            plans: vec![],
            joint: None,
            hot: vec![],
            exclusive: BTreeMap::new(),
            leaf_cost: BTreeMap::new(),
            hits: BTreeMap::new(),
        };
        let compact = layout(10_000, 1);
        let expanded = layout(9_000, 2);
        assert!(!expanded.beats(&compact, 1, 1));
        assert!(expanded.beats(&compact, 100, 1));
        assert!(!expanded.beats(&compact, 100, 2));
        assert!(!compact.beats(&expanded, 1, 1));
    }

    #[test]
    fn placement_expands_across_bins_up_to_the_contract_budget() {
        use adder::graph::FNode;
        let mut src = adder::graph::parse("B\nWV 0\nwmul 0 0\nN 1\nW 4\nwcall 0 0 0\nO 1\n");
        let mut g = star(500, 50);
        g.nodes[1].id = 0;
        for (e, (from, hits)) in g.edges.iter_mut().zip([(2, 50), (2, 30), (3, 0)]) {
            e.to = 1;
            e.from = from;
            e.calls = hits;
            e.floor = if from == 3 { 64 } else { 1 };
        }
        let mut bundle = Bundle {
            main: Module {
                functions: vec!["f2".into()],
                bytes: 300,
                ..Default::default()
            },
            satellites: vec![Module {
                functions: vec!["f3".into()],
                bytes: 400,
                ..Default::default()
            }],
            monolithic_bytes: 650,
            warnings: vec![],
        };
        let mut settings = Settings {
            max_module_bytes: Some(500),
            ..Default::default()
        };
        assert_eq!(g.expansion_plans(&src, &bundle, &settings, true), ["f1@f2"]);
        assert_eq!(
            g.expansion_plans(&src, &bundle, &settings, false),
            ["f1@f3"]
        );
        // A third bin can absorb satellite overflow. It does not create
        // space in Main, and a full Main must not block the other caller.
        settings.max_module_bytes = Some(400);
        assert!(g.expansion_plans(&src, &bundle, &settings, true).is_empty());
        assert_eq!(g.expansion_plans(&src, &bundle, &settings, false), ["f1@f3"]);
        // Moving a cold frame pays for a paired expansion in Main.
        bundle.main.functions.push("f3".into());
        bundle.satellites[0].functions.clear();
        g.nodes[1].end = 180;
        g.nodes[3].end = 210;
        // The paired expansion costs 360 bytes, beyond the net credit.
        assert!(g.expansion_plans(&src, &bundle, &settings, true).is_empty());
        g.nodes[1].end = 100;
        g.nodes[3].end = 200;
        assert_eq!(g.expansion_plans(&src, &bundle, &settings, true), ["f1@f2"]);
        settings.max_contracts = Some(2);
        assert!(g.expansion_plans(&src, &bundle, &settings, true).is_empty());
        settings.max_contracts = None;
        bundle.main.functions.truncate(1);
        bundle.satellites[0].functions.push("f3".into());
        g.nodes[3].end = 100;
        std::mem::swap(&mut bundle.main, &mut bundle.satellites[0]);
        assert_eq!(g.expansion_plans(&src, &bundle, &settings, true), ["f1@f2"]);
        settings.max_contracts = Some(2);
        assert!(g.expansion_plans(&src, &bundle, &settings, true).is_empty());
        settings = Settings::default();
        g.nodes[1].inputs = 6;
        assert!(g.expansion_plans(&src, &bundle, &settings, true).is_empty());
        g.nodes[1].inputs = 2;
        src.bodies[0].graph.nodes.push(FNode::AVar(0));
        assert!(g.expansion_plans(&src, &bundle, &settings, true).is_empty());
        g.edges.extend_from_within(0..2);
        src.bodies[0].graph.nodes = vec![FNode::WVar(0); 49];
        assert_eq!(g.expansion_plans(&src, &bundle, &settings, true), ["f1@f2"]);
        assert_eq!(settings.contracts(), 8);
        assert!(toml::from_str::<Settings>("max_contracts = 0")
            .unwrap()
            .validate()
            .is_err());
        assert!(Settings::default().auto_inline());
        assert!(!toml::from_str::<Settings>("inline = \"never\"")
            .unwrap()
            .auto_inline());
        assert!(toml::from_str::<Settings>("inline = \"sometimes\"").is_err());
    }

    #[test]
    fn quotient_order_rejects_cycles_and_counts_replicas_once_per_caller_bin() {
        let mut g = star(500, 30);
        g.edges[1].from = 1;
        g.edges[2].from = 2;
        assert_eq!(g.ordered(vec![0, 2, 1, 1]), Some(vec![0, 1, 2, 2]));
        assert_eq!(g.ordered(vec![0, 1, 2, 1]), None);
        assert_eq!(g.contract_paths(&[0, 1, 2, 3], 1, 3), vec![0, 1, 1, 1]);
        assert_eq!(g.contract_paths(&[0, 1, 2, 1], 1, 1), vec![0, 1, 1, 1]);
        assert_eq!(g.ordered(vec![0, 1, 0, 2]), None);
        g.contracts = 2;
        assert!(!g.feasible(&[0, 1, 2, 2]));
        g.edges.push(Edge {
            from: 0,
            ..g.edges[2].clone()
        });
        g.edges.push(g.edges.last().unwrap().clone());
        assert!(g.replicate_leaves());
        let p = [0, 0, 1, 1];
        assert!(g.feasible(&p));
        g.cap = 29;
        assert!(!g.feasible(&p));
    }

    #[test]
    fn bounded_search_matches_exhaustive_unlabelled_top_three() {
        let mut g = star(405, 20);
        g.nodes.push(Frame {
            end: 81,
            work: 6,
            ..g.nodes[1].clone()
        });
        g.edges.push(Edge {
            to: 4,
            calls: 2,
            ..g.edges[0].clone()
        });
        let mut all = BTreeSet::new();
        // Deliberately enumerate labelled placements, including duplicates.
        for mut code in 0..5usize.pow(4) {
            let mut p = vec![0];
            for _ in 1..5 {
                p.push(code % 5);
                code /= 5;
            }
            let p = normalize(p);
            if g.feasible(&p) {
                all.insert((g.score(&p), p));
            }
        }
        let mut exact = Search::default();
        exact.visit(&g, &[0, 1, 2, 3, 4], &mut [0; 5], 1, 0);
        assert!(!exact.capped && exact.visits < MAX_VISITS);
        assert_eq!(exact.best, all.into_iter().take(TOP).collect::<Vec<_>>());
        assert_eq!(exact.best.len(), TOP);
        assert_eq!(exact.best, g.search().unwrap().best);
        exact.visits = MAX_VISITS;
        exact.visit(&g, &[0, 1, 2, 3, 4], &mut [0; 5], 1, 0);
        assert!(exact.capped);
    }

    #[test]
    fn four_seeds_refine_and_retain_distinct_large_candidates() {
        let mut g = star(2000, 50);
        for i in 4..16 {
            g.nodes.push(Frame {
                id: i,
                end: 100 + i,
                ..g.nodes[1].clone()
            });
            g.edges.push(Edge {
                to: i,
                calls: i as u64,
                ..g.edges[0].clone()
            });
        }
        let order: Vec<_> = (0..16).collect();
        let seeds: Vec<_> = (0..4).map(|s| g.seed(s, &order).unwrap()).collect();
        let search = g.search().unwrap();
        assert_eq!(search.visits, 0);
        assert_eq!(search.best.len(), TOP);
        assert!(search.best.windows(2).all(|a| a[0] < a[1]));
        assert!(search.best[0].0 < g.score(&seeds[1]));
        assert!(g.score(&g.refine(seeds[1].clone())) < g.score(&seeds[1]));
        assert_eq!(search.best, g.search().unwrap().best);
    }

    #[test]
    fn uncovered_nested_edge_keeps_its_static_floor() {
        let mut g = star(330, 20);
        g.edges[0].calls = 0;
        g.edges[0].floor = loop_floor(2);
        assert_eq!(loop_floor(0), 1);
        assert_eq!(loop_floor(1), 8);
        assert_eq!(loop_floor(2), 64);
        assert_eq!(g.plan().unwrap(), [0, 0, 1, 1]);
    }

    #[test]
    fn charge_cold_per_account_per_case_and_copy_per_word() {
        let mut g = star(2000, 100);
        g.edges[0].cases = vec![0];
        g.edges[2].cases = vec![0];
        let p = [0, 1, 0, 1];
        let dense = 60 + 15 * 2 + memory(1);
        assert_eq!(g.score(&p).0, 2600 + 100 + 2 * dense + memory(130));
        assert_eq!(g.score(&[0, 1, 0, 2]).0, g.score(&p).0 + 2500);
        g.edges[2].cases = vec![1];
        assert_eq!(g.score(&p).0, 2 * (2600 + dense + memory(130)));
        let f = &mut g.nodes[1];
        f.lo = Some(64);
        f.transform = true;
        f.array_words = 512;
        assert_eq!(
            g.score(&[0, 1, 0, 0]).0,
            2600 + 60 + 30 + 6 * 512 + memory(512) + memory(516)
        );
        assert_eq!(memory(512), 2048);
    }

    #[test]
    fn relocates_last_frame_beyond_64k_only_inside_its_module() {
        let mut g = star(22500, 100);
        let mut code = vec![0; 72000];
        for (i, f) in g.nodes.iter_mut().enumerate() {
            f.start = 18000 * i;
            f.end = f.start + 18000;
            f.relative = true;
            let at = f.end - 10;
            g.jumps.push(at);
            patch(&mut code, at, 17999);
            code[f.end - 1] = 0x5b;
        }
        for (i, e) in g.edges.iter_mut().enumerate() {
            e.pc = 4 * i + 3;
        }
        let b = g.link(&code, &g.plan().unwrap()).unwrap();
        assert_eq!(b.satellites.len(), 3);
        for m in &b.satellites {
            let pc = m.code.len() - 10;
            assert!(m.code.len() <= 22500);
            assert_eq!(
                usize::from(u16::from_be_bytes([m.code[pc], m.code[pc + 1]])),
                m.code.len() - 1
            );
        }
    }

    #[test]
    fn hot_loop_stays_local_and_ties_are_stable() {
        let g = star(330, 20);
        let p = g.plan().unwrap();
        assert_eq!(p, [0, 1, 0, 1]);
        assert_eq!(p, g.plan().unwrap());
        assert!(!g.feasible(&[0, 0, 0, 1]));
        assert!(!star(329, 20).feasible(&p));
        assert!(!star(330, 19).feasible(&p));
    }

    #[test]
    fn several_small_helpers_can_make_room_for_the_last_stub() {
        let mut g = star(205, 30);
        g.nodes[1].end = 20;
        g.nodes[2].end = 20;
        assert_eq!(g.plan().unwrap(), [0, 0, 0, 1]);
    }

    #[test]
    fn kl_swaps_full_bins_and_respects_uncuttable_calls() {
        let mut g = star(330, 20);
        let before = vec![0, 0, 1, 1];
        let after = g.refine(before.clone());
        assert!(g.score(&after) < g.score(&before));
        assert_eq!(after, [0, 1, 0, 1]);
        g.nodes[1].local = true;
        assert_eq!(g.plan().unwrap(), before);
    }

    #[test]
    fn never_uses_the_protocol_limit_and_atomic_frames_are_diagnosed() {
        let never: Settings = toml::from_str("split = 'never'\nmax_module_bytes = 100").unwrap();
        assert!(!never
            .exceeds(Path::new("code"), &vec![0; CODE_LIMIT])
            .unwrap());
        assert!(never
            .allow_split(CODE_LIMIT + 1)
            .unwrap_err()
            .to_string()
            .contains("EIP-170"));
        let mut g = star(CODE_LIMIT, 100);
        g.nodes[2].end = CODE_LIMIT + 1;
        assert!(g.plan().unwrap_err().to_string().contains("f2"));
        assert_eq!(weight(&[0x61, 0xfa, 0x00, 0x5b]), 2);
    }

    #[test]
    fn embedded_data_only_counts_towards_bytes() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("code");
        fs::write(path.with_extension("reloc"), "[3, [], [], []]").unwrap();
        let mut settings: Settings = toml::from_str("max_proof_weight = 1").unwrap();
        let code = [0x61, 0, 0, 0xfa, 0x56];
        assert!(!settings.exceeds(&path, &code).unwrap());
        settings.max_module_bytes = Some(4);
        assert!(settings.exceeds(&path, &code).unwrap());
    }

    #[test]
    fn dense_dispatch_reads_two_raw_words_and_rejects_an_unknown_id() {
        // Runtime of the local frame returns both inputs unchanged.
        let g = Graph {
            nodes: vec![
                Frame {
                    end: 3,
                    ..Default::default()
                },
                Frame {
                    id: 42,
                    start: 3,
                    end: 5,
                    inputs: 2,
                    outputs: 2,
                    ..Default::default()
                },
            ],
            edges: vec![Edge {
                from: 0,
                to: 1,
                pc: 2,
                calls: 1,
                floor: 1,
                cases: vec![],
            }],
            jumps: vec![],
            limit: 512,
            cap: 100,
            contracts: 8,
        };
        let b = g.link(&[0x61, 0, 0, 0x5b, 0x56], &[0, 1]).unwrap();
        let sat = evmrun::World::new(&b.satellites[0].code);
        let mut data = [0; 96];
        data[31] = 42;
        data[63] = 11;
        data[95] = 7;
        assert_eq!(sat.call(&data).output, data[32..]);
        data[31] = 43;
        assert!(sat.call(&data).reverted);
    }
}
