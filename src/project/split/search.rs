use super::*;

pub(super) const MAX_VISITS: usize = 200_000;
pub(super) const TOP: usize = 3;

type Cuts = Vec<((u128, usize), Vec<usize>)>;

#[derive(Default)]
pub(super) struct Search {
    pub(super) best: Cuts,
    // A single global shortlist can discard every compact placement
    // before deployment is priced. Share the traversal across budgets.
    counts: Option<BTreeMap<usize, Cuts>>,
    pub(super) visits: usize,
    pub(super) capped: bool,
}
impl Search {
    pub(super) fn offer(&mut self, g: &Graph, p: Vec<usize>) {
        let Some(p) = g.ordered(p) else { return };
        if !g.feasible(&p) {
            return;
        }
        let score = g.score(&p);
        let insert = |cuts: &mut Cuts, plan| {
            let item = (score, plan);
            if let Err(i) = cuts.binary_search(&item) {
                if i < TOP {
                    cuts.insert(i, item);
                    cuts.truncate(TOP);
                }
            }
        };
        if let Some(counts) = &mut self.counts {
            insert(counts.entry(score.1 + 1).or_default(), p.clone());
        }
        insert(&mut self.best, p);
    }

    pub(super) fn take(&mut self, count: usize) -> Cuts {
        match &mut self.counts {
            Some(counts) => counts.remove(&count).unwrap_or_default(),
            None => std::mem::take(&mut self.best),
        }
    }

    // Large DAG seeds favor packing. Give the next budget a chance
    // to separate a dispatcher route even if every seed packed it.
    pub(super) fn grow(&mut self, g: &Graph, p: &[usize], count: usize) {
        for i in 1..p.len() {
            if !g.nodes[i].local && !g.nodes[i].replicate {
                let mut q = p.to_vec();
                q[i] = count;
                let q = normalize(q);
                if q.contains(&count) {
                    self.offer(g, q);
                }
            }
        }
    }

    // Restricted growth strings enumerate each unlabeled placement once.
    // Decided cuts, cold bins and committed bytes can only grow.
    pub(super) fn visit(&mut self, g: &Graph, groups: &[usize], p: &mut [usize], at: usize, last: usize) {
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
        // A completion can only add bins. Prune only when the bound
        // loses in every reachable shortlist, including the current one.
        let dominated = |cuts: &Cuts| cuts.len() == TOP && (lower.gas, last) > cuts[TOP - 1].0;
        let prune = match &self.counts {
            Some(counts) => {
                let remaining = groups.iter().max().unwrap() + 1 - at;
                (last + 1..=g.contracts.min(last + 1 + remaining))
                    .all(|n| counts.get(&n).is_some_and(dominated))
            }
            None => dominated(&self.best),
        };
        if prune {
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
    pub(super) fn ordered(&self, p: Vec<usize>) -> Option<Vec<usize>> {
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

    // Increment over a local FN jump. Count the success path in stubs.rs
    // and link.rs, including the first dispatcher comparison. A cursor
    // replaces the first input word with the route ID. A slice is copied
    // only on send, a transform copies in both VMs.
    pub(super) fn cost(&self, e: &Edge) -> u128 {
        let f = &self.nodes[e.to];
        let (args, results) = (f.inputs as u128, f.outputs as u128);
        let (stub_and_wrapper, child_words) = if f.transform {
            let n = f.array_words as u128;
            (
                213 + 6 * n,
                if n == 0 {
                    0
                } else {
                    f.lo.unwrap_or(0).div_ceil(32) as u128 + n
                },
            )
        } else if f.lo.is_some() {
            let copy = if f.slice_words == 0 {
                0
            } else {
                18 + 3 * f.slice_words as u128
            };
            (98 + 21 * args + 27 * results + copy, results)
        } else {
            (105 + 15 * args + 18 * results, results)
        };
        e.frequency() * (100 + stub_and_wrapper + memory(child_words))
    }
    pub(super) fn score(&self, p: &[usize]) -> (u128, usize) {
        let mut gas = Overhead::default();
        let mut routes = BTreeMap::<_, u128>::new();
        for e in &self.edges {
            if p[e.from] != p[e.to] && !self.nodes[e.to].replicate {
                gas.add(self, e, p[e.from], p[e.to]);
                *routes.entry((p[e.to], e.to)).or_default() += e.frequency();
            }
        }
        // link() orders distinct targets by frame index within each bin.
        // Extra rows are nonnegative, so visit() can omit them in its bound.
        let mut previous = None;
        let mut row = 0;
        for ((bin, _), calls) in routes {
            if previous != Some(bin) {
                previous = Some(bin);
                row = 0;
            }
            gas.gas += 24 * row * calls;
            row += 1;
        }
        (gas.gas, *p.iter().max().unwrap())
    }
    pub(super) fn feasible(&self, p: &[usize]) -> bool {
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
    pub(super) fn refine(&self, mut p: Vec<usize>) -> Vec<usize> {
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
    pub(super) fn plan(&self) -> Result<Vec<usize>> {
        Ok(self.search()?.best.remove(0).1)
    }

    // Contracting an edge also contracts all paths between its
    // endpoints. Otherwise a path through a third bin creates a cycle.
    // Use the same closure to repair mandatory groups before packing.
    pub(super) fn contract_paths(&self, p: &[usize], a: usize, b: usize) -> Vec<usize> {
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

    pub(super) fn search(&self) -> Result<Search> {
        self.search_counts(false)
    }

    pub(super) fn search_counts(&self, automatic: bool) -> Result<Search> {
        for f in &self.nodes {
            if f.bytes() > CODE_LIMIT || f.bytes() > self.limit || f.work > self.cap {
                return Err(refusal("split", "budget", format!("atomic frame {} ({} B, proof weight {}) exceeds module budget ({} B, weight {}, EIP-170 {CODE_LIMIT} B)",f.name,f.bytes(),f.work,self.limit,self.cap)).into());
            }
        }
        let mut search = Search {
            counts: automatic.then(BTreeMap::new),
            ..Search::default()
        };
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
        let mut refined = BTreeSet::new();
        for seed in 0..4 {
            if let Some(p) = self.seed(seed, &order).filter(|p| refined.insert(p.clone())) {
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
            if let Some(q) = self.dag_seed(groups.clone(), hot_first).filter(|p| refined.insert(p.clone())) {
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
            return Err(refusal("split", "budget", "no feasible stateless FN cut including dispatcher and call stubs; raise the module budgets or expose smaller frames").into());
        }
        Ok(search)
    }

    pub(super) fn seed(&self, seed: usize, order: &[usize]) -> Option<Vec<usize>> {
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
