//! Index complete steps of a fixed array, separately for each enclosing turn.
use super::*;
use crate::graph::Effect::{Check, Data, Head, Next, Panic, Peek, Put, Select, ZeroWords};
use steps::Step;

#[derive(Clone, Copy, Debug)]
pub(super) struct Window {
    pub fill: u32,
    pub base: u16,
    pub count: u32,
    pub top: Option<u32>,
}

impl Window {
    fn read(g: &FGraph, fill: u32) -> Option<Self> {
        let FNode::Effect(ZeroWords, xs, Some(open)) = g.nodes[fill as usize] else {
            return None;
        };
        let FNode::Effect(Open(base), ..) = g.nodes[open as usize] else {
            return None;
        };
        let [n, start] = xs.words()[..] else {
            return None;
        };
        let FNode::Num(count) = g.nodes[n as usize] else {
            return None;
        };
        if count.is_zero() || g.nodes[start as usize] != FNode::Num(U256::from(base)) {
            return None;
        }
        // runtimeGraph keeps the source cursor even when it removes
        // the fill loop. Its value is literal in the isolated frame.
        let top = g.nodes.iter().enumerate().skip(fill as usize + 1)
            .take_while(|(_, n)| !matches!(n, FNode::Effect(..)))
            .find_map(|(i, n)| match *n {
                FNode::WAdd(x, b) if b == start && matches!(g.nodes[x as usize],
                    FNode::ShlBy(k, a) if a == fill && g.nodes[k as usize] == FNode::Num(U256::from(5))) => Some(i as u32),
                _ => None,
            });
        Some(Self {
            fill,
            base,
            count: count.try_into().ok()?,
            top,
        })
    }
}

// One parent link per loop. Expand a path only when writing a selected site.
#[derive(Default)]
struct Turns(Vec<(Option<usize>, u32)>);

impl Turns {
    fn path(&self, mut turn: Option<usize>) -> Vec<u32> {
        let mut path = Vec::new();
        while let Some(i) = turn {
            let (parent, index) = self.0[i];
            path.push(index);
            turn = parent;
        }
        path.reverse();
        path
    }
}

#[derive(Clone, Debug)]
pub(super) struct Interval {
    turn: Option<usize>,
    pub skip: usize,
    pub steps: usize,
    pub weight: u64,
}

pub(super) struct Group {
    pub helper: u32,
    turns: Arc<Turns>,
    pub window: Window,
    pub body: steps::StepBody,
    pub intervals: Vec<Interval>,
}

impl Group {
    pub(super) fn turns(&self, interval: &Interval) -> Vec<u32> {
        self.turns.path(interval.turn)
    }
}

struct Sequence {
    window: Window,
    turn: Option<usize>,
    weight: u64,
    path: Vec<Step>,
    // Positions in path immediately after complete Grow steps.
    cuts: Vec<usize>,
    skip: usize,
}

fn sequences(g: &FGraph, root: u32, text: &str, opt: &Options) -> (Vec<Sequence>, Turns) {
    let mut out = Vec::new();
    // A nested build can lower to a partial fill, several updates and
    // a hash. Resume at the source offset, not the lowered effect count.
    // Loop anchors name the first Carry, not the Head.
    let offsets: BTreeMap<(u32, u32), usize> = text
        .lines()
        .filter_map(|line| {
            let mut fields = line.strip_prefix("PROC ")?.split_whitespace();
            let kind = fields.next()?;
            let owner = fields.next()?.parse().ok()?;
            match kind {
                "ARRAY" => {
                    fields.next()?;
                }
                "TURN" => {}
                _ => return None,
            }
            let skip = fields.next()?.parse().ok()?;
            if skip > g.nodes.len() {
                return None;
            }
            Some(((owner, fields.next()?.parse().ok()?), skip))
        })
        .collect();
    let mut turns = Turns::default();
    let mut pending = vec![(root, None, None, None, 1u64)];
    while let Some((end, stop, mut current, turn, weight)) = pending.pop() {
        let Some(path) = steps::path(g, end, stop) else {
            continue;
        };
        let mut next = None;
        let mut skip = 0usize;
        let mut resume: Option<(u32, usize)> = None;
        let mut nested = 0;
        let mut separate = true;
        for (i, s) in path.iter().enumerate() {
            let FNode::Effect(op, xs, _) = g.nodes[s.id as usize] else {
                break;
            };
            if nested > 0 {
                match op {
                    Open(_) => nested += 1,
                    crate::graph::Effect::Built(..) => nested -= 1,
                    _ => {}
                }
                continue;
            }
            if let Some((anchor, offset)) = resume {
                if s.id == anchor {
                    skip = offset;
                    next = None;
                    resume = None;
                }
            }
            if matches!(
                op,
                ZeroWords
                    | crate::graph::Effect::Over(_)
                    | crate::graph::Effect::PutRaw
                    | crate::graph::Effect::Built(..)
            ) {
                if let Some(Window { fill, .. }) = current {
                    let owner = turn.map_or(fill, |i: usize| turns.0[i].1);
                    resume = offsets
                        .range((owner, s.id)..=(owner, u32::MAX))
                        .next()
                        .map(|(&(_, anchor), &offset)| (anchor, offset));
                    // Without another anchor, trailing pokes after a lowered
                    // build have no recoverable source offset. A later full
                    // fill can still establish its own independent window.
                    if resume.is_none() {
                        current = None;
                    }
                }
            }
            match op {
                Open(_)
                    if current.is_some()
                        && !path.get(i + 1).is_some_and(|s| {
                            matches!(g.nodes[s.id as usize], FNode::Effect(ZeroWords, ..))
                        }) =>
                {
                    // A nested build is one opaque Grow step.
                    nested = 1;
                    next = None;
                    separate = true;
                    skip += 1;
                    continue;
                }
                ZeroWords => {
                    if let Some(window) = Window::read(g, s.id) {
                        current = Some(window);
                        resume = None;
                        skip = 0;
                    } else {
                        skip += 1;
                    }
                    next = None;
                    separate = true;
                    continue;
                }
                Open(_) => {
                    current = None;
                    continue;
                }
                Carry => {
                    next.get_or_insert(i);
                    continue;
                }
                Head | Put | Peek | Data(_) | Check | Panic(_) => {}
                Next(_) => break,
                _ => {
                    next = None;
                    separate = true;
                    skip += 1;
                    continue;
                }
            }
            let Some(window) = current else { continue };
            if resume.is_some() {
                next = None;
                continue;
            }
            let from = next.take().unwrap_or(i);

            if let Some(close) = s.close {
                let FNode::Effect(Select, args, _) = g.nodes[close as usize] else {
                    break;
                };
                let Some(&index) = xs.words().first() else {
                    break;
                };
                let child = turns.0.len();
                turns.0.push((turn, index));
                let trips = match g.nodes[args.words()[0] as usize] {
                    FNode::Lt(_, n) => match g.nodes[n as usize] {
                        FNode::Num(x) => u64::try_from(x).unwrap_or(opt.turns),
                        _ => opt.turns,
                    },
                    _ => opt.turns,
                };
                pending.push((
                    s.end(g),
                    Some(s.id),
                    current,
                    Some(child),
                    weight.saturating_mul(trips),
                ));
            }
            if separate {
                separate = false;
                out.push(Sequence {
                    window,
                    turn,
                    weight,
                    path: vec![],
                    cuts: vec![0],
                    skip,
                });
            }
            let seq = out.last_mut().unwrap();
            seq.path.extend_from_slice(&path[from..=i]);
            seq.cuts.push(seq.path.len());
            skip += 1;
        }
    }
    (out, turns)
}

struct Anchor<'a> {
    seq: &'a Sequence,
    site: u32,
    args: Vec<u32>,
    lo: usize,
    hi: usize,
}

impl Anchor<'_> {
    fn run(&self, left: usize, right: usize) -> &[Step] {
        &self.seq.path[self.seq.cuts[self.lo - left]..self.seq.cuts[self.hi + right]]
    }
}

// Trace only value edges. Following a predecessor here would make a
// single held argument appear to feed every later update in the array.
fn anchors<'a>(g: &FGraph, seqs: &'a [Sequence], mut work: usize) -> Vec<(u32, Vec<Anchor<'a>>)> {
    let mut args = BTreeMap::<_, Vec<u32>>::new();
    let mut nodes = HashMap::<_, Vec<_>>::new();
    for h in &g.held_args {
        let key = (h.helper, h.site);
        let xs = args.entry(key).or_default();
        if h.argument as usize != xs.len() {
            return vec![];
        }
        xs.push(h.node);
        nodes.entry(h.node).or_default().push(key);
    }
    // A word shared by calls of the same helper is still a parameter,
    // but following it as an anchor would merge their source intervals.
    for keys in nodes.values_mut().filter(|keys| keys.len() > 1) {
        let mut counts = HashMap::new();
        for &(helper, _) in keys.iter() {
            *counts.entry(helper).or_insert(0usize) += 1;
        }
        keys.retain(|(helper, _)| counts[helper] == 1);
    }
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    for seq in seqs {
        let mut hits = BTreeMap::new();
        for (k, span) in seq.cuts.windows(2).enumerate() {
            let run = &seq.path[span[0]..span[1]];
            let mut todo = Vec::new();
            for s in run {
                if let FNode::Effect(_, xs, _) = g.nodes[s.id as usize] {
                    todo.extend(xs.words());
                }
                if let Some(close) = s.close {
                    if let FNode::Effect(_, xs, _) = g.nodes[close as usize] {
                        todo.push(xs.words()[0]);
                    }
                    let turn = &g.nodes[s.id as usize + 1..=s.end(g) as usize];
                    let Some(left) = work.checked_sub(turn.len()) else {
                        return vec![];
                    };
                    work = left;
                    for n in turn {
                        if let FNode::Effect(_, xs, _) = n {
                            todo.extend(xs.words());
                        }
                    }
                }
            }
            let mut seen = HashSet::new();
            while let Some(id) = todo.pop() {
                let Some(left) = work.checked_sub(1) else {
                    return vec![];
                };
                work = left;
                if !seen.insert(id) {
                    continue;
                }
                if let Some(keys) = nodes.get(&id) {
                    let Some(left) = work.checked_sub(keys.len()) else {
                        return vec![];
                    };
                    work = left;
                    for &key in keys {
                        hits.entry(key).or_insert((k, k + 1)).1 = k + 1;
                    }
                } else if !matches!(g.nodes[id as usize], FNode::Effect(..)) {
                    todo.extend(g.nodes[id as usize].reads());
                }
            }
        }
        for (key, (lo, hi)) in hits {
            if args[&key].len() > 15 || args[&key].iter().any(|&id| id >= seq.path[seq.cuts[lo]].id)
            {
                continue;
            }
            groups
                .entry((seq.window.fill, key.0))
                .or_default()
                .push(Anchor {
                    seq,
                    site: key.1,
                    args: args[&key].clone(),
                    lo,
                    hi,
                });
        }
    }
    groups
        .into_iter()
        .map(|((_, h), sites)| (h, sites))
        .collect()
}

// Recover the logical index retained by Grow.peek/poke when cellAddress
// folded i to a byte address or moved the literal in i + d past the
// shift. Keep one reverse lookup per row, shared by all attempted cuts.
fn folded_indices(g: &FGraph) -> HashMap<u32, u32> {
    // Addresses and held parameters are fresh rows. Neither can replace
    // the logical index, even when all three literals are zero.
    let excluded: HashSet<_> = g
        .nodes
        .iter()
        .filter_map(|n| match n {
            FNode::Effect(Put | Peek, xs, _) => xs.words().first().copied(),
            _ => None,
        })
        .chain(g.held_args.iter().map(|arg| arg.node))
        .collect();
    let mut literals = HashMap::new();
    let mut adds = HashMap::new();
    let mut indices = HashMap::new();
    let mut operands = HashMap::new();
    let mut base = None;
    for (id, n) in g.nodes.iter().enumerate() {
        let id = id as u32;
        match *n {
            FNode::Effect(Open(b), ..) => {
                base = Some(U256::from(b));
                literals.clear();
                adds.clear();
                indices.clear();
            }
            FNode::Num(n) => {
                if let Some(byte) = base.and_then(|b| n.checked_sub(b)) {
                    if byte % U256::from(32) == U256::ZERO {
                        if let Some(&i) = literals.get(&(byte >> 5)) {
                            indices.insert(id, i);
                        }
                    }
                }
                if !excluded.contains(&id) {
                    literals.insert(n, id);
                }
            }
            FNode::WAdd(x, y) => {
                if let FNode::ShlBy(k, i) = g.nodes[x as usize] {
                    if g.nodes[k as usize] == FNode::Num(U256::from(5)) {
                        indices.insert(id, i);
                    }
                }
                if let FNode::Num(d) = g.nodes[y as usize] {
                    if d % U256::from(32) == U256::ZERO {
                        if let Some(&i) = indices.get(&x).and_then(|&j| adds.get(&(j, d >> 5))) {
                            indices.insert(id, i);
                        }
                    }
                    adds.insert((x, d), id);
                }
            }
            FNode::Effect(Put | Peek, xs, _) => {
                if let Some(&i) = xs.words().first().and_then(|x| indices.get(x)) {
                    operands.insert(id, i);
                }
            }
            _ => {}
        }
    }
    operands
}

// Probe exponentially, then bisect the last gap. A failed probe may
// discard an opportunity but never serves as a certificate of equality.
fn extend(limit: usize, mut fits: impl FnMut(usize) -> bool) -> usize {
    let mut good = 0;
    let mut bad = limit + 1;
    while good + 1 < bad {
        let n = if bad > limit {
            (2 * good).max(1).min(limit)
        } else {
            good + (bad - good) / 2
        };
        if fits(n) {
            good = n;
        } else {
            bad = n;
        }
    }
    good
}

pub(super) fn visit(
    g: &FGraph,
    root: u32,
    text: &str,
    opt: &Options,
    mut accept: impl FnMut(Group, [bool; 2]) -> [bool; 2],
) -> bool {
    let mut skipped = false;
    let (seqs, turns) = sequences(g, root, text, opt);
    let turns = Arc::new(turns);
    let uses = steps::last_uses(g);
    let indices = folded_indices(g);
    // Charge complete steps and scalar edges, including shared cones
    // revisited under different anchors. Keep a separate replay budget
    // so late misses cannot invalidate a previously measured window.
    let budget = g.nodes.len().saturating_mul(128);
    let mut work = budget;
    let mut ranked = Vec::new();
    let make = |sites: &[Anchor<'_>], left, right, work: &mut usize| {
        steps::held(
            g,
            &uses,
            &indices,
            work,
            sites
                .iter()
                .map(|a| (a.run(left, right), a.args.as_slice())),
        )
    };
    for (helper, mut sites) in anchors(g, &seqs, budget) {
        // Prefer a whole loop. If two calls share the same enclosing
        // step, only the turn can distinguish their intervals.
        let mut counts = HashMap::<_, usize>::new();
        for a in &sites {
            *counts.entry(a.run(0, 0)[0].id).or_default() += 1;
        }
        sites.sort_by_key(|a| a.run(0, 0)[0].id);
        let mut levels = BTreeMap::<_, Vec<_>>::new();
        let mut seen = HashMap::<_, usize>::new();
        for a in sites {
            if counts[&a.run(0, 0)[0].id] == 1 {
                let n = seen.entry(a.site).or_default();
                levels.entry(*n).or_default().push(a);
                *n += 1;
            }
        }
        // A whole loop may require a calldata read that depends on its
        // induction variable. Try the nested steps with that read already
        // available to the caller. All levels share one normalization budget.
        let mut rejection = (0, "no distinct pair");
        let mut found = false;
        for sites in levels.into_values() {
            if sites.len() < 2 {
                rejection.0 = rejection.0.max(sites.len());
                continue;
            }
            let mut saving = match make(&sites, 0, 0, &mut work) {
                Ok(body) => body.saving(),
                Err(why) => {
                    if sites.len() > rejection.0 {
                        rejection = (sites.len(), why);
                    }
                    continue;
                }
            };
            let mut score = |l, r| make(&sites, l, r, &mut work).ok().map(|body| body.saving());
            let mut measure = |l, r| {
                let Some(n) = score(l, r) else { return false };
                saving = n;
                true
            };
            let left = extend(sites.iter().map(|a| a.lo).min().unwrap(), |n| measure(n, 0));
            let right = extend(
                sites
                    .iter()
                    .map(|a| a.seq.cuts.len() - 1 - a.hi)
                    .min()
                    .unwrap(),
                |n| measure(left, n),
            );
            ranked.push((std::cmp::Reverse(saving), helper, sites, left, right));
            found = true;
            break;
        }
        if !found {
            diagnostic(helper, rejection.0, rejection.1);
        }
    }
    // Retain only interval descriptors until the winner is known.
    // A child that fails compilation leaves its alternatives eligible.
    ranked.sort_by_key(|r| r.0);
    let mut occupied = [BTreeMap::new(), BTreeMap::new()];
    let mut work = budget;
    for (_, helper, sites, left, right) in ranked {
        let bounds = |a: &Anchor<'_>| {
            let run = a.run(left, right);
            (run[0].id, run.last().unwrap().end(g))
        };
        let free = occupied.each_ref().map(|reserved| {
            !sites.iter().any(|a| {
                let (start, end) = bounds(a);
                reserved
                    .range(..=end)
                    .next_back()
                    .is_some_and(|(_, &last)| last >= start)
            })
        });
        if !free.contains(&true) {
            // Without the second reservation this replay would have
            // consumed work, possibly excluding a later group.
            skipped = true;
            diagnostic(helper, sites.len(), "overlap");
            continue;
        }
        let Ok(body) = make(&sites, left, right, &mut work) else {
            diagnostic(helper, sites.len(), "replay budget");
            continue;
        };
        let intervals = sites
            .iter()
            .map(|a| Interval {
                turn: a.seq.turn,
                skip: a.seq.skip + a.lo - left,
                steps: a.hi - a.lo + left + right,
                weight: a.seq.weight,
            })
            .collect();
        let group = Group {
            helper,
            turns: Arc::clone(&turns),
            window: sites[0].seq.window,
            body,
            intervals,
        };
        for (reserve, taken) in occupied.iter_mut().zip(accept(group, free)) {
            if taken {
                reserve.extend(sites.iter().map(bounds));
            }
        }
    }
    skipped
}

#[cfg(test)]
pub(super) fn groups(g: &FGraph, root: u32, opt: &Options) -> Vec<Group> {
    let mut out = Vec::new();
    visit(g, root, "", opt, |group, free| {
        out.push(group);
        free
    });
    out
}

#[test]
fn long_matching_windows_take_logarithmic_probes() {
    let mut probes = 0;
    let n = extend(65536, |n| {
        probes += 1;
        n <= 30000
    });
    assert_eq!(n, 30000);
    assert!(probes <= 32);
}

#[test]
fn deep_sequences_share_one_parent_link_per_loop() {
    let mut g = FGraph::default();
    g.nodes.extend([
        FNode::Num(U256::from(8)),
        FNode::Num(U256::ZERO),
        effect(Open(0), None, &[]),
        effect(ZeroWords, Some(2), &[0, 1]),
    ]);
    let mut push = |n| {
        let id = g.nodes.len() as u32;
        g.nodes.push(n);
        id
    };
    let mut heads = Vec::new();
    let mut indices = Vec::new();
    let mut prev = 3;
    for _ in 0..512 {
        let index = push(effect(Carry, Some(prev), &[1]));
        prev = push(effect(Head, Some(index), &[index]));
        heads.push(prev);
        indices.push(index);
    }
    let put = push(effect(Put, Some(prev), &[1, 1]));
    let mut end = push(effect(Next(0), Some(put), &[put]));
    for (i, head) in heads.into_iter().enumerate().rev() {
        let rest = if i == 0 {
            effect(crate::graph::Effect::Return, Some(head), &[])
        } else {
            effect(Next(0), Some(head), &[head])
        };
        let after = push(rest);
        end = push(effect(Select, Some(head), &[1, end, after]));
    }
    let (seqs, turns) = sequences(&g, end, "", &Options::default());
    assert_eq!(seqs.len(), indices.len() + 1);
    assert_eq!(turns.0.len(), indices.len());
    assert_eq!(turns.path(seqs.last().unwrap().turn), indices);
}
