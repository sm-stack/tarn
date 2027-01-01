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

#[derive(Clone, Debug)]
pub(super) struct Interval {
    pub turns: Vec<u32>,
    pub skip: usize,
    pub steps: usize,
    pub weight: u64,
}

pub(super) struct Group {
    pub window: Window,
    pub body: steps::StepBody,
    pub intervals: Vec<Interval>,
}

struct Sequence {
    window: Window,
    turns: Vec<u32>,
    weight: u64,
    path: Vec<Step>,
    // Positions in path immediately after complete Grow steps.
    cuts: Vec<usize>,
    skip: usize,
}

fn sequences(g: &FGraph, root: u32, opt: &Options) -> Vec<Sequence> {
    let mut out = Vec::new();
    let mut pending = vec![(root, None, None, Vec::new(), 1u64)];
    while let Some((end, stop, mut current, turns, weight)) = pending.pop() {
        let Some(path) = steps::path(g, end, stop) else {
            continue;
        };
        let mut next = None;
        let mut skip = 0;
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
            match op {
                Open(_) if current.is_some() => {
                    // A nested build is one opaque Grow step.
                    nested = 1;
                    separate = true;
                    skip += 1;
                    continue;
                }
                ZeroWords => {
                    current = Window::read(g, s.id);
                    next = None;
                    skip = 0;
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
                    current = None;
                    continue;
                }
            }
            let Some(window) = current else { continue };
            let from = next.take().unwrap_or(i);
            if let Some(close) = s.close {
                let FNode::Effect(Select, args, _) = g.nodes[close as usize] else {
                    break;
                };
                let Some(&index) = xs.words().first() else {
                    break;
                };
                let mut nested = turns.clone();
                nested.push(index);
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
                    nested,
                    weight.saturating_mul(trips),
                ));
            }
            if separate {
                separate = false;
                out.push(Sequence {
                    window,
                    turns: turns.clone(),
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
    out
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
fn anchors<'a>(g: &FGraph, seqs: &'a [Sequence]) -> Vec<Vec<Anchor<'a>>> {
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
                    for n in &g.nodes[s.id as usize + 1..=s.end(g) as usize] {
                        if let FNode::Effect(_, xs, _) = n {
                            todo.extend(xs.words());
                        }
                    }
                }
            }
            let mut seen = HashSet::new();
            while let Some(id) = todo.pop() {
                if !seen.insert(id) {
                    continue;
                }
                if let Some(keys) = nodes.get(&id) {
                    for &key in keys {
                        hits.entry(key).or_insert((k, k + 1)).1 = k + 1;
                    }
                } else if !matches!(g.nodes[id as usize], FNode::Effect(..)) {
                    todo.extend(g.nodes[id as usize].reads());
                }
            }
        }
        for (key, (lo, hi)) in hits {
            if args[&key].iter().any(|&id| id >= seq.path[seq.cuts[lo]].id) {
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
    groups.into_values().collect()
}

// Recover the logical index retained by Grow.peek/poke when cellAddress
// folded i to a byte address or moved the literal in i + d past the
// shift. Keep one reverse lookup per row, shared by all attempted cuts.
fn folded_indices(g: &FGraph) -> HashMap<u32, u32> {
    // cellAddress emits a fresh absolute literal even when its value
    // equals a scalar. Never feed that address back into scalar lookup.
    let addresses: HashSet<_> = g
        .nodes
        .iter()
        .filter_map(|n| match n {
            FNode::Effect(Put | Peek, xs, _) => xs.words().first().copied(),
            _ => None,
        })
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
                if !addresses.contains(&id) {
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

pub(super) fn groups(g: &FGraph, root: u32, opt: &Options) -> Vec<Group> {
    let seqs = sequences(g, root, opt);
    let uses = steps::last_uses(g);
    let indices = folded_indices(g);
    let mut groups = Vec::new();
    for mut sites in anchors(g, &seqs) {
        // Prefer a whole loop. If two calls share the same enclosing
        // step, only the turn can distinguish their intervals.
        let mut counts = HashMap::<_, usize>::new();
        for a in &sites {
            *counts.entry(a.run(0, 0)[0].id).or_default() += 1;
        }
        sites.sort_by_key(|a| a.run(0, 0)[0].id);
        let mut seen = HashSet::new();
        sites.retain(|a| counts[&a.run(0, 0)[0].id] == 1 && seen.insert(a.site));
        if sites.len() < 2 {
            continue;
        }
        let make = |left, right| {
            steps::held(
                g,
                &uses,
                &indices,
                sites
                    .iter()
                    .map(|a| (a.run(left, right), a.args.as_slice())),
            )
        };
        let Some(mut body) = make(0, 0) else { continue };
        let (mut left, mut right) = (0, 0);
        while sites.iter().all(|a| a.lo > left) {
            let Some(more) = make(left + 1, right) else {
                break;
            };
            left += 1;
            body = more;
        }
        while sites.iter().all(|a| a.hi + right + 1 < a.seq.cuts.len()) {
            let Some(more) = make(left, right + 1) else {
                break;
            };
            right += 1;
            body = more;
        }
        let intervals = sites
            .iter()
            .map(|a| Interval {
                turns: a.seq.turns.clone(),
                skip: a.seq.skip + a.lo - left,
                steps: a.hi - a.lo + left + right,
                weight: a.seq.weight,
            })
            .collect();
        groups.push(Group {
            window: sites[0].seq.window,
            body,
            intervals,
        });
    }
    groups.sort_by_key(|g| std::cmp::Reverse(g.body.saving()));
    groups
}
