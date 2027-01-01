//! Runs of ordered effects. A loop owns its turn and closing selection,
//! never the continuation stored in the third operand of the selection.
use super::*;
use crate::graph::{Effect, Parts, Taker};
use Effect::{Back, Carry, Data, Head, Next, Open, Peek, Put, Select, ZeroWords};

pub(super) fn effect(op: Effect, prev: Option<u32>, args: &[u32]) -> FNode {
    FNode::Effect(op, Parts::new(args, &vec![(0, 32); args.len()]), prev)
}

#[derive(Clone, Copy)]
pub(super) struct Step {
    pub id: u32,
    // Select is emitted after its continuation, possibly far from Head.
    pub close: Option<u32>,
}

impl Step {
    // A Select follows the continuation. The last operation of a loop
    // itself is its turn, including any nested selections in that turn.
    pub fn end(&self, graph: &FGraph) -> u32 {
        self.close
            .and_then(|id| match graph.nodes[id as usize] {
                FNode::Effect(Select, xs, _) => xs.words().get(1).copied(),
                _ => None,
            })
            .unwrap_or(self.id)
    }
}

pub(super) fn spine(graph: &FGraph, root: u32) -> Option<Vec<Step>> {
    path(graph, root, None)
}

fn path(graph: &FGraph, root: u32, stop: Option<u32>) -> Option<Vec<Step>> {
    let mut steps = Vec::new();
    let mut exits = HashMap::new();
    let mut cursor = Some(root);
    while cursor != stop {
        let id = cursor?;
        let FNode::Effect(op, xs, prev) = *graph.nodes.get(id as usize)? else {
            return None;
        };
        if prev.is_some_and(|p| p >= id) {
            return None;
        }
        if op == Select {
            let head = prev?;
            let [_, _, rest] = xs.words()[..] else {
                return None;
            };
            if rest <= head
                || !matches!(graph.nodes[head as usize], FNode::Effect(Head, ..))
                || exits.insert(head, id).is_some()
                || rest >= id
            {
                return None;
            }
            cursor = Some(rest);
        } else {
            let close = exits.remove(&id);
            if close.is_some() != (op == Head) {
                return None;
            }
            steps.push(Step { id, close });
            cursor = prev;
        }
    }
    steps.reverse();
    exits.is_empty().then_some(steps)
}

/// A site's last effect is its outgoing predecessor. For a loop the
/// call itself goes at end, after all the arguments used in the turn.
#[derive(Debug)]
pub(super) struct Site {
    pub first: u32,
    pub before: u32,
    pub last: u32,
    pub end: u32,
    pub bypass: Vec<(u32, u32)>,
    pub ids: Vec<u32>,
}

#[derive(Debug)]
pub(super) struct StepBody {
    pub shape: Vec<FNode>,
    pub params: Vec<usize>,
    pub results: Vec<u32>,
    pub sites: Vec<Site>,
}

impl StepBody {
    pub fn saving(&self) -> usize {
        self.shape.len().saturating_sub(self.params.len()) * (self.sites.len() - 1)
    }
}

#[derive(Hash, PartialEq, Eq)]
struct Key {
    buffer: u32,
    nodes: Vec<FNode>,
    results: Vec<u32>,
}

/// The scalar cone ends at prior effects and prior computations. Constants
/// are compared across all the copies before becoming parameters. A select
/// closing a loop is rebuilt around Back in the extracted graph.
fn normalize(g: &FGraph, run: &[Step], buffer: u32, uses: &[u32]) -> Option<(Key, Site)> {
    let first = run.first()?.id;
    let last = run.last()?.id;
    let end = run.last()?.end(g);
    let FNode::Effect(_, _, Some(before)) = g.nodes[first as usize] else {
        return None;
    };
    let mut bypass = Vec::new();
    let mut roots = vec![last];
    let mut closes = Vec::new();
    for step in run.iter().rev() {
        if let Some(close) = step.close {
            let FNode::Effect(Select, xs, Some(head)) = g.nodes[close as usize] else {
                return None;
            };
            let [test, turn, rest] = xs.words()[..] else {
                return None;
            };
            if head != step.id || turn <= head || turn > end {
                return None;
            }
            bypass.push((close, rest));
            roots.extend([test, turn]);
            closes.push((head, test, turn));
        }
    }
    let mut owned = BTreeSet::new();
    while let Some(id) = roots.pop() {
        if id < first || !owned.insert(id) {
            continue;
        }
        if id > end {
            return None;
        }
        let node = match g.nodes[id as usize] {
            FNode::Effect(
                op @ (Carry
                | Head
                | Next(_)
                | Select
                | Peek
                | Put
                | Data(_)
                | Open(_)
                | Effect::PutRaw
                | Effect::PutBytes
                | ZeroWords
                | Effect::Over(Taker::Hash)
                | Effect::Built(Taker::Hash, _)
                | Effect::Check
                | Effect::Panic(_)),
                xs,
                prev,
            ) => FNode::Effect(op, xs, if id == first { None } else { prev }),
            n if Shape::pure(&n) || matches!(n, FNode::Ite(..) | FNode::Size | FNode::Read(..)) => {
                n
            }
            _ => return None,
        };
        for arg in node.reads() {
            if arg >= id {
                return None;
            }
            roots.push(arg);
        }
    }
    let mut nodes = Vec::new();
    let mut map = HashMap::new();
    let mut ids = Vec::new();
    let mut results = Vec::new();
    let mut depth = 0usize;
    for id in owned {
        let mut n = g.nodes[id as usize];
        match n {
            FNode::Effect(Open(_), ..) => depth += 1,
            FNode::Effect(Effect::Built(Taker::Hash, _), ..) => depth = depth.checked_sub(1)?,
            _ => {}
        }
        if id == first {
            let FNode::Effect(_, _, pred) = &mut n else {
                return None;
            };
            *pred = None;
        }
        for v in n.reads() {
            if map.contains_key(&v) {
                continue;
            }
            if v >= first {
                return None;
            }
            let k = nodes.len() as u32;
            nodes.push(match g.nodes[v as usize] {
                FNode::Num(_) => FNode::Num(U256::ZERO),
                _ => FNode::WVar(k),
            });
            ids.push(v);
            map.insert(v, k);
        }
        let k = nodes.len() as u32;
        if matches!(n, FNode::Effect(..)) && uses[id as usize] > end {
            results.push(k);
        }
        nodes.push(match n {
            FNode::Word(_) => FNode::WVar(k),
            FNode::Num(_) => FNode::Num(U256::ZERO),
            _ => n.reading(|x| map[&x]),
        });
        ids.push(id);
        map.insert(id, k);
    }
    if depth != 0 || results.len() > 15 {
        return None;
    }
    nodes.push(effect(Back, Some(map[&last]), &results));
    for (head, test, turn) in closes {
        let exit = nodes.len() as u32 - 1;
        nodes.push(effect(
            Select,
            Some(map[&head]),
            &[map[&test], map[&turn], exit],
        ));
    }
    Some((
        Key {
            buffer,
            nodes,
            results,
        },
        Site {
            first,
            before,
            last,
            end,
            bypass,
            ids,
        },
    ))
}

/// Do not split a series of reads from its write or a loop from its
/// initial carries. Nested buffers are indivisible on the outer spine.
fn windows(
    g: &FGraph,
    path: &[Step],
    mut buffer: Option<u32>,
    mut visit: impl FnMut(u32, &[Step]),
) {
    let mut cuts = vec![0];
    let mut opens = if buffer.is_some() { vec![None] } else { vec![] };
    for (i, step) in path.iter().enumerate() {
        let FNode::Effect(op, ..) = g.nodes[step.id as usize] else {
            break;
        };
        match op {
            Open(_) => {
                opens.push(buffer);
                if buffer.is_none() {
                    buffer = Some(step.id);
                    cuts = vec![i + 1];
                }
                continue;
            }
            Effect::Built(Taker::Hash, _) if !opens.is_empty() => {
                buffer = opens.pop().unwrap();
                if opens.len() > 1 {
                    continue;
                }
                if buffer.is_none() {
                    cuts = vec![i + 1];
                    continue;
                }
            }
            _ if opens.len() > 1 => continue,
            ZeroWords => {
                buffer = Some(step.id);
                cuts = vec![i + 1];
                continue;
            }
            Carry | Peek | Data(_) => continue,
            Head | Put | Effect::Check | Effect::Panic(_) | Effect::Over(Taker::Hash) => {}
            _ => {
                cuts = vec![i + 1];
                continue;
            }
        }
        let Some(base) = buffer else { continue };
        for &start in cuts.iter().rev().take(32) {
            let first = path[start].id;
            if step.end(g).saturating_sub(first) >= 6 {
                visit(base, &path[start..=i]);
            }
        }
        cuts.push(i + 1);
    }
}

/// Filter by effect sequence before comparing complete normalized graphs.
/// The key equality check, not the fingerprint, establishes a match.
pub(super) fn discover(g: &FGraph, root: u32) -> Vec<StepBody> {
    if !g.loops.is_empty() {
        return vec![];
    }
    let mut uses = vec![0; g.nodes.len()];
    for (i, n) in g.nodes.iter().enumerate() {
        let inputs = match n {
            FNode::Effect(Select, ..) => continue,
            FNode::Effect(_, xs, _) => xs.words(),
            _ => n.reads(),
        };
        for id in inputs {
            uses[id as usize] = i as u32;
        }
    }
    let mut paths = Vec::new();
    let mut pending = vec![(root, None, None)];
    while let Some((exit, stop, base)) = pending.pop() {
        let Some(path) = path(g, exit, stop) else {
            continue;
        };
        let mut buffer = base;
        for s in &path {
            if matches!(
                g.nodes[s.id as usize],
                FNode::Effect(Open(_) | ZeroWords, ..)
            ) {
                buffer = Some(s.id);
            }
            if s.close.is_some() {
                pending.push((s.end(g), Some(s.id), buffer));
            }
        }
        paths.push((base, path));
    }
    let mut buckets = HashMap::<_, Vec<_>>::new();
    for (base, path) in &paths {
        windows(g, path, *base, |buffer, run| {
            use std::hash::{Hash, Hasher};
            let mut hash = std::collections::hash_map::DefaultHasher::new();
            for s in run {
                if let FNode::Effect(op, ..) = g.nodes[s.id as usize] {
                    op.hash(&mut hash);
                }
            }
            buckets
                .entry((buffer, hash.finish()))
                .or_default()
                .push((run[0].id, run.len()));
        });
    }
    let mut starts = HashMap::new();
    for (_, path) in &paths {
        for (i, s) in path.iter().enumerate() {
            starts.insert(s.id, &path[i..]);
        }
    }
    let mut bodies = Vec::new();
    for ((buffer, _), mut windows) in buckets {
        if windows.len() < 2 {
            continue;
        }
        windows.sort_unstable();
        let mut groups = HashMap::<Key, Vec<Site>>::new();
        for (start, len) in windows {
            let Some((key, site)) = normalize(g, &starts[&start][..len], buffer, &uses) else {
                continue;
            };
            let copies = groups.entry(key).or_default();
            if copies.last().is_none_or(|prev| prev.end < site.first) {
                copies.push(site);
            }
        }
        for (key, sites) in groups {
            if sites.len() < 2 {
                continue;
            }
            let mut shape = key.nodes;
            let mut params = Vec::new();
            for (i, n) in shape.iter_mut().enumerate() {
                if matches!(n, FNode::Num(_)) {
                    let value = g.nodes[sites[0].ids[i] as usize];
                    if sites.iter().all(|s| g.nodes[s.ids[i] as usize] == value) {
                        *n = value;
                    } else {
                        params.push(i);
                    }
                } else if matches!(n, FNode::WVar(_)) {
                    params.push(i);
                }
            }
            if params.len() <= 15 && shape.len() >= 12 {
                bodies.push(StepBody {
                    shape,
                    params,
                    results: key.results,
                    sites,
                });
            }
        }
    }
    bodies.sort_by_key(|b| {
        (
            std::cmp::Reverse(b.saving()),
            b.sites[0].first,
            b.sites[0].end,
        )
    });
    bodies
}

#[cfg(test)]
mod tests {
    use super::*;

    fn runs(n: usize) -> String {
        let mut text = String::from("U 4\nU 0\neffect Open(0) -\neffect ZeroWords 2 0 1\n");
        for i in 0..n {
            let at = text.lines().count();
            text += &format!("effect Peek {} 1\nU {}\n", at - 1, 10 + i);
            for k in 2..12 {
                text += &format!("wadd {} {}\n", at + k - 1, at);
            }
            text += &format!("effect Put {at} 1 {}\n", at + 11);
        }
        let end = text.lines().count();
        text + &format!("effect Return {} 0\nO {end}\n", end - 1)
    }

    fn find(text: &str) -> Vec<StepBody> {
        let p = crate::graph::parse(text);
        discover(&p.graph, p.outputs[0])
    }

    #[test]
    fn repeated_windows_are_disjoint_and_parameterize_only_changed_literals() {
        let bodies = find(&runs(5));
        let updates = bodies.iter().find(|b| b.sites.len() == 5).unwrap();
        assert_eq!(updates.params.len(), 1);
        assert!(updates.results.is_empty());
        for b in &bodies {
            assert!(b.sites.windows(2).all(|w| w[0].end < w[1].first));
            assert!(b
                .sites
                .iter()
                .all(|s| s.before < s.first && s.last == s.end && s.bypass.is_empty()));
        }
    }

    #[test]
    fn a_branch_and_the_end_of_a_buffer_break_a_window() {
        let text = runs(2);
        assert!(find(&text.replace("effect Return 29 0", "effect Return 29 4")).is_empty());
        assert!(find(&text.replace("effect Peek 16 1", "effect Peek 3 1")).is_empty());
        let broken = text.replace("effect Return 29 0", "effect Select 3 1 16 29");
        assert!(find(&broken).is_empty());
    }

    #[test]
    fn a_closed_turn_excludes_its_false_arm() {
        let p=crate::graph::parse("U 0\neffect Open(0) -\neffect Carry 1 0\neffect Head 2 2\neffect Next 3 2\neffect Return 3 0\neffect Select 3 0 4 5\nO 6\n");
        let steps = spine(&p.graph, 6).unwrap();
        assert_eq!(steps.iter().map(|s| s.id).collect::<Vec<_>>(), [1, 2, 3, 5]);
        assert_eq!(steps[2].end(&p.graph), 4);
        assert_eq!(path(&p.graph, 4, Some(3)).unwrap().len(), 1);
    }
}
