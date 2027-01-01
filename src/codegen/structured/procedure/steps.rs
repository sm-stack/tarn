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

pub(super) fn path(graph: &FGraph, root: u32, stop: Option<u32>) -> Option<Vec<Step>> {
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
            if Some(head) == stop {
                return None;
            }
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

struct Held<'a> {
    args: &'a [u32],
    indices: &'a HashMap<u32, u32>,
    work: &'a mut usize,
    reason: &'a mut &'static str,
}

/// The scalar cone ends at prior effects and prior computations. Constants
/// are compared across all the copies before becoming parameters. A select
/// closing a loop is rebuilt around Back in the extracted graph.
fn normalize(g: &FGraph, run: &[Step], buffer: u32, uses: &[u32],
    mut held: Option<Held<'_>>) -> Option<(Key, Site)> {
    if let Some(Held { args, work, .. }) = &mut held {
        **work = work.checked_sub(run.len() + args.len())?;
    }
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
    // Postorder of the predecessor and operands gives both sites the
    // same numbering even if independent computations traded places.
    // Traverse iteratively, including long arithmetic chains.
    let mut todo = roots.into_iter().map(|id| (id, false)).collect::<Vec<_>>();
    let mut nodes = Vec::new();
    let mut map = HashMap::new();
    let mut ids = Vec::new();
    let mut results = Vec::new();
    let mut local = Vec::new();
    if let Some(Held { args, .. }) = held.as_ref() {
        for &id in *args {
            if id >= first || map.insert(id, nodes.len() as u32).is_some() {
                return None;
            }
            nodes.push(FNode::WVar(nodes.len() as u32));
            ids.push(id);
            local.push(false);
        }
    }
    let mut depth = 0usize;
    while let Some((id, ready)) = todo.pop() {
        if map.contains_key(&id) {
            continue;
        }
        if id > end {
            return None;
        }
        let n = match g.nodes[id as usize] {
            n @ FNode::Num(_) if held.is_some() => n,
            FNode::Num(_) => FNode::Num(U256::ZERO),
            FNode::Word(_) => FNode::WVar(nodes.len() as u32),
            // A fixed buffer's fill index is its length in every call.
            FNode::Effect(ZeroWords, xs, _) if held.is_some() && id < first => {
                let FNode::Num(count) = g.nodes[*xs.words().first()? as usize] else { return None };
                FNode::Num(count)
            }
            // The local projection has no calldata copy. A read that
            // precedes the boundary is already a caller word.
            FNode::Read(_) | FNode::Size if held.is_some() && id < first => FNode::WVar(nodes.len() as u32),
            FNode::Read(_) | FNode::Size if held.is_some() => {
                *held.as_mut()?.reason = "internal calldata read";
                return None;
            }
            FNode::Effect(..) if id < first => FNode::WVar(nodes.len() as u32),
            _ if id < first && held.is_none() => FNode::WVar(nodes.len() as u32),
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
            n if Shape::pure(&n)
                || matches!(
                    n,
                    FNode::Ite(..)
                        | FNode::Size
                        | FNode::Read(..)
                        | FNode::Hash(..)
                        | FNode::HashOf(_)
                ) =>
            {
                n
            }
            _ => return None,
        };
        if !ready {
            todo.push((id, true));
            let mut args = n.reads();
            if matches!(n, FNode::Effect(_, _, Some(_))) {
                args.rotate_right(1);
            }
            if let Some(Held { indices, work, .. }) = &mut held {
                // A folded cell address can leave the source index
                // outside the executable cone. The proof still uses it.
                args.extend(indices.get(&id).copied());
                **work = work.checked_sub(1 + args.len())?;
            }
            for arg in args.into_iter().rev() {
                if arg >= id {
                    return None;
                }
                todo.push((arg, false));
            }
            continue;
        }
        match n {
            FNode::Effect(Open(_), ..) => depth += 1,
            FNode::Effect(Effect::Built(Taker::Hash, _), ..) => depth = depth.checked_sub(1)?,
            _ => {}
        }
        let k = nodes.len() as u32;
        // A scalar derived from a read in this run also has to cross
        // the boundary if the continuation uses it after the update.
        let node = n.reading(|x| map[&x]);
        let inside =
            matches!(node, FNode::Effect(..)) || node.reads().iter().any(|&v| local[v as usize]);
        local.push(inside);
        if inside && uses[id as usize] > end {
            if held.is_some() && !matches!(n, FNode::Effect(Peek | Data(_) | Carry, ..)) {
                return None;
            }
            results.push(k);
        }
        nodes.push(node);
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

/// Compare complete source intervals, pinning argument order before
/// walking the scalar cones. Only a held literal can vary between sites.
pub(super) fn held<'a>(
    g: &FGraph,
    uses: &[u32],
    indices: &HashMap<u32, u32>,
    work: &mut usize,
    runs: impl Iterator<Item = (&'a [Step], &'a [u32])>,
) -> Result<StepBody, &'static str> {
    let mut runs = runs.map(|(run, args)| {
        let mut reason = "interval not closed";
        normalize(g, run, 0, uses, Some(Held { args, indices, work, reason: &mut reason })).ok_or(reason)
    });
    let (key, first) = runs.next().ok_or("no sites")??;
    let mut sites = vec![first];
    for run in runs {
        let (other, site) = run?;
        if other != key { return Err("different normalized bodies"); }
        if sites.last().unwrap().end >= site.first { return Err("overlapping intervals"); }
        sites.push(site);
    }
    let params: Vec<_> = key.nodes.iter().enumerate().filter_map(|(i,n)|
        matches!(n, FNode::WVar(_)).then_some(i)).collect();
    if params.len() > 15 || sites.iter().any(|s| params.iter().any(|&i| s.ids[i] >= s.first)) {
        return Err("invalid stack arguments");
    }
    Ok(StepBody { shape: key.nodes, params, sites, results: key.results })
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
            // A fill writes the current allocation. A later fill at
            // the same address does not give it a new identity.
            // Keep the reads for a fill with the writes that use them.
            ZeroWords if i > *cuts.last().unwrap() => continue,
            ZeroWords | Effect::PutRaw | Effect::PutBytes => {}
            // A loop's final reads may carry their results to Next.
            // Leave the carriers and the back edge in the caller.
            Peek | Data(_)
                if path.get(i + 1).is_some_and(|next| {
                    matches!(
                        g.nodes[next.id as usize],
                        FNode::Effect(Carry | Next(_), ..)
                    )
                }) => {}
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
    find_windows(g, root, &last_uses(g))
}

pub(super) fn last_uses(g: &FGraph) -> Vec<u32> {
    let mut uses = vec![0; g.nodes.len()];
    for (i, n) in g.nodes.iter().enumerate() {
        let inputs = match n {
            // Only the test is a value. The other two operands are
            // control edges. Charge the test at the fork, not at the
            // later Select row that also closes a whole loop.
            FNode::Effect(Select, xs, prev) => {
                if let Some(&test) = xs.words().first() {
                    let at = prev.map_or(i as u32, |p| p + 1);
                    uses[test as usize] = uses[test as usize].max(at);
                }
                continue;
            }
            FNode::Effect(_, xs, _) => xs.words(),
            _ => n.reads(),
        };
        for id in inputs {
            uses[id as usize] = i as u32;
        }
    }
    uses
}

fn find_windows(g: &FGraph, root: u32, uses: &[u32]) -> Vec<StepBody> {
    let mut paths = Vec::new();
    let mut pending = vec![(root, None, None)];
    let mut seen = HashSet::new();
    while let Some((exit, stop, base)) = pending.pop() {
        if !seen.insert((exit, stop)) {
            continue;
        }
        let Some(path) = path(g, exit, stop) else {
            // A conditional in the turn can also have Head as its
            // predecessor. Its arms are independent spines. Never take
            // a window across their fork or include the fork in a body.
            if let FNode::Effect(Select, xs, Some(pred)) = g.nodes[exit as usize] {
                if let [_, yes, no] = xs.words()[..] {
                    if pred < exit && yes < exit && no < exit {
                        pending.push((yes, Some(pred), base));
                        pending.push((no, Some(pred), base));
                        if Some(pred) != stop
                            && !matches!(g.nodes[pred as usize], FNode::Effect(Head, ..))
                        {
                            pending.push((pred, stop, base));
                        }
                    }
                }
            }
            continue;
        };
        let mut buffer = base;
        for s in &path {
            if matches!(g.nodes[s.id as usize], FNode::Effect(Open(_), ..)) {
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
            let Some((key, site)) = normalize(g, &starts[&start][..len], buffer, uses, None) else {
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
    fn independent_operands_and_literals_are_numbered_by_use() {
        let text = "U 4\nU 0\neffect Open(0) -\neffect ZeroWords 2 0 1\n\
            effect Peek 3 1\nU 8\nwmul 4 5\nU 3\nwadd 4 7\nwmul 6 8\nwmul 9 4\nwmul 10 4\nwmul 11 4\neffect Put 4 1 12\n\
            effect Peek 13 1\nU 3\nwadd 14 15\nU 9\nwmul 14 17\nwmul 18 16\nwmul 19 14\nwmul 20 14\nwmul 21 14\neffect Put 14 1 22\n\
            effect Return 23 0\nO 24\n";
        let found = find(text);
        assert!(found
            .iter()
            .any(|b| b.params.len() == 1 && b.sites.len() == 2));
    }

    #[test]
    fn repeated_fills_keep_the_open_buffer_and_hash_cuts() {
        let source = runs(2).replace(
            "effect Peek 16 1",
            "effect ZeroWords 16 0 1\neffect Peek 17 1",
        );
        let mut text = source.lines().take(18).collect::<Vec<_>>().join("\n");
        text += "\neffect Peek 17 1\nU c\n";
        for i in 19..29 {
            text += &format!("wadd {i} 18\n");
        }
        text += "effect Put 18 1 29\neffect Return 30 0\nO 31\n";
        let text = text
            .replace("wadd 5 4", "hash 5:0:32 4:0:32")
            .replace("wadd 19 18", "hash 19:0:32 18:0:32");
        assert!(find(&text)
            .iter()
            .any(|b| b.sites.len() == 2 && b.params.len() == 1));
        assert!(find(&text.replace("19:0:32", "19:0:31")).is_empty());
    }

    #[test]
    fn an_inner_choice_at_a_loop_head_keeps_its_two_arms_separate() {
        let source = runs(2);
        let mut text = source.lines().take(30).collect::<Vec<_>>().join("\n");
        text = text
            .replace("effect ZeroWords 2 0 1", "effect Head 2 0")
            .replace("effect Peek 16 1", "effect Peek 3 1");
        text += "\neffect Select 3 1 16 29\neffect Return 3 1\neffect Select 3 1 30 31\nO 32\n";
        let bodies = find(&text);
        assert!(bodies
            .iter()
            .any(|b| b.sites.iter().map(|s| s.before).eq([3, 3])));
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
