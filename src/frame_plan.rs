//! Plan individual word call sites from linked code and a workload.
//! For unsupported graphs the source planner retains the original
//! frame-level expansion budget and reader proof.
use tarn::graph::{FNode, Parsed};
use tarn::simplify::Site;
use std::collections::BTreeMap;

/// Repeated arithmetic in local, unannotated definitions can make the
/// expanded form larger than the deployment budget. Source rows are only
/// hints. The alternative export checks the type and proves the same entry.
pub fn outline(source: &str) -> String {
    let mut uses = BTreeMap::<_, usize>::new();
    let mut leaves = BTreeMap::<_, usize>::new();
    for row in source.lines() {
        let fields: Vec<_> = row.split_whitespace().collect();
        let [scope, op, line, target] = fields[..] else {
            continue;
        };
        // Column-level diagnostic rows accompany the operation rows.
        // They neither count as arithmetic nor disqualify a leaf.
        if op.starts_with("site.") {
            continue;
        }
        if op == "apply" {
            *uses.entry(target).or_default() += 1;
        }
        match op {
            "def"
                if target == "-"
                    && line.starts_with("src/Main.lean:")
                    && !scope.contains([',', '@', '+']) =>
            {
                leaves.insert(scope, 0);
            }
            "wadd" | "wsub" | "wmul" | "wdiv" | "wmod" => {
                if let Some(count) = leaves.get_mut(scope) {
                    *count += 1;
                }
            }
            _ => {
                leaves.remove(scope);
            }
        }
    }
    let mut ranked = leaves
        .into_iter()
        .filter_map(|(name, ops)| {
            let copies = uses.get(name)?.checked_sub(1)?;
            (copies > 0 && (4..=128).contains(&ops))
                .then_some((std::cmp::Reverse(copies * ops), name))
        })
        .collect::<Vec<_>>();
    ranked.sort_unstable();
    ranked
        .iter()
        .take(8)
        .map(|(_, name)| format!("+{name}"))
        .collect::<Vec<_>>()
        .join(",")
}

/// Discovery over-approximates eligible helpers. Inspect the actual lowered
/// bodies before asking the reader for a second export. A loop carrying
/// more words than SWAP16 can reach risks spills across a nested call.
/// Small graphs with such tuples get their inline layout first.
///
/// For large array programs, keep the stage boundaries (turns, updates,
/// hashes, unconditional tables and branches between array callees).
/// A fallible helper must still unwind its caller, and a little arithmetic
/// leaf in a turn can be more expensive to call than to evaluate inline.
/// The reader retains user-declared internal functions in either case.
pub fn regions<'a>(graph: &Parsed, names: &'a [String], large: bool) -> Option<Vec<&'a str>> {
    use FNode::*;
    if !graph.graph.has_arrays() || names.len() != graph.bodies.len() {
        return None;
    }
    let frames = names.iter().zip(&graph.bodies).filter(|(n, _)| *n != "-");
    if !large {
        return graph.bodies.iter().any(|b| b.next.len() > 16).then(Vec::new);
    }
    let mut keep = Vec::new();
    let mut changed = false;
    for (name, b) in frames {
        let g = &b.graph;
        let has = |test: fn(&FNode) -> bool| g.nodes.iter().any(test);
        let branch = has(|n| matches!(n, Ite(..) | AIte(..)));
        let table = !branch && has(|n| matches!(n, ALit(_)));
        let array_call = has(|n| matches!(n, AVar(_))) &&
            (g.loops.len() >= 3 || branch && g.loops.len() >= 2);
        let wide = g.nodes.len() >= 64 && !has(|n| matches!(n, Input(_) | Word(_) | Read(_)));
        let stage = !b.anext.is_empty() || g.loops.iter().any(|lp| lp.count.is_some())
            || has(|n| matches!(n, ASet(..) | Hash(..) | HashOf(..) | HashArr(..) | HashData(..) | Pre(..)))
            || array_call || wide || table;
        if stage && b.requires.is_empty() && b.ran.is_empty() {
            keep.push(name.as_str());
        } else {
            changed = true;
        }
    }
    (changed && !keep.is_empty()).then_some(keep)
}

/// A supported word operation can save a call even if it reads a
/// parameter only once (e.g. a shift followed by byte extraction).
fn reuse(nodes: &[FNode]) -> usize {
    let mut uses = vec![0usize; nodes.len()];
    let mut supported = false;
    for node in nodes {
        use FNode::*;
        if matches!(
            node,
            WAdd(..)
                | WSub(..)
                | WMul(..)
                | WAddMod(..)
                | WMulMod(..)
                | And(..)
                | Or(..)
                | Xor(..)
                | ShlBy(..)
                | ShrBy(..)
                | Byte(..)
                | Read(..)
        ) {
            supported = true;
            for v in node.reads() {
                if matches!(nodes[v as usize], WVar(_)) {
                    uses[v as usize] += 1;
                }
            }
        }
    }
    uses.into_iter()
        .max()
        .unwrap_or(0)
        .max(usize::from(supported))
}

/// The bytes of a body before it is laid out: a word for each constant and
/// four for any other operation.
fn text(nodes: &[FNode]) -> usize {
    nodes
        .iter()
        .map(|op| match op {
            FNode::Num(n) | FNode::Const(n) => 1 + n.byte_len(),
            FNode::WVar(_) => 0,
            _ => 4,
        })
        .sum::<usize>()
        .max(1)
}

/// Two jumps, two destinations and two PUSH2s, plus a possible stack move for
/// each result and repeated parameter.
fn overhead(results: usize, fanout: usize) -> u64 {
    24 + 3 * (results + fanout.saturating_sub(1)) as u64
}

/// How often each body runs in one call, by `turns` turns of each loop.
fn static_calls(graph: &Parsed, turns: u64) -> Vec<u64> {
    let mut calls = vec![0u64; graph.bodies.len()];
    // A body calls only those before it.
    for i in (0..=graph.bodies.len()).rev() {
        let (g, runs) = graph.bodies.get(i).map_or((&graph.graph, 1), |b| (&b.graph, calls[i]));
        for lp in &g.loops {
            let each = if lp.count.is_some() { runs.saturating_mul(turns.max(1)) } else { runs };
            let to = &mut calls[lp.body as usize];
            *to = to.saturating_add(each);
        }
    }
    calls
}

/// At how many places each body is called.
pub fn sites(graph: &Parsed) -> Vec<usize> {
    let mut sites = vec![0; graph.bodies.len()];
    for g in graph.bodies.iter().map(|b| &b.graph).chain([&graph.graph]) {
        for lp in g.loops.iter().filter(|lp| lp.count.is_none()) {
            sites[lp.body as usize] += 1;
        }
    }
    sites
}

/// Of the frames `names` by body, those that are worth their calls: what the
/// calls cost is no more than what the bytes of the other copies would, at
/// `byte` gas each spread over `runs` calls of the contract. `measured` has the
/// calls of each body in a workload of so much weight. Without it each loop
/// takes `turns` turns. A frame with a loop or an array stays: it is there for
/// the stack or the memory and not for its bytes.
pub fn priced<'a>(graph: &Parsed, names: &[&'a str], measured: Option<(&BTreeMap<usize, u64>, u64)>, turns: u64, byte: u64, runs: u64) -> Vec<&'a str> {
    let sites = sites(graph);
    let fixed = static_calls(graph, turns);
    let worth = |j: usize| {
        let body = &graph.bodies[j];
        if body.graph.has_arrays() || !body.anext.is_empty() || body.graph.loops.iter().any(|lp| lp.count.is_some()) {
            return true;
        }
        let (calls, weight) = measured.map_or((fixed[j], 1), |(calls, weight)| (calls.get(&j).copied().unwrap_or(0), weight.max(1)));
        let each = overhead(body.next.len(), reuse(&body.graph.nodes));
        let spent = u128::from(calls) * u128::from(each) * u128::from(runs);
        let saved = sites[j].saturating_sub(1) as u128 * text(&body.graph.nodes) as u128 * u128::from(byte) * u128::from(weight);
        spent <= saved
    };
    names.iter().enumerate().filter(|&(j, name)| *name != "-" && j < graph.bodies.len() && worth(j)).map(|(_, name)| *name).collect()
}

// Bound the additional source nodes even when most operations disappear
// during lowering. Account for callees duplicated by an expanded parent.
const MAX_FRONTEND_EXTRA_NODES: usize = 2048;

pub fn plan(graph: &Parsed, names: &[&str], budget: usize, turns: u64) -> String {
    guided(graph, names, budget, turns, None, &[])
}

pub fn guided(
    graph: &Parsed,
    names: &[&str],
    budget: usize,
    turns: u64,
    calls: Option<&BTreeMap<usize, u64>>,
    cascade: &[usize],
) -> String {
    let mut depth = vec![None; graph.bodies.len() + 1];
    depth[graph.bodies.len()] = Some(0usize);
    let mut sites = BTreeMap::<(usize, usize), usize>::new();
    // Export is topological. Frame bodies start again at depth zero.
    for i in (0..depth.len()).rev() {
        let Some(d) = depth[i] else { continue };
        let g = graph.bodies.get(i).map_or(&graph.graph, |b| &b.graph);
        for lp in &g.loops {
            let j = lp.body as usize;
            if lp.count.is_some() {
                depth[j] = depth[j].max(Some(d + 1));
            } else {
                depth[j] = Some(0);
                if lp.ainit.is_empty() && j < names.len() && names[j] != "-" {
                    // Entry counts cover the whole frame, not individual
                    // source sites. Price the entire expansion together.
                    let d = if calls.is_some() { 0 } else { d };
                    *sites.entry((j, d)).or_default() += 1;
                }
            }
        }
    }
    let mut sizes = Vec::<Option<(usize, usize)>>::new();
    for (j, body) in graph.bodies.iter().enumerate() {
        let nodes = &body.graph.nodes;
        let bytes = text(nodes);
        let safe = !body.graph.has_arrays()
            && !body.next.is_empty()
            && body.anext.is_empty()
            && body.requires.is_empty()
            && body.ran.is_empty()
            && body.stop.is_none();
        let size = safe.then_some((bytes, nodes.len())).and_then(|start| {
            body.graph.loops.iter().try_fold(start, |(b, n), lp| {
                if lp.count.is_some() || !lp.ainit.is_empty() || !cascade.contains(&j) {
                    return None;
                }
                let (extra, added) = sizes.get(lp.body as usize).copied().flatten()?;
                Some((b.checked_add(extra)?, n.checked_add(added)?))
            })
        });
        sizes.push(size);
    }
    let mut choices = Vec::new();
    for ((j, d), count) in sites {
        let Some((bytes, nodes)) = sizes[j] else {
            continue;
        };
        let body = &graph.bodies[j];
        let fanout = reuse(&body.graph.nodes);
        if fanout == 0 && !cascade.contains(&j) {
            continue;
        }
        let hits = match calls {
            Some(c) => c.get(&j).copied().unwrap_or(0),
            None => turns
                .max(1)
                .saturating_pow(d as u32)
                .saturating_mul(count as u64),
        };
        if hits == 0 {
            continue;
        }
        let saved = overhead(body.next.len(), fanout);
        // A measured all-sites expansion also removes the shared leaf.
        // Still charge every copy against the proof budget below.
        let removed = usize::from(calls.is_some() && body.graph.loops.is_empty());
        // Reserve up to one instruction for layout changes at the site.
        let cost = (count - removed).saturating_mul(bytes).max(bytes.min(4));
        let score = u128::from(hits) * u128::from(saved) * 1024 / cost as u128;
        choices.push((
            std::cmp::Reverse(score),
            j,
            std::cmp::Reverse(d),
            cost,
            count.saturating_mul(nodes),
        ));
    }
    choices.sort();
    let mut left = budget;
    let mut remaining = MAX_FRONTEND_EXTRA_NODES;
    let mut selected = BTreeMap::new();
    let mut blocked = std::collections::BTreeSet::new();
    for (_, j, std::cmp::Reverse(d), cost, nodes) in choices {
        // The reader uses a depth threshold. Never select a shallower
        // group if a deeper group did not fit.
        if nodes > remaining || cost > left || blocked.contains(&j) {
            blocked.insert(j);
            continue;
        }
        left -= cost;
        remaining -= nodes;
        selected.insert(j, d);
    }
    selected
        .into_iter()
        .map(|(j, d)| {
            if d == 0 {
                names[j].to_owned()
            } else {
                format!("{}@{d}", names[j])
            }
        })
        .collect::<Vec<_>>()
        .join(",")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn discovery_keeps_a_table_and_inlines_the_arithmetic_leaf() {
        let mut g = tarn::graph::parse("B\nWV 0\nwmul 0 0\nN 1\nB\nalit 1 2\nWV 0\naget 0 1\nN 2\nalit 3 4\nU 0\naget 0 1\nO 2\n");
        let names = ["square".into(), "lookup".into()];
        assert_eq!(regions(&g, &names, true), Some(vec!["lookup"]));
        assert_eq!(regions(&g, &names, false), None);
        g.bodies[1].next.resize(17, 2);
        assert_eq!(regions(&g, &names, false), Some(vec![]));
        g.bodies[1].requires.push((1, vec![], vec![]));
        assert_eq!(regions(&g, &names, true), None);
    }

    #[test]
    fn sharing_only_tries_repeated_local_arithmetic_leaves() {
        let mut s = "step def src/Main.lean:3 -\n".to_owned();
        s += &"step wmul src/Main.lean:4 -\n".repeat(4);
        s += "entry apply src/Main.lean:8 step\n";
        assert_eq!(outline(&s), "");
        s += "entry apply src/Main.lean:9 step\n";
        assert_eq!(outline(&s), "+step");
        let spans = s.replace("step wmul", "step site.wmul src/Main.lean:4:10 step\nstep wmul");
        assert_eq!(outline(&spans), "+step");
        assert_eq!(outline(&s.replace("Main", "Lib")), "");
        assert_eq!(outline(&s.replace("3 -", "3 frame")), "");
        assert_eq!(outline(&(s + "step aset src/Main.lean:4 -\n")), "");
    }

    #[test]
    fn budget_includes_expansion_of_nested_callees() {
        let s = "CALL 1\nCALL 1\nFN 0 10 1 0 64 256 32\nFN 1 20 1 0 64 256 32\nCALL 0\nCALL 0\n";
        assert!(cascade(s, 40, 49).unwrap().is_empty());
        assert_eq!(cascade(s, 40, 89).unwrap(), [0]);
        assert_eq!(cascade(s, 40, 90).unwrap(), [0, 1]);
        assert!(cascade(s, 20, 90).is_err());
        assert!(cascade(&s.replace("1 20", "1 10"), 40, 90).is_err());
    }

    #[test]
    fn measured_calls_price_word_tuples_and_skip_cold_frames() {
        let g = tarn::graph::parse("B\nWV 0\nread 0\nN 1\nB\nWV 0\nxor 0 0\nN 0 1\nW 4\nwcall 0 0 0\nwcall 1 0 0\nwcall 1 1 0\nO 1 2 3\n");
        let choose = |a, b, budget| {
            guided(
                &g,
                &["load", "mix"],
                budget,
                1,
                Some(&BTreeMap::from([(0, a), (1, b)])),
                &[],
            )
        };
        assert_eq!(choose(1, 100, 4), "mix");
        assert_eq!(choose(100, 1, 4), "load");
        assert_eq!(choose(0, 1, 100), "mix");
        assert_eq!(choose(1, 1, 8), "load,mix");
        assert_eq!(plan(&g, &["load", "mix"], 8, 1), "load,mix");
    }

    #[test]
    fn expansion_is_bounded_even_with_room_for_all_bytes() {
        let mut g = tarn::graph::parse("B\nWV 0\nwmul 0 0\nN 1\nW 4\nwcall 0 0 0\nO 1\n");
        g.bodies[0]
            .graph
            .nodes
            .resize(MAX_FRONTEND_EXTRA_NODES + 1, FNode::WVar(0));
        assert_eq!(plan(&g, &["square"], usize::MAX, 1), "");
        assert_eq!(guided(&g, &["square"], usize::MAX, 1, Some(&BTreeMap::from([(0, 9)])), &[]), "");
    }

    #[test]
    fn measured_leaf_recovers_the_removed_copy() {
        let g = tarn::graph::parse("B\nWV 0\nwmul 0 0\nwadd 1 0\nN 2\nW 4\nwcall 0 0 0\nO 1\n");
        assert_eq!(plan(&g, &["poly"], 4, 1), "");
        assert_eq!(guided(&g, &["poly"], 4, 1, Some(&BTreeMap::from([(0, 2)])), &[]), "poly");
    }

    #[test]
    fn a_frame_stays_where_its_bytes_pay_for_its_calls() {
        // Arrange: a square at two places, one of them in a loop, and a body
        // with a loop of its own that is called once.
        let g = tarn::graph::parse("B\nWV 0\nwmul 0 0\nN 1\nB\nWV 0\nwcall 0 0 0\nN 1\nB\nWV 0\nU 3\nWL 1 1 0 0\nN 2\nW 4\nwcall 0 0 0\nwcall 2 0 1\nO 2\n");
        let names = ["square", "-", "walk"];
        let calls = |n| BTreeMap::from([(0, n), (2, 1)]);

        // Act: 30 gas a call against 4 bytes at 200 gas over the runs.
        let by = |n, weight, runs| priced(&g, &names, Some((&calls(n), weight)), 8, 200, runs);
        let fixed = |runs| priced(&g, &names, None, 8, 200, runs);

        // Assert
        assert_eq!(static_calls(&g, 8), [9, 8, 1]);
        assert_eq!(sites(&g), [2, 0, 1]);
        assert_eq!((by(1, 1, 26), by(1, 1, 27)), (vec!["square", "walk"], vec!["walk"]));
        assert_eq!((by(9, 9, 26), by(9, 1, 26)), (vec!["square", "walk"], vec!["walk"]));
        assert_eq!((fixed(2), fixed(3)), (vec!["square", "walk"], vec!["walk"]));
        assert_eq!(by(0, 1, 1_000_000), ["square", "walk"]);
    }

    #[test]
    fn deep_sites_first() {
        let g = tarn::graph::parse("B\nWV 0\nwmul 0 0\nN 1\nB\nWV 0\nwcall 0 0 0\nN 1\nU 3\nwcall 0 0 0\nWL 1 0 0 1\nO 2\n");
        assert_eq!(plan(&g, &["square"], 3, 8), "");
        assert_eq!(plan(&g, &["square"], 4, 8), "square@1");
        assert_eq!(plan(&g, &["square"], 8, 8), "square");
    }
}

/// Estimate incremental text from an already linked scalar plan. A run
/// of calls landing in a single hash is especially valuable to inline:
/// this exposes both its input prefixes and its output offsets. Charge
/// each extra copy, including copies of previously expanded children.
pub fn cascade(plan: &str, size: usize, limit: usize) -> Result<Vec<usize>, &'static str> {
    let mut frames = BTreeMap::new();
    let mut calls = Vec::new();
    let mut parent = None;
    for line in plan.lines() {
        let mut fields = line.split_whitespace();
        let head = fields.next();
        let mut number = || {
            fields
                .next()
                .and_then(|x| x.parse::<usize>().ok())
                .ok_or("bad frame")
        };
        match head {
            Some("FN") => {
                let (id, pc, _, returned) = (number()?, number()?, number()?, number()?);
                if frames
                    .insert(id, (pc, returned == 0 && fields.next().is_some()))
                    .is_some()
                {
                    return Err("duplicate frame");
                }
                parent = Some(id);
            }
            Some("CALL") => {
                calls.push((parent, number()?));
            }
            _ => {}
        }
    }
    let mut room = limit.saturating_sub(size);
    let mut growth = BTreeMap::<usize, usize>::new();
    let mut result = vec![];
    let mut starts: Vec<_> = frames.values().map(|x| x.0).collect();
    starts.sort_unstable();
    if starts.windows(2).any(|w| w[0] == w[1]) {
        return Err("duplicate entry");
    }
    if starts.last().is_some_and(|p| *p >= size) {
        return Err("invalid code size");
    }
    starts.push(size);
    for (&id, &(pc, lands)) in &frames {
        let end = starts[starts.binary_search(&pc).map_err(|_| "bad entry")? + 1];
        let bytes = end
            .checked_sub(pc)
            .ok_or("invalid code size")?
            .saturating_add(growth.get(&id).copied().unwrap_or(0));
        let sites: Vec<_> = calls.iter().filter(|c| c.1 == id).collect();
        if !lands || sites.len() < 2 {
            continue;
        }
        let cost = bytes.saturating_mul(sites.len() - 1);
        if cost > room {
            continue;
        }
        room -= cost;
        result.push(id);
        for (caller, _) in sites {
            if let Some(caller) = caller {
                let extra = growth.entry(*caller).or_default();
                *extra = extra.saturating_add(bytes);
            }
        }
    }
    Ok(result)
}

/// A CALL record lists lowered result ids after the semicolon. Follow
/// their "is" facts back to an exported projection, then associate it
/// with the JUMP just after the relocated two-byte entry address.
/// Refuse ambiguous associations and use caller counts as a fallback.
pub fn site_jumps(
    graph: &Parsed,
    plan: &str,
    facts: &str,
    relocations: &[(usize, usize)],
) -> BTreeMap<usize, tarn::simplify::Site> {
    let mut bodies = Vec::new();
    let mut results = BTreeMap::new();
    let mut unit = 0;
    for line in facts.lines() {
        let mut fields = line.split_whitespace();
        match (fields.next(), fields.next(), fields.next()) {
            (Some("B"), Some(id), _) => {
                let Ok(body) = id.parse::<usize>() else {
                    return BTreeMap::new();
                };
                bodies.push(body);
                unit = body + 1;
            }
            (Some("N"), _, _) => unit = 0,
            (Some(low), Some("is"), Some(src)) => {
                let g = if unit == 0 {
                    &graph.graph
                } else {
                    &graph.bodies[unit - 1].graph
                };
                let (Ok(low), Ok(src)) = (low.parse::<usize>(), src.parse::<usize>()) else {
                    continue;
                };
                if let Some(&FNode::WLoop(l, _)) = g.nodes.get(src) {
                    let site = (l as usize, g.loops[l as usize].body as usize);
                    results
                        .entry((unit, low))
                        .and_modify(|old| {
                            if *old != Some(site) {
                                *old = None;
                            }
                        })
                        .or_insert(Some(site));
                }
            }
            _ => {}
        }
    }
    let mut calls = relocations.iter();
    let mut jumps = BTreeMap::new();
    unit = 0;
    for line in plan.lines() {
        let mut fields = line.split_whitespace();
        match fields.next() {
            Some("FN") => {
                let Some(&body) = fields
                    .next()
                    .and_then(|s| s.parse::<usize>().ok())
                    .and_then(|id| bodies.get(id))
                else {
                    return BTreeMap::new();
                };
                unit = body + 1;
            }
            Some("CALL") => {
                let Some(&(addr, id)) = calls.next() else {
                    return BTreeMap::new();
                };
                if fields.next().and_then(|s| s.parse().ok()) != Some(id) {
                    return BTreeMap::new();
                }
                let Some((_, projections)) = line.split_once(';') else {
                    continue;
                };
                for result in projections
                    .split_whitespace()
                    .filter_map(|s| s.parse().ok())
                {
                    if let Some(&Some((l, callee))) = results.get(&(unit, result)) {
                        if bodies.get(id) == Some(&callee) {
                            jumps.insert(addr + 2, (unit, l));
                            break;
                        }
                    }
                }
            }
            _ => {}
        }
    }
    if calls.next().is_some() {
        return BTreeMap::new();
    }
    jumps
}

/// Grow a suffix on top of the best measured plan for other leaves.
/// Linked size is authoritative. A failed probe narrows the interval
/// without discarding the smaller candidates or the original export.
pub struct Stream {
    sites: Vec<Site>,
    bytes: usize,
    low: usize,
    high: usize,
    probe: usize,
}

impl Stream {
    pub fn next(&mut self, seed: &[Site], room: usize, linked: bool) -> Option<Vec<Site>> {
        if self.probe != 0 {
            if linked { self.low = self.probe; } else { self.high = self.probe; }
        }
        if self.low + 1 >= self.high { return None; }
        self.probe = if self.probe == 0 {
            (room / self.bytes).clamp(1, self.high - 1)
        } else {
            (self.low + self.high) / 2
        };
        Some(seed.iter().chain(&self.sites[..self.probe]).copied().collect())
    }
}

/// Rank sites by weighted hits per linked FN byte, including literal
/// pushes. B records translate emission order to source ids.
pub fn backend_plans(
    graph: &Parsed,
    plan: &str,
    facts: &str,
    size: usize,
    limit: usize,
    calls: &BTreeMap<usize, u64>,
    entries: u64,
    site_hits: &BTreeMap<tarn::simplify::Site, u64>,
) -> (Vec<Vec<Site>>, Option<Stream>) {
    let bodies: Vec<usize> = facts
        .lines()
        .filter_map(|s| s.strip_prefix("B ")?.parse().ok())
        .collect();
    let mut starts: Vec<(usize, usize)> = plan
        .lines()
        .filter_map(|s| {
            let mut fields = s.strip_prefix("FN ")?.split_whitespace();
            let body = *bodies.get(fields.next()?.parse::<usize>().ok()?)?;
            Some((fields.next()?.parse().ok()?, body))
        })
        .collect();
    starts.sort_unstable();
    starts.push((size, usize::MAX));
    let bytes: BTreeMap<_, _> = starts
        .windows(2)
        .map(|w| (w[0].1, w[1].0.saturating_sub(w[0].0).max(1)))
        .collect();
    // Without a workload, propagate one entry through the acyclic
    // call graph. The layout worker will compare model costs in this case.
    let mut modeled = BTreeMap::new();
    let (calls, entries) = if entries == 0 {
        for unit in (0..=graph.bodies.len()).rev() {
            let (g, hits) = if unit == graph.bodies.len() {
                (&graph.graph, 1u64)
            } else {
                (
                    &graph.bodies[unit].graph,
                    modeled.get(&unit).copied().unwrap_or(0),
                )
            };
            for call in &g.loops {
                let total = modeled.entry(call.body as usize).or_insert(0u64);
                *total = total.saturating_add(hits);
            }
        }
        (&modeled, 1)
    } else {
        (calls, entries)
    };
    let mut ranked = Vec::new();
    for (unit, g) in std::iter::once(&graph.graph)
        .chain(graph.bodies.iter().map(|b| &b.graph))
        .enumerate()
    {
        let hits = if unit == 0 {
            entries
        } else {
            calls.get(&(unit - 1)).copied().unwrap_or(0)
        };
        if hits == 0 {
            continue;
        }
        for (l, call) in g.loops.iter().enumerate() {
            let j = call.body as usize;
            let Some(&cost) = bytes.get(&j) else { continue };
            if call.count.is_some()
                || !graph.bodies[j].graph.loops.is_empty()
                || calls.get(&j) == Some(&0)
            {
                continue;
            }
            let hits = site_hits.get(&(unit, l)).copied().unwrap_or(hits);
            if hits == 0 {
                continue;
            }
            ranked.push((
                std::cmp::Reverse(u128::from(hits) * 65536 / cost as u128),
                j,
                (unit, l),
                cost,
            ));
        }
    }
    ranked.sort_unstable();
    // Reserve the hottest multi-result hash stream for a separate
    // refinement. Its clones compete together with independent leaves.
    let hot: std::collections::BTreeSet<_> = ranked.iter().map(|r| r.2).collect();
    let mut visited = std::collections::BTreeSet::new();
    let stream = ranked.iter().find_map(|&(_, _, (u, _), _)| {
        if !visited.insert(u) { return None; }
        let (g, out) = if u == 0 { (&graph.graph, &graph.outputs) }
            else { let b = &graph.bodies[u-1]; (&b.graph, &b.next) };
        let sites: Vec<_> = tarn::simplify::hash_suffix(g, out, &graph.bodies)
            .into_iter().map(|i| (u, i))
            .take_while(|s| hot.contains(s)).collect();
        if sites.len() < 2 { return None; }
        let body = g.loops[sites[0].1].body as usize;
        Some(Stream {
            high: sites.len() + 1, sites, bytes: bytes[&body], low: 0, probe: 0,
        })
    });
    if let Some(s) = &stream {
        ranked.retain(|r| !s.sites.contains(&r.2));
    }
    let mut plans = Vec::new();
    // Also try each leaf independently. Sharing across clones can change
    // the ranking, and the last clone may eliminate a whole linked frame.
    let mut seen = std::collections::BTreeSet::new();
    let leaves = ranked.iter().map(|r| r.1).filter(|&j| seen.insert(j));
    for group in std::iter::once(None).chain(leaves.take(4).map(Some)) {
        let mut left = limit.saturating_sub(size);
        let mut sites = Vec::new();
        for &(_, j, site, cost) in &ranked {
            if group.is_some_and(|k| k != j) || cost > left {
                continue;
            }
            left -= cost;
            sites.push(site);
        }
        for count in [
            1,
            sites.len().div_ceil(4),
            sites.len().div_ceil(2),
            (3 * sites.len()).div_ceil(4),
            sites.len(),
        ] {
            let subset = sites[..count.min(sites.len())].to_vec();
            if !subset.is_empty() && !plans.contains(&subset) {
                plans.push(subset);
            }
        }
    }
    (plans, stream)
}

#[test]
fn backend_budget_uses_linked_sizes_and_caller_counts() {
    let p = tarn::graph::parse("B\nWV 0\nU 1\nwadd 0 1\nN 2\nB\nWV 0\nwcall 0 0 0\nN 1\nW 4\nW 36\nwcall 0 0 0\nwcall 0 0 1\nwcall 1 0 0\nO 2 3 4\n");
    let (plans, _) = backend_plans(
        &p,
        "FN 0 30\nFN 1 60\n",
        "B 1\nB 0\n",
        100,
        180,
        &BTreeMap::from([(0, 12), (1, 10)]),
        1,
        &BTreeMap::new(),
    );
    assert_eq!(plans, vec![vec![(2, 0)], vec![(2, 0), (0, 0)]]);
    let jumps = site_jumps(
        &p,
        "CALL 0 4 : 0 ; 6 7\nCALL 0 5 : 1 ; 8\nFN 1 60\nCALL 0 6 : 0 ; 2\n",
        "B 0\nN 2\nB 1\n2 is 1 | 1\nN 1\n7 is 2 | 1\n8 is 3 | 2\n",
        &[(9, 0), (19, 0), (65, 0)],
    );
    assert_eq!(
        jumps,
        BTreeMap::from([(11, (0, 0)), (21, (0, 1)), (67, (2, 0))])
    );
    let hits = BTreeMap::from([((0, 0), 0), ((0, 1), 8), ((2, 0), 3)]);
    let (plans, _) = backend_plans(
        &p,
        "FN 0 60\n",
        "B 0\n",
        100,
        180,
        &BTreeMap::from([(0, 11), (1, 10)]),
        10,
        &hits,
    );
    assert_eq!(plans, vec![vec![(0, 1)], vec![(0, 1), (2, 0)]]);
    let mut big = p;
    big.bodies[0]
        .graph
        .nodes
        .resize(MAX_FRONTEND_EXTRA_NODES + 1, FNode::WVar(0));
    let (plans, _) = backend_plans(
        &big,
        "FN 0 60\n",
        "B 0\n",
        100,
        140,
        &BTreeMap::new(),
        0,
        &BTreeMap::new(),
    );
    assert_eq!(plans, vec![vec![(0, 0)]]);
}

#[test]
fn refine_complete_hash_producers_from_the_end() {
    let p = tarn::graph::parse("B\nWV 0\nWV 1\nN 0 1\nW 0\nW 32\nwcall 0 0 0 1\nwcall 0 1 0 1\nwcall 0 0 1 0\nwcall 0 1 1 0\nhash 2:0:20 3:0:20 4:0:20 5:0:20\nO 6\n");
    let (plans, stream) = backend_plans(
        &p, "FN 0 60\n", "B 0\n", 100, 145, &BTreeMap::new(), 1, &BTreeMap::new(),
    );
    assert!(plans.is_empty());
    let mut stream = stream.unwrap();
    let seed = [(2, 0)];
    assert_eq!(stream.next(&seed, 45, false), Some(vec![(2, 0), (0, 1)]));
    assert_eq!(stream.next(&seed, 45, true), Some(vec![(2, 0), (0, 1), (0, 0)]));
    assert_eq!(stream.next(&seed, 45, false), None);
}
