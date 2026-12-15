//! Select source expansion sites before the final graph is exported.
//! The placement planner considers scalar leaves. The cascade planner
//! also considers frames returning into a hash. Neither duplicates
//! a failing operation or an allocation. Lean re-reads the annotated source
//! with the plan and checks the link independently.
use adder::graph::{FNode, Parsed};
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

// Bound the additional source nodes even when most operations disappear
// during lowering. Account for callees duplicated by an expanded parent.
const MAX_EXTRA_NODES: usize = 2048;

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
        let bytes = nodes
            .iter()
            .map(|op| match op {
                FNode::Num(n) | FNode::Const(n) => 1 + n.byte_len(),
                FNode::WVar(_) => 0,
                _ => 4,
            })
            .sum::<usize>()
            .max(1);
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
        // Two jumps, two destinations and two PUSH2s, plus a possible
        // stack move for each result and repeated parameter.
        let saved = 24 + 3 * (body.next.len() + fanout.saturating_sub(1)) as u64;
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
    let mut remaining = MAX_EXTRA_NODES;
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
        let g = adder::graph::parse("B\nWV 0\nread 0\nN 1\nB\nWV 0\nxor 0 0\nN 0 1\nW 4\nwcall 0 0 0\nwcall 1 0 0\nwcall 1 1 0\nO 1 2 3\n");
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
        let mut g = adder::graph::parse("B\nWV 0\nwmul 0 0\nN 1\nW 4\nwcall 0 0 0\nO 1\n");
        g.bodies[0]
            .graph
            .nodes
            .resize(MAX_EXTRA_NODES + 1, FNode::WVar(0));
        assert_eq!(plan(&g, &["square"], usize::MAX, 1), "");
        assert_eq!(guided(&g, &["square"], usize::MAX, 1, Some(&BTreeMap::from([(0, 9)])), &[]), "");
    }

    #[test]
    fn measured_leaf_recovers_the_removed_copy() {
        let g = adder::graph::parse("B\nWV 0\nwmul 0 0\nwadd 1 0\nN 2\nW 4\nwcall 0 0 0\nO 1\n");
        assert_eq!(plan(&g, &["poly"], 4, 1), "");
        assert_eq!(guided(&g, &["poly"], 4, 1, Some(&BTreeMap::from([(0, 2)])), &[]), "poly");
    }

    #[test]
    fn deep_sites_first() {
        let g = adder::graph::parse("B\nWV 0\nwmul 0 0\nN 1\nB\nWV 0\nwcall 0 0 0\nN 1\nU 3\nwcall 0 0 0\nWL 1 0 0 1\nO 2\n");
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
