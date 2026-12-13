//! Select source expansion sites before the final graph is exported.
//! The arithmetic planner considers scalar leaves. The cascade planner
//! also considers frames returning into a hash. Neither duplicates
//! a failing operation or an allocation. Lean re-reads the annotated source
//! with the plan and checks the link independently.
use adder::graph::{FNode, Parsed};
use std::collections::BTreeMap;

/// Count direct uses of a parameter as an arithmetic operand. When several
/// operations reuse the same operand the caller can keep it on the stack
/// across the whole chain instead of setting up a separate frame for it.
fn reuse(nodes: &[FNode]) -> usize {
    let mut uses = vec![0usize; nodes.len()];
    for node in nodes {
        use FNode::*;
        if matches!(
            node,
            WAdd(..) | WSub(..) | WMul(..) | WAddMod(..) | WMulMod(..)
        ) {
            for v in node.reads() {
                if matches!(nodes[v as usize], WVar(_)) {
                    uses[v as usize] += 1;
                }
            }
        }
    }
    uses.into_iter().max().unwrap_or(0)
}

pub fn plan(graph: &Parsed, names: &[&str], budget: usize, turns: u64) -> String {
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
                if lp.ainit.is_empty() && j < names.len() {
                    *sites.entry((j, d)).or_default() += 1;
                }
            }
        }
    }
    let mut choices = Vec::new();
    for ((j, d), count) in sites {
        let body = &graph.bodies[j];
        if !body.graph.loops.is_empty()
            || body.graph.has_arrays()
            || body.next.len() != 1
            || !body.requires.is_empty()
            || body.stop.is_some()
        {
            continue;
        }
        let nodes = &body.graph.nodes;
        let fanout = reuse(nodes);
        if fanout < 2 {
            continue;
        }
        // Reserve room for pushes and operand preparation. This is an
        // estimate. The hot backend applies the actual linked size limit.
        let bytes: usize = nodes
            .iter()
            .map(|op| match op {
                FNode::Num(n) | FNode::Const(n) => 1 + n.byte_len(),
                FNode::WVar(_) => 0,
                _ => 4,
            })
            .sum::<usize>()
            .max(1);
        let benefit = turns
            .max(1)
            .saturating_pow(d as u32)
            .saturating_mul(fanout as u64);
        let score = benefit.saturating_mul(1024) / bytes as u64;
        choices.push((
            std::cmp::Reverse(score),
            j,
            std::cmp::Reverse(d),
            count * bytes,
        ));
    }
    choices.sort();
    let mut left = budget;
    let mut selected = BTreeMap::new();
    let mut blocked = std::collections::BTreeSet::new();
    for (_, j, std::cmp::Reverse(d), cost) in choices {
        // The reader uses a depth threshold. Never select a shallower
        // group if a deeper group did not fit.
        if cost > left || blocked.contains(&j) {
            blocked.insert(j);
            continue;
        }
        left -= cost;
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
    fn budget_includes_expansion_of_nested_callees() {
        let s = "CALL 1\nCALL 1\nFN 0 10 1 0 64 256 32\nFN 1 20 1 0 64 256 32\nCALL 0\nCALL 0\n";
        assert!(cascade(s, 40, 49).unwrap().is_empty());
        assert_eq!(cascade(s, 40, 89).unwrap(), [0]);
        assert_eq!(cascade(s, 40, 90).unwrap(), [0, 1]);
        assert!(cascade(s, 20, 90).is_err());
        assert!(cascade(&s.replace("1 20", "1 10"), 40, 90).is_err());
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
        let mut number = || fields.next().and_then(|x| x.parse::<usize>().ok()).ok_or("bad frame");
        match head {
            Some("FN") => {
                let (id, pc, _, returned) = (number()?, number()?, number()?, number()?);
                if frames.insert(id, (pc, returned == 0 && fields.next().is_some())).is_some() {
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
    if starts.windows(2).any(|w| w[0] == w[1]) { return Err("duplicate entry"); }
    if starts.last().is_some_and(|p| *p >= size) { return Err("invalid code size"); }
    starts.push(size);
    for (&id, &(pc, lands)) in &frames {
        let end = starts[starts.binary_search(&pc).map_err(|_| "bad entry")? + 1];
        let bytes = end.checked_sub(pc).ok_or("invalid code size")?.saturating_add(growth.get(&id).copied().unwrap_or(0));
        let sites: Vec<_> = calls.iter().filter(|c| c.1 == id).collect();
        if !lands || sites.len() < 2 { continue; }
        let cost = bytes.saturating_mul(sites.len() - 1);
        if cost > room { continue; }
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
