//! Select source expansion sites before the final graph is exported.
//! Only scalar leaves are candidates. In particular this never duplicates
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
    fn deep_sites_first() {
        let g = adder::graph::parse("B\nWV 0\nwmul 0 0\nN 1\nB\nWV 0\nwcall 0 0 0\nN 1\nU 3\nwcall 0 0 0\nWL 1 0 0 1\nO 2\n");
        assert_eq!(plan(&g, &["square"], 3, 8), "");
        assert_eq!(plan(&g, &["square"], 4, 8), "square@1");
        assert_eq!(plan(&g, &["square"], 8, 8), "square");
    }
}
