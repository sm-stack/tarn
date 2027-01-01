//! Change one level of the loop forest per pass. A full expansion is
//! local to a site. Replacing a body (blocking or motion) requires a
//! unique caller, including dead projections and function references.
use super::*;
use crate::graph::{Body, LoopSpec};

pub(super) fn ids(xs: &[u32]) -> String {
    xs.iter().map(u32::to_string).collect::<Vec<_>>().join(" ")
}
pub(super) fn map(xs: &[u32], to: &[u32]) -> Vec<u32> {
    xs.iter().map(|&x| to[x as usize]).collect()
}
pub(super) fn spec(s: &LoopSpec, to: &[u32]) -> LoopSpec {
    LoopSpec {
        body: s.body,
        count: s.count.map(|x| to[x as usize]),
        init: map(&s.init, to),
        ainit: map(&s.ainit, to),
    }
}
fn project(g: &mut FGraph, s: LoopSpec, op: FNode) -> u32 {
    match op {
        ALoop(_, j) => g.loop_arr(s, j),
        WLoop(_, j) => g.loop_out(s, j, true),
        _ => unreachable!(),
    }
}
pub(super) fn copy(g: &mut FGraph, src: &FGraph, op: FNode, to: &[u32]) -> u32 {
    match op {
        ALoop(l, _) | WLoop(l, _) => project(g, spec(&src.loops[l as usize], to), op),
        ALit(t) => {
            let table = &src.tables[t as usize];
            let i = g
                .tables
                .iter()
                .position(|xs| xs == table)
                .unwrap_or_else(|| {
                    std::sync::Arc::make_mut(&mut g.tables).push(table.clone());
                    g.tables.len() - 1
                });
            g.node(ALit(i as u32))
        }
        _ => g.node(op.reading(|x| to[x as usize])),
    }
}

fn turn(g: &mut FGraph, b: &Body, s: &mut LoopSpec, r: u32) {
    let mut to = Vec::new();
    for &op in &b.graph.nodes {
        let x = match op {
            WVar(j) => s.init.get(j as usize).copied().unwrap_or(r),
            AVar(j) => s.ainit[j as usize],
            _ => copy(g, &b.graph, op, &to),
        };
        to.push(x);
    }
    s.init = map(&b.next, &to);
    s.ainit = map(&b.anext, &to);
}

fn block(b: &Body, k: u32) -> Body {
    let mut g = FGraph::over(b.graph.modulus);
    let mut s = LoopSpec {
        body: 0,
        count: None,
        init: (0..b.next.len() as u32).map(|j| g.node(WVar(j))).collect(),
        ainit: (0..b.anext.len() as u32).map(|j| g.node(AVar(j))).collect(),
    };
    let r = g.node(WVar(s.init.len() as u32));
    let factor = g.node(Num(U256::from(k)));
    let start = g.node(WMul(r, factor));
    for d in 0..k {
        let offset = g.node(Num(U256::from(d)));
        let left = g.node(WSub(start, offset));
        turn(&mut g, b, &mut s, left);
    }
    Body {
        graph: g,
        next: s.init,
        anext: s.ainit,
        ..b.clone()
    }
}

// Hoist only the frontier used by varying expressions. All original
// word parameters must pass through. Arrays may change on every turn.
fn motion(g: &mut FGraph, b: &Body, s: &mut LoopSpec) -> Option<Body> {
    if b.next
        .iter()
        .enumerate()
        .any(|(j, &x)| b.graph.nodes[x as usize] != WVar(j as u32))
    {
        return None;
    }
    let size = b.next.len() as u32;
    let mut pure = Vec::new();
    let mut used = vec![false; b.graph.nodes.len()];
    for &op in &b.graph.nodes {
        let invariant = match op {
            Num(_) | ALit(_) => true,
            WVar(j) => j < size,
            WAdd(..) | WSub(..) | WMul(..) | WDiv(..) | WMod(..) | ShlBy(..) | ShrBy(..)
            | And(..) | Or(..) | Xor(..) | AGet(..) => op.reads().iter().all(|&x| pure[x as usize]),
            _ => false,
        };
        if !invariant {
            for x in op.reads() {
                used[x as usize] = true;
            }
        }
        pure.push(invariant);
    }
    let mut inner = FGraph::over(g.modulus);
    let mut outside = Vec::new();
    let mut inside = Vec::new();
    let mut carry = Vec::new();
    let mut slots = vec![None; pure.len()];
    for (i, &op) in b.graph.nodes.iter().enumerate() {
        let x = if !pure[i] {
            0
        } else if let WVar(j) = op {
            s.init[j as usize]
        } else {
            copy(g, &b.graph, op, &outside)
        };
        outside.push(x);
        if pure[i] && used[i] && !matches!(op, WVar(_) | Num(_) | ALit(_)) && carry.len() < 4 {
            let slot = inner.node(WVar(s.init.len() as u32));
            carry.push(slot);
            slots[i] = Some(slot);
            s.init.push(x);
        }
    }
    if carry.is_empty() {
        return None;
    }
    for (i, &op) in b.graph.nodes.iter().enumerate() {
        let x = if let Some(x) = slots[i] {
            x
        } else if op == WVar(size) {
            inner.node(WVar(s.init.len() as u32))
        } else {
            copy(&mut inner, &b.graph, op, &inside)
        };
        inside.push(x);
    }
    let mut next = map(&b.next, &inside);
    next.extend(carry);
    Some(Body {
        graph: inner,
        next,
        anext: map(&b.anext, &inside),
        ..b.clone()
    })
}

/// Trade an invariant base for a pointer without growing the live state.
/// The accumulator is the only projection. Other words, including the
/// original trip count in the final slot, must pass through unchanged.
fn stride(g: &mut FGraph, b: &Body, s: &mut LoopSpec) -> Option<(Body, u32)> {
    let len = b.next.len();
    if !(3..=8).contains(&len) || !s.ainit.is_empty() || s.count != s.init.last().copied()
        || b.graph.nodes.len() > 128
        || b.next.iter().enumerate().skip(1).any(|(j, &v)| b.graph.nodes[v as usize] != WVar(j as u32))
    {
        return None;
    }
    let nodes = &b.graph.nodes;
    let (addr, base, scale, k) = nodes.iter().enumerate().find_map(|(i, &node)| {
        let WAdd(base, prod) = node else { return None };
        let WMul(scale, index) = nodes[prod as usize] else { return None };
        let WSub(n, r) = nodes[index as usize] else { return None };
        let k = u32::try_from(literal(&b.graph, scale)?).ok()?;
        (k > 1 && !k.is_power_of_two() && nodes[base as usize] == WVar(1)
            && nodes[n as usize] == WVar(len as u32 - 1) && nodes[r as usize] == WVar(len as u32))
            .then_some((i, base, scale, k))
    })?;
    if nodes[b.next[0] as usize] == WVar(1)
        || nodes.iter().enumerate().any(|(i, op)| i != addr
            && op.reads().iter().any(|&v| nodes[v as usize] == WVar(1)))
    {
        return None;
    }
    let mut body = b.clone();
    let mut inner = FGraph::over(g.modulus);
    let mut to = Vec::new();
    for (i, &op) in nodes.iter().enumerate() {
        let v = if i == addr { to[base as usize] } else { copy(&mut inner, &b.graph, op, &to) };
        to.push(v);
    }
    body.next = map(&b.next, &to);
    body.next[1] = inner.node(WAdd(body.next[1], to[scale as usize]));
    body.graph = inner;
    // Word addition in the original expression normalizes the first
    // address too, even when the input is an unbounded natural.
    let zero = g.node(Num(U256::ZERO));
    s.init[1] = g.node(WAdd(s.init[1], zero));
    Some((body, k))
}

pub(super) fn strides(p: &mut Parsed) -> Option<String> {
    pass(p, 7, &[], 0, &mut 512, false)
}

/// 1 expands small sites, 2 and 4 group hot turns, 3 moves invariants.
/// Bound the certificate as well as estimated code growth. The project
/// planner separately checks the actual linked length.
pub fn expand(p: &mut Parsed, mode: u32, hot: &[usize], budget: usize) -> Option<String> {
    if !eligible(p) { return None; }
    let mut left = (budget / 6).min(768);
    match mode {
        1..=4 => pass(p, mode, hot, budget, &mut left, false),
        // Compose two ordinary witnesses. Share the node allowance
        // and leave the graph untouched if the second edit cannot fit.
        32 | 34 => {
            let mut next = p.clone();
            let motion = pass(&mut next, 3, hot, budget, &mut left, false)?;
            let group = pass(&mut next, mode - 30, hot, budget, &mut left, false)?;
            *p = next;
            Some(format!("{motion}THEN\n{group}"))
        }
        _ => None,
    }
}

/// Bundle trials may expand only profiled sites in modules with room.
pub fn expand_selected(p: &mut Parsed, mode: u32, hot: &[usize], budget: usize) -> Option<String> {
    if !eligible(p) || !matches!(mode, 1 | 2 | 4) { return None; }
    pass(p, mode, hot, budget, &mut (budget / 6).min(768), true)
}

fn pass(p: &mut Parsed, mode: u32, hot: &[usize], budget: usize, left: &mut usize, selected: bool) -> Option<String> {
    // The backend emits a fresh copy of nested code at every site.
    let mut weights: Vec<usize> = Vec::new();
    for b in &p.bodies {
        let weight = b.graph.loops.iter().fold(b.graph.nodes.len(), |sum, l| {
            sum.saturating_add(*weights.get(l.body as usize).unwrap_or(&usize::MAX))
        });
        weights.push(weight);
    }
    let mut bytes = budget;
    let mut refs = vec![0; p.bodies.len()];
    for g in std::iter::once(&p.graph).chain(p.bodies.iter().map(|b| &b.graph)) {
        for l in &g.loops {
            refs[l.body as usize] += 1;
        }
    }
    let mut out = String::new();
    let mut busy = vec![false; p.bodies.len() + 1];
    let mut edited = vec![false; p.bodies.len() + 1];
    for u in 0..=p.bodies.len() {
        if busy[u] {
            continue;
        }
        let src = if u == 0 {
            &p.graph
        } else {
            &p.bodies[u - 1].graph
        };
        if src.loops.is_empty() {
            continue;
        }
        let mut g = FGraph::over(src.modulus);
        let mut to = Vec::new();
        let mut sites = vec![None; src.loops.len()];
        let mut changed = Vec::new();
        let mut records = String::new();
        for (i, &op) in src.nodes.iter().enumerate() {
            let l = match op {
                WLoop(l, _) | ALoop(l, _) => l as usize,
                _ => {
                    to.push(copy(&mut g, src, op, &to));
                    continue;
                }
            };
            let old = &src.loops[l];
            let id = old.body as usize;
            let b = &p.bodies[id];
            if sites[l].is_none() {
                let mut s = spec(old, &to);
                let mut n = old
                    .count
                    .and_then(|x| literal(src, x))
                    .and_then(|n| u32::try_from(n).ok())
                    .unwrap_or(0);
                let leaf = b.graph.loops.is_empty();
                let valid = (mode == 7 || n >= 2)
                    && !edited[id + 1]
                    && !b.ends()
                    && b.next.len() == s.init.len()
                    && b.anext.len() == s.ainit.len()
                    && !b.graph.nodes.iter().any(|op| match *op {
                        Pick(..) => true,
                        WVar(j) => j as usize > b.next.len(),
                        AVar(j) => j as usize >= b.anext.len(),
                        _ => false,
                    });
                let mut steps = String::new();
                let growth = weights[id]
                    .saturating_mul(n.saturating_sub(1) as usize)
                    .saturating_mul(6);
                if valid && mode == 7 && leaf && refs[id] == 1 && old.count.is_some()
                    && b.graph.nodes.len() <= *left
                    && !src.nodes.iter().any(|op| matches!(*op, WLoop(j, k) if j as usize == l && k != 0))
                {
                    if let Some((body, k)) = stride(&mut g, b, &mut s) {
                        *left -= b.graph.nodes.len();
                        n = k;
                        busy[id + 1] = true;
                        changed.push((id, body));
                    }
                } else if valid
                    && mode == 1
                    && (!selected || leaf && hot.contains(&id))
                    && n <= 8
                    && growth <= bytes
                    && weights[id] <= 128
                    && b.graph.nodes.len() * n as usize <= *left
                {
                    bytes -= growth;
                    let cost = b.graph.nodes.len() * n as usize;
                    *left -= cost;
                    for r in (1..=n).rev() {
                        let count = g.node(Num(U256::from(r)));
                        turn(&mut g, b, &mut s, count);
                        steps += &format!("STATE {} | {}\n", ids(&s.init), ids(&s.ainit));
                    }
                    s.count = None;
                    busy[id + 1] = true;
                } else if valid && leaf && refs[id] == 1 && matches!(mode, 2..=4) && hot.contains(&id) {
                    // Charge the entire invariant slice and four extra parameters
                    // even if hash-consing merges some of them in the caller.
                    let cost = if mode == 3 {
                        b.graph.nodes.len() + 4
                    } else {
                        b.graph.nodes.len() * (mode as usize - 1) + 2 * mode as usize + 3
                    };
                    let new = if mode == 3
                        && *left >= cost
                        && !src
                            .nodes
                            .iter()
                            .any(|x| matches!(*x,WLoop(j,_) if j as usize==l))
                    {
                        motion(&mut g, b, &mut s)
                    } else if mode != 3 && n % mode == 0 && cost <= (*left).min(384) {
                        s.count = Some(g.node(Num(U256::from(n / mode))));
                        Some(block(b, mode))
                    } else {
                        None
                    };
                    if let Some(body) = new {
                        *left -= cost;
                        busy[id + 1] = true;
                        changed.push((id, body));
                    }
                }
                sites[l] = Some((s, steps, n));
            }
            let (s, steps, n) = sites[l].as_ref()?;
            let x = if !steps.is_empty() {
                records += &format!("SITE {i} 1 {n}\n{steps}");
                let v = match op {
                    ALoop(_, j) => *s.ainit.get(j as usize)?,
                    WLoop(_, j) => *s.init.get(j as usize)?,
                    _ => unreachable!(),
                };
                // A projection has no failure of its own after a complete
                // expansion, even when the final state comes from a loop.
                match g.nodes[v as usize] {
                    ALoop(..) => {
                        let one = g.node(Num(U256::ONE));
                        g.node(AIte(one, v, v))
                    }
                    WLoop(..) => {
                        let one = g.node(Num(U256::ONE));
                        g.node(Ite(one, v, v))
                    }
                    _ => v,
                }
            } else {
                if changed.iter().any(|(j, _)| *j == id) {
                    records += &format!("SITE {i} {mode} {n}\n");
                }
                project(&mut g, s.clone(), op)
            };
            to.push(x);
        }
        if records.is_empty() {
            continue;
        }
        busy[u] = true;
        edited[u] = true;
        out += &format!("EDIT {u} {}\n{}{records}", ids(&to), g.to_text(&[]));
        for (id, body) in changed {
            out += &format!(
                "BODY {} {} | {}\n{}",
                id + 1,
                ids(&body.next),
                ids(&body.anext),
                body.graph.to_text(&[])
            );
            p.bodies[id] = body;
        }
        let f = |x: &mut u32| *x = to[*x as usize];
        if u == 0 {
            p.graph = g;
            p.outputs.iter_mut().for_each(f);
            for (_, x, c) in &mut p.ran {
                f(x);
                c.iter_mut().for_each(f);
            }
            for (x, _, args) in &mut p.requires {
                f(x);
                args.iter_mut().for_each(f);
            }
        } else {
            let b = &mut p.bodies[u - 1];
            b.graph = g;
            b.next
                .iter_mut()
                .chain(&mut b.anext)
                .chain(&mut b.stop)
                .for_each(f);
            for (_, x) in &mut b.ran {
                f(x);
            }
            for (x, _, args) in &mut b.requires {
                f(x);
                args.iter_mut().for_each(f);
            }
        }
    }
    (!out.is_empty()).then_some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::parse;

    const WORD: &str = "B\nWV 0\nWV 1\nwadd 0 1\nN 2\nU 8\nU 0\nWL 0 0 0 1\nO 2\nQ 0\n";

    #[test]
    fn stride_requires_a_private_base_and_matching_countdown() {
        let text = "B\nWV 0\nWV 1\nWV 2\nWV 3\nwsub 2 3\nU 64\nwmul 5 4\nwadd 1 6\nwadd 0 7\nN 8 1 2\nW 0\nW 32\nW 64\nWL 0 2 0 0 1 2\nO 3\n";
        let mut p = parse(text);
        assert!(products(&mut p, true).contains("STRIDE\nEDIT 0 "));
        let b = &p.bodies[0];
        assert_eq!(b.next.len(), 3);
        let WAdd(x, y) = b.graph.nodes[b.next[1] as usize] else { panic!("expected pointer increment") };
        assert_eq!(b.graph.nodes[x as usize], WVar(1));
        assert_eq!(literal(&b.graph, y), Some(U256::from(100)));
        for invalid in [
            text.replace("wadd 0 7", "wadd 1 7"),
            text.replace("WL 0 2", "WL 0 1"),
            text.replace("O 3", "WL 0 2 1 0 1 2\nO 3 4"),
        ] {
            assert!(strides(&mut parse(&invalid)).is_none());
        }
    }

    #[test]
    fn peeling_composes_with_tables_requirements_and_an_unrelated_loop() {
        let mut p=parse("B\nWV 0\nWV 1\nalit 0 c d\naget 2 1\nwadd 0 3\nN 4\nB\nWV 0\nN 0\nU 2\nU 0\nWL 0 0 0 1\nW 0\nWL 1 3 0 2\nO 2 4\nQ 3\n");
        let edit = expand(&mut p, 1, &[], 1000).unwrap();
        assert_eq!(edit.matches("STATE ").count(), 2);
        assert_eq!(p.graph.loops.len(), 1);
        assert_eq!(p.graph.loops[0].body, 1);
        rewrite_inner(
            &mut p,
            false,
            false,
            Algebra {
                reduce: true,
                ..Default::default()
            },
        );
        assert_eq!(literal(&p.graph, p.outputs[0]), Some(U256::from(25)));
        assert_eq!(p.graph.nodes[p.requires[0].0 as usize], Word(0));
    }

    #[test]
    fn full_expansion_is_local_even_for_a_shared_body() {
        let text = WORD.replace("O 2", "WL 0 0 0 0\nO 2 3");
        let mut p = parse(&text);
        assert!(expand(&mut p, 1, &[], 12).is_none());
        let witness = expand(&mut p, 1, &[], 4096).unwrap();
        assert_eq!(witness.matches("SITE ").count(), 2);
        assert!(p.graph.loops.is_empty());
        assert_ne!(p.outputs[0], p.outputs[1]);
    }

    #[test]
    fn bundle_expansion_always_requires_a_selected_body() {
        for mode in [1, 2, 4] {
            assert!(expand_selected(&mut parse(WORD), mode, &[1], 2048).is_none());
            assert!(expand_selected(&mut parse(WORD), mode, &[0], 2048).is_some());
        }
    }

    #[test]
    fn blocking_requires_a_hot_unique_site_and_an_exact_multiple() {
        for k in [2, 4] {
            let mut p = parse(WORD);
            assert!(expand(&mut p, k, &[], 4096).is_none());
            assert!(expand(&mut p, k, &[0], 0).is_none());
            let edit = expand(&mut p, k, &[0], 4096).unwrap();
            assert!(edit.contains("BODY 1"));
            assert_eq!(
                literal(&p.graph, p.graph.loops[0].count.unwrap()),
                Some(U256::from(8 / k))
            );
            assert!(expand(&mut parse(&WORD.replace("U 8", "U 7")), k, &[0], 4096).is_none());
            assert!(expand(
                &mut parse(&WORD.replace("O 2", "WL 0 0 0 0\nO 2 3")),
                k,
                &[0],
                4096
            )
            .is_none());
        }
        for k in [1, 2, 3, 4] {
            let mut p = parse(WORD);
            p.bodies[0].stop = Some(0);
            assert!(expand(&mut p, k, &[0], 4096).is_none());
            p.bodies[0].stop = None;
            p.bodies[0].requires.push((1, vec![], vec![]));
            assert!(expand(&mut p, k, &[0], 4096).is_none());
        }
    }

    #[test]
    fn invariant_rom_uses_only_passthrough_arguments() {
        let text="B\nWV 0\nAV 0\nWV 1\nalit b c\naget 3 0\nwadd 4 2\naset 1 2 5\nAN 6\nN 0\nU 8\nW 0\nU 0\nanew 0 2\nXL 0 0 a 0 1 | 3\naget 4 2\nO 5\n";
        let mut p = parse(text);
        expand(&mut p, 3, &[0], 1024).unwrap();
        let s = &p.graph.loops[0];
        assert_eq!(s.init.len(), 2);
        assert!(matches!(p.graph.nodes[s.init[1] as usize], AGet(..)));
        assert!(p.bodies[0].graph.nodes.contains(&WVar(2)));
        for k in [2, 4] {
            let mut grouped = parse(text);
            let witness = expand(&mut grouped, 30 + k, &[0], 1024).unwrap();
            let (first, second) = witness.split_once("\nTHEN\n").unwrap();
            assert!(first.contains(" 3 8\n"));
            assert!(second.contains(&format!(" {k} 8\n")));
            let site = &grouped.graph.loops[0];
            assert_eq!(literal(&grouped.graph, site.count.unwrap()), Some(U256::from(8 / k)));
            assert_eq!(site.init.len(), 2);
            // Motion alone fits. A failed composition must be atomic.
            let mut tight = parse(text);
            assert!(expand(&mut tight, 30 + k, &[0], 66).is_none());
            assert_eq!(tight.graph.loops[0].init.len(), 1);
            assert!(expand(&mut tight, 3, &[0], 66).is_some());
        }
        for change in [
            text.replace("N 0\nU 8", "N 5\nU 8"),
            text.replace("aget 3 0", "aget 3 2"),
        ] {
            assert!(expand(&mut parse(&change), 3, &[0], 1024).is_none());
        }
    }

    #[test]
    fn forwarding_requires_a_live_in_range_slot_and_no_unknown_alias() {
        use crate::arrays::{flatten_with, Options};
        let text="B\nWV 0\nAV 0\nU 3\naset 1 2 0\naget 3 2\nAN 3\nN 4\nU 8\nW 0\nU 0\nanew 0 2\nXL 0 0 w 0 1 | 3\nO 4\n";
        let opts = Options { specialize: false,
            satellites: false,
            forward: true,
            word_bounds: true,
            stride_bounds: true,
            hot: true,
            stops: true,
            simplify: true,
            split_reads: true,
        };
        for (idx, want) in [("U 3", true), ("U 8", false), ("WV 0", false)] {
            let p = parse(&text.replace("U 3", idx));
            let flat = flatten_with(&p.graph, &p.bodies, &[], opts).unwrap();
            assert_eq!(
                flat.bodies[0]
                    .graph
                    .nodes
                    .iter()
                    .any(|n| matches!(n, Forward(..))),
                want
            );
        }
        let mut g = parse(text).bodies.remove(0).graph;
        let unknown = g.node(ASet(3, 0, 2));
        assert_eq!(writer(&g, unknown, 2), None);
        assert_eq!(writer(&g, unknown, 0), Some(2));
    }
}
