//! Scalar call sites are keyed by interned argument lists. All projections
//! share one clone and one substitution certificate. Body numbers stay stable.
use super::expand::{copy, ids, map, spec};
use super::*;
use std::fmt::Write;
use crate::graph::Body;

pub type Site = (usize, usize); // top = 0, body = 1 + id, then LoopSpec index

pub fn backend_supported(p: &Parsed) -> bool {
    !p.graph.needs_regions(&p.bodies)
        && !crate::graph::has_payloads(&p.requires, &p.bodies)
        && p.ran.is_empty()
        && p.bodies.iter().all(|b| !b.ends() && b.anext.is_empty())
        && std::iter::once(&p.graph)
            .chain(p.bodies.iter().map(|b| &b.graph))
            .all(|g| {
                word_unit(g)
                    && g.loops
                        .iter()
                        .all(|l| l.count.is_none() && l.ainit.is_empty())
                    && !g.nodes.iter().any(|n| matches!(n, Pick(..)))
            })
}

/// Sites at the end of an output hash, from the last complete producer
/// backwards. A partial clone leaves the earlier calls landing in order.
pub fn hash_suffix(g: &FGraph, outputs: &[u32], bodies: &[Body]) -> Vec<usize> {
    let [out] = outputs else { return vec![] };
    let HashOf(parts) = g.nodes[*out as usize] else { return vec![] };
    let mut words = parts.words().into_iter().rev();
    let mut sites = Vec::new();
    while let Some(v) = words.next() {
        let WLoop(l, j) = g.nodes[v as usize] else { break };
        let call = &g.loops[l as usize];
        let body = &bodies[call.body as usize];
        if call.count.is_some() || body.next.len() < 2 || j as usize + 1 != body.next.len()
            || !body.graph.loops.is_empty() || sites.contains(&(l as usize))
            || (0..j).rev().any(|k| words.next().map(|x| g.nodes[x as usize]) != Some(WLoop(l, k)))
        {
            break;
        }
        sites.push(l as usize);
    }
    sites
}

fn prefix(g: &mut FGraph, w: u32, (off, len): (u8, u8)) -> Option<u32> {
    if u16::from(off) + u16::from(len) > 12 {
        return None;
    }
    let Or(tag, sh) = g.nodes[w as usize] else {
        return None;
    };
    let ShlBy(s, idx) = g.nodes[sh as usize] else {
        return None;
    };
    let Or(base, masked) = g.nodes[idx as usize] else {
        return None;
    };
    let And(_, mask) = g.nodes[masked as usize] else {
        return None;
    };
    let (t, s, b, m) = (
        literal(g, tag)?,
        shift(g, s)?,
        literal(g, base)?,
        literal(g, mask)?,
    );
    if !(160..=192).contains(&s) || t.trailing_zeros() < 224 || b.bit_len() > 32 || m.bit_len() > 32
    {
        return None;
    }
    let mark = g.node(Num((U256::ONE << 128) | b));
    let arg = g.node(Or(mark, masked));
    let k = g.node(Num((U256::ONE << s) + (t >> 128)));
    Some(g.node(WMul(arg, k)))
}

fn edit(p: &mut Parsed, selected: &[Site], tags: bool) -> Option<String> {
    let mut witness = String::new();
    for u in 0..=p.bodies.len() {
        let src = if u == 0 {
            &p.graph
        } else {
            &p.bodies[u - 1].graph
        };
        if tags && !src.nodes.iter().any(|op| matches!(op, HashOf(_))) {
            continue;
        }
        if !tags && !selected.iter().any(|&(unit, _)| unit == u) {
            continue;
        }
        let mut g = FGraph::over(src.modulus);
        let mut to = Vec::new();
        let mut sites = String::new();
        let mut clones = HashMap::new();
        for (i, &op) in src.nodes.iter().enumerate() {
            let id = match op {
                WLoop(l, j) if !tags && selected.contains(&(u, l as usize)) => {
                    let call = spec(&src.loops[l as usize], &to);
                    let b = &p.bodies[call.body as usize];
                    if !b.graph.loops.is_empty() {
                        return None;
                    }
                    if let std::collections::hash_map::Entry::Vacant(e) = clones.entry(l) {
                        let mut subst = Vec::new();
                        for &n in &b.graph.nodes {
                            let v = match n {
                                WVar(k) => *call.init.get(k as usize)?,
                                _ => copy(&mut g, &b.graph, n, &subst),
                            };
                            subst.push(v);
                        }
                        writeln!(sites, "SITE {i} 5 {i}\nSTATE {} |", ids(&subst)).unwrap();
                        e.insert((i, map(&b.next, &subst)));
                    } else {
                        writeln!(sites, "SITE {i} 5 {}", clones[&l].0).unwrap();
                    }
                    let result = *clones[&l].1.get(j as usize)?;
                    if matches!(g.nodes[result as usize], WLoop(..)) {
                        return None;
                    }
                    result
                }
                HashOf(parts) if tags => {
                    let mut words = map(&parts.words(), &to);
                    let mut changed = false;
                    for (w, cut) in words.iter_mut().zip(parts.cuts()) {
                        if let Some(x) = prefix(&mut g, *w, cut) {
                            *w = x;
                            changed = true;
                        }
                    }
                    if changed {
                        writeln!(sites, "SITE {i} 6 0").unwrap();
                    }
                    g.node(HashOf(parts.of(&words)))
                }
                _ => copy(&mut g, src, op, &to),
            };
            to.push(id);
        }
        if sites.is_empty() {
            continue;
        }
        writeln!(witness, "EDIT {u} {}", ids(&to)).unwrap();
        witness += &g.to_text(&[]);
        witness += &sites;
        if u == 0 {
            p.graph = g;
            p.outputs = map(&p.outputs, &to);
            for (i, _, xs) in &mut p.requires {
                *i = to[*i as usize];
                *xs = map(xs, &to);
            }
        } else {
            let b = &mut p.bodies[u - 1];
            b.graph = g;
            b.next = map(&b.next, &to);
        }
    }
    Some(witness)
}

/// Produce input for the ordinary layout worker and the EDIT witness
/// connecting that input back to the unmodified export.
pub fn inline_calls(src: &Parsed, selected: &[Site], tags: bool) -> Option<(String, String)> {
    inline_layout(src, selected, tags).map(|(text, proof, _)| (text, proof))
}

/// A substituted scalar expression can become constant. Preserve the
/// exact copy in EDIT, then ask the layout worker for a checked MAP.
pub fn inline_layout(src: &Parsed, selected: &[Site], tags: bool) -> Option<(String, String, bool)> {
    if !backend_supported(src) {
        return None;
    }
    let mut p = src.clone();
    let mut witness = edit(&mut p, selected, false)?;
    if tags {
        let more = edit(&mut p, &[], true)?;
        if !more.is_empty() && !witness.is_empty() {
            witness += "THEN\n";
        }
        witness += &more;
    }
    if witness.is_empty() {
        return None;
    }
    let mut graph = String::new();
    for b in &p.bodies {
        graph += "B\n";
        let text = b.graph.to_text(&[]);
        graph += text.strip_suffix("O \n")?;
        writeln!(graph, "N {}", ids(&b.next)).unwrap();
    }
    graph += &p.graph.to_text(&p.outputs);
    for (i, data, args) in &p.requires {
        write!(graph, "Q {i}:").unwrap();
        for byte in data {
            write!(graph, "{byte:02x}").unwrap();
        }
        for x in args {
            write!(graph, ":{x}").unwrap();
        }
        graph.push('\n');
    }
    let specialize = selected.iter().any(|&(unit, _)| {
        let g = if unit == 0 { &p.graph } else if let Some(b) = p.bodies.get(unit - 1) { &b.graph } else { return false };
        foldable(g) || !shared_complements(g, None).is_empty()
    });
    Some((graph, witness, specialize))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::parse;

    #[test]
    fn one_site_shares_a_clone_across_two_results() {
        let src = parse("B\nWV 0\nU 1\nwadd 0 1\nwmul 2 2\nN 2 3\nW 4\nW 36\nwcall 0 0 0\nwcall 0 1 0\nwcall 0 0 1\nO 2 3 4\nQ 2\n");
        let (text, proof) = inline_calls(&src, &[(0, 0)], true).unwrap();
        assert_eq!(proof.matches("STATE ").count(), 1);
        assert_eq!(proof.matches("SITE ").count(), 2);
        let dst = parse(&text);
        assert_eq!(dst.graph.loops.len(), 1);
        assert_eq!(dst.graph.loops[0].init, vec![1]);
        assert_eq!(dst.requires[0].0, dst.outputs[0]);
        assert_eq!(
            dst.graph.nodes[dst.outputs[1] as usize],
            WMul(dst.outputs[0], dst.outputs[0])
        );
        assert_eq!(src.graph.loops.len(), 2);
    }

    #[test]
    fn constant_argument_exposes_prefix_and_arithmetic() {
        let src = parse(&format!("B\nWV 0\nWV 1\nU 3ff\nD 1 2\nor 0 3\nU a0\nshlby 5 4\nU 1{}\nor 7 6\nhash 8:0:12\nU 4\nwmul 0 10\nN 9 11\nU 400\nW 4\nwcall 0 0 0 1\nwcall 0 1 0 1\nO 2 3\n", "0".repeat(56)));
        let (text, proof, specialize) = inline_layout(&src, &[(0,0)], true).unwrap();
        assert!(proof.contains("\nTHEN\n") && proof.contains(" 6 0"));
        assert!(specialize);
        let mut p = parse(&text);
        assert!(factor(&mut p).starts_with("MAP "));
        assert_eq!(literal(&p.graph, p.outputs[1]), Some(U256::from(4096)));
    }

    #[test]
    fn prefix_uses_only_discarded_bytes() {
        let input = |cut, shift, tag: u32| {
            format!("W 4\nU 3ff\nD 0 1\nU 400\nor 3 2\nU {shift:x}\nshlby 5 4\nU {tag:x}{}\nor 7 6\nhash 8:1:{cut}\nO 9\n","0".repeat(56))
        };
        for (cut, shift, ok) in [
            (11, 160, true),
            (11, 192, true),
            (12, 192, false),
            (11, 159, false),
            (11, 193, false),
        ] {
            let result = inline_calls(&parse(&input(cut, shift, 1)), &[], true);
            assert_eq!(result.is_some(), ok);
            if let Some((text, proof)) = result {
                assert!(text.contains("wmul "));
                assert!(proof.contains(" 6 0"));
            }
        }
    }
}
