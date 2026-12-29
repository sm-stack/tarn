//! Structural and semantic checks at compiler boundaries. Both IRs are in
//! dependency order, so a backward-edge check also proves acyclicity.
use crate::graph::{Requirement, Body, FGraph, FNode, Parsed, Parts};
use crate::lower::{LOp, Lowered, Numbering, Numbers};
use crate::site::Site;
use crate::words::Places;
use std::collections::HashMap;

pub(crate) mod heap;

type Check = Result<(), String>;

pub fn enabled() -> bool {
    cfg!(any(test, debug_assertions)) || std::env::var_os("TARN_VERIFY_IR").is_some() || strict_candidates()
}

pub fn strict_candidates() -> bool {
    std::env::var_os("TARN_STRICT_CANDIDATES").as_deref() == Some("1".as_ref())
}

/// How the panic of `hold` begins. `tarn build` ends at one in any mode.
pub const BROKEN: &str = "invalid layout, a bug of the compiler: ";

/// Ends with a check that only a bug of a pass fails. No trial may go on
/// after it: another layout would hide the bug.
pub fn hold(rule: &str, check: Check) {
    let check = if faulted(rule) { Err("TARN_FAULT asks for it".into()) } else { check };
    if let Err(why) = check {
        panic!("{BROKEN}{rule}: {why}");
    }
}

/// `TARN_FAULT="<rule> <flag>"` fails the check in the trials that have the
/// flag, to test that the build ends. The rule "killed" kills the trial. It
/// can only take a layout away.
pub fn faulted(rule: &str) -> bool {
    let Ok(fault) = std::env::var("TARN_FAULT") else { return false };
    fault.split_once(' ').is_some_and(|(r, flag)| r == rule && std::env::args().any(|a| a == flag))
}

/// A proposed layout may be impossible for this stack or ABI. Once
/// placed, a violated IR invariant is a compiler error in strict mode.
pub(crate) fn candidate(check: Check) -> Check {
    if strict_candidates() {
        hold("layout", check.clone());
    }
    check
}

fn index(id: u32, size: usize, role: &str) -> Check {
    if id as usize >= size {
        return Err(format!("invalid {role} {id}, expected index below {size}"));
    }
    Ok(())
}

fn parts(p: Parts) -> Check {
    if p.cuts()
        .iter()
        .any(|&(a, n)| u16::from(a) + u16::from(n) > 32)
    {
        return Err("hash slice exceeds one word".into());
    }
    Ok(())
}

fn is_array(node: FNode) -> bool {
    use FNode::*;
    matches!(
        node,
        ANew(..) | ASet(..) | AIte(..) | AVar(_) | ALit(_) | ALoop(..) | ACopy(..)
    )
}

fn operand(g: &FGraph, id: u32, limit: usize, array: bool) -> Check {
    index(id, limit, "node (forward edge or cycle)")?;
    if is_array(g.nodes[id as usize]) != array {
        return Err(format!(
            "wrong operand kind at node {id}, expected {}",
            if array { "array" } else { "scalar" }
        ));
    }
    Ok(())
}

fn barrier(g: &FGraph, count: usize, at: usize, id: u32) -> Check {
    if at > count
        || !matches!(
            g.nodes.get(id as usize),
            Some(FNode::Loop(..) | FNode::WLoop(..) | FNode::ALoop(..))
        )
    {
        return Err(format!("invalid required loop {id} at check {at}"));
    }
    Ok(())
}

pub fn parsed(p: &Parsed) -> Check {
    graph(&p.graph, &p.outputs, &p.bodies, &p.requires)?;
    for &(at, id, guard) in &p.ran {
        barrier(&p.graph, p.requires.len(), at, id)?;
        if let Some(x) = guard {
            operand(&p.graph, x, p.graph.nodes.len(), false)?;
        }
    }
    Ok(())
}

pub fn graph(
    root: &FGraph,
    outputs: &[u32],
    bodies: &[Body],
    requires: &[Requirement],
) -> Check {
    use FNode::*;
    let units = || bodies.iter().map(|b| &b.graph).chain([root]).enumerate();
    let place = |unit: usize, node| Site { node, ..Site::unit(if unit == bodies.len() { 0 } else { unit + 1 }) };
    // A function may ignore arguments. Infer arity from its call sites.
    let mut arities = vec![None; bodies.len()];
    for (unit, g) in units() {
        if g.modulus.is_zero() || g.modulus != root.modulus {
            return Err(place(unit, None).mark("invalid modulus"));
        }
        for spec in &g.loops {
            index(spec.body, unit, "body target (forward call or recursion)")?;
            let body = &bodies[spec.body as usize];
            let sig = (spec.init.len(), spec.ainit.len(), spec.count.is_some());
            if sig.2 && (sig.0 != body.next.len() || sig.1 != body.anext.len())
                || arities[spec.body as usize]
                    .replace(sig)
                    .is_some_and(|other| other != sig)
            {
                return Err(place(spec.body as usize, None).mark("inconsistent loop/frame arity"));
            }
            for &x in spec.init.iter().chain(&spec.count) {
                operand(g, x, g.nodes.len(), false)?;
            }
            for &x in &spec.ainit {
                operand(g, x, g.nodes.len(), true)?;
            }
        }
    }
    for (unit, g) in units() {
        let n = g.nodes.len();
        let args = if unit == bodies.len() {
            Some((0, 0, false))
        } else {
            arities[unit]
        };
        let mut seen = vec![false; g.loops.len()];
        for (i, &node) in g.nodes.iter().enumerate() {
            let mut check = || -> Check {
                match node {
                    Hash(k, _) if k > 4 => return Err("hash arity exceeds four".into()),
                    HashOf(p) | Pre(_, _, _, p, _) => parts(p)?,
                    ALit(t) | Rom(t, ..) | Pick(t, ..) | Effect(crate::graph::Effect::Data(t), ..) => index(t, g.tables.len(), "table")?,
                    HashArr(_, _, _, w) if !(1..=32).contains(&w) => {
                        return Err("invalid hash width".into())
                    }
                    PackLow(_, _, _, w) if !(1..=32).contains(&w) => {
                        return Err("invalid packed width".into())
                    }
                    Var(j) | WVar(j) | AVar(j) => {
                        if let Some((words, arrays, counted)) = args {
                            let limit = match node {
                                AVar(_) => arrays,
                                WVar(_) => words + usize::from(counted),
                                _ => words,
                            };
                            index(j, limit, "frame parameter")?;
                        }
                    }
                    Loop(l, j) | WLoop(l, j) | ALoop(l, j) => {
                        index(l, g.loops.len(), "loop")?;
                        let spec = &g.loops[l as usize];
                        let body = &bodies[spec.body as usize];
                        index(
                            j,
                            if is_array(node) {
                                body.anext.len()
                            } else {
                                body.next.len()
                            },
                            "result",
                        )?;
                        if !std::mem::replace(&mut seen[l as usize], true) {
                            for &x in spec.init.iter().chain(&spec.ainit).chain(&spec.count) {
                                index(x, i, "loop input (forward edge or cycle)")?;
                            }
                        }
                    }
                    _ => (),
                }
                for (k, x) in node.reads().into_iter().enumerate() {
                    let array = matches!(
                        (node, k),
                        (ASet(..) | AGet(..) | ALen(..) | ACopy(..) | HashArr(..), 0)
                            | (Pre(_, _, crate::graph::CallInput::Memory | crate::graph::CallInput::BytePrefix, _, None), 0)
                            | (AIte(..), 1 | 2)
                    );
                    operand(g, x, i, array)?;
                }
                Ok(())
            };
            check().map_err(|e| place(unit, Some(i)).mark(e))?;
        }
        let (out, asks) = if let Some(b) = bodies.get(unit) {
            for &x in &b.anext {
                operand(g, x, n, true)?;
            }
            if let Some(x) = b.stop {
                operand(g, x, n, false)?;
            }
            for &(at, id) in &b.ran {
                barrier(g, b.requires.len(), at, id)?;
            }
            (b.next.as_slice(), b.requires.as_slice())
        } else {
            (outputs, requires)
        };
        for &x in out.iter().chain(asks.iter().flat_map(|a| std::iter::once(&a.0).chain(&a.2))) {
            operand(g, x, n, false)?;
        }
        for (&x, tests) in &g.held {
            index(x, n, "held operation")?;
            for &(t, _) in tests {
                index(t, n, "region guard")?;
            }
        }
    }
    Ok(())
}

/// Laid out, an array is an address. An array node that is left would be lowered
/// as a word of its own.
// JoinLen's owner is in the unflattened graph, unlike its three operands.
pub(crate) fn regions(source: &FGraph, flat: &FGraph) -> Check {
    if let Some(l) = flat.loops.iter().position(|l| !l.ainit.is_empty()) {
        return Err(format!("loop {l}: takes an array after the arrays were laid out"));
    }
    for (i, node) in flat.nodes.iter().enumerate() {
        if is_array(*node) || matches!(node, FNode::AGet(..) | FNode::ALen(_)) {
            return Err(format!("node {i}: {node:?} after the arrays were laid out"));
        }
        if let FNode::JoinLen(_, _, _, owner) = *node {
            if !matches!(source.nodes.get(owner as usize), Some(FNode::AIte(..))) {
                return Err(format!("node {i}: invalid array join region {owner}"));
            }
        }
    }
    Ok(())
}

/// A kernel of words alone has nothing to reduce. A reduction there means
/// that a pass took a word for a residue, which is wrong above the modulus.
pub(crate) fn unreduced(g: &FGraph, bodies: &[Body], low: &Lowered) -> Check {
    use FNode::*;
    let residues = |g: &FGraph| {
        g.nodes.iter().any(|n| {
            matches!(
                n,
                Input(_) | Const(_) | Add(..) | Mul(..) | Neg(_) | OfWord(_) | Pick(..) | Var(_) | Loop(..)
            )
        })
    };
    fn reduced(low: &Lowered) -> Option<LOp> {
        let own = low.ops.iter().find(|op| {
            matches!(op, LOp::Mod(_) | LOp::AddMod(..) | LOp::MulMod(..) | LOp::Neg(_))
        });
        own.copied().or_else(|| low.loops.iter().find_map(|l| reduced(&l.body)))
    }
    if residues(g) || bodies.iter().any(|b| residues(&b.graph)) {
        return Ok(());
    }
    match reduced(low) {
        Some(op) => Err(format!("{op:?} reduces a word of a kernel that has no residue")),
        None => Ok(()),
    }
}

pub fn lowered(low: &Lowered) -> Check {
    fn unit(
        g: &Lowered,
        args: usize,
        counted: bool,
        frames: &mut HashMap<u32, (usize, usize)>,
    ) -> Check {
        use LOp::*;
        let n = g.ops.len();
        if g.modulus.is_zero()
            || [g.word.len(), g.origin.len(), g.bound.len()]
                .iter()
                .any(|&k| k != n)
        {
            return Err("invalid lowered modulus or metadata length".into());
        }
        let mut seen = vec![false; g.loops.len()];
        for (i, &op) in g.ops.iter().enumerate() {
            if g.origin[i] != u32::MAX {
                index(g.origin[i], g.source_len(), "operation origin")?;
            }
            match op {
                Hash(k, _) if k > 4 => return Err(format!("op {i}: invalid hash arity")),
                HashPair(p, j, _) if j as usize + 1 >= p.words().len() => {
                    return Err(format!("op {i}: invalid hash pair"))
                }
                HashOf(p) | HashPair(p, ..) | Pre(_, _, _, p, _) => parts(p)?,
                Pick(t, _) | Rom(t, ..) | Effect(crate::graph::Effect::Data(t), ..) => index(t, g.tables.len(), "lowered table")?,
                Var(j) => index(j, args, "lowered parameter")?,
                Turns if !counted => return Err(format!("op {i}: counter outside loop")),
                PackLow(_, _, _, w) if !(1..=32).contains(&w) => {
                    return Err(format!("op {i}: invalid packed width"))
                }
                LoopOut(l, j) => {
                    index(l, g.loops.len(), "lowered loop")?;
                    let lp = &g.loops[l as usize];
                    index(j, lp.body.outputs.len(), "lowered result")?;
                    if !std::mem::replace(&mut seen[l as usize], true) {
                        for &x in lp.init.iter().chain(&lp.count) {
                            index(x, i, "lowered loop input")?;
                        }
                    }
                }
                _ => (),
            }
            for (x, _) in op.reads(g.word[i]) {
                index(x, i, "operand (forward edge or cycle)")
                    .map_err(|e| format!("op {i}: {e}"))?;
            }
        }
        for &x in g
            .outputs
            .iter()
            .chain(&g.stop_at)
            .chain(g.requires.iter().flat_map(|a| std::iter::once(&a.0).chain(&a.2)))
        {
            index(x, n, "lowered root")?;
        }
        for (&x, tests) in &g.held {
            index(x, n, "held operation")?;
            for &(t, _) in tests {
                index(t, n, "lowered region guard")?;
            }
        }
        for &(at, l) in &g.ran {
            index(l, g.loops.len(), "required loop")?;
            if at > g.requires.len() {
                return Err("required loop past final check".into());
            }
        }
        for (l, lp) in g.loops.iter().enumerate() {
            let a = lp.init.len();
            let b = lp.body.outputs.len();
            // A discarded projection may still await the failure check in words().
            for &input in lp.init.iter().chain(&lp.count) {
                // Dead inputs of an unobserved loop have no dense ID.
                if seen[l] || input != u32::MAX {
                    index(input, n, "loop input")?;
                }
            }
            if lp.body.modulus != g.modulus
                || lp.head.len() != a
                || lp.words.len() != a
                || lp.omitted.iter().any(|&slot| slot >= a)
                || if lp.count.is_some() {
                    a != b || !lp.exact.is_empty()
                } else {
                    lp.exact.len() != b
                        || frames
                            .insert(lp.number, (a, b))
                            .is_some_and(|old| old != (a, b))
                }
            {
                return Err(format!("invalid loop/frame {l} metadata or arity"));
            }
            unit(&lp.body, a, lp.count.is_some(), frames).map_err(|e| format!("frame {l}: {e}"))?;
        }
        Ok(())
    }
    unit(low, 0, false, &mut HashMap::new())
}

/// A read or a store that is laid with no test of its index may run only where
/// other tests show the index (`FGraph::held`). The layout holds it to the tests
/// that are lowered beside it, so none may be lost on the way there.
pub(crate) fn held(g: &FGraph, bodies: &[Body], low: &Lowered) -> Check {
    for (&node, tests) in &g.held {
        let Some(id) = low.at(node) else { continue };
        let kept = low.held.get(&id).ok_or_else(|| format!("op {id}: the access of node {node} has lost its tests"))?;
        for &(test, nonzero) in tests {
            if !low.at(test).is_some_and(|t| kept.contains(&(t, nonzero))) {
                return Err(format!("op {id}: the access of node {node} has lost its test {test}"));
            }
        }
    }
    for l in &low.loops {
        if let Some(body) = bodies.get(l.number as usize) { held(&body.graph, bodies, &l.body)?; }
    }
    Ok(())
}

/// A physical call is guarded by the union of its live projections.
/// Require a projection at its execution site. In particular, projections
/// of separate choices on the same test must first be grouped. Checking
/// every pinned node (including branch owners) also preserves ancestors.
pub(crate) fn guarded(low: &Lowered, live: &[bool], origin: &[usize], placed: &[usize]) -> Check {
    let mut sites = HashMap::new();
    for (i, op) in low.ops.iter().enumerate() {
        let home = placed[i];
        if let Some(key) = op.invocation() {
            let (site, witnessed, _) = sites.entry(key).or_insert((home, false, i));
            if *site != home {
                return Err(format!("projection {i} in region {home} separated from invocation in {site}"));
            }
            *witnessed |= live[i] && origin[i] == home;
        } else if live[i] && !op.traits().speculatable && home != origin[i] {
            return Err(format!("operation {i} would escape guard {} into region {home}", origin[i]));
        }
    }
    if let Some(&(home, _, i)) = sites.values().filter(|v| !v.1).min_by_key(|v| v.2) {
        return Err(format!("invocation at {i} would escape all live projection guards into region {home}"));
    }
    Ok(())
}

/// Only simultaneously live windows belong in this list.
pub(crate) fn memory_map(outputs: usize, regions: &[(&str, std::ops::Range<usize>)]) -> Check {
    for (i, (name, a)) in regions.iter().enumerate() {
        if a.start > a.end || a.start % 32 != 0 || a.end % 32 != 0 {
            return Err(format!("invalid memory region {name} {a:?}"));
        }
        // Terminal outputs may overwrite hash/ROM scratch, but writing
        // them must never destroy a value still waiting to be returned.
        if !matches!(*name, "zero" | "hash" | "ROM") && !a.is_empty() && a.start < outputs
        {
            return Err(format!("memory overlap: outputs and {name} {a:?}"));
        }
        if a.is_empty() {
            continue;
        }
        for (other, b) in &regions[..i] {
            if !b.is_empty() && a.start < b.end && b.start < a.end {
                return Err(format!("memory overlap: {other} {b:?} and {name} {a:?}"));
            }
        }
    }
    Ok(())
}

/// GenBundle's scalar stub proof fixes its base. Fail closed if any
/// live caller byte can reach the request or result buffer.
pub fn split_scratch(caller_end: usize, base: usize) -> Check {
    if caller_end > base || !base.is_multiple_of(32) {
        return Err(format!("split scratch at {base} overlaps caller memory ending at {caller_end}"));
    }
    Ok(())
}

pub fn placement(g: &Lowered, p: &Places) -> Check {
    placed(g, p, &Numbering::default().of(g))
}

fn placed(g: &Lowered, p: &Places, numbers: &Numbers) -> Check {
    if p.number != numbers.of {
        return Err("invalid placement frame target".into());
    }
    if p.node.len() != g.ops.len()
        || p.inner.len() != g.loops.len()
        || p.number.len() != g.loops.len()
    {
        return Err("placement map arity mismatch".into());
    }
    for &x in p.offsets.keys().chain(p.entries.keys()).chain(&p.guard) {
        index(x, g.ops.len(), "placement region")?;
    }
    if p.offsets
        .keys()
        .any(|&x| !matches!(g.ops[x as usize], LOp::ShlBy(..)))
        || p.entries.values().any(|d| d % 32 != 0)
    {
        return Err("invalid array region displacement or shift".into());
    }
    for ((lp, inner), expected) in g.loops.iter().zip(&p.inner).zip(&numbers.inner) {
        placed(&lp.body, inner, expected)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn malformed_pass_results() {
        let mut p = crate::graph::parse("B\nWV 0\nN 0\nW 0\nWL 0 0 0 0\nO 1\n");
        parsed(&p).unwrap();
        let mut low = crate::lower::lower_structured(&p.graph, &p.outputs, &p.bodies, &[]);
        lowered(&low).unwrap();
        low.origin[0] = 999;
        assert!(lowered(&low).unwrap_err().contains("origin"));
        low.origin[0] = 0;
        low.loops[0].init[0] = 1;
        assert!(lowered(&low).unwrap_err().contains("loop input"));
        low.loops[0].init[0] = 0;
        low.ops[1] = LOp::LoopOut(0, 1);
        assert!(lowered(&low).unwrap_err().contains("result"));
        low.ops[1] = LOp::WAdd(0, 1);
        assert!(lowered(&low).unwrap_err().contains("cycle"));
        p.graph.loops[0].body = 2;
        assert!(parsed(&p).unwrap_err().contains("target"));
        p.graph.loops[0].body = 0;
        p.bodies[0].next.clear();
        assert!(parsed(&p).unwrap_err().contains("arity"));
    }
    /// A read held to the test that its index is below the length.
    fn guarded_read() -> (Parsed, crate::arrays::Flat, Lowered) {
        let p = crate::graph::parse("W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\nS 5 0\naget 4 5\nW 40\nE 7 8\nD 6 9\nT 10 8 3\nO 11\nQ 2\n");
        let flat = crate::arrays::flatten(&p.graph, &p.bodies, &p.requires).unwrap();
        let choices = crate::lower::Choices { jumps: true, regions: true };
        let low = crate::lower::lower_structured_with(&flat.graph, &[flat.to[11]], &flat.bodies, &[(flat.to[2], vec![], vec![])], choices);
        (p, flat, low)
    }

    #[test]
    fn no_array_is_left_once_they_are_laid_out() {
        let (p, flat, _) = guarded_read();
        regions(&p.graph, &flat.graph).unwrap();
        for node in [FNode::ANew(0, 0), FNode::ALen(0), FNode::AGet(0, 0)] {
            let mut g = flat.graph.clone();
            g.nodes.push(node);
            assert!(regions(&p.graph, &g).unwrap_err().contains("after the arrays were laid out"), "{node:?}");
        }
        let mut g = flat.graph.clone();
        g.loops.push(crate::graph::LoopSpec { body: 0, count: None, init: vec![], ainit: vec![0] });
        assert!(regions(&p.graph, &g).unwrap_err().contains("takes an array"));
    }

    #[test]
    fn a_held_access_keeps_each_of_its_tests() {
        let (_, flat, low) = guarded_read();
        held(&flat.graph, &flat.bodies, &low).unwrap();
        assert_eq!(low.held.len(), 1);
        let after = |change: fn(&mut Vec<(u32, bool)>)| {
            let mut low = low.clone();
            low.held.values_mut().for_each(change);
            held(&flat.graph, &flat.bodies, &low).unwrap_err()
        };
        assert!(after(|tests| tests.clear()).contains("lost its test"));
        assert!(after(|tests| tests[0].1 = false).contains("lost its test"));
        let mut bare = low.clone();
        bare.held.clear();
        assert!(held(&flat.graph, &flat.bodies, &bare).unwrap_err().contains("lost its tests"));
    }

    #[test]
    fn a_reduction_with_no_residue_is_refused() {
        for (text, clean) in [("W 0\nW 32\nwadd 0 1\nO 2\n", true), ("I 0\nI 32\nA 0 1\nO 2\n", false)] {
            let p = crate::graph::parse(text);
            let mut low = crate::lower::lower_structured(&p.graph, &p.outputs, &p.bodies, &[]);
            unreduced(&p.graph, &p.bodies, &low).unwrap();
            low.ops.push(LOp::Mod(0));
            assert_eq!(unreduced(&p.graph, &p.bodies, &low).is_err(), clean);
        }
    }
    #[test]
    fn array_and_edges() {
        let mut p = crate::graph::parse("U 1\nanew 0 0\naget 1 0\nO 2\n");
        parsed(&p).unwrap();
        let mut flat = FGraph::over(p.graph.modulus);
        flat.nodes.push(FNode::JoinLen(0, 0, 0, 99));
        assert!(regions(&p.graph, &flat).unwrap_err().contains("region"));
        for (node, why) in [
            (FNode::AGet(0, 0), "array"),
            (FNode::ALit(7), "table"),
            (FNode::WAdd(0, 2), "cycle"),
            (FNode::Hash(9, [0; 4]), "arity"),
        ] {
            p.graph.nodes[2] = node;
            assert!(parsed(&p).unwrap_err().contains(why));
        }
    }
}
