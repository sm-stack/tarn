use super::certificate::cert_text;
use super::{base, Bound, Ctx, Qty, Side};
use crate::graph::{Body, FGraph, FNode, LoopSpec};

/// A body's own quantities: the node of each word it starts from, of the
/// turns left, and of each array.
pub(super) struct Params {
    pub(super) words: Vec<Option<u32>>,
    pub(super) ctr: Option<u32>,
    pub(super) arrays: Vec<Option<u32>>,
}

pub(super) fn params(body: &Body, words: usize, arrays: usize, turns: bool) -> Params {
    let at = |node: FNode| {
        body.graph
            .nodes
            .iter()
            .position(|n| *n == node)
            .map(|p| p as u32)
    };
    Params {
        words: (0..words as u32).map(|j| at(FNode::WVar(j))).collect(),
        ctr: if turns {
            at(FNode::WVar(words as u32))
        } else {
            None
        },
        arrays: (0..arrays as u32).map(|k| at(FNode::AVar(k))).collect(),
    }
}

/// A sum read through `to`, quantity by quantity.
fn side_through(s: &Side, to: &impl Fn(Qty) -> Option<Qty>) -> Option<Side> {
    Some(Side {
        ts: s
            .ts
            .iter()
            .map(|&(q, a)| to(q).map(|q| (q, a)))
            .collect::<Option<Vec<_>>>()?,
        k: s.k,
    })
}

pub(super) fn through(b: &Bound, to: &impl Fn(Qty) -> Option<Qty>) -> Option<(Side, Side)> {
    match b {
        Bound::Le(l, r) => Some((side_through(l, to)?, side_through(r, to)?)),
        Bound::Sign(..) => None,
    }
}

/// The shapes a body's bounds are guessed from.
pub(super) fn shapes(p: &Params, more: bool) -> Vec<Bound> {
    let mut out = Vec::new();
    let words: Vec<Qty> = p
        .words
        .iter()
        .flatten()
        .chain(&p.ctr)
        .map(|&x| Qty::Node(x))
        .collect();
    for (k, a) in p.arrays.iter().enumerate() {
        let Some(a) = *a else { continue };
        out.push(Bound::Le(
            Side::one(Qty::Ghost(k as u32)),
            Side::one(Qty::Len(a)),
        ));
        if more {
            out.push(Bound::Le(
                Side::one(Qty::Len(a)),
                Side::one(Qty::Ghost(k as u32)),
            ));
        }
        for &v in &words {
            for (c, k0) in [(1, 0), (1, 1), (2, 0)] {
                out.push(Bound::Le(Side::of(&[(v, c)], k0), Side::one(Qty::Len(a))));
            }
        }
    }
    for &v in &words {
        out.push(Bound::Le(Side::one(v), Side::num(1 << 32)));
        for &w in &words {
            if v != w {
                out.push(Bound::Le(Side::one(v), Side::one(w)));
                out.push(Bound::Le(Side::of(&[(v, 1)], 1), Side::one(w)));
            }
        }
    }
    // A word that goes up by at most one a turn, with the turns left.
    if let Some(turns) = p.ctr.filter(|_| more) {
        for a in p.arrays.iter().flatten() {
            for v in p.words.iter().flatten() {
                out.push(Bound::Le(
                    Side::of(&[(Qty::Node(*v), 1), (Qty::Node(turns), 1)], 0),
                    Side::one(Qty::Len(*a)),
                ));
            }
        }
    }
    out
}

/// The node of a body that says whether its turn stops, and how: the
/// test of a stop that is a choice of two numbers, or the stop itself.
pub(super) fn stop_test(g: &FGraph, stop: u32) -> (u32, bool) {
    let zero = |x: u32| matches!(g.nodes[x as usize], FNode::Num(k) if k.is_zero());
    let number = |x: u32| matches!(g.nodes[x as usize], FNode::Num(_));
    match g.nodes[stop as usize] {
        FNode::Ite(t, x, y) if number(x) && number(y) && !zero(x) && zero(y) => (t, true),
        FNode::Ite(t, x, y) if number(x) && number(y) && zero(x) && !zero(y) => (t, false),
        _ => (stop, true),
    }
}

/// An extra invariant when the first way out is the failure of x < y:
/// y <= x + r. No node names r. At r = 0 this rules out x < y. To keep
/// it when r decreases, show y' + x + 1 <= y + x' on every continuing
/// path, with exactly the tests available to that path's round proof.
/// A literal zero for x also covers a decreasing index.
pub(super) fn progress(
    spec: &LoopSpec,
    body: &Body,
    entry: &Ctx,
    end: &Ctx,
    split: Option<u32>,
) -> Option<(u32, Vec<String>)> {
    let count = spec.count?;
    let g = &body.graph;
    if g.nodes.iter().any(|n| {
        matches!(n, FNode::Pick(..))
            || matches!(n, FNode::Var(j) | FNode::WVar(j) if *j as usize >= spec.init.len())
    }) {
        return None;
    }
    let (test, nz) = stop_test(g, body.stop?);
    let first = match g.nodes[test as usize] {
        FNode::Or(first, _) if nz => first,
        _ => test,
    };
    let (lt, flip) = base(g, first);
    let (x, y) = match g.nodes[lt as usize] {
        FNode::Lt(x, y) if flip == nz => (x, y),
        // Stopping at equality is sufficient only if the head cannot
        // overshoot. The first-exit proof also needs the original NOT.
        FNode::Eq(x, y)
            if nz
                && !flip
                && first == test
                && g.nodes.contains(&FNode::IsZero(lt))
                && end.from.iter().zip(&end.known).any(|(from, c)| {
                    from.is_none()
                        && *c == Bound::Le(Side::one(Qty::Node(x)), Side::one(Qty::Node(y)))
                }) =>
        {
            (x, y)
        }
        _ => return None,
    };
    let FNode::WVar(j) = g.nodes[y as usize] else {
        return None;
    };
    let mut start = Side::one(Qty::Node(count));
    let mut lhs = Side::of(&[(Qty::Node(body.next[j as usize]), 1)], 1);
    let mut rhs = Side::one(Qty::Node(y));
    match g.nodes[x as usize] {
        FNode::WVar(i) => {
            start.ts.push((Qty::Node(spec.init[i as usize]), 1));
            lhs.ts.push((Qty::Node(x), 1));
            rhs.ts.push((Qty::Node(body.next[i as usize]), 1));
        }
        FNode::Num(k) if k.is_zero() => {}
        _ => return None,
    }
    let enter = entry.prove(&Side::one(Qty::Node(spec.init[j as usize])), &start)?;
    let b = spec.body;
    let mut lines = vec![format!(
        "BZ {b} {lt} ; {}",
        cert_text(&entry.cert(&[enter]))
    )];
    let mut go = end.clone();
    go.assume(test, !nz);
    go.refresh();
    let prove = |at: &Ctx, side: &str| {
        // If other arrays bound the same word, the search can exhaust
        // its budget before trying the increment. Retry without hypotheses
        // as summands. Derived facts still carry all their dependencies.
        let used = at
            .prove(&lhs, &rhs)
            .or_else(|| at.prove_using(&lhs, &rhs, false))?;
        Some(format!("BP {b}{side} ; {}", cert_text(&at.cert(&[used]))))
    };
    if let Some(t) = split {
        for sign in [true, false] {
            let mut side = go.clone();
            side.assume_all(t, sign);
            side.refresh();
            lines.push(prove(&side, &format!(" {t}:{}", sign as u8))?);
        }
    } else {
        lines.push(prove(&go, "")?);
    }
    Some((lt, lines))
}
