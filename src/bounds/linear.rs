use super::{Bound, Ctx, Qty, Side, Why};
use std::collections::BTreeMap;

// Search sentinel above any literal admitted by small(). The checker
// receives 2^256 and validates the entire linear combination at that
// precision. The sentinel must never be emitted as a numeric bound.
pub(super) const WORD: i128 = 1 << 100;

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub(super) enum Key {
    One,
    Q(Qty),
}

pub(super) type Lin = BTreeMap<Key, i128>;

pub(super) fn lin_add(lin: &mut Lin, side: &Side, by: i128) -> Option<()> {
    for &(q, a) in &side.ts {
        let e = lin.entry(Key::Q(q)).or_insert(0);
        *e = e.checked_add(by.checked_mul(a as i128)?)?;
    }
    let e = lin.entry(Key::One).or_insert(0);
    *e = e.checked_add(by.checked_mul(i128::try_from(side.k).ok()?)?)?;
    Some(())
}

/// Normalize the goal, then search difference constraints breadth first.
/// A queue entry records its accumulated slack, predecessor and premise.
/// Keep a second path to a variable only when it improves that slack.
pub(super) fn guided(ctx: &Ctx, net: &Lin, used: &mut Vec<usize>) -> bool {
    let mut net = net.clone();
    for _ in 0..16 {
        net.retain(|_, v| *v != 0);
        if net.values().all(|v| *v <= 0) {
            return true;
        }
        // Normalize choices and sums on both sides, in descending DAG order.
        let step = net.iter().rev().find_map(|(k, v)| {
            if *v > 0 {
                ctx.reduce.get(k)
            } else {
                ctx.expand.get(k)
            }
        });
        let Some(&at) = step else { break };
        used.push(at);
        for (k, v) in &ctx.deltas[at] {
            let e = net.entry(*k).or_default();
            let Some(x) = e.checked_add(*v) else {
                return false;
            };
            *e = x;
        }
    }
    let mut vars = net.iter().filter(|(k, _)| **k != Key::One);
    let Some((&a, &av)) = vars.next() else {
        return false;
    };
    let Some((&b, &bv)) = vars.next() else {
        return false;
    };
    if vars.next().is_some() || !matches!((av, bv), (-1, 1) | (1, -1)) {
        return false;
    }
    let (start, goal) = if av == 1 { (a, b) } else { (b, a) };
    let need = net.get(&Key::One).copied().unwrap_or(0);
    let mut queue = vec![(start, 0i128, 0usize, 0usize)];
    let mut i = 0;
    while i < queue.len() && i < 256 {
        let (key, slack, _, _) = queue[i];
        for &at in ctx.reducers.get(&key).into_iter().flatten() {
            let d = &ctx.deltas[at];
            if d[&key] != -1 {
                continue;
            }
            let mut others = d.iter().filter(|(k, _)| **k != key && **k != Key::One);
            let Some((&next, &1)) = others.next() else {
                continue;
            };
            if others.next().is_some() {
                continue;
            }
            let Some(s) = slack.checked_sub(d.get(&Key::One).copied().unwrap_or(0)) else {
                continue;
            };
            if next == goal && s >= need {
                used.push(at);
                while i > 0 {
                    used.push(queue[i].3);
                    i = queue[i].2;
                }
                return true;
            }
            if queue.len() < 384 && !queue.iter().any(|q| q.0 == next && q.1 >= s) {
                queue.push((next, s, i, at));
            }
        }
        i += 1;
    }
    false
}

// Keep only nonzero terms, in the same key order as Lin. The search
// touches just a handful at a time. Undo each premise on backtracking
// instead of copying a tree and collecting its nonzero entries per edge.
type Terms = Vec<(Key, i128)>;

pub(super) fn adjust(terms: &mut Terms, key: Key, by: i128, undo: bool) -> Option<()> {
    let pos = terms.binary_search_by_key(&key, |&(k, _)| k);
    let old = pos.map_or(0, |i| terms[i].1);
    let new = if undo {
        old.checked_sub(by)?
    } else {
        old.checked_add(by)?
    };
    match pos {
        Ok(i) if new == 0 => {
            terms.remove(i);
        }
        Ok(i) => terms[i].1 = new,
        Err(i) if new != 0 => terms.insert(i, (key, new)),
        _ => (),
    }
    Some(())
}

pub(super) fn search(
    ctx: &Ctx<'_>,
    mode: (bool, bool),
    net: &mut Terms,
    depth: u32,
    seen: &mut rustc_hash::FxHashSet<Box<[(Key, i128)]>>,
    left: &mut u32,
    used: &mut Vec<usize>,
) -> bool {
    let pos = if ctx.hot {
        net.iter().rev().find(|(_, v)| *v > 0)
    } else {
        net.iter().find(|(_, v)| *v > 0)
    };
    let Some(&(key, _)) = pos else { return true };
    if ctx.hot && key == Key::One && net.iter().all(|&(_, x)| x >= 0) {
        return false;
    }
    if depth == 0 || *left == 0 || seen.contains(net.as_slice()) {
        return false;
    }
    seen.insert(net.as_slice().into());
    *left -= 1;
    crate::effort::sum();
    let candidates = ctx.reducers.get(&key).map_or(&[][..], |v| v.as_slice());
    let reverse = ctx
        .hot
        .then(|| {
            net.iter().rev().find_map(|(k, v)| {
                if *v >= 0 {
                    return None;
                }
                let at = *ctx.expand.get(k)?;
                (mode.1 || !matches!(ctx.from[at], Some((Why::AddDown(..), _)))).then_some(at)
            })
        })
        .flatten();
    // Prefer a premise reaching a requested term in one or two steps.
    let meets = |delta: &Lin| {
        delta
            .iter()
            .any(|(q, v)| *v > 0 && net.iter().any(|(k, x)| k == q && *x < 0))
    };
    let mut sorted;
    let candidates = if ctx.hot && candidates.len() > 1 {
        sorted = candidates.to_vec();
        sorted.sort_by_cached_key(|i| {
            let delta = &ctx.deltas[*i];
            let goal = meets(delta);
            let near = !goal && delta.keys().any(|k| *k != key && *k != Key::One &&
                ctx.reducers.get(k).is_some_and(|is| is.iter().any(|&j| meets(&ctx.deltas[j]))));
            let priority = match ctx.from[*i] {
                Some((Why::Num(..) | Why::Pick(_, _, true) | Why::Strict(..) | Why::Below(..), _)) => 0,
                _ if goal => 1,
                _ if near => 2,
                _ if matches!(&ctx.known[*i], Bound::Le(_, r) if matches!(r.ts.first(), Some((Qty::Node(_), _)))) => 3,
                _ => 4,
            };
            (priority, delta.values().filter(|&&v| v > 0).count())
        });
        &sorted
    } else {
        candidates
    };
    for at in reverse.iter().chain(candidates) {
        if *left == 0 && ctx.budget < 20_000 {
            break;
        }
        if (mode.0 || ctx.from[*at].is_some())
            && (mode.1 || !matches!(ctx.from[*at], Some((Why::AddDown(..), _))))
        {
            let d = &ctx.deltas[*at];
            let mut applied = 0;
            for (&k, &v) in d {
                if adjust(net, k, v, false).is_none() {
                    break;
                }
                applied += 1;
            }
            if applied == d.len() {
                used.push(*at);
                if search(ctx, mode, net, depth - 1, seen, left, used) {
                    return true;
                }
                used.pop();
            }
            // An overflowing sum may leave a proper prefix to undo.
            for (&k, &v) in d.iter().take(applied) {
                adjust(net, k, v, true).expect("restore previous coefficient");
            }
        }
    }
    false
}

/* The text of the facts. */
