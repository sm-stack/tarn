//! Checked word rewrites before sharing and array lowering.
//! Each old node maps to an equal word (or the same array). The intermediate
//! nodes and map are retained for a separate refinement check. The existing
//! facts describe lowering from that intermediate graph only.

use crate::graph::{Body, FGraph, FNode, Parsed, Parts, Requirement};
use std::collections::{HashMap, HashSet};
use ruint::aliases::U256;
use FNode::*;
mod word;
mod expand;
mod inline;
use crate::arrays::{array_readers, stores_of, Store, Stores, Use};
pub use inline::{backend_supported, hash_suffix, inline_calls, inline_layout, Site};
pub use expand::{expand, expand_selected};

fn literal(g: &FGraph, i: u32) -> Option<U256> {
    if let Num(n) = g.nodes[i as usize] { Some(n) } else { None }
}

fn shift(g: &FGraph, s: u32) -> Option<usize> {
    literal(g, s).filter(|n| *n < U256::from(256)).map(|n| n.to())
}

/// Superset of the one bits, even on unreduced, full-width inputs. A
/// remainder can have any bit below the bit length of m-1 (zero for m=0).
fn bits(g: &FGraph, seen: &[U256], node: FNode) -> U256 {
    let at = |x: u32| seen[x as usize];
    match node {
        Num(n) => n,
        And(x, y) => at(x) & at(y),
        Or(x, y) => at(x) | at(y),
        ShlBy(s, x) => shift(g, s).map_or(U256::MAX, |k| at(x) << k),
        ShrBy(s, x) => shift(g, s).map_or(U256::MAX, |k| at(x) >> k),
        WMod(_, m) | WAddMod(_, _, m) | WMulMod(_, _, m) => {
            match literal(g, m) {
                Some(n) if n <= U256::ONE => U256::ZERO,
                Some(n) => U256::MAX >> (n - U256::ONE).leading_zeros(),
                None => U256::MAX,
            }
        }
        _ => U256::MAX,
    }
}

/// Simplify.bits with the fuel of Simplify.clear and Simplify.fits. It has
/// no bound for the word of an effect, which `bits` takes for 256 bits.
fn proved_bits(g: &FGraph, x: u32, fuel: usize) -> Option<U256> {
    let next = fuel.checked_sub(1)?;
    let at = |a| proved_bits(g, a, next);
    match g.nodes[x as usize] {
        And(a, b) => match (at(a), at(b)) {
            (Some(m), Some(n)) => Some(m & n),
            (m, n) => m.or(n).or_else(|| literal(g, b)).or_else(|| literal(g, a)),
        },
        Or(a, b) | Xor(a, b) | Ite(_, a, b) => Some(at(a)? | at(b)?),
        ShlBy(s, a) => Some(at(a).unwrap_or(U256::MAX) << shift(g, s)?),
        ShrBy(s, a) => Some(at(a)? >> shift(g, s)?),
        _ => checked_bits(g, x, 1),
    }
}

/// Select (x >> offset) & mask. Descend an OR only if one input
/// contributes no selected bits, and drop the mask only if it changes
/// none, both by bounds that the kernel has too. A left shift can discard
/// high bits: retain the truncation in mask, including for an unmasked
/// outer SHR.
fn slice(g: &mut FGraph, seen: &[U256], mut x: u32, mut offset: usize, mut mask: U256) -> Option<u32> {
    let mut unpacked = false;
    loop {
        mask &= U256::MAX >> offset;
        let hits = |i: u32| (seen[i as usize] >> offset) & mask;
        let clear = |i: u32| hits(i).is_zero()
            && proved_bits(g, i, 8).is_some_and(|b| ((b >> offset) & mask).is_zero());
        match g.nodes[x as usize] {
            Or(a, b) => {
                x = if clear(a) { b } else if clear(b) { a } else { break };
                unpacked = true;
            }
            ShlBy(s, a) => {
                let Some(k) = shift(g, s).filter(|k| *k <= offset) else { break };
                offset -= k;
                x = a;
                unpacked = true;
            }
            ShrBy(s, a) => {
                let Some(k) = shift(g, s).filter(|k| *k + offset < 256) else { break };
                offset += k;
                x = a;
            }
            And(a, b) => {
                // Combine a second mask with the one left by a
                // truncating shift, even if the OR is already gone.
                let (value, m) = if literal(g, b).is_some() { (a, b) }
                    else if literal(g, a).is_some() { (b, a) } else { break };
                unpacked |= offset == 0;
                mask &= hits(m);
                x = value;
            }
            _ => break,
        }
    }
    if !unpacked { return None; }
    let value = if offset == 0 { x } else {
        let s = g.node(Num(U256::from(offset)));
        g.node(ShrBy(s, x))
    };
    if ((seen[x as usize] >> offset) & !mask).is_zero()
        && proved_bits(g, x, 8).is_some_and(|b| ((b >> offset) & !mask).is_zero()) {
        Some(value)
    } else {
        let m = g.node(Num(mask));
        Some(g.node(And(value, m)))
    }
}

/// An input of an exact modular operation. This does not move reductions
/// past wrapping ADD, SUB or MUL. Modulus zero gives zero either way.
fn unreduced(g: &FGraph, x: u32, m: u32) -> u32 {
    match g.nodes[x as usize] {
        WMod(a, n) if n == m => a,
        // Nonzero(a) * (m - a) differs from m - a only at a = 0,
        // where m itself vanishes under the outer reduction.
        WMul(p, q) => {
            for (test, diff) in [(p, q), (q, p)] {
                if let (IsZero(z), WSub(n, a)) = (g.nodes[test as usize], g.nodes[diff as usize]) {
                    if n == m && is_word_node(g, m) && g.nodes[z as usize] == IsZero(a) {
                        return diff;
                    }
                }
            }
            x
        }
        _ => x,
    }
}

// Mirror RefineArr.isWordNode, including the predecessor checks.
fn is_word_node(g: &FGraph, x: u32) -> bool {
    match g.nodes[x as usize] {
        Num(_) | Word(_) => true,
        Read(y) | ALen(y) => y < x,
        Pre(_, _, _, parts, _) => parts.words().into_iter().all(|y| y < x),
        _ => false,
    }
}

// Simplify.upper falls back to Simplify.bits with fuel two. Unlike
// the optimizer's bit analysis, an unknown is not a full-width proof.
fn checked_bits(g: &FGraph, x: u32, fuel: usize) -> Option<U256> {
    let next = fuel.checked_sub(1)?;
    let at = |a| checked_bits(g, a, next);
    match g.nodes[x as usize] {
        Num(n) => Some(n),
        Hash(..) | HashOf(..) => Some(U256::MAX),
        _ if is_word_node(g, x) => Some(U256::MAX),
        And(a, b) => literal(g, b).or_else(|| literal(g, a)),
        Or(a, b) => Some(at(a)? | at(b)?),
        ShlBy(s, a) => Some(at(a).unwrap_or(U256::MAX) << shift(g, s)?),
        ShrBy(s, a) => Some(at(a)? >> shift(g, s)?),
        WMod(_, m) | WAddMod(_, _, m) | WMulMod(_, _, m) => {
            let n = literal(g, m)?.saturating_sub(U256::ONE);
            Some(U256::MAX >> n.leading_zeros().min(255))
        }
        _ => None,
    }
}

/// Simplify.small, including RefineArr.isWordNode and Simplify.wraps.
/// The only bounded parameter is the counter of a checked counted loop.
fn small(g: &FGraph, x: u32, counter: Option<u32>) -> bool {
    let bounded = |i| upper(g, i, 12).is_some();
    match g.nodes[x as usize] {
        WAdd(..) | WSub(..) | WMul(..) | ShlBy(..) | Lt(..) | Eq(..) | IsZero(_) | Byte(..) => true,
        And(a, b) => bounded(b) || bounded(a),
        Or(a, b) | Xor(a, b) => bounded(a) && bounded(b),
        WMod(_, m) | WAddMod(_, _, m) | WMulMod(_, _, m) => bounded(m),
        WDiv(a, _) => bounded(a) || matches!(g.nodes[a as usize], WMul(..) | WAdd(..) | WSub(..)),
        ShrBy(_, a) => bounded(a),
        WVar(j) => counter == Some(j),
        _ => is_word_node(g, x),
    }
}

fn count_word(g: &FGraph, x: u32) -> bool {
    let known = |a| small(g, a, None);
    match g.nodes[x as usize] {
        Ite(t, a, b) => known(a) && known(b) || g.nodes[t as usize] == Lt(a, b) && (known(a) || known(b)),
        _ => known(x),
    }
}

/// Numeric upper endpoint, inclusive. Unknown graph parameters need not
/// even be words in the local refinement theorem. Match its finite fuel.
fn upper(g: &FGraph, x: u32, fuel: usize) -> Option<U256> {
    let next = fuel.checked_sub(1)?;
    let at = |a| upper(g, a, next);
    match g.nodes[x as usize] {
        ShrBy(s, a) => Some(at(a)? >> shift(g, s)?),
        WMod(_, m) | WAddMod(_, _, m) | WMulMod(_, _, m) => Some(literal(g, m)?.saturating_sub(U256::ONE)),
        WAdd(a, b) => at(a)?.checked_add(at(b)?),
        WMul(a, b) => at(a)?.checked_mul(at(b)?),
        _ => checked_bits(g, x, 2),
    }
}

/// Erase a reduction only at a use that reduces by the same modulus.
/// The original residue remains available at every other use.
fn lazy_arg(g: &mut FGraph, x: u32, m: u32) -> u32 {
    let raw = match g.nodes[x as usize] {
        WAddMod(a, b, n) if n == m => WAdd(a, b),
        WMulMod(a, b, n) if n == m => WMul(a, b),
        _ => return unreduced(g, x, m),
    };
    let (WAdd(a, b) | WMul(a, b)) = raw else { unreachable!() };
    let fits = upper(g, a, 12).zip(upper(g, b, 12)).and_then(|(i, j)| {
        if matches!(raw, WAdd(..)) { i.checked_add(j) } else { i.checked_mul(j) }
    });
    if fits.is_some() { g.node(raw) } else { x }
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct Algebra {
    pub lanes: bool,
    pub lazy_mod: bool,
    pub reduce: bool,
    /// Respect the scalar and word bounds of the array rewrite certificate
    /// across separately linked functions.
    pub objects: bool,
}

/// Match Checked.mul before lowering. A literal factor permits an exact
/// quotient bound. Otherwise use De Morgan to share the success test.
fn product_test(g: &mut FGraph, a: u32, b: u32) -> Option<u32> {
    let (IsZero(z), IsZero(e)) = (g.nodes[a as usize], g.nodes[b as usize]) else { return None };
    let (IsZero(y), Eq(q, rhs)) = (g.nodes[z as usize], g.nodes[e as usize]) else { return None };
    let WDiv(p, d) = g.nodes[q as usize] else { return None };
    let WMul(x, t) = g.nodes[p as usize] else { return None };
    if d != y || ![(x, t), (t, x)].contains(&(y, rhs)) { return None; }
    if rhs == y {
        let k = g.node(Num(U256::from(128)));
        let high = g.node(ShrBy(k, y));
        let fits = g.node(IsZero(high));
        return Some(g.node(IsZero(fits)));
    }
    if let Some(k) = literal(g, rhs).filter(|k| !k.is_zero()) {
        let limit = g.node(Num(U256::MAX / k));
        return Some(g.node(Lt(limit, y)));
    }
    let ok = g.node(Or(z, e));
    Some(g.node(IsZero(ok)))
}

fn step(g: &mut FGraph, counter: Option<u32>, seen: &[U256], node: FNode, index: bool, unpack: bool, algebra: Algebra) -> Option<u32> {
    if algebra.reduce {
        if let Some(x) = word::reduce(g, node, index) { return Some(x); }
    }
    let is = |x, n: u32| literal(g, x) == Some(U256::from(n));
    let small = |x| small(g, x, counter);
    let flag = |i: u32| matches!(g.nodes[i as usize], Eq(..) | Lt(..) | IsZero(_));
    match node {
        // |x-y| <= 1. Below x, only y = x-1 makes the biased
        // difference wrap to zero. Above x the bias is zero.
        Lt(t, k) if is(k, 2) => {
            let Ite(c, left, right) = g.nodes[t as usize] else { return None };
            let Lt(x, y) = g.nodes[c as usize] else { return None };
            if g.nodes[left as usize] != WSub(y, x) || g.nodes[right as usize] != WSub(x, y) || !small(x) {
                return None;
            }
            let bias = g.node(Lt(y, x));
            let distance = g.node(WAdd(left, bias));
            Some(g.node(Lt(distance, k)))
        }
        Eq(a, b) if is(a, 1) && flag(b) => Some(b),
        Eq(a, b) if is(b, 1) && flag(a) => Some(a),
        Eq(a, b) if is(a, 0) || is(b, 0) => Some(g.node(IsZero(if is(a, 0) { b } else { a }))),
        IsZero(a) => {
            let IsZero(w) = g.nodes[a as usize] else { return None };
            (flag(w) || matches!(g.nodes[w as usize], Or(x, y) if flag(x) && flag(y))).then_some(w)
        }
        // Expose a length test before the alternative which needs it.
        // The bounds pass can split only the outermost disjunction.
        Or(a, b) | Xor(a, b) if is(a, 0) => Some(b),
        Or(a, b) | Xor(a, b) if is(b, 0) => Some(a),
        Or(a, rest) => {
            let Or(b, c) = g.nodes[rest as usize] else { return None };
            let IsZero(test) = g.nodes[b as usize] else { return None };
            if !matches!(g.nodes[test as usize], Lt(..)) { return None; }
            let first = g.node(Or(a, b));
            Some(g.node(Or(first, c)))
        }
        ALen(mut a) => {
            // Updating an array preserves its length. The checked rewrite
            // also needs the original count to fit in a word.
            if matches!(g.nodes[a as usize], ASet(..)) {
                while let ASet(base, ..) = g.nodes[a as usize] { a = base; }
                let ANew(n, _) = g.nodes[a as usize] else { return None };
                return matches!(g.nodes[n as usize], Word(_) | Read(_)).then_some(n);
            }
            let ALit(t) = g.nodes[a as usize] else { return None };
            Some(g.node(Num(U256::from(g.tables[t as usize].len()))))
        }
        AGet(a, i) => {
            let ALit(t) = g.nodes[a as usize] else { return None };
            // Even a dynamic index can only read zero from an empty table.
            if g.tables[t as usize].is_empty() {
                return Some(g.node(Num(U256::ZERO)));
            }
            let k = literal(g, i)?;
            let value = usize::try_from(k).ok().and_then(|k| g.tables[t as usize].get(k)).copied().unwrap_or_default();
            Some(g.node(Num(value)))
        }
        // copyBodyOk expects an explicit base even at calldata offset zero.
        WAdd(a, b) if index && is(a, 0) && matches!(g.nodes[b as usize], WMul(c, _) if is(c, 32)) => None,
        WAdd(a, b) if is(a, 0) && small(b) => Some(b),
        WAdd(a, b) if !index && a == b => {
            let one = g.node(Num(U256::ONE));
            Some(g.node(ShlBy(one, a)))
        }
        WAdd(a, b) | WSub(a, b) if is(b, 0) && small(a) => Some(a),
        WSub(a, b) => match (g.nodes[a as usize], g.nodes[b as usize]) {
            // (n - c) - (n - r) = r - c in the word ring.
            // Simplify.cancel needs both subtrahends below W. In particular
            // a frame parameter used as a trip count need not prove this.
            (WSub(n, c), WSub(m, r)) if n == m && small(c) && small(r) => Some(g.node(WSub(r, c))),
            _ => None,
        },
        WMul(a, b) if is(a, 1) && small(b) => Some(b),
        WMul(a, b) if is(b, 1) && small(a) => Some(a),
        // shlUp covers scaled differences. Leave raw counters for mulDown
        // and keep the 32-byte stride visible to the copy recognizer.
        WMul(a, b) if [(a, b), (b, a)].into_iter().any(|(p, x)| {
            literal(g, p).is_some_and(|n| n > U256::ONE && n.is_power_of_two()
                && n != U256::from(32) && (!index || (algebra.reduce
                    && n.trailing_zeros() < 60 && matches!(g.nodes[x as usize], WSub(..)))))
        }) => word::reduce(g, node, false),
        WMul(a, b) if index && literal(g, a).is_none() && literal(g, b).is_some() => Some(g.node(WMul(b, a))),
        WMul(a, b) if !index && a > b && literal(g, a).is_none() && literal(g, b).is_none() => Some(g.node(WMul(b, a))),
        Shr(0, x) | WShl(0, x) => Some(x),
        ShlBy(s, x) if is(s, 0) && small(x) => Some(x),
        ShrBy(s, x) if is(s, 0) => Some(x),
        ShrBy(s, x) if unpack && proved_bits(g, x, 8).is_some() => slice(g, seen, x, shift(g, s)?, U256::MAX),
        And(a, b) => {
            if let Some(w) = product_test(g, a, b) { return Some(w); }
            if !unpack { return None; }
            let (x, m) = if let Some(m) = literal(g, b) { (a, m) } else { (b, literal(g, a)?) };
            let narrow = upper(g, x, 12).is_some_and(|n| m.trailing_ones() >= n.bit_len().max(1));
            if (narrow && algebra.lanes) || ((seen[x as usize] & !m).is_zero()
                && (narrow || proved_bits(g, x, 8).is_some_and(|b| (b & !m).is_zero()))) {
                Some(x)
            } else { slice(g, seen, x, 0, m) }
        }
        WMod(x, m) if algebra.lazy_mod && upper(g, x, 12).zip(literal(g, m)).is_some_and(|(a,n)| a < n) => Some(x),
        WMod(x, m) => match g.nodes[x as usize] {
            WAdd(a, b) if upper(g, a, 12)?.checked_add(upper(g, b, 12)?).is_some() =>
                Some(g.node(WAddMod(a, b, m))),
            WMod(_, n) | WAddMod(_, _, n) | WMulMod(_, _, n) if n == m => Some(x),
            _ => None,
        },
        WAddMod(x, y, m) | WMulMod(x, y, m) => {
            let mul = matches!(node, WMulMod(..));
            // Multiplication by one already has a single MOD witness.
            let unit = mul && (is(unreduced(g, x, m), 1) || is(unreduced(g, y, m), 1));
            let (a, b) = if algebra.lazy_mod && !unit {
                (lazy_arg(g, x, m), lazy_arg(g, y, m))
            } else { (unreduced(g, x, m), unreduced(g, y, m)) };
            let is = |x, n: u32| literal(g, x) == Some(U256::from(n));
            let next = if mul && (is(a, 1) || is(b, 1)) {
                WMod(if is(a, 1) { b } else { a }, m)
            } else if mul { WMulMod(a, b, m) } else { WAddMod(a, b, m) };
            (next != node).then(|| g.node(next))
        }
        _ => None,
    }
}

// A pack can save stack space. Estimate live nonliteral values in
// source order before committing to keeping the lanes apart.
fn crowded(g: &FGraph, roots: impl Iterator<Item = u32>) -> bool {
    let mut live: std::collections::HashSet<_> = roots.collect();
    for id in (0..g.nodes.len() as u32).rev() {
        if live.remove(&id) {
            live.extend(g.reads(id).into_iter().filter(|&i| !matches!(g.nodes[i as usize], Num(_) | Const(_))));
            if live.len() > 16 { return true; }
        }
    }
    false
}

/// A functional array version is its own alias class. Follow at most
/// eight constant updates, keeping the latest writer for this index.
/// A write past the end is a no-op, even when it matches the read.
fn slot(g: &FGraph, node: FNode) -> Option<u32> {
    slot_up_to(g, node, 8)
}

fn slot_up_to(g: &FGraph, node: FNode, limit: usize) -> Option<u32> {
    let AGet(mut a, i) = node else { return None };
    let k = literal(g, i)?;
    let mut value = None;
    for _ in 0..=limit {
        match g.nodes[a as usize] {
            ASet(b, j, v) => {
                if literal(g, j)? == k && value.is_none() { value = Some(v); }
                a = b;
            }
            ANew(n, v) => {
                let len = literal(g, n)?;
                if k >= len || len > U256::from(limit) { return None; }
                return Some(value.unwrap_or(v));
            }
            _ => break,
        }
    }
    None
}

/// Used only after bounds analysis proves the read in range. An
/// intervening unknown index may alias, even with an earlier exact hit.
pub(crate) fn writer(g: &FGraph, mut a: u32, i: u32) -> Option<u32> {
    for _ in 0..32 {
        let ASet(prev, j, v) = g.nodes[a as usize] else { break };
        if i == j || literal(g, i)? == literal(g, j)? { return Some(v); }
        a = prev;
    }
    None
}

/// Replay a sparse initializer into an independent allocation. This
/// copies only the written cells, even for a run-time sized buffer.
/// For a computed buffer, request a full copy into a region of the
/// same length. The true choice preserves the source denotation and
/// supplies a distinct allocation to the layout pass.
fn snapshot(g: &mut FGraph, mut a: u32, detach_param: bool) -> Option<u32> {
    let original = a;
    let mut writes = Vec::new();
    loop {
        match g.nodes[a as usize] {
            ASet(b, i, v) if writes.len() < 32 => {
                writes.push((i, v));
                a = b;
            }
            ANew(n, z) => {
                let mut copy = g.node(ANew(n, z));
                for (i, v) in writes.into_iter().rev() { copy = g.node(ASet(copy, i, v)); }
                return Some(copy);
            }
            // Once the sparse replay certificate would exceed its fuel,
            // copy the entire current value, including the stores already
            // visited. The same rule applies after a bulk calldata copy.
            // Keep a conditional update of a parameter linear until layout
            // actually reports an alias. A speculative clone here would
            // introduce a heap dependency on the early-exit path.
            AVar(_) if !detach_param => return None,
            ALoop(..) | ASet(..) | ACopy(..) | AVar(..) => {
                return Some(g.take_snapshot(original));
            }
            _ => return None,
        }
    }
}

/// Fold an empty-array test even if the length is observed after
/// stores. Keep an array-choice node so no failure projection from
/// a supplying loop can be mistaken for the choice's own failure.
fn fixed_choice(g: &mut FGraph, c: u32, yes: u32, no: u32) -> Option<u32> {
    let IsZero(n) = g.nodes[c as usize] else { return None };
    let ALen(mut a) = g.nodes[n as usize] else { return None };
    while let ASet(b, ..) = g.nodes[a as usize] { a = b; }
    let ANew(k, _) = g.nodes[a as usize] else { return None };
    let side = if literal(g, k)?.is_zero() { yes } else { no };
    Some(g.node(AIte(c, side, side)))
}

/// Distribute a choice through two stores at the same index. The
/// earlier store may have detached a live version with a true AIte.
/// Only discard that allocation when its source is exactly the other
/// base. The rewrite certificate checks both stores and the scalar mux.
fn select_store(g: &mut FGraph, c: u32, x: u32, y: u32) -> Option<u32> {
    let (ASet(a, i, v), ASet(b, j, w)) = (g.nodes[x as usize], g.nodes[y as usize]) else { return None };
    if i != j { return None; }
    let copied = |u: u32, base: u32| matches!(g.nodes[u as usize],
        AIte(t, src, _) if src == base && literal(g, t) == Some(U256::from(1)));
    let base = if a == b || copied(b, a) { a } else if copied(a, b) { b } else { return None };
    let value = g.ite(c, v, w);
    Some(g.node(ASet(base, i, value)))
}

// Recognize the explicit shift even at zero. The source graph is faithful,
// so compare literals by value and count distinct slices, not duplicate uses.
fn complement(g: &FGraph, node: FNode) -> Option<(u32, usize, U256)> {
    let WSub(a, b) = node else { return None };
    let And(u, p) = g.nodes[b as usize] else { return None };
    let ShrBy(s, x) = g.nodes[u as usize] else { return None };
    let m = literal(g, a)?;
    let j = shift(g, s)?;
    if m.is_zero() || m.trailing_ones() != m.bit_len() || literal(g, p)? != m
        || j + m.bit_len() > 256 { return None; }
    // Simplify.Values gives a bound on these nodes even inside a callee.
    matches!(g.nodes[x as usize], Word(_) | Read(_) | Hash(..) | HashOf(..)
        | WAdd(..) | WSub(..) | WMul(..) | ShlBy(..)).then_some((x, j, m))
}

fn shared_complements(g: &FGraph, roots: Option<&[u32]>) -> HashSet<u32> {
    // The cheap eligibility scan may overestimate sharing. When emitting
    // the rewrite, count only extractions that reach an observable result.
    let mut live = vec![roots.is_none(); g.nodes.len()];
    for &x in roots.unwrap_or_default() { live[x as usize] = true; }
    let mut first = HashMap::new();
    let mut shared = HashSet::new();
    let mut cases = HashMap::<u32, u32>::new();
    for (i, &node) in g.nodes.iter().enumerate().rev() {
        if !live[i] { continue; }
        if roots.is_some() {
            for x in g.reads(i as u32) { live[x as usize] = true; }
        }
        if let Eq(a, b) = node {
            for (sel, k) in [(a, b), (b, a)] {
                if let Some(k) = literal(g, k).filter(|&k| k < U256::from(32)) {
                    *cases.entry(sel).or_default() |= 1 << k.to::<u32>();
                }
            }
        }
        if let Some((x, s, m)) = complement(g, node) {
            // A single descending fold also benefits when complementing
            // exposes a complete masked switch for scaled dispatch.
            let full = m < U256::from(32) && cases.get(&(i as u32))
                .is_some_and(|bits| bits.trailing_ones() >= m.to::<u32>());
            if full || first.insert(x, (s, m)).is_some_and(|old| old != (s, m)) {
                shared.insert(x);
            }
        }
    }
    shared
}

fn word_unit(g: &FGraph) -> bool {
    !g.nodes.iter().any(|n| matches!(n, Input(_) | Const(_) | Add(..) | Mul(..) | Neg(_) |
        OfWord(_) | Var(_) | Loop(..) | Shr(..) | WShl(..)))
}

fn foldable(g: &FGraph) -> bool {
    g.nodes.iter().any(|&op| word::fold(g, op).is_some())
}

fn wide_switch(g: &FGraph) -> bool {
    g.nodes.iter().any(|n| matches!(n, HashOf(p)
        if p.words().iter().filter(|&&x| matches!(g.nodes[x as usize], Ite(..))).count() > 16))
}

pub fn streams_switches(p: &Parsed) -> bool {
    wide_switch(&p.graph) || p.bodies.iter().any(|b| wide_switch(&b.graph))
}

pub fn can_factor(p: &Parsed) -> bool {
    let mut units = std::iter::once(&p.graph).chain(p.bodies.iter().map(|b| &b.graph));
    !p.graph.needs_regions(&p.bodies) && units.clone().all(word_unit)
        && units.any(|g| !shared_complements(g, None).is_empty() || has_overlay(g) || wide_switch(g) || foldable(g))
}

// Finish each independent switch before opening the next. A map of
// endpoints may first construct all the arms, then all the selectors.
// Order each input's dependency cone stably, retaining every source node.
fn stream_order(g: &FGraph) -> Vec<usize> {
    let mut ids: Vec<_> = (0..g.nodes.len()).collect();
    if !g.loops.is_empty() { return ids; }
    let Some(parts) = g.nodes.iter().rev().find_map(|n| match n {
        HashOf(p) if p.words().iter().filter(|&&w| matches!(g.nodes[w as usize], Ite(..))).count() >= 2 => Some(*p),
        _ => None,
    }) else { return ids };
    let mut group = vec![usize::MAX; ids.len()];
    for (i, w) in parts.words().into_iter().enumerate() {
        let mut stack = vec![w];
        while let Some(x) = stack.pop() {
            if group[x as usize] == usize::MAX {
                group[x as usize] = i;
                stack.extend(g.reads(x));
            }
        }
    }
    ids.sort_by_key(|&i| group[i]);
    ids
}

// Find literal spans that differ in one byte. Keep the first word as
// the common base. The first and last cuts identify its original bytes,
// so reuse still needs a matching SSA value at every scratch offset.
#[derive(Default)]
struct Overlays(HashMap<(usize, u8), (U256, u32)>);

impl Overlays {
    fn delta(&mut self, g: &FGraph, p: Parts) -> Option<(usize, u32, u8, u8)> {
        let (words, cuts) = (p.words(), p.cuts());
        let mut offset = 0;
        for i in 0..words.len() {
            let (from, len) = cuts[i];
            let at = offset;
            offset += len as usize;
            if from != 0 || !(2..=32).contains(&len) { continue; }
            let Some(n) = literal(g, words[i]) else { continue };
            let &(base, word) = &*self.0.entry((at, len)).or_insert((n, words[i]));
            let diff = n ^ base;
            if diff.is_zero() { continue; }
            let k = (diff.leading_zeros() / 8) as u8;
            if k >= len || diff.trailing_zeros() / 8 + k as usize != 31 { continue; }
            return Some((i, word, k, n.byte(31 - k as usize)));
        }
        None
    }

    fn split(&mut self, g: &mut FGraph, p: Parts) -> Option<FNode> {
        let (i, word, k, value) = self.delta(g, p)?;
        let (mut words, mut cuts) = (p.words(), p.cuts());
        let len = cuts[i].1;
        let byte = g.node(Num(U256::from(value)));
        words.splice(i..=i, [word, byte, word]);
        cuts.splice(i..=i, [(0, k), (31, 1), (k + 1, len - k - 1)]);
        Some(HashOf(Parts::new(&words, &cuts)))
    }
}

fn has_overlay(source: &FGraph) -> bool {
    let mut overlays = Overlays::default();
    source.nodes.iter().any(|n| matches!(n, HashOf(p) if overlays.delta(source, *p).is_some()))
}

// Keep equality tests in a switch intact. Ordinary zero tests and neutral
// operands can be removed without the array or loop transformations.
fn factor_unit(source: &mut FGraph, roots: &[u32]) -> Vec<u32> {
    // Keep original indices through constant propagation. A cloned
    // argument can make a nested shift amount literal. The same MAP
    // certifies the arithmetic and the consumer of that literal.
    for i in 0..source.nodes.len() {
        if let Some(value) = word::fold(source, source.nodes[i]) {
            source.nodes[i] = Num(value);
        }
    }
    let shared = shared_complements(source, Some(roots));
    let mut overlays = Overlays::default();
    let mut g = FGraph::over(source.modulus);
    g.tables = source.tables.clone();
    let mut to = vec![u32::MAX; source.nodes.len()];
    let ids = if shared.is_empty() && !wide_switch(source) { (0..source.nodes.len()).collect() } else { stream_order(source) };
    for id in ids {
        let n = source.nodes[id];
        let mapped = n.reading(|x| to[x as usize]);
        let zero = |x| literal(&g, x) == Some(U256::ZERO);
        let next = match mapped {
            HashOf(p) => {
                let hash = overlays.split(&mut g, p).unwrap_or(mapped);
                g.node(hash)
            }
            WSub(a, _) if let Some((x, s, _)) = complement(source, n).filter(|(x, ..)| shared.contains(x)) => {
                let inv = g.node(Not(to[x as usize]));
                let amount = g.node(Num(U256::from(s)));
                let shifted = g.node(ShrBy(amount, inv));
                g.node(And(shifted, a))
            }
            Eq(a, b) if zero(a) || zero(b) => {
                let x = if zero(a) { b } else { a };
                if matches!(g.nodes[x as usize], And(..)) { g.node(mapped) }
                else { g.node(IsZero(x)) }
            }
            Xor(a, b) if zero(a) => b,
            Xor(a, b) if zero(b) => a,
            Or(a, b) | WAdd(a, b) if zero(a) || zero(b) => {
                let x = if zero(a) { b } else { a };
                match g.nodes[x as usize] {
                    Word(_) | Read(_) | Num(_) | WAdd(..) | WSub(..) | WMul(..) | ShlBy(..) => x,
                    And(..) | Or(..) | Xor(..) | ShrBy(..) | WVar(_) if matches!(mapped, Or(..)) => x,
                    _ => g.node(mapped),
                }
            }
            _ => g.node(mapped),
        };
        to[id] = next;
    }
    g.loops = source.loops.clone();
    for spec in &mut g.loops {
        for x in spec.init.iter_mut().chain(&mut spec.count) { *x = to[*x as usize]; }
    }
    *source = g;
    to
}

/// What to know of a unit to give each array that is still read a copy of
/// its own before a write reaches it: its body, none for the kernel, and
/// what each body does with its arrays.
#[derive(Clone, Copy)]
struct Own<'a> {
    body: Option<&'a Body>,
    below: &'a [Use],
}

/// The arrays made so far, each with the stores it may be in.
struct Owned<'a> {
    own: Own<'a>,
    readers: Vec<Vec<usize>>,
    stores: Vec<Stores>,
    /// The arrays each loop takes a copy of, by the place it has among them.
    copies: HashMap<u32, Vec<usize>>,
    /// The stores with no copy made.
    plain: Vec<Stores>,
    /// The last node that needs the entries of each array, 0 for none. A
    /// call that neither uses nor returns an argument does not.
    needed: Vec<usize>,
}

impl<'a> Owned<'a> {
    fn new(own: Own<'a>, source: &FGraph, last: &[usize]) -> Owned<'a> {
        let n = source.nodes.len();
        let mut owned = Owned { own, readers: array_readers(source), stores: vec![Default::default(); n], copies: HashMap::new(), plain: Vec::new(), needed: vec![0; n] };
        for id in 0..n {
            let here = owned.of(source, &owned.plain, id);
            owned.plain.push(here);
        }
        for a in (0..n).filter(|&a| last[a] != 0) {
            let needs = |&r: &usize| match source.nodes[r] {
                ALen(_) => None,
                // All results of a loop or a call are there with the first.
                Loop(l, _) | WLoop(l, _) | ALoop(l, _) => {
                    let spec = &source.loops[l as usize];
                    let inner = &own.below[spec.body as usize];
                    let used = spec.ainit.iter().enumerate().any(|(k, &x)| x as usize == a && inner.needs(k as u32, spec.count.is_some()));
                    let first = || source.nodes.iter().position(|n| matches!(*n, Loop(m, _) | WLoop(m, _) | ALoop(m, _) if m == l));
                    used.then(first).flatten()
                }
                _ => (last[r] != 0).then_some(r),
            };
            owned.needed[a] = if last[a] == n { n } else { owned.readers[a].iter().filter_map(needs).max().unwrap_or(0) };
        }
        owned
    }

    /// Whether call `id` may return its argument `k`, array `a`, and a
    /// write follows while another array in the same store is still read.
    /// The proof knows the memory by the name of the result from then on,
    /// so the copy has to be made for the call and not for the write.
    fn renamed(&self, g: &FGraph, id: usize, k: usize, a: u32) -> bool {
        let (Loop(l, _) | WLoop(l, _) | ALoop(l, _)) = g.nodes[id] else { return false };
        let spec = &g.loops[l as usize];
        let mine = &self.plain[a as usize];
        let inner = &self.own.below[spec.body as usize];
        let returned = |n: usize| matches!(g.nodes[n], ALoop(m, j) if m == l && inner.returns_as(j, k as u32));
        if spec.count.is_some() || self.needed[a as usize] <= id || !(id..g.nodes.len()).any(|n| self.needed[n] != 0 && returned(n)) {
            return false;
        }
        let written = |n: usize| -> Vec<u32> {
            match g.nodes[n] {
                ASet(x, ..) | ACopy(x, _) => vec![x],
                Loop(m, _) | WLoop(m, _) | ALoop(m, _) if m != l => {
                    let spec = &g.loops[m as usize];
                    let writes = &self.own.below[spec.body as usize].writes;
                    spec.ainit.iter().zip(writes).filter(|(_, &w)| w).map(|(&x, _)| x).collect()
                }
                _ => Vec::new(),
            }
        };
        (id + 1..g.nodes.len()).any(|n| written(n).into_iter().any(|x| {
            !self.plain[x as usize].is_disjoint(mine)
                && (0..n).any(|m| m != x as usize && self.needed[m] > n && !self.plain[m].is_disjoint(mine))
        }))
    }

    /// Whether node `id` writes array `a` while another that may be in the
    /// same store is still read after it.
    fn shared(&self, a: u32, id: usize) -> bool {
        let mine = &self.stores[a as usize];
        self.stores.iter().enumerate().any(|(m, s)| m != a as usize && self.needed[m] > id && !s.is_disjoint(mine))
    }

    /// Node `id` as it is rewritten. A loop leaves all its arrays at once,
    /// and what it leaves of one it took a copy of is in the copy.
    fn made(&mut self, g: &FGraph, id: usize, copied: bool) {
        let (ALoop(l, _) | Loop(l, _) | WLoop(l, _)) = g.nodes[id] else {
            self.stores[id] = if copied { [Store::Node(id as u32)].into() } else { self.of(g, &self.stores, id) };
            return;
        };
        let taken = &g.loops[l as usize].ainit;
        let mut given = self.stores.clone();
        for &k in self.copies.get(&l).into_iter().flatten() {
            if taken.iter().filter(|&&a| a == taken[k]).count() == 1 {
                given[taken[k] as usize] = [Store::Left(l, u32::MAX - k as u32)].into();
            }
        }
        for n in (id..g.nodes.len()).filter(|&n| matches!(g.nodes[n], ALoop(m, _) if m == l)) {
            self.stores[n] = self.of(g, &given, n);
        }
    }

    fn of(&self, g: &FGraph, stores: &[Stores], id: usize) -> Stores {
        stores_of(g, &self.readers, self.own.body, self.own.below, stores, id)
    }
}

#[cfg(test)]
fn unit(source: &mut FGraph, roots: &[u32], unpack: bool, forward: bool, algebra: Algebra) -> Vec<u32> {
    rewrite_unit(source, roots, unpack, forward, None, algebra, None)
}

fn rewrite_unit(source: &mut FGraph, roots: &[u32], unpack: bool, forward: bool, own: Option<Own>, algebra: Algebra, counter: Option<u32>) -> Vec<u32> {
    let mut index = vec![false; source.nodes.len()];
    for (id, &node) in source.nodes.iter().enumerate().rev() {
        match node {
            AGet(_, x) | ASet(_, x, _) => index[x as usize] = true,
            // Only the calldata-copy recognizer needs an explicit zero base.
            Read(x) if matches!(source.nodes[x as usize], WAdd(_, b)
                if matches!(source.nodes[b as usize], WMul(c, _) if literal(source, c) == Some(U256::from(32)))) =>
                index[x as usize] = true,
            WAdd(a, b) | WSub(a, b) | WMul(a, b) if index[id] => {
                index[a as usize] = true;
                index[b as usize] = true;
            }
            _ => {}
        }
    }
    let mut g = FGraph::over(source.modulus);
    g.tables = source.tables.clone();
    let mut to = Vec::new();
    let mut seen = Vec::new();
    let mut changed = false;
    let mut last = vec![0; source.nodes.len()];
    let mut sites = vec![false; source.loops.len()];
    let mut detached = Vec::new();
    for (id, node) in source.nodes.iter().enumerate() {
        if matches!(node, ALen(_)) { continue; }
        // All projections of a single application observe its inputs once.
        if let Loop(l, _) | WLoop(l, _) | ALoop(l, _) = *node {
            if std::mem::replace(&mut sites[l as usize], true) { continue; }
        }
        for x in source.reads(id as u32) {
            if let AIte(_, a, b) = *node {
                let other = if x == a { b } else { a };
                if matches!(source.nodes[other as usize], ASet(base, ..) if base == x) { continue; }
            }
            last[x as usize] = id;
        }
    }
    for &x in roots { last[x as usize] = source.nodes.len(); }
    let mut owned = own.map(|own| Owned::new(own, source, &last));
    for (id, (&node, index)) in source.nodes.iter().zip(index).enumerate() {
        if let Loop(l, _) | WLoop(l, _) | ALoop(l, _) = node {
            let spec = &source.loops[l as usize];
            if std::mem::take(&mut sites[l as usize]) {
                if let Some(o) = &mut owned {
                    for (k, &a) in spec.ainit.iter().enumerate() {
                        let shared = last[a as usize] > id || spec.ainit.iter().filter(|&&x| x == a || !o.stores[x as usize].is_disjoint(&o.stores[a as usize])).count() > 1
                            || o.shared(a, id);
                        if shared && o.own.below[spec.body as usize].writes.get(k) == Some(&true) || o.renamed(source, id, k, a) {
                            if let Some(copy) = snapshot(&mut g, to[a as usize], true) {
                                detached.push((l as usize, k, copy));
                                o.copies.entry(l).or_default().push(k);
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        let mapped = node.reading(|x| to[x as usize]);
        // The per-node certificate equates failures and arrays too.
        // Its scalar destinations are exactly those of Simplify.scalar.
        // Full unrolling instead checks the complete result by reduction.
        let forwarded = forward.then(|| slot(&g, mapped)).flatten().filter(|&x|
            matches!(g.nodes[x as usize], Num(_) | Word(_) | WVar(_) | Read(_) | AGet(..)
                | WAdd(..) | WSub(..) | WMul(..) | And(..) | Or(..) | Xor(..)
                | WAddMod(..) | WMulMod(..) | WMod(..) | ShlBy(..) | ShrBy(..)));
        let mut copied = false;
        let version = match (node, mapped) {
            (_, AIte(c, x, y)) if x != y => fixed_choice(&mut g, c, x, y).or_else(|| select_store(&mut g, c, x, y)),
            (ASet(old, ..), ASet(a, i, v)) if last[old as usize] > id || owned.as_ref().is_some_and(|o| o.shared(old, id)) => {
                let copy = snapshot(&mut g, a, own.is_some());
                copied = copy.is_some();
                copy.map(|b| g.node(ASet(b, i, v)))
            }
            (_, AGet(a, _) | ALen(a)) => match g.nodes[a as usize] {
                AIte(c, x, y) if x != y && !matches!(g.nodes[x as usize], ASet(b, ..) if b == y)
                    && !matches!(g.nodes[y as usize], ASet(b, ..) if b == x) => {
                    let project = |b| match mapped { AGet(_, i) => AGet(b, i), _ => ALen(b) };
                    let yes = g.node(project(x));
                    let no = g.node(project(y));
                    Some(g.ite(c, yes, no))
                }
                _ => None,
            },
            _ => None,
        };
        if let Some(o) = &mut owned { o.made(source, id, copied); }
        let next = version.or(forwarded).or_else(|| step(&mut g, counter, &seen, mapped, index, unpack, algebra));
        // A loop or call projection can carry a failure. Replacing a
        // total word operation by that projection changes the certificate's
        // failure component. A shift of an unconstrained function argument
        // also cannot justify stripping a high-bit mask on natural numbers.
        let next = next.filter(|&v| !algebra.objects || match (mapped, g.nodes[v as usize]) {
            (And(..), ShrBy(..)) => false,
            (_, WLoop(..) | Loop(..) | ALoop(..)) => false,
            _ => true,
        });
        changed |= next.is_some();
        to.push(next.unwrap_or_else(|| g.node(mapped)));
        while seen.len() < g.nodes.len() {
            seen.push(bits(&g, &seen, g.nodes[seen.len()]));
        }
    }
    if !changed { return (0..source.nodes.len() as u32).collect(); }
    g.loops = source.loops.clone();
    for spec in &mut g.loops {
        for x in spec.init.iter_mut().chain(&mut spec.ainit).chain(&mut spec.count) {
            *x = to[*x as usize];
        }
    }
    for (l, k, copy) in detached { g.loops[l].ainit[k] = copy; }
    if unpack && !algebra.lanes && source.has_arrays() && crowded(&g, roots.iter().map(|&r| to[r as usize])) {
        return rewrite_unit(source, roots, false, forward, own, algebra, counter);
    }
    *source = g;
    to
}

/// Expand a single small, unconditional array loop. Bind the whole
/// previous state before naming any next component. The counter seen by
/// the body is the number of remaining turns, including the current one.
/// Only use reductions that compute by definition in Kernel.evalNode.
pub fn unroll(p: &mut Parsed) -> Option<(u32, String)> {
    unroll_fixed(p, false)
}

/// Opt-in exploration cap, before layout. The caller must charge the
/// linked runtime against the deployment and execution budgets.
pub fn unroll_fixed(p: &mut Parsed, cascade: bool) -> Option<(u32, String)> {
    let [spec] = p.graph.loops.as_slice() else { return None };
    let body = p.bodies.get(spec.body as usize)?;
    if body.ends() || !body.graph.loops.is_empty() || !p.requires.is_empty() || !p.ran.is_empty()
        || spec.ainit.is_empty() || body.next.len() != spec.init.len() || body.anext.len() != spec.ainit.len()
        || !p.graph.tables.is_empty() || !body.graph.tables.is_empty() || !eligible(p) { return None; }
    let n = u32::try_from(literal(&p.graph, spec.count?)?).ok()?;
    let fresh = body.graph.nodes.iter().any(|n| matches!(n, ANew(..)));
    let (max_turns, limit) = if cascade { (64, 512) } else { (4, if fresh { 192 } else { 64 }) };
    if !(2..=max_turns).contains(&n) || p.graph.nodes.len() + body.graph.nodes.len() * n as usize > limit {
        return None;
    }
    let mut g = FGraph::over(p.graph.modulus);
    let add = |g: &mut FGraph, node| {
        if let WSub(a, b) = node {
            if let (Some(x), Some(y)) = (literal(g, a), literal(g, b)) {
                return g.node(Num(x.wrapping_sub(y)));
            }
        }
        if fresh { g.node(node) } else {
            slot_up_to(g, node, if cascade { 64 } else { 8 }).unwrap_or_else(|| g.node(node))
        }
    };
    let mut to = Vec::new();
    let mut state = None;
    for &node in &p.graph.nodes {
        let v = match node {
            ALoop(0, j) | WLoop(0, j) => {
                if state.is_none() {
                    let mut ws: Vec<_> = spec.init.iter().map(|&x| to[x as usize]).collect();
                    let mut arrays: Vec<_> = spec.ainit.iter().map(|&x| to[x as usize]).collect();
                    for r in (1..=n).rev() {
                        ws.push(g.node(Num(U256::from(r))));
                        let mut ids = Vec::new();
                        for &op in &body.graph.nodes {
                            ids.push(match op {
                                WVar(k) => *ws.get(k as usize)?,
                                AVar(k) => *arrays.get(k as usize)?,
                                _ => add(&mut g, op.reading(|x| ids[x as usize])),
                            });
                        }
                        ws = body.next.iter().map(|&x| ids[x as usize]).collect();
                        arrays = body.anext.iter().map(|&x| ids[x as usize]).collect();
                    }
                    state = Some((ws, arrays));
                }
                let (ws, arrays) = state.as_ref()?;
                *(if matches!(node, ALoop(..)) { arrays } else { ws }).get(j as usize)?
            }
            _ => add(&mut g, node.reading(|x| to[x as usize])),
        };
        to.push(v);
    }
    state?;
    for x in &mut p.outputs { *x = to[*x as usize]; }
    p.graph = g;
    p.bodies.clear();
    p.position = (0..p.graph.nodes.len() as u32).map(|i| (i, i)).collect();
    Some((n, format!("UNROLL\n{}", p.graph.to_text(&p.outputs))))
}

/// The sidecar uses the word graph vocabulary. In particular it cannot
/// describe the extra nodes introduced by translating residue operations.
/// Avoid pre-sharing across large trees of choices or across functions:
/// the as-written alternative is important to their stack layout.
pub fn eligible(p: &Parsed) -> bool {
    let arrays = p.graph.needs_regions(&p.bodies);
    std::iter::once(&p.graph).chain(p.bodies.iter().map(|b| &b.graph)).all(|g| {
        // A bounded tree of guarded results can still benefit from
        // removing repeated normalization before region formation.
        let flags = g.nodes.len() <= 512 && g.nodes.iter().any(|n| matches!(n, Eq(a, b)
            if literal(g, *a) == Some(U256::ONE) || literal(g, *b) == Some(U256::ONE)));
        let small = flags || g.nodes.iter().filter(|n| matches!(n, Ite(..))).count() <= 16;
        word_unit(g) && (arrays || (small && !g.loops.iter().any(|l| l.count.is_none())))
    })
}

/// Ordered effects already encode the loops. Large choice trees are
/// ineligible for general pre-sharing, but the modular rules are local.
/// Preserve the order and multiplicity of all effects (including Data).
pub fn ordered_modular(source: &Parsed) -> Option<(Parsed, Vec<u32>, String)> {
    let g = &source.graph;
    if !word_unit(g) || !source.bodies.is_empty() || !g.loops.is_empty() || g.has_arrays()
        || !source.requires.is_empty() || !source.ran.is_empty()
        || (g.held_args.is_empty() && (!g.nodes.iter().any(|n| matches!(n, Effect(crate::graph::Effect::Head, ..)))
            || !g.nodes.iter().any(|n| matches!(n, WMod(..) | WAddMod(..) | WMulMod(..))))) {
        return None;
    }
    let mut to = Vec::with_capacity(g.nodes.len());
    let mut out = g.empty();
    let algebra = Algebra { lazy_mod: true, ..Default::default() };
    let mut changed = false;
    // Discovery and child certificates read the original graph. In
    // this independent caller copy every remaining site is inline, so
    // its literal arguments have the same rules as ordinary constants.
    let caller = !g.held_args.is_empty();
    let mut seen = Vec::new();
    for &node in &g.nodes {
        let next = node.reading(|x| to[x as usize]);
        // Fold only in the caller copy. The child still sees the
        // original parameter. Keep a distinct MAP row at each boundary.
        if caller {
            if let Some(n) = word::fold(&out, next) {
                changed = true;
                to.push(out.nodes.len() as u32);
                out.nodes.push(Num(n));
                continue;
            }
        }
        if caller || matches!(next, WMod(..) | WAddMod(..) | WMulMod(..)) {
            while caller && seen.len() < out.nodes.len() {
                seen.push(bits(&out, &seen, out.nodes[seen.len()]));
            }
            if let Some(id) = step(&mut out, None, &seen, next, false, caller, algebra) {
                changed = true;
                to.push(id);
                continue;
            }
        }
        // Even equal constants can belong to distinct scope boundaries.
        to.push(out.nodes.len() as u32);
        out.nodes.push(next);
    }
    if !changed { return None; }
    let ids = to.iter().map(u32::to_string).collect::<Vec<_>>().join(" ");
    let proof = format!("MAP 0 {ids}\n{}", out.to_text(&[]));
    let mut copy = source.clone();
    copy.position = (0..out.nodes.len() as u32).map(|i| (i, i)).collect();
    copy.graph = out;
    for id in &mut copy.outputs { *id = to[*id as usize]; }
    Some((copy, to, proof))
}

/// One MAP line (source id to intermediate id) followed by the intermediate
/// nodes of each unit. A JOIN line optionally coalesces mapped requirements.
pub fn rewrite(source: &mut Parsed) -> String {
    rewrite_with(source, false)
}

pub fn rewrite_with(source: &mut Parsed, forward: bool) -> String {
    rewrite_inner(source, forward, false, Algebra::default())
}

/// Retry a rejected layout with independent arguments for destructive calls.
pub fn detach(source: &mut Parsed) -> String {
    rewrite_inner(source, false, true, Algebra::default())
}

pub fn rewrite_inner(source: &mut Parsed, forward: bool, detach: bool, algebra: Algebra) -> String {
    rewrite_units(source, forward, detach, algebra, Rewrite::Full)
}

pub fn factor(source: &mut Parsed) -> String {
    if !can_factor(source) { return String::new(); }
    rewrite_units(source, false, false, Algebra::default(), Rewrite::Factor)
}

// Split layouts can benefit from scalar rewrites without changing
// ownership of arrays or materializing snapshots in the hot path.
pub fn products(source: &mut Parsed, strides: bool) -> String {
    // A stride certificate always starts with a MAP, even if every
    // product in the source has a non-power-of-two coefficient.
    let algebra = Algebra { reduce: strides, ..Default::default() };
    let mut proof = rewrite_units(source, false, false, algebra, Rewrite::Products);
    if strides {
        if let Some(edit) = expand::strides(source) {
            proof += "STRIDE\n";
            proof += &edit;
        }
    }
    proof
}

enum Rewrite { Full, Factor, Products }

fn join_guards(g: &mut FGraph, i: u32, j: u32) -> u32 {
    let mut failure = |x| match g.nodes[x as usize] {
        IsZero(a) => a,
        _ => g.node(IsZero(x)),
    };
    let a = failure(i);
    let b = failure(j);
    // The high half already guards against overflow of the double.
    if let (Or(high, _), Lt(doubled, y)) = (g.nodes[a as usize], g.nodes[b as usize]) {
        if matches!(g.nodes[high as usize], ShrBy(k,x) if x == y && shift(g,k) == Some(128))
            && matches!(g.nodes[doubled as usize], ShlBy(k,x) if x == y && shift(g,k) == Some(1)) {
            return i;
        }
    }
    let bad = g.node(Or(a, b));
    g.node(IsZero(bad))
}

/// Requirements are ordered separately from the total scalar graph.
/// Each run marker is a barrier, even when it is conditional. Do not
/// speculate array operations, precompiles or hashes on a failure path.
fn coalesce(g: &mut FGraph, reqs: &mut Vec<Requirement>, runs: &mut [&mut usize], to: &mut [u32]) -> Vec<u32> {
    // An ordered guard is an Effect in the predecessor chain. Never move
    // a separate requirement across a frame effect, even if it is cheap.
    if reqs.len() < 2 || g.has_arrays() || g.nodes.iter().any(|n| matches!(n, Effect(..) | Hash(..) | HashOf(..))) {
        return vec![];
    }
    // Once a product is known nonzero, testing either factor cannot
    // revert. Drop only these unreachable failures before forming runs.
    let mut factors = HashSet::new();
    let mut run = 0;
    let mut kept = 0;
    let before = reqs.len();
    let mut index = 0;
    reqs.retain(|(guard, _, _)| {
        while runs.get(run).is_some_and(|p| **p == index) {
            *runs[run] = kept;
            run += 1;
            factors.clear();
        }
        index += 1;
        if factors.contains(guard) { return false; }
        if let WMul(a, b) = g.nodes[*guard as usize] { factors.extend([a, b]); }
        kept += 1;
        true
    });
    for pos in &mut runs[run..] { **pos = kept; }
    let mut merge = vec![false; reqs.len()];
    // Keep cheap ABI equality checks short-circuiting. A bad selector,
    // length or packed header should not trigger later calldata reads.
    let header = |x: u32| match g.nodes[x as usize] {
        Size | Word(_) => true,
        ShrBy(_, w) => matches!(g.nodes[w as usize], Word(_)),
        _ => false,
    };
    let mergeable = |guard: u32| match g.nodes[guard as usize] {
        Eq(a, b) => !(header(a) && literal(g, b).is_some() || header(b) && literal(g, a).is_some()),
        // Do not force both branches' live values onto the stack at a join.
        Ite(..) => false,
        // A standalone nonpayable check already lowers to CALLVALUE/JUMPI.
        // Keep it separate so dispatch retains that short form.
        IsZero(x) => !matches!(g.nodes[x as usize], Value),
        _ => true,
    };
    for (i, pair) in reqs.windows(2).enumerate() {
        merge[i + 1] = pair[0].1 == pair[1].1 && pair[0].2 == pair[1].2
            && pair.iter().all(|r| mergeable(r.0));
    }
    for pos in runs.iter() {
        if let Some(m) = merge.get_mut(**pos) { *m = false; }
    }
    if !merge.contains(&true) { return if kept < before { vec![0] } else { vec![] }; }
    let mut dst = FGraph::over(g.modulus);
    let mut ids = Vec::with_capacity(g.nodes.len());
    let mut edits = Vec::new();
    let mut out: Vec<Requirement> = Vec::new();
    let mut run = 0;
    for (i, (guard, data, args)) in reqs.drain(..).enumerate() {
        while runs.get(run).is_some_and(|p| **p == i) {
            *runs[run] = out.len();
            run += 1;
        }
        // Materialize guards before any later call can fail.
        while ids.len() <= guard as usize {
            ids.push(dst.node(g.nodes[ids.len()].reading(|x| ids[x as usize])));
        }
        let guard = ids[guard as usize];
        if merge[i] {
            let prev = &mut out.last_mut().unwrap().0;
            *prev = join_guards(&mut dst, *prev, guard);
            edits.resize(i + run - 1, 0);
            edits.push(*prev + 1);
        } else {
            out.push((guard, data, args));
        }
    }
    for pos in &mut runs[run..] { **pos = out.len(); }
    for op in &g.nodes[ids.len()..] {
        ids.push(dst.node(op.reading(|x| ids[x as usize])));
    }
    dst.tables = std::mem::take(&mut g.tables);
    dst.loops = std::mem::take(&mut g.loops);
    for lp in &mut dst.loops {
        for x in lp.init.iter_mut().chain(&mut lp.ainit).chain(&mut lp.count) { *x = ids[*x as usize]; }
    }
    for x in to { *x = ids[*x as usize]; }
    for (_, _, args) in &mut out {
        for x in args { *x = ids[*x as usize]; }
    }
    *g = dst;
    *reqs = out;
    edits
}

fn rewrite_units(source: &mut Parsed, forward: bool, detach: bool, algebra: Algebra, mode: Rewrite) -> String {
    let mut changed = false;
    let mut witness = String::new();
    let uses = if detach { crate::arrays::uses(&source.bodies) } else { Vec::new() };
    // Rewrite.allowed must hold at every use of a bounded body.
    let mut counters = vec![None];
    counters.extend(source.bodies.iter().map(|b| Some(b.next.len() as u32)));
    for g in std::iter::once(&source.graph).chain(source.bodies.iter().map(|b| &b.graph)) {
        for lp in &g.loops {
            if !lp.count.is_some_and(|x| count_word(g, x)) {
                counters[lp.body as usize + 1] = None;
            }
        }
    }
    let bodies = if detach { source.bodies.clone() } else { Vec::new() };
    let mut run = |id: usize, g: &mut FGraph, roots: Vec<u32>, reqs: &mut Vec<Requirement>, runs: &mut [&mut usize]| {
        let old = g.nodes.clone();
        let mut to = match mode {
            Rewrite::Products => {
                let mut map: Vec<_> = (0..g.nodes.len() as u32).collect();
                crate::arrays::reduce_products(g, &mut map);
                map
            }
            Rewrite::Factor => factor_unit(g, &roots),
            Rewrite::Full => {
                let own = detach.then(|| Own { body: id.checked_sub(1).map(|b| &bodies[b]), below: &uses });
                rewrite_unit(g, &roots, true, forward, own, algebra, counters[id])
            }
        };
        if id == 0 && matches!(mode, Rewrite::Full) {
            let ends: Vec<_> = roots.iter().map(|&x| to[x as usize]).collect();
            crate::arrays::reuse_prefixes(g, &ends, &mut to);
        }
        for (guard, _, args) in &mut *reqs {
            *guard = to[*guard as usize];
            for x in args { *x = to[*x as usize]; }
        }
        let edits = if matches!(mode, Rewrite::Full) { coalesce(g, reqs, runs, &mut to) } else { Vec::new() };
        changed |= !edits.is_empty() || g.nodes != old || to.iter().enumerate().any(|(i, &x)| x as usize != i);
        let ids = to.iter().map(u32::to_string).collect::<Vec<_>>().join(" ");
        witness += &format!("MAP {id} {ids}\n");
        if !edits.is_empty() {
            witness += &format!("JOIN {}\n", edits.iter().map(u32::to_string).collect::<Vec<_>>().join(" "));
        }
        witness += g.to_text(&[]).trim_end();
        witness.push('\n');
        to
    };
    let roots = source.outputs.iter().copied().chain(source.requires.iter().flat_map(|r| std::iter::once(r.0).chain(r.2.iter().copied()))).collect();
    let to = run(0, &mut source.graph, roots, &mut source.requires,
        &mut source.ran.iter_mut().map(|r| &mut r.0).collect::<Vec<_>>());
    for x in source.outputs.iter_mut() {
        *x = to[*x as usize];
    }
    for (_, x, guard) in &mut source.ran {
        *x = to[*x as usize];
        *guard = guard.map(|i| to[i as usize]);
    }
    source.position = (0..source.graph.nodes.len() as u32).map(|i| (i, i)).collect();
    for (b, body) in source.bodies.iter_mut().enumerate() {
        let roots = body.next.iter().chain(&body.anext).copied().chain(body.stop).chain(body.requires.iter().flat_map(|r| std::iter::once(r.0).chain(r.2.iter().copied()))).collect();
        let to = run(b + 1, &mut body.graph, roots, &mut body.requires,
            &mut body.ran.iter_mut().map(|r| &mut r.0).collect::<Vec<_>>());
        for x in body.next.iter_mut().chain(&mut body.anext).chain(&mut body.stop).chain(body.ran.iter_mut().map(|r| &mut r.1)) {
            *x = to[*x as usize];
        }
    }
    if changed || algebra.reduce {
        // Hints refer to the original effect and literal rows only.
        source.graph.held_args.clear();
        witness
    } else { String::new() }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::parse;

    #[test]
    fn held_sites_match_on_source_but_inline_products_and_reductions_still_fold() {
        let text = "W 0\nU ff\nD 0 1\nU 101\nwmod 2 3\nU 2\nwmul 2 5\nwmod 6 3\n\
            effect Carry - 4\neffect Head 8 8\neffect Return 9 7\nO 10\n";
        let mut p = parse(&format!("{text}PROC HELD 3 4 0 5\nPROC HELD 3 4 0 5\n\
            PROC HELD 3 4 1 99\nPROC HELD 0 0 0 -1\nPROC HELD 1 2 3\n"));
        assert_eq!(p.graph.nodes, parse(text).graph.nodes);
        assert_eq!(p.graph.held_args.len(), 1);
        assert!(eligible(&p));
        let (mid, to, _) = ordered_modular(&p).unwrap();
        assert_eq!(to[4], to[2]);
        assert!(mid.graph.held_args.is_empty());
        assert!(matches!(mid.graph.nodes[to[6] as usize], ShlBy(_, x) if x == to[2]));
        assert_eq!(p.graph.nodes[6], WMul(2, 5));
        assert!(!rewrite(&mut p).is_empty());
        assert!(p.graph.held_args.is_empty());

        let text = "W 0\nU ff\nD 0 1\nU 2\nwmul 2 3\nU 4\nwmul 2 5\nU 101\nwmod 2 7\n\
            effect Return - 4 6 8\nO 9\nPROC HELD 7 0 0 3\nPROC HELD 8 1 0 7\n";
        let p = parse(text);
        let (mid, to, _) = ordered_modular(&p).unwrap();
        for i in [4, 6] {
            assert!(matches!(mid.graph.nodes[to[i] as usize], ShlBy(_, x) if x == to[2]));
        }
        assert_eq!(to[8], to[2]);
    }

    #[test]
    fn inline_literal_cones_fold_with_a_complete_source_map() {
        let p = parse("U f6\nU 7\nwadd 0 1\nU 3\nshrby 3 2\nshlby 3 4\nwsub 5 1\n\
            effect Return - 4 6\nO 7\nPROC HELD 0 0 0 0\n");
        let (mid, to, proof) = ordered_modular(&p).unwrap();
        assert_eq!(p.graph.nodes[2], WAdd(0, 1));
        assert_eq!(to, (0..8).collect::<Vec<_>>());
        assert_eq!(mid.graph.nodes[4], Num(U256::from(31)));
        assert_eq!(mid.graph.nodes[6], Num(U256::from(241)));
        assert!(proof.starts_with("MAP 0 0 1 2 3 4 5 6 7\n"));
    }

    #[test]
    fn large_ordered_choices_only_rewrite_modular_operations() {
        let text = "W 0\nU ff\nD 0 1\nU 101\nwmod 2 3\nwadd 4 2\nwmod 5 3\nwmulmod 6 2 3\n\
            effect Carry - 4\neffect Head 8 8\n".to_string() + &"T 2 2 2\n".repeat(17)
            + "effect Return 9 7\nO 27\n";
        let p = parse(&text);
        assert!(!eligible(&p));
        let (mid, to, proof) = ordered_modular(&p).unwrap();
        assert!(proof.starts_with("MAP 0 "));
        let at = |i: usize| mid.graph.nodes[to[i] as usize];
        assert_eq!(to[4], to[2]);
        assert_eq!(at(6), WAddMod(to[2], to[2], to[3]));
        let WMulMod(x, _, _) = at(7) else { panic!("missing reducing use") };
        assert_eq!(mid.graph.nodes[x as usize], WAdd(to[2], to[2]));
        assert_eq!(mid.outputs, [to[27]]);
        for i in 8..28 {
            assert_eq!(at(i), p.graph.nodes[i].reading(|j| to[j as usize]));
        }
    }

    #[test]
    fn guarded_subtraction_needs_a_word_modulus() {
        let mut g = FGraph::over(U256::ZERO);
        let a = g.node(WVar(1));
        let zero = g.node(IsZero(a));
        let nonzero = g.node(IsZero(zero));
        for modulus in [WVar(0), Word(0)] {
            let m = g.node(modulus);
            let diff = g.node(WSub(m, a));
            for (p, q) in [(nonzero, diff), (diff, nonzero)] {
                let product = g.node(WMul(p, q));
                assert_eq!(unreduced(&g, product, m), if modulus == WVar(0) { product } else { diff });
            }
        }
    }

    #[test]
    fn scalar_layout_shifts_powers_on_either_side() {
        for k in 1..256 {
            let power = U256::ONE << k;
            for args in ["0 1", "1 0"] {
                let mut p = parse(&format!("W 0\nU {power:x}\nwmul {args}\nO 2\n"));
                assert!(products(&mut p, false).starts_with("MAP 0 "));
                let ShlBy(n, x) = p.graph.nodes[p.outputs[0] as usize] else { panic!("missing shift") };
                assert_eq!(literal(&p.graph, n), Some(U256::from(k)));
                assert_eq!(p.graph.nodes[x as usize], Word(0));
            }
        }
    }

    #[test]
    fn reverse_index_requires_a_bounded_counter() {
        // arity - 1 - i, where i = arity - remaining.
        let body = "B\nWV 0\nU 1\nWV 1\nwsub 0 1\nwsub 0 2\nwsub 3 4\nN 5\n";
        for (count, bounded) in [("W 0", true), ("WV 0", false)] {
            let mut p = parse(&format!("{body}B\n{count}\nWL 0 0 0 0\nN 1\nW 0\nwcall 1 0 0\nO 1\n"));
            rewrite(&mut p);
            let b = &p.bodies[0];
            let nodes = &b.graph.nodes;
            let WSub(a, c) = nodes[b.next[0] as usize] else { panic!("missing index") };
            if bounded {
                assert_eq!((nodes[a as usize], nodes[c as usize]), (WVar(1), Num(U256::ONE)));
            } else {
                assert!(matches!((nodes[a as usize], nodes[c as usize]), (WSub(..), WSub(..))));
            }
        }
    }

    #[test]
    fn scaled_differences_can_use_shift_bounds() {
        let mut p = parse("W 0\nW 32\nwsub 0 1\nU 8\nwmul 3 2\nU 0\nanew 3 5\naget 6 4\nO 7\n");
        let to = unit(&mut p.graph, &p.outputs, true, false, Algebra { reduce: true, ..Algebra::default() });
        let ShlBy(k, x) = p.graph.nodes[to[4] as usize] else { panic!("expected a shift") };
        assert_eq!(literal(&p.graph, k), Some(U256::from(3)));
        assert_eq!(x, to[2]);
    }

    #[test]
    fn complement_requires_two_distinct_in_range_extractions() {
        let first = "W 0\nU f\nU fc\nshrby 2 0\nD 3 1\nwsub 1 4\n";
        let graph = format!("{first}U f8\nshrby 6 0\nD 7 1\nwsub 1 8\nO 5 9\n");
        for text in [
            format!("{first}O 5 5\n"),
            graph.replace("U f8", "U fc"),
            graph.replace("U f8", "U fd"),
            graph.replace("U f\n", "U e\n"),
        ] {
            assert!(factor(&mut parse(&text)).is_empty());
        }
        let mut dead = parse(&graph.replace("O 5 9", "O 5"));
        factor(&mut dead);
        assert!(!dead.graph.nodes.iter().any(|n| matches!(n, Not(_))));
        for shift in ["0", "f8"] {
            let mut p = parse(&graph.replace("U f8", &format!("U {shift}")));
            let before = p.clone();
            assert!(!factor(&mut p).is_empty());
            assert_eq!(p.graph.nodes.iter().filter(|n| matches!(n, Not(_))).count(), 1);
            for &id in &p.outputs {
                assert!(matches!(p.graph.nodes[id as usize], And(..)));
            }
            for x in [U256::ZERO, U256::MAX, U256::from(0x1234), U256::ONE << 255] {
                let eval = |p: &Parsed| {
                    let values = p.graph.eval(&x.to_be_bytes::<32>());
                    p.outputs.iter().map(|&i| values[i as usize]).collect::<Vec<_>>()
                };
                assert_eq!(eval(&before), eval(&p));
            }
        }
    }

    #[test]
    fn zero_add_or_and_equality() {
        let (g, t) = checked("W 0\nU 0\nwadd 0 1\nor 1 0\nE 0 1\nwadd 1 0\nor 0 1\nE 1 0\nO 2 3 4 5 6 7\n");
        for i in [2, 3, 5, 6] { assert_eq!(t[i], t[0]); }
        for i in [4, 7] { assert_eq!(g.nodes[t[i] as usize], IsZero(t[0])); }
    }

    #[test]
    fn xor_drops_only_zero_on_either_side() {
        let (g, t) = checked("W 0\nU 0\nxor 0 1\nxor 1 0\nW 32\nxor 2 4\nO 2 3 5\n");
        assert_eq!((t[2], t[3]), (t[0], t[0]));
        assert_eq!(g.nodes[t[5] as usize], Xor(t[0], t[4]));
    }

    #[test]
    fn hash_overlay_requires_a_single_changed_byte_in_the_span() {
        let graph = "U 0\nU 100\nhash 0:0:32\nhash 1:0:32\nO 2 3\n";
        let mut p = parse(graph);
        assert!(!factor(&mut p).is_empty());
        let HashOf(parts) = p.graph.nodes[p.outputs[1] as usize] else { panic!() };
        assert_eq!(parts.cuts(), [(0, 30), (31, 1), (31, 1)]);
        assert_eq!(literal(&p.graph, parts.words()[1]), Some(U256::ONE));
        assert_eq!(parts.words()[0], parts.words()[2]);
        for text in [graph.replace("100", "101"), graph.replace(":32", ":30")] {
            assert!(factor(&mut parse(&text)).is_empty());
        }
    }

    #[test]
    fn object_rewrites_preserve_call_failure_and_unbounded_shift_masks() {
        let mut p = parse("B\nWV 0\nN 0\nW 4\nwcall 0 0 0\nU 0\nshrby 2 1\nU c0\nshrby 4 1\nU ffffffffffffffff\nD 5 6\nO 3 7\n");
        rewrite_inner(&mut p, false, false, Algebra { objects: true, lanes: true, ..Default::default() });
        assert!(matches!(p.graph.nodes[p.outputs[0] as usize], ShrBy(..)));
        assert!(matches!(p.graph.nodes[p.outputs[1] as usize], And(..)));
    }

    #[test]
    fn store_choice_only_merges_matching_snapshots() {
        let mut p = parse("W 4\nU 0\nU 1\nanew 2 1\nW 36\nW 68\naset 3 1 4\naset 3 1 5\nO 0\n");
        let g = &mut p.graph;
        let other = g.node(ANew(2, 4));
        let copy = g.node(AIte(2, 3, other));
        let maybe = g.node(AIte(0, 3, other));
        let detached = g.node(ASet(copy, 1, 4));
        for yes in [6, detached] {
            let result = select_store(g, 0, yes, 7).unwrap();
            let ASet(3, 1, choice) = g.nodes[result as usize] else { panic!("wrong store") };
            assert_eq!(g.nodes[choice as usize], Ite(0, 4, 5));
        }
        for store in [ASet(3, 2, 4), ASet(other, 1, 4), ASet(maybe, 1, 4)] {
            let bad = g.node(store);
            assert_eq!(select_store(g, 0, bad, 7), None);
        }
    }

    #[test]
    fn literal_size_and_reads_fold_without_truncating_large_indices() {
        let mut p = parse(&format!("alit b c\nalen 0\nU 1\naget 0 2\nU 2\naget 0 4\nU {:x}\naget 0 6\nO 1 3 5 7\n", U256::MAX));
        assert!(!rewrite(&mut p).is_empty());
        for (&x, n) in p.outputs.iter().zip([2, 12, 0, 0]) {
            assert_eq!(p.graph.nodes[x as usize], Num(U256::from(n)));
        }
    }

    #[test]
    fn dynamic_empty_lookup_folds_to_zero() {
        let mut p = parse("alit\nW 4\naget 0 1\nO 2\n");
        assert!(!rewrite(&mut p).is_empty());
        assert_eq!(p.graph.nodes[p.outputs[0] as usize], Num(U256::ZERO));
    }

    #[test]
    fn slots_follow_versions_and_respect_bounds_and_unknown_writes() {
        let p = parse("U 2\nU 0\nanew 0 1\nU 1\nW 4\naset 2 3 4\nW 36\naset 5 3 6\naset 7 4 6\nO 4\n");
        let g = &p.graph;
        assert_eq!(slot(g, AGet(7, 3)), Some(6));
        assert_eq!(slot(g, AGet(5, 3)), Some(4));
        assert_eq!(slot(g, AGet(7, 1)), Some(1));
        assert_eq!(slot(g, AGet(7, 0)), None);
        assert_eq!(slot(g, AGet(7, 4)), None);
        assert_eq!(slot(g, AGet(8, 3)), None);
    }

    #[test]
    fn snapshot_only_for_a_live_old_version() {
        let start = "U 3\nU 0\nanew 0 1\nW 4\nW 36\naset 2 3 4\naset 5 1 3\n";
        for (read, expected) in [("alen 5", 1), ("aget 5 3", 2), ("aget 6 3", 1)] {
            let mut p = parse(&format!("{start}{read}\naget 6 1\nO 7 8\n"));
            rewrite(&mut p);
            assert_eq!(p.graph.nodes.iter().filter(|op| matches!(op, ANew(..))).count(), expected);
        }
    }

    #[test]
    fn destructive_loop_detaches_only_with_a_later_reader() {
        let prefix = "B\nWV 0\nAV 0\nWV 1\nwsub 0 2\naset 1 3 2\nAN 4\nN 0\nU 3\nU 0\nanew 0 1\nXL 0 0 a 0 0 | 2\n";
        for (a, expected) in [(2, 2), (3, 1)] {
            let mut p = parse(&format!("{prefix}aget {a} 1\naget 3 1\nO 4 5\n"));
            detach(&mut p);
            assert_eq!(p.graph.nodes.iter().filter(|n| matches!(n, ANew(..))).count(), expected);
        }
    }

    #[test]
    fn a_call_that_returns_its_argument_is_given_a_copy_if_both_are_used() {
        let text = |read: &str| format!("B\nAV 0\nU 0\naget 0 1\nAN 0\nN 2\nW 0\nU 0\nU 4\nanew 2 1\naset 3 0 2\nxcall 0 a 0 | 4\nxcall 0 w 0 | 4\naset 5 0 0\naget 7 1\n{read}\nO 8 6 9\n");
        for (read, copied) in [("aget 4 0", true), ("aget 7 0", false)] {
            let mut p = parse(&text(read));
            detach(&mut p);
            let ASet(result, ..) = p.graph.nodes.iter().copied().rfind(|n| matches!(n, ASet(..))).unwrap() else { unreachable!() };
            let ALoop(l, 0) = p.graph.nodes[result as usize] else { panic!("the write makes a copy") };
            let AGet(last, _) = p.graph.nodes[p.outputs[2] as usize] else { panic!("no read") };
            assert_eq!(p.graph.loops[l as usize].ainit[0] != last && last != result, true);
            assert_eq!(p.graph.nodes.iter().filter(|n| matches!(n, ANew(..))).count(), 1 + usize::from(copied));
            crate::arrays::flatten(&p.graph, &p.bodies, &p.requires).unwrap();
        }
    }

    #[test]
    fn long_live_versions_copy_once_without_dropping_a_store() {
        let mut text = String::from("U 40\nU 0\nanew 0 1\nW 4\nW 36\n");
        let mut a = 2;
        for id in 5..38 {
            text += &format!("aset {a} 3 4\n");
            a = id;
        }
        for (old, copies) in [(37, 1), (38, 0)] {
            let mut p = parse(&format!("{text}aset {a} 1 3\naget {old} 3\naget 38 1\nO 39 40\n"));
            rewrite(&mut p);
            let flat = crate::arrays::flatten(&p.graph, &p.bodies, &p.requires).unwrap();
            assert_eq!(flat.graph.nodes.iter().filter(|n| matches!(n, MemCopy(..))).count(), copies);
            if copies != 0 {
                let AGet(source, _) = p.graph.nodes[p.outputs[0] as usize] else { panic!() };
                assert!(p.graph.nodes.iter().any(|n| matches!(*n, AIte(_, src, _) if src == source)));
            }
        }
    }

    #[test]
    fn snapshot_of_a_loop_result_keeps_the_source_and_copies_its_actual_size() {
        let mut p = parse("B\nWV 0\nAV 0\nWV 1\nwsub 0 2\naset 1 3 2\nAN 4\nN 0\nU 3\nU 0\nanew 0 1\nXL 0 0 a 0 0 | 2\naset 3 1 0\naget 3 1\naget 4 1\nO 5 6\n");
        rewrite(&mut p);
        let nodes = &p.graph.nodes;
        let Some(&AIte(t, a, b)) = nodes.iter().find(|op| matches!(op, AIte(..))) else { panic!("missing snapshot") };
        assert_eq!(nodes[t as usize], Num(U256::ONE));
        assert!(matches!(nodes[a as usize], ALoop(..)));
        assert!(matches!(nodes[b as usize], ANew(n, _) if nodes[n as usize] == ALen(a)));
    }

    #[test]
    fn unroll_respects_the_countdown_and_does_not_speculate_stops() {
        let graph = "B\nWV 0\nAV 0\nWV 1\nwsub 0 2\naset 1 3 2\nAN 4\nN 0\nU 3\nU 0\nanew 0 1\nXL 0 0 a 0 0 | 2\naget 3 1\nO 4\n";
        let mut p = parse(graph);
        assert_eq!(unroll(&mut p).unwrap().0, 3);
        assert_eq!(literal(&p.graph, p.outputs[0]), Some(U256::from(3)));
        for count in [0, 1, 5] {
            assert!(unroll(&mut parse(&graph.replace("U 3", &format!("U {count}")))).is_none());
        }
        let mut wide = parse(&graph.replace("U 3", "U 10"));
        assert_eq!(unroll_fixed(&mut wide, true).unwrap().0, 16);
        assert_eq!(literal(&wide.graph, wide.outputs[0]), Some(U256::from(16)));
        assert!(unroll_fixed(&mut parse(&graph.replace("U 3", "U 41")), true).is_none());
        let mut p = parse(graph);
        p.bodies[0].stop = Some(2);
        assert!(unroll_fixed(&mut p, true).is_none());
        assert!(unroll(&mut p).is_none());
    }

    // Compare every intermediate, including nodes no end still reads.
    fn checked(text: &str) -> (FGraph, Vec<u32>) {
        checked_with(text, Algebra::default())
    }

    fn checked_with(text: &str, algebra: Algebra) -> (FGraph, Vec<u32>) {
        let mut p = parse(text);
        let before = p.graph.clone();
        let to = unit(&mut p.graph, &p.outputs, true, false, algebra);
        for x in [U256::ZERO, U256::ONE, U256::MAX, U256::from(0x1234)] {
            for y in [U256::MAX, U256::from(0xabcd), U256::ZERO] {
                for m in [U256::ZERO, U256::ONE, U256::from(13), U256::MAX] {
                    let data = [x, y, m].map(|v| v.to_be_bytes::<32>()).concat();
                    let new = p.graph.eval(&data);
                    assert_eq!(before.eval(&data), to.iter().map(|&i| new[i as usize]).collect::<Vec<_>>());
                }
            }
        }
        (p.graph, to)
    }

    #[test]
    fn checked_square_uses_the_high_half_only_for_equal_operands() {
        let src = "W 0\nW 32\nwmul 0 0\nZ 0\nZ 3\nwdiv 2 0\nE 5 0\nZ 6\nD 4 7\nZ 8\nO 9\n";
        let (g, t) = checked(src);
        let IsZero(high) = g.nodes[t[9] as usize] else { panic!() };
        let ShrBy(k, y) = g.nodes[high as usize] else { panic!() };
        assert_eq!((shift(&g, k), y), (Some(128), t[0]));
        let limit = U256::ONE << 128;
        for x in [limit - U256::ONE, limit, U256::MAX] {
            assert_eq!(g.eval(&x.to_be_bytes::<32>())[t[9] as usize], U256::from(x < limit));
        }
        let (other, _) = checked(&src.replace("wmul 0 0", "wmul 0 1").replace("E 5 0", "E 5 1"));
        assert!(!other.nodes.iter().any(|n| matches!(n, ShrBy(..))));
    }

    #[test]
    fn joins_keep_payload_arguments_and_call_order() {
        let mut p = parse("W 0\nW 32\nW 64\nO 0\n");
        let req = |i, code, arg| (i, vec![code], vec![arg]);
        p.requires = vec![req(0,17,0), req(1,17,0), req(2,17,0), req(1,17,1), req(0,18,1), req(1,17,1)];
        p.ran = vec![(2, 0, None), (2, 1, Some(2)), (6, 2, None)];
        assert!(rewrite(&mut p).contains("JOIN "));
        assert_eq!(p.ran.iter().map(|r| r.0).collect::<Vec<_>>(), [1,1,5]);
        assert_eq!(p.requires.len(), 5);
        assert_eq!(p.requires[0].2, p.requires[1].2);
        assert_ne!(p.requires[1].2, p.requires[2].2);
        assert_eq!(p.requires[3].1, [18]);
    }

    #[test]
    fn checked_product_implies_factors_only_after_its_guard() {
        let mut p = parse("W 0\nW 32\nwmul 0 1\nO 2\n");
        p.requires = vec![(0,vec![1],vec![]), (2,vec![2],vec![]), (1,vec![3],vec![])];
        rewrite(&mut p);
        assert_eq!(p.requires.len(), 2);
        assert_eq!(p.requires[0].1, [1]);
        assert_eq!(p.requires[1].1, [2]);
    }

    #[test]
    fn unit_distance_does_not_wrap_across_word_endpoints() {
        let (g, t) = checked("W 0\nW 32\nS 0 1\nwsub 1 0\nwsub 0 1\nT 2 3 4\nU 2\nS 5 6\nO 7\n");
        let Lt(sum, _) = g.nodes[t[7] as usize] else { panic!() };
        assert!(matches!(g.nodes[sum as usize], WAdd(..)));
    }

    #[test]
    fn loop_projection_keeps_its_word_wrap() {
        let mut p = parse("B\nWV 0\nN 0\nW 4\nU 2\nWL 0 1 0 0\nU 0\nwadd 2 3\nO 4\n");
        let to = unit(&mut p.graph, &p.outputs, true, false, Algebra::default());
        assert_ne!(to[2], to[4]);
    }

    #[test]
    fn boolean_normalization_requires_a_flag() {
        let (_, t) = checked("W 0\nW 32\nU 1\nE 0 1\nZ 3\nE 4 2\nZ 5\nS 1 0\nE 2 7\nE 0 2\nZ 0\nZ 10\nO 6 8 9 11\n");
        assert_eq!((t[5], t[6], t[8]), (t[4], t[3], t[7]));
        assert_ne!(t[9], t[0]);
        assert_ne!(t[11], t[0]);
    }

    #[test]
    fn zero_tests_and_bounded_addmod_preserve_words() {
        let (g, t) = checked("W 0\nU 0\nE 0 1\nE 1 0\nZ 2\nZ 4\nW 32\nU 1f\nD 0 7\nD 6 7\nwadd 8 9\nW 64\nwmod 10 11\nwadd 0 6\nwmod 13 11\nO 2 3 4 5 12 14\n");
        assert_eq!(g.nodes[t[2] as usize], IsZero(t[0]));
        assert_eq!((t[3], t[5]), (t[2], t[2]));
        assert_ne!(t[2], t[4]);
        assert_eq!(g.nodes[t[12] as usize], WAddMod(t[8], t[9], t[11]));
        assert_eq!(g.nodes[t[14] as usize], WMod(t[13], t[11]));
    }

    #[test]
    fn read_offsets_only_protect_the_copy_stride() {
        let mut p = parse("W 0\nU 2\nwmul 1 0\nread 2\nU 20\nwmul 4 0\nU 0\nwadd 6 5\nread 7\nO 3 8\n");
        let t = unit(&mut p.graph, &p.outputs, true, false, Algebra::default());
        assert!(matches!(p.graph.nodes[t[2] as usize], ShlBy(..)));
        assert_eq!(p.graph.nodes[t[7] as usize], WAdd(t[6], t[5]));
    }

    #[test]
    fn unchanged_words_need_no_rewrite_and_residues_are_excluded() {
        let mut p = parse("W 0\nW 32\nwadd 0 1\nO 2\n");
        assert!(eligible(&p));
        assert!(rewrite(&mut p).is_empty());
        p.graph.nodes[2] = Add(0, 1);
        assert!(!eligible(&p));
    }

    #[test]
    fn identities_and_doubling_hold_across_word_wrap() {
        // Arrange, Act
        let (g, t) = checked("W 0\nU 0\nU 1\nU 2\nshlby 1 0\nshrby 1 4\nwmul 2 5\nwadd 1 6\nwsub 7 1\nwmul 3 8\nwadd 0 0\nW 32\nwsub 0 11\nwsub 0 2\nwsub 12 13\nO 9 10 14\n");
        // Assert
        assert_eq!(&t[4..9], &[t[0]; 5]);
        assert_eq!(t[9], t[10]);
        assert_eq!(g.nodes[t[9] as usize], ShlBy(t[2], t[0]));
        assert_eq!(g.nodes[t[14] as usize], WSub(t[2], t[11]));
    }

    #[test]
    fn delay_uses_a_proved_endpoint_and_keeps_observed_residues() {
        let text = "W 0\nW 32\nU ff\nD 0 2\nD 1 2\nU 61\nwmulmod 3 4 5\nwmulmod 4 4 5\nwaddmod 6 7 5\nwaddmod 8 6 5\nwaddmod 6 7 2\nwmulmod 0 1 5\nwaddmod 11 6 5\nO 6 9 10 12\n";
        let (g, t) = checked_with(text, Algebra { lazy_mod: true, lanes: false, ..Default::default() });
        let at = |i: usize| g.nodes[t[i] as usize];
        assert_eq!(at(6), WMulMod(t[3], t[4], t[5]));
        let WAddMod(a, b, _) = at(8) else { panic!() };
        assert_eq!(g.nodes[a as usize], WMul(t[3], t[4]));
        assert_eq!(g.nodes[b as usize], WMul(t[4], t[4]));
        let WAddMod(sum, _, _) = at(9) else { panic!() };
        assert_eq!(g.nodes[sum as usize], WAdd(a, b));
        assert_eq!(at(10), WAddMod(t[6], t[7], t[2]));
        assert_eq!(at(12), WAddMod(t[11], a, t[5]));
    }

    #[test]
    fn mask_and_modulus_require_different_strict_endpoints() {
        let text = "W 0\nW 32\nU 7f\nU ff\nU fe\nD 0 2\nD 1 2\nwadd 5 6\nD 7 3\nwmod 7 3\nwmod 7 4\nD 7 2\nO 8 9 10 11\n";
        let (_, t) = checked_with(text, Algebra { lazy_mod: true, lanes: true, ..Default::default() });
        assert_eq!(t[7], t[8]);
        assert_eq!(t[7], t[9]);
        assert_ne!(t[7], t[10]);
        assert_ne!(t[7], t[11]);
    }

    #[test]
    fn only_reductions_with_the_same_modulus_disappear() {
        // Arrange, Act
        let (g, t) = checked("W 0\nW 32\nW 64\nU 1\nwmulmod 0 3 2\nwmod 1 2\nwaddmod 4 5 2\nwmulmod 5 4 2\nwmod 6 2\nwmulmod 4 5 3\nZ 0\nZ 10\nwsub 2 0\nwmul 11 12\nwmulmod 13 1 2\nO 4 6 7 8 9 14\n");
        // Assert
        let at = |i: usize| g.nodes[t[i] as usize];
        assert_eq!(at(4), WMod(t[0], t[2]));
        assert_eq!(at(6), WAddMod(t[0], t[1], t[2]));
        assert_eq!(at(7), WMulMod(t[1], t[0], t[2]));
        assert_eq!(t[8], t[6]);
        assert_eq!(at(9), WMulMod(t[4], t[5], t[3]));
        assert_eq!(at(14), WMulMod(t[12], t[1], t[2]));
    }

    #[test]
    fn the_middle_lane_needs_both_the_mask_and_the_shift() {
        // Arrange, Act
        let (g, t) = checked("W 0\nW 32\nW 64\nU ff\nU 8\nU 10\nD 0 3\nD 1 3\nshlby 4 7\nor 6 8\nshlby 5 2\nor 9 10\nshrby 4 11\nD 3 12\nO 11 12 13\n");
        // Assert
        assert_eq!(g.nodes[t[12] as usize], ShrBy(t[4], t[11]));
        assert_eq!(t[13], t[7]);
    }

    #[test]
    fn only_lean_small_operands_lose_word_wraps() {
        use crate::graph::{CallInput, Parts};
        let mut g = FGraph::default();
        let x = g.node(WVar(0));
        let one = g.node(Num(U256::ONE));
        let a = g.node(ANew(one, x));
        let parts = Parts::new(&[x], &[(0, 32)]);
        for (node, expected) in [
            (WVar(0), false), (AGet(a, x), false), (HashOf(parts), false),
            (WDiv(x, one), false), (WDiv(one, x), true),
            (Pre(2, 0, CallInput::Words, parts, None), true),
            (And(x, one), true), (Or(x, one), false),
        ] {
            let value = g.node(node);
            assert_eq!(small(&g, value, None), expected, "{node:?}");
            let wrapped = g.node(WMul(value, one));
            for algebra in [Algebra::default(), Algebra { objects: true, reduce: true, ..Algebra::default() }] {
                let to = unit(&mut g.clone(), &[wrapped], false, false, algebra);
                // Reduction may spell the wrap as a zero-bit left shift.
                if !expected || !algebra.reduce {
                    assert_eq!(to[wrapped as usize] == to[value as usize], expected, "{node:?}");
                }
            }
        }
        assert!(small(&g, x, Some(0)));
        assert!(!small(&g, x, Some(1)));
    }

    #[test]
    fn loop_arguments_requirements_and_stops_follow_their_units() {
        // Arrange
        let mut p = parse("B\nWV 0\nU 0\nwadd 1 0\nZ 2\nQ 2:ff\nstop 3\nN 2\nW 4\nU 0\nshrby 1 0\nWL 0 2 0 2\nO 3\nQ 2:aa ranif:2:3\n");
        // Act
        let map = rewrite(&mut p);
        // Assert
        assert!(map.starts_with("MAP 0 0 1 0 2\n"));
        // State slot zero is an arbitrary natural. Only the counter is bounded.
        assert!(map.contains("\nMAP 1 0 1 2 3\n"));
        assert_eq!(p.graph.loops[0].init, [0]);
        assert_eq!(p.graph.loops[0].count, Some(0));
        assert_eq!(p.outputs, [2]);
        assert_eq!(p.requires, [(0, vec![0xaa], vec![])]);
        assert_eq!(p.ran, [(1, 2, Some(0))]);
        let b = &p.bodies[0];
        assert_eq!(b.next, [2]);
        assert_eq!(b.requires, [(2, vec![0xff], vec![])]);
        assert_eq!(b.stop, Some(3));
    }

    /// The kernel has no bound for the word of an SLOAD, so a mask that
    /// changes nothing on 256 bits has to stay there.
    #[test]
    fn unpacking_keeps_the_masks_that_the_kernel_needs_for_the_word_of_an_effect() {
        let field = |bits: usize| -> U256 { (U256::ONE << bits) - U256::ONE };
        for (loaded, bounded) in [(WVar(0), false), (Word(0), true)] {
            let mut g = FGraph::default();
            let old = g.node(loaded);
            let num = |g: &mut FGraph, n| g.node(Num(n));
            let (k56, k200, k216) = (num(&mut g, U256::from(56)), num(&mut g, U256::from(200)), num(&mut g, U256::from(216)));
            // A field above the one that is replaced.
            let keep = num(&mut g, !(field(160) << 56usize));
            let kept = g.node(And(old, keep));
            let (y, m) = (g.node(Word(32)), num(&mut g, field(160)));
            let new = g.node(And(y, m));
            let new = g.node(ShlBy(k56, new));
            let pack = g.node(Or(kept, new));
            let above = g.node(ShrBy(k216, pack));
            // A field above one that takes the upper bits of another word.
            let keep = num(&mut g, !field(56));
            let kept = g.node(And(y, keep));
            let low = g.node(ShrBy(k200, old));
            let pack = g.node(Or(kept, low));
            let next = g.node(ShrBy(k56, pack));
            let m = num(&mut g, field(144));
            let next = g.node(And(next, m));

            let to = unit(&mut g, &[above, next], true, false, Algebra::default());

            let (above, next) = (g.nodes[to[above as usize] as usize], g.nodes[to[next as usize] as usize]);
            let And(next, _) = next else { panic!("{next:?}") };
            let ShrBy(_, from) = g.nodes[next as usize] else { panic!("{next:?}") };
            if bounded {
                assert_eq!(above, ShrBy(to[k216 as usize], to[old as usize]));
                assert_eq!(from, to[y as usize]);
            } else {
                let And(value, m) = above else { panic!("{above:?}") };
                assert_eq!(g.nodes[value as usize], ShrBy(to[k216 as usize], to[old as usize]));
                assert_eq!(literal(&g, m), Some(field(40)));
                assert_eq!(from, to[pack as usize]);
            }
        }
    }

    #[test]
    fn unpacking_keeps_the_pack_and_masks_truncation_and_overlap() {
        // Arrange: one disjoint pack and one with an unmasked low input.
        let text = "W 0\nW 32\nU ff\nU 8\nD 0 2\nshlby 3 1\nor 4 5\nshrby 3 6\nD 7 2\nD 6 2\nor 0 5\nshrby 3 10\nD 11 2\nO 6 7 8 9 12\n";
        // Act
        let (g, t) = checked(text);
        // Assert
        let at = |i: usize| g.nodes[t[i] as usize];
        assert_eq!(at(6), Or(t[4], t[5]));
        assert!(matches!(at(7), And(x, m) if x == t[1] && literal(&g, m) == Some(U256::MAX >> 8)));
        assert_eq!(at(8), And(t[1], t[2]));
        assert_eq!(t[9], t[4]);
        assert_eq!(at(11), ShrBy(t[3], t[10]));
        assert_eq!(at(12), And(t[11], t[2]));
    }
}
