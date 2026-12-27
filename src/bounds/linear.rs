use super::memo::digest_terms;
use super::{Bound, Ctx, Qty, Side, Why};
use hashbrown::{hash_table::Entry, HashTable};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

// Search sentinel above any literal admitted by small(). The checker
// receives 2^256 and validates the entire linear combination at that
// precision. The sentinel must never be emitted as a numeric bound.
pub(super) const WORD: i128 = 1 << 100;

/// The number of a sum, or one of its quantities, in the order of `Qty`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub(super) struct Key(u64);

impl Key {
    pub(super) const ONE: Key = Key(0);

    pub(super) fn of(q: Qty) -> Key {
        let (kind, x) = match q {
            Qty::Node(x) => (1, x),
            Qty::Len(a) => (2, a),
            Qty::Ghost(i) => (3, i),
        };
        Key(kind << 32 | u64::from(x))
    }

    pub(super) fn digest(self, sum: &mut Sha256) {
        sum.update(self.0.to_le_bytes());
    }
}

pub(super) type Lin = BTreeMap<Key, i128>;

pub(super) fn lin_add(lin: &mut Lin, side: &Side, by: i128) -> Option<()> {
    for &(q, a) in &side.ts {
        let e = lin.entry(Key::of(q)).or_insert(0);
        *e = e.checked_add(by.checked_mul(a as i128)?)?;
    }
    let e = lin.entry(Key::ONE).or_insert(0);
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
        for (k, v) in &ctx.deltas[at].terms {
            let e = net.entry(*k).or_default();
            let Some(x) = e.checked_add(*v) else {
                return false;
            };
            *e = x;
        }
    }
    let mut vars = net.iter().filter(|(k, _)| **k != Key::ONE);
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
    let need = net.get(&Key::ONE).copied().unwrap_or(0);
    let mut queue = vec![(start, 0i128, 0usize, 0usize)];
    let mut i = 0;
    while i < queue.len() && i < 256 {
        let (key, slack, _, _) = queue[i];
        for &at in ctx.reducers.get(&key).into_iter().flatten() {
            let d = &ctx.deltas[at];
            if d.of(key) != -1 {
                continue;
            }
            let mut others = d.terms.iter().filter(|(k, _)| *k != key && *k != Key::ONE);
            let Some(&(next, 1)) = others.next() else {
                continue;
            };
            if others.next().is_some() {
                continue;
            }
            let Some(s) = slack.checked_sub(d.of(Key::ONE)) else {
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

/// The nonzero terms of a sum in the order of their keys.
pub(super) type Terms = Vec<(Key, i128)>;

/// A number for a sum: that of two sums added is the one plus the other. Sums
/// of one mark can differ, so they are still compared.
fn mark(terms: &[(Key, i128)]) -> u128 {
    // Odd, and far apart for keys that follow each other.
    let scale = |k: Key| (u128::from(k.0) << 1 | 1).wrapping_mul(0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c835);
    terms.iter().fold(0, |sum, &(k, v)| {
        let x = scale(k);
        sum.wrapping_add((v as u128).wrapping_mul((x ^ x >> 61) | 1))
    })
}

/// What a known bound adds to a sum, with all that the search asks of it.
#[derive(Debug)]
pub(super) struct Delta {
    terms: Terms,
    mark: u128,
    /// How many of the terms are above zero, and how many below.
    up: usize,
    down: usize,
    /// It is given, and not made from others.
    given: bool,
    /// The lower bound of a sum (`Why::AddDown`).
    lower: bool,
    /// Which bounds to try before others, the lowest first. `Search::ranked`
    /// puts one that reaches what is asked for before those past 0.
    rank: u8,
}

impl Delta {
    pub(super) fn new(b: &Bound, why: Option<&Why>) -> Delta {
        let mut lin = Lin::new();
        let mut rank = 4;
        if let Bound::Le(l, r) = b {
            if lin_add(&mut lin, r, 1).and_then(|_| lin_add(&mut lin, l, -1)).is_none() {
                lin.clear();
            }
            if matches!(r.ts.first(), Some((Qty::Node(_), _))) {
                rank = 3;
            }
        }
        if matches!(why, Some(Why::Num(..) | Why::Pick(_, _, true) | Why::Strict(..) | Why::Below(..))) {
            rank = 0;
        }
        let terms: Terms = lin.into_iter().filter(|(_, v)| *v != 0).collect();
        Delta {
            mark: mark(&terms),
            up: terms.iter().filter(|(_, v)| *v > 0).count(),
            down: terms.iter().filter(|(_, v)| *v < 0).count(),
            terms,
            given: why.is_none(),
            lower: matches!(why, Some(Why::AddDown(..))),
            rank,
        }
    }

    /// The keys that adding it lowers.
    pub(super) fn lowers(&self) -> impl Iterator<Item = Key> + '_ {
        self.terms.iter().filter(|(_, v)| *v < 0).map(|(k, _)| *k)
    }

    /// All that the search reads of it. The counts and the mark follow.
    pub(super) fn digest(&self, sum: &mut Sha256) {
        digest_terms(&self.terms, sum);
        sum.update([u8::from(self.given), u8::from(self.lower), self.rank]);
    }

    fn of(&self, key: Key) -> i128 {
        self.terms.binary_search_by_key(&key, |t| t.0).map_or(0, |i| self.terms[i].1)
    }

    /// Whether it raises what `net` has too little of.
    fn meets(&self, net: &[(Key, i128)]) -> bool {
        self.terms.iter().any(|&(q, v)| v > 0 && net.iter().any(|&(k, x)| k == q && x < 0))
    }
}

/// Each term of `a` and `b` added, in the order of the keys, a zero too. It
/// ends where `each` says no or a number is out of range.
fn added(a: &[(Key, i128)], b: &[(Key, i128)], mut each: impl FnMut(Key, i128) -> bool) -> bool {
    let (mut i, mut j) = (0, 0);
    loop {
        let (k, v) = match (a.get(i), b.get(j)) {
            (Some(&(p, x)), Some(&(q, y))) if p == q => {
                (i, j) = (i + 1, j + 1);
                let Some(sum) = x.checked_add(y) else { return false };
                (p, sum)
            }
            (Some(&(p, x)), Some(&(q, _))) if p < q => {
                i += 1;
                (p, x)
            }
            (Some(&(p, x)), None) => {
                i += 1;
                (p, x)
            }
            (_, Some(&(q, y))) => {
                j += 1;
                (q, y)
            }
            (None, None) => return true,
        };
        if !each(k, v) {
            return false;
        }
    }
}

/// A sum that was tried: its mark, where its terms are in `Search::nets`, and
/// how many bounds could still be added to it.
#[derive(Clone, Copy)]
struct Net {
    mark: u128,
    start: usize,
    end: usize,
    depth: u32,
}

/// The search for known bounds that add up to one that is asked for. A sum is
/// shown once none of its terms is above zero.
pub(super) struct Search<'c, 'g> {
    ctx: &'c Ctx<'g>,
    /// Whether what is given may be added.
    hyps: bool,
    /// Whether the lower bound of a sum may be.
    late: bool,
    /// How many sums may still be tried.
    left: u32,
    pub(super) used: Vec<usize>,
    seen: HashTable<Net>,
    /// The terms of every sum tried, one after another.
    nets: Terms,
    /// The sum that is being made.
    scratch: Terms,
    /// A sum was dropped that more bounds could be added to than when it was
    /// tried.
    hidden: bool,
    /// Whether such a sum is gone on from.
    again: bool,
}

impl<'c, 'g> Search<'c, 'g> {
    pub(super) fn new(ctx: &'c Ctx<'g>, hyps: bool, late: bool) -> Self {
        Search { ctx, hyps, late, left: ctx.budget, used: Vec::new(), seen: HashTable::new(), nets: Terms::new(), scratch: Terms::new(), hidden: false, again: false }
    }

    /// `run` once more, after one that did not show `goal`, where a long way to
    /// a sum hid what a shorter one reaches. It has the work that is left. What
    /// the first finds stays as it is, and costs no more.
    pub(super) fn rerun(&mut self, goal: &Terms, depth: u32) -> bool {
        self.again = true;
        self.seen.clear();
        self.nets.clear();
        self.hidden && self.run(goal, depth)
    }

    /// Whether `goal` is shown by at most `depth` bounds, which go to `used`.
    pub(super) fn run(&mut self, goal: &Terms, depth: u32) -> bool {
        self.nets.extend_from_slice(goal);
        self.nets.iter().all(|(_, v)| *v <= 0) || {
            let net = Net { mark: mark(&self.nets), start: 0, end: self.nets.len(), depth };
            depth > 0 && self.fresh(net) && self.step(net)
        }
    }

    /// Counts the sum at the end of `nets` if it is to be gone on from. If it
    /// was tried or cannot be shown, it is dropped.
    fn fresh(&mut self, net: Net) -> bool {
        let terms = &self.nets[net.start..net.end];
        // No bound that is walked back from a number alone helps it.
        let lost = self.ctx.hot && matches!(terms, [(Key::ONE, _)]);
        if !lost && self.left > 0 {
            let hash = |net: &Net| (net.mark >> 64) as u64 ^ net.mark as u64;
            let same = |old: &Net| old.mark == net.mark && self.nets[old.start..old.end] == *terms;
            let new = match self.seen.entry(hash(&net), same, hash) {
                Entry::Vacant(place) => {
                    place.insert(net);
                    true
                }
                Entry::Occupied(mut old) => {
                    let deeper = old.get().depth < net.depth;
                    self.hidden |= deeper;
                    if deeper && self.again {
                        *old.get_mut() = net;
                    }
                    deeper && self.again
                }
            };
            if new {
                self.left -= 1;
                crate::effort::sum();
                return true;
            }
        }
        self.nets.truncate(net.start);
        false
    }

    /// Goes on from a sum with a term above zero: each bound that lowers one
    /// of them is added in turn.
    fn step(&mut self, net: Net) -> bool {
        let ctx = self.ctx;
        let terms = &self.nets[net.start..net.end];
        let above = terms.iter().filter(|(_, v)| *v > 0).count();
        let mut over = terms.iter().filter(|(_, v)| *v > 0).map(|t| t.0);
        let key = if ctx.hot { over.next_back() } else { over.next() }.expect("a term above zero");
        let candidates = ctx.reducers.get(&key).map_or(&[][..], |v| v.as_slice());
        let reverse = ctx.hot.then(|| terms.iter().rev().find_map(|(k, v)| {
            let at = *ctx.expand.get(k).filter(|_| *v < 0)?;
            (self.late || !ctx.deltas[at].lower).then_some(at)
        })).flatten();
        let sorted;
        let candidates = if ctx.hot && candidates.len() > 1 {
            sorted = self.ranked(net, key, candidates);
            &sorted[..]
        } else {
            candidates
        };
        for &at in reverse.iter().chain(candidates) {
            if self.left == 0 && ctx.budget < 20_000 {
                break;
            }
            let d = &*ctx.deltas[at];
            if d.given && !self.hyps || d.lower && !self.late {
                continue;
            }
            // Most bounds do not end the search, and past its depth or its
            // budget that is all there is to ask of them.
            let terms = &self.nets[net.start..net.end];
            if above <= d.down && added(terms, &d.terms, |_, v| v <= 0) {
                self.used.push(at);
                return true;
            }
            if net.depth == 1 || self.left == 0 {
                continue;
            }
            let Some(next) = self.add(net, d) else { continue };
            if self.fresh(next) {
                self.used.push(at);
                if self.step(next) {
                    return true;
                }
                self.used.pop();
            }
        }
        false
    }

    /// `net` with `d` added, at the end of `nets`. None if a number of it is
    /// out of range.
    fn add(&mut self, net: Net, d: &Delta) -> Option<Net> {
        let mut sum = std::mem::take(&mut self.scratch);
        sum.clear();
        let fits = added(&self.nets[net.start..net.end], &d.terms, |k, v| {
            if v != 0 {
                sum.push((k, v));
            }
            true
        });
        let start = self.nets.len();
        if fits {
            self.nets.extend_from_slice(&sum);
        }
        self.scratch = sum;
        fits.then(|| Net { mark: net.mark.wrapping_add(d.mark), start, end: self.nets.len(), depth: net.depth - 1 })
    }

    /// Prefer a bound that reaches what is asked for in one or two steps.
    fn ranked(&self, net: Net, key: Key, candidates: &[usize]) -> Vec<usize> {
        let ctx = self.ctx;
        let net = &self.nets[net.start..net.end];
        let mut sorted = candidates.to_vec();
        sorted.sort_by_cached_key(|i| {
            let d = &ctx.deltas[*i];
            let near = || d.terms.iter().any(|(k, _)| *k != key && *k != Key::ONE
                && ctx.reducers.get(k).is_some_and(|is| is.iter().any(|&j| ctx.deltas[j].meets(net))));
            let rank = match d.rank {
                0 => 0,
                _ if d.meets(net) => 1,
                _ if near() => 2,
                rank => rank,
            };
            (rank, d.up)
        });
        sorted
    }
}
