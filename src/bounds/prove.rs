use super::linear::{guided, lin_add, Lin, Search, Terms, WORD};
use super::{fixed_value, memo, root, small, Bound, Ctx, Qty, Side, Uses};
use crate::graph::FNode;
use std::collections::BTreeMap;

impl<'a> Ctx<'a> {
    /// A sum shown to be a word: below a number far below 2^256.
    pub(super) fn prove_within(&self, l: &Side) -> Option<Uses> {
        self.prove(l, &Side::num(WORD as u128))
    }

    /// `l ≤ r` as known bounds added, each times a number: `follows`.
    pub(super) fn prove(&self, l: &Side, r: &Side) -> Option<Uses> {
        self.prove_using(l, r, true)
    }

    pub(super) fn prove_using(&self, l: &Side, r: &Side, include_hyps: bool) -> Option<Uses> {
        if self.hot && include_hyps {
            if let Some(i) = self.index.get(&Bound::Le(l.clone(), r.clone())) {
                return Some(vec![(*i, 1)]);
            }
        }
        let mut net = Lin::new();
        lin_add(&mut net, l, 1)?;
        lin_add(&mut net, r, -1)?;
        let goal: Terms = net.iter().filter(|(_, v)| **v != 0).map(|(&k, &v)| (k, v)).collect();
        // First with the reasons the checker has, then with all. What neither
        // shows is looked for again where a long way hid a shorter one.
        let search = || {
            let mut used = Vec::new();
            if self.hot && include_hyps && guided(self, &net, &mut used) {
                return Some(used);
            }
            let depth = if self.hot { 14 } else { 9 };
            let mut tries = vec![Search::new(self, include_hyps, false)];
            if self.late {
                tries.push(Search::new(self, include_hyps, true));
            }
            let found = tries.iter_mut().position(|s| s.run(&goal, depth))
                .or_else(|| tries.iter_mut().position(|s| s.rerun(&goal, depth)))?;
            Some(std::mem::take(&mut tries[found].used))
        };
        let question = self.state.question(&goal, self.hot, include_hyps, self.budget);
        memo::answer(question, || {
            let used = search()?;
            let mut uses: Uses = Vec::new();
            for at in used {
                match uses.iter_mut().find(|u| u.0 == at) {
                    Some(u) => u.1 += 1,
                    None => uses.push((at, 1)),
                }
            }
            Some(uses)
        })
    }

    // A previous exit can supply the bound verbatim. Avoid spending
    // the search budget on combinations of unrelated literals first.
    pub(super) fn prove_shape(&self, l: &Side, r: &Side, fixed: bool) -> Option<Uses> {
        // The countdown decreases by one on the back edge. A scaled
        // hypothesis already suffices with the extra slack on the right.
        if r.k > 0 && matches!(l.ts.as_slice(), [(_, 2..)]) {
            if let Some(&at) = self.index.get(&Bound::Le(l.clone(), Side::of(&r.ts, 0))) {
                return Some(vec![(at, 1)]);
            }
        }
        // A store can change the array node at the back edge without
        // changing its length. Reuse a scaled bound on the old length
        // even when general search exhausts its budget on unit bounds.
        if self.stride_bounds && r.k == 0 && matches!(l.ts.as_slice(), [(_, 2..)]) {
            if let &[(Qty::Len(a), 1)] = r.ts.as_slice() {
                let old = Side::one(Qty::Len(root(self.g, a)));
                if old != *r {
                    if let (Some(&at), Some(&long)) = (
                        self.index.get(&Bound::Le(l.clone(), old.clone())),
                        self.index.get(&Bound::Le(old, r.clone())),
                    ) {
                        return Some(vec![(at, 1), (long, 1)]);
                    }
                }
            }
        }
        if fixed && l.ts.is_empty() && r.k == 0 {
            if let &[(Qty::Len(a), 1)] = r.ts.as_slice() {
                let len = Side::one(Qty::Len(root(self.g, a)));
                if let FNode::ANew(n, _) = self.g.nodes[root(self.g, a) as usize] {
                    let mid = Side::one(Qty::Node(n));
                    if let (Some(&lo), Some(&hi)) = (
                        self.index.get(&Bound::Le(l.clone(), mid.clone())),
                        self.index.get(&Bound::Le(mid, len.clone())),
                    ) {
                        let mut uses = vec![(lo, 1), (hi, 1)];
                        if len != *r {
                            uses.push((*self.index.get(&Bound::Le(len, r.clone()))?, 1));
                        }
                        return Some(uses);
                    }
                }
                if let Some(&at) = self.index.get(&Bound::Le(l.clone(), len.clone())) {
                    let mut uses = vec![(at, 1)];
                    if len != *r {
                        uses.push((*self.index.get(&Bound::Le(len, r.clone()))?, 1));
                    }
                    return Some(uses);
                }
            }
        }
        self.prove(l, r)
    }

    /// Literals that array `a` may be at least as long as, the largest
    /// first. Only guesses: each is still owed as any other bound.
    pub(super) fn length_floors(&self, a: u32) -> Vec<u128> {
        let mut out = if self.wide { self.wide_floors(a, 4) } else { self.length_floor(a).into_iter().collect() };
        out.sort_unstable_by(|x, y| y.cmp(x));
        out.dedup();
        out.truncate(8);
        out
    }

    /// The length from an allocation or a previous loop's exit.
    pub(super) fn length_floor(&self, a: u32) -> Option<u128> {
        let a = root(self.g, a);
        if let FNode::ANew(n, _) = self.g.nodes[a as usize] {
            if self.more {
                return fixed_value(self.g, n, 4);
            }
            if let FNode::Num(k) = self.g.nodes[n as usize] {
                return small(k);
            }
        }
        let len = Side::one(Qty::Len(a));
        self.known
            .iter()
            .filter_map(|b| match b {
                Bound::Le(l, r) if l.ts.is_empty() && *r == len => Some(l.k),
                _ => None,
            })
            .max()
    }

    /// What `a` and each array known to be no longer is made with, is known
    /// to have, or has by a test of its length. A choice has the least of
    /// what its sides have. The checker has no rule for that yet, so it is no
    /// reason to ask for the wide pass.
    pub(super) fn wide_floors(&self, a: u32, depth: usize) -> Vec<u128> {
        let mut class = vec![root(self.g, a)];
        let mut out = Vec::new();
        let mut next = 0;
        while let Some(&a) = class.get(next) {
            next += 1;
            match self.g.nodes[a as usize] {
                FNode::ANew(n, _) => {
                    out.extend(fixed_value(self.g, n, 4));
                    out.extend(self.word_floors(|x| x == n));
                }
                FNode::AIte(_, x, y) if self.wide && depth > 0 => {
                    let most = |side| self.wide_floors(side, depth - 1).into_iter().max();
                    out.extend(most(x).zip(most(y)).map(|(x, y)| x.min(y)));
                }
                _ => {}
            }
            out.extend(self.word_floors(|x| matches!(self.g.nodes[x as usize], FNode::ALen(b) if root(self.g, b) == a)));
            for b in &self.known {
                let Bound::Le(l, r) = b else { continue };
                if !matches!(r.ts.as_slice(), &[(Qty::Len(b), 1)] if r.k == 0 && root(self.g, b) == a) {
                    continue;
                }
                match l.ts.as_slice() {
                    [] => out.push(l.k),
                    &[(Qty::Len(b), 1)] if !class.contains(&root(self.g, b)) => class.push(root(self.g, b)),
                    _ => {}
                }
            }
        }
        out
    }

    /// The literals known to be at most a node that `of` accepts.
    fn word_floors<'b>(&'b self, of: impl Fn(u32) -> bool + 'b) -> impl Iterator<Item = u128> + 'b {
        self.known.iter().filter_map(move |b| {
            let Bound::Le(l, r) = b else { return None };
            if !matches!(r.ts.as_slice(), &[(Qty::Node(x), 1)] if r.k == 0 && of(x)) {
                return None;
            }
            match l.ts.as_slice() {
                [] => Some(l.k),
                &[(Qty::Node(n), 1)] => match self.g.nodes[n as usize] {
                    FNode::Num(k) => small(k)?.checked_add(l.k),
                    _ => None,
                },
                _ => None,
            }
        })
    }

    /// Prove x + 1 ≤ length using a literal length invariant. Walk the
    /// index backwards, scaling a fact once rather than searching k levels
    /// for k copies of it. Every substitution names a fact already known.
    pub(super) fn fixed_index(&self, x: u32, a: u32) -> Option<Uses> {
        let (limit, mut uses) = self.length_floors(a).into_iter().find_map(|k| {
            Some((k, self.prove_shape(&Side::num(k), &Side::one(Qty::Len(a)), true)?))
        })?;
        let (end, proof) = self.exclusive(x)?;
        uses.extend(proof);
        (end <= limit).then_some(uses)
    }

    // An exclusive ceiling for a linear expression. This is also the
    // premise for rounding up to the next power-of-two boundary.
    pub(super) fn exclusive(&self, x: u32) -> Option<(u128, Uses)> {
        let mut uses = Vec::new();
        let mut need = BTreeMap::from([(x, 1u64)]);
        let mut total = 1u128;
        let mut saved = 0u128;
        while let Some((id, times)) = need.pop_last() {
            let here = Side::one(Qty::Node(id));
            let fact = |l, r| self.index.get(&Bound::Le(l, r)).copied();
            let add = |need: &mut BTreeMap<u32, u64>, i: u32, k: u64| -> Option<()> {
                let next = need.entry(i).or_default();
                *next = next.checked_add(times.checked_mul(k)?)?;
                Some(())
            };
            let at = match self.g.nodes[id as usize] {
                FNode::And(i, j) if self.word_bounds => {
                    // Prefer a term already in the sum, then a known ceiling.
                    let m = [i, j].into_iter().min_by_key(|m| {
                        (
                            !need.contains_key(m),
                            self.ceiling(*m).map_or(u128::MAX, |c| c.0),
                        )
                    })?;
                    add(&mut need, m, 1)?;
                    fact(here, Side::one(Qty::Node(m)))?
                }
                FNode::WDiv(i, _) if self.word_bounds => {
                    add(&mut need, i, 1)?;
                    fact(here, Side::one(Qty::Node(i)))?
                }
                FNode::WAdd(i, j) => {
                    add(&mut need, i, 1)?;
                    add(&mut need, j, 1)?;
                    fact(here, Side::of(&[(Qty::Node(i), 1), (Qty::Node(j), 1)], 0))?
                }
                FNode::ShlBy(c, i) => {
                    if let FNode::ShrBy(s, input) = self.g.nodes[i as usize] {
                        if s == c {
                            // One copy of aligned(input) pays for at most
                            // one stride. Extra strides stay in the sum.
                            if let Some((d, limit, at)) =
                                self.known.iter().enumerate().find_map(|(at, b)| {
                                    let Bound::Le(l, r) = b else { return None };
                                    let &[(Qty::Node(v), 1), (Qty::Node(d), 1)] = l.ts.as_slice()
                                    else {
                                        return None;
                                    };
                                    (v == id && need.contains_key(&d) && r.ts.is_empty())
                                        .then_some((d, r.k, at))
                                })
                            {
                                let n = need.get_mut(&d)?;
                                *n = n.saturating_sub(times);
                                if *n == 0 {
                                    need.remove(&d);
                                }
                                total = total.checked_add(limit.checked_mul(times.into())?)?;
                                uses.push((at, times));
                                continue;
                            }
                            add(&mut need, input, 1)?;
                            uses.push((fact(here, Side::one(Qty::Node(input)))?, times));
                            continue;
                        }
                    }
                    let scale = self.shift_scale(c)?;
                    add(&mut need, i, scale)?;
                    fact(here, Side::of(&[(Qty::Node(i), scale)], 0))?
                }
                FNode::WMul(c, i) => {
                    let (c, i) = if matches!(self.g.nodes[c as usize], FNode::Num(_)) {
                        (c, i)
                    } else {
                        (i, c)
                    };
                    let FNode::Num(k) = self.g.nodes[c as usize] else {
                        return None;
                    };
                    let k = u64::try_from(k).ok()?;
                    if k != 0 {
                        add(&mut need, i, k)?;
                    }
                    fact(here, Side::of(&[(Qty::Node(i), k)], 0))?
                }
                FNode::WSub(n, r) => {
                    // subUp excludes underflow. Save one when r is live,
                    // then keep walking n (it can itself be k*turns-d).
                    let under = fact(
                        Side::of(&[(Qty::Node(id), 1), (Qty::Node(r), 1)], 0),
                        Side::one(Qty::Node(n)),
                    )?;
                    if let Some(proof) = self.positive(r, times) {
                        uses.extend(proof);
                        saved = saved.checked_add(times.into())?;
                    }
                    add(&mut need, n, 1)?;
                    under
                }
                _ => {
                    let (k, at) = self.ceiling(id)?;
                    total = total.checked_add(k.checked_mul(times as u128)?)?;
                    at
                }
            };
            uses.push((at, times));
        }
        Some((total.checked_sub(saved)?, uses))
    }

    // k*(n-r)+j is in bounds when j<k, the turn is live (r >= 1),
    // n-r does not wrap, and k*n <= len. Use coefficients instead of
    // searching for k independent copies of the same bound.
    pub(super) fn stride_index(&self, x: u32, a: u32) -> Option<Uses> {
        if !self.stride_bounds {
            return None;
        }
        let node = |i| Side::one(Qty::Node(i));
        let scale = |i, k| Side::of(&[(Qty::Node(i), k)], 0);
        let fact = |l, r| self.index.get(&Bound::Le(l, r)).copied();
        // Substitute one proved inequality at a time. Accumulate
        // coefficients outside-in so (g+j)<<s scales the offset too.
        let mut uses = Vec::new();
        let (mut i, mut k, mut offset) = (x, 1u64, 0u128);
        loop {
            let (next, factor) = match self.g.nodes[i as usize] {
                FNode::WAdd(u, v) => {
                    let (term, (off, at)) = [(u, v), (v, u)]
                        .into_iter()
                        .filter_map(|(term, c)| Some((term, self.ceiling(c)?)))
                        .min_by_key(|(_, (off, _))| *off)?;
                    offset = offset.checked_add(off.checked_mul(k.into())?)?;
                    uses.push((at, k));
                    uses.push((
                        fact(
                            node(i),
                            Side::of(&[(Qty::Node(u), 1), (Qty::Node(v), 1)], 0),
                        )?,
                        k,
                    ));
                    i = term;
                    continue;
                }
                FNode::WMul(u, v) => {
                    let (c, term) = if matches!(self.g.nodes[u as usize], FNode::Num(_)) {
                        (u, v)
                    } else {
                        (v, u)
                    };
                    let FNode::Num(m) = self.g.nodes[c as usize] else {
                        return None;
                    };
                    (term, u64::try_from(m).ok()?)
                }
                FNode::ShlBy(c, term) => (term, self.shift_scale(c)?),
                _ => break,
            };
            uses.push((fact(node(i), scale(next, factor))?, k));
            k = k.checked_mul(factor)?;
            i = next;
        }
        if offset >= u128::from(k) {
            return None;
        }
        let FNode::WSub(n, r) = self.g.nodes[i as usize] else {
            return None;
        };
        uses.push((
            fact(
                Side::of(&[(Qty::Node(i), 1), (Qty::Node(r), 1)], 0),
                node(n),
            )?,
            k,
        ));
        uses.extend(self.positive(r, k)?);
        uses.push((fact(scale(n, k), Side::one(Qty::Len(a)))?, 1));
        Some(uses)
    }

    // In a blocked loop the live turn is a difference k*r-d. Use the
    // same linear certificate for positivity, scaled by the index stride.
    fn positive(&self, r: u32, times: u64) -> Option<Uses> {
        let live = Bound::Le(Side::num(1), Side::one(Qty::Node(r)));
        if let Some(&at) = self.index.get(&live) {
            return Some(vec![(at, times)]);
        }
        self.countdown_lower(r, 1)?
            .into_iter()
            .map(|(at, n)| Some((at, times.checked_mul(n)?)))
            .collect()
    }

    fn shift_scale(&self, id: u32) -> Option<u64> {
        let shift = match self.g.nodes[id as usize] {
            FNode::Num(n) => u32::try_from(n).ok()?,
            _ => u32::try_from(self.ceiling(id)?.0).ok()?,
        };
        1u64.checked_shl(shift)
    }

    pub(super) fn ceiling(&self, id: u32) -> Option<(u128, usize)> {
        self.known
            .iter()
            .enumerate()
            .filter_map(|(at, b)| match b {
                Bound::Le(l, r) if r.ts.is_empty() && *l == Side::one(Qty::Node(id)) => {
                    Some((r.k, at))
                }
                _ => None,
            })
            .min()
    }
}
