use super::linear::{lin_add, WORD};
use super::{base, fixed_value, root, small, Bound, Ctx, Key, Lin, Qty, Side, Uses, Why};
use crate::graph::{FGraph, FNode};
use ruint::aliases::U256;
use std::collections::{HashMap, HashSet};

impl<'a> Ctx<'a> {
    pub(super) fn new(g: &'a FGraph, ctr: Option<u32>, hyps: &[Bound]) -> Ctx<'a> {
        let mut ctx = Ctx {
            g,
            ctr,
            known: Vec::new(),
            deltas: Vec::new(),
            reduce: HashMap::new(),
            expand: HashMap::new(),
            reducers: HashMap::new(),
            late: false,
            hot: false,
            word_bounds: false,
            stride_bounds: false,
            budget: 20_000,
            from: Vec::new(),
            index: HashMap::new(),
            tried: HashSet::new(),
            more: false,
            wide: false,
        };
        hyps.iter().for_each(|b| ctx.hyp(b.clone()));
        ctx
    }

    fn record(&mut self, b: Bound) {
        let at = self.known.len();
        let mut delta = Lin::new();
        if let Bound::Le(l, r) = &b {
            if lin_add(&mut delta, r, 1)
                .and_then(|_| lin_add(&mut delta, l, -1))
                .is_some()
            {
                delta.retain(|_, v| *v != 0);
                for (&key, &v) in &delta {
                    if v < 0 {
                        self.reducers.entry(key).or_default().push(at);
                    }
                }
            }
        }
        self.deltas.push(delta);
        self.index.insert(b.clone(), at);
        self.known.push(b);
    }

    pub(super) fn hyp(&mut self, b: Bound) {
        if !self.index.contains_key(&b) {
            self.record(b);
            self.from.push(None);
        }
    }

    pub(super) fn add(&mut self, b: Bound, why: Why, needs: Vec<usize>) -> usize {
        if let Some(&at) = self.index.get(&b) {
            return at;
        }
        self.record(b);
        if self.hot {
            let at = self.known.len() - 1;
            match why {
                Why::SubUp(x, _)
                | Why::DivUp(x)
                | Why::AddUp(x)
                | Why::Num(x, true)
                | Why::Pick(_, x, true) => {
                    self.reduce.insert(Key::Q(Qty::Node(x)), at);
                }
                Why::MulDown(x, _)
                | Why::SubDown(x, ..)
                | Why::SizeDown(x, _)
                | Why::AddDown(x, _)
                | Why::Num(x, false)
                | Why::Pick(_, x, false) => {
                    self.expand.insert(Key::Q(Qty::Node(x)), at);
                }
                Why::Made(x, up) => {
                    let map = if up {
                        &mut self.reduce
                    } else {
                        &mut self.expand
                    };
                    map.insert(Key::Q(Qty::Len(x)), at);
                }
                _ => {}
            }
        }
        self.late |= matches!(why, Why::AddDown(..));
        self.from.push(Some((why, needs)));
        self.known.len() - 1
    }

    /// A test the path passed, and what follows of its parts.
    pub(super) fn assume(&mut self, x: u32, nz: bool) {
        let at = self.add(Bound::Sign(x, nz), Why::Known(x), vec![]);
        self.down(at);
    }

    fn down(&mut self, at: usize) {
        let Bound::Sign(n, nz) = self.known[at] else {
            return;
        };
        match self.g.nodes[n as usize] {
            FNode::IsZero(m) => {
                let next = self.add(Bound::Sign(m, !nz), Why::Flip(at), vec![at]);
                self.down(next);
            }
            FNode::Or(a, b) if !nz => {
                for (side, first) in [(a, true), (b, false)] {
                    let next =
                        self.add(Bound::Sign(side, false), Why::Neither(at, first), vec![at]);
                    self.down(next);
                }
            }
            FNode::Eq(a, b) if self.more => {
                let (l, r) = (Side::one(Qty::Node(a)), Side::one(Qty::Node(b)));
                if nz {
                    self.add(
                        Bound::Le(l.clone(), r.clone()),
                        Why::Same(at, true),
                        vec![at],
                    );
                    self.add(Bound::Le(r, l), Why::Same(at, false), vec![at]);
                } else if let Some(uses) = self.prove(&l, &r) {
                    let mut needs = vec![at];
                    needs.extend(uses.iter().map(|u| u.0));
                    self.add(
                        Bound::Le(Side { k: 1, ..l }, r),
                        Why::Strict(at, uses),
                        needs,
                    );
                }
            }
            FNode::Lt(a, b) => {
                let (qa, qb) = (Qty::Node(a), Qty::Node(b));
                let le = if nz {
                    Bound::Le(Side::of(&[(qa, 1)], 1), Side::one(qb))
                } else {
                    Bound::Le(Side::one(qb), Side::one(qa))
                };
                self.add(le, Why::Below(at), vec![at]);
            }
            _ => {}
        }
    }

    /// A test the path passed, by the node it is of: that node, and
    /// each test of it a choice of the unit is on, so that the choice is
    /// known to be its side.
    pub(super) fn assume_all(&mut self, o: u32, nz: bool) {
        self.assume(o, nz);
        for id in 0..self.g.nodes.len() {
            let (FNode::Ite(c, ..) | FNode::AIte(c, ..)) = self.g.nodes[id] else {
                continue;
            };
            let (of, flip) = base(self.g, c);
            if of == base(self.g, o).0 && c != o {
                self.assume(c, (nz != base(self.g, o).1) != flip);
            }
        }
    }

    // One live turn supplies k <= k*r. Subtract only a known
    // literal, using subDown and mulDown for the two no-wrap steps.
    pub(super) fn countdown_lower(&self, x: u32, mut min: u128) -> Option<Uses> {
        let node = |i| Side::one(Qty::Node(i));
        let fact = |l, r| self.index.get(&Bound::Le(l, r)).copied();
        let mut uses = Vec::new();
        let product = match self.g.nodes[x as usize] {
            FNode::WSub(m, d) => {
                let FNode::Num(off) = self.g.nodes[d as usize] else {
                    return None;
                };
                let off = small(off)?;
                min = min.checked_add(off)?;
                let sum = Side::of(&[(Qty::Node(x), 1), (Qty::Node(d), 1)], 0);
                uses.push((fact(node(m), sum)?, 1));
                uses.push((fact(node(d), Side::num(off))?, 1));
                m
            }
            _ => x,
        };
        let FNode::WMul(c, r) = self.g.nodes[product as usize] else {
            return None;
        };
        let FNode::Num(k) = self.g.nodes[c as usize] else {
            return None;
        };
        let k = u64::try_from(k).ok()?;
        if min > k.into() {
            return None;
        }
        uses.push((fact(Side::of(&[(Qty::Node(r), k)], 0), node(product))?, 1));
        uses.push((fact(Side::num(1), node(r))?, k));
        Some(uses)
    }

    // Match (k*r-d) <= n directly. The subtraction has already been
    // checked, d is nonnegative, and the loop supplies k*r <= n.
    fn countdown_le(&self, x: u32, n: u32) -> Option<Uses> {
        let node = |i| Side::one(Qty::Node(i));
        if let FNode::Num(d) = self.g.nodes[x as usize] {
            let d = small(d)?;
            let mut uses = self.countdown_lower(n, d)?;
            uses.push((*self.index.get(&Bound::Le(node(x), Side::num(d)))?, 1));
            return Some(uses);
        }
        let mut uses = Vec::new();
        let product = match self.g.nodes[x as usize] {
            FNode::WSub(m, d) => {
                let sum = Side::of(&[(Qty::Node(x), 1), (Qty::Node(d), 1)], 0);
                uses.push((*self.index.get(&Bound::Le(sum, node(m)))?, 1));
                m
            }
            _ => x,
        };
        let FNode::WMul(c, r) = self.g.nodes[product as usize] else {
            return None;
        };
        let FNode::Num(k) = self.g.nodes[c as usize] else {
            return None;
        };
        let scaled = Side::of(&[(Qty::Node(r), u64::try_from(k).ok()?)], 0);
        uses.push((
            *self.index.get(&Bound::Le(node(product), scaled.clone()))?,
            1,
        ));
        uses.push((*self.index.get(&Bound::Le(scaled, node(n)))?, 1));
        Some(uses)
    }

    fn aligned_step(&mut self, x: u32, s: u32, y: u32, a: u32) {
        let Some((shift, at)) = self.ceiling(s) else {
            return;
        };
        let Some((end, input)) = self.exclusive(a) else {
            return;
        };
        let Some(limit) = end.checked_next_power_of_two() else {
            return;
        };
        let k = limit.ilog2();
        if k >= 60 || shift > k.into() {
            return;
        }
        for (d, op) in self.g.nodes.iter().enumerate() {
            let FNode::ShlBy(t, one) = *op else { continue };
            if s != t || self.g.nodes[one as usize] != FNode::Num(U256::ONE) {
                continue;
            }
            let d = d as u32;
            let needs = std::iter::once(at)
                .chain(input.iter().map(|u| u.0))
                .collect();
            self.add(
                Bound::Le(
                    Side::of(&[(Qty::Node(x), 1), (Qty::Node(d), 1)], 0),
                    Side::num(limit),
                ),
                Why::AlignedStepUp(x, s, y, a, d, one, k, vec![(at, 1)], input),
                needs,
            );
            break;
        }
    }

    /// The bounds each node gives, where what one needs is known by now.
    pub(super) fn refresh(&mut self) {
        for x in 0..self.g.nodes.len() as u32 {
            let (q, once) = (Qty::Node(x), |tried: &mut HashSet<(u8, u32)>, rule: u8| {
                tried.insert((rule, x))
            });
            if self.more
                && matches!(self.g.nodes[x as usize], FNode::ALen(_) | FNode::WMul(..))
                && once(&mut self.tried, 12)
            {
                if let Some(k) = fixed_value(self.g, x, 4) {
                    self.add(
                        Bound::Le(Side::one(q), Side::num(k)),
                        Why::Fixed(x, true),
                        vec![],
                    );
                    self.add(
                        Bound::Le(Side::num(k), Side::one(q)),
                        Why::Fixed(x, false),
                        vec![],
                    );
                }
            }
            match self.g.nodes[x as usize] {
                FNode::Num(k) => {
                    if let (Some(k), true) = (small(k), once(&mut self.tried, 0)) {
                        self.add(
                            Bound::Le(Side::one(q), Side::num(k)),
                            Why::Num(x, true),
                            vec![],
                        );
                        self.add(
                            Bound::Le(Side::num(k), Side::one(q)),
                            Why::Num(x, false),
                            vec![],
                        );
                    }
                }
                FNode::ALen(a) if self.more && once(&mut self.tried, 11) => {
                    self.add(
                        Bound::Le(Side::one(q), Side::one(Qty::Len(a))),
                        Why::Size(x),
                        vec![],
                    );
                    if self.hot {
                        self.add(
                            Bound::Le(Side::of(&[(q, 1)], 1), Side::num(WORD as u128)),
                            Why::SizeWord(x),
                            vec![],
                        );
                        if let Some(word) = self.prove_within(&Side::of(&[(Qty::Len(a), 1)], 1)) {
                            let needs = word.iter().map(|u| u.0).collect();
                            self.add(
                                Bound::Le(Side::one(Qty::Len(a)), Side::one(q)),
                                Why::SizeDown(x, word),
                                needs,
                            );
                        }
                    }
                }
                FNode::ALit(t) if once(&mut self.tried, 10) => {
                    let n = self.g.tables[t as usize].len() as u128;
                    self.add(
                        Bound::Le(Side::num(n), Side::one(Qty::Len(x))),
                        Why::Literal(x),
                        vec![],
                    );
                }
                FNode::WVar(j) if Some(j) == self.ctr => {
                    if once(&mut self.tried, 1) {
                        self.add(Bound::Le(Side::num(1), Side::one(q)), Why::Turns(x), vec![]);
                    }
                }
                FNode::And(a, b) if self.word_bounds && once(&mut self.tried, 13) => {
                    for m in [a, b] {
                        self.add(
                            Bound::Le(Side::one(q), Side::one(Qty::Node(m))),
                            Why::MaskVar(x, m),
                            vec![],
                        );
                    }
                }
                FNode::WDiv(a, _) if self.word_bounds && once(&mut self.tried, 14) => {
                    self.add(
                        Bound::Le(Side::one(q), Side::one(Qty::Node(a))),
                        Why::DivUp(x),
                        vec![],
                    );
                }
                FNode::WSub(a, b) => {
                    let (qa, qb) = (Qty::Node(a), Qty::Node(b));
                    if !self.tried.contains(&(2, x)) {
                        if let Some(uses) = self
                            .countdown_le(b, a)
                            .or_else(|| self.prove(&Side::one(qb), &Side::one(qa)))
                        {
                            self.tried.insert((2, x));
                            let needs = uses.iter().map(|u| u.0).collect();
                            self.add(
                                Bound::Le(Side::of(&[(q, 1), (qb, 1)], 0), Side::one(qa)),
                                Why::SubUp(x, uses),
                                needs,
                            );
                        }
                    }
                    if self.tried.contains(&(2, x)) && !self.tried.contains(&(3, x)) {
                        let under = self
                            .countdown_le(b, a)
                            .or_else(|| self.prove(&Side::one(qb), &Side::one(qa)));
                        let word = self.prove_within(&Side::of(&[(qa, 1)], 1));
                        if let (Some(uses), Some(word)) = (under, word) {
                            self.tried.insert((3, x));
                            let needs = uses.iter().chain(&word).map(|u| u.0).collect();
                            self.add(
                                Bound::Le(Side::one(qa), Side::of(&[(q, 1), (qb, 1)], 0)),
                                Why::SubDown(x, uses, word),
                                needs,
                            );
                        }
                    }
                }
                FNode::WAdd(a, b) => {
                    let sum = Side::of(&[(Qty::Node(a), 1), (Qty::Node(b), 1)], 0);
                    if once(&mut self.tried, 4) {
                        self.add(Bound::Le(Side::one(q), sum.clone()), Why::AddUp(x), vec![]);
                    }
                    if self.more && !self.tried.contains(&(9, x)) {
                        if let Some(word) = self.prove_within(&Side {
                            k: 1,
                            ..sum.clone()
                        }) {
                            self.tried.insert((9, x));
                            let needs = word.iter().map(|u| u.0).collect();
                            self.add(Bound::Le(sum, Side::one(q)), Why::AddDown(x, word), needs);
                        }
                    }
                }
                FNode::WMul(a, b) => {
                    // Preserve source operand order in the certificate.
                    if self.word_bounds && !matches!(self.g.nodes[a as usize], FNode::Num(_)) {
                        if let FNode::Num(k) = self.g.nodes[b as usize] {
                            if let Some(k) = small(k).and_then(|v| u64::try_from(v).ok()) {
                                if once(&mut self.tried, 5) {
                                    self.add(
                                        Bound::Le(Side::one(q), Side::of(&[(Qty::Node(a), k)], 0)),
                                        Why::MulRight(x),
                                        vec![],
                                    );
                                }
                            }
                        }
                    }
                    if let FNode::Num(k) = self.g.nodes[a as usize] {
                        if let (Some(k), true) = (
                            small(k).and_then(|k| u64::try_from(k).ok()),
                            once(&mut self.tried, 5),
                        ) {
                            let product = Side::of(&[(Qty::Node(b), k)], 0);
                            self.add(
                                Bound::Le(Side::one(q), product.clone()),
                                Why::MulUp(x),
                                vec![],
                            );
                            // A blocked turn starts at k*r. Its lower bound needs
                            // a no-wrap witness, even when k is a small constant.
                            if matches!(k, 2 | 4)
                                && matches!(self.g.nodes[b as usize], FNode::WVar(j) if Some(j) == self.ctr)
                            {
                                if let Some((_, at)) = self.ceiling(b).filter(|(n, _)| {
                                    n.checked_mul(k.into()).is_some_and(|v| v < WORD as u128)
                                }) {
                                    self.add(
                                        Bound::Le(product, Side::one(q)),
                                        Why::MulDown(x, vec![(at, k)]),
                                        vec![at],
                                    );
                                }
                            }
                        }
                    }
                }
                FNode::ShlBy(s, a) => {
                    if let FNode::ShrBy(t, input) = self.g.nodes[a as usize] {
                        if t == s && self.word_bounds && once(&mut self.tried, 16) {
                            self.add(
                                Bound::Le(Side::one(q), Side::one(Qty::Node(input))),
                                Why::ShrShlLe(x, s, a, input),
                                vec![],
                            );
                            self.aligned_step(x, s, a, input);
                        }
                    }
                    if let FNode::Num(k) = self.g.nodes[s as usize] {
                        if let (Some(k), true) =
                            (small(k).filter(|&k| k < 60), once(&mut self.tried, 15))
                        {
                            self.add(
                                Bound::Le(Side::one(q), Side::of(&[(Qty::Node(a), 1 << k)], 0)),
                                Why::ShlUp(x),
                                vec![],
                            );
                        }
                    } else if self.word_bounds {
                        // A masked or independently bounded shift can be
                        // charged at its worst lane. The checker replays
                        // the evidence for the shift before using 2^k.
                        if let FNode::And(u, v) = self.g.nodes[s as usize] {
                            for mask in [u, v] {
                                if let FNode::Num(m) = self.g.nodes[mask as usize] {
                                    if let Some(k) = small(m).filter(|&k| k < 60) {
                                        self.add(
                                            Bound::Le(Side::one(Qty::Node(s)), Side::num(k)),
                                            Why::Mask(s, mask),
                                            vec![],
                                        );
                                    }
                                }
                            }
                        }
                        if let Some((k, at)) = self.ceiling(s).filter(|&(k, _)| k < 60) {
                            let scale = Side::of(&[(Qty::Node(a), 1 << k)], 0);
                            self.add(
                                Bound::Le(Side::one(q), scale),
                                Why::ShlBound(x, k as u32, vec![(at, 1)]),
                                vec![at],
                            );
                        }
                    }
                }
                FNode::ShrBy(s, a) => {
                    if self.word_bounds
                        && once(&mut self.tried, 17)
                        && !matches!(self.g.nodes[s as usize], FNode::Num(_))
                    {
                        if let Some(&at) = self
                            .index
                            .get(&Bound::Le(Side::num(1), Side::one(Qty::Node(s))))
                        {
                            if let Some((end, input)) = self.exclusive(a) {
                                if let Some(limit) = end
                                    .checked_next_power_of_two()
                                    .filter(|&v| (2..=1 << 60).contains(&v))
                                {
                                    let k = limit.ilog2() - 1;
                                    let needs = std::iter::once(at)
                                        .chain(input.iter().map(|u| u.0))
                                        .collect();
                                    self.add(
                                        Bound::Le(Side::one(q), Side::num(limit / 2 - 1)),
                                        Why::ShrBound(x, s, a, k, vec![(at, 1)], input),
                                        needs,
                                    );
                                }
                            }
                        }
                    }
                    if let FNode::Num(k) = self.g.nodes[s as usize] {
                        if let (Some(k), true) =
                            (small(k).filter(|&k| k < 60), once(&mut self.tried, 6))
                        {
                            self.add(
                                Bound::Le(Side::of(&[(q, 1 << k)], 0), Side::one(Qty::Node(a))),
                                Why::ShrUp(x),
                                vec![],
                            );
                        }
                    }
                }
                FNode::ANew(..) | FNode::ASet(..) | FNode::AIte(..) | FNode::ACopy(..) => {
                    if once(&mut self.tried, 7) {
                        let r = match self.g.nodes[x as usize] {
                            FNode::AIte(c, a, _)
                                if self.hot
                                    && self.g.nodes[c as usize] == FNode::Num(U256::ONE) =>
                            {
                                a
                            }
                            _ => root(self.g, x),
                        };
                        if r != x {
                            self.add(
                                Bound::Le(Side::one(Qty::Len(x)), Side::one(Qty::Len(r))),
                                Why::Long(x, r),
                                vec![],
                            );
                            let alias = self.add(
                                Bound::Le(Side::one(Qty::Len(r)), Side::one(Qty::Len(x))),
                                Why::Long(r, x),
                                vec![],
                            );
                            if self.hot {
                                self.expand.insert(Key::Q(Qty::Len(x)), alias);
                            }
                        } else if let FNode::ANew(n, _) = self.g.nodes[x as usize] {
                            self.add(
                                Bound::Le(Side::one(Qty::Len(x)), Side::one(Qty::Node(n))),
                                Why::Made(x, true),
                                vec![],
                            );
                            self.add(
                                Bound::Le(Side::one(Qty::Node(n)), Side::one(Qty::Len(x))),
                                Why::Made(x, false),
                                vec![],
                            );
                        }
                    }
                }
                FNode::Ite(t, p, r) => {
                    if !self.tried.contains(&(8, x)) {
                        let sign = self.known.iter().enumerate().find_map(|(at, b)| match *b {
                            Bound::Sign(n, nz) if n == t => Some((at, nz)),
                            _ => None,
                        });
                        if let Some((at, nz)) = sign {
                            self.tried.insert((8, x));
                            let side = Qty::Node(if nz { p } else { r });
                            self.add(
                                Bound::Le(Side::one(q), Side::one(side)),
                                Why::Pick(at, x, true),
                                vec![at],
                            );
                            self.add(
                                Bound::Le(Side::one(side), Side::one(q)),
                                Why::Pick(at, x, false),
                                vec![at],
                            );
                        }
                    }
                }
                _ => {}
            }
        }
    }
}
