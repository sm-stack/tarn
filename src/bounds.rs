//! Bounds between the nodes of a kernel that keeps arrays, and the
//! accesses they pay for: an entry read or written whose index is shown
//! below its array's length is laid with no test (`arrays::flatten`).
//!
//! A bound is one sum of quantities at most another, a quantity being a
//! node, an array's length or a value fixed around a body (`Ghost`); what
//! a bound comes from is named (`Why`), and a bound owed is shown as known
//! bounds added, each times a number. All of it is what the Lean checker
//! reads (`Facts.lean`, `ArrLoop.lean`): this module only finds it, and
//! writes it as lines of the facts for the generator to copy. A loop's
//! bounds at its head are guessed from a few shapes, kept where the entry
//! owes them and a turn keeps them: by a turn's end as it is, or on each
//! side of one test of the turn.
//!
//! An access is also laid with no test where only the tests on the way
//! to it show its index (`paths`): each node has the tests of every way
//! that needs it (`needs`), a side of a choice its test, what a turn
//! that goes on needs its stop's. A test that is an OR or an AND is
//! taken a side at a time where the first side shows what the second
//! reads (`Cut`). A store one side of a choice of arrays makes is made
//! there (`Found::stores`). The layout holds each such access to its
//! tests (`FGraph::held`).
//!
//! What it does not do: search beyond those shapes; a turn's bounds by
//! more than one test at a time. Shared bodies keep only the invariants
//! proved at every entry. Losing a fact triggers replay of earlier sites.
//! Nothing here is trusted: a bound that does not hold is refused by the
//! checker, and the artifact with it. A turn's bounds a side at a time
//! (`BR b way t:s`) and the lower bound of a sum (`addDown`) are
//! written, with the shape of a word and the turns left, only where
//! they pay for an access that is tested without them (`find`).

use crate::graph::{Requirement, Body, FGraph, FNode, LoopSpec};
use ruint::aliases::U256;
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Qty {
    Node(u32),
    Len(u32),
    Ghost(u32),
}

/// A sum of quantities, each times a number, and a number.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Side {
    pub ts: Vec<(Qty, u64)>,
    pub k: u128,
}

impl Side {
    fn one(q: Qty) -> Side {
        Side { ts: vec![(q, 1)], k: 0 }
    }
    fn num(k: u128) -> Side {
        Side { ts: vec![], k }
    }
    fn of(ts: &[(Qty, u64)], k: u128) -> Side {
        Side { ts: ts.to_vec(), k }
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Bound {
    Le(Side, Side),
    Sign(u32, bool),
}

/// Bounds named with the number each is taken times.
type Uses = Vec<(usize, u64)>;

/// Where a bound comes from, as `Why` of `Facts.lean`.
#[derive(Clone, PartialEq, Debug)]
pub enum Why {
    Known(u32),
    Flip(usize),
    Neither(usize, bool),
    Below(usize),
    Size(u32),
    SizeWord(u32),
    SizeDown(u32, Uses),
    Fixed(u32, bool),
    Same(usize, bool),
    Strict(usize, Uses),
    Num(u32, bool),
    Turns(u32),
    SubUp(u32, Uses),
    SubDown(u32, Uses, Uses),
    AddUp(u32),
    /// `a + b` where the sum is a word: at least the two added. A bound
    /// that rests on it is tried only where nothing else shows what is
    /// asked.
    AddDown(u32, Uses),
    ShlUp(u32),
    ShlBound(u32, u32, Uses),
    MulUp(u32),
    MulRight(u32),
    MulDown(u32, Uses),
    ShrUp(u32),
    ShrShlLe(u32, u32, u32, u32),
    AlignedStepUp(u32, u32, u32, u32, u32, u32, u32, Uses, Uses),
    ShrBound(u32, u32, u32, u32, Uses, Uses),
    Made(u32, bool),
    Literal(u32),
    Mask(u32, u32),
    MaskVar(u32, u32),
    DivUp(u32),
    Long(u32, u32),
    Pick(usize, u32, bool),
}

/// Bounds owed: those it starts from, by what they say, what gives the
/// rest, and for each bound owed the bounds it is the sum of, counted
/// through the first and then the second.
#[derive(Clone, Debug, Default)]
pub struct Cert {
    pub hyps: Vec<Bound>,
    pub whys: Vec<Why>,
    pub uses: Vec<Uses>,
}

/// A test that is an OR or an AND of two tests, taken a side at a time:
/// the second side is computed only where the first leaves the test
/// open, zero for an OR and not zero for an AND.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Cut {
    pub first: u32,
    pub second: u32,
    pub and: bool,
}

/// A test on the way to a node: the node tested, and whether it is not
/// zero there.
pub type Test = (u32, bool);

/// What was found: for the kernel and then each body, the reads and the
/// stores whose index is below the length wherever they are made
/// (`free`); the reads where it is so only on the ways that need them,
/// each with the tests that show it (`held`); the stores a choice of
/// arrays makes on its side alone, by the choice, with the store and the
/// tests of that side (`stores`); the tests taken a side at a time
/// (`cuts`); and the lines of the facts.
#[derive(Clone, Debug, Default)]
pub struct Found {
    /// Per body, the first LT that can replace the counter (BZ and BP in lines).
    pub guards: HashMap<usize, u32>,
    pub free: Vec<HashSet<u32>>,
    pub held: Vec<HashMap<u32, Vec<Test>>>,
    pub stores: Vec<HashMap<u32, (u32, Vec<Test>)>>,
    pub cuts: Vec<HashMap<u32, Cut>>,
    pub lines: Vec<String>,
}

/// The node a test is of through its ISZEROs, and whether the test is
/// zero where that node is not.
pub fn base(g: &FGraph, mut c: u32) -> (u32, bool) {
    let mut flip = false;
    while let FNode::IsZero(x) = g.nodes[c as usize] {
        (c, flip) = (x, !flip);
    }
    (c, flip)
}

/// A node that is 0 or 1.
fn bit(g: &FGraph, c: u32) -> bool {
    match g.nodes[c as usize] {
        FNode::Lt(..) | FNode::Eq(..) | FNode::IsZero(_) | FNode::SLt(..) => true,
        FNode::And(a, b) | FNode::Or(a, b) => bit(g, a) && bit(g, b),
        _ => false,
    }
}

/// The test `o` as one that may be taken a side at a time.
fn cut_of(g: &FGraph, o: u32) -> Option<Cut> {
    match g.nodes[o as usize] {
        FNode::Or(first, second) => Some(Cut { first, second, and: false }),
        FNode::And(first, second) if bit(g, first) && bit(g, second) => Some(Cut { first, second, and: true }),
        _ => None,
    }
}

// Search sentinel above any literal admitted by small(). The checker
// receives 2^256 and validates the entire linear combination at that
// precision. The sentinel must never be emitted as a numeric bound.
const WORD: i128 = 1 << 100;

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
enum Key {
    One,
    Q(Qty),
}

type Lin = BTreeMap<Key, i128>;

fn lin_add(lin: &mut Lin, side: &Side, by: i128) -> Option<()> {
    for &(q, a) in &side.ts {
        let e = lin.entry(Key::Q(q)).or_insert(0);
        *e = e.checked_add(by.checked_mul(a as i128)?)?;
    }
    let e = lin.entry(Key::One).or_insert(0);
    *e = e.checked_add(by.checked_mul(i128::try_from(side.k).ok()?)?)?;
    Some(())
}

/// The array a node has the length of, as `aroot` of `Check.lean`.
fn root(g: &FGraph, a: u32) -> u32 {
    match g.nodes[a as usize] {
        FNode::ASet(b, ..) | FNode::ACopy(b, _) => root(g, b),
        FNode::AIte(_, x, y) if root(g, x) == root(g, y) => root(g, x),
        _ => a,
    }
}

// Literal sizes remain exact across copies and in-place writes. Keep
// products small and the depth bounded, as in Facts.fixedValue.
fn fixed_value(g: &FGraph, x: u32, depth: usize) -> Option<u128> {
    if depth == 0 { return None; }
    match g.nodes[x as usize] {
        FNode::Num(k) => small(k),
        FNode::ALen(a) => {
            let FNode::ANew(n, _) = g.nodes[root(g, a) as usize] else { return None };
            fixed_value(g, n, depth - 1)
        }
        FNode::WMul(a, b) => fixed_value(g, a, depth - 1)?.checked_mul(fixed_value(g, b, depth - 1)?)
            .filter(|&k| k < 1u128 << 64),
        _ => None,
    }
}

fn small(k: U256) -> Option<u128> {
    (k < U256::from(1u128 << 64)).then(|| k.to::<u128>())
}

/// What is known at a place of a unit, each bound with what it is from
/// and the bounds that needs.
#[derive(Clone)]
struct Ctx<'a> {
    g: &'a FGraph,
    ctr: Option<u32>,
    known: Vec<Bound>,
    // Cached once per premise. Only a negative coefficient can cancel
    // the next outstanding term. Keep insertion order for replay.
    deltas: Vec<Lin>,
    reduce: HashMap<Key, usize>,
    expand: HashMap<Key, usize>,
    reducers: HashMap<Key, Vec<usize>>,
    late: bool,
    hot: bool,
    word_bounds: bool,
    stride_bounds: bool,
    budget: u32,
    from: Vec<Option<(Why, Vec<usize>)>>,
    index: HashMap<Bound, usize>,
    tried: HashSet<(u8, u32)>,
    /// Whether the lower bound of a sum is among the reasons (`Finder::more`).
    more: bool,
}

impl<'a> Ctx<'a> {
    fn new(g: &'a FGraph, ctr: Option<u32>, hyps: &[Bound]) -> Ctx<'a> {
        let mut ctx = Ctx { g, ctr, known: Vec::new(), deltas: Vec::new(), reduce: HashMap::new(), expand: HashMap::new(), reducers: HashMap::new(), late: false, hot: false, word_bounds: false, stride_bounds: false, budget: 20_000, from: Vec::new(), index: HashMap::new(), tried: HashSet::new(), more: false };
        hyps.iter().for_each(|b| ctx.hyp(b.clone()));
        ctx
    }

    fn record(&mut self, b: Bound) {
        let at = self.known.len();
        let mut delta = Lin::new();
        if let Bound::Le(l, r) = &b {
            if lin_add(&mut delta, r, 1).and_then(|_| lin_add(&mut delta, l, -1)).is_some() {
                delta.retain(|_, v| *v != 0);
                for (&key, &v) in &delta {
                    if v < 0 { self.reducers.entry(key).or_default().push(at); }
                }
            }
        }
        self.deltas.push(delta);
        self.index.insert(b.clone(), at);
        self.known.push(b);
    }

    fn hyp(&mut self, b: Bound) {
        if !self.index.contains_key(&b) {
            self.record(b);
            self.from.push(None);
        }
    }

    fn add(&mut self, b: Bound, why: Why, needs: Vec<usize>) -> usize {
        if let Some(&at) = self.index.get(&b) {
            return at;
        }
        self.record(b);
        if self.hot {
            let at = self.known.len() - 1;
            match why {
                Why::SubUp(x, _) | Why::DivUp(x) | Why::AddUp(x) | Why::Num(x, true) | Why::Pick(_, x, true) => {
                    self.reduce.insert(Key::Q(Qty::Node(x)), at);
                }
                Why::MulDown(x, _) | Why::SubDown(x, ..) | Why::SizeDown(x, _) | Why::AddDown(x, _) |
                Why::Num(x, false) | Why::Pick(_, x, false) => {
                    self.expand.insert(Key::Q(Qty::Node(x)), at);
                }
                Why::Made(x, up) => {
                    let map = if up { &mut self.reduce } else { &mut self.expand };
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
    fn assume(&mut self, x: u32, nz: bool) {
        let at = self.add(Bound::Sign(x, nz), Why::Known(x), vec![]);
        self.down(at);
    }

    fn down(&mut self, at: usize) {
        let Bound::Sign(n, nz) = self.known[at] else { return };
        match self.g.nodes[n as usize] {
            FNode::IsZero(m) => {
                let next = self.add(Bound::Sign(m, !nz), Why::Flip(at), vec![at]);
                self.down(next);
            }
            FNode::Or(a, b) if !nz => {
                for (side, first) in [(a, true), (b, false)] {
                    let next = self.add(Bound::Sign(side, false), Why::Neither(at, first), vec![at]);
                    self.down(next);
                }
            }
            FNode::Eq(a, b) if self.more => {
                let (l, r) = (Side::one(Qty::Node(a)), Side::one(Qty::Node(b)));
                if nz {
                    self.add(Bound::Le(l.clone(), r.clone()), Why::Same(at, true), vec![at]);
                    self.add(Bound::Le(r, l), Why::Same(at, false), vec![at]);
                } else if let Some(uses) = self.prove(&l, &r) {
                    let mut needs = vec![at];
                    needs.extend(uses.iter().map(|u| u.0));
                    self.add(Bound::Le(Side { k: 1, ..l }, r), Why::Strict(at, uses), needs);
                }
            }
            FNode::Lt(a, b) => {
                let (qa, qb) = (Qty::Node(a), Qty::Node(b));
                let le = if nz { Bound::Le(Side::of(&[(qa, 1)], 1), Side::one(qb)) } else { Bound::Le(Side::one(qb), Side::one(qa)) };
                self.add(le, Why::Below(at), vec![at]);
            }
            _ => {}
        }
    }

    /// A test the path passed, by the node it is of: that node, and
    /// each test of it a choice of the unit is on, so that the choice is
    /// known to be its side.
    fn assume_all(&mut self, o: u32, nz: bool) {
        self.assume(o, nz);
        for id in 0..self.g.nodes.len() {
            let (FNode::Ite(c, ..) | FNode::AIte(c, ..)) = self.g.nodes[id] else { continue };
            let (of, flip) = base(self.g, c);
            if of == base(self.g, o).0 && c != o {
                self.assume(c, (nz != base(self.g, o).1) != flip);
            }
        }
    }

    // One live turn supplies k <= k*r. Subtract only a known
    // literal, using subDown and mulDown for the two no-wrap steps.
    fn countdown_lower(&self, x: u32, mut min: u128) -> Option<Uses> {
        let node = |i| Side::one(Qty::Node(i));
        let fact = |l, r| self.index.get(&Bound::Le(l, r)).copied();
        let mut uses = Vec::new();
        let product = match self.g.nodes[x as usize] {
            FNode::WSub(m, d) => {
                let FNode::Num(off) = self.g.nodes[d as usize] else { return None };
                let off = small(off)?;
                min = min.checked_add(off)?;
                let sum = Side::of(&[(Qty::Node(x), 1), (Qty::Node(d), 1)], 0);
                uses.push((fact(node(m), sum)?, 1));
                uses.push((fact(node(d), Side::num(off))?, 1));
                m
            }
            _ => x,
        };
        let FNode::WMul(c, r) = self.g.nodes[product as usize] else { return None };
        let FNode::Num(k) = self.g.nodes[c as usize] else { return None };
        let k = u64::try_from(k).ok()?;
        if min > k.into() { return None; }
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
        let FNode::WMul(c, r) = self.g.nodes[product as usize] else { return None };
        let FNode::Num(k) = self.g.nodes[c as usize] else { return None };
        let scaled = Side::of(&[(Qty::Node(r), u64::try_from(k).ok()?)], 0);
        uses.push((*self.index.get(&Bound::Le(node(product), scaled.clone()))?, 1));
        uses.push((*self.index.get(&Bound::Le(scaled, node(n)))?, 1));
        Some(uses)
    }

    fn aligned_step(&mut self, x: u32, s: u32, y: u32, a: u32) {
        let Some((shift, at)) = self.ceiling(s) else { return };
        let Some((end, input)) = self.exclusive(a) else { return };
        let Some(limit) = end.checked_next_power_of_two() else { return };
        let k = limit.ilog2();
        if k >= 60 || shift > k.into() { return; }
        for (d, op) in self.g.nodes.iter().enumerate() {
            let FNode::ShlBy(t, one) = *op else { continue };
            if s != t || self.g.nodes[one as usize] != FNode::Num(U256::ONE) { continue; }
            let d = d as u32;
            let needs = std::iter::once(at).chain(input.iter().map(|u| u.0)).collect();
            self.add(Bound::Le(Side::of(&[(Qty::Node(x),1),(Qty::Node(d),1)], 0), Side::num(limit)),
                Why::AlignedStepUp(x,s,y,a,d,one,k,vec![(at,1)],input), needs);
            break;
        }
    }

    /// The bounds each node gives, where what one needs is known by now.
    fn refresh(&mut self) {
        for x in 0..self.g.nodes.len() as u32 {
            let (q, once) = (Qty::Node(x), |tried: &mut HashSet<(u8, u32)>, rule: u8| tried.insert((rule, x)));
            if self.more && matches!(self.g.nodes[x as usize], FNode::ALen(_) | FNode::WMul(..)) && once(&mut self.tried, 12) {
                if let Some(k) = fixed_value(self.g, x, 4) {
                    self.add(Bound::Le(Side::one(q), Side::num(k)), Why::Fixed(x, true), vec![]);
                    self.add(Bound::Le(Side::num(k), Side::one(q)), Why::Fixed(x, false), vec![]);
                }
            }
            match self.g.nodes[x as usize] {
                FNode::Num(k) => {
                    if let (Some(k), true) = (small(k), once(&mut self.tried, 0)) {
                        self.add(Bound::Le(Side::one(q), Side::num(k)), Why::Num(x, true), vec![]);
                        self.add(Bound::Le(Side::num(k), Side::one(q)), Why::Num(x, false), vec![]);
                    }
                }
                FNode::ALen(a) if self.more && once(&mut self.tried, 11) => {
                    self.add(Bound::Le(Side::one(q), Side::one(Qty::Len(a))), Why::Size(x), vec![]);
                    if self.hot {
                        self.add(Bound::Le(Side::of(&[(q, 1)], 1), Side::num(WORD as u128)), Why::SizeWord(x), vec![]);
                        if let Some(word) = self.prove_within(&Side::of(&[(Qty::Len(a), 1)], 1)) {
                            let needs = word.iter().map(|u| u.0).collect();
                            self.add(Bound::Le(Side::one(Qty::Len(a)), Side::one(q)), Why::SizeDown(x, word), needs);
                        }
                    }
                }
                FNode::ALit(t) if once(&mut self.tried, 10) => {
                    let n = self.g.tables[t as usize].len() as u128;
                    self.add(Bound::Le(Side::num(n), Side::one(Qty::Len(x))), Why::Literal(x), vec![]);
                }
                FNode::WVar(j) if Some(j) == self.ctr => {
                    if once(&mut self.tried, 1) {
                        self.add(Bound::Le(Side::num(1), Side::one(q)), Why::Turns(x), vec![]);
                    }
                }
                FNode::And(a, b) if self.word_bounds && once(&mut self.tried, 13) => {
                    for m in [a,b] {
                        self.add(Bound::Le(Side::one(q), Side::one(Qty::Node(m))), Why::MaskVar(x, m), vec![]);
                    }
                }
                FNode::WDiv(a, _) if self.word_bounds && once(&mut self.tried, 14) => {
                    self.add(Bound::Le(Side::one(q), Side::one(Qty::Node(a))), Why::DivUp(x), vec![]);
                }
                FNode::WSub(a, b) => {
                    let (qa, qb) = (Qty::Node(a), Qty::Node(b));
                    if !self.tried.contains(&(2, x)) {
                        if let Some(uses) = self.countdown_le(b, a).or_else(|| self.prove(&Side::one(qb), &Side::one(qa))) {
                            self.tried.insert((2, x));
                            let needs = uses.iter().map(|u| u.0).collect();
                            self.add(Bound::Le(Side::of(&[(q, 1), (qb, 1)], 0), Side::one(qa)), Why::SubUp(x, uses), needs);
                        }
                    }
                    if self.tried.contains(&(2, x)) && !self.tried.contains(&(3, x)) {
                        let under = self.countdown_le(b, a).or_else(|| self.prove(&Side::one(qb), &Side::one(qa)));
                        let word = self.prove_within(&Side::of(&[(qa, 1)], 1));
                        if let (Some(uses), Some(word)) = (under, word) {
                            self.tried.insert((3, x));
                            let needs = uses.iter().chain(&word).map(|u| u.0).collect();
                            self.add(Bound::Le(Side::one(qa), Side::of(&[(q, 1), (qb, 1)], 0)), Why::SubDown(x, uses, word), needs);
                        }
                    }
                }
                FNode::WAdd(a, b) => {
                    let sum = Side::of(&[(Qty::Node(a), 1), (Qty::Node(b), 1)], 0);
                    if once(&mut self.tried, 4) {
                        self.add(Bound::Le(Side::one(q), sum.clone()), Why::AddUp(x), vec![]);
                    }
                    if self.more && !self.tried.contains(&(9, x)) {
                        if let Some(word) = self.prove_within(&Side { k: 1, ..sum.clone() }) {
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
                                    self.add(Bound::Le(Side::one(q), Side::of(&[(Qty::Node(a), k)], 0)), Why::MulRight(x), vec![]);
                                }
                            }
                        }
                    }
                    if let FNode::Num(k) = self.g.nodes[a as usize] {
                        if let (Some(k), true) = (small(k).and_then(|k| u64::try_from(k).ok()), once(&mut self.tried, 5)) {
                            let product = Side::of(&[(Qty::Node(b), k)], 0);
                            self.add(Bound::Le(Side::one(q), product.clone()), Why::MulUp(x), vec![]);
                            // A blocked turn starts at k*r. Its lower bound needs
                            // a no-wrap witness, even when k is a small constant.
                            if matches!(k, 2 | 4) && matches!(self.g.nodes[b as usize], FNode::WVar(j) if Some(j) == self.ctr) {
                                if let Some((_, at)) = self.ceiling(b).filter(|(n, _)| n.checked_mul(k.into()).is_some_and(|v| v < WORD as u128)) {
                                    self.add(Bound::Le(product, Side::one(q)), Why::MulDown(x, vec![(at, k)]), vec![at]);
                                }
                            }
                        }
                    }
                }
                FNode::ShlBy(s, a) => {
                    if let FNode::ShrBy(t, input) = self.g.nodes[a as usize] {
                        if t == s && self.word_bounds && once(&mut self.tried, 16) {
                            self.add(Bound::Le(Side::one(q), Side::one(Qty::Node(input))),
                                Why::ShrShlLe(x, s, a, input), vec![]);
                            self.aligned_step(x, s, a, input);
                        }
                    }
                    if let FNode::Num(k) = self.g.nodes[s as usize] {
                        if let (Some(k), true) = (small(k).filter(|&k| k < 60), once(&mut self.tried, 15)) {
                            self.add(Bound::Le(Side::one(q), Side::of(&[(Qty::Node(a), 1 << k)], 0)), Why::ShlUp(x), vec![]);
                        }
                    } else if self.word_bounds {
                        // A masked or independently bounded shift can be
                        // charged at its worst lane. The checker replays
                        // the evidence for the shift before using 2^k.
                        if let FNode::And(u, v) = self.g.nodes[s as usize] {
                            for mask in [u, v] {
                                if let FNode::Num(m) = self.g.nodes[mask as usize] {
                                    if let Some(k) = small(m).filter(|&k| k < 60) {
                                        self.add(Bound::Le(Side::one(Qty::Node(s)), Side::num(k)), Why::Mask(s, mask), vec![]);
                                    }
                                }
                            }
                        }
                        if let Some((k, at)) = self.ceiling(s).filter(|&(k, _)| k < 60) {
                            let scale = Side::of(&[(Qty::Node(a), 1 << k)], 0);
                            self.add(Bound::Le(Side::one(q), scale), Why::ShlBound(x, k as u32, vec![(at, 1)]), vec![at]);
                        }
                    }
                }
                FNode::ShrBy(s, a) => {
                    if self.word_bounds && once(&mut self.tried, 17) &&
                        !matches!(self.g.nodes[s as usize], FNode::Num(_)) {
                        if let Some(&at) = self.index.get(&Bound::Le(Side::num(1), Side::one(Qty::Node(s)))) {
                            if let Some((end, input)) = self.exclusive(a) {
                                if let Some(limit) = end.checked_next_power_of_two().filter(|&v| (2..=1<<60).contains(&v)) {
                                    let k = limit.ilog2() - 1;
                                    let needs = std::iter::once(at).chain(input.iter().map(|u| u.0)).collect();
                                    self.add(Bound::Le(Side::one(q), Side::num(limit / 2 - 1)),
                                        Why::ShrBound(x, s, a, k, vec![(at, 1)], input), needs);
                                }
                            }
                        }
                    }
                    if let FNode::Num(k) = self.g.nodes[s as usize] {
                        if let (Some(k), true) = (small(k).filter(|&k| k < 60), once(&mut self.tried, 6)) {
                            self.add(Bound::Le(Side::of(&[(q, 1 << k)], 0), Side::one(Qty::Node(a))), Why::ShrUp(x), vec![]);
                        }
                    }
                }
                FNode::ANew(..) | FNode::ASet(..) | FNode::AIte(..) | FNode::ACopy(..) => {
                    if once(&mut self.tried, 7) {
                        let r = match self.g.nodes[x as usize] {
                            FNode::AIte(c, a, _) if self.hot && self.g.nodes[c as usize] == FNode::Num(U256::ONE) => a,
                            _ => root(self.g, x),
                        };
                        if r != x {
                            self.add(Bound::Le(Side::one(Qty::Len(x)), Side::one(Qty::Len(r))), Why::Long(x, r), vec![]);
                            let alias = self.add(Bound::Le(Side::one(Qty::Len(r)), Side::one(Qty::Len(x))), Why::Long(r, x), vec![]);
                            if self.hot { self.expand.insert(Key::Q(Qty::Len(x)), alias); }
                        } else if let FNode::ANew(n, _) = self.g.nodes[x as usize] {
                            self.add(Bound::Le(Side::one(Qty::Len(x)), Side::one(Qty::Node(n))), Why::Made(x, true), vec![]);
                            self.add(Bound::Le(Side::one(Qty::Node(n)), Side::one(Qty::Len(x))), Why::Made(x, false), vec![]);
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
                            self.add(Bound::Le(Side::one(q), Side::one(side)), Why::Pick(at, x, true), vec![at]);
                            self.add(Bound::Le(Side::one(side), Side::one(q)), Why::Pick(at, x, false), vec![at]);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// A sum shown to be a word: below a number far below 2^256.
    fn prove_within(&self, l: &Side) -> Option<Uses> {
        self.prove(l, &Side::num(WORD as u128))
    }

    /// `l ≤ r` as known bounds added, each times a number: `follows`.
    fn prove(&self, l: &Side, r: &Side) -> Option<Uses> {
        self.prove_using(l, r, true)
    }

    fn prove_using(&self, l: &Side, r: &Side, include_hyps: bool) -> Option<Uses> {
        if self.hot && include_hyps {
            if let Some(i) = self.index.get(&Bound::Le(l.clone(), r.clone())) { return Some(vec![(*i, 1)]); }
        }
        let mut net = Lin::new();
        lin_add(&mut net, l, 1)?;
        lin_add(&mut net, r, -1)?;
        // First with the reasons the checker has, then with all.
        let budget = self.budget;
        let (mut seen, mut left, mut used) = (rustc_hash::FxHashSet::default(), budget, Vec::new());
        let mut attempt = |late: bool| {
            seen.clear();
            used.clear();
            left = budget;
            if !late && self.hot && include_hyps && guided(self, &net, &mut used) { return true; }
            used.clear();
            let mut terms = net.iter().filter(|(_, v)| **v != 0).map(|(&k, &v)| (k, v)).collect();
            search(self, (include_hyps, late), &mut terms, if self.hot { 14 } else { 9 }, &mut seen, &mut left, &mut used)
        };
        let found = attempt(false) || self.late && attempt(true);
        found.then(|| {
            let mut uses: Uses = Vec::new();
            for at in used {
                match uses.iter_mut().find(|u| u.0 == at) {
                    Some(u) => u.1 += 1,
                    None => uses.push((at, 1)),
                }
            }
            uses
        })
    }

    // A previous exit can supply the bound verbatim. Avoid spending
    // the search budget on combinations of unrelated literals first.
    fn prove_shape(&self, l: &Side, r: &Side, fixed: bool) -> Option<Uses> {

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
                    if let (Some(&lo), Some(&hi)) = (self.index.get(&Bound::Le(l.clone(), mid.clone())),
                        self.index.get(&Bound::Le(mid, len.clone()))) {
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

    /// A candidate length from an allocation or a previous loop's exit.
    fn length_floor(&self, a: u32) -> Option<u128> {
        let a = root(self.g, a);
        if let FNode::ANew(n, _) = self.g.nodes[a as usize] {
            if self.more { return fixed_value(self.g, n, 4); }
            if let FNode::Num(k) = self.g.nodes[n as usize] {
                return small(k);
            }
        }
        let len = Side::one(Qty::Len(a));
        self.known.iter().filter_map(|b| match b {
            Bound::Le(l, r) if l.ts.is_empty() && *r == len => Some(l.k),
            _ => None,
        }).max()
    }

    /// Prove x + 1 ≤ length using a literal length invariant. Walk the
    /// index backwards, scaling a fact once rather than searching k levels
    /// for k copies of it. Every substitution names a fact already known.
    fn fixed_index(&self, x: u32, a: u32) -> Option<Uses> {
        let limit = self.length_floor(a)?;
        let mut uses = self.prove_shape(&Side::num(limit), &Side::one(Qty::Len(a)), true)?;
        let (end, proof) = self.exclusive(x)?;
        uses.extend(proof);
        (end <= limit).then_some(uses)
    }

    // An exclusive ceiling for a linear expression. This is also the
    // premise for rounding up to the next power-of-two boundary.
    fn exclusive(&self, x: u32) -> Option<(u128, Uses)> {
        let mut uses = Vec::new();
        let mut need = BTreeMap::from([(x, 1u64)]);
        let mut total = 1u128;
        let mut saved = 0u128;
        while let Some((id, times)) = need.pop_last() {
            let here = Side::one(Qty::Node(id));
            let fact = |l, r| self.index.get(&Bound::Le(l, r)).copied();
            let add = |need: &mut BTreeMap<u32,u64>, i: u32, k: u64| -> Option<()> {
                let next = need.entry(i).or_default();
                *next = next.checked_add(times.checked_mul(k)?)?;
                Some(())
            };
            let at = match self.g.nodes[id as usize] {
                FNode::And(i, j) if self.word_bounds => {
                    // Prefer a term already in the sum, then a known ceiling.
                    let m = [i,j].into_iter().min_by_key(|m| {
                        (!need.contains_key(m), self.ceiling(*m).map_or(u128::MAX, |c| c.0))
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
                            if let Some((d, limit, at)) = self.known.iter().enumerate().find_map(|(at, b)| {
                                let Bound::Le(l, r) = b else { return None };
                                let &[(Qty::Node(v), 1), (Qty::Node(d), 1)] = l.ts.as_slice() else { return None };
                                (v == id && need.contains_key(&d) && r.ts.is_empty()).then_some((d, r.k, at))
                            }) {
                                let n = need.get_mut(&d)?;
                                *n = n.saturating_sub(times);
                                if *n == 0 { need.remove(&d); }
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
                    let (c, i) = if matches!(self.g.nodes[c as usize], FNode::Num(_)) { (c, i) } else { (i, c) };
                    let FNode::Num(k) = self.g.nodes[c as usize] else { return None };
                    let k = u64::try_from(k).ok()?;
                    if k != 0 { add(&mut need, i, k)?; }
                    fact(here, Side::of(&[(Qty::Node(i), k)], 0))?
                }
                FNode::WSub(n, r) => {
                    // subUp excludes underflow. Save one when r is live,
                    // then keep walking n (it can itself be k*turns-d).
                    let under = fact(Side::of(&[(Qty::Node(id), 1), (Qty::Node(r), 1)], 0), Side::one(Qty::Node(n)))?;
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
    fn stride_index(&self, x: u32, a: u32) -> Option<Uses> {
        if !self.stride_bounds { return None; }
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
                    let (term, (off, at)) = [(u,v), (v,u)].into_iter()
                        .filter_map(|(term, c)| Some((term, self.ceiling(c)?)))
                        .min_by_key(|(_, (off, _))| *off)?;
                    offset = offset.checked_add(off.checked_mul(k.into())?)?;
                    uses.push((at, k));
                    uses.push((fact(node(i), Side::of(&[(Qty::Node(u), 1), (Qty::Node(v), 1)], 0))?, k));
                    i = term;
                    continue;
                }
                FNode::WMul(u, v) => {
                    let (c, term) = if matches!(self.g.nodes[u as usize], FNode::Num(_)) { (u,v) } else { (v,u) };
                    let FNode::Num(m) = self.g.nodes[c as usize] else { return None };
                    (term, u64::try_from(m).ok()?)
                }
                FNode::ShlBy(c, term) => {
                    (term, self.shift_scale(c)?)
                }
                _ => break,
            };
            uses.push((fact(node(i), scale(next, factor))?, k));
            k = k.checked_mul(factor)?;
            i = next;
        }
        if offset >= u128::from(k) { return None; }
        let FNode::WSub(n, r) = self.g.nodes[i as usize] else { return None };
        uses.push((fact(Side::of(&[(Qty::Node(i), 1), (Qty::Node(r), 1)], 0), node(n))?, k));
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
        self.countdown_lower(r, 1)?.into_iter()
            .map(|(at, n)| Some((at, times.checked_mul(n)?))).collect()
    }

    fn shift_scale(&self, id: u32) -> Option<u64> {
        let shift = match self.g.nodes[id as usize] {
            FNode::Num(n) => u32::try_from(n).ok()?,
            _ => u32::try_from(self.ceiling(id)?.0).ok()?,
        };
        1u64.checked_shl(shift)
    }

    fn ceiling(&self, id: u32) -> Option<(u128, usize)> {
        self.known.iter().enumerate().filter_map(|(at, b)| match b {
            Bound::Le(l, r) if r.ts.is_empty() && *l == Side::one(Qty::Node(id)) => Some((r.k, at)),
            _ => None,
        }).min()
    }

    /// The bounds `goals` rest on, put in order: those that are given,
    /// then those with a reason, each place renamed.
    fn cert(&self, goals: &[Uses]) -> Cert {
        let mut live = vec![false; self.known.len()];
        let mut stack: Vec<usize> = goals.iter().flatten().map(|u| u.0).collect();
        while let Some(at) = stack.pop() {
            if !std::mem::replace(&mut live[at], true) {
                if let Some((_, needs)) = &self.from[at] {
                    stack.extend(needs.iter().copied());
                }
            }
        }
        let given: Vec<usize> = (0..self.known.len()).filter(|&at| live[at] && self.from[at].is_none()).collect();
        let made: Vec<usize> = (0..self.known.len()).filter(|&at| live[at] && self.from[at].is_some()).collect();
        let name = |at: usize| match given.iter().position(|&g| g == at) {
            Some(place) => place,
            None => given.len() + made.iter().position(|&m| m == at).expect("a bound that is kept"),
        };
        let renamed = |uses: &Uses| -> Uses { uses.iter().map(|&(at, n)| (name(at), n)).collect() };
        let whys = made
            .iter()
            .map(|&at| match &self.from[at].as_ref().expect("a bound with a reason").0 {
                Why::Flip(i) => Why::Flip(name(*i)),
                Why::Neither(i, first) => Why::Neither(name(*i), *first),
                Why::Same(i, d) => Why::Same(name(*i), *d),
                Why::Strict(i, uses) => Why::Strict(name(*i), renamed(uses)),
                Why::Below(i) => Why::Below(name(*i)),
                Why::SizeDown(x, uses) => Why::SizeDown(*x, renamed(uses)),
                Why::SubUp(x, uses) => Why::SubUp(*x, renamed(uses)),
                Why::SubDown(x, uses, word) => Why::SubDown(*x, renamed(uses), renamed(word)),
                Why::AlignedStepUp(x,s,y,a,d,one,k,u,v) =>
                    Why::AlignedStepUp(*x,*s,*y,*a,*d,*one,*k,renamed(u),renamed(v)),
                Why::ShrBound(x,s,a,k,u,v) => Why::ShrBound(*x,*s,*a,*k,renamed(u),renamed(v)),
                Why::ShlBound(x, k, u) => Why::ShlBound(*x, *k, renamed(u)),
                Why::MulDown(x, word) => Why::MulDown(*x, renamed(word)),
                Why::AddDown(x, word) => Why::AddDown(*x, renamed(word)),
                Why::Pick(i, x, up) => Why::Pick(name(*i), *x, *up),
                other => other.clone(),
            })
            .collect();
        Cert { hyps: given.iter().map(|&at| self.known[at].clone()).collect(), whys, uses: goals.iter().map(renamed).collect() }
    }
}

/// Normalize the goal, then search difference constraints breadth first.
/// A queue entry records its accumulated slack, predecessor and premise.
/// Keep a second path to a variable only when it improves that slack.
fn guided(ctx: &Ctx, net: &Lin, used: &mut Vec<usize>) -> bool {
    let mut net = net.clone();
    for _ in 0..16 {
        net.retain(|_, v| *v != 0);
        if net.values().all(|v| *v <= 0) {
            return true;
        }
        // Normalize choices and sums on both sides, in descending DAG order.
        let step = net
            .iter()
            .rev()
            .find_map(|(k, v)| if *v > 0 { ctx.reduce.get(k) } else { ctx.expand.get(k) });
        let Some(&at) = step else { break };
        used.push(at);
        for (k, v) in &ctx.deltas[at] {
            let e = net.entry(*k).or_default();
            let Some(x) = e.checked_add(*v) else { return false };
            *e = x;
        }
    }
    let mut vars = net.iter().filter(|(k, _)| **k != Key::One);
    let Some((&a, &av)) = vars.next() else { return false };
    let Some((&b, &bv)) = vars.next() else { return false };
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
            let Some((&next, &1)) = others.next() else { continue };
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

fn adjust(terms: &mut Terms, key: Key, by: i128, undo: bool) -> Option<()> {
    let pos = terms.binary_search_by_key(&key, |&(k, _)| k);
    let old = pos.map_or(0, |i| terms[i].1);
    let new = if undo { old.checked_sub(by)? } else { old.checked_add(by)? };
    match pos {
        Ok(i) if new == 0 => { terms.remove(i); }
        Ok(i) => terms[i].1 = new,
        Err(i) if new != 0 => terms.insert(i, (key, new)),
        _ => (),
    }
    Some(())
}

fn search(ctx: &Ctx<'_>, mode: (bool, bool), net: &mut Terms, depth: u32, seen: &mut rustc_hash::FxHashSet<Box<[(Key, i128)]>>, left: &mut u32, used: &mut Vec<usize>) -> bool {
    let pos = if ctx.hot { net.iter().rev().find(|(_, v)| *v > 0) } else { net.iter().find(|(_, v)| *v > 0) };
    let Some(&(key, _)) = pos else { return true };
    if ctx.hot && key == Key::One && net.iter().all(|&(_, x)| x >= 0) { return false; }
    if depth == 0 || *left == 0 || seen.contains(net.as_slice()) {
        return false;
    }
    seen.insert(net.as_slice().into());
    *left -= 1;
    let candidates = ctx.reducers.get(&key).map_or(&[][..], |v| v.as_slice());
    let reverse = ctx.hot.then(|| net.iter().rev().find_map(|(k, v)| {
        if *v >= 0 { return None; }
        let at = *ctx.expand.get(k)?;
        (mode.1 || !matches!(ctx.from[at], Some((Why::AddDown(..), _)))).then_some(at)
    })).flatten();
    // Prefer a premise reaching a requested term in one or two steps.
    let meets = |delta: &Lin| delta.iter().any(|(q,v)| *v > 0 && net.iter().any(|(k, x)| k == q && *x < 0));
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
    } else { candidates };
    for at in reverse.iter().chain(candidates) {
        if *left == 0 && ctx.budget < 20_000 { break; }
        if (mode.0 || ctx.from[*at].is_some()) && (mode.1 || !matches!(ctx.from[*at], Some((Why::AddDown(..), _)))) {
            let d = &ctx.deltas[*at];
            let mut applied = 0;
            for (&k, &v) in d {
                if adjust(net, k, v, false).is_none() { break; }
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

fn qty_text(q: Qty) -> String {
    match q {
        Qty::Node(x) => format!("n{x}"),
        Qty::Len(a) => format!("l{a}"),
        Qty::Ghost(i) => format!("g{i}"),
    }
}

fn side_text(s: &Side) -> String {
    let mut text = if s.k == WORD as u128 { "115792089237316195423570985008687907853269984665640564039457584007913129639936".to_owned() } else { s.k.to_string() };
    for &(q, a) in &s.ts {
        text += &format!(",{a}:{}", qty_text(q));
    }
    text
}

fn bound_text(b: &Bound) -> String {
    match b {
        Bound::Le(l, r) => format!("{}/{}", side_text(l), side_text(r)),
        Bound::Sign(x, nz) => format!("s{x}:{}", *nz as u8),
    }
}

fn uses_text(uses: &Uses) -> String {
    if uses.is_empty() {
        return "-".into();
    }
    uses.iter().map(|(at, n)| format!("{at}*{n}")).collect::<Vec<_>>().join(".")
}

fn why_text(why: &Why) -> String {
    match why {
        Why::Known(x) => format!("known:{x}"),
        Why::Flip(i) => format!("flip:{i}"),
        Why::Neither(i, first) => format!("neither:{i}:{}", *first as u8),
        Why::Fixed(x, up) => format!("fixed:{x}:{}", *up as u8),
        Why::SizeWord(x) => format!("sizeWord:{x}"),
        Why::Size(x) => format!("size:{x}"),
        Why::Same(i, d) => format!("same:{i}:{}", *d as u8),
        Why::Strict(i, uses) => format!("strict:{i}:{}", uses_text(uses)),
        Why::Below(i) => format!("below:{i}"),
        Why::Num(x, up) => format!("num:{x}:{}", *up as u8),
        Why::Turns(x) => format!("turns:{x}"),
        Why::SizeDown(x, uses) => format!("sizeDown:{x}:{}", uses_text(uses)),
        Why::SubUp(x, uses) => format!("subUp:{x}:{}", uses_text(uses)),
        Why::SubDown(x, uses, word) => format!("subDown:{x}:{}:{}", uses_text(uses), uses_text(word)),
        Why::AddUp(x) => format!("addUp:{x}"),
        Why::AddDown(x, word) => format!("addDown:{x}:{}", uses_text(word)),
        Why::MulDown(x, word) => format!("mulDown:{x}:{}", uses_text(word)),
        Why::ShlBound(x, k, u) => format!("shlBound:{x}:{k}:{}", uses_text(u)),
        Why::ShlUp(x) => format!("shlUp:{x}"),
        Why::MulUp(x) => format!("mulUp:{x}"),
        Why::MulRight(x) => format!("mulRight:{x}"),
        Why::ShrShlLe(x,s,y,a) => format!("shrShlLe:{x}:{s}:{y}:{a}"),
        Why::AlignedStepUp(x,s,y,a,d,one,k,u,v) =>
            format!("alignedStepUp:{x}:{s}:{y}:{a}:{d}:{one}:{k}:{}:{}", uses_text(u), uses_text(v)),
        Why::ShrBound(x,s,a,k,u,v) => format!("shrBound:{x}:{s}:{a}:{k}:{}:{}", uses_text(u), uses_text(v)),
        Why::ShrUp(x) => format!("shrUp:{x}"),
        Why::Literal(a) => format!("literal:{a}"),
        Why::MaskVar(x, m) => format!("maskVar:{x}:{m}"),
        Why::DivUp(x) => format!("divUp:{x}"),
        Why::Mask(x, m) => format!("mask:{x}:{m}"),
        Why::Made(a, up) => format!("made:{a}:{}", *up as u8),
        Why::Long(a, b) => format!("long:{a}:{b}"),
        Why::Pick(i, x, up) => format!("pick:{i}:{x}:{}", *up as u8),
    }
}

fn join<T>(items: &[T], text: impl Fn(&T) -> String) -> String {
    items.iter().map(text).collect::<Vec<_>>().join(" ")
}

fn cert_text(cert: &Cert) -> String {
    format!("{} ; {} ; {}", join(&cert.hyps, bound_text), join(&cert.whys, why_text), join(&cert.uses, uses_text))
}

fn nums(ns: &[u32]) -> String {
    if ns.is_empty() {
        return "-".into();
    }
    ns.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(",")
}

/* The bounds of a loop and of a function. */

/// A body's own quantities: the node of each word it starts from, of the
/// turns left, and of each array.
struct Params {
    words: Vec<Option<u32>>,
    ctr: Option<u32>,
    arrays: Vec<Option<u32>>,
}

fn params(body: &Body, words: usize, arrays: usize, turns: bool) -> Params {
    let at = |node: FNode| body.graph.nodes.iter().position(|n| *n == node).map(|p| p as u32);
    Params {
        words: (0..words as u32).map(|j| at(FNode::WVar(j))).collect(),
        ctr: if turns { at(FNode::WVar(words as u32)) } else { None },
        arrays: (0..arrays as u32).map(|k| at(FNode::AVar(k))).collect(),
    }
}

/// A sum read through `to`, quantity by quantity.
fn side_through(s: &Side, to: &impl Fn(Qty) -> Option<Qty>) -> Option<Side> {
    Some(Side { ts: s.ts.iter().map(|&(q, a)| to(q).map(|q| (q, a))).collect::<Option<Vec<_>>>()?, k: s.k })
}

fn through(b: &Bound, to: &impl Fn(Qty) -> Option<Qty>) -> Option<(Side, Side)> {
    match b {
        Bound::Le(l, r) => Some((side_through(l, to)?, side_through(r, to)?)),
        Bound::Sign(..) => None,
    }
}

/// The shapes a body's bounds are guessed from.
fn shapes(p: &Params, more: bool) -> Vec<Bound> {
    let mut out = Vec::new();
    let words: Vec<Qty> = p.words.iter().flatten().chain(&p.ctr).map(|&x| Qty::Node(x)).collect();
    for (k, a) in p.arrays.iter().enumerate() {
        let Some(a) = *a else { continue };
        out.push(Bound::Le(Side::one(Qty::Ghost(k as u32)), Side::one(Qty::Len(a))));
        if more {
            out.push(Bound::Le(Side::one(Qty::Len(a)), Side::one(Qty::Ghost(k as u32))));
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
                out.push(Bound::Le(Side::of(&[(Qty::Node(*v), 1), (Qty::Node(turns), 1)], 0), Side::one(Qty::Len(*a))));
            }
        }
    }
    out
}

/// The node of a body that says whether its turn stops, and how: the
/// test of a stop that is a choice of two numbers, or the stop itself.
fn stop_test(g: &FGraph, stop: u32) -> (u32, bool) {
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
fn progress(spec: &LoopSpec, body: &Body, entry: &Ctx, end: &Ctx, split: Option<u32>) -> Option<(u32, Vec<String>)> {
    let count = spec.count?;
    let g = &body.graph;
    if g.nodes.iter().any(|n| matches!(n, FNode::Pick(..)) || matches!(n, FNode::Var(j) | FNode::WVar(j) if *j as usize >= spec.init.len())) {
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
        FNode::Eq(x, y) if nz && !flip && first == test && g.nodes.contains(&FNode::IsZero(lt))
            && end.from.iter().zip(&end.known).any(|(from, c)| from.is_none() &&
                *c == Bound::Le(Side::one(Qty::Node(x)), Side::one(Qty::Node(y)))) => (x, y),
        _ => return None,
    };
    let FNode::WVar(j) = g.nodes[y as usize] else { return None };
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
    let mut lines = vec![format!("BZ {b} {lt} ; {}", cert_text(&entry.cert(&[enter])))];
    let mut go = end.clone();
    go.assume(test, !nz);
    go.refresh();
    let prove = |at: &Ctx, side: &str| {
        // If other arrays bound the same word, the search can exhaust
        // its budget before trying the increment. Retry without hypotheses
        // as summands. Derived facts still carry all their dependencies.
        let used = at.prove(&lhs, &rhs).or_else(|| at.prove_using(&lhs, &rhs, false))?;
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

struct Finder<'a> {
    satellites: bool,
    hot: bool,
    word_bounds: bool,
    stride_bounds: bool,
    guards: HashMap<usize, u32>,
    sites: Vec<usize>,
    fixed: bool,
    split_reads: bool,
    graph: &'a FGraph,
    bodies: &'a [Body],
    requires: Vec<u32>,
    stops: bool,
    /// Widen literal arguments before testing each site's entry obligations.
    maxima: HashMap<(usize, usize), u128>,
    /// Shared invariants can only shrink after the first visit.
    inv: Vec<Option<Vec<Bound>>>,
    changed: bool,
    /// Whether the reasons the checker does not read yet are tried: a
    /// word with the turns left at most a length, a turn's bounds a side
    /// at a time, the lower bound of a sum.
    more: bool,
    free: Vec<HashSet<u32>>,
    held: Vec<HashMap<u32, Vec<Test>>>,
    stores: Vec<HashMap<u32, (u32, Vec<Test>)>>,
    cuts: Vec<HashMap<u32, Cut>>,
    /// The lines of each unit, written again where it is gone through again.
    lines: Vec<Vec<String>>,
}

impl<'a> Finder<'a> {
    fn unit_graph(&self, unit: usize) -> &'a FGraph {
        match unit {
            0 => self.graph,
            b => &self.bodies[b - 1].graph,
        }
    }

    /// One unit from the bounds it starts with: its accesses, and the
    /// loops and calls it names. What is known where it ends.
    fn unit(&mut self, unit: usize, hyps: &[Bound], ctr: Option<u32>) -> Ctx<'a> {
        let g = self.unit_graph(unit);
        let mut ctx = Ctx::new(g, ctr, hyps);
        ctx.more = self.more;
        ctx.hot = self.hot;
        ctx.word_bounds = self.word_bounds;
        ctx.stride_bounds = self.stride_bounds;
        // A wide caller can ask for thousands of speculative invariants
        // at every loop. Bound the search for each independently. Failure
        // to prove an index always falls back to a guarded access.
        if self.graph.nodes.len() > 768 || self.bodies.len() > 12 {
            ctx.budget = if g.nodes.len() > 256 { 8 } else if self.hot { 48 } else { 256 };
        }
        self.free[unit].clear();
        self.held[unit].clear();
        self.stores[unit].clear();
        self.cuts[unit].clear();
        self.lines[unit].clear();
        let mut seen: HashSet<u32> = HashSet::new();
        // What is known at each access of the kernel that is not free:
        // a requirement holds only past its test.
        let mut at: HashMap<u32, Ctx<'a>> = HashMap::new();
        for (id, node) in g.nodes.iter().enumerate() {
            let id = id as u32;
            if unit == 0 {
                for &r in self.requires.clone().iter().filter(|&&r| r < id) {
                    ctx.assume(r, true);
                }
            }
            match *node {
                FNode::AGet(a, x) | FNode::ASet(a, x, _) => {
                    // Learn masks at the access. Arithmetic far from
                    // an index need not enter the linear search.
                    if let FNode::And(p, q) = g.nodes[x as usize] {
                        for mask in [p, q] {
                            if let FNode::Num(m) = g.nodes[mask as usize] {
                                if let Some(k) = small(m) {
                                    ctx.add(Bound::Le(Side::one(Qty::Node(x)), Side::num(k)), Why::Mask(x, mask), vec![]);
                                }
                            }
                        }
                    }
                    ctx.refresh();
                    let proof = || ctx.prove(&Side::of(&[(Qty::Node(x), 1)], 1), &Side::one(Qty::Len(a)));
                    if let Some(uses) = (if self.fixed { ctx.fixed_index(x, a) } else { None }).or_else(proof).or_else(|| ctx.stride_index(x, a)) {
                        let cert = ctx.cert(&[uses]);
                        self.free[unit].insert(id);
                        self.lines[unit].push(format!("BG {unit} {x} {a} ; {}", cert_text(&cert)));
                    } else if unit == 0 {
                        at.insert(id, ctx.clone());
                    }
                }
                FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) if seen.insert(l) => {
                    ctx.refresh();
                    self.site(unit, &mut ctx, l);
                }
                _ => {}
            }
        }
        ctx.refresh();
        if unit == 0 {
            self.paths(0, &ctx, &at, &self.requires.clone(), &[], None);
        }
        ctx
    }

    /// A loop or a call where it is named: the bounds its body starts
    /// with, owed here; the body; and what is known here after it.
    fn site(&mut self, unit: usize, ctx: &mut Ctx<'a>, l: u32) {
        let g = self.unit_graph(unit);
        let spec = g.loops[l as usize].clone();
        let (b, body) = (spec.body as usize, &self.bodies[spec.body as usize]);
        let (words, arrays) = (spec.init.len(), spec.ainit.len());
        let p = params(body, words, arrays, spec.count.is_some());
        let ghosts: Vec<Qty> = spec.ainit.iter().map(|&a| Qty::Len(a)).collect();
        let key = format!("{unit} {b} {} {}", nums(&spec.init), nums(&spec.ainit));
        // A body's quantity as it is where the body starts.
        let enter = |q: Qty| -> Option<Qty> {
            match q {
                Qty::Ghost(i) => ghosts.get(i as usize).copied(),
                Qty::Node(v) if Some(v) == p.ctr => spec.count.map(Qty::Node),
                Qty::Node(v) => p.words.iter().position(|w| *w == Some(v)).map(|j| Qty::Node(spec.init[j])),
                Qty::Len(a) => p.arrays.iter().position(|w| *w == Some(a)).map(|k| Qty::Len(spec.ainit[k])),
            }
        };
        let literal = self.fixed;
        let owed = |ctx: &Ctx, b: &Bound| through(b, &enter).and_then(|(l, r)| ctx.prove_shape(&l, &r, literal));
        let shared = self.sites[b] > 1;
        let fixed = shared && self.inv[b].is_some();
        let mut inv: Vec<Bound> = match &self.inv[b] {
            _ if self.hot && spec.count.is_none() && arrays == 0 => vec![],
            Some(inv) if shared => inv.iter().filter(|c| owed(ctx, c).is_some()).cloned().collect(),
            _ => shapes(&p, self.more).into_iter().filter(|c| owed(ctx, c).is_some()).collect(),
        };
        // Guess tight bounds on literal arguments and array lengths.
        // Entry and every turn must prove them just like any other shape.
        if self.fixed && !fixed && !(self.hot && spec.count.is_none() && arrays == 0) {
            let mut guess = |c: Bound| {
                if !inv.contains(&c) && owed(ctx, &c).is_some() {
                    inv.push(c);
                }
            };
            // Blocking changes r <= n to k*r <= n, with r <= n/k
            // supplying the no-wrap premise for the multiplication.
            if let (Some(r), Some(count)) = (p.ctr, spec.count) {
                for op in &body.graph.nodes {
                    let FNode::WMul(c, i) = *op else { continue };
                    if i != r { continue; }
                    let FNode::Num(k) = body.graph.nodes[c as usize] else { continue };
                    let Ok(k @ (2 | 4)) = u64::try_from(k) else { continue };
                    if let Some((n, _)) = ctx.ceiling(count) {
                        guess(Bound::Le(Side::one(Qty::Node(r)), Side::num(n)));
                    }
                    for (&x, &out) in p.words.iter().zip(&body.next) {
                        if x == Some(out) {
                            guess(Bound::Le(Side::of(&[(Qty::Node(r), k)], 0), Side::one(Qty::Node(out))));
                        }
                    }
                }
            }
            for (j, ((&word, &arg), &out)) in p.words.iter().zip(&spec.init).zip(&body.next).enumerate() {
                if word != Some(out) { continue; }
                // Keep both ends of a variable shift across the back edge.
                // Only carry candidates whose entry and preservation check.
                if let Some(x) = word.filter(|&x| self.word_bounds && body.graph.nodes.iter()
                    .any(|op| matches!(*op, FNode::ShrBy(s, _) if s == x))) {
                    let v = Side::one(Qty::Node(x));
                    guess(Bound::Le(Side::num(1), v.clone()));
                    for k in [1, 3, 7, 15, 31, 59] {
                        let bound = Bound::Le(v.clone(), Side::num(k));
                        if owed(ctx, &bound).is_some() {
                            guess(bound);
                            break;
                        }
                    }
                }
                if let (Some(x), Some(&k)) = (word, self.maxima.get(&(b, j))) {
                    guess(Bound::Le(Side::one(Qty::Node(x)), Side::num(k)));
                    continue;
                }
                if let Some(x) = word.filter(|_| self.more) {
                    // A counted index n-r is strictly below n during a turn.
                    let limit = match g.nodes[arg as usize] {
                        FNode::WSub(n, _) => ctx.ceiling(n).and_then(|(k, _)| k.checked_sub(1)),
                        _ => ctx.ceiling(arg).map(|(k, _)| k),
                    };
                    if let Some(k) = limit.filter(|&k| k < 1 << 32) {
                        guess(Bound::Le(Side::one(Qty::Node(x)), Side::num(k)));
                    }
                }
                if let (Some(x), FNode::Num(k)) = (word, g.nodes[arg as usize]) {
                    if let Some(k) = small(k) {
                        guess(Bound::Le(Side::one(Qty::Node(x)), Side::num(k)));
                    }
                }
            }
            // A remote transform must accept every payload length. Internal
            // counted loops and local allocations retain their own bounds.
            let remote = self.satellites && spec.count.is_none() && arrays == 1
                && spec.init.is_empty() && body.next.is_empty() && body.anext.len() == 1;
            for (&array, &arg) in p.arrays.iter().zip(&spec.ainit).filter(|_| !remote) {
                if let (Some(a), Some(k)) = (array, ctx.length_floor(arg)) {
                    guess(Bound::Le(Side::num(k), Side::one(Qty::Len(a))));
                }
            }
        }
        // What a turn leaves of a quantity, and the bounds a turn keeps.
        let turned = |q: Qty| -> Option<Qty> {
            match q {
                Qty::Ghost(i) => Some(Qty::Ghost(i)),
                Qty::Node(v) if Some(v) == p.ctr => Some(q),
                Qty::Node(v) => p.words.iter().position(|w| *w == Some(v)).map(|j| Qty::Node(body.next[j])),
                Qty::Len(a) => p.arrays.iter().position(|w| *w == Some(a)).map(|k| Qty::Len(body.anext[k])),
            }
        };
        let after = |c: &Bound| -> Option<(Side, Side)> {
            let Bound::Le(l, r) = c else { return None };
            let turns = |s: &Side| s.ts.iter().filter(|t| Some(t.0) == p.ctr.map(Qty::Node)).map(|t| t.1 as u128).sum::<u128>();
            let (mut tl, mut tr) = through(c, &turned)?;
            tl.k += turns(r);
            tr.k += turns(l);
            Some((tl, tr))
        };
        if !fixed && self.hot && spec.count.is_some() {
            for &a in p.arrays.iter().flatten() {
                let c = Bound::Le(Side::of(&[(Qty::Len(a), 1)], 1), Side::num(WORD as u128));
                if !inv.contains(&c) && owed(ctx, &c).is_some() { inv.push(c); }
            }
            for &x in p.words.iter().flatten() {
                let c = Bound::Le(Side::of(&[(Qty::Node(x), 1)], 1), Side::num(WORD as u128));
                if !inv.contains(&c) && owed(ctx, &c).is_some() { inv.push(c); }
            }
        }
        let ways: Vec<(&str, bool)> = match (spec.count, body.stop) {
            (None, _) => vec![],
            (Some(_), None) => vec![("go", false)],
            (Some(_), Some(_)) => vec![("go", false), ("stop", true)],
        };
        let (end, rounds, split) = loop {
            let mut split = None;
            let end = self.unit(b + 1, &inv, spec.count.map(|_| words as u32));
            let mut rounds = Vec::new();
            let mut kept = vec![true; inv.len()];
            for &(way, stops) in &ways {
                let mut at = end.clone();
                if let Some(stop) = body.stop {
                    let (test, nz) = stop_test(&body.graph, stop);
                    at.assume(test, nz == stops);
                }
                at.refresh();
                let shown = |at: &Ctx| -> Vec<Option<Uses>> { inv.iter().map(|c| after(c).and_then(|(l, r)| at.prove_shape(&l, &r, literal))).collect() };
                let uses = shown(&at);
                if uses.iter().all(|u| u.is_some()) {
                    let uses: Vec<Uses> = uses.into_iter().flatten().collect();
                    rounds.push(format!("BR {b} {way} ; {}", cert_text(&at.cert(&uses))));
                    continue;
                }
                // Only continuing turns carry a side proof across a join.
                // At a stop the generator needs a single certificate there.
                if !self.more || stops {
                    uses.iter().enumerate().for_each(|(i, u)| kept[i] &= u.is_some());
                    continue;
                }
                // What a turn leaves is a choice: a bound it keeps on
                // each side of one test of the turn is kept, shown a
                // side at a time. The test that keeps the most.
                let mut tests: Vec<u32> = Vec::new();
                for node in &body.graph.nodes {
                    let FNode::Ite(c, ..) = *node else { continue };
                    let o = base(&body.graph, c).0;
                    let settled = at.known.iter().any(|k| matches!(k, Bound::Sign(n, _) if *n == o || *n == c));
                    if !settled && !tests.contains(&o) && tests.len() < 6 {
                        tests.push(o);
                    }
                }
                let count = |uses: &[Option<Uses>]| uses.iter().filter(|u| u.is_some()).count();
                let mut best: (usize, Vec<bool>, Vec<String>) = (count(&uses), uses.iter().map(|u| u.is_some()).collect(), Vec::new());
                for t in tests {
                    let sides: Vec<(bool, Ctx, Vec<Option<Uses>>)> = [true, false]
                        .into_iter()
                        .map(|nz| {
                            let mut side = at.clone();
                            side.assume_all(t, nz);
                            side.refresh();
                            let uses = shown(&side);
                            (nz, side, uses)
                        })
                        .collect();
                    let both: Vec<bool> = (0..inv.len()).map(|i| sides.iter().all(|side| side.2[i].is_some())).collect();
                    let kept_here = both.iter().filter(|k| **k).count();
                    if kept_here > best.0 {
                        let lines = match kept_here == inv.len() {
                            true => sides.iter().map(|(nz, side, uses)| format!("BR {b} {way} {t}:{} ; {}", *nz as u8, cert_text(&side.cert(&uses.iter().flatten().cloned().collect::<Vec<Uses>>())))).collect(),
                            false => Vec::new(),
                        };
                        if !stops && kept_here == inv.len() {
                            split = Some(t);
                        }
                        best = (kept_here, both, lines);
                    }
                }
                best.1.iter().enumerate().for_each(|(i, k)| kept[i] &= *k);
                rounds.extend(best.2);
            }
            if kept.iter().all(|&k| k) {
                break (end, rounds, split);
            }
            inv = inv.into_iter().zip(kept).filter(|(_, k)| *k).map(|(c, _)| c).collect();
        };
        if shared {
            self.changed |= self.inv[b].as_ref().is_some_and(|old| inv.len() < old.len());
            self.inv[b] = Some(inv.clone());
        }
        let roots: Vec<u32> = body.next.iter().chain(&body.anext).chain(&body.stop).chain(body.requires.iter().map(|(r, _, _)| r)).copied().collect();
        let entry: Vec<Uses> = inv.iter().map(|c| owed(ctx, c).expect("a bound owed")).collect();
        let mut lines = vec![
            format!("BI {b} ; {}", join(&inv, bound_text)),
            format!("BE {key} ; {} ; {}", join(&ghosts, |q| qty_text(*q)), cert_text(&ctx.cert(&entry))),
        ];
        lines.extend(rounds);
        // A single site fixes the count and the initial values. Revisit
        // its evidence whenever the enclosing invariant is weakened.
        if self.stops && !shared && body.stop.is_some() && body.ran.is_empty() {
            self.guards.remove(&b);
            if let Some((lt, evidence)) = progress(&spec, body, ctx, &end, split) {
                self.guards.insert(b, lt);
                lines.extend(evidence);
            }
        }
        self.paths(b + 1, &end, &HashMap::new(), &roots, &body.anext, body.stop);
        // What is known after it: of a loop its bounds read where it
        // ends, of a function what its end owes of a few shapes.
        let result = |j: usize| g.nodes.iter().position(|n| *n == FNode::WLoop(l, j as u32)).map(|x| Qty::Node(x as u32));
        let left = |k: usize| g.nodes.iter().position(|n| *n == FNode::ALoop(l, k as u32)).map(|x| Qty::Len(x as u32));
        let (mut outs, mut vias, mut uses) = (Vec::new(), Vec::new(), Vec::new());
        let cert = if spec.count.is_some() {
            let leave = |q: Qty| -> Option<Qty> {
                match q {
                    Qty::Ghost(i) => ghosts.get(i as usize).copied(),
                    Qty::Node(v) => p.words.iter().position(|w| *w == Some(v)).and_then(result),
                    Qty::Len(a) => p.arrays.iter().position(|w| *w == Some(a)).and_then(left),
                }
            };
            for (i, c) in inv.iter().enumerate() {
                if let Some((l, r)) = through(c, &leave) {
                    outs.push(Bound::Le(l, r));
                    vias.push(c.clone());
                    uses.push(vec![(i, 1)]);
                }
            }
            Cert { hyps: inv.clone(), whys: vec![], uses }
        } else {
            let mut shapes = Vec::new();
            for (k, &a) in body.anext.iter().enumerate() {
                for from in 0..arrays {
                    shapes.push((Bound::Le(Side::one(Qty::Ghost(from as u32)), Side::one(Qty::Len(a))), None, k));
                }
                for (j, &x) in body.next.iter().enumerate() {
                    for k0 in [0, 1] {
                        shapes.push((Bound::Le(Side::of(&[(Qty::Node(x), 1)], k0), Side::one(Qty::Len(a))), Some(j), k));
                    }
                }
            }
            for (via, j, k) in shapes {
                let Bound::Le(vl, vr) = &via else { continue };
                let Some(found) = end.prove(vl, vr) else { continue };
                // A remote array stub sees only the entry invariant. Do
                // not export a result bound that needs the internal path
                // through a loop or another call in the satellite.
                if self.satellites && arrays == 1 && spec.init.is_empty()
                    && body.next.is_empty() && body.anext.len() == 1
                    && end.cert(std::slice::from_ref(&found)).hyps.iter().any(|h| !inv.contains(h))
                {
                    continue;
                }
                let out = match (j, via.clone()) {
                    (None, Bound::Le(Side { ts, .. }, _)) => match (ts[0].0, left(k)) {
                        (Qty::Ghost(i), Some(len)) => Some(Bound::Le(Side::one(ghosts[i as usize]), Side::one(len))),
                        _ => None,
                    },
                    (Some(j), Bound::Le(Side { k: k0, .. }, _)) => match (result(j), left(k)) {
                        (Some(word), Some(len)) => Some(Bound::Le(Side::of(&[(word, 1)], k0), Side::one(len))),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(out) = out {
                    outs.push(out);
                    vias.push(via);
                    uses.push(found);
                }
            }
            end.cert(&uses)
        };
        let tag = if spec.count.is_some() { "BX" } else { "BK" };
        lines.push(format!("{tag} {key} ; {} ; {} ; {}", join(&outs, bound_text), join(&vias, bound_text), cert_text(&cert)));
        self.lines[unit].extend(lines);
        outs.into_iter().for_each(|out| ctx.hyp(out));
    }
}

/// The tests on every way that needs each node of `g`, and nothing for
/// a node nothing needs: a side of a choice is needed where the
/// choice is and its test came out for that side. Of a test in `cuts`
/// the second side is needed only where the first leaves it open, and
/// the test itself is not computed. A choice of arrays in `plain` is
/// no branch: both its sides are needed where it is.
fn needs(g: &FGraph, roots: &[u32], cuts: &HashMap<u32, Cut>, plain: &HashSet<u32>) -> Vec<Option<Vec<Test>>> {
    let n = g.nodes.len();
    let reads = |node: &FNode| match *node {
        FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) => {
            let spec = &g.loops[l as usize];
            spec.init.iter().chain(&spec.ainit).chain(&spec.count).copied().collect()
        }
        node => node.reads(),
    };
    let mut need: Vec<Option<Vec<Test>>> = vec![None; n];
    let mut read = vec![false; n];
    g.nodes.iter().flat_map(reads).for_each(|x| read[x as usize] = true);
    for x in roots.iter().map(|&r| r as usize).chain((0..n).filter(|&x| !read[x])) {
        need[x] = Some(Vec::new());
    }
    fn meet(need: &mut [Option<Vec<Test>>], x: u32, tests: &[Test]) {
        need[x as usize] = Some(match need[x as usize].take() {
            None => tests.to_vec(),
            Some(known) => known.into_iter().filter(|t| tests.contains(t)).collect(),
        });
    }
    for id in (0..n).rev() {
        let Some(here) = need[id].clone() else { continue };
        let with = |more: &[Test]| {
            let mut tests = here.clone();
            more.iter().filter(|t| !here.contains(t)).for_each(|&t| tests.push(t));
            tests
        };
        match g.nodes[id] {
            FNode::Ite(c, x, y) | FNode::AIte(c, x, y) if !plain.contains(&(id as u32)) => {
                // The side where the node tested is not zero, and the other.
                let (o, flip) = base(g, c);
                let (set, clear) = if flip { (y, x) } else { (x, y) };
                match cuts.get(&o) {
                    Some(cut) => {
                        let (both, open) = if cut.and { (set, clear) } else { (clear, set) };
                        meet(&mut need, cut.first, &here);
                        meet(&mut need, cut.second, &with(&[(cut.first, cut.and)]));
                        meet(&mut need, both, &with(&[(cut.first, cut.and), (cut.second, cut.and)]));
                        meet(&mut need, open, &here);
                    }
                    None => {
                        meet(&mut need, c, &here);
                        meet(&mut need, set, &with(&[(o, true)]));
                        meet(&mut need, clear, &with(&[(o, false)]));
                    }
                }
            }
            ref node => reads(node).into_iter().for_each(|x| meet(&mut need, x, &here)),
        }
    }
    need
}

impl<'a> Finder<'a> {
    /// The accesses of a unit that only the tests on the way to them
    /// show to be inside: a read needed on one side of a choice, past a
    /// turn's stop, or past the first side of a test that is an OR or an
    /// AND, which is then taken a side at a time; and the store a choice
    /// of arrays makes on its side, where the tests of that side show
    /// its index, or where the choice is on the turn's stop and the store
    /// is made only by a turn that goes on. `at` is what is known where
    /// each access not free stands, or `end` for all.
    fn paths(&mut self, unit: usize, end: &Ctx<'a>, at: &HashMap<u32, Ctx<'a>>, roots: &[u32], left: &[u32], stop: Option<u32>) {
        let g = self.unit_graph(unit);
        let readers = |x: u32| g.nodes.iter().filter(|n| !matches!(n, FNode::Loop(..) | FNode::WLoop(..) | FNode::ALoop(..)) && n.reads().contains(&x)).count();
        // Each choice of arrays that is an array with an entry set or
        // as it was, the store read by nothing else: the store, and
        // whether it is the side of a test that is not zero.
        let mut stores: HashMap<u32, (u32, bool)> = HashMap::new();
        let (mut plain, mut cuts): (HashSet<u32>, HashMap<u32, Cut>) = (HashSet::new(), HashMap::new());
        for (id, node) in g.nodes.iter().enumerate() {
            let (FNode::Ite(c, x, y) | FNode::AIte(c, x, y)) = *node else { continue };
            let o = base(g, c).0;
            if let Some(cut) = cut_of(g, o) {
                cuts.insert(o, cut);
            }
            if matches!(node, FNode::AIte(..)) {
                let set = [(x, y, true), (y, x, false)].into_iter().find(|&(set, other, _)| x != y && matches!(g.nodes[set as usize], FNode::ASet(a, ..) if a == other) && !left.contains(&set) && readers(set) == 1);
                match set {
                    Some((set, _, on)) => stores.insert(id as u32, (set, on)),
                    None => plain.insert(id as u32).then_some((0, false)),
                };
            }
        }
        // The node the stop tests: a store on it is a turn's that goes on.
        let stops = stop.map(|stop| base(g, stop_test(g, stop).0).0);
        let shown = loop {
            let need = needs(g, roots, &cuts, &plain);
            // Each access shown by the tests on its ways: those it takes.
            let mut shown: HashMap<u32, (Vec<Test>, Cert)> = HashMap::new();
            for (id, node) in g.nodes.iter().enumerate() {
                let (FNode::AGet(a, x) | FNode::ASet(a, x, _)) = *node else { continue };
                let Some(tests) = need[id].as_ref().filter(|tests| !tests.is_empty() && !self.free[unit].contains(&(id as u32))) else { continue };
                let mut ctx = at.get(&(id as u32)).unwrap_or(end).clone();
                tests.iter().for_each(|&(t, nz)| ctx.assume_all(t, nz));
                ctx.refresh();
                if let Some(uses) = ctx.prove(&Side::of(&[(Qty::Node(x), 1)], 1), &Side::one(Qty::Len(a))) {
                    let cert = ctx.cert(&[uses]);
                    let taken = tests.iter().copied().filter(|t| cert.whys.iter().any(|why| matches!(why, Why::Known(c) if base(g, *c).0 == base(g, t.0).0))).collect();
                    shown.insert(id as u32, (taken, cert));
                }
            }
            // A choice is no branch where its store is on the side a cut
            // leaves open, where nothing shows the store's index, and
            // where the index is free and the choice is not on the stop.
            let mut more = plain.clone();
            for (&choice, &(set, on)) in stores.iter().filter(|(choice, _)| !plain.contains(choice)) {
                let FNode::AIte(c, ..) = g.nodes[choice as usize] else { unreachable!("a choice of arrays") };
                let (o, flip) = base(g, c);
                let open = cuts.get(&o).is_some_and(|cut| (on != flip) != cut.and);
                let by_way = shown.get(&set).is_some_and(|(taken, _)| !taken.is_empty());
                let inside = by_way || ((self.free[unit].contains(&set) || shown.contains_key(&set)) && stops == Some(o));
                if open || !inside {
                    more.insert(choice);
                }
            }
            if more != plain {
                plain = more;
                continue;
            }
            // Keep the first stop separate when it pays for the counter,
            // even if every index is already bounded on both sides.
            let guard = unit.checked_sub(1).and_then(|b| self.guards.get(&b));
            let takes = |cut: &Cut| shown.values().any(|(taken, _)| taken.iter().any(|t| t.0 == cut.first || t.0 == cut.second));
            // Even an independently safe load can be avoided. Only
            // split a scalar guard when its right operand actually
            // contains a load private to that side. A shared read, a
            // store, and a word-valued AND are never a reason to split.
            let saves_load = |o: u32, cut: &Cut| {
                if need[o as usize].is_some() || !g.nodes.iter().any(|n| matches!(n, FNode::Ite(c,..) if base(g,*c).0 == o)) {
                    return false;
                }
                let mut seen = HashSet::new();
                let mut todo = vec![cut.second];
                while let Some(v) = todo.pop() {
                    if !seen.insert(v) || !need[v as usize].as_ref().is_some_and(|t| t.contains(&(cut.first, cut.and))) { continue; }
                    match g.nodes[v as usize] {
                        FNode::AGet(..) if self.free[unit].contains(&v) => return true,
                        FNode::IsZero(_) | FNode::Eq(..) | FNode::Lt(..) | FNode::SLt(..) | FNode::Or(..) | FNode::And(..) =>
                            todo.extend(g.nodes[v as usize].reads()),
                        _ => {}
                    }
                }
                false
            };
            let before = cuts.len();
            cuts.retain(|&o, cut| takes(cut) || (stops == Some(o) && guard == Some(&base(g, cut.first).0)) || (self.split_reads && saves_load(o, cut)));
            if cuts.len() == before {
                break shown;
            }
        };
        let mut lines = Vec::new();
        let line = |x: u32, a: u32, cert: &Cert| format!("BG {unit} {x} {a} ; {}", cert_text(cert));
        for (id, node) in g.nodes.iter().enumerate() {
            if let (FNode::AGet(a, x), Some((taken, cert))) = (*node, shown.get(&(id as u32))) {
                self.held[unit].insert(id as u32, taken.clone());
                lines.push(line(x, a, cert));
            }
        }
        for (id, node) in g.nodes.iter().enumerate() {
            let (FNode::AIte(c, ..), Some(&(set, on)), false) = (*node, stores.get(&(id as u32)), plain.contains(&(id as u32))) else { continue };
            let FNode::ASet(a, x, _) = g.nodes[set as usize] else { unreachable!("a store") };
            // The tests of the choice's side, and those the index takes.
            let (o, flip) = base(g, c);
            let mut tests: Vec<Test> = match cuts.get(&o) {
                Some(cut) => vec![(cut.first, cut.and), (cut.second, cut.and)],
                None => vec![(o, on != flip)],
            };
            if let Some((taken, cert)) = shown.get(&set) {
                taken.iter().filter(|t| !tests.contains(t)).copied().collect::<Vec<_>>().into_iter().for_each(|t| tests.push(t));
                lines.push(line(x, a, cert));
            } else {
                // Free: its line again, as owed on the side that stores.
                let mut ctx = end.clone();
                tests.iter().for_each(|&(t, nz)| ctx.assume_all(t, nz));
                ctx.refresh();
                if let Some(uses) = ctx.prove(&Side::of(&[(Qty::Node(x), 1)], 1), &Side::one(Qty::Len(a))) {
                    lines.push(line(x, a, &ctx.cert(&[uses])));
                }
            }
            self.stores[unit].insert(id as u32, (set, tests));
        }
        self.lines[unit].extend(lines);
        self.cuts[unit] = cuts;
    }
}

/// The bounds of a kernel and its bodies, common to all callers.
pub fn find(graph: &FGraph, bodies: &[Body], requires: &[Requirement]) -> Found {
    find_with_stops(graph, bodies, requires, true)
}

pub(crate) fn find_with_stops(graph: &FGraph, bodies: &[Body], requires: &[Requirement], stops: bool) -> Found {
    find_options(graph, bodies, requires, crate::arrays::Options { specialize: false, stops, simplify: false, satellites: false, split_reads: true, word_bounds: false, stride_bounds: false, forward: false, hot: false })
}

pub(crate) fn find_options(graph: &FGraph, bodies: &[Body], requires: &[Requirement], options: crate::arrays::Options) -> Found {
    let mut sites = vec![0; bodies.len()];
    for spec in std::iter::once(graph).chain(bodies.iter().map(|b| &b.graph)).flat_map(|g| &g.loops) {
        sites[spec.body as usize] += 1;
    }
    // With the reasons the checker reads; and with the others too, kept
    // only where they pay for an access more.
    if options.hot { return find_with(graph, bodies, requires, true, sites, options); }
    let plain = find_with(graph, bodies, requires, false, sites.clone(), options);
    let more = find_with(graph, bodies, requires, true, sites, options);
    let paid = |found: &Found| -> usize { (0..found.free.len()).map(|unit| found.free[unit].len() + found.held[unit].len() + found.stores[unit].len()).sum() };
    if (paid(&more), more.guards.len()) > (paid(&plain), plain.guards.len()) { more } else { plain }
}

fn find_with(graph: &FGraph, bodies: &[Body], requires: &[Requirement], more: bool, sites: Vec<usize>, options: crate::arrays::Options) -> Found {
    let units = bodies.len() + 1;
    let mut maxima = HashMap::new();
    for g in std::iter::once(graph).chain(bodies.iter().map(|b| &b.graph)) {
        for spec in &g.loops {
            let b = spec.body as usize;
            if sites[b] < 2 { continue; }
            for (j, &arg) in spec.init.iter().enumerate() {
                if let FNode::Num(k) = g.nodes[arg as usize] {
                    if let Some(k) = small(k) {
                        let max = maxima.entry((b, j)).or_insert(k);
                        *max = k.max(*max);
                    }
                }
            }
        }
    }
    let mut finder = Finder {
        satellites: options.satellites,
        maxima,
        stops: options.stops,
        changed: false,
        hot: options.hot,
        word_bounds: options.word_bounds,
        stride_bounds: (options.hot || options.satellites) && options.stride_bounds,
        guards: HashMap::new(),
        sites,
        fixed: options.simplify,
        split_reads: options.split_reads,
        graph,
        bodies,
        requires: requires.iter().map(|(r, _, _)| *r).collect(),
        inv: vec![None; bodies.len()],
        more,
        free: vec![HashSet::new(); units],
        held: vec![HashMap::new(); units],
        stores: vec![HashMap::new(); units],
        cuts: vec![HashMap::new(); units],
        lines: vec![Vec::new(); units],
    };
    // Rebuild entry, exit and access certificates after any weakening.
    // Each replay removes at least one shared hypothesis, so this ends.
    loop {
        finder.changed = false;
        finder.unit(0, &[], None);
        if !finder.changed { break; }
    }
    Found { guards: finder.guards, free: finder.free, held: finder.held, stores: finder.stores, cuts: finder.cuts, lines: finder.lines.into_iter().flatten().collect() }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::parse;

    /// What is found of a kernel's text.
    fn found(text: &str) -> Found {
        let parsed = parse(text);
        find(&parsed.graph, &parsed.bodies, &parsed.requires)
    }

    fn optimized(p: &crate::graph::Parsed) -> crate::arrays::Flat {
        crate::arrays::flatten_with(&p.graph, &p.bodies, &p.requires, crate::arrays::Options { specialize: false,
            stops: true, simplify: true, satellites: false, split_reads: true, word_bounds: true,
            stride_bounds: true, hot: true, forward: false,
        }).unwrap()
    }

    fn inside(f: &crate::arrays::Flat, unit: usize) -> usize {
        f.why[unit].values().filter(|w| matches!(w, crate::arrays::Why::Inside(..))).count()
    }

    #[test]
    fn backtracking_restores_sorted_terms_at_arithmetic_limits() {
        let x = Key::Q(Qty::Node(2));
        let y = Key::Q(Qty::Node(1));
        let mut net = vec![(Key::One, i128::MAX), (x, 2)];
        let before = net.clone();
        adjust(&mut net, y, i128::MIN, false).unwrap();
        adjust(&mut net, x, -2, false).unwrap();
        assert_eq!(net, [(Key::One, i128::MAX), (y, i128::MIN)]);
        assert!(adjust(&mut net, Key::One, 1, false).is_none());
        adjust(&mut net, y, i128::MIN, true).unwrap();
        adjust(&mut net, x, -2, true).unwrap();
        assert_eq!(net, before);
    }

    #[test]
    fn satellite_entry_cannot_import_a_callers_length() {
        let free = |call: &str| {
            let p = parse(&format!("B\nAV 0\nU 1\naset 0 1 1\nAN 2\nN\nU 4\nU 0\nanew 0 1\n{call}\naget 3 1\nO 4\n"));
            find_options(&p.graph, &p.bodies, &[], crate::arrays::Options { specialize: false,
                stops: true, simplify: true, satellites: true, split_reads: true,
                word_bounds: true, stride_bounds: true, forward: false, hot: true,
            }).free[1].contains(&2)
        };
        assert!(free("XL 0 0 a 0 | 2"));
        assert!(!free("xcall 0 a 0 | 2"));
    }

    #[test]
    fn remote_array_bounds_do_not_rely_on_private_loop_facts() {
        let p = parse("B\nAV 0\nAN 0\nN\nB\nAV 0\nU 1\nXL 0 1 a 0 | 0\nAN 2\nN\nU 4\nU 0\nanew 0 1\nxcall 1 a 0 | 2\nalen 3\nO 4\n");
        let back = |satellites| {
            let f = find_options(&p.graph, &p.bodies, &p.requires, crate::arrays::Options {
                specialize: false, stops: true, simplify: false, satellites, split_reads: true,
                word_bounds: false, stride_bounds: false, forward: false, hot: true,
            });
            f.lines.into_iter().find(|l| l.starts_with("BK 0 1 ")).unwrap()
        };
        assert!(back(false).contains("0,1:l2/0,1:l3"));
        assert!(back(true).split(';').skip(1).all(|s| s.trim().is_empty()));
    }

    #[test]
    fn shared_body_widens_literals_and_keeps_the_common_array_base() {
        // Each site passes the array returned by the last, with a new
        // word argument. The literal read should still use address zero,
        // even with the old (now uncalled) parent left in the body table.
        let lower = |last| optimized(&parse(&format!(
            "B\nWV 0\nAV 0\nU 0\naget 1 2\naset 1 0 3\nAN 4\nN 0\n\
             B\nWV 0\nAV 0\nU 1\nXL 0 2 a 0 0 | 1\nAN 3\nN 0\n\
             U 4\nU 0\nU 1\nU 2\nU {last}\nanew 0 1\n\
             XL 0 2 a 0 1 | 5\nXL 0 2 a 0 2 | 6\nXL 0 2 a 0 3 | 7\nXL 0 2 a 0 4 | 8\n\
             aget 9 1\nO 10\n"
        )));
        let f = lower(3);
        assert_eq!((inside(&f, 0), inside(&f, 1)), (0, 0));
        assert!(f.why[1].values().any(|w| matches!(w, crate::arrays::Why::Direct(0))));
        assert!(f.bounds.iter().any(|s| s.starts_with("BI 0 ") && s.contains("0,1:n0/3 ")));
        assert_eq!(f.bounds.iter().filter(|s| s.starts_with("BE 0 0 ")).count(), 4);
        let bad = lower(4);
        assert_eq!((inside(&bad, 0), inside(&bad, 1)), (0, 1));
        assert!(bad.bounds.iter().any(|s| s.starts_with("BG 0 ")));
        assert!(bad.bounds.iter().all(|s| !s.starts_with("BI 0 ") || !s.contains("1,1:n0/0,1:l1")));
    }

    #[test]
    fn blocked_turns_cover_forward_and_reverse_loads_and_stores() {
        for k in [2, 4] {
            for len in [7, 8] {
                let mut p = parse(&format!(
                    "B\nWV 0\nWV 1\nAV 0\nU 1\nwsub 0 1\nwsub 1 3\n\
                     aget 2 4\naget 2 5\naset 2 4 7\naset 8 5 6\nAN 9\nN 0\n\
                     U 8\nU {len}\nU 0\nanew 1 2\nXL 0 0 a 0 0 | 3\naget 4 2\nO 5\n"
                ));
                crate::simplify::expand(&mut p, k, &[0], 4096).unwrap();
                crate::simplify::rewrite_inner(&mut p, false, false, crate::simplify::Algebra {
                    reduce: true, ..Default::default()
                });
                let f = optimized(&p);
                assert_eq!(inside(&f, 0), 0);
                if len == 8 {
                    assert_eq!(inside(&f, 1), 0, "group of {k}");
                    assert!(f.bounds.iter().any(|s| s.contains("mulDown:")));
                    assert_eq!(f.bounds.iter().filter(|s| s.starts_with("BG 1 ")).count(), 4 * k as usize);
                } else {
                    assert!(inside(&f, 1) >= 2, "both ends can reach entry 7");
                }
            }
        }
    }

    #[test]
    fn blocked_last_lane_requires_a_strictly_positive_countdown() {
        // At r = 1, d = k would index 2 * 8 + 1 in a 16-word array.
        for k in [2, 4] {
            let lower = |d| optimized(&parse(&format!(
                "B\nWV 0\nWV 1\nAV 0\nU {k}\nwmul 3 1\nU {d}\nwsub 4 5\nwsub 0 6\n\
                 U 2\nwmul 8 7\nU 1\nwadd 9 10\naget 2 11\naset 2 11 12\nAN 13\nN 0\n\
                 U 8\nU 10\nU 0\nU {}\nanew 1 2\nXL 0 3 a 0 0 | 4\naget 5 2\nO 6\n",
                8 / k
            )));
            assert_eq!(inside(&lower(k - 1), 1), 0);
            let bad = lower(k);
            assert!(inside(&bad, 1) > 0);
            assert!(!bad.bounds.iter().any(|s| s.starts_with("BG 1 ")));
        }
    }

    #[test]
    fn variable_masks_and_division_preserve_a_strict_index_bound() {
        for op in ["D 1 2", "D 2 1", "wdiv 1 2"] {
            let check = |limit| {
                let text = format!("alit 0 0 0 0 0 0 0\nW 4\nW 24\nU {limit}\nS 1 3\n{op}\nwadd 1 5\naget 0 6\nO 7\nQ 4\n");
                let p = parse(&text);
                find_options(&p.graph, &p.bodies, &p.requires, crate::arrays::Options { specialize: false,
                    stops: true, simplify: true, satellites: false, split_reads: true, hot: true, forward: false, stride_bounds: true, word_bounds: true,
                })
            };
            let got = check(4);
            assert!(got.free[0].contains(&7), "{op}");
            let why = if op.starts_with('D') { "maskVar:5:1" } else { "divUp:5" };
            assert!(got.lines.iter().any(|line| line.contains(why)));
            assert!(!check(5).free[0].contains(&7));
        }
    }

    #[test]
    fn a_mask_proves_an_index_only_below_the_literal_length() {
        for args in ["1 2", "2 1"] {
            let text = format!("alit 4 3 2 1\nW 4\nU 3\nD {args}\naget 0 3\nO 4\n");
            assert!(found(&text).free[0].contains(&4));
            assert!(!found(&text.replace("U 3", "U 4")).free[0].contains(&4));
        }
    }

    /// n words of the call into an array of n entries, entry n less the
    /// turns left at each turn, and its entry 1 returned.
    const FILL: &str = "B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU 20\nwmul 4 3\nread 5\naset 2 3 6\nAN 7\nN 0\nW 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nXL 0 0 a 0 0 | 4\nU 1\naget 5 6\nO 7\nQ 2\n";

    /// A turn that moves entry j - 1 to entry j and stops where j is 0 or
    /// the entry is not above a key: an array of n entries, n above 0,
    /// and n turns from j = n - 1.
    const SHIFT: &str = "B\nWV 0\nWV 1\nU 0\nU 1\nAV 0\nwsub 0 3\naget 4 5\nS 2 0\nZ 7\nS 1 6\nZ 9\nor 8 10\naset 4 0 6\nZ 11\naite 13 12 4\nT 11 3 2\nT 11 0 5\nstop 15\nAN 14\nN 16 1\nW 0\nU 100000000\nS 0 1\nU 0\nU 1\nS 3 0\nwsub 0 4\nanew 0 3\nW 20\nXL 0 0 a 0 6 8 | 7\naget 9 3\nO 10\nQ 2 5\n";

    #[test]
    fn right_literal_product_needs_room_for_the_last_lane() {
        let check = |n| {
            let p = parse(&format!("U {n}\nU 0\nanew 0 1\nW 4\nU 3\nD 3 4\nU 4\nwmul 5 6\naget 2 7\nO 8\n"));
            find_options(&p.graph, &[], &[], crate::arrays::Options {
                specialize: false, stops: true, simplify: true, satellites: true, split_reads: true,
                word_bounds: true, stride_bounds: true, hot: true, forward: false,
            })
        };
        let ok = check("d");
        assert!(ok.free[0].contains(&8));
        assert!(ok.lines.iter().any(|s| s.contains("mulRight:7")));
        assert!(!check("c").free[0].contains(&8));
    }

    #[test]
    fn shifted_indices_need_a_bounded_literal_shift() {
        let p = parse("B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU 2\nshlby 4 3\naget 2 5\nAN 2\nN 0\nU 4\nU d\nU 0\nanew 1 2\nXL 0 0 w 0 0 | 3\nO 4\n");
        let got = find_options(&p.graph, &p.bodies, &[], crate::arrays::Options { specialize: false,
            stops: true, simplify: true, satellites: true, split_reads: true, word_bounds: true,
            stride_bounds: true, hot: true, forward: false,
        });
        assert!(got.free[1].contains(&6));
        assert!(got.lines.iter().any(|l| l.contains("shlUp:5")));
    }

    #[test]
    fn aligned_butterfly_charges_each_stride_once() {
        // j < 128, s <= 7. At (127, 7) the fourth lane is exactly 511.
        for (len, shift, free) in [("200", "7", true), ("1ff", "7", false), ("200", "8", false)] {
            let p = parse(&format!(
                "B\nWV 0\nWV 1\nWV 2\nAV 0\nU 1\nshlby 1 4\nwsub 0 2\nshrby 1 6\nshlby 1 7\n\
                 U 3\nwmul 9 8\nwadd 6 10\nwadd 11 5\nwadd 12 5\nwadd 13 5\naget 3 14\nAN 3\nN 0 1\n\
                 U 80\nU {shift}\nU {len}\nU 0\nanew 2 3\nXL 0 0 w 0 0 1 | 4\nO 5\n"
            ));
            let got = optimized(&p);
            assert_eq!(inside(&got, 1) == 0, free);
            assert_eq!(got.bounds.iter().any(|line| line.contains("alignedStepUp:")), free);
        }
    }

    #[test]
    fn variable_shift_requires_a_checked_ceiling() {
        for (mask, free) in [(2, true), (3, false)] {
            let p = parse(&format!("B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU {mask}\nW 0\nD 4 5\nshlby 6 3\nU 3\nwmul 7 8\nU 7\nwadd 10 9\naget 2 11\nAN 2\nN 0\nU 2b\nU 200\nU 0\nanew 1 2\nXL 0 0 w 0 0 | 3\nO 4\n"));
            let got = optimized(&p);
            assert_eq!(inside(&got, 1) == 0, free);
            assert_eq!(got.bounds.iter().any(|line| line.contains("shlBound:7:2:")), free);
        }
    }

    #[test]
    fn affine_shift_with_offset_on_either_side_checks_the_last_lane() {
        for add in ["8 7", "7 8"] {
            for (len, free) in [("200", true), ("1ff", false)] {
                // j + 3 * (g << 2), g <= 42, j = 7.
                let p = parse(&format!("B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU 2\nshlby 4 3\nU 3\nwmul 5 6\nU 7\nwadd {add}\naget 2 9\nAN 2\nN 0\nU 2b\nU {len}\nU 0\nanew 1 2\nXL 0 0 w 0 0 | 3\nO 4\n"));
                let got = optimized(&p);
                assert_eq!(inside(&got, 1) == 0, free);
            }
        }
    }

    #[test]
    fn a_scaled_index_must_fit_even_on_the_last_turn() {
        // Arrange: 5 + 13*i for i = 0..3, ending at entry 44.
        let text = "B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU d\nwmul 4 3\nU 5\nwadd 6 5\naget 2 7\nAN 2\nN 0\nU 4\nU 2d\nU 0\nanew 1 2\nXL 0 0 w 0 0 | 3\nO 4\n";
        let bounds = |s: &str| {
            let p = parse(s);
            find_options(&p.graph, &p.bodies, &p.requires, crate::arrays::Options { specialize: false, stops: true, simplify: true, satellites: false, split_reads: true, word_bounds: false, stride_bounds: false, forward: false, hot: false })
        };

        // Act
        let ok = bounds(text);
        let past = bounds(&text.replace("U 2d", "U 2c"));
        let changing = bounds(&text.replace("N 0\n", "N 8\n"));

        // Assert: use a scaled proof, and drop a bound the turn does not keep.
        assert!(ok.free[1].contains(&8));
        let line = ok.lines.iter().find(|l| l.starts_with("BG 1 ")).unwrap();
        for why in ["num:", "turns:", "subUp:", "mulUp:", "addUp:", "*13"] {
            assert!(line.contains(why), "{line}");
        }
        assert!(!past.free[1].contains(&8));
        assert!(!changing.free[1].contains(&8));
    }

    #[test]
    fn a_literal_length_survives_stores_and_a_second_loop() {
        // Arrange: each loop writes four entries. The next starts at offset four.
        let turn = "B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU $\nwadd 4 3\naset 2 5 1\nAN 6\nN 0\n";
        let text = turn.replace('$', "0") + &turn.replace('$', "4")
            + "U 4\nU 8\nU 0\nanew 1 2\nXL 0 0 a 0 0 | 3\nXL 1 0 a 0 0 | 4\naget 5 2\nO 6\n";
        let p = parse(&text);

        // Act
        let got = find_options(&p.graph, &p.bodies, &[], crate::arrays::Options { specialize: false, stops: false, simplify: true, satellites: false, split_reads: true, word_bounds: false, stride_bounds: false, forward: false, hot: false });

        // Assert
        for unit in [1, 2] {
            assert!(got.free[unit].contains(&6));
            assert!(got.lines.iter().any(|line| line.starts_with(&format!("BR {} go ", unit - 1)) && line.contains("long:")));
        }
    }

    #[test]
    fn a_store_at_the_count_less_the_turns_left_is_free_and_a_read_past_the_loop_is_not() {
        // Arrange, Act
        let found = found(FILL);

        // Assert: the body's store, node 7, and not the kernel's read of
        // entry 1, node 7 there, of which n is not known to be above 1.
        assert!(found.free[1].contains(&7));
        assert!(!found.free[0].contains(&7));
        assert!(found.lines.iter().any(|line| line.starts_with("BI 0 ")));
    }

    #[test]
    fn a_bound_written_for_the_checker_names_what_it_comes_from() {
        // Arrange, Act
        let found = found(FILL);

        // Assert: the access's line gives the unit, the access and its
        // array, then what is known, the reasons and the sum.
        let line = found.lines.iter().find(|line| line.starts_with("BG 1 ")).expect("a line for the store");
        let parts: Vec<&str> = line.split(" ; ").collect();
        assert_eq!(parts.len(), 4);
        assert!(parts[2].split(' ').all(|why| why.contains(':')));
    }

    #[test]
    fn a_stop_that_is_an_or_is_tested_a_side_at_a_time_where_the_first_pays_for_a_read() {
        // Arrange, Act
        let found = found(SHIFT);

        // Assert: the stop's sides, the read only past the first, and
        // the store of the turn that goes on.
        assert_eq!(found.cuts[1].get(&11), Some(&Cut { first: 8, second: 10, and: false }));
        assert_eq!(found.stores[1].get(&14), Some(&(12, vec![(8, false), (10, false)])));
        assert_eq!(found.held[1].get(&6), Some(&vec![(8, false)]));
        assert!(!found.free[1].contains(&6));
    }

    /// An array of n entries, n below 2^32, and `$`: what is done with
    /// word 0x20 of the call as an index, node 5, and the test that it
    /// is below n, node 6.
    const SIDE: &str = "W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\nS 5 0\n$Q 2\n";

    /// A turn over an array that reads entry i, stops where i is not
    /// below the length, writes what it read at `out` and moves i by one
    /// or by two as the entry's low bit says: `out` is at most i only
    /// because either step is at least one.
    const PACK: &str = "B\nWV 0\nWV 1\nWV 2\nAV 0\nU 1\nS 1 2\nZ 5\naget 3 1\nwadd 1 4\nU 2\nwadd 1 9\nD 7 4\nT 11 10 8\naset 3 0 7\nZ 6\naite 14 13 3\nwadd 0 4\nU 0\nT 6 4 17\nT 6 0 16\nT 6 1 12\nstop 18\nAN 15\nN 19 20 2\nW 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nXL 0 0 w 0 3 3 0 | 4\nO 5\nQ 2\n";

    #[test]
    fn a_read_on_one_side_of_a_choice_is_held_to_the_test_of_that_side() {
        // Arrange, Act: the entry where the index is below n, else 0.
        let found = found(&SIDE.replace('$', "aget 4 5\nT 6 7 3\nO 8\n"));

        // Assert: no test of the index, on the side where node 6 is not
        // zero and nowhere else.
        assert_eq!(found.held[0].get(&7), Some(&vec![(6, true)]));
        assert!(!found.free[0].contains(&7));
        assert!(found.cuts[0].is_empty());
        assert!(found.lines.iter().any(|line| line.starts_with("BG 0 5 4 ") && line.contains("known:6")));
    }

    #[test]
    fn a_read_both_sides_of_a_choice_need_is_not_held() {
        // Arrange, Act: the entry on one side, the entry and one on the other.
        let found = found(&SIDE.replace('$', "aget 4 5\nU 1\nwadd 7 8\nT 6 7 9\nO 10\n"));

        // Assert
        assert!(found.held[0].is_empty() && found.free[0].is_empty());
    }

    #[test]
    fn an_and_whose_first_side_shows_the_index_its_second_reads_is_taken_a_side_at_a_time() {
        // Arrange, Act: a choice on the index being below n and the
        // entry being word 0x40 of the call.
        let found = found(&SIDE.replace('$', "aget 4 5\nW 40\nE 7 8\nD 6 9\nT 10 8 3\nO 11\n"));

        // Assert: the AND is cut, and the read lies past its first side.
        assert_eq!(found.cuts[0].get(&10), Some(&Cut { first: 6, second: 9, and: true }));
        assert_eq!(found.held[0].get(&7), Some(&vec![(6, true)]));
    }

    #[test]
    fn independent_bounds_still_allow_short_circuiting_a_private_load() {
        let g = "U 4\nU 0\nanew 0 1\nW 0\nZ 3\naget 2 1\nZ 5\nD 4 6\nT 7 0 1\nO 8\n";
        for test in ["D 4 6", "or 4 6"] {
            let r = found(&g.replace("D 4 6",test));
            assert!(r.free[0].contains(&5) && r.cuts[0].contains_key(&7));
        }
        assert!(found(&g.replace("D 4 6", "D 3 6")).cuts[0].is_empty());
        assert!(found(&g.replace("O 8", "wadd 8 5\nO 9")).cuts[0].is_empty());
    }

    #[test]
    fn an_or_none_of_whose_sides_shows_anything_is_not_cut() {
        // Arrange, Act: a choice on the index being below n or word
        // 0x40 being zero, between two words of the call.
        let found = found(&SIDE.replace('$', "W 40\nZ 7\nor 6 8\nT 9 7 5\nO 10\n"));

        // Assert
        assert!(found.cuts[0].is_empty() && found.held[0].is_empty());
    }

    #[test]
    fn a_store_on_the_side_whose_test_shows_its_index_is_made_by_the_choice() {
        // Arrange, Act: word 0x40 stored at the index where it is below
        // n, and entry 0 of what that leaves.
        let found = found(&SIDE.replace('$', "W 40\naset 4 5 7\naite 6 8 4\naget 9 3\nO 10\n"));

        // Assert: the choice, node 9, makes the store, node 8, on the
        // side where node 6 is not zero.
        assert_eq!(found.stores[0].get(&9), Some(&(8, vec![(6, true)])));
    }

    #[test]
    fn a_turn_s_stop_that_is_one_test_holds_what_only_a_turn_that_goes_on_needs() {
        // Arrange, Act
        let found = found(PACK);

        // Assert: the read of entry i, node 7, past the stop's test,
        // node 5; and the store at `out`, node 13, made by its choice,
        // node 15, there too.
        assert_eq!(found.held[1].get(&7), Some(&vec![(5, true)]));
        assert_eq!(found.stores[1].get(&15), Some(&(13, vec![(5, true)])));
        assert!(found.free[1].is_empty());
    }

    #[test]
    fn a_stop_covers_zero_turns_only_with_entry_and_progress_on_every_side() {
        // Arrange, Act: i starts at zero and advances one or two. The
        // other loop counts j down, with a second way out after j > 0.
        let pack = found(PACK);
        let shift = found(SHIFT);

        // Assert
        assert_eq!(pack.guards.get(&0), Some(&5));
        assert_eq!(shift.guards.get(&0), Some(&7));
        for prefix in ["BZ 0 5 ;", "BP 0 11:1 ;", "BP 0 11:0 ;"] {
            assert!(pack.lines.iter().any(|line| line.starts_with(prefix)));
        }
        assert!(shift.lines.iter().any(|line| line.starts_with("BP 0 ;") && line.contains("subUp:")));
        let parsed = parse(PACK);
        assert!(find_with_stops(&parsed.graph, &parsed.bodies, &parsed.requires, false).guards.is_empty());
    }

    #[test]
    fn equality_stops_only_when_the_index_cannot_skip_the_end() {
        // The loop stops at i == n. A step of two may pass an odd n.
        let text = "B\nWV 0\nWV 1\nAV 0\nE 0 1\nZ 3\nU 1\nwadd 0 5\naget 2 0\naset 2 0 7\naite 4 8 2\nU 0\nT 3 5 10\nT 3 0 6\nstop 11\nAN 9\nN 12 1\nW 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nXL 0 0 w 0 3 0 | 4\nO 5\nQ 2\n";
        let unit = found(text);
        assert_eq!(unit.guards.get(&0), Some(&3));
        assert!(unit.lines.iter().any(|line| line.contains("strict:")));
        assert!(found(&text.replace("U 1\n", "U 2\n")).guards.is_empty());
    }

    #[test]
    fn keep_the_counter_if_it_can_run_out_first_or_the_turn_reads_it() {
        // Arrange: zero turns for a possibly positive length, no progress
        // on one side, a possible wrap, a read of r, or a second site.
        for text in [
            PACK.replace("XL 0 0 w", "XL 0 3 w"),
            PACK.replace("T 11 10 8", "T 11 1 8"),
            PACK.replace("U 2\n", &format!("U {:x}\n", U256::MAX)),
            PACK.replace("D 7 4", "WV 3"),
            PACK.replace("O 5", "XL 0 3 w 0 3 3 0 | 4\nO 5 6"),
            SHIFT.replace("T 11 0 5", "T 11 0 0"),
        ] {
            // Act, Assert
            assert!(found(&text).guards.is_empty(), "{text}");
        }
    }

    #[test]
    fn a_bound_a_turn_keeps_on_each_side_of_one_of_its_tests_is_kept() {
        // Arrange, Act
        let found = found(PACK);

        // Assert: `out` at most i, node 0 at most node 1, at the head;
        // shown for a turn that goes on a side at a time of the test of
        // the low bit, node 11, with the sum's lower bound each time.
        let head = found.lines.iter().find(|line| line.starts_with("BI 0 ")).expect("the body's bounds");
        assert!(head.split(' ').any(|bound| bound == "0,1:n0/0,1:n1"));
        for side in ["BR 0 go 11:1 ; ", "BR 0 go 11:0 ; "] {
            let line = found.lines.iter().find(|line| line.starts_with(side)).expect("a side of the turn");
            assert!(line.contains("addDown:"));
        }
        assert!(found.lines.iter().any(|line| line.starts_with("BR 0 stop ; ")));
    }

    #[test]
    fn stride_guard_checks_last_lane_and_zero_trip() {
        let find = |off, shrink| {
            let text = format!("B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU 2\nwmul 4 3\nU {off}\nwadd 5 6\naget 2 7\naset 2 3 8\nAN 9\nN 0\nW 0\nU 0\nanew 0 1\nU {shrink}\nshrby 3 0\nXL 0 4 a 0 4 | 2\naget 5 1\nO 6\n");
            let p = parse(&text);
            find_options(&p.graph, &p.bodies, &[], crate::arrays::Options { specialize: false,
                stops: true, simplify: true, satellites: false, split_reads: true, hot: true, forward: false, word_bounds: true, stride_bounds: true,
            })
        };
        let ok = find(1, 1);
        assert!(ok.free[1].contains(&8));
        assert!(ok.lines.iter().any(|s| s.contains("shrUp:")));
        assert!(!find(2, 1).free[1].contains(&8));
        assert!(!find(1, 0).free[1].contains(&8));
    }

    #[test]
    fn hot_reverse_index_needs_a_positive_size() {
        let find = |n: &str| {
            let text = format!("U {n}\nU 0\nanew 0 1\nalen 2\nU 1\nwsub 3 4\naget 2 5\nO 6\n");
            let p = parse(&text);
            find_options(&p.graph, &[], &[], crate::arrays::Options { specialize: false,
                stops: true, simplify: false, satellites: false, split_reads: false, word_bounds: false, stride_bounds: false, hot: true, forward: false,
            })
        };
        let ok = find("8");
        assert!(ok.free[0].contains(&6));
        assert!(ok.lines.iter().any(|l| l.contains("sizeDown:")));
        assert!(!find("0").free[0].contains(&6));
    }

    #[test]
    fn a_read_at_an_index_nothing_bounds_is_not_free() {
        // Arrange, Act: entry of a word of the call.
        let found = found("W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\naget 4 5\nO 6\nQ 2\n");

        // Assert
        assert!(found.free[0].is_empty() && found.held[0].is_empty());
    }
}
