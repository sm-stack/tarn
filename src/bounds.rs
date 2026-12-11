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
//! owes them and a turn keeps them.
//!
//! What it does not do: search beyond those shapes; a bound that needs a
//! test of a path other than a requirement of the kernel, a turn's stop
//! or the first side of a stop that is an OR; a body named in two places
//! with bounds the second does not owe (nothing is then laid without its
//! test). Nothing here is trusted: a bound that does not hold is refused
//! by the checker, and the artifact with it.

use crate::graph::{Body, FGraph, FNode};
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
    Num(u32, bool),
    Turns(u32),
    SubUp(u32, Uses),
    SubDown(u32, Uses, Uses),
    AddUp(u32),
    MulUp(u32),
    ShrUp(u32),
    Made(u32, bool),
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

/// A stop that is an OR, tested a side at a time: the two sides, the OR,
/// its ISZERO where the body has one, and the store a turn makes only
/// where it goes on, as the choice of arrays and the store it chooses.
#[derive(Clone, Debug, Default)]
pub struct Split {
    pub first: u32,
    pub second: u32,
    pub either: u32,
    pub not: Option<u32>,
    pub store: Option<(u32, u32)>,
}

/// What was found: for the kernel and then each body, the reads and the
/// stores whose index is below the length wherever they are made, and
/// those where it is only past a side of the stop; the bodies whose stop
/// is tested a side at a time; and the lines of the facts.
#[derive(Clone, Debug, Default)]
pub struct Found {
    pub free: Vec<HashSet<u32>>,
    pub lazy: Vec<HashSet<u32>>,
    pub split: Vec<Option<Split>>,
    pub lines: Vec<String>,
}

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
    from: Vec<Option<(Why, Vec<usize>)>>,
    index: HashMap<Bound, usize>,
    tried: HashSet<(u8, u32)>,
}

impl<'a> Ctx<'a> {
    fn new(g: &'a FGraph, ctr: Option<u32>, hyps: &[Bound]) -> Ctx<'a> {
        let mut ctx = Ctx { g, ctr, known: Vec::new(), from: Vec::new(), index: HashMap::new(), tried: HashSet::new() };
        hyps.iter().for_each(|b| ctx.hyp(b.clone()));
        ctx
    }

    fn hyp(&mut self, b: Bound) {
        if !self.index.contains_key(&b) {
            self.index.insert(b.clone(), self.known.len());
            self.known.push(b);
            self.from.push(None);
        }
    }

    fn add(&mut self, b: Bound, why: Why, needs: Vec<usize>) -> usize {
        if let Some(&at) = self.index.get(&b) {
            return at;
        }
        self.index.insert(b.clone(), self.known.len());
        self.known.push(b);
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
            FNode::Lt(a, b) => {
                let (qa, qb) = (Qty::Node(a), Qty::Node(b));
                let le = if nz { Bound::Le(Side::of(&[(qa, 1)], 1), Side::one(qb)) } else { Bound::Le(Side::one(qb), Side::one(qa)) };
                self.add(le, Why::Below(at), vec![at]);
            }
            _ => {}
        }
    }

    /// The bounds each node gives, where what one needs is known by now.
    fn refresh(&mut self) {
        for x in 0..self.g.nodes.len() as u32 {
            let (q, once) = (Qty::Node(x), |tried: &mut HashSet<(u8, u32)>, rule: u8| tried.insert((rule, x)));
            match self.g.nodes[x as usize] {
                FNode::Num(k) => {
                    if let (Some(k), true) = (small(k), once(&mut self.tried, 0)) {
                        self.add(Bound::Le(Side::one(q), Side::num(k)), Why::Num(x, true), vec![]);
                        self.add(Bound::Le(Side::num(k), Side::one(q)), Why::Num(x, false), vec![]);
                    }
                }
                FNode::WVar(j) if Some(j) == self.ctr => {
                    if once(&mut self.tried, 1) {
                        self.add(Bound::Le(Side::num(1), Side::one(q)), Why::Turns(x), vec![]);
                    }
                }
                FNode::WSub(a, b) => {
                    let (qa, qb) = (Qty::Node(a), Qty::Node(b));
                    if !self.tried.contains(&(2, x)) {
                        if let Some(uses) = self.prove(&Side::one(qb), &Side::one(qa)) {
                            self.tried.insert((2, x));
                            let needs = uses.iter().map(|u| u.0).collect();
                            self.add(Bound::Le(Side::of(&[(q, 1), (qb, 1)], 0), Side::one(qa)), Why::SubUp(x, uses), needs);
                        }
                    }
                    if self.tried.contains(&(2, x)) && !self.tried.contains(&(3, x)) {
                        let under = self.prove(&Side::one(qb), &Side::one(qa));
                        let word = self.prove_within(&Side::of(&[(qa, 1)], 1));
                        if let (Some(uses), Some(word)) = (under, word) {
                            self.tried.insert((3, x));
                            let needs = uses.iter().chain(&word).map(|u| u.0).collect();
                            self.add(Bound::Le(Side::one(qa), Side::of(&[(q, 1), (qb, 1)], 0)), Why::SubDown(x, uses, word), needs);
                        }
                    }
                }
                FNode::WAdd(a, b) => {
                    if once(&mut self.tried, 4) {
                        self.add(Bound::Le(Side::one(q), Side::of(&[(Qty::Node(a), 1), (Qty::Node(b), 1)], 0)), Why::AddUp(x), vec![]);
                    }
                }
                FNode::WMul(a, b) => {
                    if let FNode::Num(k) = self.g.nodes[a as usize] {
                        if let (Some(k), true) = (small(k).and_then(|k| u64::try_from(k).ok()), once(&mut self.tried, 5)) {
                            self.add(Bound::Le(Side::one(q), Side::of(&[(Qty::Node(b), k)], 0)), Why::MulUp(x), vec![]);
                        }
                    }
                }
                FNode::ShrBy(s, a) => {
                    if let FNode::Num(k) = self.g.nodes[s as usize] {
                        if let (Some(k), true) = (small(k).filter(|&k| k < 60), once(&mut self.tried, 6)) {
                            self.add(Bound::Le(Side::of(&[(q, 1 << k)], 0), Side::one(Qty::Node(a))), Why::ShrUp(x), vec![]);
                        }
                    }
                }
                FNode::ANew(..) | FNode::ASet(..) | FNode::AIte(..) | FNode::ACopy(..) => {
                    if once(&mut self.tried, 7) {
                        let r = root(self.g, x);
                        if r != x {
                            self.add(Bound::Le(Side::one(Qty::Len(x)), Side::one(Qty::Len(r))), Why::Long(x, r), vec![]);
                            self.add(Bound::Le(Side::one(Qty::Len(r)), Side::one(Qty::Len(x))), Why::Long(r, x), vec![]);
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
        let mut net = Lin::new();
        lin_add(&mut net, l, 1)?;
        lin_add(&mut net, r, -1)?;
        let les: Vec<(usize, Lin)> = self
            .known
            .iter()
            .enumerate()
            .filter_map(|(at, b)| match b {
                Bound::Le(hl, hr) => {
                    let mut d = Lin::new();
                    lin_add(&mut d, hr, 1)?;
                    lin_add(&mut d, hl, -1)?;
                    d.retain(|_, v| *v != 0);
                    (!d.is_empty()).then_some((at, d))
                }
                _ => None,
            })
            .collect();
        let (mut seen, mut left) = (HashSet::new(), 20_000u32);
        let mut used = Vec::new();
        search(&les, net, 9, &mut seen, &mut left, &mut used).then(|| {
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
                Why::Below(i) => Why::Below(name(*i)),
                Why::SubUp(x, uses) => Why::SubUp(*x, renamed(uses)),
                Why::SubDown(x, uses, word) => Why::SubDown(*x, renamed(uses), renamed(word)),
                Why::Pick(i, x, up) => Why::Pick(name(*i), *x, *up),
                other => other.clone(),
            })
            .collect();
        Cert { hyps: given.iter().map(|&at| self.known[at].clone()).collect(), whys, uses: goals.iter().map(renamed).collect() }
    }
}

/// Bounds added until nothing of `net` is above 0, to a depth.
fn search(les: &[(usize, Lin)], net: Lin, depth: u32, seen: &mut HashSet<Vec<(Key, i128)>>, left: &mut u32, used: &mut Vec<usize>) -> bool {
    let Some((&key, _)) = net.iter().find(|(_, v)| **v > 0) else { return true };
    if depth == 0 || *left == 0 || !seen.insert(net.iter().filter(|(_, v)| **v != 0).map(|(k, v)| (*k, *v)).collect()) {
        return false;
    }
    *left -= 1;
    for (at, d) in les {
        if d.get(&key).is_some_and(|v| *v < 0) {
            let mut next = net.clone();
            let fits = d.iter().all(|(k, v)| {
                let e = next.entry(*k).or_insert(0);
                e.checked_add(*v).map(|sum| *e = sum).is_some()
            });
            if !fits {
                continue;
            }
            used.push(*at);
            if search(les, next, depth - 1, seen, left, used) {
                return true;
            }
            used.pop();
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
    let mut text = s.k.to_string();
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
        Why::Below(i) => format!("below:{i}"),
        Why::Num(x, up) => format!("num:{x}:{}", *up as u8),
        Why::Turns(x) => format!("turns:{x}"),
        Why::SubUp(x, uses) => format!("subUp:{x}:{}", uses_text(uses)),
        Why::SubDown(x, uses, word) => format!("subDown:{x}:{}:{}", uses_text(uses), uses_text(word)),
        Why::AddUp(x) => format!("addUp:{x}"),
        Why::MulUp(x) => format!("mulUp:{x}"),
        Why::ShrUp(x) => format!("shrUp:{x}"),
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
fn shapes(p: &Params) -> Vec<Bound> {
    let mut out = Vec::new();
    let words: Vec<Qty> = p.words.iter().flatten().chain(&p.ctr).map(|&x| Qty::Node(x)).collect();
    for (k, a) in p.arrays.iter().enumerate() {
        let Some(a) = *a else { continue };
        out.push(Bound::Le(Side::one(Qty::Ghost(k as u32)), Side::one(Qty::Len(a))));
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

struct Finder<'a> {
    graph: &'a FGraph,
    bodies: &'a [Body],
    requires: Vec<u32>,
    /// Of each body: its bounds at the head and the place that named it.
    inv: Vec<Option<(Vec<Bound>, (usize, u32))>>,
    free: Vec<HashSet<u32>>,
    lazy: Vec<HashSet<u32>>,
    split: Vec<Option<Split>>,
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
    fn unit(&mut self, unit: usize, hyps: &[Bound], ctr: Option<u32>) -> Result<Ctx<'a>, String> {
        let g = self.unit_graph(unit);
        let mut ctx = Ctx::new(g, ctr, hyps);
        self.free[unit].clear();
        self.lazy[unit].clear();
        self.split[unit] = None;
        self.lines[unit].clear();
        let mut seen: HashSet<u32> = HashSet::new();
        for (id, node) in g.nodes.iter().enumerate() {
            let id = id as u32;
            if unit == 0 {
                for &r in self.requires.clone().iter().filter(|&&r| r < id) {
                    ctx.assume(r, true);
                }
            }
            match *node {
                FNode::AGet(a, x) | FNode::ASet(a, x, _) => {
                    ctx.refresh();
                    if let Some(uses) = ctx.prove(&Side::of(&[(Qty::Node(x), 1)], 1), &Side::one(Qty::Len(a))) {
                        let cert = ctx.cert(&[uses]);
                        self.free[unit].insert(id);
                        self.lines[unit].push(format!("BG {unit} {x} {a} ; {}", cert_text(&cert)));
                    }
                }
                FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) if seen.insert(l) => {
                    ctx.refresh();
                    self.site(unit, &mut ctx, l)?;
                }
                _ => {}
            }
        }
        ctx.refresh();
        Ok(ctx)
    }

    /// A loop or a call where it is named: the bounds its body starts
    /// with, owed here; the body; and what is known here after it.
    fn site(&mut self, unit: usize, ctx: &mut Ctx<'a>, l: u32) -> Result<(), String> {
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
        let owed = |ctx: &Ctx, b: &Bound| through(b, &enter).and_then(|(l, r)| ctx.prove(&l, &r));
        let fixed = matches!(&self.inv[b], Some((_, place)) if *place != (unit, l));
        let mut inv: Vec<Bound> = match &self.inv[b] {
            Some((inv, _)) if fixed => inv.clone(),
            _ => shapes(&p).into_iter().filter(|c| owed(ctx, c).is_some()).collect(),
        };
        if fixed && inv.iter().any(|c| owed(ctx, c).is_none()) {
            return Err(format!("body {b} is named in two places, and the second does not owe the bounds of the first"));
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
        let ways: Vec<(&str, bool)> = match (spec.count, body.stop) {
            (None, _) => vec![],
            (Some(_), None) => vec![("go", false)],
            (Some(_), Some(_)) => vec![("go", false), ("stop", true)],
        };
        let (end, rounds) = loop {
            let end = self.unit(b + 1, &inv, spec.count.map(|_| words as u32))?;
            let mut rounds = Vec::new();
            let mut kept = vec![true; inv.len()];
            for &(way, stops) in &ways {
                let mut at = end.clone();
                if let Some(stop) = body.stop {
                    let (test, nz) = stop_test(&body.graph, stop);
                    at.assume(test, nz == stops);
                }
                at.refresh();
                let uses: Vec<Option<Uses>> = inv.iter().map(|c| after(c).and_then(|(l, r)| at.prove(&l, &r))).collect();
                uses.iter().enumerate().for_each(|(i, u)| kept[i] &= u.is_some());
                if uses.iter().all(|u| u.is_some()) {
                    let uses: Vec<Uses> = uses.into_iter().flatten().collect();
                    rounds.push(format!("BR {b} {way} ; {}", cert_text(&at.cert(&uses))));
                }
            }
            if kept.iter().all(|&k| k) {
                break (end, rounds);
            }
            if fixed {
                return Err(format!("body {b} does not keep its bounds"));
            }
            inv = inv.into_iter().zip(kept).filter(|(_, k)| *k).map(|(c, _)| c).collect();
        };
        self.inv[b] = Some((inv.clone(), self.inv[b].as_ref().map_or((unit, l), |(_, place)| *place)));
        if spec.count.is_some() {
            self.split_of(b, &end);
        }
        let entry: Vec<Uses> = inv.iter().map(|c| owed(ctx, c).expect("a bound owed")).collect();
        let mut lines = vec![
            format!("BI {b} ; {}", join(&inv, bound_text)),
            format!("BE {key} ; {} ; {}", join(&ghosts, |q| qty_text(*q)), cert_text(&ctx.cert(&entry))),
        ];
        lines.extend(rounds);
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
        Ok(())
    }
}

impl<'a> Finder<'a> {
    /// A body whose stop is an OR, where testing its first side alone
    /// first lets a read past it, or the store of a turn that goes on,
    /// be laid with no test: the second side is then computed only where
    /// the first is zero, and the store made only where both are.
    fn split_of(&mut self, b: usize, end: &Ctx<'a>) {
        let (body, unit) = (&self.bodies[b], b + 1);
        let g = &body.graph;
        let Some(stop) = body.stop else { return };
        let (either, true) = stop_test(g, stop) else { return };
        let FNode::Or(first, second) = g.nodes[either as usize] else { return };
        let not = g.nodes.iter().position(|n| *n == FNode::IsZero(either)).map(|p| p as u32);
        let mut past = end.clone();
        past.assume(first, false);
        past.refresh();
        let mut on = past.clone();
        on.assume(second, false);
        on.refresh();
        let inside = |ctx: &Ctx, x: u32, a: u32| ctx.prove(&Side::of(&[(Qty::Node(x), 1)], 1), &Side::one(Qty::Len(a))).map(|uses| ctx.cert(&[uses]));
        let readers = |x: u32| g.nodes.iter().filter(|n| !matches!(n, FNode::Loop(..) | FNode::WLoop(..) | FNode::ALoop(..)) && n.reads().contains(&x)).count();
        // The store of a turn that goes on: an entry set in the array
        // the turn leaves where its stop is zero, and nowhere else.
        let store = g.nodes.iter().enumerate().find_map(|(id, n)| match *n {
            FNode::AIte(c, x, y) if Some(c) == not && !body.anext.contains(&x) && readers(x) == 1 => match g.nodes[x as usize] {
                FNode::ASet(a, i, _) if a == y => inside(&on, i, a).map(|cert| (id as u32, x, i, a, cert)),
                _ => None,
            },
            _ => None,
        });
        // What each node is needed for: 3 whatever the stop is, 2 only
        // past its first side, 1 only where the turn goes on.
        let mut need = vec![0u8; g.nodes.len()];
        let mut stack: Vec<(u32, u8)> = body.next.iter().chain(&body.anext).chain(&body.stop).chain(body.requires.iter().map(|(r, _)| r)).map(|&r| (r, 3)).collect();
        while let Some((n, by)) = stack.pop() {
            if need[n as usize] >= by {
                continue;
            }
            need[n as usize] = by;
            let (sides, kept, gone) = match g.nodes[n as usize] {
                FNode::Ite(c, x, y) if c == either => (true, x, y),
                FNode::Ite(c, x, y) if Some(c) == not => (true, y, x),
                FNode::AIte(_, x, y) if store.as_ref().is_some_and(|s| s.0 == n) => (true, y, x),
                _ => (false, 0, 0),
            };
            if sides {
                stack.extend([(first, by), (second, by.min(2)), (kept, by), (gone, by.min(1))]);
                continue;
            }
            match g.nodes[n as usize] {
                FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) => {
                    let spec = &g.loops[l as usize];
                    stack.extend(spec.init.iter().chain(&spec.ainit).chain(&spec.count).map(|&x| (x, by)));
                }
                node => stack.extend(node.reads().into_iter().map(|x| (x, by))),
            }
        }
        let mut lines = Vec::new();
        let mut lazy = HashSet::new();
        for (id, node) in g.nodes.iter().enumerate() {
            let FNode::AGet(a, x) = *node else { continue };
            if self.free[unit].contains(&(id as u32)) {
                continue;
            }
            let cert = match need[id] {
                2 => inside(&past, x, a),
                1 => inside(&on, x, a),
                _ => None,
            };
            if let Some(cert) = cert {
                lazy.insert(id as u32);
                lines.push(format!("BG {unit} {x} {a} ; {}", cert_text(&cert)));
            }
        }
        if let Some((_, _, i, a, cert)) = &store {
            lines.push(format!("BG {unit} {i} {a} ; {}", cert_text(cert)));
        }
        if lazy.is_empty() && store.is_none() {
            return;
        }
        self.lines[unit].extend(lines);
        self.lazy[unit] = lazy;
        self.split[unit] = Some(Split { first, second, either, not, store: store.map(|s| (s.0, s.1)) });
    }
}

/// The bounds of a kernel and its bodies; nothing where a body is named
/// in two places that do not owe the same.
pub fn find(graph: &FGraph, bodies: &[Body], requires: &[(u32, Vec<u8>)]) -> Found {
    let units = bodies.len() + 1;
    let mut finder = Finder {
        graph,
        bodies,
        requires: requires.iter().map(|(r, _)| *r).collect(),
        inv: vec![None; bodies.len()],
        free: vec![HashSet::new(); units],
        lazy: vec![HashSet::new(); units],
        split: vec![None; units],
        lines: vec![Vec::new(); units],
    };
    match finder.unit(0, &[], None) {
        Ok(_) => Found { free: finder.free, lazy: finder.lazy, split: finder.split, lines: finder.lines.into_iter().flatten().collect() },
        Err(_) => Found { free: vec![HashSet::new(); units], lazy: vec![HashSet::new(); units], split: vec![None; units], lines: Vec::new() },
    }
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

    /// n words of the call into an array of n entries, entry n less the
    /// turns left at each turn, and its entry 1 returned.
    const FILL: &str = "B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU 20\nwmul 4 3\nread 5\naset 2 3 6\nAN 7\nN 0\nW 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nXL 0 0 a 0 0 | 4\nU 1\naget 5 6\nO 7\nQ 2\n";

    /// A turn that moves entry j - 1 to entry j and stops where j is 0 or
    /// the entry is not above a key: an array of n entries, n above 0,
    /// and n turns from j = n - 1.
    const SHIFT: &str = "B\nWV 0\nWV 1\nU 0\nU 1\nAV 0\nwsub 0 3\naget 4 5\nS 2 0\nZ 7\nS 1 6\nZ 9\nor 8 10\naset 4 0 6\nZ 11\naite 13 12 4\nT 11 3 2\nT 11 0 5\nstop 15\nAN 14\nN 16 1\nW 0\nU 100000000\nS 0 1\nU 0\nU 1\nS 3 0\nwsub 0 4\nanew 0 3\nW 20\nXL 0 0 a 0 6 8 | 7\naget 9 3\nO 10\nQ 2 5\n";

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
        let split = found.split[1].as_ref().expect("a stop tested a side at a time");
        assert_eq!((split.first, split.second, split.either), (8, 10, 11));
        assert_eq!(split.store, Some((14, 12)));
        assert!(found.lazy[1].contains(&6));
        assert!(!found.free[1].contains(&6));
    }

    #[test]
    fn a_read_at_an_index_nothing_bounds_is_not_free() {
        // Arrange, Act: entry of a word of the call.
        let found = found("W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\naget 4 5\nO 6\nQ 2\n");

        // Assert
        assert!(found.free[0].is_empty() && found.lazy[0].is_empty());
    }
}
