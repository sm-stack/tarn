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

mod certificate;
mod facts;
mod finder;
mod linear;
mod loops;
mod memo;
mod paths;
mod prove;
#[cfg(test)]
mod tests;

use finder::find_with;
use linear::{Delta, Key};
pub use memo::SHARED;

use crate::graph::{Body, FGraph, FNode, Requirement};
use ruint::aliases::U256;
use rustc_hash::FxHashMap;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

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
        Side {
            ts: vec![(q, 1)],
            k: 0,
        }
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
    /// The hashes of a window that ends inside its array.
    pub windows: Vec<HashSet<u32>>,
    pub lines: Vec<String>,
}

impl Found {
    /// How many accesses of a unit need no test of their own.
    fn untested(&self, unit: usize) -> usize {
        self.free[unit].len() + self.held[unit].len() + self.stores[unit].len()
    }

    /// These and the windows that need no clamp. An access left with a test
    /// must be looked for in `untested`: a window would stand in for it.
    fn paid(&self, unit: usize) -> usize {
        self.untested(unit) + self.windows[unit].len()
    }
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
    if depth == 0 {
        return None;
    }
    match g.nodes[x as usize] {
        FNode::Num(k) => small(k),
        FNode::ALen(a) => {
            let FNode::ANew(n, _) = g.nodes[root(g, a) as usize] else {
                return None;
            };
            fixed_value(g, n, depth - 1)
        }
        FNode::WMul(a, b) => fixed_value(g, a, depth - 1)?
            .checked_mul(fixed_value(g, b, depth - 1)?)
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
    deltas: Vec<Rc<Delta>>,
    reduce: FxHashMap<Key, usize>,
    expand: FxHashMap<Key, usize>,
    reducers: FxHashMap<Key, Vec<usize>>,
    /// All that the search reads of the bounds known.
    state: memo::State,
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
    /// Whether an array's length is guessed from all that is known of it
    /// (`length_floors`).
    wide: bool,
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
    /// Whether array lengths are guessed from all that is known of them.
    wide: bool,
    /// The length each place that names a shared body gives its array, by
    /// body and array and then by unit and loop.
    floors: HashMap<(usize, usize), HashMap<(usize, u32), u128>>,
    /// The units a wide search would tell of a length this one does not.
    told: HashSet<usize>,
    free: Vec<HashSet<u32>>,
    held: Vec<HashMap<u32, Vec<Test>>>,
    stores: Vec<HashMap<u32, (u32, Vec<Test>)>>,
    cuts: Vec<HashMap<u32, Cut>>,
    windows: Vec<HashSet<u32>>,
    /// The lines of each unit, written again where it is gone through again.
    lines: Vec<Vec<String>>,
}

/// The bounds of a kernel and its bodies, common to all callers.
pub fn find(graph: &FGraph, bodies: &[Body], requires: &[Requirement]) -> Found {
    find_with_stops(graph, bodies, requires, true)
}

pub(crate) fn find_with_stops(
    graph: &FGraph,
    bodies: &[Body],
    requires: &[Requirement],
    stops: bool,
) -> Found {
    find_options(
        graph,
        bodies,
        requires,
        crate::arrays::Options {
            specialize: false,
            stops,
            simplify: false,
            satellites: false,
            split_reads: true,
            word_bounds: false,
            stride_bounds: false,
            forward: false,
            hot: false,
        },
    )
}

pub(crate) fn find_options(
    graph: &FGraph,
    bodies: &[Body],
    requires: &[Requirement],
    options: crate::arrays::Options,
) -> Found {
    memo::shared(std::env::var_os(SHARED).map(Into::into), || find_in(graph, bodies, requires, options))
}

fn find_in(
    graph: &FGraph,
    bodies: &[Body],
    requires: &[Requirement],
    options: crate::arrays::Options,
) -> Found {
    let mut sites = vec![0; bodies.len()];
    for spec in std::iter::once(graph)
        .chain(bodies.iter().map(|b| &b.graph))
        .flat_map(|g| &g.loops)
    {
        sites[spec.body as usize] += 1;
    }
    // With the reasons the checker reads; with the others too; and with
    // more guesses of an array's length. Each is kept only where it pays
    // for an access more, or an artifact would change for nothing.
    let paid = |found: &Found| -> usize {
        (0..found.free.len()).map(|unit| found.paid(unit)).sum()
    };
    let better = |new: Found, old: Found| {
        if (paid(&new), new.guards.len()) > (paid(&old), old.guards.len()) { new } else { old }
    };
    // One more test in a loop can cost more than several fewer outside it.
    let nowhere_less = |new: &Found, old: &Found| {
        (0..old.free.len()).all(|unit| new.paid(unit) >= old.paid(unit))
    };
    let run = |more, wide| find_with(graph, bodies, requires, (more, wide), sites.clone(), options);
    let (more, told) = run(true, false);
    let best = if options.hot { more } else { better(more, run(false, false).0) };
    // The search is most of the work, so only for a unit that hears of a
    // length and has an access left with a test, or names a body that has.
    let graphs: Vec<&FGraph> = std::iter::once(graph).chain(bodies.iter().map(|b| &b.graph)).collect();
    let left = |unit: usize| {
        let accesses = graphs[unit].nodes.iter().filter(|n| matches!(n, FNode::AGet(..) | FNode::ASet(..)));
        best.untested(unit) < accesses.count()
    };
    let mut open: Vec<bool> = Vec::new();
    for unit in (1..graphs.len()).chain([0]) {
        let below = graphs[unit].loops.iter().any(|l| open.get(l.body as usize) == Some(&true));
        let here = left(unit) || below;
        if here && told.contains(&unit) {
            let wide = run(true, true).0;
            return if nowhere_less(&wide, &best) { better(wide, best) } else { best };
        }
        open.push(here);
    }
    best
}
