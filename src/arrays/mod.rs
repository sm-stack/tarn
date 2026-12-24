//! Arrays out of a kernel: each array is a stretch of memory, and what
//! reads and writes one becomes words and explicit memory operations.
//! Frames with fresh results carry a floor and a cursor. Each allocation
//! writes a length header and initializes the payload even in reused space.
//! At the back edge only changed buffers are packed above the floor.
//! The rest of the optimizer
//! sees words alone. A read-only literal instead becomes a packed code
//! lookup (`Rom`) with no allocation or loop state.
//!
//! An array is its base, a word: the address of its entry 0. Each array of
//! the kernel lies after the one made before it, the first where the
//! code's own memory ends (`Base`). A store gives the base again under a
//! new name, so whatever reads the array after it comes after it. A body
//! takes the base of each of its arrays as a word of its state or an
//! argument more, after its own words, and its length as one more after
//! those; where the source already keeps that length as a word no turn
//! changes, that word is the length.
//!
//! An access tests its index (`guard`): past the end a read is of the
//! word at address 0 and a write puts 0 there, so that word stays 0, which
//! the layout holds to (`codegen::structured`). One whose index is shown
//! to be an entry's (`bounds::find`) has no test: the word at the entry's
//! address is read or written as it is. One whose index only the tests
//! on the way to it show is laid so too, and held to those tests
//! (`FGraph::held`): the layout runs it only inside the branches that
//! say so. Where such a test is an OR or an AND whose first side shows
//! what the second reads, each choice on it is two, one a side
//! (`choice`), so that the layout tests the first side and reads past
//! it; and a store one side of a choice of arrays makes is a store
//! under a choice between the array's base before and after.
//!
//! An array is written in place, so the source may not read one again
//! once it has set an entry of it or given it to a loop or a function
//! that writes it: such a kernel is refused, and so is all else named in
//! the messages below. Nothing here is trusted.
//!
//! Two arrays may be in one place: a loop that takes no turn leaves the
//! array it took, and a function may return its argument. So each array
//! has the set of places it may be in (`Stores`), and a write to one ends
//! every other whose set meets its own.
//!
//! A source need not be written so. Before its arrays become memory a
//! copy is made ready (`tidy`): an array read after a loop that only
//! read it is read as what the loop left, and a choice of arrays over a
//! choice is one choice. That the copy computes the source is checked in
//! Lean (`RefineArr.lean`), from where each node went.
//!
//! A loop that fills a new array with words of the call's data, one
//! after another, is one node of that copy (`copies`, `FNode::ACopy`)
//! and one CALLDATACOPY of the code (`FNode::CdCopy`).

mod analysis;
mod copy;
mod flatten;
mod layout;
mod reuse;
#[cfg(test)]
mod tests;
mod tidy;

pub(crate) use analysis::{array_readers, stores_of, uses, Store, Stores, Use};
pub use analysis::{allocation_bounds, carried};
pub use copy::copies;
pub(crate) use copy::copies_with;
pub(crate) use flatten::flatten_with;
pub(crate) use reuse::{reduce_products, reuse_prefixes};
pub use tidy::tidy;

#[cfg(test)]
use crate::graph::FNode;
use crate::graph::{Body, FGraph, Requirement};
#[cfg(test)]
use ruint::aliases::U256;
use std::collections::HashMap;

/// A kernel with its arrays as memory, and where each node went: an array
/// to its base.
pub struct Flat {
    pub graph: FGraph,
    pub to: Vec<u32>,
    pub bodies: Vec<Body>,
    pub body_to: Vec<Vec<u32>>,
    /// Of the kernel, then of each body: the nodes made here, by number.
    pub why: Vec<HashMap<u32, Why>>,
    /// The bounds that pay for the accesses laid with no test, as lines
    /// of the facts (`bounds`).
    pub bounds: Vec<String>,
    /// The stop comparisons, in the flat bodies' numbering.
    pub guards: HashMap<usize, u32>,
}

/// What a node made here is to the checker, which reads the kernel with
/// its arrays: the witness of its instruction is of the source's nodes.
/// `Inside(i, a)` tests index `i` against the length of array `a`,
/// `Off(i)` is 32 times an index and `Size(a)` 32 times a length, `Mask(v)`
/// a word times a test, `Read`, `Store` and `Hash` the source's node the
/// instruction computes, `Put(r, v)` a store with no test of array `r`'s
/// entry to word `v`, `Copy(r)` the copy of the call's data that array
/// `r` is, and `Plain` an instruction that names none.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Why {
    Inside(u32, u32),
    Off(u32),
    /// An unguarded entry at this byte displacement from region zero.
    Direct(usize),
    Size(u32),
    Plain,
    Mask(u32),
    Read(u32),
    Store(u32),
    Hash(u32),
    Put(u32, u32),
    Copy(u32),
}

impl Why {
    /// The same, its nodes under other names.
    pub fn over(&self, name: &impl Fn(u32) -> u32) -> Why {
        match *self {
            Why::Inside(i, a) => Why::Inside(name(i), name(a)),
            Why::Direct(d) => Why::Direct(d),
            Why::Off(i) => Why::Off(name(i)),
            Why::Size(a) => Why::Size(name(a)),
            Why::Plain => Why::Plain,
            Why::Mask(v) => Why::Mask(name(v)),
            Why::Read(r) => Why::Read(name(r)),
            Why::Store(r) => Why::Store(name(r)),
            Why::Hash(r) => Why::Hash(name(r)),
            Why::Put(r, v) => Why::Put(name(r), name(v)),
            Why::Copy(r) => Why::Copy(name(r)),
        }
    }
}

#[derive(Clone, Copy)]
pub struct Options {
    /// Pass the tail scratch cursor through potential satellite calls.
    pub satellites: bool,
    /// Also omit the frontier across scalar-only call chains.
    pub specialize: bool,
    /// Propagate upper bounds through unsigned division and variable masks.
    pub word_bounds: bool,
    /// Reuse the stored word for a read with a proven index bound.
    pub forward: bool,
    /// Try scaled counted-index certificates on dynamic lengths.
    pub stride_bounds: bool,
    pub hot: bool,
    pub stops: bool,
    pub simplify: bool,
    /// Also split guards whose private reads already have bounds.
    pub split_reads: bool,
}

/// A loop or a call as its unit was flattened: the unit (0 the kernel,
/// `b + 1` body `b`), its place among that unit's loops, whether it is a
/// call, how many words it starts from and the length of each array it
/// starts from.
struct Site {
    unit: usize,
    at: usize,
    call: bool,
    words: usize,
    fixed: Vec<Option<(usize, usize)>>,
    lens: Vec<u32>,
    scratch: Vec<u32>,
}

/// The kernel with every array as memory. `requires` are the nodes the
/// kernel requires: an array's length must be one a requirement holds
/// below 2^32, so that no address of an entry wraps.
pub fn flatten(graph: &FGraph, bodies: &[Body], requires: &[Requirement]) -> Result<Flat, String> {
    flatten_with(
        graph,
        bodies,
        requires,
        Options {
            specialize: false,
            stops: true,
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

#[test]
fn invalid_array_references_fail_before_flattening() {
    let mut g = FGraph::over(U256::from(17));
    g.nodes.push(FNode::ANew(u32::MAX, 0));
    assert!(flatten(&g, &[], &[]).is_err());
}
