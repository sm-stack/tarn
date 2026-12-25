//! A region: steps that several ways through an ordered frame share, over
//! words of their own. Its graph is laid out as a frame that is entered, with
//! its arguments on the stack, the first on top, and the return address over
//! them. The caller has an `Enter` for each use. `Structured::share` puts the
//! frame after the caller's code, once.
//!
//! What a region runs on is not checked here: the checker follows it for each
//! depth it is entered at (`formal/Tarn/Tx/Cfg.lean`).
use super::*;
use crate::graph::Effect::{Back, Param};

/// The number that stands for a region where a function has one of its own.
pub(super) const NUMBER: usize = usize::MAX;

/// What a caller has to know of its region.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Callee {
    pub args: usize,
    /// The most words it has on the stack, its arguments among them.
    pub peak: usize,
    pub gas: u32,
}

/// The frame of a region and what its callers know of it.
pub type Entered<'a> = (&'a Structured, Callee);

/// How many arguments `low` takes if it is a region, which goes back at its
/// last operation and nowhere else.
pub(super) fn arguments(low: &Lowered) -> Result<Option<usize>, LayoutError> {
    let at = |is: fn(&LOp) -> bool| low.ops.iter().filter(|&op| is(op)).count();
    let args = at(|op| matches!(op, LOp::Effect(Param(_), ..)));
    match (at(|op| matches!(op, LOp::Effect(Back, ..))), args) {
        (0, 0) => Ok(None),
        (1, _) if matches!(low.outputs[..], [last] if matches!(low.ops[last as usize], LOp::Effect(Back, ..))) => Ok(Some(args)),
        _ => Err("a region has one end, and only a region has parameters".into()),
    }
}
