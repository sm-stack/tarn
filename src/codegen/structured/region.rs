//! A region: steps that several ways through an ordered frame share, over
//! words of their own. Its graph is laid out as a frame that is entered, with
//! its arguments on the stack, the first on top, and the return address over
//! them. The caller has an `Enter` for each use. `Structured::share` puts the
//! frame after the caller's code, once.
//!
//! What a region runs on is not checked here: the checker follows it for each
//! depth it is entered at (`formal/Tarn/Tx/Cfg.lean`).
use super::*;
use crate::graph::Effect::{Back, Head, Param, Select};

/// Function numbers start at zero. Reserve the top of the range for
/// returning calls, whose stack effect depends on the arguments at that site.
pub(super) fn number(args: usize) -> usize {
    usize::MAX - args
}

pub(super) fn arity(number: usize) -> Option<usize> {
    let args = usize::MAX - number;
    (args < 1024).then_some(args)
}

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

/// A counted loop owns its closing Select. Its continuation is the false
/// arm, even when the graph ends with several such nested selections.
fn goes_back(low: &Lowered) -> bool {
    let &[mut id] = low.outputs.as_slice() else { return false };
    loop {
        match low.ops[id as usize] {
            LOp::Effect(Back, ..) => return true,
            LOp::Effect(Select, args, Some(head)) if matches!(low.ops[head as usize], LOp::Effect(Head, ..)) => {
                let words = args.words();
                let &[_, _, next] = words.as_slice() else { return false };
                if next >= id { return false; }
                id = next;
            }
            _ => return false,
        }
    }
}

/// How many arguments `low` takes if it is a region, which goes back at its
/// last operation and nowhere else.
pub(super) fn arguments(low: &Lowered) -> Result<Option<usize>, LayoutError> {
    let at = |is: fn(&LOp) -> bool| low.ops.iter().filter(|&op| is(op)).count();
    let args = at(|op| matches!(op, LOp::Effect(Param(_), ..)));
    match (at(|op| matches!(op, LOp::Effect(Back, ..))), args) {
        (0, 0) => Ok(None),
        (1, _) if goes_back(low) => Ok(Some(args)),
        _ => Err("a region has one end, and only a region has parameters".into()),
    }
}
