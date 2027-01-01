//! Lowered operations -> EVM bytecode.
//!
//! Operations run in dependency order. Before each one a short sequence of
//! DUP/SWAP/PUSH/POP arranges its operands on top of the stack; a beam search
//! over stack layouts picks those sequences to minimise gas. A detected loop is
//! emitted once, with its per-iteration constants in a table after the code.
//! The ordinary path checks the bytes again with `lift`. Ordered Tx
//! graphs instead use the Lean segment checker and source equation.

mod beam;
mod canon;
mod builder;
mod emit;
mod hashes;
mod node;
mod objective;
mod ops;
mod options;
mod repeats;
mod schedule;
mod search;
pub mod slots;
mod stack;
mod stores;
mod structured;
#[cfg(test)]
mod tests;

pub use emit::{compete, emit, emit_fragment, Emitted};
pub(crate) use hashes::{apart_hashes, fed_hashes, Fed};
pub(crate) use options::work_done;
pub use objective::{Objective, SIZE_GAS};
pub use ops::{GLAMSTERDAM_BYTE, OSAKA_BYTE};
pub use options::{DROPS, EITHER, IDLE, FORMS, form, LOOPING, WIDEST, ARMS, deeper, order_untried, others, stricter, wider, worked, Options};
pub use search::census;
pub use beam::found_bytes;
pub use repeats::{counted, counting, forget, search_counts, slowest_arms, start_counting};
pub use structured::{Accounts, Page, Placement, RemoteProcedure, CutCache, ProcedureTrial, WordSite, Analysis, MethodSearch, HeatProfile, emit_structured, link, try_link, Callee, Entered, Fitted, Least, Method, Outlined, Paid, Structured, Unify, Unshared};

use beam::{run_with, Chunk, State};
pub use builder::keeps_constants;
use builder::Builder;
use ops::{
    memory_gas, push2, push_bytes, push_const, rom_width, Op, RelocKind, TailSite, ARRAY_SELECT, HASH_PREFIX, closed_call,
    CALL_COPY, CLAMP_BYTES, COPY_WORDS, IMM,
};
#[cfg(test)]
use options::HOT_WORK;
use options::{untried, HOT_LEFT, UNTRIED, WORK};
use stack::{cleared, cleared_toward, settle, settle_search};
use structured::{LayoutError, MemoryMap};

use crate::graph::Parts;
use crate::lower::{window, CostClass, LOp, Lowered, MemDomain};
#[cfg(test)]
use crate::period::Period;
use ruint::aliases::U256;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
