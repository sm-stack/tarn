//! Bytecode for a kernel that branches or loops on an input.
//!
//! An `Ite` becomes a JUMPI: the nodes only one arm needs are computed inside
//! that arm, and the two arms end in the same stack layout, where the code
//! after them continues. Straight pieces between branches are scheduled by the
//! same beam search as a branch-free kernel. The costlier arm is the last
//! code before the place they meet and falls into it, and the other jumps
//! there: where the costlier is the arm not taken, the arm taken is laid
//! out apart, after the rest of the code. An arm that ends in a branch
//! whose value is its own shares the place its own arms meet with the
//! outer branch. A kernel that branches is also laid out with each
//! operation moved to just before its first reader, and with the parts
//! every hash takes stored before the first branch, and the cheapest kept.
//! Then with the choices of one test in one region as one branch, a
//! requirement that is such a choice tested inside the side that has
//! something to test (`grouped`, `Asking`): kept where it is cheaper and
//! no way through is dearer, or where nothing else was laid out.
//!
//! A loop keeps its state on the stack under a counter: the head tests the
//! counter, the body is scheduled from that layout back to it with the next
//! state and one turn fewer, and the code after the loop starts from the state
//! the last turn left. Only literals and calldata words are read from under
//! the state while the loop runs.
//!
//! A requirement becomes a JUMPI over a REVERT with its data, as soon as the
//! word it tests is there and those before it are tested: the code after it
//! runs only where it holds.
//!
//! A loop body may read a table of constants by the turns left. The tables
//! follow the code as data, are copied into memory before the loop, and stay
//! there untouched. Each unit of code, the kernel and each function, keeps
//! its tables in memory of its own, after the words any of them hashes: a
//! function a turn calls then writes none of the caller's.
//!
//! A part of a hash that is a component of a loop's state no turn changes
//! is stored once before the loop, where no store of a turn runs over it
//! (`LoopIds::pre`): the checker's head keeps those bytes.
//!
//! Besides the bytes this writes a plan: the pieces the code falls into, with
//! their step counts and the nodes their instructions compute. The Lean
//! generator follows it to cut the check; nothing in it is trusted.
//!
//! Where the values do not all fit on the stack, a kernel with no branch and
//! no loop keeps the most read of what it computes in memory, after the
//! words it returns: stored once, loaded with a PUSH and an MLOAD at each
//! read. The checkers follow both already.
//!
//! A function of the kernel is laid out once, after the kernel's own code,
//! and called: the arguments on top of the stack, the first topmost, then
//! the return address and the entry are pushed, and a JUMP. Its code starts
//! from that stack, keeps its own copy of p and of its wide constants, and
//! ends with its results in the arguments' place under the return address,
//! which its last JUMP takes. A call is one operation for the scheduler,
//! at the function's modelled gas. What a loop's code does not see, a
//! value read after the loop or a function's return address, is put under
//! the constants before the loop starts: the checker follows the loop
//! with that part of the stack put aside.
//!
//! A function may leave its results in memory and not on the stack: where
//! every call of it is made by code laid out once, the kernel's own or
//! another function's, and its results are each read once, as consecutive
//! parts of one hash from their first byte (`fed_hashes`). It is then
//! given an address under its arguments and stores each result as a whole
//! word at its place past it, the first lowest, at its end. The hash gets
//! memory of its own in the memory of the code that calls, after every
//! function's laid out before; its other parts are stored before the
//! first of those calls, but for one a result's store runs over, which
//! is stored after the last; and the calls fill the rest: what many
//! calls return need not lie on the stack together. The plan's `FN` line
//! then ends in the bounds the function asks of the address and the
//! bytes it may write from it.
//!
//! Not done: an input read on both sides of a branch is loaded before it,
//! even if one side could do without. A guarded loop must fit on its side of the
//! branch or the layout is refused.
//!
//! A loop tests its counter below its body and is entered at the test, one
//! jump a turn. Where each slot of its state lies at the test, and whether a
//! turn counts down first or last, are tried in turn (`Shape`).

use super::*;

pub(super) mod depth;
mod plan;
use plan::{Plan, PlanLine};
mod memory;
pub(super) use memory::MemoryMap;
mod peephole;
use peephole::{stage_calls, cascade_arms};
mod dispatch;
mod moves;
pub(super) use moves::restore_order;
use moves::{dug_out, finish_spills, cycle_order, turned, pinned, early_literals, compact_moves, instructions, revert_gas, stop_alone};
mod stack;
mod sink;
mod guards;
mod loops;
mod branches;
mod turns;
mod meets;
pub(super) use meets::{joined, joins};
mod outline;
pub use outline::{Fitted, Least, Outlined, Paid, Unify, Unshared};
mod unify;
mod passes;
mod region;
pub use region::{Callee, Entered};
mod polarity;
mod direct;
mod exits;
mod procedure;
pub use procedure::{CutCache, ProcedureTrial, WordSite};
mod frames;
use frames::{gather, strip_frames};
mod rom;
use rom::{place_rom, link_rom};
mod narrow;
mod wide;
mod remote;
pub use remote::{Accounts, Page, Placement, Procedure as RemoteProcedure};
mod marked;
use narrow::{narrow, narrowed};
mod variants;
use variants::{emit_arrays, emit_whole};
mod regions;
use regions::{Switch, Ask, Asks, Asking, mask_of, find_switches, late_order, needed_order, parts_ahead, immediate_offsets, reduce_offsets, build_ops, before_exchange, stores_early, sides, shared_pairs, settled, grouped};
mod analysis;
pub(super) mod arm_cache;
pub use analysis::{Analysis, HeatProfile, MethodSearch};
use analysis::Frame;
mod layout;
use layout::{emit_with, emit_laid};
#[cfg(test)]
mod tests;

use super::objective::{Heat, LoopHeat, Objective, REVERT_ALLOWANCE, TURNS};
use crate::words::Places;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub(super) enum LayoutError {
    StackDepth(String),
    /// Synthetic frames and standalone arrays have no source Open.
    ScratchOverlap { requests: BTreeMap<usize, usize>, needed: usize },
    /// A buffer starts at `base`, and what is kept below it needs it at `needed`.
    UnderBuffer { buffer: usize, needed: usize, base: usize },
    JoinDivergence(String),
    BudgetExceeded(String),
    Other(String),
    /// The complete frame before any two-byte addresses are patched.
    Unlinked { code: usize, data: usize },
}

impl From<String> for LayoutError {
    fn from(s: String) -> Self { Self::Other(s) }
}

impl From<&str> for LayoutError {
    fn from(s: &str) -> Self { Self::Other(s.into()) }
}

impl std::fmt::Display for LayoutError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unlinked { code, data } => write!(f, "layout beyond PUSH2 ({code} code bytes, {data} data bytes)"),
            Self::ScratchOverlap { needed, .. } => write!(f, "scratch requires an array base of at least {needed}"),
            Self::UnderBuffer { needed, base, .. } => write!(f, "a buffer starts at {base}, and what is kept below it needs it at {needed}"),
            Self::StackDepth(s) | Self::JoinDivergence(s) | Self::BudgetExceeded(s) | Self::Other(s) => f.write_str(s),
        }
    }
}

impl LayoutError {
    fn scratch(raises: &[Raise], mapped: bool) -> Self {
        let mut requests = BTreeMap::<usize, usize>::new();
        let mut needed = 0;
        for r in raises {
            needed = needed.max(r.base);
            if mapped {
                let base = requests.entry(r.buffer).or_default();
                *base = (*base).max(r.base);
            }
        }
        Self::ScratchOverlap { requests, needed }
    }

    fn requests(&self) -> BTreeMap<usize, usize> {
        match self {
            Self::ScratchOverlap { requests, .. } => requests.clone(),
            Self::UnderBuffer { buffer, needed, .. } => BTreeMap::from([(*buffer, *needed)]),
            _ => BTreeMap::new(),
        }
    }

    fn remap_buffer(self, map: impl Fn(usize) -> Option<usize>) -> Self {
        let old = self.requests();
        if old.is_empty() { return self; }
        let needed = *old.values().max().unwrap();
        let mut requests = BTreeMap::<usize, usize>::new();
        for (id, base) in old {
            if let Some(buffer) = map(id) {
                let entry = requests.entry(buffer).or_default();
                *entry = (*entry).max(base);
            }
        }
        Self::ScratchOverlap { requests, needed }
    }

    /// The body that was being laid out, by its number in the source.
    fn inside(self, body: usize) -> Self {
        let message = crate::site::Site::unit(body + 1).mark(&self);
        match self {
            Self::ScratchOverlap { .. } | Self::UnderBuffer { .. } | Self::Unlinked { .. } => self,
            Self::StackDepth(_) => Self::StackDepth(message),
            Self::JoinDivergence(_) => Self::JoinDivergence(message),
            Self::BudgetExceeded(_) => Self::BudgetExceeded(message),
            Self::Other(_) => Self::Other(message),
        }
    }
}

impl From<LayoutError> for String {
    fn from(e: LayoutError) -> Self { e.to_string() }
}

use super::run_with as schedule_segment;

#[derive(Clone, Copy, Debug)]
struct RelocSite {
    at: usize,
    len: usize,
    kind: RelocKind,
    // Relative branch targets in a split object start at this frame.
    frame: usize,
}

impl RelocSite {
    fn moved(self, by: usize) -> Self { Self { at: self.at + by, ..self } }
}

/// A buffer that has to start higher.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Raise {
    /// Which one it is, in the order of the graph.
    pub buffer: usize,
    /// Where it has to start, and how many words higher that is.
    pub base: usize,
    pub words: usize,
}

#[derive(Clone)]
pub struct Structured {
    /// The ordered entry uses three-byte operands. Appended frames keep their own widths.
    wide_offsets: bool,
    /// Lowered index and stack words, top first, for ordered loop discovery.
    pub head_stacks: Vec<Vec<u32>>,
    heat: Heat,
    /// This frame before the schedules that are tried last. Two copies of a
    /// graph are compared by it.
    pub early: Option<Box<Structured>>,
    relocs: Vec<RelocSite>,
    /// Replay the winning layout without repeating the shape search.
    variant: Variant,
    shapes: Vec<Shape>,
    /// Concatenated frame objects. Branch operands are frame-relative,
    /// calls and table sites unresolved. Never execute this buffer.
    pub objects: bool,
    /// What was chosen between ways of laying it out, for whoever reads the
    /// build's report.
    pub notes: Vec<String>,
    /// Gas with counted bodies priced by Heat. For unknown inputs use
    /// the same window around Options::turns across every lowering.
    pub gas_at: u64,
    pub code: Vec<u8>,
    /// The buffers that have to start higher for this layout (`Options::under`).
    pub under: Vec<Raise>,
    /// Modelled gas of the costlier path.
    pub gas: u64,
    /// Included in gas, but linked after the per-path u32 costs were recorded.
    child_gas: u64,
    pub plan: Plan,
    /// Whether the plan reads a comparison added for a Tx back edge.
    pub foot_tests: bool,
    /// The tables, to place after all the code of the contract.
    pub data: Vec<u8>,
    /// Whether all of `data` has to be there, zeros at its end too.
    exact: bool,
    /// Places in `code` holding a two-byte code offset of a table, and the
    /// table's offset in `data`.
    pub refs: Vec<(usize, usize)>,
    /// Packed literals and the PUSH2 sites referring to each. Deduplicate
    /// once more across the entry points of a contract at link time.
    rom: Vec<(Vec<u8>, Vec<usize>)>,
    /// STOP followed by packed table bytes, empty for inline layouts.
    pub external_rom: Vec<u8>,
    /// Modelled gas of one turn of each loop, its test included; and for each
    /// operation of a turn that may be moved, the first and the last place
    /// it may take.
    pub turns: Vec<u32>,
    pub places: Vec<Vec<(usize, usize)>>,
    /// Modelled gas of each way through the code besides the costlier one:
    /// up to the REVERT of each requirement, and through each side of each
    /// branch to where the two meet.
    pub paths: Vec<u32>,
    /// The arms of an ordered frame's dispatch, from the first test on.
    pub methods: Vec<Method>,
    /// The frame whole: its arms and what no test of the dispatch takes.
    pub whole: Method,
    /// Places in `code` holding a two-byte offset into this code itself: a
    /// jump's target, the address a call returns to. They move with the code.
    pub jumps: Vec<usize>,
    /// The same of one byte, which `narrow` leaves.
    thin: Vec<usize>,
    /// Places holding the entry of a function, and the function's number:
    /// filled in where the function's code is placed.
    pub calls: Vec<(usize, usize)>,
    /// Where the memory it keeps its tables in ends.
    pub memory_end: usize,
    /// Exclusive end of memory used by this project and every local frame.
    caller_end: usize,
    /// Where its tables end in memory, or 0 where it has none.
    pub table_end: usize,
    /// Each loop whose count is an input, the functions' among them: where
    /// in `code` the JUMPI at the end of a turn lies, and a turn's gas.
    pub loops_at: Vec<(usize, u32)>,
    /// Each jump at which a call may leave the costlier path, the
    /// functions' among them, by its place in `code`.
    pub marks: Vec<(usize, Mark)>,
    /// What of `gas` is paid for memory, up to the highest byte touched.
    pub memory: u64,
    /// The same jumps as they lie inside one another (`Step`).
    pub trace: Vec<Step>,
    /// The highest byte of memory the kernel's own code touches at a
    /// literal place, and whether it keeps arrays past that, as long as a
    /// call says: memory then costs what the call makes it.
    pub top: usize,
    pub grows: bool,
    /// Where a loop's layouts were asked about (`emit_laid`'s `scout`):
    /// what a turn costs in each, its test included, or none where the
    /// turn is not laid out so.
    pub scores: Vec<Option<u32>>,
}

/// Whether some operation of `low`, of its bodies or of theirs, is one of
/// `which`.
fn any_op(low: &Lowered, which: &dyn Fn(&LOp) -> bool) -> bool {
    low.ops.iter().any(which) || low.loops.iter().any(|lp| any_op(&lp.body, which))
}

/// An operation on an array's memory (`arrays::flatten`).
fn on_array(op: &LOp) -> bool {
    // A frame has its own recursive test in any_op.
    !matches!(op, LOp::LoopOut(..)) && op.traits().touches(
        MemDomain::ARRAYS | MemDomain::ROM_SCRATCH | MemDomain::PRECOMPILE_SCRATCH)
}

/// The places in `code` of each KECCAK256 whose length and offset are not
/// both pushed just before it: a hash of an array's entries, whose gas
/// grows with the array.
fn array_hashes(code: &[u8]) -> Vec<usize> {
    let (mut at, mut pushed, mut found) = (0, [false; 2], Vec::new());
    while at < code.len() {
        let push = (0x5f..=0x7f).contains(&code[at]);
        if code[at] == 0x20 && pushed != [true; 2] {
            found.push(at);
        }
        pushed = [pushed[1], push];
        at += if (0x60..=0x7f).contains(&code[at]) { code[at] as usize - 0x5e } else { 1 };
    }
    found
}

/// The places in `code` of each CALLDATACOPY: in a code that keeps
/// arrays, the copy of an array's entries from the call's data, whose
/// gas grows with the array. Also counts the copy in each calldata hash.
fn array_copies(code: &[u8]) -> Vec<usize> {
    let (mut at, mut found) = (0, Vec::new());
    while at < code.len() {
        if matches!(code[at], 0x37 | 0x5e) || (at >= 3 && code[at-3..=at] == [0x5f, 0x19, 0x82, 0x39]) {
            found.push(at);
        }
        at += if (0x60..=0x7f).contains(&code[at]) { code[at] as usize - 0x5e } else { 1 };
    }
    found
}

/// A jump where a call may leave the costlier path, with those laid out
/// inside it: what `Mark` says, nested as the code is, so that two layouts
/// of one kernel can be compared way by way (`no_way_dearer`).
#[derive(Clone)]
pub enum Step {
    /// A branch on a test, an operation of the kernel: what a call saves
    /// by the side taken and by the other (`Mark::Side`), and each side.
    Fork { test: u32, less: (u32, u32), taken: Vec<Step>, other: Vec<Step> },
    /// The test of a requirement, by its place among the kernel's, with
    /// the two figures of `Mark::Revert`.
    Revert { asked: usize, upto: u32, tail: u32 },
    /// A jump by a table, which is not compared.
    Ways,
}

/// Add `by` to the gas up to each requirement of `steps`.
fn raise(steps: &mut [Step], by: u32) {
    for step in steps {
        match step {
            Step::Revert { upto, .. } => *upto += by,
            Step::Fork { taken, other, .. } => {
                raise(taken, by);
                raise(other, by);
            }
            Step::Ways => {}
        }
    }
}

/// An arm of the dispatch of an ordered frame, or all of it: its bytes,
/// what each of its ways through costs from the start of the frame to where
/// it returns, reverts or ends its first turn, which of those ways revert,
/// and what each way through a turn costs from the head of its loop. A
/// turn's own cost is apart, since what is saved ahead of a loop is saved
/// once and what a turn takes more is paid by every turn. Every layout of
/// one frame has them in one order.
#[derive(Clone, Default, Debug)]
pub struct Method {
    pub size: usize,
    pub returns: Vec<u32>,
    pub reverts: Vec<usize>,
    pub turns: Vec<u32>,
    /// Expected executions of each turn, including enclosing loops.
    pub visits: Vec<u64>,
    /// What the dispatch compares the selector to. None for a fallback.
    pub selector: Option<u32>,
    /// Where its code starts: a label until the layout is finished, and
    /// None once code is shared.
    pub entry: Option<usize>,
    /// Its first way and its first turn among those of the whole.
    pub from: (usize, usize),
    /// What a way of it that returns costs more than in the layout that gas
    /// alone chose, at most.
    pub paid: u32,
}

impl Method {
    /// The costs of the ways that return. A price is of these alone: calls
    /// are made to succeed, and `nowhere_dearer` bounds the others.
    pub fn succeeding(&self) -> impl Iterator<Item = u32> + '_ {
        self.returns.iter().enumerate().filter(|(k, _)| !self.reverts.contains(k)).map(|(_, &g)| g)
    }

    /// How many of the calls expected take one of its ways that return, and
    /// the gas of all of them.
    pub fn expected(&self, objective: &Objective) -> (u64, u128) {
        let weight = objective.weight(self.selector);
        let turns = if objective.price_turns { self.turn_cost() } else { 0 };
        let gas = self.succeeding().map(u128::from).sum::<u128>().saturating_add(turns);
        (weight * self.succeeding().count() as u64, u128::from(weight).saturating_mul(gas))
    }

    fn frequency(&self, i: usize) -> u64 {
        self.visits.get(i).copied().unwrap_or(TURNS)
    }

    fn turn_cost(&self) -> u128 {
        self.turns.iter().enumerate().map(|(i, &gas)| u128::from(gas) * u128::from(self.frequency(i))).sum()
    }

    /// The ways and turns of the same frame laid out again, each with what
    /// it costs in `old` and whether it reverts. None if they are not the
    /// same ones.
    fn beside<'a>(&'a self, old: &'a Self) -> Option<impl Iterator<Item = (u32, u32, bool)> + 'a> {
        (self.returns.len() == old.returns.len() && self.reverts == old.reverts && self.turns.len() == old.turns.len()).then(|| {
            let ways = self.returns.iter().zip(&old.returns).enumerate().map(|(k, (&new, &old))| (new, old, self.reverts.contains(&k)));
            ways.chain(self.turns.iter().zip(&old.turns).map(|(&new, &old)| (new, old, false)))
        })
    }

    /// No way that returns and no turn costs more than in `old`, and one
    /// that reverts not more than `no_way_dearer` lets it.
    pub fn nowhere_dearer(&self, old: &Self) -> bool {
        self.beside(old).is_some_and(|mut each| each.all(|(new, old, reverts)| new <= old + if reverts { REVERT_ALLOWANCE } else { 0 }))
    }

    /// What a way that returns and what a turn costs more than in `old`, at
    /// most. None if the ways are not the same ones.
    pub fn dearer(&self, old: &Self) -> Option<(u32, u32)> {
        let each: Vec<_> = self.beside(old)?.collect();
        let (ways, turns) = each.split_at(self.returns.len());
        let most = |of: &[(u32, u32, bool)]| of.iter().filter(|way| !way.2).map(|way| way.0.saturating_sub(way.1)).max().unwrap_or(0);
        Some((most(ways), most(turns)))
    }

    /// Whether each way and turn costs what `objective` allows, where `kept`
    /// is the layout before this one and `first` the one gas alone chose.
    pub fn allowed(&self, kept: &Self, first: &Self, objective: &Objective) -> bool {
        let (Some(kept), Some(first)) = (self.beside(kept), self.beside(first)) else { return false };
        kept.zip(first).all(|((new, kept, reverts), (_, first, _))| objective.allows(new, kept, first, reverts))
    }
}

/// A walk through a trace (`ways`): where it stands, and what is left of
/// the steps it may take.
struct Walk<'a> {
    /// The lists of steps still to go through, the last of them first.
    rest: Vec<&'a [Step]>,
    /// How each test met went, but for the tests counted apart.
    known: Vec<(u32, bool)>,
    /// Each requirement passed: which, what failing it costs by the tests
    /// of `known`, and how many branches of `apart` lie before it.
    reverts: Vec<(usize, i64, usize)>,
    /// Each branch met on a test counted apart: the test, and what a call
    /// saves where it is taken and where it is not.
    apart: Vec<(u32, (u32, u32))>,
    /// The tests counted apart (`alone`).
    alone: &'a HashSet<u32>,
    left: usize,
}

/// Every way through `steps` and then through the lists of `walk.rest`
/// that agrees with `walk.known`, how each test already met went: `found`
/// is given the walk as it stands at the way's end, and what the way saves
/// on the costlier path. A test not met before is taken both ways, but one
/// counted apart, whose branches are noted and passed by. False where a
/// jump by a table is met or `left` runs out.
fn ways<'a>(steps: &'a [Step], walk: &mut Walk<'a>, less: i64, found: &mut dyn FnMut(&Walk, i64)) -> bool {
    if walk.left == 0 {
        return false;
    }
    walk.left -= 1;
    let Some((step, more)) = steps.split_first() else {
        let Some(next) = walk.rest.pop() else {
            found(walk, less);
            return true;
        };
        let whole = ways(next, walk, less, found);
        walk.rest.push(next);
        return whole;
    };
    match step {
        Step::Ways => false,
        Step::Revert { asked, upto, tail } => {
            walk.reverts.push((*asked, *upto as i64 + *tail as i64 - less, walk.apart.len()));
            let whole = ways(more, walk, less, found);
            walk.reverts.pop();
            whole
        }
        Step::Fork { test, less: by, .. } if walk.alone.contains(test) => {
            walk.apart.push((*test, *by));
            let whole = ways(more, walk, less, found);
            walk.apart.pop();
            whole
        }
        Step::Fork { test, less: by, taken, other } => {
            let fixed = walk.known.iter().find(|(seen, _)| seen == test).map(|&(_, went)| went);
            let mut whole = true;
            for went in [true, false] {
                if fixed.is_some_and(|fixed| fixed != went) {
                    continue;
                }
                if fixed.is_none() {
                    walk.known.push((*test, went));
                }
                walk.rest.push(more);
                let (side, by) = if went { (taken, by.0) } else { (other, by.1) };
                whole &= ways(side, walk, less + by as i64, found);
                walk.rest.pop();
                if fixed.is_none() {
                    walk.known.pop();
                }
            }
            whole
        }
    }
}

/// For each test of `steps`, whether every branch on it holds no step
/// inside either side.
fn bare(steps: &[Step], tests: &mut HashMap<u32, bool>) {
    for step in steps {
        if let Step::Fork { test, taken, other, .. } = step {
            *tests.entry(*test).or_insert(true) &= taken.is_empty() && other.is_empty();
            bare(taken, tests);
            bare(other, tests);
        }
    }
}

/// The least, over how the tests counted apart may go, of what `new` saves
/// by its branches on them less what `old` saves by its own: a test goes
/// one way in both, and the sum's least is the sum of each test's.
fn slack(new: &[(u32, (u32, u32))], old: &[(u32, (u32, u32))]) -> i64 {
    if new.is_empty() && old.is_empty() {
        return 0;
    }
    let mut more: HashMap<u32, (i64, i64)> = HashMap::new();
    for (sign, branches) in [(1, new), (-1, old)] {
        for &(test, (taken, other)) in branches {
            let at = more.entry(test).or_default();
            *at = (at.0 + sign * taken as i64, at.1 + sign * other as i64);
        }
    }
    more.values().map(|&(taken, other)| taken.min(other)).sum()
}

/// Compare returning paths with matching tests, and each loop turn.
/// A smaller or cheaper layout can spend up to 16 extra gas on failure
/// (one short comparison and a landing pad). Fail closed on incomplete walks.
///
/// A test whose every branch, in both, holds no step inside it is not
/// walked both ways (`alone`): which of its branches a call meets is then
/// settled by the other tests, so for each pair of ways through those the
/// least of the difference over such tests is a sum, one term a test
/// (`slack`). The answer is the walk's (`docs/design/layout.md`).
fn no_way_dearer(new: &Structured, old: &Structured) -> bool {
    if new.turns.len() != old.turns.len() || new.turns.iter().zip(&old.turns).any(|(new, old)| new > old) {
        return false;
    }
    let mut tests = HashMap::new();
    bare(&new.trace, &mut tests);
    bare(&old.trace, &mut tests);
    let alone: HashSet<u32> = tests.into_iter().filter(|&(_, bare)| bare).map(|(test, _)| test).collect();
    let allowance = if new.gas < old.gas || new.code.len() < old.code.len() { REVERT_ALLOWANCE as i64 } else { 0 };
    none_dearer((new.gas as i64, &new.trace), (old.gas as i64, &old.trace), &alone, allowance)
}

/// `no_way_dearer` of two traces, each with the gas of its costlier path,
/// the tests of `alone` counted apart: with those `bare` finds, or with
/// none of them, the answer is the same where both walks end.
fn none_dearer(new: (i64, &[Step]), old: (i64, &[Step]), alone: &HashSet<u32>, allowance: i64) -> bool {
    let (mut left_old, mut fine) = (1usize << 24, true);
    let mut walk = Walk { rest: Vec::new(), known: Vec::new(), reverts: Vec::new(), apart: Vec::new(), alone, left: 1 << 20 };
    let whole = ways(new.1, &mut walk, 0, &mut |way, less| {
        let mut met = false;
        let mut walk = Walk { rest: Vec::new(), known: way.known.clone(), reverts: Vec::new(), apart: Vec::new(), alone, left: left_old };
        let whole = ways(old.1, &mut walk, 0, &mut |was, less_old| {
            met = true;
            fine &= (new.0 - less) - (old.0 - less_old) <= slack(&way.apart, &was.apart);
            for &(asked, cost, before) in &way.reverts {
                for &(_, cost_old, before_old) in was.reverts.iter().filter(|(old, ..)| *old == asked) {
                    fine &= cost - cost_old <= allowance + slack(&way.apart[..before], &was.apart[..before_old]);
                }
            }
        });
        left_old = walk.left;
        fine &= whole && met;
    });
    whole && fine
}

/// What the model says of a jump where a call may go another way than the
/// costlier path does. A place is an offset in the code.
#[derive(Clone)]
pub enum Mark {
    /// The JUMPI of a branch: what a call that takes it costs less than
    /// the costlier path, and one that does not.
    Side(u32, u32),
    /// A JUMP by a table: each place it leads to, with what a call that
    /// goes there costs less. A label until the code is whole.
    Ways(Vec<(usize, u32)>),
    /// The JUMPI of a requirement: the gas of the costlier path up to it
    /// and with it where it is not taken, and of the revert that follows.
    /// Of a requirement in a turn of a loop the first is the path's with
    /// the turns before this one and a whole turn taken off, as a run
    /// counts them (`lay_loop`): it may be below zero.
    Revert(i64, u32),
    /// Failure takes the jump to a shared revert, whose gas is the second.
    Fail(i64, u32),
}

impl Mark {
    /// The same in code that starts `by` bytes further on.
    fn moved(&self, by: usize) -> Mark {
        match self {
            Mark::Ways(ways) => Mark::Ways(ways.iter().map(|&(place, less)| (place + by, less)).collect()),
            other => other.clone(),
        }
    }
}

impl Structured {
    /// The frame that says which of two copies is better: a way that the last
    /// schedules make cheaper in one is no reason to refuse the other.
    pub fn early(&self) -> &Self {
        self.early.as_deref().unwrap_or(self)
    }

    /// Each turn includes its nested loops once. Charge the extra trips
    /// at the frequency of the containing loops. BODY records are in
    /// postorder, as are turn costs. Shared copy routines have no BODY.
    pub fn hot_cost(&self, opt: &Options) -> (bool, u128, usize) {
        let bytes = self.linked().len();
        let mut gas = u128::from(if self.whole.turns.is_empty() { self.gas } else { self.typical(&Objective::gas(opt)) });
        let mut stack = Vec::new();
        let mut visits = 1u128;
        let mut turns = self.loops_at.iter();
        for line in self.plan.lines() {
            if let PlanLine::Numbered { head: "LOOP", id, .. } = line {
                let trips = self.heat.counted.get(id).copied().unwrap_or(opt.turns);
                stack.push((visits, trips));
                visits = visits.saturating_mul(trips.into());
            } else if matches!(line, PlanLine::Body(_)) {
                let Some((outer, trips)) = stack.pop() else { continue };
                visits = outer;
                if let Some(&(_, cost)) = turns.next() {
                    let one = outer.saturating_mul(cost.into());
                    gas = if trips == 0 { gas.saturating_sub(one) }
                        else { gas.saturating_add(one.saturating_mul((trips - 1).into())) };
                }
            }
        }
        let total = if opt.objects { gas } else { gas.saturating_mul(u128::from(opt.runs)).saturating_add(u128::from(opt.byte_gas) * bytes as u128) };
        (bytes > crate::pack::CODE_LIMIT, total, bytes)
    }

    /// Keep the gas check when a smaller countdown competes against a
    /// different lowering. A local win can otherwise change the chosen
    /// copy solely on byte price, even when that copy costs more to run.
    pub fn hoisted(&self) -> bool {
        self.variant.hoist
    }

    pub fn prefer(&self, old: &Self, opt: &Options) -> bool {
        if self.hoisted() && !self.improves(old) { return false; }
        if opt.hot { self.hot_cost(opt) < old.hot_cost(opt) } else { self.improves(old) }
    }

    /// Reusing slots can give a slow layout the lowest peak. For fixed
    /// frames compare expansion gas as well as instruction costs. Require
    /// every returning path to pay for any increase in the peak. Dynamic
    /// buffers and unlinked frames still need the original space bound.
    fn fits_memory(&self, old: &Self) -> bool {
        if self.memory_end <= old.memory_end && self.top <= old.top { return true; }
        let extra = self.memory.saturating_sub(old.memory);
        !self.grows && !old.grows && !self.objects && !old.objects
            && self.memory > 0 && self.memory_end <= self.top
            && self.code.len() < old.code.len() && self.gas < old.gas
            && self.whole.succeeding().next().is_some()
            && self.whole.nowhere_dearer(&old.whole)
            && self.whole.succeeding().zip(old.whole.succeeding())
                .all(|(a, b)| u64::from(a).saturating_add(extra) <= u64::from(b))
    }

    /// Require a strict improvement without increasing code,
    /// returning path or turn costs. See no_way_dearer for failures.
    pub fn improves(&self, old: &Self) -> bool {
        self.code.len() <= old.code.len() && self.fits_memory(old)
            && self.gas_at <= old.gas_at && self.gas <= old.gas
            && self.loops_at.len() == old.loops_at.len()
            && self.loops_at.iter().zip(&old.loops_at).all(|(a, b)| a.1 <= b.1)
            && (self.gas < old.gas || self.code.len() < old.code.len() || self.turns != old.turns)
            && no_way_dearer(self, old)
    }

    /// Bind each latch to its loop after layout, and again after measurement.
    fn price_turns(&mut self) {
        let visits: Vec<_> = self.heat.latches.iter().map(|head| self.heat.visits(*head)).collect();
        for m in &mut self.methods {
            m.visits = visits.iter().skip(m.from.1).take(m.turns.len()).copied().collect();
        }
        self.whole.visits = visits;
    }

    /// Price turns that remain in the caller on the same basis as the
    /// turns charged at local calls. A call inside a turn is part of that
    /// turn's cost, so it inherits the caller's frequency exactly once.
    pub fn deployment_gas(&self) -> u64 {
        self.gas.saturating_add(u64::try_from(self.whole.turn_cost()).unwrap_or(u64::MAX))
    }

    /// The weighted mean returning way and the weighted mean repeated work.
    pub fn typical(&self, objective: &Objective) -> u64 {
        if self.whole.turns.is_empty() && objective.weights.is_empty() { return self.gas; }
        let [(ways, gas), (turns, repeated)] = self.weighted(objective.weights);
        let mean = (gas / u128::from(ways.max(1))).saturating_add(repeated / u128::from(turns.max(1)));
        u64::try_from(mean).unwrap_or(u64::MAX)
    }

    /// Sum the weights and gas separately. The divisor counts calls, never
    /// iterations, so a longer loop cannot dilute its own price.
    fn weighted(&self, weights: &[(u32, u32)]) -> [(u64, u128); 2] {
        let mut ways = vec![1u64; self.whole.returns.len()];
        let mut turns = vec![1u64; self.whole.turns.len()];
        for m in &self.methods {
            let weight = Heat::weight(weights, m.selector);
            ways.iter_mut().skip(m.from.0).take(m.returns.len()).for_each(|w| *w = weight);
            turns.iter_mut().skip(m.from.1).take(m.turns.len()).for_each(|w| *w = weight);
        }
        let mut returning = (0, 0u128);
        for (i, (&gas, weight)) in self.whole.returns.iter().zip(ways).enumerate() {
            if self.whole.reverts.contains(&i) { continue; }
            returning.0 += weight;
            returning.1 += u128::from(gas) * u128::from(weight);
        }
        // Top-level remote calls run once on every returning path. Add
        // their work before averaging, independently of caller loop visits.
        let children = u128::from(self.child_gas) * u128::from(returning.0.max(1));
        returning.1 = returning.1.saturating_add(children);
        let mut repeated = (0, 0u128);
        for (i, (&gas, weight)) in self.whole.turns.iter().zip(turns).enumerate() {
            repeated.0 += weight;
            let price = u128::from(gas) * u128::from(weight) * u128::from(self.whole.frequency(i));
            repeated.1 = repeated.1.saturating_add(price);
        }
        [returning, repeated]
    }

    pub fn total(&self, objective: &Objective) -> u128 {
        let [(calls, gas), (_, repeated)] = self.weighted(objective.weights);
        let bytes = if objective.shared { self.outlined(objective) } else { self.linked().len() };
        objective.total(bytes, calls.max(1), if objective.price_turns { gas.saturating_add(repeated) } else { gas })
    }

    /// Whether a turn of an ordered frame costs more than in `old`, or may:
    /// layouts with other turns are not the same frame's.
    pub fn turns_dearer(&self, old: &Self) -> bool {
        self.whole.turns.len() != old.whole.turns.len()
            || self.whole.turns.iter().zip(&old.whole.turns).any(|(new, old)| new > old)
    }

    /// Whether the expected turns cost less together than in `old`.
    /// It decides between layouts that are each dearer in some turn.
    pub fn turns_less_together(&self, old: &Self) -> bool {
        let sum = |built: &Self| built.weighted(built.heat.weights)[1].1;
        self.whole.turns.len() == old.whole.turns.len() && sum(self) < sum(old)
    }

    /// Whether an ordered frame is better than `old` by `objective`. Its ways
    /// are compared one by one: none that returns and no turn of a loop may
    /// cost more than the objective allows, whatever the bytes are worth.
    /// The whole must be cheaper over the calls expected of each way that
    /// returns, by its gas or by its bytes alone. A search keeps one layout
    /// after another: `first` is the frame as gas alone chose it, and what is
    /// allowed is spent once from there, not again by each layout kept.
    pub fn improves_ways(&self, old: &Self, first: &Method, objective: &Objective) -> bool {
        (objective.shared || self.whole.succeeding().next().is_some())
            && self.fits_memory(old)
            && self.methods.len() == old.methods.len()
            && self.whole.allowed(&old.whole, first, objective)
            && self.total(objective) < old.total(objective)
    }

    /// Whether this layout, in the graph's order, is kept beside `new`, the one
    /// by first use: where no way through it is dearer. For size it is too
    /// where it has fewer bytes once code is shared and its calls together
    /// cost no more. One dearer way then does not make a larger code win that
    /// is dearer on the others.
    pub fn stays(&self, new: &Self, opt: &Options) -> bool {
        let (kept, new) = (self.early(), new.early());
        let size = Objective::size(opt);
        let objective = if opt.small { size } else { Objective { max_regress: 0, ..Objective::gas(opt) } };
        let calls = Objective { price_turns: true, shared: false, ..size.at(0) };
        kept.improves_ways(new, &new.whole, &objective)
            || opt.small && opt.fit == 0 && kept.total(&calls) <= new.total(&calls) && kept.total(&size) < new.total(&size)
    }

    /// With one unconditional, fixed-count loop compare the actual
    /// number of turns. In particular a pre-store need not pay off at
    /// zero turns, and an unrolled program has no back edge at all.
    pub fn improves_fixed(&self, old: &Self, count: u32) -> bool {
        let exact = |s: &Self| s.gas + u64::from(count - 1) *
            u64::from(s.loops_at.first().map_or(0, |&(_, gas)| gas));
        count >= 2 && old.loops_at.len() == 1 && self.loops_at.len() <= 1
            && self.trace.is_empty() && old.trace.is_empty()
            && self.top <= old.top && self.memory_end <= old.memory_end
            && self.linked().len() <= old.linked().len() && exact(self) <= exact(old)
            && (exact(self) < exact(old) || self.linked().len() < old.linked().len())
    }

    /// What the model says the code costs, for a check against a run:
    /// the costlier path with one turn of each loop and what of it is
    /// memory's, a turn of each loop with the place of the JUMPI that
    /// ends it, and each jump where a call may leave that path (`Mark`).
    pub fn model(&self) -> String {
        let turns: String = self.loops_at.iter().map(|(at, gas)| format!("turn {at} {gas}\n")).collect();
        let marks: String = self
            .marks
            .iter()
            .map(|(at, mark)| match mark {
                Mark::Side(taken, other) => format!("side {at} {taken} {other}\n"),
                Mark::Ways(ways) => format!("ways {at}{}\n", ways.iter().map(|(place, less)| format!(" {place}:{less}")).collect::<String>()),
                Mark::Fail(upto, tail) => format!("fail {at} {upto} {tail}\n"),
                Mark::Revert(upto, tail) => format!("revert {at} {upto} {tail}\n"),
            })
            .collect();
        // Arrays: memory is the call's to pay for, and so are the words
        // of a hash of an array and of a copy into one, at the places
        // named.
        let arrays: String = match self.grows {
            true => std::iter::once("grows\n".to_string())
                .chain(array_hashes(&self.code).into_iter().map(|at| format!("hash {at}\n")))
                .chain(array_copies(&self.code).into_iter().map(|at| format!("copy {at}\n")))
                .collect(),
            false => String::new(),
        };
        let mut model = format!("gas {}\nmemory {}\n{arrays}{turns}{marks}", self.gas, self.memory);
        if !self.grows && !self.calls.is_empty() && self.caller_end != 0 {
            model.push_str(&format!("caller_end {}\n", self.caller_end));
        }
        model
    }
}

/// A function of a kernel, laid out once: how many arguments it takes and
/// results it leaves, and its code, as if it started at offset 0.
pub struct Function {
    args: usize,
    results: usize,
    built: Structured,
    /// Where it writes its results at an address it is given, and leaves
    /// none on the stack: the length of the part of a hash each is.
    into: Vec<u8>,
    /// The stretches of memory at literal offsets it may write.
    writes: Vec<(usize, usize)>,
}

/// The work up to which a loop's layouts are all tried together: the
/// layouts times what one build of the kernel takes (`WORK`).
const ALL_LAYOUTS: u64 = 40_000_000;

/// And the work up to which they are tried one at a time: every order,
/// then each operation that may be moved at each of its places.
const ONE_BY_ONE: u64 = 50_000_000;

/// The address a function is given to write at is below this: with the
/// bytes it writes from there, far from the end of memory.
const ADDRESS_BELOW: u64 = 1 << 32;

impl Structured {
    /// The code with its tables right after it, when it starts at offset 0
    /// and nothing follows.
    pub fn linked(&self) -> Vec<u8> {
        if self.objects {
            return [&self.code[..], &self.data[..]].concat();
        }
        link(self.code.clone(), &[(0, self)])
    }
}

/// How `try_link` refuses a code that is too long for its tables. A shorter
/// layout may do. What else it refuses is a bug of the layout.
const TOO_LONG: &str = "table offset exceeds PUSH2";

/// `code` with the tables of each part after it; a part is the offset its
/// code starts at, and what was emitted there. The zeros the code ends in are
/// left out: a CODECOPY past the end reads zeros. Not so where more follows the
/// code (`Structured::exact`).
pub fn try_link(mut code: Vec<u8>, parts: &[(usize, &Structured)]) -> Result<Vec<u8>, String> {
    let mut data: Vec<u8> = Vec::new();
    let mut patch = |start: usize, at: usize, offset: usize, wide: bool| -> Result<(), String> {
        let at = start.checked_add(at).ok_or("relocation site overflow")?;
        if wide {
            let target = code.len().saturating_add(offset);
            if target >= 1 << 24 { return Err("table offset exceeds PUSH3".into()); }
            code.get_mut(at..at+3).ok_or("invalid data relocation")?.copy_from_slice(&(target as u32).to_be_bytes()[1..]);
            return Ok(());
        }
        let target = u16::try_from(code.len().saturating_add(offset)).map_err(|_| TOO_LONG)?;
        code.get_mut(at..at.saturating_add(2)).ok_or("invalid data relocation")?.copy_from_slice(&target.to_be_bytes());
        Ok(())
    };
    for &(start, part) in parts {
        for &(at, offset) in &part.refs {
            let wide = part.wide_offsets && wide::operand(&part.code, at).ok_or("invalid table operand")?.len() == 3;
            patch(start, at, data.len().saturating_add(offset), wide)?;
        }
        data.extend(&part.data);
    }
    let mut packed = HashMap::new();
    for &(start, part) in parts {
        for (bytes, sites) in &part.rom {
            if sites.is_empty() { continue; }
            let offset = packed.entry(bytes).or_insert_with(|| {
                let offset = data.len();
                data.extend(bytes);
                offset
            });
            for &at in sites { patch(start, at, *offset, false)?; }
        }
    }
    if !parts.iter().any(|(_, part)| part.exact) {
        while data.last() == Some(&0) { data.pop(); }
    }
    code.extend(data);
    Ok(code)
}

/// Whether the tables of a layout can be reached. A place to fill in that is not
/// in the code ends the process: another layout would hide the bug.
fn reachable(built: &Structured) -> Result<(), String> {
    match try_link(built.code.clone(), &[(0, built)]) {
        Err(why) if why == TOO_LONG => Err(why),
        linked => { crate::verify_ir::hold("link", linked.map(drop)); Ok(()) }
    }
}

/// Compatibility boundary for the CLI dispatcher, which writes the bytes
/// immediately. Never write a partial artifact when combining valid parts
/// would overflow a shared data offset.
pub fn link(code: Vec<u8>, parts: &[(usize, &Structured)]) -> Vec<u8> {
    try_link(code, parts).unwrap_or_else(|why| {
        eprintln!("tarn: linking failed: {why}");
        std::process::exit(1)
    })
}

/// A loop's values in the one numbering the scheduler uses.
#[derive(Clone)]
struct LoopIds {
    /// The body's operations, then the decrement, then each next value taking
    /// the name it has at the head.
    ops: Vec<Op>,
    /// The state at the head, the state the body leaves, and after the loop.
    state: Vec<u32>,
    out: Vec<u32>,
    after: Vec<u32>,
    /// The counter at the head, after the decrement, and after the loop.
    ctr: u32,
    ctr2: u32,
    spent: u32,
    /// The count where it is a calldata word loaded as the loop starts.
    loaded: u32,
    /// The operations of `ops` that only make what the next turn starts
    /// from, each from the state or from what is computed before `.1` of the
    /// others: the decrement first, then any next value that one instruction
    /// makes and nothing else in the turn reads. When in the turn each runs
    /// is the layout's to choose.
    moved: Vec<(usize, usize)>,
    /// Words stored once before the loop, each at its offset: the parts of
    /// a hash in the body that no turn changes and no store of a turn runs
    /// over. A turn then finds them in memory.
    pre: Vec<(u32, usize)>,
    /// Literal scratch words checked at both edges by GenArr.
    literals: Vec<(usize, U256)>,
}

impl LoopIds {
    /// The operations that stay where they are written, in their order.
    fn fixed(&self) -> Vec<usize> {
        (0..self.ops.len()).filter(|i| !self.moved.iter().any(|(m, _)| m == i)).collect()
    }

    /// For each operation that may be moved, the fewest and the most of the
    /// others that may run before it: those that make what it reads, and all
    /// but the ones that give the next state its names.
    fn ranges(&self) -> Vec<(usize, usize)> {
        let fixed = self.fixed();
        let before = |at: usize| fixed.iter().filter(|&&f| f < at).count();
        let last = self.moved.first().map_or(0, |&(dec, _)| before(dec));
        self.moved.iter().map(|&(_, after)| (before(after), last)).collect()
    }

    /// The operations of a turn in `shape`, without those that only name
    /// a next value, and those names. A next value that lies on the stack
    /// takes its name where it lies: no instruction, and nothing brought
    /// to the top for it. One that two components start from, or that is
    /// a number, is copied or pushed.
    fn turn_ops(&self, shape: &Shape) -> (Vec<Op>, HashMap<u32, u32>) {
        let mut named: HashMap<u32, u32> = HashMap::new();
        let mut ops = self.arranged(shape);
        ops.retain(|op| match (op.result, &op.req[..]) {
            (Some(to), &[from]) if op.tail.is_empty() && self.out.contains(&to) && from & IMM == 0 && !named.contains_key(&from) => {
                named.insert(from, to);
                false
            }
            _ => true,
        });
        (ops, named)
    }

    /// The operations in the order `shape` runs them.
    fn arranged(&self, shape: &Shape) -> Vec<Op> {
        let fixed = self.fixed();
        let ranges = self.ranges();
        let place = |k: usize| match shape.at.get(k) {
            Some(&at) if at != usize::MAX => at.clamp(ranges[k].0, ranges[k].1),
            _ => fixed.iter().filter(|&&f| f < self.moved[k].0).count(),
        };
        let mut ops = Vec::new();
        for at in 0..=fixed.len() {
            ops.extend((0..self.moved.len()).filter(|&k| place(k) == at).map(|k| self.ops[self.moved[k].0].clone()));
            ops.extend(fixed.get(at).map(|&f| self.ops[f].clone()));
        }
        ops
    }
}

/// How a loop is laid out: which slot of its state each stack position at
/// the test holds, from the bottom, where slot `size` is the counter; and
/// for each operation that may be moved (`LoopIds::moved`), how many of the
/// turn's other operations run before it: where it was written, if `at`
/// has no number for it or `usize::MAX`.
#[derive(Clone, PartialEq)]
pub struct Shape {
    order: Vec<usize>,
    at: Vec<usize>,
}

impl Shape {
    /// The state with its first component on top, under the counter; the
    /// count taken last.
    fn plain(size: usize) -> Shape {
        Shape { order: (0..size).rev().chain([size]).collect(), at: vec![] }
    }

    /// With no counter, vary the top three slots. One swap saved at
    /// the end of a turn pays for one at entry on the first turn.
    fn guarded(size: usize) -> Vec<Shape> {
        let mut orders = Vec::new();
        let mut order: Vec<_> = (0..size).rev().collect();
        permutations(&mut order, size.saturating_sub(3), &mut orders);
        orders.into_iter().map(|order| Shape { order, at: vec![] }).collect()
    }

    /// Every order of a small state, and of a larger one the counter at each
    /// depth over the state in either direction; each with the count taken
    /// first or last.
    fn all(size: usize) -> Vec<Shape> {
        let mut orders: Vec<Vec<usize>> = Vec::new();
        if size <= 3 {
            let mut order: Vec<usize> = (0..=size).collect();
            permutations(&mut order, 0, &mut orders);
        } else {
            for at in 0..=size {
                for reversed in [false, true] {
                    let mut order: Vec<usize> = if reversed { (0..size).rev().collect() } else { (0..size).collect() };
                    order.insert(at, size);
                    orders.push(order);
                }
            }
        }
        orders.into_iter().flat_map(|order| [vec![], vec![0]].map(|at| Shape { order: order.clone(), at })).collect()
    }
}

fn permutations(order: &mut Vec<usize>, from: usize, into: &mut Vec<Vec<usize>>) {
    if from == order.len() {
        into.push(order.clone());
        return;
    }
    for i in from..order.len() {
        order.swap(from, i);
        permutations(order, from + 1, into);
        order.swap(from, i);
    }
}

/// All path-local facts travel with the stack. A fork clones this once
/// per extra arm. Emitted code and scratch high-water marks stay global.
#[derive(Clone, Default, PartialEq, Eq)]
struct LiveState {
    stack: Vec<u32>,
    /// Suffix restored by the final stretch ending in Next.
    restored: u16,
    cost: u32,
    mem: Vec<(u32, u16)>, // transient slots relative to kept_from
    parked: HashMap<u32, usize>, // absolute addresses, possibly aliased by loop outputs
    known: HashMap<u32, bool>, // tests settled by early exits
    path: Vec<(u32, bool)>, // enclosing branch decisions
}

impl LiveState {
    #[inline]
    fn debug_assert_invariants(&self) {
        // DUP can leave multiple copies on the stack. A transient spill,
        // however, must identify one value and one slot unambiguously.
        debug_assert!(self.mem.iter().enumerate().all(|(i, &(v, slot))|
            self.mem[..i].iter().all(|&(w, other)| v != w && slot != other)));
        debug_assert!(self.path.iter().all(|(v, side)|
            self.known.get(v).is_none_or(|known| known == side)));
    }
}

struct Emitter<'a> {
    arm_cache: Option<(&'a arm_cache::Cache, &'a Options)>,
    caches: HashMap<usize, rom::Cache>,
    heat: Heat,
    low: &'a Lowered,
    opt: &'a Options,
    /// For a turn laid out as a code of its own: the functions, the places
    /// of each body's nodes, where this code's memory starts, and each
    /// such loop's body with the outputs a turn leaves where it goes on
    /// and its tables' places.
    functions: &'a BTreeMap<usize, Function>,
    inner: &'a [Places],
    memory: usize,
    nested: Vec<Option<(Lowered, Vec<usize>)>>,
    /// p lies under what this code leaves: a turn's.
    keeps_p: bool,
    /// The number of each body in the kernel of words.
    numbers: &'a [usize],
    /// Each call the operations make: the function's number, and its
    /// results, the first on top.
    sites: Vec<(usize, Vec<u32>)>,
    /// See `Structured::jumps` and `Structured::calls`.
    rets: Vec<usize>,
    calls: Vec<(usize, usize)>,
    /// A bounded local layout prices literals by the expected executions
    /// of the turn. Other loops optimize execution gas alone.
    body_opt: Options,
    orient_turns: bool,
    in_body: bool,
    /// This emitter generates a complete turn, including its exits.
    turn: bool,
    focused: bool,
    /// Whether the kernel keeps arrays (`dropping_first`).
    arrays: bool,
    compact: bool,
    ordered: bool,
    direct_returns: bool,
    /// The return address is invariant across every turn in a procedure.
    return_slot: Option<u32>,
    /// The operation laid out last, and where a word can wait at each one while
    /// a buffer is open (`Builder::asides`).
    here: usize,
    asides: HashMap<usize, std::rc::Rc<[usize]>>,
    /// The operation before a buffer that a loop writes first, with the head of
    /// the loop (`Builder::eves`).
    eves: HashMap<usize, usize>,
    /// Buffer bounds for emitted operations and synthetic branch operands.
    buffers: HashMap<usize, super::builder::Buffer>,
    /// The lowest base of a buffer for what is kept below it.
    least: BTreeMap<usize, usize>,
    /// The buffers that open while words are in memory.
    crossed: BTreeSet<usize>,
    /// The heads of ordered loops laid out so far (`turns.rs`).
    heads: HashMap<usize, turns::Turn>,
    /// The ways out of their turns, each with what it keeps beside the words
    /// of the head, and where what follows each such loop starts.
    quits: BTreeMap<usize, Vec<u32>>,
    /// The options and each of `forms`, for a stretch that goes through memory.
    mended: &'a [Options],
    /// The words of the call that `Options::mends` has loaded at each read.
    reloaded: HashSet<u32>,
    /// Whether `Options::sweep` is for what is laid out now.
    sweeps: bool,
    /// Which operations read each word of an ordered frame (`turns::readers`).
    read_at: Vec<Vec<u32>>,
    /// What the turns of each such loop read (`turns::reads`).
    reads_in: HashMap<usize, HashSet<u32>>,
    exits: HashMap<usize, turns::Exit>,
    /// The branches whose sides meet, those being laid out, and the ways out
    /// of their sides, each with whether it reverts (`meets.rs`).
    joins: HashSet<usize>,
    met: Vec<meets::Open>,
    strays: Vec<(u32, bool)>,
    /// The methods whose ways are among these, counted from the first.
    adrift: Vec<usize>,
    /// The regions of an ordered frame that lead to a head or the end of a
    /// turn, where nothing dead may lie, and whether this is one.
    settling: HashSet<usize>,
    settles: bool,
    failure: Option<usize>,
    /// Of an ordered frame (`polarity.rs`): each stub to lay out and each
    /// arm that reverts, with its label.
    stubs: Vec<(Vec<u8>, usize)>,
    reverts: Vec<(Vec<u8>, usize)>,
    /// Loop-invariant -1 and the single-use calldata loads deferred to entry.
    minus: Option<u32>,
    delayed: HashMap<usize, Vec<Op>>,
    /// Position, in the kernel's node list or its body's, of the node each value is.
    position: Vec<u32>,
    feet: &'a HashMap<u32, (usize, u32, u32)>,
    inverse: &'a HashMap<u32, u32>,
    shifts: HashMap<(u32, u8), u32>,
    p: u32,
    /// The stack operations of each lowered operation; empty for an `Ite`.
    ops: Vec<Vec<Op>>,
    /// Memory offset and words of each table of each loop.
    tables: Vec<Vec<(usize, usize)>>,
    /// How each loop is laid out, and what a turn of it came to.
    shapes: Vec<Shape>,
    turns: Vec<u32>,
    data: Vec<u8>,
    refs: Vec<(usize, usize)>,
    /// Region of each operation: 0 is the kernel itself, the others are arms.
    region: &'a [usize],
    /// Operations grouped by region, in increasing ID order.
    within: Vec<Vec<usize>>,
    /// Scheduled operations by region, with their positions in `order`.
    laid: Vec<Vec<(usize, usize)>>,
    /// Regions of the two arms of each `Ite`: (taken where nonzero, the other).
    arms: &'a HashMap<usize, (usize, usize)>,
    /// Constants kept on the stack from the start.
    pins: HashSet<u32>,
    /// A PUSH embedded in an address ADD needs its own offset witness first.
    offsets: HashMap<u32, u32>,
    /// The second node of a witness of two, by the first.
    pairs: HashMap<u32, Vec<u32>>,
    /// See `Structured::paths`.
    paths: Vec<u32>,
    /// See `Structured::methods`.
    methods: Vec<Method>,
    /// See `Structured::whole`.
    whole: Method,
    /// What `Options::arm_forms` names: each form, and each with `EITHER` and `IDLE`.
    forms: &'a [Options; 4 * crate::codegen::FORMS],
    /// The regions the dispatch has come to, and how many arms it has left.
    spine: (Vec<usize>, usize),
    /// The operations whose word must be nonzero, each with the data to revert
    /// with, in the order they are to be tested.
    required: Vec<(usize, Vec<u8>)>,
    /// Where each is tested, and how many of each region's are (`Asking`).
    asks: Asks,
    asked: HashMap<usize, usize>,
    /// The choices laid out as one branch, by the first of them, which has
    /// the branch's sides in `arms`; the others; and the choices no join
    /// gives a value, since only a requirement tested inside the sides
    /// reads them.
    members: &'a HashMap<usize, Vec<usize>>,
    led: &'a HashSet<usize>,
    loose: HashSet<usize>,
    /// Whether the choices of one test are one branch (`Variant::together`).
    together: bool,
    /// See `Structured::trace`: the list being laid out last, a side's
    /// inside the branch's.
    trace: Vec<Vec<Step>>,
    loops: Vec<LoopIds>,
    /// The operation at which each loop is laid out: its first result.
    first: HashMap<usize, usize>,
    code: Vec<u8>,
    relocs: Vec<RelocSite>,
    /// Places holding a two-byte jump target, and the label each names.
    fixups: Vec<(usize, usize)>,
    labels: Vec<usize>,
    /// Where this code starts in the contract: jump targets count from there.
    base: usize,
    plan: Vec<PlanLine>,
    /// The straight piece being laid out: its steps and witness so far.
    steps: usize,
    wit: Vec<u32>,
    /// The order the operations run in: `Lowered::ops`'s, or one of its own.
    order: Vec<usize>,
    /// The chains of tests laid out as a jump by a table, by the branch
    /// each starts with, and the branches inside them.
    switches: HashMap<usize, Switch>,
    chained: HashSet<usize>,
    /// Each label placed, with where: in `code`, or in the code being laid
    /// out apart.
    placed: Vec<(usize, usize)>,
    /// Code laid out apart, to follow the rest: the side of a branch that
    /// the other side's code does not fall past.
    apart: Vec<Apart>,
    /// The code set aside while a piece is laid out apart, with how long
    /// `placed`, `fixups`, `calls`, `ways`, `marks` and `loops_at` were.
    aside: Vec<(Vec<u8>, Vec<RelocSite>, usize, usize, usize, usize, usize, usize)>,
    /// Places holding a byte of a jump's table: how far the second label
    /// lies past the first.
    ways: Vec<(usize, usize, usize)>,
    /// See `Structured::loops_at`.
    loops_at: Vec<(usize, u32)>,
    /// See `Structured::marks`: the places of a jump by a table are labels.
    marks: Vec<(usize, Mark)>,
    /// What every path needs first, where it is scheduled with the first
    /// operations of the kernel and not before them: a kernel with a jump
    /// by a table, whose table may then lie under a word loaded here.
    lead: Vec<Op>,
    /// The wide constants that a region pushes where it starts (`sink`).
    sunk: HashMap<usize, Vec<Op>>,
    /// Of a turn that leaves: its exit; the branches a side of which leaves,
    /// by their first choice, with whether that is the side taken and what
    /// each component is there; and each such branch laid out, by its mark, with
    /// the gas from the turn's start to the exit.
    exit: Option<Exit>,
    leaves: HashMap<usize, (bool, Vec<u32>)>,
    left: Vec<(usize, bool, u32)>,
    /// Each branch whose taken side is a block a second test leads to
    /// as well, with that test's branch (`shared_pairs`).
    shared: HashMap<usize, usize>,
    /// A loop and layouts of it to price a turn in, where it is laid out
    /// (`turn_of`); and the prices.
    scout: Option<(usize, Vec<Shape>)>,
    scores: Vec<Option<u32>>,
    /// High-water marks include scratch used on any path, even an early exit.
    mem_top: u16,
    /// Absolute high-water mark of all nested scratch slots.
    inner_end: usize,
    /// Absolute addresses of constants shared across paths.
    pool: BTreeMap<U256, usize>,
    // Parking space outside this frame's transient spill window.
    // Absolute slots of ordered loop invariants below transient spills.
    head_slots: std::ops::Range<usize>,
    requested: &'a [(usize, u32)],
    feedback: Vec<(usize, u32)>,
    park_from: usize,
    park_slots: usize,
    park_under: usize,
    /// Spill within each segment and reload at its outgoing edge.
    local: bool,
    /// Outer frame words never read by this turn.
    under: usize,
}

/// A stretch of code with the places in it that hold or are an address.
struct Apart {
    relocs: Vec<RelocSite>,
    loops_at: Vec<(usize, u32)>,
    code: Vec<u8>,
    placed: Vec<(usize, usize)>,
    fixups: Vec<(usize, usize)>,
    calls: Vec<(usize, usize)>,
    ways: Vec<(usize, usize, usize)>,
    marks: Vec<(usize, Mark)>,
}

/// The test between JUMPDEST and PUSH2 body, JUMPI. A counted loop
/// copies its counter. A stop-only loop copies the inputs of the first
/// comparison instead, leaving precisely the state on both edges.
struct Head {
    test: Vec<u8>,
    guard: Option<u32>,
}

impl Head {
    fn of(body: &Lowered, places: &Places, order: &[usize], reduce: bool) -> Result<Self, LayoutError> {
        let depth = |slot| order.iter().rev().position(|&s| s == slot);
        if let Some(d) = depth(body.outputs.len()) {
            if d >= 16 { return Err(LayoutError::StackDepth("loop counter beyond DUP16".into())); }
            return Ok(Self { test: vec![0x80 + d as u8], guard: None });
        }
        let lt = places.guard.ok_or("missing stop evidence")?;
        let (x, y, opcode) = match body.ops[lt as usize] {
            LOp::Lt(x, y) => (x, y, 0x10),
            LOp::Eq(x, y) => (x, y, 0x14),
            _ => return Err("stop comparison expected".into()),
        };
        let copy = |id: u32, above| match body.ops[id as usize] {
            LOp::Num(k) if k.is_zero() => Ok(0x5f),
            LOp::Var(slot) => depth(slot as usize).map(|d| d + above).filter(|&d| d < 16)
                .map(|d| 0x80 + d as u8).ok_or_else(|| LayoutError::StackDepth("stop operand out of reach".into())),
            _ => Err(LayoutError::Other("stop operand is not an input".into())),
        };
        let mut test = vec![copy(y, 0)?, copy(x, 1)?, opcode];
        if opcode == 0x14 {
            if reduce { test[2] = 0x18; } else { test.push(0x15); }
        }
        Ok(Self { test, guard: Some(lt) })
    }

    fn gas(&self) -> u32 {
        1 + self.test.iter().map(|&op| if op == 0x5f { 2 } else { 3 }).sum::<u32>() + 3 + 10
    }
}

/// Where a turn of a loop starts that is laid out as a code of its own
/// (`emit_laid`): a body with a branch, which the scheduler of a straight
/// turn does not lay out.
struct TurnFrame {
    focused: bool,
    inherited: HashMap<u32, usize>,
    pool: BTreeMap<U256, usize>,
    /// The head's cost through JUMPI and the LT it has already tested, if any.
    head_gas: u32,
    guard: Option<u32>,
    /// How many values lie under the state, and which of them is p.
    rest: usize,
    p: Option<usize>,
    /// The state's slots from the bottom. The optional counter's slot
    /// number is the state size.
    order: Vec<usize>,
    /// The instructions of the piece the turn's first operations go on.
    steps: usize,
    /// A single turn has no counter and can drop dead output columns.
    direct_outputs: Option<Vec<usize>>,
    table_base: Vec<usize>,
}

/// Such a turn, for the loop's code to take in: its code with its labels
/// still its own, the plan's lines of all but its last piece, that piece's
/// steps and witness, and the gas of its costlier way.
struct Piece {
    relocs: Vec<RelocSite>,
    scratch_end: usize,
    /// Nested tests, relative to the first byte of this turn.
    loops_at: Vec<(usize, u32)>,
    code: Vec<u8>,
    placed: Vec<(usize, usize)>,
    fixups: Vec<(usize, usize)>,
    calls: Vec<(usize, usize)>,
    marks: Vec<(usize, Mark)>,
    apart: Vec<Apart>,
    labels: usize,
    plan: Vec<PlanLine>,
    steps: usize,
    wit: Vec<String>,
    cost: u32,
    /// The label of the loop's exit, where the turn leaves by itself.
    exit: Option<usize>,
}

/// Where a turn that leaves goes: the label of the loop's exit, the layout
/// there, and in it the names of the state's components and of the
/// counter, if present, which is 0.
#[derive(Clone)]
struct Exit {
    label: usize,
    layout: Vec<u32>,
    names: Vec<u32>,
    zero: Option<u32>,
}

/// A kernel's or a function's code, or a turn.
enum Laid {
    Whole(Structured),
    Turn(Piece),
}

/// Where the sides of a branch meet: the layout the first side to get there
/// leaves, which the others come to, what is read after it, and each side's
/// gas from the start of the code.
struct Join {
    label: usize,
    meet: Option<LiveState>,
    after: Vec<u32>,
    costs: Vec<u32>,
    /// What the first of two tests whose taken sides are one block says
    /// to the second, which is the last of its other side.
    into: Option<Into>,
}

/// The block two tests lead to (`shared_pairs`), as the first test
/// leaves it for the second: which branch the second is, and what the
/// block and its end read.
#[derive(Clone)]
struct Into {
    inner: usize,
    reads: Vec<u32>,
    came: Option<Came>,
}

/// What the second test leaves for the first, which lays out its taken
/// side just before the block and prices it once the block is laid
/// out: its mark and test, the label it jumps to with the stack and
/// the gas there, the line of the plan for the segment, and of its
/// other side the costs among the join's, the steps, and the marks in
/// the code and in what was laid apart.
#[derive(Clone)]
struct Came {
    mark: usize,
    test: u32,
    label: usize,
    state: LiveState,
    line: usize,
    costs: (usize, usize),
    steps: Vec<Step>,
    marks: (usize, usize),
    apart: (usize, usize),
}

/// Roots of the reverse reachability walk.
fn reach_from(low: &Lowered) -> Vec<bool> {
    let mut live = vec![false; low.ops.len()];
    if let Some(stop) = low.stop_at.filter(|_| low.stop_branch) {
        live[stop as usize] = true;
    }
    for &o in low.outputs.iter().chain(low.requires.iter().flat_map(|q| std::iter::once(&q.0).chain(&q.2))) {
        live[o as usize] = true;
    }
    for &(_, l) in &low.ran {
        if let Some(first) = low.ops.iter().position(|op| matches!(op, LOp::LoopOut(of, _) if *of == l)) {
            live[first] = true;
        }
    }
    live
}

fn reach(low: &Lowered, skip: &[(usize, bool)]) -> Vec<bool> {
    let mut live = reach_from(low);
    for id in (0..low.ops.len()).rev() {
        if !live[id] {
            continue;
        }
        match low.ops[id] {
            LOp::Ite(c, x, y) => {
                live[c as usize] = true;
                if !skip.contains(&(id, true)) {
                    live[x as usize] = true;
                }
                if !skip.contains(&(id, false)) {
                    live[y as usize] = true;
                }
            }
            LOp::LoopOut(l, _) => {
                for &i in &low.loops[l as usize].init {
                    live[i as usize] = true;
                }
                if let Some(count) = low.loops[l as usize].count {
                    live[count as usize] = true;
                }
            }
            op => {
                for (x, _) in op.reads(false) {
                    live[x as usize] = true;
                }
            }
        }
    }
    live
}

/// The plan is for the check against the kernel of words: `places` says
/// which node of that kernel each lowered operation is, and the same for
/// each body, with its number there. `base` is the offset the code is
/// placed at: 0 for a contract of one function.
///
/// The code of each function the kernel calls follows the kernel's own,
/// once, in the order of their numbers, which puts a function after those
/// it calls. The plan of each follows the kernel's, after an `FN` line.
///
/// A kernel that keeps arrays is laid out twice: once to find where its
/// own memory ends, and then with its first array there. The word at
/// address 0 is left to the reads and stores whose index is past an
/// array's end: nothing else is kept there. The words such a kernel
/// hashes, whole or by parts, are stored from offset 32 on (`LOp::Hash`,
/// `hash_of`); the hashes at a computed place are not laid out for one.
/// A layout that is too long for its tables or jumps is none, so that the
/// search goes on to the next.
pub fn emit_structured(low: &Lowered, places: &Places, opt: &Options, base: usize) -> Result<Structured, String> {
    emit_frame(low.into(), places, opt, base).map_err(String::from)
}

fn emit_frame(frame: Frame<'_>, places: &Places, opt: &Options, base: usize) -> Result<Structured, LayoutError> {
    super::repeats::frame();
    let mut built = emit_unlinked(frame, places, opt, base)?;
    built.price_turns();
    if !built.objects { reachable(&built)?; }
    Ok(built)
}

thread_local! {
    /// The arm of the dispatch that is laid out. A layout that fails leaves it.
    static IN_ARM: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

/// The layout again with `Options::sweep`, for the arms alone that have none
/// without it, and for the whole frame where that is not enough. Then the same
/// with `Options::mends`, for an `ordered` frame, in a search as narrow as that
/// with every word through memory. With it, what was laid out so.
fn swept(opt: &Options, ordered: bool, emit: impl Fn(&Options) -> Result<Structured, LayoutError>) -> Result<(Structured, String), LayoutError> {
    fn failed<T>(built: &Result<T, LayoutError>) -> bool {
        matches!(built, Err(LayoutError::StackDepth(_) | LayoutError::JoinDivergence(_)))
    }
    let mut arms = 0u128;
    let mut whole = Err(LayoutError::StackDepth("nothing tried".into()));
    for mends in [false, true].into_iter().take(1 + usize::from(ordered)) {
        let opt = &if mends { Options { beam: opt.beam.min(3), shapes: false, ..*opt } } else { *opt };
        let how = if mends { ", the deepest words through memory" } else { "" };
        let mut again = mends && arms != 0;
        loop {
            if !again {
                let Some(k) = IN_ARM.take().filter(|&k| k < crate::codegen::ARMS && arms >> k & 1 == 0) else { break };
                arms |= 1 << k;
            }
            again = false;
            IN_ARM.set(None);
            let built = emit(&Options { sweep_arms: arms, mends, ..*opt });
            if failed(&built) { continue; }
            let arms: Vec<String> = (0..crate::codegen::ARMS).filter(|k| arms >> k & 1 != 0).map(|k| k.to_string()).collect();
            return built.map(|built| (built, format!("in arm {}{how}", arms.join(", "))));
        }
        whole = emit(&Options { sweep: true, mends, ..*opt }).map(|built| (built, format!("in the whole frame{how}")));
        if !failed(&whole) { break; }
    }
    whole
}

fn emit_unlinked(frame: Frame<'_>, places: &Places, opt: &Options, base: usize) -> Result<Structured, LayoutError> {
    let low = frame.low;
    if base > u16::MAX as usize { return Err("entry exceeds PUSH2".into()); }
    if opt.beam == 0 { return Err("empty scheduling beam".into()); }
    if [opt.kept_from, opt.rom_scratch, opt.array_base].into_iter().any(|addr| addr > u32::MAX as usize) {
        return Err("scratch address exceeds 32 bits".into());
    }
    crate::verify_ir::lowered(low)?;
    crate::verify_ir::placement(low, places)?;
    let arrays = opt.array_base != 0 || places.regions || any_op(low, &on_array);
    if arrays && any_op(low, &|op| matches!(op, LOp::HashAt(_) | LOp::HashPair(..))) {
        return Err("a kernel that keeps arrays and hashes two words a bit puts in order is not laid out: they would be stored where a read past an array's end finds zero".into());
    }
    let build_one = |low: &Lowered, opt: &Options| {
        let emit = |options: &Options| if arrays { emit_arrays(Frame { low, analysis: None, cache: None, ..frame }, places, options, base) }
            else { emit_whole(frame, places, options, base) };
        IN_ARM.set(None);
        emit(opt).or_else(|why| {
            if !matches!(why, LayoutError::StackDepth(_) | LayoutError::JoinDivergence(_)) {
                return Err(why);
            }
            // Exhaust the normal development search before accepting a
            // spill layout for a shallow scalar program.
            if !arrays && opt.max_moves == 1 && opt.beam == 1 {
                if let Ok(built) = emit(&Options { beam: 2, max_moves: 5, max_swap: 6, ..*opt }) {
                    return Ok(built);
                }
            }
            // Retry only a failed layout. Both frontends use the same
            // scheduler and the same bottom-up allocation of FN windows.
            let retry = |n| emit(&Options {
                places: n, beam: opt.beam.min(3), shapes: false,
                deep_operands: true, bounded_joins: true, ..*opt
            });
            // An explicit initial limit is just another candidate. The
            // recovery trials also enable deep operands and bounded joins.
            if !arrays && opt.places == 0 {
                if let Ok((mut built, place)) = swept(opt, any_op(low, &|op| matches!(op, LOp::Effect(..))), emit) {
                    built.notes.push(format!("dead words dropped early {place} after {why}"));
                    return Ok(built);
                }
            }
            let mut best = None;
            for n in [15, 16, 32, 12] {
                if n == opt.places && opt.deep_operands && opt.bounded_joins && !opt.shapes && opt.beam <= 3 { continue; }
                match retry(n) {
                    Ok(full) if best.as_ref().is_none_or(|built| full.prefer(built, opt)) => best = Some(full),
                    Err(LayoutError::BudgetExceeded(_)) => break,
                    _ => {}
                }
            }
            let mut built = best.ok_or_else(|| why.clone())?;
            built.notes.push(format!("local memory after {why}"));
            Ok(built)
        })
    };
    if !arrays {
        let mut built = build_one(low, opt)?;
        // Only an ordered frame reads its own code or calls ecrecover.
        if built.relocs.iter().any(|site| matches!(site.kind, RelocKind::CodeEnd(_) | RelocKind::InputRun { .. } | RelocKind::RomTable(_) | RelocKind::Closed { .. })) {
            built.exact |= rom::append_data(&mut built.data, &mut built.relocs, low)?;
            if opt.region.is_some() && !built.objects && !built.wide_offsets
                && built.code.len() + built.data.len() > 65536 {
                return Err(LayoutError::Unlinked { code: built.code.len(), data: built.data.len() });
            }
            link_rom(&mut built, Vec::new(), base, false)?;
        }
        return Ok(built);
    }
    let build = |low: &Lowered, opt: &Options| {
        if opt.pressure {
            let mut projected = low.clone();
            strip_frames(&mut projected);
            return build_one(&projected, &Options { reduce: true, ..*opt });
        }
        let start = work_done();
        let untried = super::UNTRIED.with(|f| f.get());
        let old = build_one(low, opt);
        let mut projected = low.clone();
        let stripped = strip_frames(&mut projected);
        if !stripped && !any_op(low, &|op| matches!(op, LOp::Eq(..) | LOp::Pick(..) | LOp::Hash(2, _) | LOp::ShlBy(..))) {
            return old;
        }
        let spent = super::WORK.with(|w| w.replace(start));
        let flag = super::UNTRIED.with(|f| f.replace(untried));
        let new = build_one(&projected, &Options { reduce: true, shapes: false, ..*opt });
        super::WORK.with(|w| w.set(spent));
        super::UNTRIED.with(|f| f.set(flag));
        match (new, old) {
            (Ok(new), Ok(old)) if new.prefer(&old, opt) || old.code.len() > 24576 && new.code.len() < old.code.len() => Ok(new),
            (Ok(new), Err(_)) => Ok(new),
            (_, old) => old,
        }
    };
    if any_op(low, &|op| matches!(op, LOp::Rom(..) | LOp::JoinCopy(..) | LOp::MemCopy(..) | LOp::Fill(..) | LOp::PackLow(..))) {
        let mut placed = low.clone();
        let mut data = Vec::new();
        place_rom(&mut placed, &mut HashMap::new(), &mut data)?;
        let scratch = MemoryMap::rom_start(low);
        if scratch > u16::MAX as usize {
            return Err("literal array scratch is beyond PUSH2".into());
        }
        let opt = &Options { rom_scratch: scratch, ..*opt };
        let mut built = build(&placed, opt)?;
        // The ROM is external to the emitted units. If its offsets would
        // overflow, collect relocations again with local frame PCs.
        let payload = built.data.len() + if opt.external_rom { 0 } else { data.iter().map(Vec::len).sum::<usize>() };
        let transfer = super::COPY_WORDS.len() + 6;
        if opt.project && !opt.objects && (built.objects || built.code.len() + payload + transfer > 65536) {
            built = build(&placed, &Options { objects: true, ..*opt })?;
        }
        if opt.external_rom && built.objects {
            return Err("external ROM requires a single main runtime".into());
        }
        link_rom(&mut built, data, base, opt.external_rom)?;
        return Ok(built);
    }
    build(low, opt)
}

/// How a kernel that branches is laid out, other than as it is written.
#[derive(Clone, Copy, Default)]
struct Variant {
    /// Apply dual comparisons to straight turns after choosing loop orders.
    orient_turns: bool,
    hoist: bool,
    /// Try the shorter branches and arm-local array reads.
    compact: bool,
    /// Each operation that only computes is run just before the first that
    /// reads it, and not where the source wrote it: what a later branch
    /// reads does not lie on the stack through an earlier one.
    late: bool,
    /// Each operation is run where the first that reads it needs it, from
    /// the words returned back (`needed_order`): for a kernel with no
    /// branch, whose operations `late` leaves where they are.
    needed: bool,
    /// A part that hashes on more than one side of the branches take, the
    /// same word at the same place, is stored once before the first
    /// branch only if every path needs the store.
    ahead: bool,
    /// A chain of tests of one node against numbers is one JUMP to a place
    /// read from a table (`Switch`).
    ways: bool,
    /// The choices of one test in one region are one branch, laid where
    /// the first of them is, and a requirement that is such a choice is
    /// tested inside the side that has something to test (`grouped`,
    /// `Asking`).
    together: bool,
    /// An explicit outside layout is refused for guarded counted loops.
    outside: bool,
    /// Two tests whose taken sides are one value each lead to one block
    /// that computes it (`shared_pairs`); and whether that is settled,
    /// or `emit_laid` is still to try both.
    shared: bool,
    settled: bool,
    // Finish the turn and zero its counter when no single exit arm suffices.
    late_stop: bool,
}

fn project_frame(mut shape: Shape, lp: &crate::lower::LoopLow) -> Shape {
    shape.order.retain(|slot| !lp.omitted.contains(slot));
    shape
}

fn initial_shapes(low: &Lowered, places: &Places) -> Vec<Shape> {
    low.loops.iter().zip(&places.inner).map(|(lp, inner)| {
        let mut shape = Shape::plain(lp.init.len());
        if inner.guard.is_some() { shape.order.pop(); }
        project_frame(shape, lp)
    }).collect()
}

/// The kernel laid out one way, each of its loops in the shape that is
/// cheapest.
#[allow(clippy::too_many_arguments)]
fn emit_shaped(frame: Frame<'_>, places: &Places, opt: &Options, base: usize, function: Option<(usize, &[u8])>, functions: &BTreeMap<usize, Function>, memory: usize, variant: Variant) -> Result<Structured, LayoutError> {
    let low = frame.low;
    let scouted = |shapes: &[Shape], l: usize, tried: &[Shape]| -> Option<Vec<Option<u32>>> {
        let built = emit_with(frame, places, opt, base, &[], shapes, function, functions, memory, variant, Some((l, tried))).ok()?;
        (built.scores.len() == tried.len()).then_some(built.scores)
    };
    let emit_with = |spill: &[u32], shapes: &[Shape]| emit_with(frame, places, opt, base, spill, shapes, function, functions, memory, variant, None);
    let counted = || low.loops.iter().map(|lp| project_frame(Shape::plain(lp.init.len()), lp)).collect::<Vec<_>>();
    let mut shapes = initial_shapes(low, places);
    // What one build of the kernel takes: the layouts its searches look at.
    let before = work_done();
    let mut first = emit_with(&[], &shapes);
    if first.is_err() && places.inner.iter().any(|p| p.guard.is_some()) {
        shapes = counted();
        first = emit_with(&[], &shapes);
    }
    let one_build = work_done() - before;
    // Each loop in turn takes the shape whose turn is cheapest, among those
    // that make neither a turn nor the whole call with one turn dearer.
    for l in (0..low.loops.len()).filter(|&l| opt.shapes && low.loops[l].count.is_some()) {
        let Ok(mut best) = first else { break };
        // A layout is built only where a turn in it, priced where the
        // loop lies in what is kept so far, is no dearer than the turn
        // kept: one that is dearer would not be taken. The price is the
        // built turn's where the layout leaves under the state what the
        // kept one does.
        let consider = |shape: Shape, turn: Option<Option<u32>>, best: &mut Structured, shapes: &mut Vec<Shape>| {
            if turn.is_some_and(|turn| turn.is_none_or(|turn| turn > best.turns[l])) {
                return;
            }
            let mut tried = shapes.clone();
            tried[l] = shape;
            let Ok(built) = emit_with(&[], &tried) else { return };
            let price = |s: &Structured| {
                let turn = u128::from(s.turns[l]);
                let gas = s.heat.counted.get(&places.number[l]).map_or(turn, |&n| {
                    u128::from(s.gas).saturating_sub(turn) + turn * u128::from(n)
                });
                (gas, turn, s.gas, s.code.len())
            };
            if built.turns[l] <= best.turns[l] && built.gas <= best.gas && price(&built) < price(best) {
                (*best, *shapes) = (built, tried);
            }
        };
        // Every order with every place of every operation that may be moved,
        // where that is not too many layouts: moving one alone may gain
        // nothing where moving two does, and an order is only as good as
        // the places it allows. Else every order with the count taken first
        // or last, and then, in the best, each such operation at each place.
        let size = low.loops[l].init.len();
        let mut all = if shapes[l].order.contains(&size) { Shape::all(size) } else { Shape::guarded(size) };
        for shape in &mut all {
            shape.order.retain(|slot| !low.loops[l].omitted.contains(slot));
        }
        let places = best.places[l].clone();
        // The counted orders each occur twice, for the two placements
        // of the decrement. A guarded order occurs once.
        let orders = if shapes[l].order.contains(&size) { all.len() / 2 } else { all.len() };
        let together: usize = places.iter().map(|&(from, to)| to + 1 - from).product();
        // And not too much work: each layout is a build of the whole
        // kernel, and what a build takes grows with its bodies and its
        // loops. A turn that is several turns of the source's loop has a
        // long body, and the turns that remain are a loop more.
        if orders * together <= 2000 && (orders * together) as u64 * one_build <= ALL_LAYOUTS {
            let mut every = Vec::new();
            for shape in all.iter().filter(|shape| shape.at.is_empty()) {
                let mut at: Vec<usize> = places.iter().map(|&(from, _)| from).collect();
                loop {
                    every.push(Shape { order: shape.order.clone(), at: at.clone() });
                    let Some(k) = (0..at.len()).find(|&k| at[k] < places[k].1) else { break };
                    at[k] += 1;
                    for j in 0..k {
                        at[j] = places[j].0;
                    }
                }
            }
            let turns = scouted(&shapes, l, &every);
            for (k, shape) in every.into_iter().enumerate() {
                consider(shape, turns.as_ref().map(|turns| turns[k]), &mut best, &mut shapes);
            }
        } else if (all.len() + places.iter().map(|&(from, to)| to + 1 - from).sum::<usize>()) as u64 * one_build > ONE_BY_ONE {
            // Too long a body to try even one at a time: the state stays in
            // its order under the counter, each operation where it is.
        } else {
            let turns = scouted(&shapes, l, &all);
            for (k, shape) in all.into_iter().enumerate() {
                consider(shape, turns.as_ref().map(|turns| turns[k]), &mut best, &mut shapes);
            }
            for (k, (from, to)) in places.into_iter().enumerate() {
                // Whichever of these is taken, the others stay what they
                // were: only this operation's place differs among them.
                let moved: Vec<Shape> = (from..=to)
                    .map(|place| {
                        let mut at = shapes[l].at.clone();
                        at.resize(at.len().max(k + 1), usize::MAX);
                        at[k] = place;
                        Shape { order: shapes[l].order.clone(), at }
                    })
                    .collect();
                let turns = scouted(&shapes, l, &moved);
                for (k, shape) in moved.into_iter().enumerate() {
                    consider(shape, turns.as_ref().map(|turns| turns[k]), &mut best, &mut shapes);
                }
            }
        }
        first = Ok(best);
    }
    let straight = low.loops.is_empty() && !low.ops.iter().any(|op| matches!(op, LOp::Ite(..))) && function.is_none();
    // Nor where the scheduler sends values there as it goes.
    if opt.spill == 0 || !straight || opt.places > 0 {
        return first;
    }
    // The stack cannot hold it all: the most read of the computed values go
    // to memory, as few as make a build.
    let uses = Builder::new(low, opt).uses;
    let required: HashSet<u32> = low.requires.iter().flat_map(|(node, _, args)| std::iter::once(*node).chain(args.iter().copied())).collect();
    let mut wanted: Vec<u32> = (0..low.ops.len() as u32)
        .filter(|&id| {
            let leaf = matches!(low.ops[id as usize], LOp::Const(_) | LOp::Num(_) | LOp::Input(_) | LOp::Word(_) | LOp::OfWord(_));
            !leaf && uses[id as usize] >= 2 && !required.contains(&id)
        })
        .collect();
    wanted.sort_by_key(|&id| (std::cmp::Reverse(uses[id as usize]), id));
    if opt.spill > 0 {
        return emit_with(&wanted[..opt.spill.min(wanted.len())], &shapes);
    }
    first
}
