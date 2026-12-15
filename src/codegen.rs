//! Lowered operations -> EVM bytecode.
//!
//! Operations run in dependency order. Before each one a short sequence of
//! DUP/SWAP/PUSH/POP arranges its operands on top of the stack; a beam search
//! over stack layouts picks those sequences to minimise gas. A detected loop is
//! emitted once, with its per-iteration constants in a table after the code.
//! Nothing here is trusted: `lift` checks the emitted bytes against the source.

use crate::graph::Parts;
use crate::lower::{CostClass, LOp, Lowered, MemDomain, window};
use crate::period::Period;
use ruint::aliases::U256;
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

mod schedule;
mod structured;
mod search;
use structured::{LayoutError, MemoryMap};

pub use structured::{emit_structured, link, try_link, Structured};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Options {
    /// Project candidates keep oversized frame sets relocatable.
    pub project: bool,
    pub objects: bool,
    /// Compare loop-weighted execution and deployment cost in structured code.
    pub hot: bool,
    /// Wider operand search in the additional profiled layout.
    pub deep_hot: bool,
    /// Hoist overlapping hash prefixes and share straight switch tails.
    pub cascade: bool,
    pub table_only: bool,
    pub frame_order: usize,
    /// Materialize pooled constants with PUSH in loop bodies.
    pub literal_turns: bool,
    /// Fold certified literal offsets into the address instruction.
    pub immediate_offsets: bool,
    /// Fold a checked literal index into a fixed region base.
    pub static_entries: bool,
    /// Schedule across reads and split cheap values on long turns.
    pub read_schedule: bool,
    /// Include the one-time entry shuffle when comparing loop shapes.
    pub entry_cost: bool,
    /// Keep dominating spills across local edges.
    pub keep_spills: bool,
    /// Source body numbers selected for a bounded last-read search.
    pub hot_bodies: [usize; 3],
    /// Ranked source function IDs for relocatable object scheduling.
    pub hot_frames: [Option<usize>; 16],
    /// Try keeping a repeated wide literal on the stack within a segment.
    pub pin: bool,
    /// Reuse the next count as a descending index in straight turns.
    pub fuse_count: bool,
    /// Price alternative backedge orders locally on leaf loops.
    pub align_turns: bool,
    /// Make room for a complete operand list when DUP16 is insufficient.
    pub deep_operands: bool,
    /// Use deterministic cleanup and permutation at wide structured joins.
    pub bounded_joins: bool,
    /// Output word zero counts the payload words to return, excluding itself.
    /// An out-of-capacity count returns no data. Structured kernels only.
    pub counted_return: bool,
    /// Checked head plus a dynamically sized calldata slice.
    pub dynamic_return: bool,
    /// Stream two slices with a checked ABI length word between them.
    pub pair_return: bool,
    pub beam: usize,
    /// Longest operand arrangement tried before one operation.
    pub max_moves: usize,
    pub max_swap: usize,
    /// How many operations ahead a copy of p may be placed.
    pub lookahead: usize,
    /// Moves explored beyond the shortest arrangement found.
    pub slack: usize,
    /// How many calls the contract is expected to get, as solc's
    /// `optimizer_runs`: what a byte of code is worth against a unit of gas.
    pub runs: u64,
    /// Computed values a straight-line kernel keeps in memory: 0 for as few
    /// as make a build, none where it builds without.
    pub spill: usize,
    /// Whether a build is made once more with swaps to any depth, and the
    /// cheaper of the two kept (`wider`).
    pub wide: bool,
    /// The work of a search up to which the build is made once more with
    /// `strict`, and kept where it is cheaper (`stricter`): 0 for never.
    pub again: u64,
    /// Whether the operands of an operation are sought a second time with
    /// no copy of a value read for the last time, and both sets of
    /// arrangements go to the beam: the search stops a few moves past the
    /// first arrangement it finds, a DUP of such a value is one move, and
    /// the arrangement that swaps it up and leaves no dead copy is often
    /// never seen. Not the search as given: with it some kernels are
    /// dearer, the beam being as wide as it was for twice the layouts.
    pub strict: bool,
    /// The work past which a search gives up: see `WORK`.
    pub limit: u64,
    /// Whether a function may write its results where a hash takes them
    /// (`Fed`), and not leave them on the stack.
    pub land: bool,
    /// Which side of a branch falls into the place its sides meet, and so
    /// pays no jump: the costlier, or with this the cheaper. The tool does
    /// not know which way a call goes more often.
    pub fall_cheap: bool,
    /// How many turns a loop whose count is an input is expected to take,
    /// where forms of a kernel that take its loops several turns at a time
    /// are compared (`Structured::gas_at`). One, where nothing says: the
    /// measure of every other choice.
    pub turns: u64,
    /// For a straight-line kernel with a repeated part: how many of its
    /// repetitions one turn of the loop build takes.
    pub period: usize,
    /// Set by the layout of a kernel with more than one loop: the search
    /// for the state a loop starts from may go as deep as a call's.
    pub deep_entry: bool,
    /// Set where no copy of a kernel was laid out: a stretch with no
    /// branch that fails in the order as written is tried with each
    /// operation where the first that reads it needs it (`needed_order`).
    pub by_need: bool,
    /// How long the stack may be before an operation where the scheduler
    /// sends values to memory as it lays the code out (`evict`): 0 where it
    /// sends none. Set by the layout of a kernel the stack cannot hold.
    pub places: usize,
    /// Force branch lowering for word choices in loop bodies.
    pub turn_jumps: bool,
    /// Where in memory the first of those values goes.
    pub kept_from: usize,
    /// How deep a swap goes where values are sent to memory: 16, the
    /// deepest there is, unless a measurement asks for less.
    pub reach: usize,
    /// Whether each loop's state is tried in other orders than the
    /// source's, and its operations at other places (`Shape`): off, one
    /// layout of each loop is made, which bounds the time of a build.
    pub shapes: bool,
    /// Where in memory the first array of a kernel that keeps arrays
    /// lies: past the code's own memory, which `emit_structured` finds by
    /// laying the kernel out once before. 0 where it keeps none.
    pub array_base: usize,
    /// Dedicated word above hash scratch for a single packed read.
    pub rom_scratch: usize,
    /// Place packed literal arrays in a single CREATE2 data contract.
    pub external_rom: bool,
    /// Try the reduced array layout against the unmodified schedule.
    pub reduce: bool,
    /// Competing layout using demand-driven DAG scheduling.
    pub pressure: bool,
    /// Split cheap live ranges in the pressure layout.
    pub remat: bool,
}

impl Default for Options {
    fn default() -> Self {
        Options { deep_hot: false, hot_frames: [None; 16], project: false, objects: false, static_entries: false, read_schedule: false, entry_cost: false, keep_spills: false, immediate_offsets: false, hot_bodies: [usize::MAX; 3], cascade: false, table_only: false, frame_order: 0, fuse_count: false, align_turns: false, deep_operands: false, bounded_joins: false, pin: false, literal_turns: false, hot: false, counted_return: false, dynamic_return: false, pair_return: false, beam: 24, max_moves: 5, max_swap: 6, lookahead: 3, slack: 1, runs: 500, spill: 0, wide: true, again: 20_000_000, strict: false, limit: u64::MAX, land: true, fall_cheap: false, turns: 1, period: 1, deep_entry: false, by_need: false, places: 0, turn_jumps: false, kept_from: 0, reach: 16, shapes: true, array_base: 0, rom_scratch: 0, external_rom: false, reduce: false, pressure: false, remat: false }
    }
}

thread_local! {
    /// What the search has done since it was last set to zero: the stack
    /// layouts it has looked at while arranging operands. A limit on this
    /// stands for a limit on time, and gives the same build on any machine.
    static WORK: Cell<u64> = const { Cell::new(0) };
    // Additional search work shared by all selected turns of a layout.
    static HOT_LEFT: Cell<u64> = const { Cell::new(0) };
}

thread_local! {
    /// Whether a stretch failed that the order by need might lay out,
    /// since this was last read: what `Options::by_need` would try.
    static UNTRIED: Cell<bool> = const { Cell::new(false) };
}

/// Notes that a stretch failed which another order of its operations
/// might lay out.
fn untried() {
    UNTRIED.with(|untried| untried.set(true));
}

/// Whether some stretch failed, since this was last asked, that
/// `Options::by_need` would try in another order. Where none did, building
/// again by need gives the same failure.
pub fn order_untried() -> bool {
    UNTRIED.with(|untried| untried.replace(false))
}

/// Swaps as deep as the EVM has.
const WIDE_SWAP: usize = 16;
/// The wider search may do this many times the work the search as given
/// did, and is not tried where that work was more than `WIDE_UP_TO`.
const WIDE_TIMES: u64 = 8;
const WIDE_UP_TO: u64 = 16_000_000;

/// The search that moves a last read may do this many times the work the
/// search as given did. It does two to three times as much, so it is not
/// tried where that work was more than `Options::again`.
const STRICT_TIMES: u64 = 4;

const HOT_WORK: u64 = 24_000_000;

/// What `build` gives, and the work the search did for it.
pub fn worked<T>(build: impl FnOnce() -> T) -> (T, u64) {
    WORK.with(|work| work.set(0));
    HOT_LEFT.with(|left| left.set(HOT_WORK));
    let built = build();
    (built, WORK.with(|work| work.get()))
}

/// The search with swaps to any depth, to follow one as given that did
/// `spent` work: its options, with a limit on its own work; or why it is
/// not tried, which is nothing to tell where a depth was asked for. Deeper
/// swaps find layouts the default misses and lose others the beam then
/// crowds out, so neither depth is better everywhere, and the caller keeps
/// the better build.
pub fn deeper(opt: &Options, spent: u64) -> Result<Options, Option<&'static str>> {
    if !opt.wide || opt.max_swap >= WIDE_SWAP {
        return Err(None);
    }
    if spent > WIDE_UP_TO {
        return Err(Some("swaps to any depth not tried: the search as given was past the limit for trying"));
    }
    Ok(Options { max_swap: WIDE_SWAP, wide: false, limit: WIDE_TIMES * spent.max(100_000), ..*opt })
}

/// The search that moves a last read (`Options::strict`), to follow one
/// as given that did `spent` work: its options, with a limit on its own
/// work; or why it is not tried. Like `deeper`, a second build for the
/// caller to keep where it is the better one.
pub fn stricter(opt: &Options, spent: u64) -> Result<Options, Option<&'static str>> {
    if opt.again == 0 || opt.strict {
        return Err(None);
    }
    if spent > opt.again {
        return Err(Some("no copy of a last read not tried: the search as given was past the limit for trying"));
    }
    Ok(Options { strict: true, wide: false, again: 0, limit: STRICT_TIMES * spent.max(100_000), ..*opt })
}

/// The builds to try after one as given that did `spent` work, each with
/// what it is called: its options, or why it is not tried.
pub fn others(opt: &Options, spent: u64) -> [(&'static str, Result<Options, Option<&'static str>>); 2] {
    [("swaps to any depth", deeper(opt, spent)), ("no copy of a last read", stricter(opt, spent))]
}

/// `build` as given and then each of `others`: one of those where `better`
/// says so of it against what is kept till then; else that, as where the
/// other fails or runs past its limit. `note` is told what became of each.
pub fn wider<T>(opt: &Options, build: impl Fn(&Options) -> Result<T, String>, better: impl Fn(&T, &T) -> bool, note: impl Fn(&str)) -> Result<T, String> {
    let (mut kept, spent) = worked(|| build(opt));
    for (what, other) in others(opt, spent) {
        let other = match other {
            Ok(other) => other,
            Err(why) => {
                why.into_iter().for_each(&note);
                continue;
            }
        };
        kept = match (kept, worked(|| build(&other)).0) {
            (Ok(a), Ok(b)) if better(&b, &a) => {
                note(&format!("{what}: cheaper, kept"));
                Ok(b)
            }
            (Ok(a), Ok(_)) => {
                note(&format!("{what}: not cheaper"));
                Ok(a)
            }
            (Ok(a), Err(why)) => {
                note(&format!("{what}: {why}"));
                Ok(a)
            }
            (Err(_), Ok(b)) => {
                note(&format!("{what}: the only build"));
                Ok(b)
            }
            (Err(why), Err(_)) => Err(why),
        };
    }
    kept
}

/// Gas to deploy one byte of code.
const DEPOSIT: u64 = 200;

/// The instructions that leave `value` on the stack, and their gas: a PUSH of
/// it, the NOT of a PUSH, or a PUSH shifted left, whichever costs least once
/// each byte is charged its deposit over `runs` calls. A value of many ones
/// or many trailing zeros takes few bytes the second or the third way.
fn push_const(value: U256, runs: Option<u64>) -> (Vec<u8>, u32) {
    let plain = |v: U256| (push_bytes(v), if v.is_zero() { 2 } else { 3 });
    // Relocatable objects minimize execution gas. Even a much shorter
    // synthesized constant needs at least one additional instruction.
    let Some(runs) = runs else { return plain(value) };
    let mut forms = vec![plain(value)];
    let (mut inverted, gas) = plain(!value);
    inverted.push(0x19);
    forms.push((inverted, gas + 3));
    let zeros = value.trailing_zeros();
    if !value.is_zero() && zeros >= 8 {
        let (mut shifted, gas) = plain(value >> zeros);
        shifted.extend([0x60, zeros as u8, 0x1b]);
        forms.push((shifted, gas + 6));
    }
    // The first of the cheapest: the plain PUSH where nothing beats it.
    let cost = |form: &(Vec<u8>, u32)| form.1 as u128 * runs.max(1) as u128 + (DEPOSIT * form.0.len() as u64) as u128;
    let best = forms.iter().map(cost).min().expect("a form");
    forms.into_iter().find(|form| cost(form) == best).expect("a form")
}

pub struct Emitted {
    pub code: Vec<u8>,
    /// Modelled gas of the emitted opcodes.
    pub gas: u64,
}

/// The work done since it was last set to zero (`WORK`).
pub(crate) fn work_done() -> u64 {
    WORK.with(|work| work.get())
}

/// Slot tag for the k-th immediate of the operation being prepared.
const IMM: u32 = 1 << 31;

/// ArrayJoin.selectCode is checked as one block, including the operand shuffle.
const ARRAY_SELECT: [u8; 7] = [0x82, 0x90, 0x03, 0x90, 0x15, 0x02, 0x01];
/// PureCall.clampBytes is checked as one block, including its leading swaps.
const CLAMP_BYTES: [u8; 14] = [0x91, 0x90, 0x92, 0x81, 0x81, 0x10, 0x90, 0x82, 0x03, 0x02, 0x90, 0x03, 0x91, 0x90];

#[derive(Clone)]
struct Op {
    /// Required stack top, deepest first: value ids, or IMM|k for `imms[k]`.
    req: Vec<u32>,
    imms: Vec<U256>,
    /// The two topmost operands may come in either order.
    commutes: bool,
    result: Option<u32>,
    tail: Vec<u8>,
    gas: u32,
    /// The lowered operation this instruction computes, where the Lean checker
    /// asks which node it is.
    wit: Option<u32>,
    /// For an immediate that is kept in memory, where: it is then loaded
    /// from there and not pushed. Shorter than `imms` where none is.
    places: Vec<Option<usize>>,
    /// What else it leaves, above `result`, the last on top: a call leaves
    /// each of the function's results.
    more: Vec<u32>,
    /// Keep the source effects through loop renumbering and fusion.
    /// Synthetic stack instructions have no source operation.
    traits: Option<crate::lower::OpTraits>,
    /// For a call: the loop, of `Lowered::loops`, that is the function.
    /// Its tail ends in the return address, the entry, JUMP and the
    /// JUMPDEST it comes back to, the two addresses to be filled in.
    call: Option<TailSite>,
}

/// A scheduled tail either transfers control to a function or contains
/// a fixed-width linker operand. The scheduler treats both as barriers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TailSite {
    Call(u32),
    Reloc { kind: RelocKind, len: usize, trailing: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RelocKind {
    PackLow,
    CopyWords,
    RomTable(usize),
    ExternalRom(usize),
    SwitchTable,
    CallCopy,
}

impl Op {
    fn is_call(&self) -> bool {
        matches!(self.call, Some(TailSite::Call(_)))
    }

    fn relocate(&mut self, kind: RelocKind, start: usize, len: usize) {
        self.call = Some(TailSite::Reloc { kind, len, trailing: self.tail.len() - start - len });
    }

    fn scratch_access(&self) -> bool {
        if self.wit.is_some() || self.call.is_some() { return false; }
        match self.tail.as_slice() {
            [0x51 | 0x52] => true,
            [op @ 0x5f..=0x7f, data @ .., 0x51 | 0x52] => data.len() == usize::from(op - 0x5f),
            _ => false,
        }
    }

    /// A terminal SWAP1 changes only the two consumed operands. Drop it
    /// for commutative operations or use the dual comparison. Walk instruction
    /// boundaries because a PUSH immediate can also end in 0x90.
    fn orient(bytes: &mut Vec<u8>, commutes: bool) -> u32 {
        let [.., 0x90, op] = bytes.as_slice() else { return 0 };
        let dual = match *op {
            0x10..=0x13 => *op ^ 1,
            0x01 | 0x02 | 0x08 | 0x09 | 0x14 | 0x16..=0x18 if commutes => *op,
            _ => return 0,
        };
        let swap = bytes.len() - 2;
        let mut pc = 0;
        while pc < swap {
            pc += match bytes[pc] {
                op @ 0x60..=0x7f => (op - 0x5e) as usize,
                _ => 1,
            };
        }
        if pc != swap { return 0; }
        bytes.pop();
        bytes[swap] = dual;
        3
    }

    fn values(&self) -> impl Iterator<Item = u32> + '_ {
        self.req.iter().copied().filter(|r| r & IMM == 0)
    }
}

/// A hash of parts some of which are the results of calls, written by the
/// functions called where the hash takes them: such a function is given an
/// address and leaves nothing on the stack. Each result is stored as a
/// whole word at its part's place, the first lowest, so a result's bytes
/// past its part lie where the next result, the next call, a part stored
/// after the calls or nothing of the hash comes. The parts no call writes
/// are stored before the first of the calls, since a word stored later
/// would run over what a call wrote; but a part that a result's store
/// runs over is stored after the last call (`late`).
#[derive(Clone)]
pub(crate) struct Fed {
    pub hash: usize,
    /// Each call that writes into it, in the order they are made: the
    /// function, of `Lowered::loops`, and the first of the parts it writes.
    pub calls: Vec<(u32, usize)>,
    /// The operation the first of those calls is made at.
    pub first: usize,
    /// The other parts, in the order they are stored: each with whether it
    /// is one byte, stored with MSTORE8.
    pub stores: Vec<(usize, bool)>,
    /// And those of them that are stored after the last call, since a
    /// result's store runs over their bytes: a part that follows the
    /// results and is shorter than a word.
    pub late: Vec<(usize, bool)>,
    /// Where the bytes hashed begin and where each part's lie, from the
    /// start of the memory the hash is given; and how much of that memory
    /// the stores reach.
    pub start: usize,
    pub at: Vec<usize>,
    pub size: usize,
}

/// The hashes of `low` that calls write into, where `into` says which
/// functions do, each with the lengths of the parts its results are. None
/// where a call of such a function is not of that shape: its results are
/// not each read once, by one hash of parts, as consecutive parts from
/// their first byte; or the bytes would not come to lie as the hash takes
/// them, whatever is stored first.
pub(crate) fn fed_hashes(low: &Lowered, into: &dyn Fn(u32) -> Option<Vec<u8>>) -> Option<Vec<Fed>> {
    let n = low.ops.len();
    let mut uses = vec![0u32; n];
    for (id, op) in low.ops.iter().enumerate() {
        op.reads(low.word[id]).into_iter().for_each(|(a, _)| uses[a as usize] += 1);
    }
    let roots = low.outputs.iter().chain(low.requires.iter().flat_map(|q| std::iter::once(&q.0).chain(&q.2)));
    for &x in roots.chain(low.loops.iter().flat_map(|l| l.init.iter().chain(&l.count))) {
        uses[x as usize] += 1;
    }
    let mut feds: Vec<Fed> = Vec::new();
    for (l, lp) in low.loops.iter().enumerate() {
        let Some(lens) = into(l as u32).filter(|_| lp.count.is_none()) else { continue };
        let results: Vec<u32> = (0..lens.len() as u32).map(|j| low.ops.iter().position(|op| *op == LOp::LoopOut(l as u32, j)).map(|i| i as u32)).collect::<Option<_>>()?;
        if results.is_empty() || lens.len() != lp.body.outputs.len() || results.iter().any(|&r| uses[r as usize] != 1) {
            return None;
        }
        let hash = (0..n).find(|&h| matches!(low.ops[h], LOp::HashOf(parts) if parts.words().contains(&results[0])))?;
        let LOp::HashOf(parts) = low.ops[hash] else { unreachable!() };
        let (words, cuts) = (parts.words(), parts.cuts());
        let part = words.iter().position(|&w| w == results[0])?;
        if (0..lens.len()).any(|j| words.get(part + j) != Some(&results[j]) || cuts[part + j] != (0, lens[j]) || lens[j] == 0) {
            return None;
        }
        let made = *results.iter().min().expect("a call has a result") as usize;
        match feds.iter_mut().find(|fed| fed.hash == hash) {
            Some(fed) => {
                fed.calls.push((l as u32, part));
                fed.first = fed.first.min(made);
            }
            None => feds.push(Fed { hash, calls: vec![(l as u32, part)], first: made, stores: vec![], late: vec![], start: 0, at: vec![], size: 0 }),
        }
    }
    // A branch may run a call or not: the bytes are then not known to lie there.
    if !feds.is_empty() && low.ops.iter().any(|op| matches!(op, LOp::Ite(..))) {
        return None;
    }
    for fed in &mut feds {
        let LOp::HashOf(parts) = low.ops[fed.hash] else { unreachable!() };
        let (words, cuts) = (parts.words(), parts.cuts());
        let (start, at) = window(&cuts);
        let total: usize = cuts.iter().map(|&(_, len)| len as usize).sum();
        let made = |l: u32| (0..n).find(|&i| matches!(low.ops[i], LOp::LoopOut(of, _) if of == l)).unwrap_or(n);
        fed.calls.sort_by_key(|&(l, _)| made(l));
        let count = |l: u32| low.loops[l as usize].body.outputs.len();
        let by_call = |i: usize| fed.calls.iter().any(|&(l, part)| part <= i && i < part + count(l));
        // (the bytes a store runs over, the bytes it is to hold)
        let span = |i: usize| match cuts[i] {
            (31, 1) => (at[i], at[i] + 1, at[i], at[i] + 1),
            (from, len) => (at[i] - from as usize, at[i] - from as usize + 32, at[i], at[i] + len as usize),
        };
        let meet = |a: (usize, usize), b: (usize, usize)| a.0 < b.1 && b.0 < a.1;
        // What a call does not write is stored before the first call, and
        // has to be there by then; but a part that a result's store runs
        // over is stored after the last call.
        let written = |i: usize| (0..cuts.len()).filter(|&r| by_call(r)).any(|r| meet((at[r], at[r] + 32), (span(i).2, span(i).3)));
        let (late, own): (Vec<usize>, Vec<usize>) = (0..cuts.len()).filter(|&i| cuts[i].1 > 0 && !by_call(i)).partition(|&i| written(i));
        let leaf = |w: u32| matches!(low.ops[w as usize], LOp::Const(_) | LOp::Num(_) | LOp::Input(_) | LOp::Word(_));
        if own.iter().any(|&i| !leaf(words[i]) && words[i] as usize >= fed.first) {
            return None;
        }
        // Each after every other of its time that runs over what it holds.
        let ordered = |parts: &[usize]| -> Option<Vec<usize>> {
            let mut order: Vec<usize> = Vec::new();
            while order.len() < parts.len() {
                let next = parts.iter().copied().filter(|i| !order.contains(i)).find(|&i| {
                    parts.iter().all(|&d| d == i || order.contains(&d) || !meet((span(d).0, span(d).1), (span(i).2, span(i).3)))
                })?;
                order.push(next);
            }
            Some(order)
        };
        let (order, after) = (ordered(&own)?, ordered(&late)?);
        // Then the calls in their order, each result a whole word, and
        // then the parts stored late.
        let mut held: Vec<Option<(u32, u8)>> = vec![None; start + total + 64];
        let store = |i: usize, held: &mut Vec<Option<(u32, u8)>>| match cuts[i] {
            (31, 1) => held[at[i]] = Some((words[i], 31)),
            (from, _) => (0..32).for_each(|j| held[at[i] - from as usize + j] = Some((words[i], j as u8))),
        };
        order.iter().for_each(|&i| store(i, &mut held));
        for &(l, part) in &fed.calls {
            for i in part..part + count(l) {
                (0..32).for_each(|j| held[at[i] + j] = Some((words[i], j as u8)));
            }
        }
        after.iter().for_each(|&i| store(i, &mut held));
        if (0..cuts.len()).any(|i| (0..cuts[i].1 as usize).any(|j| held[at[i] + j] != Some((words[i], cuts[i].0 + j as u8)))) {
            return None;
        }
        fed.stores = order.iter().map(|&i| (i, cuts[i] == (31, 1))).collect();
        fed.late = after.iter().map(|&i| (i, cuts[i] == (31, 1))).collect();
        // As far as the last store runs, in whole words: memory is paid
        // for by that.
        let reach = (0..held.len()).rev().find(|&k| held[k].is_some()).map_or(0, |k| k + 1);
        fed.size = MemoryMap::aligned(reach.max(start + total));
        (fed.start, fed.at) = (start, at);
    }
    feds.sort_by_key(|fed| fed.hash);
    Some(feds)
}

/// The hashes of parts that take the ends of two loops or more laid out
/// in this code, but for `taken`: each is given memory of its own, as a
/// hash calls write into is, and its parts are stored there as they are
/// made (`stores_early`), so the end of one loop does not lie on the stack
/// over the loops that follow. Cascade also streams wide hashes fed by
/// branches or other hashes in a call-free, loop-free frame. In either
/// case check that ordered stores leave all slices intact.
pub(crate) fn apart_hashes(low: &Lowered, taken: &[usize], cascade: bool) -> Vec<Fed> {
    let stream = cascade && low.loops.is_empty() && low.requires.is_empty() && low.stop_at.is_none();
    if !stream && low.ops.iter().any(|op| matches!(op, LOp::Ite(..))) {
        return Vec::new();
    }
    let ends = |w: u32| match low.ops[w as usize] {
        LOp::Ite(..) | LOp::HashOf(_) => stream,
        LOp::LoopOut(l, _) => low.loops[l as usize].count.is_some(),
        _ => false,
    };
    let minimum = if stream { 3 } else { 2 };
    let mut feds = Vec::new();
    for (hash, op) in low.ops.iter().enumerate() {
        let LOp::HashOf(parts) = *op else { continue };
        let (words, cuts) = (parts.words(), parts.cuts());
        if taken.contains(&hash) || (0..cuts.len()).filter(|&i| cuts[i].1 > 0 && ends(words[i])).count() < minimum {
            continue;
        }
        let (start, at) = window(&cuts);
        let total: usize = cuts.iter().map(|&(_, len)| len as usize).sum();
        let order: Vec<usize> = (0..cuts.len()).filter(|&i| cuts[i].1 > 0).collect();
        let mut held: Vec<Option<(u32, u8)>> = vec![None; start + total + 64];
        for &i in &order {
            match cuts[i] {
                (31, 1) => held[at[i]] = Some((words[i], 31)),
                (from, _) => (0..32).for_each(|j| held[at[i] - from as usize + j] = Some((words[i], j as u8))),
            }
        }
        if (0..cuts.len()).any(|i| (0..cuts[i].1 as usize).any(|j| held[at[i] + j] != Some((words[i], cuts[i].0 + j as u8)))) {
            continue;
        }
        let reach = (0..held.len()).rev().find(|&k| held[k].is_some()).map_or(0, |k| k + 1);
        let size = MemoryMap::aligned(reach.max(start + total));
        let stores = order.iter().map(|&i| (i, cuts[i] == (31, 1))).collect();
        feds.push(Fed { hash, calls: vec![], first: hash, stores, late: vec![], start, at, size });
    }
    feds
}

fn push_bytes(value: U256) -> Vec<u8> {
    let len = value.byte_len();
    let mut out = vec![0x5f + len as u8];
    out.extend_from_slice(&value.to_be_bytes::<32>()[32 - len..]);
    out
}

fn rom_width(table: &[U256]) -> usize {
    table.iter().map(|x| x.byte_len()).max().unwrap_or(0).next_power_of_two()
}

fn push2(value: usize) -> Result<[u8; 3], String> {
    let [hi, lo] = u16::try_from(value).map_err(|_| "offset exceeds PUSH2")?.to_be_bytes();
    Ok([0x61, hi, lo])
}

/// Turns lowered nodes into stack operations. Ids past the lowered nodes name
/// p, the loop's table pointer, and that pointer after its increment.
struct Builder<'a> {
    low: &'a Lowered,
    uses: Vec<u32>,
    p: u32,
    ptr: u32,
    ptr_next: u32,
    loaded: Vec<bool>,
    /// Whether a wide constant read more than once may live on the stack.
    pin: bool,
    /// First-iteration constants that change per iteration -> table column.
    columns: HashMap<u32, usize>,
    fetched: HashSet<u32>,
    /// Memory offset of each table of a loop body. There `ptr` names the
    /// loop's counter.
    table_base: Vec<usize>,
    /// Wide constants read more than once that are kept in memory, where the
    /// stack has no room for them all, each with its offset.
    stored: HashMap<u32, usize>,
    /// Computed values kept in memory, each with its offset: stored once
    /// where it is computed, and loaded at each read.
    spilled: HashMap<u32, usize>,
    /// The second node the checker takes at an instruction that takes two,
    /// by the first: both are named in the witness, one after the other.
    pairs: HashMap<u32, Vec<u32>>,
    /// For a bit that a `HashAt` right after it is placed by: that hash. Its
    /// two fixed stores then come before the bit is computed, which may
    /// take a word they read for the last time.
    ahead: HashMap<u32, u32>,
    /// What the bytes of memory that hashes of parts use are known to
    /// hold, by region: for each offset the value and which of its bytes.
    /// What a region knows it forgets at a branch or a loop.
    held: HashMap<usize, Vec<Option<(u32, u8)>>>,
    /// The region of each operation, where the kernel branches.
    pub(crate) regions: Vec<usize>,
    /// Nothing is taken to be in memory already: where an operation may run
    /// more than once.
    forgetful: bool,
    /// The modelled gas of each function, by its loop of `Lowered::loops`:
    /// what a call of it costs beyond getting there and back.
    pub(crate) fn_gas: HashMap<u32, u32>,
    /// Parts of a hash that memory holds when a turn of the loop starts: a
    /// word and where its bytes begin. Those a hash then found in place,
    /// and did not store, are `seed_used`.
    pub(crate) seeded: Vec<(u32, usize)>,
    pub(crate) seed_used: Vec<(u32, usize)>,
    /// The hashes calls write into, each with where its memory begins.
    pub(crate) feeds: Vec<(Fed, usize)>,
    /// For a call of a function that writes its results in memory: those
    /// results, which are never on the stack.
    pub(crate) landed: HashMap<u32, Vec<u32>>,
    /// The stretches of memory each function may write, by its loop of
    /// `Lowered::loops`: what a hash of parts keeps of memory outside them
    /// is still there after a call.
    pub(crate) fn_writes: HashMap<u32, Vec<(usize, usize)>>,
    /// For a hash of parts or of whole words, which stores what it takes
    /// at its own node: where among that node's operations the stores
    /// begin, and how many they are. `structured` runs each as soon as
    /// what it reads is made (`stores_early`). Not a hash that calls write
    /// into, nor one of two words a bit puts in order (`HashAt`), whose
    /// stores have their place already (`ahead`).
    pub(crate) stores: HashMap<usize, (usize, usize)>,
    runs: Option<u64>,
    /// See `Options::array_base`.
    array_base: usize,
    rom_scratch: usize,
    external_rom: bool,
}

impl<'a> Builder<'a> {
    fn new(low: &'a Lowered, opt: &Options) -> Self {
        let n = low.ops.len();
        let mut uses = vec![0u32; n];
        for (id, op) in low.ops.iter().enumerate() {
            for (a, _) in op.reads(low.word[id]) {
                uses[a as usize] += 1;
            }
        }
        for &o in &low.outputs {
            uses[o as usize] += 1;
        }
        let mut ahead = HashMap::new();
        for (h, op) in low.ops.iter().enumerate() {
            let LOp::HashAt([s, _, o0, o1, ..]) = *op else { continue };
            let LOp::ShlBy(_, bit) = low.ops[s as usize] else { continue };
            let between = (bit as usize + 1..h).all(|i| matches!(low.ops[i], LOp::Sel(..) | LOp::Num(_) | LOp::ShlBy(..)));
            if o0 < bit && o1 < bit && between {
                ahead.insert(bit, h as u32);
            }
        }
        Builder {
            low,
            uses,
            p: n as u32,
            ptr: n as u32 + 1,
            ptr_next: n as u32 + 2,
            loaded: vec![false; n],
            pin: !opt.remat && !(opt.cascade && low.ops.iter().any(|op| matches!(op, LOp::Ite(..)))),
            columns: HashMap::new(),
            fetched: HashSet::new(),
            table_base: Vec::new(),
            stored: HashMap::new(),
            spilled: HashMap::new(),
            pairs: HashMap::new(),
            ahead,
            held: HashMap::new(),
            regions: Vec::new(),
            forgetful: false,
            fn_gas: HashMap::new(),
            seeded: Vec::new(),
            seed_used: Vec::new(),
            feeds: Vec::new(),
            landed: HashMap::new(),
            fn_writes: HashMap::new(),
            stores: HashMap::new(),
            runs: (!opt.objects).then_some(opt.runs),
            array_base: opt.array_base,
            rom_scratch: opt.rom_scratch,
            external_rom: opt.external_rom,
        }
    }

    /// The parts of a hash that no call writes: those stored before the
    /// first of the calls that do, or with `late` those stored after the
    /// last.
    fn feed_stores(&mut self, k: usize, late: bool, ops: &mut Vec<Op>) -> Result<(), String> {
        let (fed, base) = self.feeds[k].clone();
        let LOp::HashOf(parts) = self.low.ops[fed.hash] else { return Err(format!("operation {} is no hash of parts", fed.hash)) };
        let (words, cuts) = (parts.words(), parts.cuts());
        for (i, byte) in if late { fed.late } else { fed.stores } {
            if byte {
                self.emit(ops, &[words[i]], false, false, None, 0x53, 3, Some(U256::from(base + fed.at[i])));
            } else {
                self.emit(ops, &[words[i]], false, false, None, 0x52, 3, Some(U256::from(base + fed.at[i] - cuts[i].0 as usize)));
            }
        }
        Ok(())
    }

    fn values(&self) -> usize {
        self.low.ops.len() + 3
    }

    /// A wide constant read more than once lives on the stack, unless it is
    /// kept in memory; others are pushed where used.
    fn pinned(&self, id: u32) -> bool {
        match self.low.ops[id as usize] {
            LOp::Const(c) | LOp::Num(c) => self.pin && self.uses[id as usize] >= 2 && c.byte_len() >= 8 && !self.stored.contains_key(&id),
            _ => true,
        }
    }

    /// Keeps on the stack only the `keep` most read of the constants that
    /// would live there, and the rest in memory from offset `from` on.
    fn store_beyond(&mut self, keep: usize, from: usize) {
        let mut ids: Vec<u32> =
            (0..self.low.ops.len() as u32).filter(|&id| matches!(self.low.ops[id as usize], LOp::Const(_) | LOp::Num(_)) && self.pinned(id)).collect();
        ids.sort_by_key(|&id| std::cmp::Reverse(self.uses[id as usize]));
        for (at, &id) in ids.iter().skip(keep).enumerate() {
            self.stored.insert(id, MemoryMap::slot(from, at));
        }
    }

    /// The instructions that put each constant kept in memory there.
    fn stores(&self) -> Vec<Op> {
        let mut kept: Vec<(usize, u32)> = self.stored.iter().map(|(&id, &at)| (at, id)).collect();
        kept.sort();
        kept.into_iter()
            .map(|(at, id)| {
                let (LOp::Const(c) | LOp::Num(c)) = self.low.ops[id as usize] else { unreachable!() };
                let mut tail = push_bytes(c);
                tail.extend(push_bytes(U256::from(at)));
                tail.push(0x52);
                Op { req: vec![], imms: vec![], commutes: false, result: None, tail, gas: 9, wit: None, places: vec![], more: vec![], traits: None, call: None }
            })
            .collect()
    }

    fn pins(&self, skip: std::ops::Range<usize>) -> Vec<Op> {
        let op = |result: u32, value: U256| {
            let (tail, gas) = push_const(value, self.runs);
            Op { req: vec![], imms: vec![], commutes: false, result: Some(result), tail, gas, wit: None, places: vec![], more: vec![], traits: None, call: None }
        };
        let mut ops = Vec::new();
        if self.low.ops.iter().any(|op| matches!(op, LOp::AddMod(..) | LOp::MulMod(..) | LOp::Mod(_) | LOp::Neg(_))) {
            ops.push(op(self.p, self.low.modulus));
        }
        let mut ids: Vec<u32> = (0..self.low.ops.len() as u32)
            .filter(|&id| matches!(self.low.ops[id as usize], LOp::Const(_) | LOp::Num(_)) && self.pinned(id) && !skip.contains(&(id as usize)))
            .collect();
        ids.sort_by_key(|&id| std::cmp::Reverse(self.uses[id as usize]));
        for id in ids {
            let (LOp::Const(c) | LOp::Num(c)) = self.low.ops[id as usize] else { unreachable!() };
            ops.push(op(id, c));
        }
        ops
    }

    fn load(&mut self, id: u32, ops: &mut Vec<Op>) {
        let (LOp::Input(offset) | LOp::Word(offset)) = self.low.ops[id as usize] else { return };
        if !self.loaded[id as usize] {
            self.loaded[id as usize] = true;
            ops.push(Op { req: vec![IMM], imms: vec![U256::from(offset)], commutes: false, result: Some(id), tail: vec![0x35], gas: 3, wit: None, places: vec![], more: vec![], traits: None, call: None });
        }
    }

    fn emit(&mut self, ops: &mut Vec<Op>, args: &[u32], with_p: bool, commutes: bool, result: Option<u32>, tail: u8, gas: u32, extra: Option<U256>) {
        let mut req = Vec::new();
        let mut imms = Vec::new();
        let mut places = Vec::new();
        if with_p {
            req.push(self.p);
        }
        for &a in args {
            self.load(a, ops);
            // A value kept in memory is loaded from there, like a constant kept there.
            if let Some(&at) = self.spilled.get(&a) {
                req.push(IMM | imms.len() as u32);
                imms.push(U256::ZERO);
                places.push(Some(at));
                continue;
            }
            match self.low.ops[a as usize] {
                LOp::Const(_) if self.columns.contains_key(&a) => {
                    if self.fetched.insert(a) {
                        // Read this iteration's constant from the table row at the pointer.
                        let column = self.columns[&a];
                        ops.push(if column == 0 {
                            Op { req: vec![self.ptr], imms: vec![], commutes: false, result: Some(a), tail: vec![0x51], gas: 3, wit: None, places: vec![], more: vec![], traits: None, call: None }
                        } else {
                            Op { req: vec![self.ptr, IMM], imms: vec![U256::from(MemoryMap::words(column))], commutes: true, result: Some(a), tail: vec![0x01, 0x51], gas: 6, wit: None, places: vec![], more: vec![], traits: None, call: None }
                        });
                    }
                    req.push(a);
                }
                LOp::Const(c) | LOp::Num(c) if !self.pinned(a) => {
                    req.push(IMM | imms.len() as u32);
                    imms.push(c);
                    places.push(self.stored.get(&a).copied());
                }
                _ => req.push(a),
            }
        }
        if let Some(value) = extra {
            req.push(IMM | imms.len() as u32);
            imms.push(value);
        }
        ops.push(Op { req, imms, commutes, result, tail: vec![tail], gas, wit: None, places, more: vec![], traits: None, call: None });
    }

    /// The two words of a `HashAt` that stay where the bit does not say
    /// otherwise, stored at 0 and at 32.
    fn old_words(&mut self, hash: usize, ops: &mut Vec<Op>) {
        let LOp::HashAt([_, _, o0, o1, ..]) = self.low.ops[hash] else { return };
        if o0 == o1 {
            self.emit(ops, &[o0], false, false, None, 0x52, 14, None);
            ops.last_mut().expect("just pushed").tail = vec![0x80, 0x5f, 0x52, 0x60, 0x20, 0x52];
        } else {
            self.emit(ops, &[o1, o0], false, false, None, 0x52, 11, None);
            ops.last_mut().expect("just pushed").tail = vec![0x5f, 0x52, 0x60, 0x20, 0x52];
        }
    }

    /// The words of a hash of parts, each stored so that its bytes come
    /// where the hash takes them, from `window` on; then the length, the
    /// offset and KECCAK256. A part whose bytes memory is known to hold is
    /// not stored again, and one byte, the last of its word, is stored
    /// with MSTORE8. A word stored whole runs over what lies beside its
    /// part, so the stores go in an order where each part is written after
    /// every store that runs over it. Of two parts a bit puts in order,
    /// the word is stored at the place the bit gives it and the calldata
    /// word's bytes are copied to the other, which the store may have run
    /// over: `pair` is which part, and `[p, q, y, data, bit]`.
    fn hash_of(&mut self, id: usize, parts: Parts, pair: Option<(u32, [u32; 5])>, ops: &mut Vec<Op>) -> Result<(), String> {
        let (words, cuts) = (parts.words(), parts.cuts());
        let (start, at) = window(&cuts);
        // In a kernel that keeps arrays, a word further on: the word at 0
        // stays 0 (`LOp::Hash`).
        let over = MemoryMap::hash_start(self.array_base);
        let (start, at): (usize, Vec<usize>) = (start + over, at.iter().map(|&a| a + over).collect());
        let total: usize = cuts.iter().map(|&(_, len)| len as usize).sum();
        // Calls wrote into it, and the rest was stored before them, or is
        // now where a result's store ran over it.
        if let Some(k) = self.feeds.iter().position(|(fed, _)| fed.hash == id) {
            // One no call writes into stores every part itself (`apart_hashes`).
            if self.feeds[k].0.calls.is_empty() {
                let first = ops.len();
                self.feed_stores(k, false, ops)?;
                self.stores.insert(id, (first, ops.len() - first));
            } else {
                self.feed_stores(k, true, ops)?;
            }
            let base = self.feeds[k].1;
            let mut tail = push_bytes(U256::from(total));
            tail.extend(push_bytes(U256::from(base + start)));
            tail.push(0x20);
            let gas = 36 + 6 * total.div_ceil(32) as u32;
            ops.push(Op { req: vec![], imms: vec![], commutes: false, result: Some(id as u32), tail, gas, wit: Some(id as u32), places: vec![], more: vec![], traits: None, call: None });
            self.pairs.insert(id as u32, vec![id as u32]);
            return Ok(());
        }
        let region = self.regions.get(id).copied().unwrap_or(0);
        let mut held = if self.forgetful { Vec::new() } else { self.held.remove(&region).unwrap_or_default() };
        held.resize(held.len().max(start + total + 64), None);
        // What each part writes: (the part or the pair, the bytes its store
        // runs over, the bytes it is to hold).
        #[derive(Clone, Copy, PartialEq)]
        enum Write {
            Word(usize),
            Byte(usize),
            Pair(usize),
        }
        let span = |w: Write| match w {
            Write::Word(i) => (at[i] - cuts[i].0 as usize, at[i] - cuts[i].0 as usize + 32, at[i], at[i] + cuts[i].1 as usize),
            Write::Byte(i) => (at[i], at[i] + 1, at[i], at[i] + 1),
            Write::Pair(i) => (at[i], at[i] + cuts[i].1 as usize + 32, at[i], at[i] + 2 * cuts[i].1 as usize),
        };
        let all: Vec<Write> = (0..cuts.len())
            .filter(|&i| cuts[i].1 > 0 && pair.is_none_or(|(p, _)| i != p as usize + 1))
            .map(|i| match pair {
                Some((p, _)) if i == p as usize => Write::Pair(i),
                _ if cuts[i] == (31, 1) => Write::Byte(i),
                _ => Write::Word(i),
            })
            .collect();
        let there = |w: Write, held: &[Option<(u32, u8)>]| match w {
            Write::Pair(_) => false,
            Write::Word(i) | Write::Byte(i) => (0..cuts[i].1 as usize).all(|j| held[at[i] + j] == Some((words[i], cuts[i].0 + j as u8))),
        };
        let meet = |a: (usize, usize), b: (usize, usize)| a.0 < b.1 && b.0 < a.1;
        let mut due: Vec<Write> = all.iter().copied().filter(|&w| !there(w, &held)).collect();
        // A store that runs over a part in place: that part is stored again.
        loop {
            let more: Vec<Write> = all
                .iter()
                .copied()
                .filter(|w| !due.contains(w))
                .filter(|&w| due.iter().any(|&d| meet((span(d).0, span(d).1), (span(w).2, span(w).3))))
                .collect();
            if more.is_empty() {
                break;
            }
            due.extend(more);
        }
        // What was in memory before the turn and is not stored in it.
        for &w in &all {
            if let Write::Word(i) | Write::Byte(i) = w {
                if !due.contains(&w) && self.seeded.contains(&(words[i], at[i])) {
                    self.seed_used.push((words[i], at[i]));
                }
            }
        }
        // Two cuts around an overlay can require the same full store.
        // Such stores agree on every byte and impose no mutual dependency.
        let identical = |a, b| matches!((a, b), (Write::Word(i), Write::Word(j))
            if words[i] == words[j] && span(a).0 == span(b).0);
        // Each after every other that runs over what it is to hold.
        let mut order: Vec<Write> = Vec::new();
        while order.len() < due.len() {
            let next = due.iter().copied().filter(|w| !order.contains(w)).find(|&w| {
                due.iter().all(|&d| d == w || identical(w, d) || order.contains(&d) || !meet((span(d).0, span(d).1), (span(w).2, span(w).3)))
            });
            let Some(next) = next else { return Err(format!("the parts of the hash at operation {id} run over each other whatever the order they are stored in")) };
            order.push(next);
        }
        let first = ops.len();
        for w in order {
            if there(w, &held) { continue; }
            match w {
                Write::Word(i) => {
                    let to = span(w).0;
                    self.emit(ops, &[words[i]], false, false, None, 0x52, 3, Some(U256::from(to)));
                    (0..32).for_each(|j| held[to + j] = Some((words[i], j as u8)));
                }
                Write::Byte(i) => {
                    self.emit(ops, &[words[i]], false, false, None, 0x53, 3, Some(U256::from(at[i])));
                    held[at[i]] = Some((words[i], 31));
                }
                Write::Pair(i) => {
                    let (_, [p, q, y, data, bit]) = pair.ok_or("missing hash pair")?;
                    let LOp::Data(from) = self.low.ops[data as usize] else { return Err(format!("operation {data} is not copied calldata")) };
                    self.emit(ops, &[y, p], false, false, None, 0x52, 3, None);
                    ops.last_mut().expect("just pushed").wit = Some(bit);
                    // The length under the offset under the place.
                    self.emit(ops, &[from, q], false, false, None, 0x37, 6, None);
                    let copy = ops.last_mut().expect("just pushed");
                    copy.req.insert(0, IMM | copy.imms.len() as u32);
                    copy.imms.push(U256::from(cuts[i].1));
                    copy.wit = Some(data);
                    self.pairs.insert(data, vec![bit]);
                    (span(w).0..span(w).1).for_each(|j| held[j] = None);
                }
            }
        }
        if !self.forgetful {
            self.held.insert(region, held);
        }
        self.stores.insert(id, (first, ops.len() - first));
        let mut tail = push_bytes(U256::from(total));
        tail.extend(push_bytes(U256::from(start)));
        tail.push(0x20);
        let gas = 36 + 6 * total.div_ceil(32) as u32 - if start == 0 { 1 } else { 0 };
        ops.push(Op { req: vec![], imms: vec![], commutes: false, result: Some(id as u32), tail, gas, wit: Some(id as u32), places: vec![], more: vec![], traits: None, call: None });
        // The checker takes the hash, then the bit that places a pair, or
        // the hash again where none does.
        self.pairs.insert(id as u32, vec![pair.map_or(id as u32, |(_, place)| place[4])]);
        Ok(())
    }

    // PureCall.wideProgram starts with [scratch, offset, length]. Clear the
    // entire output with CODECOPY from beyond the runtime before STATICCALL.
    // Leave the status on top and the requested words in increasing order.
    fn wide_call(addr: u32, data: crate::graph::CallInput, last: u8, lanes: &[(u32, u8)]) -> (Vec<u8>, u32) {
        let mut tail = Vec::new();
        let size = (u32::from(last) + 1).next_power_of_two();
        let len = push_bytes(U256::from(size * 32));
        let mut gas = 137 + size * 3;
        if data == crate::graph::CallInput::BytePrefix {
            // d, offset, capacity, n -> d, offset, min(n, capacity).
            tail.extend(CLAMP_BYTES);
            gas += 44;
        }
        if data == crate::graph::CallInput::Calldata {
            // Preserve the length. Copy the input once above the output.
            tail.extend([0x82, 0x82, 0x82, 0x61, 1, 0, 1, 0x37, 0x90, 0x50, 0x80, 0x61, 1, 0, 1, 0x90]);
            gas += 35;
        }
        tail.extend(&len);
        tail.extend([0x5f, 0x19, 0x82, 0x39]);
        tail.extend(&len);
        tail.extend([0x81, 0x93, 0x90, 0x92]);
        tail.extend(push_bytes(U256::from(addr)));
        tail.extend([0x5f, 0x19, 0xfa]);
        // PureCall.results leaves the scratch pointer on top for the last
        // load. Only swap back to [status, pointer] between higher lanes.
        let (zero, higher) = match lanes {
            [(_, 0), rest @ ..] => (true, rest),
            _ => (false, lanes),
        };
        if higher.is_empty() {
            tail.push(0x90);
            gas += 3;
        }
        for (i, &(_, index)) in higher.iter().rev().enumerate() {
            if i != 0 {
                tail.push(0x90);
                gas += 3;
            }
            tail.push(0x81);
            tail.extend(push_bytes(U256::from(index * 32)));
            tail.extend([1, 0x51, 0x91]);
            gas += 15;
        }
        if zero {
            tail.extend([0x51, 0x90]);
            gas += 6;
        } else {
            tail.push(0x50);
            gas += 2;
        }
        (tail, gas)
    }

    fn node(&mut self, id: usize, ops: &mut Vec<Op>) -> Result<(), String> {
        let r = Some(id as u32);
        // A loop, a call or a hash of whole words may write where the
        // hashes of parts keep theirs. A branch keeps what neither of its
        // sides changed (`build_ops`).
        let op = self.low.ops[id];
        // HashOf and HashPair update the byte-level cache themselves.
        if op.traits().writes.intersects(MemDomain::HASH_SCRATCH | MemDomain::ARRAYS | MemDomain::PRECOMPILE_SCRATCH)
            && !matches!(op, LOp::HashOf(_) | LOp::HashPair(..)) {
            self.held.remove(&self.regions.get(id).copied().unwrap_or(0));
        }
        if let Some(&hash) = self.ahead.get(&(id as u32)) {
            self.old_words(hash as usize, ops);
        }
        for k in 0..self.feeds.len() {
            if self.feeds[k].0.first == id && !self.feeds[k].0.calls.is_empty() {
                self.feed_stores(k, false, ops)?;
            }
        }
        let before = ops.len();
        match self.low.ops[id] {
            // A branch or a loop is not one instruction: `structured` lays it out.
            // A function's results: at the first of them, the call. The
            // arguments on top, the first topmost; then the return address,
            // the entry and JUMP, and the JUMPDEST the function comes back
            // to with its results in the arguments' place, the first topmost.
            LOp::LoopOut(l, _) if self.low.loops[l as usize].count.is_none() => {
                let result = |j: u32| (0..self.low.ops.len()).find(|&i| self.low.ops[i] == LOp::LoopOut(l, j)).map(|i| i as u32);
                let lp = &self.low.loops[l as usize];
                let count = lp.body.outputs.len() as u32;
                if (0..count).filter_map(result).min() == Some(id as u32) {
                    let args: Vec<u32> = lp.init.iter().rev().copied().collect();
                    self.emit(ops, &args, false, false, None, 0x56, 15 + self.fn_gas.get(&l).copied().unwrap_or(0), None);
                    let call = ops.last_mut().expect("just pushed");
                    call.tail = vec![0x61, 0, 0, 0x61, 0, 0, 0x56, 0x5b];
                    call.more = (0..count).rev().map(|j| result(j)).collect::<Option<Vec<_>>>().ok_or("missing call result")?;
                    call.call = Some(TailSite::Call(l));
                    // A function that writes its results where a hash takes
                    // them: the address under the arguments, nothing left.
                    let fed = self.feeds.iter().find_map(|(fed, base)| fed.calls.iter().find(|&&(of, _)| of == l).map(|&(_, part)| base + fed.at[part]));
                    if let Some(address) = fed {
                        call.req.insert(0, IMM | call.imms.len() as u32);
                        call.imms.push(U256::from(address));
                        let results: Vec<u32> = std::mem::take(&mut call.more).into_iter().rev().collect();
                        self.landed.insert(l, results);
                    }
                    // What memory holds outside what the function may write
                    // is still there.
                    match self.fn_writes.get(&l) {
                        Some(writes) => {
                            for held in self.held.values_mut() {
                                for (k, slot) in held.iter_mut().enumerate() {
                                    if writes.iter().any(|&(from, to)| from <= k && k < to) {
                                        *slot = None;
                                    }
                                }
                            }
                        }
                        None => self.held.clear(),
                    }
                }
            }
            LOp::Input(_) | LOp::Const(_) | LOp::Ite(..) | LOp::Var(_) | LOp::LoopOut(..) | LOp::Word(_) | LOp::Num(_) => {}

            LOp::Read(a) => self.emit(ops, &[a], false, false, r, 0x35, 3, None),
            // Each word stored at its place from offset 0, an operation each
            // (`stores`). Then the length and the offset, and KECCAK256: an
            // operation of its own, which takes nothing from the stack, so
            // that a loop may do between the two what it does best on a
            // stack without the words.
            // In a kernel that keeps arrays, from offset 32: the word at 0
            // is what a read past an array's end finds, and stays 0.
            LOp::Hash(count, words) => {
                let first = ops.len();
                let from = MemoryMap::hash_start(self.array_base);
                for i in 0..count as usize {
                    let at = MemoryMap::slot(from, i);
                    // Only whole literal seeds are valid for ordinary hashes.
                    // A seed of HashOf may cover just part of a word.
                    if from == 0 || !matches!(self.low.ops[words[i] as usize], LOp::Num(_))
                        || !self.seeded.contains(&(words[i], at)) {
                        self.emit(ops, &[words[i]], false, false, None, 0x52, 3, Some(U256::from(at)));
                    }
                }
                self.stores.insert(id, (first, ops.len() - first));
                let mut tail = push_bytes(U256::from(MemoryMap::words(count as usize)));
                tail.extend(push_bytes(U256::from(from)));
                tail.push(0x20);
                ops.push(Op { req: vec![], imms: vec![], commutes: false, result: r, tail, gas: 35 + 6 * count as u32 + u32::from(from > 0), wit: None, places: vec![], more: vec![], traits: None, call: None });
            }
            // No instruction: memory comes to hold it, where its hash stores.
            LOp::Sel(..) | LOp::Data(_) => {}
            LOp::HashOf(parts) => self.hash_of(id, parts, None, ops)?,
            LOp::HashPair(parts, at, place) => self.hash_of(id, parts, Some((at, place)), ops)?,
            // Which byte on top of the word.
            LOp::Byte(i, a) => self.emit(ops, &[a, i], false, false, r, 0x1a, 3, None),
            // The two words that stay where the bit does not say otherwise, at 0
            // and at 32; then the word the bit places, at the bit times 32:
            // the checker takes the two nodes memory then holds. Then the hash.
            LOp::HashAt([s, x, _, _, m0, m1]) => {
                if !self.ahead.values().any(|&hash| hash as usize == id) {
                    self.old_words(id, ops);
                }
                self.emit(ops, &[x, s], false, false, None, 0x52, 3, None);
                ops.last_mut().expect("just pushed").wit = Some(m0);
                self.pairs.insert(m0, vec![m1]);
                ops.push(Op { req: vec![], imms: vec![], commutes: false, result: r, tail: vec![0x60, 0x40, 0x5f, 0x20], gas: 47, wit: None, places: vec![], more: vec![], traits: None, call: None });
            }
            LOp::Size => ops.push(Op { req: vec![], imms: vec![], commutes: false, result: r, tail: vec![0x36], gas: 2, wit: None, places: vec![], more: vec![], traits: None, call: None }),
            LOp::Value => ops.push(Op { req: vec![], imms: vec![], commutes: false, result: r, tail: vec![0x34], gas: 2, wit: None, places: vec![], more: vec![], traits: None, call: None }),
            // The counter under another name: no instruction.
            LOp::Turns => ops.push(Op { req: vec![self.ptr], imms: vec![], commutes: false, result: r, tail: vec![], gas: 0, wit: None, places: vec![], more: vec![], traits: None, call: None }),
            // p on top of the word: SUB leaves p minus it.
            LOp::Neg(a) => {
                self.emit(ops, &[a], false, false, r, 0x03, 3, None);
                ops.last_mut().expect("just pushed").req.push(self.p);
            }
            // The same word under another name: no instruction.
            LOp::OfWord(a) => {
                self.emit(ops, &[a], false, false, r, 0, 0, None);
                ops.last_mut().expect("just pushed").tail.clear();
            }
            // The counter, masked into the table, times 32, plus the table's
            // place in memory: the address of this turn's entry.
            LOp::Pick(t, mask) => {
                let mut tail = push_bytes(U256::from(mask));
                tail.extend([0x16, 0x60, 0x05, 0x1b]);
                tail.extend(push2(self.table_base[t as usize])?);
                tail.extend([0x01, 0x51]);
                ops.push(Op { req: vec![self.ptr], imms: vec![], commutes: false, result: r, tail, gas: 21, wit: None, places: vec![], more: vec![], traits: None, call: None });
            }
            LOp::Shr(k, a) => self.emit(ops, &[a], false, false, r, 0x1c, 3, Some(U256::from(k))),
            LOp::Eq(a, b) => self.emit(ops, &[a, b], false, true, r, 0x14, 3, None),
            // LT asks whether the top is below the one under it.
            LOp::Lt(a, b) => self.emit(ops, &[b, a], false, false, r, 0x10, 3, None),
            LOp::IsZero(a) => self.emit(ops, &[a], false, false, r, 0x15, 3, None),
            LOp::And(a, b) => self.emit(ops, &[a, b], false, true, r, 0x16, 3, None),
            LOp::WAdd(a, b) => self.emit(ops, &[a, b], false, true, r, 0x01, 3, None),
            LOp::WMul(a, b) => self.emit(ops, &[a, b], false, true, r, 0x02, 5, None),
            LOp::Or(a, b) => self.emit(ops, &[a, b], false, true, r, 0x17, 3, None),
            LOp::Xor(a, b) => self.emit(ops, &[a, b], false, true, r, 0x18, 3, None),
            // The first operand on top: SUB, DIV and MOD take theirs from there.
            LOp::WSub(a, b) => self.emit(ops, &[b, a], false, false, r, 0x03, 3, None),
            LOp::WDiv(a, b) => self.emit(ops, &[b, a], false, false, r, 0x04, 5, None),
            LOp::WMod(a, b) => self.emit(ops, &[b, a], false, false, r, 0x06, 5, None),
            LOp::Clz(a) => self.emit(ops, &[a], false, false, r, 0x1e, 5, None),
            LOp::Not(a) => self.emit(ops, &[a], false, false, r, 0x19, 3, None),
            LOp::WShl(k, a) => self.emit(ops, &[a], false, false, r, 0x1b, 3, Some(U256::from(k))),
            // The amount of a shift on top of the word it shifts.
            LOp::ShlBy(s, a) => self.emit(ops, &[a, s], false, false, r, 0x1b, 3, None),
            LOp::ShrBy(s, a) => self.emit(ops, &[a, s], false, false, r, 0x1c, 3, None),
            LOp::Sar(s, a) => self.emit(ops, &[a, s], false, false, r, 0x1d, 3, None),
            LOp::SDiv(a, b) => self.emit(ops, &[b, a], false, false, r, 0x05, 5, None),
            LOp::SMod(a, b) => self.emit(ops, &[b, a], false, false, r, 0x07, 5, None),
            LOp::SLt(a, b) => self.emit(ops, &[b, a], false, false, r, 0x12, 3, None),
            // The base on top of the exponent. Its gas grows with the exponent.
            LOp::WExp(a, b) => self.emit(ops, &[b, a], false, false, r, 0x0a, 60, None),
            // The modulus under the two operands.
            LOp::WAddMod(a, b, n) => self.emit(ops, &[n, a, b], false, true, r, 0x08, 8, None),
            LOp::WMulMod(a, b, n) => self.emit(ops, &[n, a, b], false, true, r, 0x09, 8, None),
            LOp::Add(a, b) => self.emit(ops, &[a, b], false, true, r, 0x01, 3, None),
            LOp::AddMod(a, b) => self.emit(ops, &[a, b], true, true, r, 0x08, 8, None),
            LOp::MulMod(a, b) => self.emit(ops, &[a, b], true, true, r, 0x09, 8, None),
            LOp::Mul(a, b) => self.emit(ops, &[a, b], false, true, r, 0x02, 5, None),
            LOp::Shl(1, a) => self.emit(ops, &[a, a], false, true, r, 0x01, 3, None),
            LOp::Shl(k, a) => self.emit(ops, &[a], false, false, r, 0x1b, 3, Some(U256::from(k))),
            LOp::Mod(a) => self.emit(ops, &[a], true, false, r, 0x06, 5, None),
            // An entry of an array, at its address.
            LOp::Rom(t, i, test, off) => {
                let table = self.low.tables.get(t as usize).ok_or("missing ROM table")?;
                let width = rom_width(table);
                let mut tail = Vec::new();
                let mut gas = 27;
                if test {
                    // Keep the flag under the index and zero the index
                    // before scaling. Even MAX cannot wrap into the code.
                    tail.extend(push_bytes(U256::from(table.len())));
                    tail.extend([0x81, 0x10, 0x80, 0x91, 0x02]);
                    gas += 25;
                }
                if width > 1 {
                    tail.extend([0x60, width.ilog2() as u8, 0x1b]);
                    gas += 6;
                }
                // The linker's PUSH2 relocation, then a single entry
                // into the high bytes of a word. Discard its stale tail.
                let site = tail.len();
                tail.extend(push2(0)?);
                tail.extend([0x01, 0x60, width as u8, 0x90]);
                tail.extend(push2(self.rom_scratch)?);
                if self.external_rom {
                    // Reserve PUSH20 before scheduling so all PCs include it.
                    tail.push(0x73);
                    tail.extend([0; 20]);
                    tail.push(0x3c);
                    // PUSH20 + warm access replaces CODECOPY's base cost.
                    // revm accounts for the first cold access per transaction.
                    gas += 100;
                } else {
                    tail.push(0x39);
                }
                tail.extend(push2(self.rom_scratch)?);
                tail.push(0x51);
                if width < 32 {
                    tail.extend([0x60, (256 - width * 8) as u8, 0x1c]);
                    gas += 6;
                }
                if test { tail.push(0x02); }
                self.emit(ops, &[i], false, false, r, 0, gas, None);
                let op = ops.last_mut().ok_or("missing ROM read")?;
                op.tail = tail;
                if self.external_rom {
                    op.relocate(RelocKind::ExternalRom(off), site, op.tail.len() - site);
                } else {
                    op.relocate(RelocKind::RomTable(off), site, op.tail.len() - site);
                }
            }
            LOp::MLoad(a) => self.emit(ops, &[a], false, false, r, 0x51, 3, None),
            // The address on top of the word; then the array's base under
            // the name that what reads the array from here on knows it
            // by, so that it runs after the store: no instruction.
            LOp::MStore(a, v, base) => {
                self.emit(ops, &[v, a], false, false, None, 0x52, 3, None);
                ops.last_mut().expect("just pushed").wit = r;
                self.emit(ops, &[base], false, false, r, 0, 0, None);
                ops.last_mut().expect("just pushed").tail.clear();
            }
            LOp::Base(None) => {
                ops.push(Op { req: vec![], imms: vec![], commutes: false, result: r, tail: push_bytes(U256::from(self.array_base)), gas: 3, wit: None, places: vec![], more: vec![], traits: None, call: None });
            }
            // Where the array before it ends, under another name.
            LOp::Base(Some(end)) => {
                self.emit(ops, &[end], false, false, r, 0, 0, None);
                ops.last_mut().expect("just pushed").tail.clear();
            }
            LOp::Pre(addr, _, data, xs, (base, clear)) => {
                // Schedule the status and every requested word as one operation.
                // The witness names the status first, then words in stack order.
                let projection = |lane| self.low.ops.iter().position(|&op| op == LOp::Pre(addr, lane, data, xs, (base, clear)));
                let (ok, val) = (projection(1), projection(0));
                let lanes: Vec<_> = (2..=9).filter_map(|lane| projection(lane).map(|v| (v as u32, lane - 2))).collect();
                if !ok.is_some_and(|x| self.pairs.contains_key(&(x as u32))) {
                    let words = xs.words();
                    let args = words.iter().copied().rev().chain([base]).collect::<Vec<_>>();
                    if let Some(&(_, last)) = lanes.last() {
                        let flag = ok.ok_or("wide precompile needs a status")? as u32;
                        if val.is_some() || clear { return Err("invalid wide precompile output layout".into()); }
                        let (bytes, gas) = Self::wide_call(addr, data, last, &lanes);
                        let values: Vec<_> = lanes.iter().map(|x| x.0).collect();
                        let mut stack = values.iter().copied().rev();
                        self.emit(ops, &args, false, false, stack.next(), 0, gas, None);
                        let call = ops.last_mut().unwrap();
                        call.tail = bytes;
                        call.more = stack.chain([flag]).collect();
                        call.wit = Some(flag);
                        self.pairs.insert(flag, values);
                    } else {
                        let mut tail = Vec::new();
                        if data == crate::graph::CallInput::Memory {
                            // d off len -> off len d 32 d. Only the result is cleared.
                            tail.extend([0x5f, 0x81, 0x52, 0x60, 32, 0x81, 0x93, 0x90, 0x92]);
                        } else {
                            // d holds the output. Input starts at d+32.
                            if data == crate::graph::CallInput::Calldata {
                                tail.extend([0x90, 0x82, 0x90, 0x82, 0x60, 32, 0x01, 0x37]);
                            } else {
                                for i in 1..=words.len() {
                                    tail.extend([0x90, 0x81]);
                                    tail.extend(push_bytes(U256::from(MemoryMap::words(i))));
                                    tail.extend([0x01, 0x52]);
                                }
                                tail.extend(push_bytes(U256::from(MemoryMap::words(words.len()))));
                                tail.push(0x90);
                            }
                            // A later allocation expects zeros at d. Save d for CODECOPY.
                            if clear { tail.extend([0x90, 0x81]); }
                            // d n -> d+32 n d 32 d. Clear the whole output first.
                            tail.extend([0x5f, 0x81, 0x52, 0x90, 0x60, 32, 0x82, 0x90, 0x91, 0x81, 0x60, 32, 0x01]);
                        }
                        tail.extend(push_bytes(U256::from(addr)));
                        tail.extend([0x5f, 0x19, 0xfa, 0x90, 0x51, 0x90]);
                        let mut gas = crate::lower::pre_cost(data, words.len() as u32, clear);
                        if clear {
                            let count = words.len() as u32 + 1;
                            tail.extend(push_bytes(U256::from(MemoryMap::words(count as usize))));
                            tail.extend([0x5f, 0x19, 0x84, 0x39, 0x91, 0x50, 0x90]);
                        }
                        if ok.is_none() { tail.push(0x50); gas += 2; }
                        if val.is_none() { tail.extend([0x90, 0x50]); gas += 5; }
                        self.emit(ops, &args, false, false, val.map(|v| v as u32), 0, gas, None);
                        let call = ops.last_mut().expect("just pushed");
                        call.tail = tail;
                        call.more = ok.into_iter().map(|x| x as u32).collect();
                        call.wit = ok.or(val).map(|x| x as u32);
                        if let (Some(o), Some(v)) = (ok, val) {
                            self.pairs.insert(o as u32, vec![v as u32]);
                        }
                    }
                }
            }
            // The offset on top of the length. Its gas grows with the
            // length, 6 a word, which the model leaves to the run.
            LOp::Slice(base, off, len, prefix) => {
                // Keep [len, base] below the three copy arguments. No
                // scheduling point can clobber the bytes before the hash.
                let args: Vec<_> = [len, base, off].into_iter().chain(prefix).collect();
                let mut tail = Vec::new();
                if prefix.is_some() { tail.extend([0x82, 0x52]); } // DUP3 MSTORE
                tail.extend([0x82, 0x90, 0x82]); // DUP3 SWAP1 DUP3
                if prefix.is_some() { tail.extend([0x60, 32, 0x01]); }
                tail.push(0x37);
                if prefix.is_some() { tail.extend([0x90, 0x60, 32, 0x01, 0x90]); }
                tail.push(0x20);
                self.emit(ops, &args, false, false, r, 0, crate::lower::slice_cost(prefix), None);
                ops.last_mut().expect("just pushed").tail = tail;
            }
            LOp::HashPrefix(a, len, count) => {
                // PrefixHash.program clamps count before scaling it to bytes.
                self.emit(ops, &[a, len, count], false, false, r, 0, 70, None);
                ops.last_mut().unwrap().tail = vec![0x81, 0x81, 0x10, 0x90, 0x82, 0x03, 0x02, 0x90, 0x03, 0x60, 5, 0x1b, 0x90, 0x20];
            }
            LOp::HashMem(a, len) => self.emit(ops, &[len, a], false, false, r, 0x20, 30, None),
            // The place on top of the offset on top of the length; then
            // the base under its new name, as after a store. Its gas
            // grows with the length, 3 a word, which the model leaves
            // to the run.
            LOp::PackLow(src, bytes, dst, w) => {
                self.emit(ops, &[dst, src, bytes], false, false, r, 0, 124, None);
                if !(1..32).contains(&w) { return Err("invalid packed word width".into()); }
                let op = ops.last_mut().ok_or("missing packed hash")?;
                op.tail = pack_low(w).to_vec();
                op.relocate(RelocKind::PackLow, 0, op.tail.len());
            }
            LOp::Fill(cursor, count, value) => {
                // Seed the header, propagate it by copying one word forward,
                // then install the length. CALL_COPY skips zero-length inputs.
                self.emit(ops, &[cursor, count, value], false, false, r, 0, 213, None);
                let op = ops.last_mut().ok_or("missing array fill")?;
                let tail = &mut op.tail;
                *tail = vec![0x82, 0x52, 0x81, 0x60, 32, 0x01, 0x82, 0x82, 0x60, 5, 0x1b];
                let site = tail.len();
                // A frame object must be deployable without a shared routine.
                let (kind, copy): (_, &[u8]) = if self.runs.is_none() {
                    op.gas -= 36; // call, two JUMPDESTs, four SWAPs and return
                    (RelocKind::CopyWords, &COPY_WORDS)
                } else {
                    (RelocKind::CallCopy, &CALL_COPY)
                };
                tail.extend(copy);
                tail.extend([0x91, 0x52]);
                op.relocate(kind, site, copy.len());
            }
            LOp::Reserve(cursor, count) => {
                // n :: header. Write the length, then clear the payload
                // from beyond the code, even on a reused, dirty back edge.
                self.emit(ops, &[cursor, count], false, false, r, 0, 38, None);
                ops.last_mut().unwrap().tail = vec![
                    0x80, 0x82, 0x52, 0x60, 5, 0x1b, 0x90, 0x60, 32, 0x01,
                    0x90, 0x5f, 0x19, 0x82, 0x39,
                ];
            }
            // A one-gas identity gives the checker an instruction boundary
            // at which to relabel the stored word using the index proof.
            LOp::Forward(value, _) => {
                self.emit(ops, &[value], false, false, r, 0x5b, 1, None);
                ops.last_mut().unwrap().wit = r;
            }
            LOp::After(value, effect) => {
                self.emit(ops, &[value, effect], false, false, r, 0x50, 2, None);
            }
            LOp::JoinLen(c, x, y) | LOp::JoinCopy(c, x, y, ..) => {
                // y :: c :: x -> x + (y - x) * iszero(c). In a copy the
                // selected address sits directly over bytes :: dst.
                let mut tail = ARRAY_SELECT.to_vec();
                if let LOp::JoinCopy(_, _, _, bytes, dst) = self.low.ops[id] {
                    self.emit(ops, &[dst, bytes, x, c, y], false, false, r, 0, 29, None);
                    tail.extend([0x82, 0x5e]);
                } else {
                    self.emit(ops, &[x, c, y], false, false, r, 0, 23, None);
                }
                ops.last_mut().unwrap().tail = tail;
            }
            LOp::MemCopy(src, bytes, dst) => {
                // bytes :: src :: dst → dst :: src :: bytes :: dst.
                // Charge the variable word component at the actual copy PC.
                self.emit(ops, &[dst, src, bytes], false, false, r, 0, 9, None);
                ops.last_mut().unwrap().tail = vec![0x90, 0x82, 0x5e];
            }
            LOp::CdCopy(off, len, base) => {
                self.emit(ops, &[len, off, base], false, false, None, 0x37, 3, None);
                ops.last_mut().expect("just pushed").wit = r;
                self.emit(ops, &[base], false, false, r, 0, 0, None);
                ops.last_mut().expect("just pushed").tail.clear();
            }
        }
        for instruction in &mut ops[before..] {
            if instruction.result == r {
                instruction.traits = Some(op.traits());
            }
        }
        // The checker takes a node for each of these: an addition or a product,
        // and the reduction of a raw calldata word.
        let asks = match self.low.ops[id] {
            LOp::Add(..) | LOp::AddMod(..) | LOp::MulMod(..) | LOp::Mul(..) | LOp::Shl(1, _) => true,
            LOp::Neg(_) | LOp::Shr(..) | LOp::Eq(..) | LOp::Lt(..) | LOp::IsZero(_) | LOp::And(..) | LOp::Pick(..) => true,
            LOp::Read(_) | LOp::Size | LOp::Value | LOp::Hash(..) | LOp::HashAt(_) => true,
            LOp::WAdd(..) | LOp::WSub(..) | LOp::WMul(..) | LOp::WDiv(..) | LOp::WMod(..) => true,
            LOp::Or(..) | LOp::Xor(..) | LOp::Not(_) | LOp::Clz(_) | LOp::WShl(..) | LOp::WAddMod(..) | LOp::WMulMod(..) => true,
            LOp::ShlBy(..) | LOp::ShrBy(..) | LOp::Sar(..) | LOp::SDiv(..) | LOp::SMod(..) | LOp::SLt(..) | LOp::WExp(..) => true,
            LOp::Mod(_) | LOp::Byte(..) | LOp::Rom(..) | LOp::MLoad(_) | LOp::JoinLen(..) | LOp::JoinCopy(..) | LOp::MemCopy(..) | LOp::Slice(..) | LOp::HashPrefix(..) | LOp::HashMem(..) => true,
            _ => false,
        };
        if asks && ops.len() > before {
            ops.last_mut().expect("just pushed").wit = r;
        }
        // A value kept in memory goes there as soon as it is computed.
        if let Some(&at) = self.spilled.get(&(id as u32)) {
            let mut tail = push_bytes(U256::from(at));
            tail.push(0x52);
            ops.push(Op { req: vec![id as u32], imms: vec![], commutes: false, result: None, tail, gas: 6, wit: None, places: vec![], more: vec![], traits: None, call: None });
        }
        Ok(())
    }

    /// Whether the operations of node `id` write memory that a hash takes
    /// its bytes from, or read it: a hash, a call, a loop, the stores made
    /// ahead of a hash.
    pub(crate) fn writes(&self, id: usize) -> bool {
        self.low.ops[id].traits().touches(MemDomain::HASH_SCRATCH)
            || self.ahead.contains_key(&(id as u32))
            || self.feeds.iter().any(|(fed, _)| fed.first == id)
    }

    /// Whether node `id` is a hash given memory of its own that no call
    /// writes into (`apart_hashes`), and whether node `at` may write
    /// there: a call of a function that may, or of one not known. A loop
    /// laid out here and another hash write elsewhere.
    pub(crate) fn apart(&self, id: usize) -> Option<(usize, usize)> {
        self.feeds.iter().find(|(fed, _)| fed.hash == id && fed.calls.is_empty()).map(|(fed, base)| (*base, base + fed.size))
    }

    pub(crate) fn writes_in(&self, at: usize, (from, to): (usize, usize)) -> bool {
        if !self.low.ops[at].traits().writes.intersects(MemDomain::HASH_SCRATCH) {
            return false;
        }
        match self.low.ops[at] {
            LOp::LoopOut(l, _) if self.low.loops[l as usize].count.is_none() => {
                self.fn_writes.get(&l).is_none_or(|writes| writes.iter().any(|&(a, b)| a < to && from < b))
            }
            _ => false,
        }
    }

    fn outputs(&mut self, ops: &mut Vec<Op>) {
        for (word, &o) in self.low.outputs.iter().enumerate() {
            self.emit(ops, &[o], false, false, None, 0x52, 3, Some(U256::from(MemoryMap::words(word))));
        }
    }
}

/// Linked list of emitted chunks, shared between search states.
struct Chunk {
    /// Leading scheduler moves. Never rewrite a witnessed memory
    /// operation, a compound tail or a relocation as scratch access.
    moves: usize,
    prev: Option<Rc<Chunk>>,
    bytes: Vec<u8>,
    wit: Option<u32>,
    call: Option<TailSite>,
}

#[derive(Clone)]
struct State {
    stack: Vec<u32>,
    cost: u32,
    code: Option<Rc<Chunk>>,
    /// The values kept in memory, each with its place, in the order of
    /// the values: a place is the number of a word from `Options::kept_from`.
    mem: Vec<(u32, u16)>,
    /// How many places this path has used at once, at most.
    top: u16,
}

impl State {
    fn byte_len(&self) -> usize {
        let mut len = 0;
        let mut cursor = self.code.as_deref();
        while let Some(chunk) = cursor {
            len += chunk.bytes.len();
            cursor = chunk.prev.as_deref();
        }
        len
    }

    fn bytes(&self) -> Vec<u8> {
        let mut chunks = Vec::new();
        let mut cursor = self.code.clone();
        while let Some(chunk) = cursor {
            chunks.push(chunk.bytes.clone());
            cursor = chunk.prev.clone();
        }
        chunks.into_iter().rev().flatten().collect()
    }

    /// The pieces of code along this path, in order: the bytes of each
    /// operation with the moves before it, the node the checker takes for
    /// it, and the function it calls.
    fn chunks(&self) -> Vec<&Chunk> {
        let mut out = Vec::new();
        let mut cursor = self.code.as_deref();
        while let Some(chunk) = cursor {
            out.push(chunk);
            cursor = chunk.prev.as_deref();
        }
        out.reverse();
        out
    }

}

fn matches(stack: &[u32], op: &Op) -> bool {
    let k = op.req.len();
    if stack.len() < k {
        return false;
    }
    let top = &stack[stack.len() - k..];
    if top == &op.req[..] {
        return true;
    }
    op.commutes && k >= 2 && top[..k - 2] == op.req[..k - 2] && top[k - 2] == op.req[k - 1] && top[k - 1] == op.req[k - 2]
}

/// Consuming the operands must leave a copy of every value still needed
/// later, on the stack or in memory, and no immediate.
fn legal(stack: &[u32], op: &Op, need: &[u32], mem: &[(u32, u16)]) -> bool {
    let rest = &stack[..stack.len() - op.req.len()];
    if rest.iter().any(|s| s & IMM != 0) {
        return false;
    }
    op.values().all(|v| {
        let used = op.req.iter().filter(|&&r| r == v).count() as u32;
        need[v as usize] == used || rest.contains(&v) || mem.iter().any(|&(kept, _)| kept == v)
    })
}

/// A copy may be dropped when nothing reads the value any more, or another copy exists.
fn droppable(stack: &[u32], need: &[u32]) -> bool {
    stack.last().is_some_and(|&top| top & IMM == 0 && (need[top as usize] == 0 || stack.iter().filter(|&&s| s == top).count() >= 2))
}

thread_local! {
    static SEARCH: RefCell<search::Search> = RefCell::default();
}

/// Maximum breadth-first arena before trying direct operand placement.
const MOVE_LAYOUTS: usize = 100_000;

/// What a deep search is asked: all of what it reads.
type Asked = (bool, Vec<u32>, Vec<u32>, Vec<U256>, Vec<Option<usize>>, Vec<u32>, Vec<bool>, Vec<(u32, u16)>, [u64; 7]);

thread_local! {
    /// The deep searches made, each with what it found. A kernel is built
    /// again for each layout of a loop that is tried, and what leads to
    /// the loops before it is then asked again, the same: the search for
    /// the state a loop starts from is most of such a build. A deep
    /// search is not counted as work, so an answer kept changes no build.
    static DEEP: RefCell<HashMap<Asked, Vec<(Vec<u32>, u32, Vec<u8>)>>> = RefCell::new(HashMap::new());
}

/// Every way found to arrange the operands of `op` within the move budget:
/// (stack before the operation executes, cost of the moves, their bytes).
fn arrangements(start: &[u32], op: &Op, need: &[u32], dup_ok: &[bool], opt: &Options, deep: bool, mem: &[(u32, u16)]) -> Vec<(Vec<u32>, u32, Vec<u8>)> {
    if deep && opt.max_moves < 4 && opt.array_base > 0 {
        return swapped_up(start, op, need, opt, mem).into_iter().collect();
    }
    if deep && !op.is_call() && start.len() > 17 && op.req.len() >= 6 {
        // Bring last uses into the accessible suffix before pushing
        // literals and duplicates, which may bury them below SWAP16.
        let mut target = start.to_vec();
        let first = start.len() - 17;
        target[first..].sort_by_key(|v| op.req.contains(v));
        if let Some((stack, spent, mut code)) = structured::restore_order(start, &target) {
            if let Some((end, more, bytes)) = swapped_up(&stack, op, need, opt, mem) {
                code.extend(bytes);
                return vec![(end, spent + more, code)];
            }
        }
    }
    if deep && !op.is_call() && op.req.len() > 10 {
        if let Some(plan) = swapped_up(start, op, need, opt, mem) {
            return vec![plan];
        }
    }
    if !deep || op.is_call() {
        return arrangements_new(start, op, need, dup_ok, opt, deep, mem);
    }
    let numbers = [opt.max_moves as u64, opt.slack as u64, if opt.objects { u64::MAX } else { opt.runs }, opt.kept_from as u64, opt.places as u64, opt.reach as u64, opt.max_swap as u64];
    let asked: Asked = (op.commutes, start.to_vec(), op.req.clone(), op.imms.clone(), op.places.clone(), need.to_vec(), dup_ok.to_vec(), mem.to_vec(), numbers);
    if let Some(found) = DEEP.with(|deep| deep.borrow().get(&asked).cloned()) {
        return found;
    }
    let found = arrangements_new(start, op, need, dup_ok, opt, deep, mem);
    DEEP.with(|deep| deep.borrow_mut().insert(asked, found.clone()));
    found
}

/// The search itself.
fn arrangements_new(start: &[u32], op: &Op, need: &[u32], dup_ok: &[bool], opt: &Options, deep: bool, mem: &[(u32, u16)]) -> Vec<(Vec<u32>, u32, Vec<u8>)> {
    // For a wide call, compare copying every operand with moving
    // last uses into place. Avoid enumerating full stack permutations.
    if (op.is_call() || !op.more.is_empty()) && op.req.len() > 4 {
        let moved = swapped_up(start, op, need, opt, mem);
        let (mut stack, mut cost, mut bytes) = (start.to_vec(), 0u32, Vec::new());
        let direct = op.req.iter().all(|&r| {
            if r & IMM != 0 {
                let k = (r & !IMM) as usize;
                let (push, gas) = match op.places.get(k).copied().flatten() {
                    Some(at) => ([push_bytes(U256::from(at)), vec![0x51]].concat(), if at == 0 { 5 } else { 6 }),
                    None => push_const(op.imms[k], (!opt.objects).then_some(opt.runs)),
                };
                bytes.extend(push);
                cost += gas;
            } else {
                let Some(at) = stack.iter().rposition(|&s| s == r).filter(|_| dup_ok[r as usize]) else { return false };
                let depth = stack.len() - at;
                if depth > 16 {
                    return false;
                }
                bytes.push(0x7f + depth as u8);
                cost += 3;
            }
            stack.push(r);
            true
        });
        if direct && legal(&stack, op, need, mem) {
            // Charge the direct plan for copies that have to be popped.
            let cleanup = op.values().filter(|&v| need[v as usize] == 1).count() as u32;
            return vec![moved.filter(|p| p.1 <= cost + 2 * cleanup).unwrap_or((stack, cost, bytes))];
        }
        if let Some(plan) = moved { return vec![plan]; }
    }
    // A wide permutation that the direct planners could not construct
    // cannot be searched exhaustively. Let the frame spiller rebuild it.
    if op.req.len() > 16 { return vec![]; }
    SEARCH.with_borrow_mut(|nodes| search_moves(nodes, start, op, need, dup_ok, opt, deep, mem))
}

fn search_moves(nodes: &mut search::Search, start: &[u32], op: &Op, need: &[u32], dup_ok: &[bool], opt: &Options, deep: bool, mem: &[(u32, u16)]) -> Vec<(Vec<u32>, u32, Vec<u8>)> {
    nodes.reset(start);
    let mut stack = Vec::new();
    let mut frontier = 0..1;
    let mut goals = Vec::new();
    // Encode each possible load once, in the same order as its moves.
    let mut loads = Vec::new();
    for (k, imm) in op.imms.iter().enumerate() {
        let (bytes, gas) = match op.places.get(k).copied().flatten() {
            Some(at) => ([push_bytes(U256::from(at)), vec![0x51]].concat(), if at == 0 { 5 } else { 6 }),
            None => push_const(*imm, (!opt.objects).then_some(opt.runs)),
        };
        loads.push((IMM | k as u32, 1, gas, bytes));
    }
    for &(v, place) in mem {
        let takes = op.req.iter().filter(|&&r| r == v).count();
        if takes > 0 {
            let mut bytes = push_bytes(U256::from(MemoryMap::slot(opt.kept_from, place as usize)));
            let gas = if bytes[0] == 0x5f { 5 } else { 6 };
            bytes.push(0x51);
            loads.push((v, takes, gas, bytes));
        }
    }
    // A call takes all its arguments at once, in the function's order: the
    // search goes as deep as that may take, where nothing is found sooner.
    let deepest = if op.is_call() || deep { opt.max_moves.max(2 * op.req.len() + 2).min(10) } else { opt.max_moves };
    let mut last = deepest;
    for depth in 0..=deepest {
        if depth > last {
            break;
        }
        let next = nodes.len();
        for at in frontier {
            let Some((current, cost)) = nodes.get(at) else { continue };
            stack.clear();
            stack.extend_from_slice(current);
            if matches(&stack, op) && legal(&stack, op, need, mem) {
                goals.push(at);
                last = last.min(depth + opt.slack);
                continue;
            }
            // A single breadth-first layer can multiply the arena several
            // times over. Finish checking queued layouts at the budget,
            // but stop adding successors even after finding a first goal.
            if depth >= last || nodes.len() >= MOVE_LAYOUTS {
                continue;
            }
            let len = stack.len();
            for (k, &(slot, takes, gas, _)) in loads.iter().enumerate() {
                if stack.iter().filter(|&&s| s == slot).take(takes).count() < takes {
                    stack.push(slot);
                    nodes.visit(&stack, at, cost + gas, 256 + k, true);
                    stack.pop();
                }
            }
            for j in 1..=len.min(16) {
                let slot = stack[len - j];
                if slot & IMM == 0 && dup_ok[slot as usize] {
                    stack.push(slot);
                    nodes.visit(&stack, at, cost + 3, 0x7f + j, true);
                    stack.pop();
                }
            }
            // Where values go to memory the stack is kept as long as a
            // SWAP reaches, and a value read for the last time lies
            // anywhere in it: a swap to any depth brings it up, where a
            // copy would leave it to be dropped.
            let max_swap = if opt.places > 0 { opt.reach.max(opt.max_swap) } else { opt.max_swap };
            for j in 1..=max_swap.min(len.saturating_sub(1)) {
                // Past the depth of the search as given, only to bring up
                // what the operation reads.
                if j > opt.max_swap && !op.req.contains(&stack[len - 1 - j]) {
                    continue;
                }
                if stack[len - 1] != stack[len - 1 - j] {
                    stack.swap(len - 1, len - 1 - j);
                    nodes.visit(&stack, at, cost + 3, 0x8f + j, true);
                    stack.swap(len - 1, len - 1 - j);
                }
            }
            if droppable(&stack, need) {
                nodes.visit(&stack[..len - 1], at, cost + 2, 0x50, true);
            }
        }
        frontier = next..nodes.len();
        if frontier.is_empty() {
            break;
        }
    }
    // A search that went deep where the first found nothing is not counted:
    // what a build is given to try next stays what it was.
    if !deep {
        WORK.with(|work| work.set(work.get() + nodes.len() as u64));
    }
    if (deep || nodes.len() >= MOVE_LAYOUTS || opt.array_base > 0 && opt.max_moves < 4) && goals.is_empty() {
        return swapped_up(start, op, need, opt, mem).into_iter().collect();
    }
    goals.into_iter().map(|at| nodes.result(at, &loads)).collect()
}

/// Arrange last uses before pushing the trailing constants and copies.
/// Keep the original strategy available when a later DUP would be too deep.
fn swapped_up(start: &[u32], op: &Op, need: &[u32], opt: &Options, mem: &[(u32, u16)]) -> Option<(Vec<u32>, u32, Vec<u8>)> {
    let plan = swapped_up_order(start, op, need, opt, mem);
    let n = op.req.len();
    if !op.commutes || n < 2 || op.req[n-2] == op.req[n-1] || matches!(plan, Some((_, 0, _))) {
        return plan;
    }
    // The split between dying operands and trailing copies depends on
    // their order. Reverse only the top pair, never a modulus below it.
    let mut other = op.clone();
    other.req.swap(n-2, n-1);
    plan.into_iter().chain(swapped_up_order(start, &other, need, opt, mem)).min_by_key(|p| p.1)
}

fn swapped_up_order(start: &[u32], op: &Op, need: &[u32], opt: &Options, mem: &[(u32, u16)]) -> Option<(Vec<u32>, u32, Vec<u8>)> {
    let spare = |v: u32| usize::from(v & IMM == 0 && !mem.iter().any(|&(x, _)| x == v)
        && need[v as usize] as usize > op.req.iter().filter(|&&x| x == v).count());
    let split = op.req.iter().enumerate().rfind(|&(i, &v)| {
        start.iter().filter(|&&x| x == v).count() > spare(v) + op.req[..i].iter().filter(|&&x| x == v).count()
    }).map_or(0, |(i, _)| i + 1);
    let push = |stack: &mut Vec<u32>, bytes: &mut Vec<u8>, v: u32| -> Option<u32> {
        let cost;
        if v & IMM != 0 {
            let slot = (v & !IMM) as usize;
            let (push, gas) = match op.places.get(slot).copied().flatten() {
                Some(place) => ([push_bytes(U256::from(place)), vec![0x51]].concat(), if place == 0 { 5 } else { 6 }),
                None => push_const(op.imms[slot], (!opt.objects).then_some(opt.runs)),
            };
            bytes.extend(push);
            cost = gas;
        } else if let Some(pos) = stack.iter().rposition(|&s| s == v) {
            let depth = stack.len() - pos;
            if depth > 16 { return None; }
            bytes.push(0x7f + depth as u8);
            cost = 3;
        } else {
            let slot = mem.iter().find(|e| e.0 == v)?.1;
            let addr = MemoryMap::slot(opt.kept_from, slot as usize);
            bytes.extend(push_bytes(U256::from(addr)));
            bytes.push(0x51);
            cost = if addr == 0 { 5 } else { 6 };
        }
        stack.push(v);
        Some(cost)
    };
    let attempt = |k: usize| {
        let (mut stack, mut bytes, mut cost) = (start.to_vec(), Vec::new(), 0u32);
        for (at, &v) in op.req[..k].iter().enumerate() {
            if op.req[..at].contains(&v) { continue; }
            let wanted = op.req[..k].iter().filter(|&&r| r == v).count() + spare(v);
            while stack.iter().filter(|&&s| s == v).count() < wanted {
                cost += push(&mut stack, &mut bytes, v)?;
            }
        }
        let len = stack.len();
        // A parked prefix below the accessible suffix needs no swaps.
        if len < k || k > 17 {
            return None;
        }
        for (at, &v) in (len - k..len).zip(&op.req) {
            // The top two operands may already be in the other legal
            // order. For modular arithmetic the modulus stays below both.
            if k == op.req.len() && op.commutes && at + 2 == len && matches(&stack, op) {
                break;
            }
            if stack[at] == v {
                continue;
            }
            // The copy nearest the top that is in no place already filled.
            let from = (0..len).rev().find(|&i| stack[i] == v && !(len - k..at).contains(&i))?;
            if len - from > 17 {
                return None;
            }
            for other in [from, at] {
                if other != len - 1 {
                    stack.swap(len - 1, other);
                    bytes.push(0x8f + (len - 1 - other) as u8);
                    cost += 3;
                }
            }
        }
        for &v in &op.req[k..] {
            cost += push(&mut stack, &mut bytes, v)?;
        }
        (matches(&stack, op) && legal(&stack, op, need, mem)).then_some((stack, cost, bytes))
    };
    let full = op.req.len();
    let plan = attempt(split);
    if split == full || split == 0 && plan.is_some() { return plan; }
    plan.into_iter().chain(attempt(full)).min_by_key(|p| p.1)
}

/// Swaps and pops that bring the stack to a layout accepted by `done`: the
/// cheapest, or where that search is too wide, first every copy nothing reads
/// dropped one at a time and then the cheapest from there.
fn settle(start: &[u32], need: &[u32], done: impl Fn(&[u32]) -> bool) -> Option<(Vec<u32>, u32, Vec<u8>)> {
    // A wide frontier of interchangeable dead slots is expensive. Try a
    // short joint search before clearing those slots and searching again.
    let (stack, cost, mut bytes) = cleared(start, need);
    let budget = if cost == 0 { 400_000 } else { 24_000 };
    if let Some(found) = settle_search(start, need, &done, budget) {
        return Some(found);
    }
    // Nothing to drop: the same search again, which found nothing.
    if cost == 0 {
        return None;
    }
    let (stack, more, rest) = settle_search(&stack, need, &done, 400_000)?;
    bytes.extend(rest);
    Some((stack, cost + more, bytes))
}

/// `start` with every copy nothing reads dropped, one at a time: the
/// stack left, what the swaps and pops cost, and their bytes.
fn cleared(start: &[u32], need: &[u32]) -> (Vec<u32>, u32, Vec<u8>) {
    let (mut stack, mut cost, mut bytes) = (start.to_vec(), 0, Vec::new());
    loop {
        let dead = |at: usize| {
            let v = stack[at];
            v & IMM == 0 && (need[v as usize] == 0 || stack[..at].contains(&v))
        };
        // The shallowest such copy, within reach of a SWAP.
        let Some(depth) = (0..stack.len().min(17)).find(|&depth| dead(stack.len() - 1 - depth)) else { break };
        if depth > 0 {
            let top = stack.len() - 1;
            stack.swap(top, top - depth);
            bytes.push(0x8f + depth as u8);
            cost += 3;
        }
        stack.pop();
        bytes.push(0x50);
        cost += 2;
    }
    (stack, cost, bytes)
}

/// `cleared`, toward a layout the stack is to come to: where the value
/// on top is read later and the place it has in `layout` is now held
/// by a copy nothing reads, the two are swapped and the copy dropped,
/// so that the value lies where it is wanted for the one swap that
/// dropping the copy takes anyway. A value a side of a branch computes
/// for a word the other side leaves as it was comes so into the word's
/// place. Else the shallowest such copy is dropped, as in `cleared`.
fn cleared_toward(start: &[u32], need: &[u32], layout: &[u32]) -> (Vec<u32>, u32, Vec<u8>) {
    let (mut stack, mut cost, mut bytes) = (start.to_vec(), 0, Vec::new());
    loop {
        let dead = |at: usize| {
            let v = stack[at];
            v & IMM == 0 && (need[v as usize] == 0 || stack[..at].contains(&v))
        };
        let len = stack.len();
        // The stack beside the layout, from the bottom: a value that
        // stays lies where the layout has it; a copy nothing reads
        // holds the place of the layout's next value where that one
        // lies above it, and is else only in the way.
        let (mut wanted, mut next) = (vec![None; len], 0);
        for at in 0..len {
            let Some(&want) = layout.get(next) else { break };
            if stack[at] == want && !dead(at) {
                next += 1;
            } else if dead(at) {
                if (at + 1..len).any(|above| stack[above] == want && !dead(above)) {
                    wanted[at] = Some(want);
                    next += 1;
                }
            } else {
                break;
            }
        }
        let home = (1..len.min(17)).find(|&depth| !dead(len - 1) && wanted[len - 1 - depth] == Some(stack[len - 1]));
        let Some(depth) = home.or_else(|| (0..len.min(17)).find(|&depth| dead(len - 1 - depth))) else { break };
        if depth > 0 {
            stack.swap(len - 1, len - 1 - depth);
            bytes.push(0x8f + depth as u8);
            cost += 3;
        }
        stack.pop();
        bytes.push(0x50);
        cost += 2;
    }
    (stack, cost, bytes)
}

fn settle_search(start: &[u32], need: &[u32], done: &impl Fn(&[u32]) -> bool, budget: usize) -> Option<(Vec<u32>, u32, Vec<u8>)> {
    let mut nodes = search::Search::default();
    nodes.reset(start);
    let mut stack = Vec::new();
    let mut at = 0;
    while at < nodes.len() && nodes.len() < budget {
        let (current, cost) = nodes.get(at).unwrap();
        if done(current) {
            return Some(nodes.result(at, &[]));
        }
        stack.clear();
        stack.extend_from_slice(current);
        let len = stack.len();
        if droppable(&stack, need) {
            nodes.visit(&stack[..len - 1], at, cost + 2, 0x50, false);
        }
        for j in 1..=16.min(len.saturating_sub(1)) {
            if stack[len - 1] != stack[len - 1 - j] {
                stack.swap(len - 1, len - 1 - j);
                nodes.visit(&stack, at, cost + 3, 0x8f + j, false);
                stack.swap(len - 1, len - 1 - j);
            }
        }
        at += 1;
    }
    None
}

/// Before `op`, a stack longer than `Options::places` sends away what it
/// can of the slots a SWAP reaches that `op` does not read, until it is
/// not: a copy nothing reads is dropped, and else the value whose next
/// read (`next`) is furthest ahead is stored at the lowest place free.
/// So what the operations soon read stays within a DUP's reach.
fn evict(mut state: State, op: &Op, need: &[u32], next: &dyn Fn(u32) -> usize, opt: &Options) -> Result<State, LayoutError> {
    let (mut cost, mut bytes) = (0, Vec::new());
    while state.stack.len() > opt.places {
        let len = state.stack.len();
        let free = |at: usize| state.stack[at] & IMM == 0 && !op.req.contains(&state.stack[at]);
        let kept = |v: u32| state.mem.iter().any(|&(k, _)| k == v);
        let dead = |at: usize| {
            let v = state.stack[at];
            need[v as usize] == 0 || state.stack[..at].contains(&v) || kept(v)
        };
        let reach = (0..len.min(17)).map(|depth| len - 1 - depth).filter(|&at| free(at));
        let gone = reach.clone().find(|&at| dead(at));
        let Some(at) = gone.or_else(|| reach.max_by_key(|&at| (next(state.stack[at]), at))) else { break };
        if at < len - 1 {
            state.stack.swap(at, len - 1);
            bytes.push(0x8f + (len - 1 - at) as u8);
            cost += 3;
        }
        let v = state.stack.pop().expect("the stack is longer than none");
        if gone.is_some() {
            bytes.push(0x50);
            cost += 2;
            continue;
        }
        let place = (0..u16::MAX).find(|place| state.mem.iter().all(|&(_, taken)| taken != *place))
            .ok_or_else(|| LayoutError::StackDepth("spill slot limit exceeded".into()))?;
        let push = push_bytes(U256::from(MemoryMap::slot(opt.kept_from, place as usize)));
        cost += if push[0] == 0x5f { 5 } else { 6 };
        bytes.extend(push);
        bytes.push(0x52);
        state.mem.push((v, place));
        state.mem.sort();
        state.top = state.top.max(place + 1);
    }
    if !bytes.is_empty() {
        state.cost += cost;
        state.code = Some(Rc::new(Chunk { moves: bytes.len(), prev: state.code.take(), bytes, wit: None, call: None }));
    }
    Ok(state)
}

/// Estimated future cost of what is on the stack: copies nothing will read.
fn debt(stack: &[u32], need: &[u32], soon: &[u32]) -> u32 {
    let mut left: HashMap<u32, u32> = HashMap::new();
    let mut debt = 0;
    for (depth, &slot) in stack.iter().rev().enumerate() {
        let seen = left.entry(slot).or_insert(need[slot as usize]);
        if *seen == 0 {
            debt += if depth == 0 { 2 } else { 5 };
        } else {
            *seen -= 1;
        }
    }
    for &v in soon {
        if stack.contains(&v) && !stack.iter().rev().take(16).any(|&s| s == v) {
            debt += 100_000;
        }
    }
    debt
}

/// Estimate one move at the next instruction. A ready operand pair
/// costs nothing in either legal orientation, but a last copy still
/// needed afterwards must be duplicated. A top dead slot can be popped.
fn next_move(stack: &[u32], op: &Op, need: &[u32], mem: &[(u32, u16)]) -> u32 {
    if matches(stack, op) && legal(stack, op, need, mem) {
        0
    } else if droppable(stack, need) {
        // The POP is already charged in debt.
        0
    } else if op.imms.contains(&U256::ZERO) {
        2
    } else {
        3
    }
}

/// Schedule `ops` from every state in `beam`. `need` counts the reads still ahead
/// of each value and is advanced past `ops`.
fn run(ops: &[Op], beam: Vec<State>, need: &mut Vec<u32>, p: u32, opt: &Options) -> Result<Vec<State>, String> {
    run_with(ops, beam, need, p, opt, false).map_err(String::from)
}

/// With `tidy`, an operand nothing reads afterwards is moved and never
/// copied, so that no dead copy of it stays on the stack: for where what is
/// left under the operands cannot be popped later.
fn run_with(ops: &[Op], mut beam: Vec<State>, need: &mut Vec<u32>, p: u32, opt: &Options, tidy: bool) -> Result<Vec<State>, LayoutError> {
    if opt.beam == 0 || beam.is_empty() { return Err("empty scheduling beam".into()); }
    if opt.pressure && ops.len() >= 3 {
        // The pressure scheduler has a string API and calls back into this
        // beam with pressure off. Recover its category at that boundary.
        return schedule::schedule(ops, beam, need, p, opt, tidy).map_err(|why| {
            if work_done() > opt.limit { LayoutError::BudgetExceeded(why) }
            else { LayoutError::StackDepth(why) }
        });
    }
    // Where each value is read, for what is sent to memory.
    let mut reads: HashMap<u32, Vec<usize>> = HashMap::new();
    if opt.places > 0 {
        for (i, op) in ops.iter().enumerate() {
            op.values().for_each(|v| reads.entry(v).or_default().push(i));
        }
    }
    for (i, op) in ops.iter().enumerate() {
        if WORK.with(|work| work.get()) > opt.limit {
            return Err(LayoutError::BudgetExceeded("past the limit on its work".into()));
        }
        // Operands of this operation may be copied; p may also be placed ahead of time.
        let mut dup_ok = vec![false; need.len()];
        for v in op.values() {
            let used = op.req.iter().filter(|&&r| r == v).count() as u32;
            // An operation that takes a value twice needs its copy.
            dup_ok[v as usize] = !tidy || need[v as usize] > used || used > 1;
        }
        if ops[i..ops.len().min((i + 1).saturating_add(opt.lookahead))].iter().any(|o| o.req.contains(&p)) {
            dup_ok[p as usize] = true;
        }
        let soon: Vec<u32> = ops.get(i + 1).map(|o| o.values().collect()).unwrap_or_default();

        // With `strict`, the arrangements that copy no value read for the
        // last time come first, then those of the search as given. Not for
        // a call of many arguments, whose search without a copy goes as
        // deep as a call's may.
        let strict = (opt.strict && !tidy && !(op.is_call() && op.req.len() > 4)).then(|| {
            let mut strict = dup_ok.clone();
            for v in op.values().filter(|&v| v != p) {
                let used = op.req.iter().filter(|&&r| r == v).count() as u32;
                strict[v as usize] = need[v as usize] > used || used > 1;
            }
            strict
        });
        let strict = strict.filter(|strict| *strict != dup_ok);

        if opt.places > 0 {
            let next = |v: u32| reads.get(&v).and_then(|at| at.iter().copied().find(|&at| at > i)).unwrap_or(usize::MAX);
            beam = beam.into_iter().map(|state| evict(state, op, need, &next, opt)).collect::<Result<_, _>>()?;
        }
        let mut best: HashMap<(Vec<u32>, Vec<(u32, u16)>), State> = HashMap::new();
        let offer = |best: &mut HashMap<(Vec<u32>, Vec<(u32, u16)>), State>, from: &State, stack: Vec<u32>, cost: u32, mut bytes: Vec<u8>| {
            // In multi-loop shape search an entry shuffle can change the
            // entire next loop. Preserve beam ordering until emission.
            let cost = if op.tail.len() != 1 || op.call.is_some() || opt.shapes && opt.deep_entry && opt.array_base == 0 {
                cost
            } else {
                cost - Op::orient(&mut bytes, op.commutes)
            };
            let key = (stack, from.mem.clone());
            if best.get(&key).is_some_and(|s| s.cost <= cost) {
                return;
            }
            let moves = if op.scratch_access() { bytes.len() } else { bytes.len() - op.tail.len() };
            let code = Some(Rc::new(Chunk { moves, prev: from.code.clone(), bytes, wit: op.wit, call: op.call }));
            best.insert(key.clone(), State { stack: key.0, cost, code, mem: key.1, top: from.top });
        };
        // An operation that is no instruction, a new name for its one
        // operand (the end of a branch's side): where the operand is read
        // for the last time and lies once on the stack, it takes the name
        // where it lies, and is not brought to the top for it.
        let named = op.req.len() == 1 && op.req[0] != IMM && op.tail.is_empty() && op.more.is_empty() && !op.is_call() && op.gas == 0;
        for state in &beam {
            if let Some(result) = op.result.filter(|_| named && need[op.req[0] as usize] == 1 && state.stack.iter().filter(|&&v| v == op.req[0]).count() == 1) {
                let stack: Vec<u32> = state.stack.iter().map(|&v| if v == op.req[0] { result } else { v }).collect();
                offer(&mut best, state, stack, state.cost, Vec::new());
            }
            let moved = strict.as_ref().map_or(Vec::new(), |strict| arrangements(&state.stack, op, need, strict, opt, false, &state.mem));
            let given = arrangements(&state.stack, op, need, &dup_ok, opt, false, &state.mem);
            for (mut stack, moves_cost, mut bytes) in moved.into_iter().chain(given) {
                stack.truncate(stack.len() - op.req.len());
                if let Some(result) = op.result {
                    stack.push(result);
                }
                stack.extend(&op.more);
                bytes.extend_from_slice(&op.tail);
                offer(&mut best, state, stack, state.cost + moves_cost + op.gas, bytes);
            }
        }
        // Pushing the first argument can bury the last one below DUP16.
        // Only retry a failed beam. Evict non-operands until even the
        // deepest input can be copied after the other operands are pushed.
        // The ordinary slot allocator and segment reloads own these spills.
        if best.is_empty() && opt.deep_operands && opt.places > 0 && (1..=16).contains(&op.req.len()) {
            let room = Options { places: opt.places.min(17 - op.req.len()), ..*opt };
            let next = |v: u32| reads.get(&v).and_then(|at| at.iter().copied().find(|&at| at > i)).unwrap_or(usize::MAX);
            for from in &beam {
                let state = evict(from.clone(), op, need, &next, &room)?;
                if let Some((mut stack, gas, mut bytes)) = swapped_up(&state.stack, op, need, opt, &state.mem) {
                    stack.truncate(stack.len() - op.req.len());
                    stack.extend(op.result);
                    stack.extend(&op.more);
                    bytes.extend_from_slice(&op.tail);
                    offer(&mut best, &state, stack, state.cost + gas + op.gas, bytes);
                }
            }
        }
        // Where none is within reach, the copies nothing reads are dropped
        // first and the search is made again from there: the search for
        // one operation's operands takes the cheapest moves and leaves
        // what it copied for the last time where it lay, and under enough
        // of those a value still to be read lies past a DUP16. Only then:
        // a build that found an arrangement keeps it.
        if best.is_empty() {
            for state in &beam {
                let (stack, spent, dropped) = cleared(&state.stack, need);
                if spent == 0 {
                    continue;
                }
                for (mut stack, moves_cost, moves) in arrangements(&stack, op, need, &dup_ok, opt, false, &state.mem) {
                    stack.truncate(stack.len() - op.req.len());
                    if let Some(result) = op.result {
                        stack.push(result);
                    }
                    stack.extend(&op.more);
                    let bytes: Vec<u8> = dropped.iter().chain(&moves).chain(&op.tail).copied().collect();
                    offer(&mut best, state, stack, state.cost + spent + moves_cost + op.gas, bytes);
                }
            }
        }
        // Where no arrangement is within the moves allowed for the state a
        // loop starts from (`tidy`) in a kernel of several loops, where it
        // lies as the loop before left it: the search goes as deep as a
        // call's does. Not elsewhere: a build that cannot be laid out has
        // to fail soon, and one that could not be must not come to be.
        if best.is_empty() && !op.is_call() && tidy && opt.deep_entry {
            for state in &beam {
                for (mut stack, moves_cost, mut bytes) in arrangements(&state.stack, op, need, &dup_ok, opt, true, &state.mem) {
                    stack.truncate(stack.len() - op.req.len());
                    if let Some(result) = op.result {
                        stack.push(result);
                    }
                    stack.extend(&op.more);
                    bytes.extend_from_slice(&op.tail);
                    offer(&mut best, state, stack, state.cost + moves_cost + op.gas, bytes);
                }
            }
        }
        if best.is_empty() {
            // Preserve evicted values in their slots. Use the free suffix
            // for a deterministic permutation when even the operand set
            // alone exceeds DUP16 (e.g. a wide internal call).
            if opt.deep_operands && opt.places > 0 {
                for state in &beam {
                    let mut imms = op.imms.clone();
                    let mut places = op.places.clone();
                    places.resize(imms.len(), None);
                    let mut stack: Vec<_> = state.stack.iter().copied().enumerate().filter_map(|(i,v)| {
                        (need[v as usize] as usize > op.req.iter().filter(|&&x| x == v).count()
                            && !state.stack[..i].contains(&v) && !state.mem.iter().any(|&(x,_)| x == v)).then_some(v)
                    }).collect();
                    let mut target = stack.clone();
                    for &v in &op.req {
                        if let Some(&(_,slot)) = state.mem.iter().find(|&&(x,_)| x == v) {
                            target.push(IMM | imms.len() as u32);
                            imms.push(U256::ZERO);
                            places.push(Some(MemoryMap::slot(opt.kept_from, slot as usize)));
                        } else { target.push(v); }
                    }
                    let first = state.mem.iter().map(|&(_,i)| i as usize + 1).max().unwrap_or(0);
                    let base = MemoryMap::slot(opt.kept_from, first);
                    let Some((cost, mut bytes)) = MemoryMap::restack(base, &state.stack, &target, &imms, &places) else { continue };
                    let mut from = state.clone();
                    from.top = from.top.max(u16::try_from(first + state.stack.len()).map_err(|_| "restack exceeds spill slot limit")?);
                    stack.extend(op.result);
                    stack.extend(&op.more);
                    bytes.extend_from_slice(&op.tail);
                    offer(&mut best, &from, stack, state.cost + cost + op.gas, bytes);
                }
            }
        }
        if best.is_empty() {
            // What the operation reads, as the first layout tried has it.
            let stack = beam.first().map_or(&[][..], |state| &state.stack[..]);
            let depth = |v: u32| stack.iter().rposition(|&s| s == v).map(|at| stack.len() - at);
            let reads = match op.values().map(depth).collect::<Option<Vec<usize>>>() {
                None => format!("it reads a value that is not among the {} on the stack", stack.len()),
                Some(depths) => format!("what it reads lies up to {} deep among the {} values on the stack", depths.iter().max().unwrap_or(&0), stack.len()),
            };
            let missing: Vec<_> = op.values().filter(|v| !stack.contains(v) && !beam[0].mem.iter().any(|x| x.0 == *v)).collect();
            return Err(LayoutError::StackDepth(format!("operation {i}: no stack arrangement within reach: {reads} (arity {}, tidy {tidy}, slots {}, missing {missing:?})", op.req.len(), opt.places)));
        }
        for v in op.values() {
            need[v as usize] -= 1;
        }
        let next = ops.get(i + 1).filter(|_| opt.deep_hot && opt.hot);
        let mut ranked: Vec<(u32, State)> = best.into_values().map(|s| {
            let moves = next.map_or(0, |op| next_move(&s.stack, op, need, &s.mem));
            (s.cost + debt(&s.stack, need, &soon) + moves, s)
        }).collect();
        ranked.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.stack.cmp(&b.1.stack)).then_with(|| a.1.mem.cmp(&b.1.mem)));
        // A place is free once its value was read for the last time.
        ranked.iter_mut().for_each(|(_, s)| s.mem.retain(|&(v, _)| need[v as usize] > 0));
        ranked.truncate(opt.beam);
        beam = ranked.into_iter().map(|(_, s)| s).collect();
    }
    Ok(beam)
}

fn count_reads(lists: &[&[Op]], values: usize) -> Vec<u32> {
    let mut need = vec![0u32; values];
    for op in lists.iter().flat_map(|ops| ops.iter()) {
        for v in op.values() {
            need[v as usize] += 1;
        }
    }
    need
}

/// Linear plus quadratic memory expansion for `words` words.
fn memory_gas(words: u64) -> u64 {
    3 * words + words * words / 512
}

// Pack the low w bytes of each word. The next store covers the
// preceding store’s padding. The hash excludes the final padding.
fn pack_low(w: u8) -> [u8; 38] {
    [
        0x82,0x80,0x91,0x01,0x91,0x90,0x61,0,0,0x56,
        0x5b,0x81,0x51,0x60,(32-w)*8,0x1b,0x81,0x52,
        0x60,w,0x01,0x90,0x60,32,0x01,0x90,
        0x5b,0x82,0x81,0x14,0x15,0x61,0,0,0x57,0x50,0x50,0x50,
    ]
}

// The relocation records both PUSH2 sites, including the continuation.
const CALL_COPY: [u8; 8] = [0x61,0,0,0x61,0,0,0x56,0x5b];

// bytes :: source :: destination. Skip an empty range, otherwise set
// up source :: displacement :: limit for WordCopy.back. Leave destination.
const COPY_WORDS: [u8; 41] = [
    0x80, 0x61, 0, 0, 0x57, 0x50, 0x50, 0x61, 0, 0, 0x56,
    0x5b, 0x81, 0x01, 0x81, 0x83, 0x03, 0x90, 0x91,
    0x5b, 0x80, 0x51, 0x82, 0x82, 0x01, 0x52, 0x60, 32,
    0x01, 0x80, 0x83, 0x14, 0x15, 0x61, 0, 0, 0x57, 0x50, 0x50, 0x50, 0x5b,
];

fn finish(state: &State, outputs: usize, table: &[u8], patch: Option<usize>, memory_words: u64) -> Result<Emitted, String> {
    let mut code = state.bytes();
    code.extend(push_bytes(U256::from(MemoryMap::words(outputs))));
    code.extend([0x5f, 0xf3]);
    if let Some(at) = patch {
        let offset = u16::try_from(code.len()).map_err(|_| "table offset exceeds PUSH2")?;
        code.get_mut(at..at+2).ok_or("invalid table patch")?.copy_from_slice(&offset.to_be_bytes());
    }
    structured::depth::straight(&code, 0)?;
    code.extend_from_slice(table);
    Ok(Emitted { code, gas: state.cost as u64 + 5 + memory_gas(memory_words.max(outputs as u64)) })
}

/// A straight-line kernel as a stack fragment, the body of a Yul `verbatim`:
/// the inputs (calldata offsets, in rising order) are on the stack with the
/// first on top, and the outputs replace them with the last output on top.
/// Nothing below the inputs and no memory is touched.
pub fn emit_fragment(low: &Lowered, inputs: &[u32], opt: &Options) -> Result<Emitted, String> {
    crate::verify_ir::lowered(low)?;
    let opt = &Options { places: 0, ..*opt };
    let mut b = Builder::new(low, opt);
    let mut stack = Vec::new();
    for &offset in inputs.iter().rev() {
        let id = low.ops.iter().position(|op| *op == LOp::Input(offset)).ok_or(format!("input at {offset} is unused"))?;
        b.loaded[id] = true;
        stack.push(id as u32);
    }
    let mut ops = b.pins(0..0);
    for id in 0..low.ops.len() {
        b.node(id, &mut ops)?;
    }
    // Each output is read once more than the operations do: by whoever follows the fragment.
    let mut need = count_reads(&[&ops], b.values());
    for &o in &low.outputs {
        need[o as usize] += 1;
    }
    let beam = run(&ops, vec![State { stack, cost: 0, code: None, mem: vec![], top: 0 }], &mut need, b.p, opt)?;
    let (state, cost, bytes) = beam
        .iter()
        .filter_map(|s| settle(&s.stack, &need, |t| t == &low.outputs[..]).map(|(_, cost, bytes)| (s, cost, bytes)))
        .min_by_key(|(s, cost, _)| s.cost + cost)
        .ok_or("no way to leave exactly the outputs on the stack")?;
    let mut code = state.bytes();
    code.extend(bytes);
    structured::depth::straight(&code, inputs.len())?;
    Ok(Emitted { code, gas: (state.cost + cost) as u64 })
}

/// Try a second scheduling order on the expanded operations. A period
/// is already represented in full in `low`, including each turn's
/// constants. A short one can dispense with the table and the back edge.
pub fn compete(mut best: Emitted, low: &Lowered, looped: Option<&Period>, opt: &Options) -> Emitted {
    if let Some(lp) = looped {
        if !(2..=4).contains(&lp.reps) || lp.len.saturating_mul(lp.reps) > 96 { return best; }
    } else if low.ops.len() < 12 {
        return best;
    }
    let work = work_done();
    let untried = UNTRIED.with(|f| f.get());
    for remat in [false, true] {
        let trial = Options { pressure: true, remat, ..*opt };
        let Ok(other) = worked(|| emit(low, None, &trial)).0 else { continue };
        if other.code.len() <= best.code.len() && other.gas <= best.gas
            && (other.gas < best.gas || other.code.len() < best.code.len()) {
            best = other;
        }
    }
    WORK.with(|f| f.set(work));
    UNTRIED.with(|f| f.set(untried));
    best
}

pub fn emit(low: &Lowered, looped: Option<&Period>, opt: &Options) -> Result<Emitted, String> {
    // This emitter's memory is its own: no value is sent there as it goes.
    crate::verify_ir::lowered(low)?;
    let opt = &Options { places: 0, ..*opt };
    let mut b = Builder::new(low, opt);
    let n = low.ops.len();
    let Some(lp) = looped else {
        // With every constant read more than once on the stack, or with only
        // the `keep` most read there and the rest in memory after the outputs.
        let flat = |keep: Option<usize>| -> Result<Emitted, String> {
            let mut b = Builder::new(low, opt);
            if let Some(keep) = keep {
                b.store_beyond(keep, MemoryMap::words(low.outputs.len()));
            }
            let mut ops = b.stores();
            ops.extend(b.pins(0..0));
            for id in 0..n {
                b.node(id, &mut ops)?;
            }
            b.outputs(&mut ops);
            let mut need = count_reads(&[&ops], b.values());
            let beam = run(&ops, vec![State { stack: vec![], cost: 0, code: None, mem: vec![], top: 0 }], &mut need, b.p, opt)?;
            let winner = beam.iter().min_by_key(|s| s.cost).ok_or("empty schedule")?;
            finish(winner, low.outputs.len(), &[], None, (low.outputs.len() + b.stored.len()) as u64)
        };
        // Memory only where the stack cannot hold them all: a constant there
        // costs twice a copy from the stack at each read. Then the cheapest
        // of a few numbers kept on the stack, by gas and by size.
        return flat(None).or_else(|why| {
            let worth = |e: &Emitted| e.gas * opt.runs + DEPOSIT * e.code.len() as u64;
            (0..=12).step_by(2).filter_map(|keep| flat(Some(keep)).ok()).min_by_key(worth).ok_or(why)
        });
    };

    let start = lp.start;
    let end = lp.len.checked_mul(lp.reps).and_then(|n| start.checked_add(n))
        .filter(|&end| end <= low.ops.len() && lp.len != 0 && lp.reps != 0)
        .ok_or("invalid loop extent")?;
    if lp.carried.iter().any(|&(id, off)| id as usize >= start || off >= lp.len) {
        return Err("invalid loop carry".into());
    }
    let last = end - lp.len;
    let carried_out = |off: usize| (start + off) as u32;
    if low.outputs.iter().any(|&o| (start..end).contains(&(o as usize)) && !lp.carried.iter().any(|&(_, off)| o as usize == last + off)) {
        return Err("an output reads inside the loop".into());
    }

    // Constants that differ per iteration go to a table, one row per iteration.
    let columns: Vec<usize> = (0..lp.len).filter(|&j| matches!(low.ops[start + j], LOp::Const(_))).collect();
    for (column, &j) in columns.iter().enumerate() {
        b.columns.insert((start + j) as u32, column);
    }
    let mut table = Vec::new();
    for k in 0..lp.reps {
        for &j in &columns {
            let LOp::Const(c) = low.ops[start + k * lp.len + j] else { return Err("invalid loop constant column".into()) };
            table.extend_from_slice(&c.to_be_bytes::<32>());
        }
    }
    // With a table the pointer walks its rows in memory; without one it counts iterations.
    let dest = MemoryMap::words(low.outputs.len());
    let (first, step, limit) = if columns.is_empty() { (0, 1, lp.reps) } else { (dest, MemoryMap::words(columns.len()), dest + table.len()) };

    // The body's operations run once a turn.
    b.forgetful = true;
    let mut prefix = b.pins(start..end);
    for id in 0..start {
        b.node(id, &mut prefix)?;
    }
    for id in start..start + lp.len {
        if let LOp::Add(x, y) | LOp::AddMod(x, y) | LOp::MulMod(x, y) | LOp::Mul(x, y) = low.ops[id] {
            b.load(x, &mut prefix);
            b.load(y, &mut prefix);
        }
    }
    let mut body = Vec::new();
    for id in start..start + lp.len {
        b.node(id, &mut body)?;
    }
    body.push(Op { req: vec![b.ptr, IMM], imms: vec![U256::from(step)], commutes: true, result: Some(b.ptr_next), tail: vec![0x01], gas: 3, wit: None, places: vec![], more: vec![], traits: None, call: None });
    let mut suffix = Vec::new();
    for id in end..n {
        b.node(id, &mut suffix)?;
    }
    b.outputs(&mut suffix);

    // Values the body reads but neither makes nor receives must outlive every iteration.
    let made: HashSet<u32> = body.iter().filter_map(|op| op.result).collect();
    let entering: HashSet<u32> = lp.carried.iter().map(|&(id, _)| id).collect();
    let mut need = count_reads(&[&prefix, &body, &suffix], b.values());
    let mut held: HashSet<u32> = body.iter().flat_map(|op| op.values()).filter(|v| !made.contains(v) && !entering.contains(v) && *v != b.ptr).collect();
    held.extend(lp.carried.iter().map(|&(_, off)| carried_out(off)));
    held.insert(b.ptr_next);
    for &v in &held {
        need[v as usize] += 1;
    }

    let beam = run(&prefix, vec![State { stack: vec![], cost: 0, code: None, mem: vec![], top: 0 }], &mut need, b.p, opt)?;
    // Enter the loop with one copy of each live value and nothing else.
    let clean = |stack: &[u32]| stack.iter().all(|&v| need[v as usize] > 0 && stack.iter().filter(|&&s| s == v).count() == 1);
    let (entry_state, entry_stack, entry_cost, entry_bytes) = beam
        .iter()
        .filter_map(|s| settle(&s.stack, &need, clean).map(|(stack, cost, bytes)| (s, stack, cost, bytes)))
        .min_by_key(|(s, _, cost, _)| s.cost + cost)
        .ok_or("no clean stack layout before the loop")?;
    need[b.ptr as usize] = body.iter().flat_map(|op| op.values()).filter(|&v| v == b.ptr).count() as u32;

    // Find a layout the body can return to cheaply: start from the natural one,
    // then retry from wherever the body tends to leave things.
    let rename = |stack: &[u32], forward: bool| -> Vec<u32> {
        stack
            .iter()
            .map(|&v| {
                let hit = lp.carried.iter().find(|&&(id, off)| if forward { id == v } else { carried_out(off) == v });
                match hit {
                    Some(&(id, off)) => if forward { carried_out(off) } else { id },
                    None if forward && v == b.ptr => b.ptr_next,
                    None if !forward && v == b.ptr_next => b.ptr,
                    None => v,
                }
            })
            .collect()
    };
    let mut natural = entry_stack.clone();
    natural.push(b.ptr);
    let mut layout = natural.clone();
    let mut tried: Vec<Vec<u32>> = Vec::new();
    let mut best: Option<(u32, Vec<u8>, Vec<u8>, Vec<u32>)> = None;
    for _ in 0..8 {
        if tried.contains(&layout) {
            break;
        }
        tried.push(layout.clone());
        let Some((_, shift_cost, shift_bytes)) = settle(&natural, &need, |s| s == &layout[..]) else { break };
        let target = rename(&layout, true);
        let mut need_after = need.clone();
        let ends = run(&body, vec![State { stack: layout.clone(), cost: 0, code: None, mem: vec![], top: 0 }], &mut need_after, b.p, opt)?;
        let closed = ends
            .iter()
            .filter_map(|s| settle(&s.stack, &need_after, |t| t == &target[..]).map(|(_, cost, bytes)| (s.cost + cost, s, bytes)))
            .min_by_key(|(cost, _, _)| *cost);
        if let Some((per_iteration, state, back)) = closed {
            let total = shift_cost + per_iteration * lp.reps as u32;
            if best.as_ref().map_or(true, |b| total < b.0) {
                let mut bytes = state.bytes();
                bytes.extend(back);
                best = Some((total, shift_bytes, bytes, target));
            }
        }
        // Next candidate: where the cheapest run ended, mapped back to entry names.
        let Some(free) = ends.iter().min_by_key(|s| s.cost) else { break };
        let mut next: Vec<u32> = Vec::new();
        for v in rename(&free.stack, false) {
            if natural.contains(&v) && !next.contains(&v) {
                next.push(v);
            }
        }
        if next.len() != natural.len() {
            break;
        }
        layout = next;
    }
    let (loop_cost, shift_bytes, body_bytes, target) = best.ok_or("the loop body cannot return to its entry layout")?;

    // prefix | table copy and pointer | layout | JUMPDEST body back-edge
    let mut code = entry_state.bytes();
    code.extend(entry_bytes);
    let mut setup_gas = 0u32;
    let mut patch = None;
    if !columns.is_empty() {
        code.extend(push2(table.len())?);
        code.push(0x61);
        patch = Some(code.len());
        code.extend([0, 0]);
        code.extend(push_bytes(U256::from(dest)));
        code.push(0x39);
        setup_gas += 12 + 3 * (table.len() as u32 / 32);
    }
    code.extend(push_bytes(U256::from(first)));
    code.extend(shift_bytes);
    let head = code.len();
    code.push(0x5b);
    code.extend(body_bytes);
    let depth = target.iter().rev().position(|&v| v == b.ptr_next).ok_or("missing loop pointer")? + 1;
    if depth > 15 {
        return Err("loop pointer out of reach".into());
    }
    code.extend(push2(limit)?);
    code.push(0x80 + depth as u8);
    code.push(0x10);
    code.extend(push2(head)?);
    code.push(0x57);

    // After the last iteration the carried slots hold the last segment's values.
    let stack: Vec<u32> = target
        .iter()
        .map(|&v| match lp.carried.iter().find(|&&(_, off)| carried_out(off) == v) {
            Some(&(_, off)) => (last + off) as u32,
            None => v,
        })
        .collect();
    let cost = entry_state.cost + entry_cost + setup_gas + 3 + loop_cost + 23 * lp.reps as u32;
    let state = State { stack, cost, code: Some(Rc::new(Chunk { moves: 0, prev: None, bytes: code, wit: None, call: None })), mem: vec![], top: 0 };
    let mut need = count_reads(&[&suffix], b.values());
    let beam = run(&suffix, vec![state], &mut need, b.p, opt)?;
    let winner = beam.iter().min_by_key(|s| s.cost).ok_or("empty schedule")?;
    finish(winner, low.outputs.len(), &table, patch, ((dest + table.len()) / 32) as u64)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An operation that reads `req`, the deepest first, and leaves nothing.
    fn reads(req: Vec<u32>, imms: Vec<U256>) -> Op {
        Op { req, imms, commutes: false, result: None, tail: Vec::new(), gas: 0, wit: None, places: Vec::new(), more: Vec::new(), traits: None, call: None }
    }

    #[test]
    fn hot_priority_keeps_the_modulus_and_prices_a_needed_copy() {
        let mut op = reads(vec![0, 1, 2], vec![]);
        op.commutes = true;
        assert_eq!(next_move(&[0, 2, 1], &op, &[1, 1, 1], &[]), 0);
        assert_eq!(next_move(&[2, 0, 1], &op, &[1, 1, 1], &[]), 3);
        assert_eq!(next_move(&[0, 2, 1], &op, &[1, 2, 1], &[]), 3);
        assert_eq!(next_move(&[1, 0, 2, 1], &op, &[1, 2, 1], &[]), 0);
        assert_eq!(next_move(&[0, 2, 1, 3], &op, &[1, 1, 1, 0], &[]), 0);
    }

    #[test]
    fn deep_swap_exposes_a_last_use_below_the_default_window() {
        let mut op = reads(vec![10, 0], vec![]);
        op.commutes = true;
        let stack: Vec<_> = (0..12).collect();
        let opt = Options { max_moves: 1, max_swap: 12, ..Options::default() };
        let routes = arrangements_new(&stack, &op, &[1; 12], &[true; 12], &opt, true, &[]);
        assert!(routes.iter().any(|(s, gas, bytes)| matches(s, &op) && *gas == 3 && bytes == &[0x9a]));
    }

    #[test]
    fn commutative_tails_absorb_only_instruction_aligned_swaps() {
        for op in [1, 2, 8, 9, 0x14, 0x16, 0x17, 0x18] {
            let mut bytes = vec![0x60, 0x90, 0x90, op];
            assert_eq!(Op::orient(&mut bytes, false), 0);
            assert_eq!(Op::orient(&mut bytes, true), 3);
            assert_eq!(bytes, [0x60, 0x90, op]);
            assert_eq!(Op::orient(&mut bytes, true), 0);
        }
        assert_eq!(Op::orient(&mut vec![0x90, 3], true), 0);
    }

    #[test]
    fn deep_search_can_push_the_live_operand_last() {
        let mut op = reads(vec![0, 1], vec![]);
        op.commutes = true;
        let opts = Options::default();
        let start = [1, 0, 2];
        let need = [2, 1, 1];
        let (_, gas, moves) = swapped_up(&start, &op, &need, &opts, &[]).unwrap();
        assert_eq!((gas, moves), (6, vec![0x91, 0x81]));
    }

    #[test]
    fn comparisons_absorb_a_swap_but_never_push_data() {
        for (lt, gt) in [(0x10, 0x11), (0x12, 0x13)] {
            let mut op = reads(vec![1, 0], vec![]);
            op.tail = vec![lt];
            op.gas = 3;
            let start = State { stack: vec![0, 1], cost: 0, code: None, mem: vec![], top: 0 };
            let states = run_with(&[op.clone()], vec![start], &mut vec![1, 1], 2, &Options::default(), true).unwrap();
            assert_eq!(states[0].bytes(), [gt]);
            assert_eq!(states[0].cost, 3);
            let mut data = vec![0x61, 0x80, 0x90, lt];
            assert_eq!(Op::orient(&mut data, false), 0);
            assert_eq!(data, [0x61, 0x80, 0x90, lt]);
        }
    }

    #[test]
    fn wide_entry_can_evict_non_operands_when_copies_bury_a_live_value() {
        let mut args: Vec<_> = (0..9).map(|i| IMM | i).collect();
        args.push(0);
        let op = reads(args, (1..=9).map(U256::from).collect());
        let start = State { stack: (0..13).collect(), cost: 0, code: None, mem: vec![], top: 0 };
        let mut need = vec![1; 13];
        need[0] += 1;
        let opt = Options { places: 32, deep_operands: true, max_moves: 1, max_swap: 1, ..Options::default() };
        let states = run_with(&[op], vec![start.clone()], &mut need, 13, &opt, false).unwrap();
        for state in states {
            assert_eq!(state.top, 6);
            let mut live = state.stack;
            live.extend(state.mem.iter().map(|&(v, _)| v));
            live.sort_unstable();
            assert_eq!(live, start.stack);
        }
    }

    #[test]
    fn place_last_use_before_push_and_copy() {
        for (arg, tail) in [(IMM, vec![0x60, 7]), (1, vec![0x81])] {
            let op = reads(vec![0, arg], vec![U256::from(7)]);
            let (_, cost, code) = swapped_up(&[0, 1, 2], &op, &[1, 2, 1], &Options::default(), &[]).unwrap();
            assert_eq!(code, [vec![0x91], tail].concat());
            assert_eq!(cost, 6);
        }
        let mut op = reads((0..6).collect(), vec![]);
        op.call = Some(TailSite::Call(0));
        let plans = arrangements_new(&op.req, &op, &[1; 6], &[true; 6], &Options::default(), false, &[]);
        assert_eq!(plans, vec![(op.req, 0, vec![])]);
    }

    #[test]
    fn a_last_argument_at_dup16_can_survive_two_pushes() {
        let op = reads(vec![IMM, IMM | 1, 0], vec![U256::from(7), U256::from(8)]);
        let start = State { stack: (0..16).collect(), cost: 0, code: None, mem: vec![], top: 0 };
        let mut need = vec![1; 16];
        need[0] += 1;
        let opt = Options { places: 16, max_moves: 3, max_swap: 2, ..Options::default() };
        let try_layout = |options: &Options| run_with(std::slice::from_ref(&op), vec![start.clone()], &mut need.clone(), 16, options, false);
        assert!(try_layout(&opt).is_err());
        let states = try_layout(&Options { deep_operands: true, ..opt }).unwrap();
        for state in states {
            assert_eq!(state.top, 2);
            let mut live = state.stack.clone();
            live.extend(state.mem.iter().map(|&(v, _)| v));
            live.sort_unstable();
            assert_eq!(live, start.stack);
        }
    }

    #[test]
    fn operands_past_the_search_are_swapped_up_two_swaps_each() {
        // Arrange: eight values in the stack's order turned round, each
        // read once and not after.
        let op = reads((0..8).collect(), Vec::new());
        let start: Vec<u32> = (0..8).rev().collect();
        let need = vec![1; 8];

        // Act
        let (stack, cost, bytes) = swapped_up(&start, &op, &need, &Options::default(), &[]).expect("an arrangement");

        // Assert: the operands in their order, by swaps alone.
        assert_eq!(stack, op.req);
        assert!(bytes.iter().all(|b| (0x90..=0x9f).contains(b)));
        assert_eq!(cost as usize, 3 * bytes.len());
    }

    #[test]
    fn an_operand_read_twice_and_one_needed_later_are_copied_first() {
        // Arrange: value 0 read twice, value 1 read once here and once
        // more later, and an immediate not yet on the stack.
        let op = reads(vec![0, 1, 0, IMM], vec![U256::from(7)]);
        let need = vec![2, 2];

        // Act
        let (stack, _, bytes) = swapped_up(&[1, 0], &op, &need, &Options::default(), &[]).expect("an arrangement");

        // Assert: a copy of 1 is left under the operands, and the code
        // has two DUPs and the PUSH.
        assert_eq!(stack, vec![1, 0, 1, 0, IMM]);
        assert_eq!(bytes.iter().filter(|b| (0x80..=0x8f).contains(*b)).count(), 2);
        assert!(bytes.windows(2).any(|w| w == [0x60, 7]));
    }

    #[test]
    fn a_value_on_top_takes_the_place_of_the_dead_copy_that_holds_its_own() {
        // Arrange: where two sides of a branch meet, words 3 and 5 as
        // one side left them and 7 computed; the other side computed
        // all three anew (6, 7, 8 on top), so that the old 0 and 2
        // and a value 4 only the first side read are dead.
        let layout = [7, 1, 8, 9, 6];
        let start = [0, 1, 2, 9, 4, 6, 7, 8];
        let mut need = vec![1; 10];
        [0, 2, 4].iter().for_each(|&dead: &usize| need[dead] = 0);

        // Act
        let aimed = cleared_toward(&start, &need, &layout);
        let plain = cleared(&start, &need);

        // Assert: each dead copy goes for one swap and one pop, and the
        // stack is then the layout; dropped the shallowest first, the
        // same swaps leave three words out of place.
        assert_eq!(aimed.0, layout);
        assert_eq!(aimed.1, 15);
        assert_eq!(aimed.2, vec![0x94, 0x50, 0x95, 0x50, 0x90, 0x50]);
        assert_eq!(plain.1, 15);
        assert_ne!(plain.0, layout);
    }

    #[test]
    fn a_dead_copy_no_value_above_is_wanted_at_is_dropped_as_before() {
        // Arrange: nothing of the layout lies above the dead copies.
        let start = [0, 1, 2, 3];
        let need = vec![0, 1, 0, 1];

        // Act
        let aimed = cleared_toward(&start, &need, &[1, 3]);

        // Assert
        assert_eq!(aimed, cleared(&start, &need));
    }

    #[test]
    fn swaps_only_need_the_accessible_suffix() {
        let start: Vec<u32> = (0..23).collect();
        let need = vec![1; 23];
        let plan = |v| swapped_up(&start, &reads(vec![v], vec![]), &need, &Options::default(), &[]);
        let (end, _, bytes) = plan(6).unwrap();
        assert_eq!(bytes, [0x9f]);
        assert_eq!(end[..6], start[..6]);
        assert!(plan(5).is_none());
    }

    #[test]
    fn a_last_use_can_move_from_swap16_before_duplication() {
        // Arrange: value 0 read twice, its one copy seventeen deep.
        let op = reads(vec![0, 0], Vec::new());
        let start: Vec<u32> = (0..17).collect();
        let need = vec![2; 17];

        // Act
        let found = swapped_up(&start, &op, &need, &Options::default(), &[]);

        // Assert
        assert_eq!(found.unwrap().2, [0x9f, 0x80]);
        assert!(swapped_up(&(0..18).collect::<Vec<_>>(), &op, &[2; 18], &Options::default(), &[]).is_none());
    }
}
