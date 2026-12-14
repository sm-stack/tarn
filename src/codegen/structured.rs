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
//! even if one side could do without. A loop that only one side of a branch
//! reads is laid out on that side, and before the branch where the side
//! would not take it (`Variant::outside`).
//!
//! A loop tests its counter below its body and is entered at the test, one
//! jump a turn. Where each slot of its state lies at the test, and whether a
//! turn counts down first or last, are tried in turn (`Shape`).

use super::*;
use crate::words::Places;
use std::collections::{BTreeMap, BTreeSet};

pub struct Structured {
    /// Replay the winning layout without repeating the shape search.
    variant: Variant,
    shapes: Vec<Shape>,
    /// Concatenated frame objects. Branch operands are frame-relative,
    /// calls and table sites unresolved. Never execute this buffer.
    pub objects: bool,
    /// What was chosen between ways of laying it out, for whoever reads the
    /// build's report.
    pub notes: Vec<String>,
    /// Modelled gas where each loop of the kernel's own code takes the
    /// turns expected of it and not one (`Options::turns`): a count that
    /// the mean over the sixteen counts around that number, from eight
    /// below it, the same for every form of the kernel.
    pub gas_at: u64,
    pub code: Vec<u8>,
    /// Modelled gas of the costlier path.
    pub gas: u64,
    pub plan: Vec<String>,
    /// The tables, to place after all the code of the contract.
    pub data: Vec<u8>,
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
    /// Places in `code` holding a two-byte offset into this code itself: a
    /// jump's target, the address a call returns to. They move with the code.
    pub jumps: Vec<usize>,
    /// Places holding the entry of a function, and the function's number:
    /// filled in where the function's code is placed.
    pub calls: Vec<(usize, usize)>,
    /// Where the memory it keeps its tables in ends.
    pub memory_end: usize,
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
    matches!(op, LOp::Rom(..) | LOp::MLoad(_) | LOp::MStore(..) | LOp::Base(_) | LOp::Pre(..) | LOp::Slice(..) | LOp::HashPrefix(..) | LOp::HashMem(..) | LOp::Reserve(..) | LOp::Fill(..) | LOp::After(..) | LOp::JoinCopy(..) | LOp::MemCopy(..) | LOp::PackLow(..) | LOp::CdCopy(..))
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
    let allowance = if new.gas < old.gas || new.code.len() < old.code.len() { 16 } else { 0 };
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
    /// Failure takes the jump to a shared empty revert.
    Fail(i64),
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
    /// Each turn includes its nested loops once. Charge the extra trips
    /// at the frequency of the containing loops. BODY records are in
    /// postorder, as are turn costs. Shared copy routines have no BODY.
    pub fn hot_cost(&self, opt: &Options) -> (bool, u128, usize) {
        let bytes = self.linked().len();
        let trips = u128::from(opt.turns.max(1));
        let mut gas = u128::from(self.gas);
        let mut depth = 0u32;
        let mut turns = self.loops_at.iter();
        for line in &self.plan {
            if line.starts_with("LOOP ") {
                depth += 1;
            } else if line.starts_with("BODY ") {
                depth = depth.saturating_sub(1);
                if let Some(&(_, cost)) = turns.next() {
                    let extra = (trips - 1).saturating_mul(trips.saturating_pow(depth));
                    gas = gas.saturating_add(extra.saturating_mul(u128::from(cost)));
                }
            }
        }
        let total = if opt.objects { gas } else { gas.saturating_mul(u128::from(opt.runs)).saturating_add(200 * bytes as u128) };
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

    /// Require a strict improvement without increasing memory, code,
    /// returning path or turn costs. See no_way_dearer for failures.
    pub fn improves(&self, old: &Self) -> bool {
        self.code.len() <= old.code.len() && self.memory_end <= old.memory_end
            && self.top <= old.top && self.gas_at <= old.gas_at && self.gas <= old.gas
            && self.loops_at.len() == old.loops_at.len()
            && self.loops_at.iter().zip(&old.loops_at).all(|(a, b)| a.1 <= b.1)
            && (self.gas < old.gas || self.code.len() < old.code.len() || self.turns != old.turns)
            && no_way_dearer(self, old)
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
                Mark::Fail(upto) => format!("fail {at} {upto} 5\n"),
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
        format!("gas {}\nmemory {}\n{arrays}{turns}{marks}", self.gas, self.memory)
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

/// `code` with the tables of each part after it; a part is the offset its
/// code starts at, and what was emitted there. The zeros the code ends in are
/// left out: a CODECOPY past the end reads zeros.
pub fn link(mut code: Vec<u8>, parts: &[(usize, &Structured)]) -> Vec<u8> {
    let mut data_at = code.len();
    let mut data: Vec<u8> = Vec::new();
    for &(start, part) in parts {
        for &(at, offset) in &part.refs {
            let target = data_at + offset;
            code[start + at] = (target >> 8) as u8;
            code[start + at + 1] = target as u8;
        }
        data_at += part.data.len();
        data.extend(&part.data);
    }
    let mut packed = HashMap::new();
    for &(start, part) in parts {
        for (bytes, sites) in &part.rom {
            if sites.is_empty() { continue; }
            let target = packed.entry(bytes).or_insert_with(|| {
                let target = u16::try_from(code.len() + data.len()).expect("literal array offset exceeds PUSH2");
                data.extend(bytes);
                target.to_be_bytes()
            });
            for &at in sites {
                code[start + at..start + at + 2].copy_from_slice(target);
            }
        }
    }
    while data.last() == Some(&0) {
        data.pop();
    }
    code.extend(data);
    code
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

/// Where the code stands between two pieces: the stack, and gas so far.
struct At {
    stack: Vec<u32>,
    cost: u32,
}

/// Stage the leading arguments of a wide call before computing the rest.
/// Rename the staged slots so the scheduler knows each is consumed once,
/// even when the caller also needs the original after the call. Never
/// move a memory read or cross an earlier call.
fn stage_calls(ops: &[Op], counts: &mut Vec<u32>) -> Option<Vec<Op>> {
    let mut trial = Vec::new();
    let mut start = 0;
    let original = counts.len();
    // Only the interior of a series. The first and last calls often
    // share setup and cleanup with the enclosing segment.
    let last = ops.iter().rposition(|op| op.call.is_some())?;
    for (i, call) in ops.iter().enumerate().filter(|(_, op)| op.call.is_some()) {
        let mut next = call.clone();
        let chunk = &ops[start..i];
        let mut rotate = 0;
        if start > 0 && i < last && call.req.len() > 4 && call.req[0] & IMM != 0
            && call.places.iter().all(Option::is_none)
        {
            let earliest = |v: u32| chunk.iter().position(|op| op.result == Some(v));
            let prefix = call.req.iter().take_while(|&&v| earliest(v).is_none()).count();
            if prefix < call.req.len() {
                // Two independent expressions emitted in reverse argument
                // order can trade places, avoiding the final SWAP1.
                if let [a, b] = call.req[prefix..] {
                    if let Some(k) = earliest(b) {
                        let pure = |op: &Op| op.result.is_some() && op.more.is_empty()
                            && op.places.iter().all(Option::is_none)
                            && matches!(op.tail.as_slice(), [0x01..=0x0b | 0x10..=0x1e | 0x35 | 0x36]);
                        if earliest(a) == chunk.len().checked_sub(1) && chunk.iter().all(pure)
                            && chunk[k + 1..].iter().flat_map(Op::values).all(|v| earliest(v).is_none_or(|j| j > k))
                        {
                            rotate = k + 1;
                        }
                    }
                }
                for r in &mut next.req[..prefix] {
                    let id = counts.len() as u32;
                    counts.push(1);
                    let (req, imms) = if *r & IMM != 0 {
                        (vec![IMM], vec![call.imms[(*r & !IMM) as usize]])
                    } else {
                        (vec![*r], Vec::new())
                    };
                    trial.push(Op { req, imms, commutes: false, result: Some(id), tail: vec![], gas: 0,
                        wit: None, places: vec![], more: vec![], call: None });
                    *r = id;
                }
            }
        }
        trial.extend_from_slice(&chunk[rotate..]);
        trial.extend_from_slice(&chunk[..rotate]);
        trial.push(next);
        start = i + 1;
    }
    trial.extend_from_slice(&ops[start..]);
    (counts.len() > original).then_some(trial)
}

/// Widen a PUSH immediate (never PUSH0, which has different gas)
/// without adding executed instructions. The caller supplies a whole
/// straight-line block with the leading JUMPDEST excluded.
fn pad_step(bytes: &[u8], width: usize) -> Option<Vec<u8>> {
    let extra = width.checked_sub(bytes.len())?;
    if extra == 0 { return Some(bytes.to_vec()); }
    let mut pc = 0;
    while pc < bytes.len() {
        let n = bytes[pc].saturating_sub(0x5f) as usize;
        if (1..=32).contains(&n) {
            if n + extra <= 32 && pc + n < bytes.len() {
                let mut out = bytes[..pc].to_vec();
                out.push(bytes[pc] + extra as u8);
                out.resize(out.len() + extra, 0);
                out.extend_from_slice(&bytes[pc+1..]);
                return Some(out);
            }
            pc += n;
        }
        pc += 1;
    }
    None
}

/// Replace a table look-up by an already witnessed right shift followed
/// by a scaled mask. The only code between the extraction and BYTE may
/// be a literal store, which leaves both the stack and witness alone.
fn stride_layout(low: &Lowered, sw: &Switch, arms: &[Vec<u8>], extract: &[u8]) -> Option<(Vec<Vec<u8>>, u32, u8, u8)> {
    let depth = sw.links.len();
    if mask_of(low, sw.sel)? != depth || !sw.links.iter().enumerate().all(|(i,l)| l.1 == i) { return None; }
    let stride = (arms.iter().map(Vec::len).max()? + 1).next_power_of_two();
    let d = stride.trailing_zeros() as usize;
    let [0x81..=0x8f, 0x60, shift, 0x1c, 0x60, mask, 0x16, after @ ..] = extract else { return None };
    if !after.is_empty() {
        let push = |op: u8| (0x5f..=0x7f).contains(&op).then(|| (op-0x5e) as usize);
        let n = push(after[0])?;
        if n + push(*after.get(n)?)? + 1 != after.len() || !matches!(after.last(), Some(0x52 | 0x53)) { return None; }
    }
    if depth != *mask as usize || depth * stride > 255 || d >= *shift as usize { return None; }
    let LOp::And(s,k) = low.ops[sw.sel as usize] else { return None };
    let LOp::ShrBy(b,x) = low.ops[s as usize] else { return None };
    if low.ops[b as usize] != LOp::Num(U256::from(*shift)) || low.ops[k as usize] != LOp::Num(U256::from(depth)) { return None; }
    let a = *shift - d as u8;
    let r = low.ops.iter().position(|op| matches!(*op, LOp::ShrBy(j,y) if y == x && low.ops[j as usize] == LOp::Num(U256::from(a))))?;
    let mut blocks = vec![arms[0].clone()];
    for step in &arms[1..] { blocks.push(pad_step(step, stride - 1)?); }
    Some((blocks, r as u32, a, (depth * stride) as u8))
}

/// Merge straight switch arms when each smaller arm is an instruction-aligned
/// suffix of the next. Keep a separate path witness for each table entry.
/// No branches, position reads, or relocations may move with a suffix.
fn cascade_arms(code: &[u8], targets: &[usize], fixups: &[(usize, usize)], join: usize, plan: &mut [String]) -> Option<Vec<Vec<u8>>> {
    let depth = targets.len().checked_sub(1)?;
    if fixups.len() != depth || plan.len() != targets.len() * 2 {
        return None;
    }
    let mut arms = Vec::new();
    let mut previous: &[u8] = &[];
    let mut updated = Vec::new();
    for (j, &start) in targets.iter().enumerate() {
        let mut end = code.len();
        if j < depth {
            end = targets[j + 1].checked_sub(4)?;
            if fixups[j] != (end + 1, join) || code.get(end..end + 4)? != [0x61, 0, 0, 0x56] {
                return None;
            }
        }
        let body = code.get(start..end)?.strip_prefix(&[0x5b])?;
        let prefix = body.strip_suffix(previous)?;
        let mut pc = 0;
        while pc < prefix.len() {
            pc += match prefix[pc] {
                0x01..=0x0b | 0x10..=0x1e | 0x20 | 0x35 | 0x36 | 0x50..=0x53 | 0x5f | 0x80..=0x9f => 1,
                op @ 0x60..=0x7f => (op - 0x5f) as usize + 1,
                _ => return None,
            };
        }
        if pc != prefix.len() || plan[2 * j] != format!("CASE {j}") {
            return None;
        }
        let (count, wit) = plan[2 * j + 1].strip_prefix("SEG ")?.split_once(" : ")?;
        let steps = count.parse::<usize>().ok()?.checked_sub(if j < depth { 2 } else { 0 })? + j;
        updated.push(format!("SEG {steps} : {wit}"));
        arms.push(prefix.to_vec());
        previous = body;
    }
    for (i, line) in updated.into_iter().enumerate() {
        plan[2 * i + 1] = line;
    }
    Some(arms)
}

struct Emitter<'a> {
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
    failure: Option<usize>,
    /// Loop-invariant -1 and the single-use calldata loads deferred to entry.
    minus: Option<u32>,
    delayed: HashMap<usize, Vec<Op>>,
    /// Position, in the kernel's node list or its body's, of the node each value is.
    position: Vec<u32>,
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
    region: Vec<usize>,
    /// Regions of the two arms of each `Ite`: (taken where nonzero, the other).
    arms: HashMap<usize, (usize, usize)>,
    /// Constants kept on the stack from the start.
    pins: HashSet<u32>,
    /// A PUSH embedded in an address ADD needs its own offset witness first.
    offsets: HashMap<u32, u32>,
    /// The second node of a witness of two, by the first.
    pairs: HashMap<u32, u32>,
    /// See `Structured::paths`.
    paths: Vec<u32>,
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
    members: HashMap<usize, Vec<usize>>,
    led: HashSet<usize>,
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
    /// Places holding a two-byte jump target, and the label each names.
    fixups: Vec<(usize, usize)>,
    labels: Vec<usize>,
    /// Where this code starts in the contract: jump targets count from there.
    base: usize,
    plan: Vec<String>,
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
    aside: Vec<(Vec<u8>, usize, usize, usize, usize, usize, usize)>,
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
    /// Of a turn that leaves: its exit; the branches a side of which leaves,
    /// by their first choice, with whether that is the side taken and what
    /// each component is there; the tests whose outcome is known where the
    /// code now stands; and each such branch laid out, by its mark, with
    /// the gas from the turn's start to the exit.
    exit: Option<Exit>,
    leaves: HashMap<usize, (bool, Vec<u32>)>,
    known: HashMap<u32, bool>,
    left: Vec<(usize, bool, u32)>,
    /// How the test of each branch the code now stands inside came out.
    path: Vec<(u32, bool)>,
    /// Each branch whose taken side is a block a second test leads to
    /// as well, with that test's branch (`shared_pairs`).
    shared: HashMap<usize, usize>,
    /// A loop and layouts of it to price a turn in, where it is laid out
    /// (`turn_of`); and the prices.
    scout: Option<(usize, Vec<Shape>)>,
    scores: Vec<Option<u32>>,
    /// What the scheduler has sent to memory where the code now stands,
    /// each value with its place, and the most places in use at once
    /// (relative to Options::kept_from).
    mem: Vec<(u32, u16)>,
    mem_top: u16,
    /// Absolute high-water mark of all nested scratch slots.
    inner_end: usize,
    // SSA values parked on the dominating path, outside the transient
    // spill window used by this frame and its descendants.
    pool: BTreeMap<U256, usize>,
    parked: HashMap<u32, usize>,
    park_from: usize,
    park_under: usize,
    /// Spill within each segment and reload at its outgoing edge.
    local: bool,
    /// Outer frame words never read by this turn.
    under: usize,
}

/// A stretch of code with the places in it that hold or are an address.
struct Apart {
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
    fn of(body: &Lowered, places: &Places, order: &[usize], reduce: bool) -> Result<Self, String> {
        let depth = |slot| order.iter().rev().position(|&s| s == slot);
        if let Some(d) = depth(body.outputs.len()) {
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
                .map(|d| 0x80 + d as u8).ok_or("stop operand out of reach"),
            _ => Err("stop operand is not an input"),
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
    table_base: Vec<usize>,
}

/// Such a turn, for the loop's code to take in: its code with its labels
/// still its own, the plan's lines of all but its last piece, that piece's
/// steps and witness, and the gas of its costlier way.
struct Piece {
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
    plan: Vec<String>,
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
    meet: Option<Vec<u32>>,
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
    stack: Vec<u32>,
    cost: u32,
    line: usize,
    costs: (usize, usize),
    steps: Vec<Step>,
    marks: (usize, usize),
    apart: (usize, usize),
}

/// Leave surviving words in the reserved window. Restore transient
/// words below the branch operands that are still on the machine.
fn finish_spills(state: &mut State, stack: &mut Vec<u32>, bytes: &mut Vec<u8>, depth: usize,
    base: usize, transient: usize, p: u32) {
    state.mem.retain(|&(v, slot)| {
        if stack.contains(&v) { return false; }
        let addr = base + 32 * slot as usize;
        if addr < transient && v != p { return true; }
        bytes.extend(push_bytes(U256::from(addr)));
        bytes.push(0x51);
        state.cost += 6;
        for d in (1..=depth).rev() {
            bytes.push(0x8f + d as u8);
            state.cost += 3;
        }
        stack.push(v);
        false
    });
}

/// After reloading live slots in a turn, its permutation can exceed
/// the bounded search. Put each slot in place via the top of the stack.
pub(super) fn restore_order(stack: &[u32], target: &[u32]) -> Option<(Vec<u32>, u32, Vec<u8>)> {
    if stack.len() != target.len() { return None; }
    let mut stack = stack.to_vec();
    let mut bytes = vec![];
    for (i, &v) in target.iter().enumerate() {
        if stack[i] == v { continue; }
        let top = stack.len() - 1;
        if top - i > 16 { return None; }
        let j = i + stack[i..].iter().rposition(|&x| x == v)?;
        for at in [j, i] {
            if at != top {
                bytes.push(0x8f + (top - at) as u8);
                stack.swap(top, at);
            }
        }
    }
    Some((stack, 3 * bytes.len() as u32, bytes))
}

// Follow the permutation cycles through the top slot. Each SWAP
// places the top word permanently unless it opens a new cycle.
fn cycle_order(start: &[u32], target: &[u32]) -> Option<(Vec<u32>, u32, Vec<u8>)> {
    if start.len() != target.len() { return None; }
    let mut stack = start.to_vec();
    let top = stack.len().checked_sub(1)?;
    let mut bytes = Vec::new();
    while let Some(first) = (0..top).find(|&i| stack[i] != target[i]) {
        if top - first > 16 { return None; }
        let at = (first..top).find(|&i| stack[i] != target[i] && target[i] == stack[top]);
        if at.is_none() && stack[top] != target[top] { return None; }
        let i = at.unwrap_or(first);
        // A missing value with duplicates could otherwise open the
        // same cycle indefinitely by swapping two identical words.
        if stack[i] == stack[top] { return None; }
        stack.swap(i, top);
        bytes.push(0x8f + (top - i) as u8);
    }
    (stack == target).then_some((stack, 3 * bytes.len() as u32, bytes))
}

/// Name the largest repeated literal in one straight stretch. The extra
/// scheduler value has no graph witness: PUSH and DUP both produce the
/// same literal tag. Keep the ordinary schedule as a fallback, including
/// when the pin would survive the stretch or create a new spill.
fn pinned(ops: &[Op], id: u32) -> Option<(Vec<Op>, u32)> {
    let mut counts = BTreeMap::<U256, u32>::new();
    for op in ops {
        for &v in &op.req {
            if v & IMM == 0 { continue; }
            let i = (v ^ IMM) as usize;
            if op.places.get(i).copied().flatten().is_some() { continue; }
            let n = op.imms[i];
            if n.bit_len() > 56 { *counts.entry(n).or_default() += 1; }
        }
    }
    let (value, uses) = counts.into_iter().filter(|&(_, count)| count >= 2)
        .max_by_key(|(n, count)| n.bit_len() * (*count - 1) as usize)?;
    let mut result = Vec::with_capacity(ops.len() + 1);
    let mut first = true;
    for mut op in ops.iter().cloned() {
        for v in &mut op.req {
            if *v & IMM == 0 { continue; }
            let i = (*v ^ IMM) as usize;
            if op.places.get(i).copied().flatten().is_some() || op.imms[i] != value { continue; }
            if first {
                result.push(Op { req: vec![], imms: vec![], commutes: false, result: Some(id),
                    tail: push_bytes(value), gas: 3, wit: None, places: vec![], more: vec![], call: None });
                first = false;
            }
            *v = id;
        }
        result.push(op);
    }
    Some((result, uses))
}

// Move a literal or copy below the preceding expression. Scan instruction
// boundaries inside one straight schedule (no labels or relocation
// sites). At depth d, DUPn reads through the new literal iff n > d.
// Keep noncommuting operands in their original order.
fn early_literals(code: &mut Vec<u8>, start: usize) -> u32 {
    let mut pcs: Vec<usize> = Vec::new();
    let mut pc = start;
    let mut saved = 0;
    while pc < code.len() {
        let op = code[pc];
        // Rom.program checks CODECOPY/EXTCODECOPY, PUSH dest, MLOAD
        // as one block. Never hoist a later operand into its reload.
        if op == 0x51 && pcs.len() >= 2 && matches!(code[pcs[pcs.len() - 2]], 0x39 | 0x3c) {
            pcs.clear();
        }
        // For ADDMOD/MULMOD, SWAP2 also reverses the two summands
        // or factors. Both operations commute in just those two inputs.
        let args = if matches!(op, 0x08 | 0x09) { 2 } else { 1 };
        if matches!(op, 0x03..=0x09 | 0x10..=0x13 | 0x1a..=0x1d)
            && pcs.len() >= 2
            && code[pcs[pcs.len() - 1]] == 0x8f + args
            && { let v = code[pcs[pcs.len() - 2]]; matches!(v, 0x5f..=0x7f) || (0x80 + args..=0x8f).contains(&v) }
        {
            let [prefix @ .., push, swap] = pcs.as_slice() else {
                unreachable!()
            };
            let mut need = usize::from(args);
            let mut deeper = Vec::new();
            for &at in prefix.iter().rev() {
                match code[at] {
                    0x5f..=0x7f => need -= 1,
                    dup @ 0x80..=0x8f => {
                        need -= 1;
                        if usize::from(dup - 0x7f) > need {
                            if dup == 0x8f {
                                break;
                            }
                            deeper.push(at);
                        }
                    }
                    0x01..=0x07 | 0x0a | 0x0b | 0x10..=0x14 | 0x16..=0x18 | 0x1a..=0x1d => need += 1,
                    swap @ 0x90..=0x9f if usize::from(swap - 0x8f) < need => (),
                    0x08 | 0x09 => need += 2,
                    0x15 | 0x19 | 0x35 | 0x51 => (),
                    _ => break,
                }
                if need == 0 {
                    for idx in deeper {
                        code[idx] += 1;
                    }
                    if code[*push] >= 0x80 { code[*push] -= args; }
                    let width = swap - push;
                    code[at..*swap].rotate_right(width);
                    code.remove(*swap);
                    pc -= 1;
                    saved += 3;
                    // Keep instruction boundaries for enclosing expressions.
                    pcs.pop();
                    pcs.pop();
                    let first = pcs.partition_point(|&p| p < at);
                    for p in &mut pcs[first..] { *p += width; }
                    pcs.insert(first, at);
                    break;
                }
            }
        }
        pcs.push(pc);
        pc += 1 + usize::from(op.saturating_sub(0x5f)) * usize::from(op <= 0x7f);
    }
    saved
}

fn instructions(bytes: &[u8]) -> usize {
    let (mut at, mut count) = (0, 0);
    while at < bytes.len() {
        at += if (0x60..=0x7f).contains(&bytes[at]) { bytes[at] as usize - 0x5e } else { 1 };
        count += 1;
    }
    count
}

/// The gas of the code that reverts with a requirement's data, memory
/// aside: its pushes, shifts and stores, 3 each and 2 for a PUSH0; REVERT
/// is free.
fn revert_gas(bytes: &[u8]) -> u32 {
    let (mut at, mut gas) = (0, 0);
    while at < bytes.len() {
        gas += match bytes[at] {
            0x5f => 2,
            0xfd => 0,
            _ => 3,
        };
        at += if (0x60..=0x7f).contains(&bytes[at]) { bytes[at] as usize - 0x5e } else { 1 };
    }
    gas
}

/// What the outputs reach, never following an edge of `skip`: from the
/// branch to its taken arm (true) or to its other arm.
/// Whether a body's stop is a choice of two numbers on a test that what
/// the body leaves reads and no choice it leaves is made on.
fn stop_alone(low: &Lowered) -> Option<()> {
    let LOp::Ite(c, x, y) = low.ops[low.stop_at? as usize] else { return None };
    let all = reach(low, &[]);
    let number = |v: u32| matches!(low.ops[v as usize], LOp::Num(_));
    let tested = (0..low.ops.len()).any(|id| all[id] && matches!(low.ops[id], LOp::Ite(of, ..) if of == c));
    (!tested && all[c as usize] && number(x) && number(y)).then_some(())
}

fn reach(low: &Lowered, skip: &[(usize, bool)]) -> Vec<bool> {
    let mut live = vec![false; low.ops.len()];
    if let Some(stop) = low.stop_at.filter(|_| low.stop_branch) {
        live[stop as usize] = true;
    }
    for &o in low.outputs.iter().chain(low.requires.iter().map(|(node, _)| node)) {
        live[o as usize] = true;
    }
    for &(_, l) in &low.ran {
        if let Some(first) = low.ops.iter().position(|op| matches!(op, LOp::LoopOut(of, _) if *of == l)) {
            live[first] = true;
        }
    }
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

impl<'a> Emitter<'a> {
    fn label(&mut self) -> usize {
        self.labels.push(usize::MAX);
        self.labels.len() - 1
    }

    fn place(&mut self, label: usize) {
        self.labels[label] = self.base + self.code.len();
        self.placed.push((label, self.code.len()));
        self.code.push(0x5b);
        self.steps += 1;
    }

    /// What is laid out from here on goes after the rest of the code.
    fn set_apart(&mut self) {
        self.aside.push((std::mem::take(&mut self.code), self.placed.len(), self.fixups.len(), self.calls.len(), self.ways.len(), self.marks.len(), self.loops_at.len()));
    }

    /// Back to where the code was left.
    fn rejoin(&mut self) {
        let (code, placed, fixups, calls, ways, marks, loops) = self.aside.pop().expect("code was set aside");
        let apart = Apart {
            loops_at: self.loops_at.split_off(loops),
            code: std::mem::replace(&mut self.code, code),
            placed: self.placed.split_off(placed),
            fixups: self.fixups.split_off(fixups),
            calls: self.calls.split_off(calls),
            ways: self.ways.split_off(ways),
            marks: self.marks.split_off(marks),
        };
        self.apart.push(apart);
    }

    /// The code laid out apart, after the rest.
    fn gather_apart(&mut self) {
        for apart in std::mem::take(&mut self.apart) {
            let from = self.code.len();
            self.code.extend(apart.code);
            self.loops_at.extend(apart.loops_at.into_iter().map(|(at, gas)| (from + at, gas)));
            for (label, at) in apart.placed {
                self.labels[label] = self.base + from + at;
            }
            self.fixups.extend(apart.fixups.into_iter().map(|(at, label)| (from + at, label)));
            self.calls.extend(apart.calls.into_iter().map(|(at, function)| (from + at, function)));
            self.ways.extend(apart.ways.into_iter().map(|(at, base, to)| (from + at, base, to)));
            self.marks.extend(apart.marks.into_iter().map(|(at, mark)| (from + at, mark)));
        }
    }

    /// Take in a turn laid out as a code of its own: its code here, its
    /// labels among this code's, what it laid apart with this code's.
    fn take(&mut self, piece: Piece, exit: usize) {
        let from = self.code.len();
        let labels: Vec<usize> = (0..piece.labels).map(|label| if piece.exit == Some(label) { exit } else { self.label() }).collect();
        self.inner_end = self.inner_end.max(piece.scratch_end);
        self.code.extend(piece.code);
        self.loops_at.extend(piece.loops_at.into_iter().map(|(at, gas)| (from + at, gas)));
        for (label, at) in piece.placed {
            self.labels[labels[label]] = self.base + from + at;
            self.placed.push((labels[label], from + at));
        }
        self.fixups.extend(piece.fixups.into_iter().map(|(at, label)| (from + at, labels[label])));
        self.calls.extend(piece.calls.into_iter().map(|(at, function)| (from + at, function)));
        self.marks.extend(piece.marks.into_iter().map(|(at, mark)| (from + at, mark)));
        for apart in piece.apart {
            let placed = apart.placed.into_iter().map(|(label, at)| (labels[label], at)).collect();
            let fixups = apart.fixups.into_iter().map(|(at, label)| (at, labels[label])).collect();
            self.apart.push(Apart { loops_at: apart.loops_at, code: apart.code, placed, fixups, calls: apart.calls, ways: apart.ways, marks: apart.marks });
        }
        self.plan.extend(piece.plan);
    }

    /// What the operations of `region` and of the sides of its branches
    /// cost, taking the costlier side of each.
    fn weight(&self, region: usize) -> u32 {
        let tests = self.asks.get(&region).map_or(0, |asks| asks.iter().filter(|ask| matches!(ask.2, Ask::Here(_))).count() as u32);
        (0..self.low.ops.len())
            .filter(|&id| self.region[id] == region)
            .map(|id| {
                let own: u32 = self.ops[id].iter().map(|op| op.gas).sum();
                own + self.arms.get(&id).map_or(0, |&(taken, other)| 13 + self.weight(taken).max(self.weight(other)))
            })
            .sum::<u32>()
            + if region == 0 { 0 } else { 14 * tests }
    }

    fn push_label(&mut self, label: usize) {
        self.code.push(0x61);
        self.fixups.push((self.code.len(), label));
        self.code.extend([0, 0]);
        self.steps += 1;
    }

    /// The shortened proof starts before XOR, the usual one at JUMPI.
    fn jump_target(&mut self, label: usize, xor: bool, at: &mut At) {
        if xor {
            self.code.push(0x18);
            at.cost += 3;
        }
        self.push_label(label);
        self.steps -= xor as usize;
    }

    /// Append the code of a schedule. A call ends the piece being laid out
    /// at its JUMP, which the checker follows by the function's own check:
    /// the return address is the JUMPDEST after it, and the entry is filled
    /// in where the function is placed.
    fn append(&mut self, state: &State) -> u32 {
        let mut saved = 0;
        let mut start = self.code.len();
        for (mut bytes, wit, call) in state.chunks() {
            let Some(site) = call else {
                if !self.in_body || self.orient_turns || self.opt.array_base != 0 { saved += Op::orient(&mut bytes); }
                self.steps += instructions(&bytes);
                self.wit.extend(wit);
                self.code.extend(bytes);
                continue;
            };
            {
                let gas = early_literals(&mut self.code, start);
                self.steps -= gas as usize / 3;
                saved += gas;
            }
            // PUSH2 return, PUSH2 entry; then JUMP and JUMPDEST.
            let cut = bytes.len() - 2;
            self.steps += instructions(&bytes[..cut]);
            self.code.extend(&bytes[..cut]);
            let (ret, entry) = (self.code.len() - 5, self.code.len() - 2);
            // The return address is the JUMPDEST after the JUMP: a label,
            // since this code may be laid out apart.
            let back = self.label();
            self.fixups.push((ret, back));
            let (function, results) = self.sites[site as usize].clone();
            self.calls.push((entry, function));
            let results: Vec<String> = results.iter().map(|&v| self.position[v as usize].to_string()).collect();
            self.cut_with(&format!("CALL {function}"), &format!(" ; {}", results.join(" ")));
            self.code.push(0x56);
            self.place(back);
            self.steps = 1;
            start = self.code.len();
        }
        {
            let gas = early_literals(&mut self.code, start);
            self.steps -= gas as usize / 3;
            saved += gas;
        }
        saved
    }

    /// End the piece being laid out, as plan line `head`.
    fn cut(&mut self, head: &str) {
        self.cut_with(head, "");
    }

    fn cut_with(&mut self, head: &str, more: &str) {
        let named: Vec<u32> = self.wit.drain(..).collect();
        let wit: Vec<String> = named
            .iter()
            .flat_map(|id| [self.offsets.get(id), Some(id), self.pairs.get(id)])
            .flatten()
            .map(|&id| self.position[id as usize].to_string())
            .collect();
        self.plan.push(format!("{head} {} : {}{more}", self.steps, wit.join(" ")));
        self.steps = 0;
    }

    /// Save a wide suffix once, before a loop or at a turn's head.
    /// This is called only on the spine of the region tree, never in an
    /// arm. Offset reuse is legal after the last read on every path.
    fn park(&mut self, at: &mut At, need: &[u32]) {
        if self.park_from == 0 || at.stack.len() <= self.park_under + 14 { return; }
        self.parked.retain(|&v,_| need[v as usize] != 0);
        while at.stack.len() > self.park_under {
            let v = *at.stack.last().unwrap();
            if v == self.p || v & IMM != 0 { break; }
            if need[v as usize] == 0 || self.parked.contains_key(&v) {
                self.code.push(0x50);
                self.steps += 1;
                at.cost += 2;
            } else {
                let Some(slot) = (self.park_from..self.opt.kept_from).step_by(32)
                    .find(|p| self.parked.values().all(|q| q != p)) else { break };
                self.parked.insert(v,slot);
                self.inner_end = self.inner_end.max(slot + 32);
                self.code.extend(push_bytes(U256::from(slot)));
                self.code.push(0x52);
                self.steps += 2;
                at.cost += 6;
            }
            at.stack.pop();
        }
    }

    /// Only dominating segments may use the reserved parking window.
    /// Arm-local spills and back edges must restore the agreed layout.
    fn segment(&mut self, ops: &[Op], mut stack: Vec<u32>, need: &mut Vec<u32>, tidy: bool, spill_base: usize) -> Result<Vec<State>, String> {
        let opt = if self.in_body { &self.body_opt } else { self.opt };
        let mut loaded;
        let ops = if self.pool.is_empty() && (self.parked.is_empty() || self.in_body) { ops } else {
            loaded = ops.to_vec();
            for op in &mut loaded {
                for (j, c) in op.imms.iter().enumerate() {
                    if let Some(&addr) = self.pool.get(c).filter(|_| !(self.in_body && opt.literal_turns)) {
                        op.places.resize(op.imms.len(), None);
                        op.places[j].get_or_insert(addr);
                    }
                }
                if self.in_body { continue; }
                for v in &mut op.req {
                    if let Some(&addr) = self.parked.get(v) {
                        need[*v as usize] -= 1;
                        *v = IMM | op.imms.len() as u32;
                        op.places.resize(op.imms.len(), None);
                        op.imms.push(U256::ZERO);
                        op.places.push(Some(addr));
                    }
                }
            }
            &loaded
        };
        // At loop entry the last op renames its operands in place.
        // They are physically still above the scheduler's visible stack.
        let opt = &Options { kept_from: spill_base, places: if tidy && !self.low.loops.is_empty() { 0 } else { opt.places }, ..*opt };
        // The outer frame below p has no operands in this turn. Leave
        // it in place, even across the entry of an inner loop.
        let under = if self.in_body && opt.places > 0 && stack.len() > 16 {
            let n = stack.iter().take_while(|&&v| need[v as usize] == 1 && !ops.iter().any(|o| o.values().any(|x| x == v))).count();
            stack.drain(..n).collect::<Vec<_>>()
        } else if self.local && !self.in_body {
            // The prefix below every operand is already parked. Evicting
            // and restoring it on every branch would cost two memory
            // operations per live slot even for a one-word test.
            let limit = if opt.max_moves < 4 { stack.len() } else { self.under };
            let n = stack.iter().take(limit).take_while(|&&v|
                !ops.iter().any(|op| op.values().any(|x| x == v))).count();
            stack.drain(..n).collect::<Vec<_>>()
        } else { Vec::new() };
        let top = if spill_base < self.opt.kept_from { 0 } else { self.mem_top };
        let start = State { stack, cost: 0, code: None, mem: std::mem::take(&mut self.mem), top };
        let mut beam = if tidy && self.local && self.opt.places > 0 && !self.in_body {
            let mut remaining = need.clone();
            let entry = ops.last().filter(|o| o.tail.is_empty() && o.result.is_none()
                && o.call.is_none() && o.more.is_empty() && start.mem.is_empty());
            let attempt = if entry.is_some_and(|o| o.req.len() > 16 || (o.req.len() > 7 && opt.max_moves < 4)) {
                Err("wide entry requires a spill".to_string())
            } else {
                run_with(ops, vec![start.clone()], &mut remaining, self.p, opt, tidy)
            };
            match attempt {
                Ok(beam) => { *need = remaining; beam }
                Err(e) => {
                    // Preserve seed stores and any loaded counter. Only the
                    // final pseudo-op renames its operands into the loop frame.
                    let op = entry.ok_or_else(|| e.clone())?;
                    let states = run_with(&ops[..ops.len()-1], vec![start], need, self.p, opt, tidy)?;
                    for v in op.values() { need[v as usize] -= 1; }
                    let candidates: Vec<_> = states.into_iter().filter_map(|state| {
                        let stack: Vec<_> = state.stack.iter().copied().filter(|&v| need[v as usize] > 0).collect();
                        let (cost, bytes) = self.restack(&state.stack, stack.iter().chain(&op.req).copied(), &op.imms, &op.places)?;
                        Some(State { stack, cost: state.cost + cost, code: Some(Rc::new(Chunk { prev: state.code, bytes, wit: None, call: None })),
                            mem: Vec::new(), top: state.top.max(state.stack.len() as u16) })
                    }).collect();
                    if candidates.is_empty() { return Err(e); }
                    candidates
                }
            }
        } else {
            let extra = opt.hot && self.in_body && (ops.len() <= 48 || self.focused && ops.len() <= 512);
            let mut candidates = Vec::new();
            // Compete locally with the ordinary beam. A failed or exhausted
            // trial must leave the input stack and remaining reads intact.
            if self.focused && !tidy && !ops.is_empty() && ops.len() <= 512 {
                let allowance = super::HOT_LEFT.with(|left| left.get().min(3_000_000));
                if allowance > 0 {
                    let before = work_done();
                    let deep = opt.deep_hot && ops.len() <= 48;
                    let trial = Options { beam: if deep { 32 } else { 12 }, max_moves: if deep { 6 } else { 4 },
                        max_swap: if deep { 12 } else { opt.max_swap }, strict: true, pressure: false,
                        limit: opt.limit.min(before + allowance), ..*opt };
                    if let Ok(states) = run_with(ops, vec![start.clone()], &mut need.clone(), self.p, &trial, tidy) {
                        candidates.extend(states);
                    }
                    super::HOT_LEFT.with(|left| left.set(left.get().saturating_sub(work_done() - before)));
                }
            }
            if opt.read_schedule && self.focused && !tidy && (49..=512).contains(&ops.len()) {
                // One narrow, budgeted trial for long hot runs. Keep the
                // original order available even when the trial times out.
                let before = work_done();
                let trial = Options { pressure: true, remat: true, places: opt.places.min(16),
                    limit: opt.limit.min(before + 1_000_000), ..*opt };
                if let Ok(states) = run_with(ops, vec![start.clone()], &mut need.clone(), self.p, &trial, tidy) {
                    candidates.extend(states);
                }
            }
            if extra {
                for pressure in [false, true] {
                    let limit = if ops.len() > 48 { opt.limit.min(work_done() + 1_000_000) } else { opt.limit };
                    let trial = Options { limit, beam: opt.beam.max(16), max_moves: opt.max_moves.max(4), max_swap: opt.max_swap.max(5), pressure, ..*opt };
                    if let Ok(states) = run_with(ops, vec![start.clone()], &mut need.clone(), self.p, &trial, tidy) {
                        candidates.extend(states);
                    }
                }
            }
            // On long straight-line turns compare the original order and
            // the pressure schedule locally. Keep spills within DUP16 as
            // an alternative to waiting for an operand to become unreachable.
            if opt.bounded_joins && opt.hot && self.in_body && ops.len() > 48 && (opt.places > 16 || self.focused && opt.places > 0) {
                for (pressure, places) in [(!opt.pressure, opt.places), (false, 15), (true, 15)] {
                    let trial = Options { pressure, places, limit: opt.limit.min(work_done() + 1_000_000), ..*opt };
                    if let Ok(states) = run_with(ops, vec![start.clone()], &mut need.clone(), self.p, &trial, tidy) {
                        candidates.extend(states);
                    }
                }
            }
            if opt.cascade && start.mem.is_empty() && ops.iter().any(|o| o.call.is_some()) {
                let mut counts = need.clone();
                if let Some(trial) = stage_calls(ops, &mut counts) {
                    let search = Options { places: 0, pressure: false, ..*opt };
                    if let Ok(states) = run_with(&trial, vec![start.clone()], &mut counts, self.p, &search, tidy) {
                        candidates.extend(states.into_iter().filter(|s| s.stack.iter().all(|&v| (v as usize) < need.len()) && s.mem.is_empty()));
                    }
                }
            }
            if opt.pin && start.mem.is_empty() && ops.len() <= 192 {
                let id = need.len() as u32;
                if let Some((trial, uses)) = pinned(ops, id) {
                    let mut counts = need.clone();
                    counts.push(uses);
                    let search = Options { places: 0, pressure: false, ..*opt };
                    if let Ok(states) = run_with(&trial, vec![start.clone()], &mut counts, self.p, &search, tidy) {
                        candidates.extend(states.into_iter().filter(|s| s.mem.is_empty() && !s.stack.contains(&id)));
                    }
                }
            }
            let mut beam = run_with(ops, vec![start], need, self.p, opt, tidy)?;
            beam.extend(candidates);
            if opt.pin {
                beam.sort_by_cached_key(|s| (s.cost, s.chunks().iter().map(|c| c.0.len()).sum::<usize>()));
            }
            beam
        };
        if opt.places > 0 && (self.local || !self.low.loops.is_empty()) {
            // A branch's last pseudo-op consumes its test in the model.
            // JUMPI has yet to consume it on the machine. Keep that word
            // on top, above every reload.
            let branch = ops.last().is_some_and(|op| op.result.is_none() && op.tail.is_empty() && (op.req.len() == 1 || (!tidy && !op.req.is_empty())));
            let depth = if branch { ops.last().unwrap().req.len() } else { 0 };
            if depth > 16 {
                beam.retain(|s| s.mem.is_empty());
                if beam.is_empty() { return Err("reload would separate branch operands".into()); }
            }
            for state in &mut beam {
                let (mut stack, cost, mut bytes) = if branch {
                    (state.stack.clone(), 0, Vec::new())
                } else { cleared(&state.stack, need) };
                state.cost += cost;
                finish_spills(state, &mut stack, &mut bytes, depth, spill_base, self.opt.kept_from, self.p);
                state.stack = stack;
                state.code = Some(Rc::new(Chunk { prev: state.code.take(), bytes, wit: None, call: None }));
            }
        }
        if !under.is_empty() {
            for state in &mut beam { state.stack.splice(..0, under.iter().copied()); }
        }
        Ok(beam)
    }

    /// Schedule `ops` from `at` and append the cheapest result.
    fn run(&mut self, ops: &[Op], at: At, need: &mut Vec<u32>) -> Result<At, String> {
        self.run_with(ops, at, need, false, false)
    }

    /// The same; with `tidy` no dead copy of an operand is left behind.
    fn run_with(&mut self, ops: &[Op], at: At, need: &mut Vec<u32>, tidy: bool, spine: bool) -> Result<At, String> {
        if ops.is_empty() {
            return Ok(at);
        }
        // Allocate directly in the free suffix. A nested frame and any
        // transient restack start above the whole reserved window. The
        // region generator identifies this window relative to the pool.
        let mut base = self.opt.kept_from;
        if spine && self.opt.keep_spills && !self.in_body && self.park_from != 0
            && !self.pool.is_empty() && self.mem.is_empty() {
            self.parked.retain(|&v,_| need[v as usize] != 0);
            base = self.parked.values().fold(self.park_from, |p, &q| p.max(q + 32));
        }
        let beam = self.segment(ops, at.stack, need, tidy, base)?;
        let best = beam.iter().min_by_key(|s| s.cost).expect("beam is never empty here");
        if base < self.opt.kept_from {
            for &(v, slot) in &best.mem {
                let addr = base + 32 * slot as usize;
                self.parked.insert(v, addr);
            }
            if best.top > 0 {
                self.inner_end = self.inner_end.max(base + 32 * best.top as usize);
            }
        } else {
            (self.mem, self.mem_top) = (best.mem.clone(), best.top);
        }
        let saved = self.append(best);
        Ok(At { stack: best.stack.clone(), cost: at.cost + best.cost - saved })
    }

    /// Schedule `ops` from `at`, then swaps and pops to a layout `done` accepts:
    /// of the schedules the search ends with, the cheapest once it is there,
    /// which need not be the cheapest before.
    fn run_to(&mut self, ops: &[Op], at: At, need: &mut Vec<u32>, done: impl Fn(&[u32]) -> bool, toward: Option<&[u32]>) -> Result<At, String> {
        if ops.is_empty() {
            return self.settle(at, need, done, toward);
        }
        let beam = self.segment(ops, at.stack, need, false, self.opt.kept_from)?;
        // The cheapest before goes first and stays unless another is cheaper there.
        let first = beam.iter().min_by_key(|s| s.cost).expect("beam is never empty here");
        let mut best: Option<(u32, &State, Vec<u32>, Vec<u8>)> = None;
        for state in std::iter::once(first).chain(&beam) {
            let route = if self.in_body && self.body_opt.places > 0 {
                toward.and_then(|target| {
                    if self.opt.bounded_joins {
                        if let Some(route) = cycle_order(&state.stack, target) { return Some(route); }
                    }
                    restore_order(&state.stack, target)
                }).filter(|(stack, ..)| done(stack))
            } else {
                self.dropping_first(&state.stack, need, &done, toward)
            };
            let Some((stack, cost, bytes)) = route else { continue };
            if best.as_ref().is_none_or(|b| state.cost + cost < b.0) {
                best = Some((state.cost + cost, state, stack, bytes));
            }
        }
        if best.is_none() && (self.local || self.in_body && self.body_opt.places > 0) {
            if let Some(target) = toward.filter(|t| done(t)) {
                for state in &beam {
                    if !state.mem.is_empty() { continue; }
                    if let Some((cost, bytes)) = self.restack(&state.stack, target.iter().copied(), &[], &[]) {
                        if best.as_ref().is_none_or(|b| state.cost + cost < b.0) {
                            best = Some((state.cost + cost, state, target.to_vec(), bytes));
                        }
                    }
                }
                if let Some((_, state, ..)) = best {
                    self.mem_top = self.mem_top.max(state.stack.len() as u16);
                }
            }
        }
        let (cost, state, stack, moves) = best.ok_or("no swaps and pops reach the required stack after a segment")?;
        (self.mem, self.mem_top) = (state.mem.clone(), self.mem_top.max(state.top));
        let cost = cost - self.append(state);
        self.steps += instructions(&moves);
        self.code.extend(moves);
        Ok(At { stack, cost: at.cost + cost })
    }

    // Freeze the common prefix and construct a reachable suffix using
    // only POP, SWAP, DUP and immediate loads. Each settled slot stays
    // put, so no search over permutations is necessary.
    fn permute(&self, start: &[u32], wanted: &[u32], keep: usize, imms: &[U256], places: &[Option<usize>]) -> Option<(u32,Vec<u8>)> {
        if start.len().max(wanted.len()) - keep > 17 { return None; }
        let mut stack = start.to_vec();
        let mut bytes = Vec::new();
        let mut cost = 0;
        let swap = |stack: &mut [u32], i: usize, bytes: &mut Vec<u8>, cost: &mut u32| {
            let top = stack.len()-1;
            if i != top {
                stack.swap(i,top);
                bytes.push(0x8f + (top-i) as u8);
                *cost += 3;
            }
        };
        let mut i = keep;
        while i < stack.len() {
            let v = stack[i];
            if stack[keep..=i].iter().filter(|&&x| x == v).count() > wanted[keep..].iter().filter(|&&x| x == v).count() {
                swap(&mut stack,i,&mut bytes,&mut cost);
                stack.pop();
                bytes.push(0x50);
                cost += 2;
            } else { i += 1; }
        }
        for (i,&v) in wanted.iter().enumerate().skip(keep) {
            if stack[keep..].iter().filter(|&&x| x == v).count() >= wanted[keep..=i].iter().filter(|&&x| x == v).count() { continue; }
            if let Some(d) = stack.iter().rev().take(16).position(|&x| x == v) {
                bytes.push(0x80 + d as u8);
                cost += 3;
            } else if v & IMM != 0 {
                let j = (v & !IMM) as usize;
                if let Some(Some(addr)) = places.get(j) {
                    bytes.extend(push_bytes(U256::from(*addr)));
                    bytes.push(0x51);
                    cost += 6;
                } else {
                    let (push, gas) = push_const(*imms.get(j)?, (!self.opt.objects).then_some(if self.in_body { self.body_opt.runs } else { self.opt.runs }));
                    bytes.extend(push);
                    cost += gas;
                }
            } else { return None; }
            stack.push(v);
        }
        for (i,&v) in wanted.iter().enumerate().skip(keep) {
            if stack[i] == v { continue; }
            let j = stack.iter().rposition(|&x| x == v)?;
            if j <= i { return None; }
            swap(&mut stack,j,&mut bytes,&mut cost);
            swap(&mut stack,i,&mut bytes,&mut cost);
        }
        (stack == wanted).then_some((cost,bytes))
    }

    fn restack(&self, start: &[u32], wanted: impl Iterator<Item=u32>, imms: &[U256], places: &[Option<usize>]) -> Option<(u32, Vec<u8>)> {
        if start.len() > u16::MAX as usize || start.iter().any(|v| v & IMM != 0) { return None; }
        let slot = |i: usize| push_bytes(U256::from(self.opt.kept_from + 32*i));
        let wanted: Vec<_> = wanted.collect();
        // Leave the common prefix on the stack. Spill just the suffix,
        // plus prefix values too deep to duplicate after rebuilding.
        let mut keep = start.iter().zip(&wanted).take_while(|(x,y)| x == y).count();
        if self.opt.max_moves < 4 {
            if let Some(path) = self.permute(start, &wanted, keep, imms, places) { return Some(path); }
        }
        for (j,&v) in wanted.iter().enumerate().skip(keep) {
            if v & IMM != 0 { continue; }
            let i = start.iter().rposition(|&x| x == v)?;
            if i < keep && j - i > 16 { keep = i; }
        }
        let mut bytes = Vec::new();
        let mut cost = 0;
        for i in (keep..start.len()).rev() {
            if wanted[keep..].contains(&start[i]) {
                bytes.extend(slot(i));
                bytes.push(0x52);
                cost += 6;
            } else {
                bytes.push(0x50);
                cost += 2;
            }
        }
        for (j,&v) in wanted.iter().enumerate().skip(keep) {
            if v & IMM != 0 {
                if let Some(Some(addr)) = places.get((v & !IMM) as usize) {
                    bytes.extend(push_bytes(U256::from(*addr)));
                    bytes.push(0x51);
                    cost += 6;
                    continue;
                }
                let n = *imms.get((v & !IMM) as usize)?;
                cost += if n.is_zero() { 2 } else { 3 };
                bytes.extend(push_bytes(n));
            } else if let Some(depth) = wanted[..j].iter().rev().take(16).position(|&x| x == v) {
                bytes.push(0x80 + depth as u8);
                cost += 3;
            } else {
                let i = start.iter().rposition(|&x| x == v)?;
                if i < keep { return None; }
                bytes.extend(slot(i));
                bytes.push(0x51);
                cost += 6;
            }
        }
        Some((cost, bytes))
    }

    /// Swaps and pops from `at` to a layout `done` accepts.
    fn settle(&mut self, at: At, need: &[u32], done: impl Fn(&[u32]) -> bool, toward: Option<&[u32]>) -> Result<At, String> {
        let (stack, cost, bytes) = self.dropping_first(&at.stack, need, &done, toward).or_else(|| {
            if !self.local || self.in_body || !self.mem.is_empty() { return None; }
            let target = toward.map(Vec::from).unwrap_or_else(|| at.stack.iter().enumerate()
                .filter_map(|(i,&v)| (v & IMM == 0 && need[v as usize] > 0 && !at.stack[..i].contains(&v)).then_some(v)).collect());
            if !done(&target) { return None; }
            let (cost, bytes) = self.restack(&at.stack, target.iter().copied(), &[], &[])?;
            self.mem_top = self.mem_top.max(at.stack.len() as u16);
            Some((target, cost, bytes))
        }).ok_or_else(|| format!("no swaps and pops reach the required layout from {} slots (local {}, body {}, target {:?})", at.stack.len(), self.local, self.in_body, toward.map(|v| v.len())))?;
        self.steps += instructions(&bytes);
        self.code.extend(bytes);
        Ok(At { stack, cost: at.cost + cost })
    }

    /// `settle`; but where arrays are kept, the length of one no test
    /// reads lies dead under a state, in what a loop left and in what a
    /// function was given, so several copies at once are dead and too
    /// far apart for the search, which then fails after all its work:
    /// five or more, or three in a stack of twelve, are dropped first,
    /// one at a time, and the search starts from what is left. Fewer are
    /// left to the search, which drops them for less where it ends.
    /// Where the layout to come to is known whole (`toward`: where the
    /// sides of a branch meet, where a turn ends), the copies are also
    /// dropped toward it (`cleared_toward`), and the cheaper of the two
    /// is kept.
    fn dropping_first(&self, start: &[u32], need: &[u32], done: &impl Fn(&[u32]) -> bool, toward: Option<&[u32]>) -> Option<(Vec<u32>, u32, Vec<u8>)> {
        let bounded = self.opt.bounded_joins && start.len() > 7;
        if self.local || bounded {
            let (clean, spent, mut code) = cleared(start, need);
            if done(&clean) { return Some((clean, spent, code)); }
            if let Some((stack, cost, bytes)) = toward.and_then(|t| restore_order(&clean, t)).filter(|(s, ..)| done(s)) {
                code.extend(bytes);
                return Some((stack, spent + cost, code));
            }
            // A long frame can have factorially many permutations.
            // Use the caller's deterministic restack in bounded mode.
            if bounded || self.opt.max_moves < 4 && start.len() > 7 { return None; }
        }
        let dead = (0..start.len()).filter(|&at| start[at] & IMM == 0 && (need[start[at] as usize] == 0 || start[..at].contains(&start[at]))).count();
        if self.arrays && (dead >= 5 || dead >= 3 && start.len() >= 12) {
            let then = |(stack, cost, mut bytes): (Vec<u32>, u32, Vec<u8>)| {
                let (stack, more, rest) = settle_search(&stack, need, done)?;
                bytes.extend(rest);
                Some((stack, cost + more, bytes))
            };
            // No search where its answer is known: the two the same, or
            // the one already there for no more than the other's drops.
            let plain = cleared(start, need);
            let aimed = toward.map(|layout| cleared_toward(start, need, layout)).filter(|aimed| *aimed != plain);
            if let Some(aimed) = aimed.as_ref().filter(|aimed| aimed.1 <= plain.1 && done(&aimed.0)) {
                return Some(aimed.clone());
            }
            let (plain, aimed) = (then(plain), aimed.and_then(then));
            match (plain, aimed) {
                (Some(plain), Some(aimed)) => return Some(if aimed.1 < plain.1 { aimed } else { plain }),
                (Some(found), None) | (None, Some(found)) => return Some(found),
                (None, None) => {}
            }
        }
        settle(start, need, done)
    }

    /// Reads of each value by `region` and the arms inside it.
    fn reads(&self, region: usize, into: &mut Vec<u32>) {
        // Each requirement tested here reads its value.
        for ask in self.asks.get(&region).into_iter().flatten().filter(|ask| matches!(ask.2, Ask::Here(_))) {
            into[ask.1 as usize] += 1;
        }
        for id in 0..self.low.ops.len() {
            if self.region[id] != region {
                continue;
            }
            for op in &self.ops[id] {
                for v in op.values() {
                    into[v as usize] += 1;
                }
            }
            if let Some(&l) = self.first.get(&id) {
                self.enter(l, &self.shapes[l]).values().for_each(|v| into[v as usize] += 1);
                self.stored_before(l).iter().flat_map(|op| op.values()).for_each(|v| into[v as usize] += 1);
            }
            // A branch, at the first of its choices.
            if let (LOp::Ite(c, ..), Some(&(taken, other))) = (self.low.ops[id], self.arms.get(&id)) {
                self.reads(taken, into);
                self.reads(other, into);
                // A chain's first branch reads the node, and the others nothing.
                match self.switches.get(&id) {
                    Some(switch) => into[switch.sel as usize] += 1,
                    None if self.chained.contains(&id) => {}
                    None => into[c as usize] += 1,
                }
                for (choice, x, y) in self.chosen(id) {
                    for op in self.arm_end(choice, x).iter().chain(&self.arm_end(choice, y)) {
                        for v in op.values() {
                            into[v as usize] += 1;
                        }
                    }
                }
            }
        }
    }

    /// Bring the condition of a branch to the top and take it off.
    fn branch_ops(&self, c: u32, need: &mut [u32]) -> Vec<Op> {
        let mut ops = self.arm_end(c as usize, c);
        if ops[0].req == [IMM] { need[c as usize] -= 1; }
        ops[0].result = None;
        ops
    }

    /// Peel a single-use predicate at the end of this basic block.
    /// Its operand is still needed once, now by the jump itself.
    fn predicate(&self, pending: &mut Vec<Op>, need: &mut [u32], c: u32, invert: bool, exiting: bool) -> (u32, bool, bool) {
        if (!self.opt.reduce && !exiting) || need[c as usize] != 1 { return (c,false,false); }
        let unary = |v: u32, op: &Op| match self.low.ops[v as usize] {
            LOp::IsZero(x) if op.req == [x] => Some(x),
            LOp::Eq(x,k) if op.req == [x, IMM] && matches!(self.low.ops[k as usize], LOp::Num(n) if n.is_zero()) => Some(x),
            _ => None,
        };
        let Some(last) = pending.last().filter(|o| o.result == Some(c)) else { return (c,false,false) };
        let Some(x) = unary(c,last) else { return (c,false,false) };
        if let [.., prev, _] = pending.as_slice() {
            if prev.result == Some(x) && need[x as usize] == 1 {
                if let Some(y) = unary(x,prev) {
                    pending.truncate(pending.len()-2);
                    need[c as usize] = 0;
                    need[x as usize] = 0;
                    return (y,false,false);
                }
                if !invert && !exiting && matches!(self.low.ops[c as usize], LOp::IsZero(_)) && prev.tail == [0x14] {
                    // Keep the operands in source order for xorJump.
                    pending.pop();
                    let eq = pending.last_mut().unwrap();
                    eq.req.reverse();
                    eq.commutes = false;
                    eq.tail.clear();
                    eq.result = None;
                    eq.wit = None;
                    eq.gas = 0;
                    need[c as usize] = 0;
                    need[x as usize] = 0;
                    return (c,false,true);
                }
            }
        }
        if !invert { return (c,false,false); }
        pending.pop();
        need[c as usize] = 0;
        (x,true,false)
    }

    /// The choices of the branch `id` leads that its join gives a value,
    /// each with the value of its side taken and of its other side.
    fn chosen(&self, id: usize) -> Vec<(usize, u32, u32)> {
        let sides = |choice: usize| match self.low.ops[choice] {
            LOp::Ite(_, x, y) => (choice, x, y),
            _ => panic!("operation {choice} is no branch"),
        };
        self.members[&id].iter().filter(|choice| !self.loose.contains(choice)).map(|&choice| sides(choice)).collect()
    }

    /// Jump on failure. Two combined checks still have separate failure
    /// costs in the comparison with the layout that tested them in order.
    fn reject(&mut self, mut at: At, asked: usize, pair: Option<usize>) -> At {
        let label = self.failure.unwrap_or_else(|| self.label());
        self.failure = Some(label);
        let id = self.position[self.required[asked].0];
        if let Some(next) = pair {
            self.cut(&format!("BOTH {id} {}", self.position[self.required[next].0]));
            self.code.push(0x17);
            at.cost += 3;
        }
        self.push_label(label);
        if pair.is_some() {
            self.steps = 0; // BOTH checks OR, PUSH and JUMPI together.
        } else {
            self.cut(&format!("REQUIRE {id}"));
            self.plan.push("REVERT 3".into());
        }
        at.cost += 13;
        self.marks.push((self.code.len(), Mark::Fail(at.cost as i64)));
        self.code.push(0x57);
        for asked in std::iter::once(asked).chain(pair) {
            self.paths.push(at.cost);
            self.trace.last_mut().unwrap().push(Step::Revert { asked, upto: at.cost, tail: 5 });
        }
        at
    }

    /// Combine consecutive empty failures in a short, pure decoder
    /// prefix. Keep the operands in source order for bothZero_sound.
    fn paired_check(&self, done: usize, pending: &[Op], need: &[u32]) -> Option<(usize, u32, u32, u32, usize)> {
        let zero = |i: usize| {
            let &(asked, v, Ask::Here(at)) = self.asks[&0].get(i)? else { return None };
            let (id, data) = &self.required[asked];
            let LOp::IsZero(x) = self.low.ops[*id] else { return None };
            (*id == v as usize && data.is_empty() && need[*id] == 1).then_some((asked, v, x, at))
        };
        let (_, value, a, start) = zero(done)?;
        let (next, z, b, Some(end)) = zero(done + 1)? else { return None };
        let start = start.unwrap_or(0);
        (end > start && end - start <= 4
            && matches!(self.low.ops[a as usize], LOp::Value)
            && matches!(self.low.ops[b as usize], LOp::Lt(..))
            && self.order[start + 1..=end].iter().all(|&i| matches!(self.low.ops[i],
                LOp::Size | LOp::Num(_) | LOp::Lt(..) | LOp::IsZero(_)))
            && pending.iter().any(|op| op.result == Some(value) && op.req == [a]))
            .then_some((next, z, a, b, end))
    }

    /// Test the requirements of `region` that are due: each in its turn,
    /// once its value is there. `upto` is the place in the order of the
    /// operation just done, or none at the region's start.
    fn due(&mut self, region: usize, upto: Option<usize>, pending: &mut Vec<Op>, mut at: At, need: &mut Vec<u32>) -> Result<At, String> {
        loop {
            let done = self.asked.get(&region).copied().unwrap_or(0);
            let Some(&(asked, value, Ask::Here(after))) = self.asks.get(&region).and_then(|asks| asks.get(done)) else { break };
            if after.is_some_and(|after| upto.is_none_or(|upto| upto < after)) {
                break;
            }
            if region == 0 && self.compact {
                if let Some((next, z, a, b, end)) = self.paired_check(done, pending, need) {
                    if upto.is_none_or(|p| p < end) { break; }
                    if pending.last().is_some_and(|op| op.result == Some(z) && op.req == [b]) {
                        pending.retain(|op| op.result != Some(value) && op.result != Some(z));
                        need[value as usize] = 0;
                        need[z as usize] = 0;
                        let mut test = self.branch_ops(a, need);
                        test[0].req.push(b);
                        pending.extend(test);
                        at = self.run_with(&std::mem::take(pending), at, need, false, true)?;
                        self.asked.insert(region, done + 2);
                        at = self.reject(at, asked, Some(next));
                        continue;
                    }
                }
            }
            self.asked.insert(region, done + 1);
            at = self.require(asked, value, pending, at, need, region == 0)?;
        }
        Ok(at)
    }

    /// Test requirement `asked` on `value`, its node or what its node is
    /// on this side of a branch: jump over a REVERT with its data where it
    /// holds.
    fn require(&mut self, asked: usize, value: u32, pending: &mut Vec<Op>, at: At, need: &mut Vec<u32>, spine: bool) -> Result<At, String> {
        let (id, data) = self.required[asked].clone();
        let data = &data[..];
        if self.compact && spine && data.is_empty() && id == value as usize && need[id] == 1 {
            if let LOp::IsZero(x) = self.low.ops[id] {
                if pending.last().is_some_and(|op| op.result == Some(value) && op.req == [x]) {
                    pending.pop();
                    need[id] = 0;
                    pending.extend(self.branch_ops(x, need));
                    let at = self.run_with(&std::mem::take(pending), at, need, false, spine)?;
                    return Ok(self.reject(at, asked, None));
                }
            }
        }
        let (test, _, xor) = self.predicate(pending, need, value, false, self.turn);
        if !xor { pending.extend(self.branch_ops(test, need)); }
        let mut at = self.run_with(&std::mem::take(pending), at, need, false, spine)?;
        let holds = self.label();
        self.jump_target(holds, xor, &mut at);
        self.cut(&format!("REQUIRE {}", self.position[id]));
        let jumpi = self.code.len();
        self.code.push(0x57);
        // PUSH2 and the JUMPI not taken; what the revert itself costs is the data's.
        self.paths.push(at.cost + 13);
        let before = self.code.len();
        // The data into memory from 0, a word at a time: each word's bytes
        // up to its last that is not zero, pushed as a number and shifted to
        // the top. Then the length and the offset.
        for (i, word) in data.chunks(32).enumerate() {
            let kept = word.iter().rposition(|&byte| byte != 0).map_or(0, |last| last + 1);
            self.code.extend(push_bytes(U256::from_be_slice(&word[..kept])));
            if kept > 0 && kept < 32 {
                self.code.extend([0x60, 8 * (32 - kept) as u8, 0x1b]);
            }
            self.code.extend(push_bytes(U256::from(32 * i)));
            self.code.push(0x52);
        }
        self.code.extend(push_bytes(U256::from(data.len())));
        self.code.push(0x5f);
        self.plan.push(format!("REVERT {}", instructions(&self.code[before..])));
        self.code.push(0xfd);
        self.marks.push((jumpi, Mark::Revert(at.cost as i64 + 13, revert_gas(&self.code[before..]))));
        self.trace.last_mut().expect("a list of steps").push(Step::Revert { asked, upto: at.cost + 13, tail: revert_gas(&self.code[before..]) });
        self.place(holds);
        // PUSH2, JUMPI and the JUMPDEST.
        Ok(At { stack: at.stack, cost: at.cost + 14 })
    }

    /// The arm's value becomes the value of `ite`: no instruction, a new name.
    fn arm_end(&self, ite: usize, value: u32) -> Vec<Op> {
        let (req, imms) = match self.low.ops[value as usize] {
            LOp::Const(c) | LOp::Num(c) if !self.pinned(value) => (vec![IMM], vec![c]),
            _ => (vec![value], vec![]),
        };
        vec![Op { req, imms, commutes: false, result: Some(ite as u32), tail: vec![], gas: 0, wit: None, places: vec![], more: vec![], call: None }]
    }

    fn pinned(&self, id: u32) -> bool {
        self.pins.contains(&id)
    }

    /// The loop's initial values on top, component 0 topmost: they become
    /// its state. A count that is computed goes above them: it becomes the
    /// counter. One that is a calldata word is loaded there by `lay_loop`.
    fn enter(&self, l: usize, shape: &Shape) -> Op {
        let (mut req, mut imms) = (Vec::new(), Vec::new());
        let (count, size) = (self.low.loops[l].count.expect("a loop has a count"), self.low.loops[l].init.len());
        let on_top = shape.order.last() == Some(&size);
        for &slot in &shape.order {
            let v = if slot == size { count } else { self.low.loops[l].init[slot] };
            match self.low.ops[v as usize] {
                // Loaded on top of the others by `lay_loop`, or before them.
                LOp::Word(_) if slot == size && on_top => {}
                LOp::Word(_) if slot == size => req.push(self.loops[l].loaded),
                LOp::Const(c) | LOp::Num(c) if !self.pinned(v) => {
                    req.push(IMM | imms.len() as u32);
                    imms.push(c);
                }
                _ => req.push(v),
            }
        }
        Op { req, imms, commutes: false, result: None, tail: vec![], gas: 0, wit: None, places: vec![], more: vec![], call: None }
    }

    // Estimate the one-time shuffle from the actual enclosing stack.
    // Preserve values read after entry, including duplicate arguments.
    fn entry_cost(&self, l: usize, shape: &Shape, at: &At, need: &[u32]) -> Option<u32> {
        let mut op = self.enter(l, shape);
        let mut left = need.to_vec();
        let mut stack = at.stack.clone();
        let mut gas = 0;
        let loaded = self.loops[l].loaded;
        if op.req.contains(&loaded) { stack.push(loaded); left[loaded as usize] += 1; }
        if matches!(self.low.ops[self.low.loops[l].count? as usize], LOp::Word(_)) { gas += 6; }
        op.places.resize(op.imms.len(), None);
        for v in &mut op.req {
            if *v & IMM != 0 { continue; }
            left[*v as usize] = left[*v as usize].checked_sub(1)?;
            if let Some(&slot) = self.parked.get(v) {
                *v = IMM | op.imms.len() as u32;
                op.imms.push(U256::ZERO);
                op.places.push(Some(slot));
            }
        }
        let live = stack.iter().copied().filter(|&v| left[v as usize] > 0);
        let (shuffle, _) = self.restack(&stack, live.chain(op.req.iter().copied()), &op.imms, &op.places)?;
        Some(gas + shuffle)
    }

    /// The stores made once before loop `l`: each word its turns find in
    /// memory, at its offset.
    fn stored_before(&self, l: usize) -> Vec<Op> {
        let store = |&(v, offset): &(u32, usize)| {
            let (req, imms) = match self.low.ops[v as usize] {
                LOp::Const(c) | LOp::Num(c) if !self.pinned(v) => (vec![IMM], vec![c]),
                _ => (vec![v], vec![]),
            };
            let mut tail = push_bytes(U256::from(offset));
            tail.push(0x52);
            // Offset 0 is a PUSH0.
            let gas = if offset == 0 { 5 } else { 6 };
            Op { req, imms, commutes: false, result: None, tail, gas, wit: None, places: vec![], more: vec![], call: None }
        };
        self.loops[l].pre.iter().map(store).collect()
    }

    /// Lay out loop `l`: its head, its body, and the way out.
    fn lay_loop(&mut self, l: usize, spine: bool, at: At, need: &mut Vec<u32>) -> Result<At, String> {
        let (count, size) = (self.low.loops[l].count.expect("a loop has a count"), self.low.loops[l].init.len());
        let ids = self.loops[l].clone();

        // Nothing dead rides through the loop, and nothing computed before it:
        // only p, constants and calldata words may stay under the state.
        let alive = need.clone();
        let clean = |stack: &[u32]| stack.iter().all(|&v| alive[v as usize] > 0 && stack.iter().filter(|&&s| s == v).count() == 1);
        let at = self.settle(at, &alive, clean, None)?;
        // Each table of the body into memory: its words up to the mask, entry 0 first.
        let mut copied = 0;
        for (t, &(place, words)) in self.tables[l].clone().iter().enumerate() {
            if words == 0 { continue; }
            let table = &self.low.loops[l].body.tables[t];
            self.code.extend(push2(32 * words));
            self.code.push(0x61);
            self.refs.push((self.code.len(), self.data.len()));
            self.code.extend([0, 0]);
            self.code.extend(push2(place));
            self.code.push(0x39);
            self.steps += 4;
            for i in 0..words {
                self.data.extend(table.get(i).copied().unwrap_or_default().to_be_bytes::<32>());
            }
            // What the memory costs is counted once, for the whole code.
            copied += 12 + 3 * words as u32;
        }
        let at = At { stack: at.stack, cost: at.cost + copied };
        // What the loop starts from is under its state for good: moved, not copied.
        // Match a nested guarded frame to the enclosing stack. Move
        // last uses in place, then push duplicates and literals above.
        if self.opt.reduce && self.inner[l].guard.is_some() && !self.shapes[l].order.contains(&size) {
            let init = &self.low.loops[l].init;
            self.shapes[l].order.sort_by_key(|&j| {
                let v = init[j];
                at.stack.iter().position(|&x| x == v && need[v as usize] == 1).unwrap_or(usize::MAX)
            });
        }
        // If the loop reads an invariant already resident in a parent
        // slot, borrow that slot for the whole turn. The parent cannot
        // recycle it until control returns, including on zero trips.
        let lp = &self.low.loops[l];
        if self.nested[l].is_some() && self.inner[l].guard.is_none() && !self.parked.is_empty() && self.scout.is_none() {
            // A memory slot carries one assertion at a loop head. If
            // two columns enter with the same word (e.g. a count and
            // a length), keep a distinct stack witness for the other.
            let mut borrowed = std::collections::BTreeSet::new();
            self.shapes[l].order.retain(|&j| {
                if j != size && self.parked.contains_key(&lp.init[j])
                    && lp.body.ops[lp.body.outputs[j] as usize] == LOp::Var(j as u32)
                    && (need[ids.after[j] as usize] == 0 || spine)
                    && borrowed.insert(self.parked[&lp.init[j]])
                {
                    if need[ids.after[j] as usize] > 0 {
                        self.parked.insert(ids.after[j], self.parked[&lp.init[j]]);
                    }
                    need[lp.init[j] as usize] -= 1;
                    return false;
                }
                true
            });
        }
        if self.opt.align_turns && self.scout.is_none() && lp.body.loops.is_empty()
            && self.shapes[l].order.len() <= 12 && self.shapes[l].order.len() > 1
        {
            // The opaque prefix is carried unchanged. Try moving the
            // recurrence and counter relative to one another before
            // committing to the entry shuffle. Keep parked slots out of
            // the search and never materialize a dropped counter.
            let current = &self.shapes[l];
            let work = super::WORK.with(|w| w.get());
            let untried = super::UNTRIED.with(|f| f.get());
            let mut best = current.clone();
            let turns = match self.low.ops[count as usize] {
                LOp::Num(k) => u64::try_from(k).unwrap_or(u64::MAX),
                _ => self.opt.turns,
            };
            let price = |shape: &Shape| -> Option<u128> {
                let body = self.turn_of(l, shape, &[], need).ok()?;
                if !self.opt.entry_cost { return Some(body.into()); }
                let entry = self.entry_cost(l, shape, &at, need)?;
                Some(u128::from(entry) + u128::from(turns) * u128::from(body))
            };
            let mut cost = price(current).unwrap_or(u128::MAX);
            let n = current.order.len();
            let top = n.saturating_sub(3);
            let near = (top..n).flat_map(|i| (i + 1..n).map(move |j| (i, j)));
            // Try bringing deeper slots to the top. Bound both
            // the number of trials and the work spent on extra turns.
            let deep = (0..top).map(|i| (i, n - 1)).take(if self.opt.entry_cost { 6 } else { 0 });
            let mut budget = 500_000u64;
            for (i, j) in near.chain(deep) {
                if i < top && budget == 0 { break; }
                let mut trial = current.clone();
                trial.order.swap(i, j);
                super::WORK.with(|w| w.set(work));
                if let Some(gas) = price(&trial) {
                    if gas < cost { best = trial; cost = gas; }
                }
                if i < top { budget = budget.saturating_sub(work_done() - work); }
            }
            super::WORK.with(|w| w.set(work));
            super::UNTRIED.with(|f| f.set(untried));
            self.shapes[l] = best;
        }
        let shape = self.shapes[l].clone();
        let head = Head::of(&self.low.loops[l].body, &self.inner[l], &shape.order, self.opt.reduce)?;
        let on_top = shape.order.last() == Some(&size);
        let mut entering = Vec::new();
        if let (LOp::Word(offset), false, None) = (self.low.ops[count as usize], on_top, head.guard) {
            let loaded = self.loops[l].loaded;
            need[loaded as usize] += 1;
            entering.push(Op { req: vec![IMM], imms: vec![U256::from(offset)], commutes: false, result: Some(loaded), tail: vec![0x35], gas: 3, wit: None, places: vec![], more: vec![], call: None });
        }
        entering.extend(self.stored_before(l));
        entering.extend(self.delayed.remove(&l).unwrap_or_default());
        for &(offset, value) in &ids.literals {
            let mut tail = push_bytes(U256::from(offset));
            tail.push(0x52);
            entering.push(Op { req: vec![IMM], imms: vec![value], commutes: false, result: None,
                tail, gas: 6, wit: None, places: vec![], more: vec![], call: None });
            self.plan.push(format!("SEED {} {offset}", self.numbers[l]));
        }
        entering.push(self.enter(l, &shape));
        let mut at = at;
        if !self.in_body && self.opt.places > 0 && self.mem.is_empty() && at.stack.len() > 17
            && !(self.local && self.opt.max_moves < 4) {
            // An operand buried beyond SWAP16 before the entry can
            // be brought back by parking the suffix in scratch, then
            // reloading the operands last. Nothing survives in memory.
            let req = &entering.last().unwrap().req;
            if let Some(i) = at.stack.iter().position(|v| req.contains(v)) {
                let width = at.stack.len() - i;
                if width > 17 && width <= u16::MAX as usize {
                    let mut order: Vec<_> = (i..at.stack.len()).collect();
                    order.sort_by_key(|&j| req.contains(&at.stack[j]));
                    for (step,j) in (i..at.stack.len()).rev().chain(order.iter().copied()).enumerate() {
                        self.code.extend(push_bytes(U256::from(self.opt.kept_from + (j-i)*32)));
                        self.code.push(if step < width { 0x52 } else { 0x51 });
                        self.steps += 2;
                        at.cost += 6;
                    }
                    self.mem_top = self.mem_top.max(width as u16);
                    let tail: Vec<_> = order.iter().map(|&j| at.stack[j]).collect();
                    at.stack[i..].copy_from_slice(&tail);
                }
            }
        }
        let at = self.run_with(&entering, at, need, true, false)?;
        // Under the state the loop's code sees p, constants and calldata
        // words. What else is still read after the loop, and in a function
        // its return address, goes under those: the loop's code does not
        // reach there, and the checker follows it with that part put aside.
        let p = self.p;
        let low = self.low;
        let minus = self.minus;
        let kept = move |v: u32| Some(v) == minus || v == p || matches!(low.ops.get(v as usize), Some(LOp::Const(_) | LOp::Num(_) | LOp::Input(_) | LOp::Word(_)));
        let ordered = |under: &[u32]| {
            let first = under.iter().position(|&v| kept(v)).unwrap_or(under.len());
            under[first..].iter().all(|&v| kept(v))
        };
        let at = if ordered(&at.stack) {
            at
        } else {
            // The state is on the stack by now, in the names it has at the test.
            let entered = shape.order.len() - if on_top && matches!(self.low.ops[count as usize], LOp::Word(_)) { 1 } else { 0 };
            let top: Vec<u32> = shape.order[..entered].iter().map(|&slot| if slot == size { ids.ctr } else { ids.state[slot] }).collect();
            let mut alive = need.clone();
            top.iter().for_each(|&v| alive[v as usize] += 1);
            let under = at.stack.len();
            let with: Vec<u32> = at.stack.iter().chain(&top).copied().collect();
            let ready = |stack: &[u32]| stack.len() == under + top.len() && stack[under..] == top[..] && ordered(&stack[..under]);
            let at = match self.settle(At { stack: with.clone(), cost: at.cost }, &alive, ready, None) {
                Ok(at) => at,
                Err(e) => {
                    // A wide frame can exceed the search budget even when
                    // all the slots fit SWAP16. Partition just the prefix.
                    let mut target = with.clone();
                    target[..under].sort_by_key(|&v| kept(v));
                    // Below SWAP16 the prefix stays in its actual order.
                    // The checker carries these slots by position.
                    let (stack, cost, bytes) = match restore_order(&with, &target) {
                        Some(plan) => plan,
                        None if with.len() > 17 => (with, 0, vec![]),
                        None => return Err(e),
                    };
                    self.steps += instructions(&bytes);
                    self.code.extend(bytes);
                    At { stack, cost: at.cost + cost }
                }
            };
            At { stack: at.stack[..under].to_vec(), cost: at.cost }
        };
        if let (LOp::Word(offset), true) = (self.low.ops[count as usize], on_top) {
            self.code.extend(push_bytes(U256::from(offset)));
            self.code.push(0x35);
            self.steps += 2;
        }
        // The loop is tested below the body, one jump a turn, and the
        // loop is entered at the test: the checker's head is there.
        let (body, test) = (self.label(), self.label());
        self.push_label(test);
        self.code.push(0x56);
        self.steps += 1;
        // The body is this loop's own in the kernel of words.
        self.cut(&format!("LOOP {} {} {size}", self.numbers[l], self.position[count as usize]));

        let rest = at.stack.clone();
        if let Some((_, tried)) = self.scout.clone().filter(|(which, _)| *which == l) {
            // Asking changes nothing of the build: not its work either.
            let (work, untried) = (super::WORK.with(|work| work.get()), super::UNTRIED.with(|untried| untried.get()));
            // A turn that branches is the same wherever `at` puts what
            // may be moved: priced once for each order.
            let mut priced: HashMap<&[usize], Option<u32>> = HashMap::new();
            let mut scores = Vec::new();
            for shape in &tried {
                // Each is priced with the work the build has done so
                // far, as the build with it would lay the turn.
                super::WORK.with(|counted| counted.set(work));
                let known = priced.get(&shape.order[..]).copied().filter(|_| self.nested[l].is_some());
                let turn = known.unwrap_or_else(|| self.turn_of(l, shape, &rest, need).ok());
                priced.insert(&shape.order, turn);
                scores.push(turn);
            }
            self.scores = scores;
            super::WORK.with(|counted| counted.set(work));
            super::UNTRIED.with(|flag| flag.set(untried));
        }
        let layout = |state: &[u32], counter: u32| -> Vec<u32> {
            rest.iter().copied().chain(shape.order.iter().map(|&slot| if slot == size { counter } else { state[slot] })).collect()
        };
        // Count instructions up to JUMPI, then list the slots from the top.
        let slots: Vec<String> = shape.order.iter().rev().map(|slot| slot.to_string()).collect();
        // XOR, PUSH and JUMPI form a single truthiness proof.
        let before = if head.test.last() == Some(&0x18) { head.test.len() } else { head.test.len() + 2 };
        self.plan.push(format!("HEAD {} : {}", before, slots.join(" ")));
        if let Some(lt) = head.guard {
            self.plan.push(format!("GUARD {}", self.inner[l].node[lt as usize]));
        }
        let done = self.label();
        // A turn with a branch: laid out as a code of its own, in its own
        // numbering, and taken in below. With the choices of one test as
        // one branch, where that is laid out and its costlier way is
        // cheaper.
        let piece = self.turn_piece(l, &shape.order, &rest, &head)?;
        // A turn that leaves by itself, at the body's own stop.
        let leaves = piece.as_ref().is_some_and(|piece| piece.exit.is_some());
        let (ops, named) = ids.turn_ops(&shape);

        self.place(body);
        let turned = if let Some(piece) = piece {
            if leaves {
                self.plan.push("LEAVES stop".to_string());
            }
            let (steps, wit, cost) = (piece.steps, piece.wit.join(" "), piece.cost);
            let (marks, apart) = (self.marks.len(), self.apart.len());
            self.take(piece, done);
            // A requirement of the turn: its gas was counted from the
            // turn's start. A run takes a turn off for each time the
            // loop's JUMPI is taken, the one that enters this turn too, so
            // up to the requirement it has what led to the loop, the jump
            // to the test, and this turn so far less a whole turn.
            // A count loaded on top is not among what `at` has counted.
            let loaded = if on_top && matches!(self.low.ops[count as usize], LOp::Word(_)) { 6 } else { 0 };
            let shift = at.cost as i64 + loaded + 11 - cost as i64;
            let moved = self.marks[marks..].iter_mut().chain(self.apart[apart..].iter_mut().flat_map(|apart| apart.marks.iter_mut()));
            for mark in moved {
                if let Mark::Revert(upto, _) | Mark::Fail(upto) = &mut mark.1 {
                    *upto += shift;
                }
            }
            self.plan.push(format!("BODY {steps} : {wit}"));
            self.steps = 0;
            At { stack: Vec::new(), cost }
        } else {
            // Equal words below a loop are distinct saved slots in the
            // certificate. A restack must never replace one by a DUP of
            // another, even when both held the same value on entry.
            let mut prefix = rest.clone();
            let mut reads = vec![0u32; need.len()];
            if self.opt.objects {
                for i in 0..prefix.len() {
                    if prefix[..i].contains(&prefix[i]) {
                        prefix[i] = reads.len() as u32;
                        reads.push(0);
                    }
                }
            }
            let slots = |state: &[u32], counter: u32| {
                let mut stack = layout(state, counter);
                stack[..prefix.len()].copy_from_slice(&prefix);
                stack
            };
            for op in &ops {
                op.values().for_each(|v| reads[v as usize] += 1);
            }
            // What the next turn starts from must survive this one.
            for &v in prefix.iter().chain(&ids.out).chain([&ids.ctr2]).chain(named.keys()) {
                reads[v as usize] += 1;
            }
            let previous = self.body_opt;
            self.body_opt = self.turn_options(l);
            self.in_body = true;
            let focused = self.focused;
            self.focused = self.opt.hot_bodies.contains(&(lp.number as usize));
            let back = slots(&ids.out, ids.ctr2);
            let before_names = (self.body_opt.places > 0 || self.opt.bounded_joins).then(|| back.iter().map(|v|
                named.iter().find_map(|(x, y)| (y == v).then_some(*x)).unwrap_or(*v)).collect::<Vec<_>>());
            let toward = before_names.as_deref();
            let turned = self.run_to(&ops, At { stack: slots(&ids.state, ids.ctr), cost: 0 }, &mut reads, |stack| stack.iter().map(|v| named.get(v).unwrap_or(v)).eq(back.iter()), toward);
            self.in_body = false;
            self.body_opt = previous;
            self.focused = focused;
            let turned = turned.map_err(|e| format!("straight turn {}: {e}", self.numbers[l]))?;
            self.cut("BODY");
            turned
        };

        self.place(test);
        self.code.extend(&head.test);
        self.push_label(body);
        let landed = leaves as u32;
        let turn = turned.cost + head.gas() + 1;
        self.loops_at.push((self.code.len(), turn));
        self.code.push(0x57);
        self.turns[l] = turn;
        // Not taken: the loop is done, and what follows the loop is next.
        self.steps = 0;
        if leaves {
            self.place(done);
        }
        // The jump to the test, the test twice and a turn: the modelled gas counts one turn.
        let loaded = if on_top && matches!(self.low.ops[count as usize], LOp::Word(_)) { 6 } else { 0 };
        Ok(At { stack: layout(&ids.after, ids.spent), cost: at.cost + loaded + 11 + 2 * head.gas() + 1 + turned.cost + landed })
    }

    fn turn_options(&self, l: usize) -> Options {
        let mut opt = self.body_opt;
        if !opt.objects && opt.runs != u64::MAX {
            if let Some(LOp::Num(n)) = self.low.loops[l].count.map(|i| self.low.ops[i as usize]) {
                opt.runs = self.opt.runs.saturating_mul(u64::try_from(n).unwrap_or(u64::MAX));
            }
        }
        opt
    }

    /// A turn of loop `l` that branches, as a code of its own over `rest`
    /// with its state in `order`; none for a turn in a straight line.
    fn turn_piece(&self, l: usize, order: &[usize], rest: &[u32], head: &Head) -> Result<Option<Piece>, String> {
        let Some((body, table_base)) = &self.nested[l] else {
            if head.guard.is_some() {
                return Err("a stop needs a branching turn".into());
            }
            return Ok(None);
        };
        let p = rest.iter().position(|&v| v == self.p);
        let mut best: Option<(u32, Piece)> = None;
        let mut refused = None;
        let lp = &self.low.loops[l];
        let inherited = lp.init.iter().enumerate().filter_map(|(j, v)| {
            if order.contains(&j) || lp.omitted.contains(&j) { return None; }
            Some((body.outputs[j], *self.parked.get(v)?))
        }).collect();
        let frame = TurnFrame { focused: self.opt.hot_bodies.contains(&(lp.number as usize)), inherited, pool: if self.opt.literal_turns && body.loops.is_empty() { BTreeMap::new() } else { self.pool.clone() }, head_gas: head.gas(), guard: head.guard, rest: rest.len(), p, order: order.to_vec(), steps: 1, table_base: table_base.clone() };
        // A nested loop uses the same state convention as one in the
        // main graph. Its enclosing turn already supplies the stack prefix.
        let shapes = initial_shapes(body, &self.inner[l]);
        let choices = if body.loops.is_empty() || body.ops.iter().any(|op| matches!(op, LOp::Ite(..))) { &[false, true][..] } else { &[false][..] };
        for &together in choices {
            let lay = |s: &[Shape]| emit_laid(body, &self.inner[l], &self.turn_options(l), 0, &[], s, None, self.functions, self.memory, Variant { together, ..Variant::default() }, Some(&frame), None);
            let mut built = lay(&shapes);
            if built.is_err() && self.inner[l].inner.iter().any(|p| p.guard.is_some()) {
                built = lay(&body.loops.iter().map(|lp| project_frame(Shape::plain(lp.init.len()), lp)).collect::<Vec<_>>());
            }
            match built {
                Ok(Laid::Turn(piece)) => {
                    if best.as_ref().is_none_or(|(least, kept)| (piece.cost, piece.code.len()) < (*least, kept.code.len())) {
                        best = Some((piece.cost, piece));
                    }
                }
                Ok(Laid::Whole(_)) => unreachable!("a turn was asked for"),
                Err(why) => refused = refused.or(Some(why)),
            }
        }
        match best {
            Some((_, piece)) => Ok(Some(piece)),
            None => Err(format!("loop body {}: {}", self.numbers[l], refused.expect("no turn was laid out"))),
        }
    }

    /// What a turn of loop `l` costs in `shape` over `rest`, its test
    /// included, as `lay_loop` would lay it there, with nothing laid out:
    /// what a layout is worth is known before the kernel is built with
    /// it. `need` is as it stands where the loop starts.
    fn turn_of(&self, l: usize, shape: &Shape, rest: &[u32], need: &[u32]) -> Result<u32, String> {
        let head = Head::of(&self.low.loops[l].body, &self.inner[l], &shape.order, self.opt.reduce)?;
        if let Some(piece) = self.turn_piece(l, &shape.order, rest, &head)? {
            return Ok(piece.cost + head.gas() + 1);
        }
        let (ids, size) = (&self.loops[l], self.low.loops[l].init.len());
        let layout = |state: &[u32], counter: u32| -> Vec<u32> {
            rest.iter().copied().chain(shape.order.iter().map(|&slot| if slot == size { counter } else { state[slot] })).collect()
        };
        let (ops, named) = ids.turn_ops(shape);
        let mut reads = vec![0u32; need.len()];
        for op in &ops {
            op.values().for_each(|v| reads[v as usize] += 1);
        }
        for &v in rest.iter().chain(&ids.out).chain([&ids.ctr2]).chain(named.keys()) {
            reads[v as usize] += 1;
        }
        let back = layout(&ids.out, ids.ctr2);
        let done = |stack: &[u32]| stack.iter().map(|v| named.get(v).unwrap_or(v)).eq(back.iter());
        let start = State { stack: layout(&ids.state, ids.ctr), cost: 0, code: None, mem: self.mem.clone(), top: self.mem_top };
        let beam = match ops.is_empty() {
            true => vec![start],
            false => run_with(&ops, vec![start], &mut reads, self.p, &self.turn_options(l), false)?,
        };
        let least = beam.iter().filter_map(|state| self.dropping_first(&state.stack, &reads, &done, None).map(|(_, cost, _)| state.cost + cost)).min();
        Ok(least.ok_or("no swaps and pops reach the stack layout a branch or loop needs")? + head.gas() + 1)
    }

    /// Lay out `region`, then `tail`.
    fn region(&mut self, region: usize, at: At, need: &mut Vec<u32>, tail: Vec<Op>, target: Option<&[u32]>) -> Result<At, String> {
        let lead = if region == 0 { std::mem::take(&mut self.lead) } else { Vec::new() };
        let mut at = at;
        if region == 0 { self.park(&mut at, need); }
        let (at, mut pending) = self.steps_of(region, at, need, None, lead)?;
        pending.extend(tail);
        match target {
            Some(layout) => {
                // p was kept for every turn of the loops: now it is read by
                // what is left, and then dropped.
                need[self.p as usize] = pending.iter().flat_map(|op| op.values()).filter(|&v| v == self.p).count() as u32 + self.keeps_p as u32;
                for &v in layout {
                    if let Some(&slot) = self.parked.get(&v) {
                        let mut bytes = push_bytes(U256::from(slot));
                        bytes.push(0x51);
                        pending.push(Op { req: vec![], imms: vec![], commutes: false, result: Some(v), tail: bytes, gas: 6, wit: None, places: vec![], more: vec![], call: None });
                    }
                }
                self.run_to(&pending, at, need, |stack| stack == layout, Some(layout))
            }
            None => self.run(&pending, at, need),
        }
    }

    /// The operations of `region` in their order, its loops and branches
    /// laid out, up to the branch `last` if one is named: where the code
    /// then stands, and the operations not yet scheduled.
    fn steps_of(&mut self, region: usize, mut at: At, need: &mut Vec<u32>, last: Option<usize>, mut pending: Vec<Op>) -> Result<(At, Vec<Op>), String> {
        at = self.due(region, None, &mut pending, at, need)?;
        for (place, id) in self.order.clone().into_iter().enumerate() {
            // A choice another leads is made where that one is; and one
            // nothing reads is the body's stop alone, a word the branches
            // that leave stand for (`leaving`): it is never made.
            let unread = matches!(self.low.ops[id], LOp::Ite(..)) && !self.arms.contains_key(&id);
            if self.region[id] != region || self.led.contains(&id) || unread {
                continue;
            }
            if last == Some(id) {
                break;
            }
            if let Some(&l) = self.first.get(&id) {
                at = self.run_with(&std::mem::take(&mut pending), at, need, false, region == 0)?;
                if region == 0 { self.park(&mut at, need); }
                at = self.lay_loop(l, region == 0, at, need)?;
                if region == 0 { self.park(&mut at, need); }
            }
            if !matches!(self.low.ops[id], LOp::Ite(..)) {
                self.held_here(id)?;
                pending.extend(self.ops[id].iter().cloned());
                at = self.due(region, Some(place), &mut pending, at, need)?;
                continue;
            }
            if let (LOp::Ite(c, ..), false) = (self.low.ops[id], self.switches.contains_key(&id)) {
                // A branch whose test a way out has settled: its side.
                if let Some(&nonzero) = self.known.get(&c) {
                    let (taken, other) = self.arms[&id];
                    let (lives, dead) = if nonzero { (taken, other) } else { (other, taken) };
                    let chosen = self.chosen(id);
                    let mut gone = vec![0u32; need.len()];
                    self.reads(dead, &mut gone);
                    gone[c as usize] += !self.chained.contains(&id) as u32;
                    for &(choice, x, y) in &chosen {
                        self.arm_end(choice, if nonzero { y } else { x }).iter().flat_map(|op| op.values()).for_each(|v| gone[v as usize] += 1);
                    }
                    need.iter_mut().zip(&gone).for_each(|(n, g)| *n -= g);
                    pending.extend(self.ops[id].iter().cloned());
                    (at, pending) = self.steps_of(lives, at, need, None, std::mem::take(&mut pending))?;
                    pending.extend(chosen.iter().flat_map(|&(choice, x, y)| self.arm_end(choice, if nonzero { x } else { y })));
                    at = self.due(region, Some(place), &mut pending, at, need)?;
                    continue;
                }
                if self.leaves.contains_key(&id) {
                    (at, pending) = self.leave(id, std::mem::take(&mut pending), at, need)?;
                    at = self.due(region, Some(place), &mut pending, at, need)?;
                    continue;
                }
            }
            if let Some((a, b)) = self.reversed_hash(id) {
                at = self.hash_choice(id, a, b, std::mem::take(&mut pending), at, need)?;
                at = self.due(region, Some(place), &mut pending, at, need)?;
                continue;
            }
            // A branch whose sides meet here.
            let mut join = Join { label: self.label(), meet: None, after: Vec::new(), costs: Vec::new(), into: None };
            self.fork(id, std::mem::take(&mut pending), at, need, &[], &mut join, true)?;
            self.place(join.label);
            // Each way through, with the JUMPDEST they meet at.
            self.paths.extend(join.costs.iter().map(|cost| cost + 1));
            let cost = join.costs.iter().max().expect("a branch has sides") + 1;
            at = At { stack: join.meet.expect("the sides of a branch meet"), cost };
            *need = join.after;
            at = self.due(region, Some(place), &mut pending, at, need)?;
        }
        Ok((at, pending))
    }

    /// Two single-use hashes differing only in the order of their
    /// words can share both stores and KECCAK. Check the actual ops
    /// too, to exclude pre-stores, literals, reloads and other work.
    fn reversed_hash(&self, id: usize) -> Option<(u32, u32)> {
        if !self.opt.reduce || self.members[&id] != [id] || self.loose.contains(&id)
            || self.switches.contains_key(&id) || self.shared.contains_key(&id)
            || self.asks.values().flatten().any(|ask| ask.2 == Ask::Inside(id)) {
            return None;
        }
        let LOp::Ite(_, x, y) = self.low.ops[id] else { return None };
        let (yes, no) = self.arms[&id];
        let pair = |side, h: u32| {
            if self.asks.contains_key(&side) || self.region[h as usize] != side
                || self.order.iter().any(|&i| self.region[i] == side && i != h as usize) {
                return None;
            }
            let LOp::Hash(2, [a,b,..]) = self.low.ops[h as usize] else { return None };
            let [one,two,hash] = self.ops[h as usize].as_slice() else { return None };
            (one.req == [a, IMM] && two.req == [b, IMM] && hash.wit == Some(h)).then_some((a,b))
        };
        let (a,b) = pair(yes, x)?;
        (pair(no, y)? == (b,a)).then_some((a,b))
    }

    fn hash_choice(&mut self, id: usize, a: u32, b: u32, mut pending: Vec<Op>, at: At, need: &mut Vec<u32>) -> Result<At, String> {
        let LOp::Ite(c, x, y) = self.low.ops[id] else { unreachable!() };
        // One read of each input replaces two. Neither arm computes a
        // separate stack result. Nothing may be reloaded above the triple.
        for v in [a,b,x,y] { need[v as usize] -= 1; }
        pending.extend(self.ops[id].iter().cloned());
        let (test, flip, _) = self.predicate(&mut pending, need, c, true, false);
        let mut op = self.branch_ops(test, need).pop().unwrap();
        op.req.splice(0..0, if flip { [a,b] } else { [b,a] });
        pending.push(op);
        let at = self.run(&pending, at, need)?;
        let label = self.label();
        self.push_label(label);
        self.cut(&format!("FORK {}", self.position[c as usize]));
        self.marks.push((self.code.len(), Mark::Side(3, 0)));
        self.code.extend([0x57, 0x90]);
        self.place(label);
        self.code.extend([0x60,32,0x52,0x60,64,0x52,0x60,64,0x60,32,0x20]);
        // Each proof follows the same suffix with its own hash witness.
        self.plan.push("ELSE".into());
        self.steps = if flip { 8 } else { 9 };
        self.wit.push(y);
        self.cut("SEG");
        self.plan.push("THEN".into());
        self.steps = if flip { 9 } else { 8 };
        self.wit.push(x);
        self.cut("SEG");
        self.plan.push(format!("JOIN {}", self.position[id]));
        self.trace.last_mut().unwrap().push(Step::Fork { test: c, less: if flip { (0,3) } else { (3,0) }, taken: vec![], other: vec![] });
        let cost = at.cost + 13 + 3 + 1 + 60;
        self.paths.extend([cost, cost-3]);
        let mut stack = at.stack;
        stack.push(id as u32);
        Ok(At { stack, cost })
    }

    /// With two opposite choices on their last reads, either the current
    /// layout or one SWAP must realize the joint result. Return the two
    /// stack indices in taken order. Each input must have a unique slot.
    fn exchange(&self, chosen: &[(usize, u32, u32)], stack: &[u32], need: &[u32]) -> Option<(usize, usize)> {
        let &[(_, a, b), (_, x, y)] = chosen else { return None };
        if a == b || (a, b) != (y, x) || self.number(a) || self.number(b)
            || need[a as usize] != 2 || need[b as usize] != 2 || !self.mem.is_empty()
            || stack.iter().enumerate().any(|(i, &v)| stack[..i].contains(&v))
        {
            return None;
        }
        let i = stack.iter().position(|&v| v == a)?;
        let j = stack.iter().position(|&v| v == b)?;
        (i.max(j) + 1 == stack.len() && i.abs_diff(j) <= 16).then_some((i, j))
    }

    /// The branch `id`, after the operations `pending`: the side not taken
    /// falls through, and each side ends where `join` says, with `tail`
    /// run after its own value has the branch's name. One side of the two
    /// comes to that place with no jump, if `falls` and it is the last code
    /// before it: the costlier one. Where that is the side not taken, the
    /// side taken is laid out apart, after the rest of the code.
    #[allow(clippy::too_many_arguments)]
    fn fork(&mut self, id: usize, mut pending: Vec<Op>, at: At, need: &mut Vec<u32>, tail: &[Op], join: &mut Join, falls: bool) -> Result<(), String> {
        if let Some(switch) = self.switches.get(&id).cloned() {
            if self.opt.cascade { pending.extend(self.ops[id].iter().cloned()); }
            return self.switch(switch, pending, at, need, tail, join, falls);
        }
        let LOp::Ite(c, ..) = self.low.ops[id] else { panic!("operation {id} is no branch") };
        pending.extend(self.ops[id].iter().cloned());
        let (taken, other) = self.arms[&id];
        // Sink an independent bit test to its consumer. The condition
        // is then already on top when the conditional jump needs it.
        if self.opt.cascade && self.members[&id].len() == 2 {
            if let Some(i) = pending.iter().rposition(|op| op.result == Some(c) && op.tail == [0x16]) {
                if pending[i + 1..].iter().all(|op| op.call.is_none() && !op.values().any(|v| v == c)) {
                    let test = pending.remove(i);
                    pending.push(test);
                }
            }
        }
        let can_flip = !self.shared.contains_key(&id) && join.into.is_none() && self.weight(other) <= self.weight(taken) && !self.opt.fall_cheap;
        let reverse = self.compact && falls && join.meet.is_none() && can_flip
            && need[c as usize] == 1 && matches!(self.low.ops[c as usize], LOp::IsZero(_))
            && pending.last().is_some_and(|op| op.result == Some(c) && op.tail == [0x15]);
        let (test, flip, xor) = self.predicate(&mut pending, need, c, can_flip, false);
        if !xor { pending.extend(self.branch_ops(test, need)); }
        let mut at = self.run_with(&pending, at, need, false, self.region[id] == 0)?;
        let chosen = self.chosen(id);
        // The requirements next in turn that its sides test.
        let home = self.region[id];
        let done = self.asked.get(&home).copied().unwrap_or(0);
        let inside: Vec<usize> = self.asks.get(&home).map_or(Vec::new(), |asks| asks[done..].iter().take_while(|ask| ask.2 == Ask::Inside(id)).map(|ask| ask.0).collect());
        if !inside.is_empty() {
            self.asked.insert(home, done + inside.len());
        }
        // The first of two tests whose taken sides are one block
        // (`shared_pairs`), or the second: its taken side goes on into
        // the block the first test jumps to.
        let second = self.shared.get(&id).copied();
        let entered = join.into.clone().filter(|into| into.inner == id && into.came.is_none());
        let to_taken = self.label();
        let reverse = reverse && !xor && !flip && inside.is_empty()
            && self.wit.last() == Some(&c) && self.code.last() == Some(&0x15);
        let fork = self.plan.len();
        let saved = reverse.then(|| (self.code.len() - 1, self.fixups.len(), self.steps - 1, self.wit.clone()));
        self.jump_target(to_taken, xor, &mut at);
        self.cut(&format!("FORK {}", self.position[c as usize]));
        let (mark, from) = (self.marks.len(), join.costs.len());
        self.marks.push((self.code.len(), Mark::Side(0, 0)));
        self.code.push(0x57);

        // What each side still reads: everything ahead but the other side.
        let (mut in_taken, mut in_other) = (vec![0u32; need.len()], vec![0u32; need.len()]);
        self.reads(taken, &mut in_taken);
        self.reads(other, &mut in_other);
        for &(choice, x, y) in &chosen {
            for op in self.arm_end(choice, x) {
                op.values().for_each(|v| in_taken[v as usize] += 1);
            }
            for op in self.arm_end(choice, y) {
                op.values().for_each(|v| in_other[v as usize] += 1);
            }
        }
        let mut need_other: Vec<u32> = need.iter().zip(&in_taken).map(|(n, t)| n - t).collect();
        let mut need_taken: Vec<u32> = need.iter().zip(&in_other).map(|(n, o)| n - o).collect();
        // The side not taken of the first test leads to the block too,
        // through the second: what the block reads is read ahead of it,
        // until the second test, whose other side reads none of it.
        if second.is_some() {
            need_other = need.clone();
        }
        if let Some(into) = &entered {
            for (left, read) in need_other.iter_mut().zip(&into.reads) {
                *left = left.checked_sub(*read).ok_or("a block two tests lead to reads what the second test's side has read")?;
            }
        }
        // Each choice's value on a side takes the choice's name.
        let ends = |e: &Self, went: bool| chosen.iter().flat_map(|&(choice, x, y)| e.arm_end(choice, if went { x } else { y })).chain(tail.iter().cloned()).collect::<Vec<Op>>();
        let (heavy, light) = (self.weight(other), self.weight(taken));
        let apart = entered.is_none() && if self.opt.fall_cheap { heavy < light } else { heavy > light };
        // Two opposite choices on values already on the stack are just
        // a conditional exchange. Let the true path keep the incoming
        // layout. The false path executes one SWAP before the join.
        if self.opt.cascade && falls && !flip && second.is_none() && join.into.is_none() && join.meet.is_none()
            && inside.is_empty() && tail.is_empty() && chosen.len() == 2 && self.members[&id].len() == 2
            && [taken, other].iter().all(|side| !self.asks.contains_key(side) && !self.order.iter().any(|&i| self.region[i] == *side))
        {
            if let Some((i, j)) = self.exchange(&chosen, &at.stack, need) {
                let (p, a, b) = chosen[0];
                let q = chosen[1].0;
                let mut stack = at.stack;
                stack[i] = p as u32;
                stack[j] = q as u32;
                join.meet = Some(stack);
                join.after = need.clone();
                join.after[a as usize] = 0;
                join.after[b as usize] = 0;
                join.costs.extend([at.cost + 16, at.cost + 13]);
                self.marks[mark].1 = Mark::Side(3, 0);
                self.trace.last_mut().unwrap().push(Step::Fork { test: c, less: (3, 0), taken: vec![], other: vec![] });
                self.code.push(0x8f + i.abs_diff(j) as u8);
                // Both labels name the JUMPDEST placed by steps_of.
                self.fixups.last_mut().unwrap().1 = join.label;
                self.plan.extend(["ELSE".into(), "SEG 1 : ".into(), "THEN".into(), "SEG 0 : ".into(),
                    format!("JOIN {} {}", self.position[p], self.position[q])]);
                return Ok(());
            }
        }
        let mut entry = at.cost + 14 - flip as u32;
        let waits = second.map(|inner| join.into.replace(Into { inner, reads: in_taken.clone(), came: None }));

        // PUSH2 and JUMPI; on the side taken, the JUMPDEST it starts at.
        self.plan.push("ELSE".into());
        let (marks_other, apart_other) = (self.marks.len(), self.apart.len());
        self.trace.push(Vec::new());
        if flip {
            self.set_apart();
            self.place(to_taken);
        }
        let start = At { stack: at.stack.clone(), cost: at.cost + 13 + flip as u32 };
        self.path.push((c, false));
        self.side(other, start, &mut need_other, Vec::new(), ends(self, false), join, apart && falls)?;
        self.path.pop();
        if flip { self.rejoin(); }
        let mut steps_other = self.trace.pop().expect("the side's steps");
        let between = join.costs.len();
        // The emitted side, including all stack cleanup, must be just
        // PUSH2 join, JUMP. Replace the entire suffix before placing the
        // active arm. Source order stays unchanged in the plan and trace.
        let direct = saved.filter(|&(_, fixes, _, _)| !apart && self.plan.len() == fork + 3
            && self.fixups.len() == fixes + 2 && self.fixups[fixes + 1].1 == join.label
            && self.code[self.marks[mark].0 + 1..] == [0x61, 0, 0, 0x56]);
        let direct = if let Some((start, fixes, steps, mut wit)) = direct {
            wit.pop();
            self.wit = wit;
            self.steps = steps;
            self.plan.truncate(fork);
            self.code.truncate(start);
            self.fixups.truncate(fixes);
            self.push_label(join.label);
            self.cut(&format!("FORK {}", self.position[c as usize]));
            self.marks[mark].0 = self.code.len();
            self.code.push(0x57);
            self.plan.extend(["ELSE".into(), "SEG 0 : ".into()]);
            join.costs[from] -= 14;
            entry -= 4;
            true
        } else { false };
        // What the second test left for this one, where it came.
        let came = match waits {
            Some(before) => {
                let mine = std::mem::replace(&mut join.into, before).expect("what the first test said");
                Some(mine.came.ok_or("the second of two tests that lead to one block is not the last of the first's side")?)
            }
            None => None,
        };

        self.plan.push("THEN".into());
        let (marks_taken, apart_taken) = (self.marks.len(), self.apart.len());
        if entered.is_some() {
            // The side taken of the second test goes on into the first
            // test's block: the first lays it out, just before the
            // block, and its segment's line is written then.
            self.plan.extend(["SEG".to_string(), "INTO".to_string()]);
            let came = Came { mark, test: c, label: to_taken, stack: at.stack, cost: at.cost + 14, line: self.plan.len() - 2, costs: (from, between), steps: steps_other, marks: (marks_other, marks_taken), apart: (apart_other, apart_taken) };
            join.into.as_mut().expect("what the first test said").came = Some(came);
        } else {
            if apart {
                self.set_apart();
            }
            // Where the second test's taken side starts: what its own
            // side left on the stack is dropped, to the stack this test
            // left and what is read ahead of its block, and the code
            // falls into the block, whose start the plan marks. Both
            // tests come to the block with the same stack, value for
            // value.
            // Where this test left a value the block does not read and
            // the second test's side has read for the last time, the
            // block starts without it: this test's way drops it first
            // and jumps over the second's start.
            let (mut enters, mut entry, mut layout) = (0, entry, at.stack.clone());
            if let Some(came) = &came {
                let whole = self.dropping_first(&came.stack, &need_taken, &|stack: &[u32]| stack == &at.stack[..], Some(&at.stack)).is_some();
                let mut block = None;
                if !whole {
                    layout.retain(|&v| need_taken[v as usize] > 0);
                    self.place(to_taken);
                    let there = self.settle(At { stack: at.stack.clone(), cost: entry }, &need_taken, |stack| stack == &layout[..], Some(&layout))?;
                    let label = self.label();
                    self.push_label(label);
                    self.code.push(0x56);
                    self.steps += 1;
                    self.cut("SEG");
                    (entry, block) = (there.cost + 12, Some(label));
                }
                self.place(came.label);
                let there = self.settle(At { stack: came.stack.clone(), cost: came.cost }, &need_taken, |stack| stack == &layout[..], Some(&layout))?;
                self.plan[came.line] = format!("SEG {} : ", self.steps);
                self.steps = 0;
                enters = there.cost + 1;
                self.place(block.unwrap_or(to_taken));
                self.plan.push("BLOCK".into());
            } else if !flip && !direct {
                self.place(to_taken);
            }
            self.trace.push(Vec::new());
            let start = At { stack: layout, cost: entry };
            // A block two tests lead to is laid out with neither known.
            if second.is_none() {
                self.path.push((c, true));
            }
            self.side(taken, start, &mut need_taken, Vec::new(), ends(self, true), join, !apart && falls)?;
            if second.is_none() {
                self.path.pop();
            }
            let mut steps_taken = self.trace.pop().expect("the side's steps");
            // What each side costs at most, to where the sides meet: a call
            // that goes the cheaper way costs that much less than the model's.
            let most = |costs: &[u32]| costs.iter().copied().max().expect("a side has a way through");
            let through: Vec<u32> = join.costs[between..].to_vec();
            let (mut not_taken, is_taken) = (most(&join.costs[from..between]), most(&through));
            if let Some(mut came) = came {
                // The ways through the block from the second test: each
                // dearer than from the first by what lies between the
                // two. The second test is a branch whose taken side is
                // the block, with the block's steps as they are met on
                // that way.
                let more = enters.checked_sub(entry).ok_or("the second of two tests that lead to one block comes before the first")?;
                let through: Vec<u32> = through.iter().map(|cost| cost + more).collect();
                let (not_second, is_second) = (most(&join.costs[came.costs.0..came.costs.1]), most(&through));
                let top = not_second.max(is_second);
                let less = (top - is_second, top - not_second);
                self.marks[came.mark].1 = Mark::Side(less.0, less.1);
                self.dearer(came.marks.0..came.marks.1, came.apart.0..came.apart.1, less.1, &mut came.steps);
                let mut block = steps_taken.clone();
                raise(&mut block, more + less.0);
                steps_other.push(Step::Fork { test: came.test, less, taken: block, other: came.steps });
                not_taken = not_taken.max(is_second);
                join.costs.extend(through);
            }
            let top = not_taken.max(is_taken);
            let less = (top - is_taken, top - not_taken);
            self.marks[mark].1 = if flip || direct { Mark::Side(less.1, less.0) } else { Mark::Side(less.0, less.1) };
            // A requirement tested inside a side: the gas up to it is the
            // side's own, and a run is held to the costlier way's price,
            // which is that and what a call saves by taking the side.
            self.dearer(marks_other..marks_taken, apart_other..apart_taken, less.1, &mut steps_other);
            self.dearer(marks_taken..self.marks.len(), apart_taken..self.apart.len(), less.0, &mut steps_taken);
            if apart {
                self.rejoin();
            }
            self.trace.last_mut().expect("a list of steps").push(Step::Fork { test: c, less, taken: steps_taken, other: steps_other });
        }

        // The choices the join gives a value, and after them the
        // requirements the sides tested.
        let nodes = |ids: &mut dyn Iterator<Item = usize>| ids.map(|id| self.position[id].to_string()).collect::<Vec<_>>().join(" ");
        let asked = if inside.is_empty() { String::new() } else { format!(" ; {}", nodes(&mut inside.iter().map(|&asked| self.required[asked].0))) };
        // A choice both of whose sides are one value: the sides hold its
        // slot alike, so the plan says which slot is the choice's, from
        // the top.
        let meet = join.meet.as_deref().unwrap_or(&[]);
        let alike: Vec<String> = chosen
            .iter()
            // Separate literal nodes can encode the same value (especially
            // empty tail fields). Name every live descriptor choice so that
            // even indistinguishable pairs have unambiguous witnesses.
            .filter(|choice| self.opt.dynamic_return || choice.1 == choice.2)
            .filter_map(|choice| {
                // A nested fork can fall straight into an enclosing join.
                // Follow the arm renames to the name in that final layout.
                let mut name = choice.0 as u32;
                for op in tail {
                    if op.req == [name] && op.tail.is_empty() {
                        if let Some(result) = op.result { name = result; }
                    }
                }
                meet.iter().rev().position(|&v| v == name).map(|slot| format!("{} {slot}", self.position[choice.0]))
            })
            .collect();
        let alike = if alike.is_empty() { String::new() } else { format!(" @ {}", alike.join(" ")) };
        self.plan.push(format!("JOIN {}{asked}{alike}", nodes(&mut chosen.iter().map(|choice| choice.0))));
        Ok(())
    }

    fn number(&self, v: u32) -> bool {
        matches!(self.low.ops[v as usize], LOp::Const(_) | LOp::Num(_))
    }

    /// An operation that may run only where tests came out so
    /// (`Lowered::held`) is laid out here only if the branches the code
    /// stands inside, and the ways out it has passed, say they did: an
    /// entry read or written with no test of its index is not reached
    /// on a way where nothing shows the index to be an entry's.
    fn held_here(&self, id: usize) -> Result<(), String> {
        let Some(tests) = self.low.held.get(&(id as u32)) else { return Ok(()) };
        let mut known: HashMap<u32, bool> = HashMap::new();
        let mut todo: Vec<(u32, bool)> = self.known.iter().map(|(&c, &nz)| (c, nz)).chain(self.path.iter().copied()).collect();
        // What a test says of its parts.
        while let Some((c, nz)) = todo.pop() {
            if known.insert(c, nz).is_some() {
                continue;
            }
            match self.low.ops[c as usize] {
                LOp::IsZero(x) => todo.push((x, !nz)),
                LOp::Or(a, b) if !nz => todo.extend([(a, false), (b, false)]),
                LOp::And(a, b) if nz => todo.extend([(a, true), (b, true)]),
                _ => {}
            }
        }
        match tests.iter().all(|&(t, nz)| t != u32::MAX && self.sign(&known, t) == Some(nz)) {
            true => Ok(()),
            false => Err(format!("operation {id} reads or writes an entry with no test of its index, where the way to it does not show the index to be an entry's")),
        }
    }

    /// Whether `v` is surely not zero, or surely zero, where the tests
    /// `known` came out as they say.
    fn sign(&self, known: &HashMap<u32, bool>, v: u32) -> Option<bool> {
        if let Some(&nonzero) = known.get(&v) {
            return Some(nonzero);
        }
        match self.low.ops[v as usize] {
            LOp::Num(k) => Some(!k.is_zero()),
            LOp::Ite(c, x, y) => self.sign(known, c).and_then(|nonzero| self.sign(known, if nonzero { x } else { y })),
            LOp::IsZero(x) => self.sign(known, x).map(|nonzero| !nonzero),
            _ => None,
        }
    }

    /// What `v` is there: a choice not yet `made` whose test is known is
    /// its side.
    fn settled(&self, known: &HashMap<u32, bool>, made: &HashSet<usize>, v: u32) -> u32 {
        match self.low.ops[v as usize] {
            // A conditional store with both operands masked off writes
            // zero to word zero. On an early exit before that store the
            // array is still available under its incoming name.
            LOp::MStore(a, w, base) if self.local => {
                let off = |id: u32| match self.low.ops[id as usize] {
                    LOp::WMul(test, _) => match self.low.ops[test as usize] {
                        LOp::And(x, y) => [x, y].iter().any(|&x| self.sign(known, x) == Some(false)),
                        _ => self.sign(known, test) == Some(false),
                    },
                    _ => false,
                };
                if off(a) && off(w) { self.settled(known, made, base) } else { v }
            }
            LOp::Ite(c, x, y) if !made.contains(&(v as usize)) => match self.sign(known, c) {
                Some(nonzero) => self.settled(known, made, if nonzero { x } else { y }),
                None => v,
            },
            _ => v,
        }
    }

    /// The branches of a turn a side of which leaves the loop: those of
    /// the turn's own region on whose one side `done`, the body's stop,
    /// is surely not zero. With them the stop is zero wherever the turn
    /// comes to its end, or this is no layout. A side that goes on may
    /// leave in its turn: a stop tested a part at a time.
    fn leaving(&self, done: u32) -> Result<HashMap<usize, (bool, Vec<u32>)>, String> {
        let (mut known, mut made): (HashMap<u32, bool>, HashSet<usize>) = (HashMap::new(), HashSet::new());
        let mut leaves = HashMap::new();
        self.leaving_in(0, done, &mut known, &mut made, &mut leaves);
        if leaves.is_empty() || self.sign(&known, done) != Some(false) {
            return Err(format!("a turn does not leave on each way where its stop is not zero (stop {done}, {:?}, {} exits)", self.low.ops[done as usize], leaves.len()));
        }
        Ok(leaves)
    }

    /// The branches of `region` that leave, and of the side of each that
    /// goes on.
    fn leaving_in(&self, region: usize, done: u32, known: &mut HashMap<u32, bool>, made: &mut HashSet<usize>, leaves: &mut HashMap<usize, (bool, Vec<u32>)>) {
        for &id in &self.order {
            let (LOp::Ite(c, ..), true) = (self.low.ops[id], self.region[id] == region && !self.led.contains(&id) && self.arms.contains_key(&id)) else { continue };
            if !self.switches.contains_key(&id) && !known.contains_key(&c) {
                let on = |nonzero: bool| {
                    let mut there = known.clone();
                    there.insert(c, nonzero);
                    (self.sign(&there, done) == Some(true)).then(|| self.low.outputs.iter().map(|&o| self.settled(&there, made, o)).collect::<Vec<u32>>())
                };
                let out = match (on(true), on(false)) {
                    (Some(values), None) => Some((true, values)),
                    (None, Some(values)) => Some((false, values)),
                    _ => None,
                };
                if let Some((out, values)) = out {
                    leaves.insert(id, (out, values));
                    known.insert(c, !out);
                    let (taken, other) = self.arms[&id];
                    self.leaving_in(if out { other } else { taken }, done, known, made, leaves);
                }
            }
            made.extend(self.members[&id].iter().copied());
        }
    }

    /// The first exit becomes the untaken edge of the head. It must
    /// leave the state unchanged and cannot fail a requirement, even
    /// on a call that still has turns left. The body is reached with
    /// the opposite test known, just as it was after the first LEAVE.
    fn take_guard(&mut self, lt: u32, need: &mut [u32]) -> Result<(), String> {
        let first = |&id: &usize| self.region[id] == 0 && self.arms.contains_key(&id) && !self.led.contains(&id);
        let id = self.order.iter().copied().find(first).ok_or("no first stop")?;
        let LOp::Ite(c, ..) = self.low.ops[id] else { return Err("no stop branch".into()) };
        let Some((true, values)) = self.leaves.remove(&id) else { return Err("first branch does not leave".into()) };
        let leaving = HashMap::from([(c, true)]);
        let equal = c == lt && matches!(self.low.ops[c as usize], LOp::Eq(..));
        if (!equal && self.low.ops[c as usize] != LOp::IsZero(lt))
            || values.iter().enumerate().any(|(j, &v)| self.low.ops[v as usize] != LOp::Var(j as u32))
            || self.low.requires.iter().any(|&(r, _)| self.sign(&leaving, r) != Some(true))
        {
            return Err("first stop is not an identity exit".into());
        }
        self.known.insert(c, false);
        for test in [lt, c] {
            for op in std::mem::take(&mut self.ops[test as usize]) {
                op.values().for_each(|v| need[v as usize] -= 1);
            }
        }
        if self.leaves.is_empty() {
            self.exit = None;
        }
        Ok(())
    }

    /// The branch `id`, one side of which leaves the loop: that side ends
    /// at the loop's exit with what the turn leaves there, and the other
    /// goes on as the code after the branch, its choices named. Where the
    /// side taken leaves, it is laid out apart.
    fn leave(&mut self, id: usize, mut pending: Vec<Op>, at: At, need: &mut Vec<u32>) -> Result<(At, Vec<Op>), String> {
        let (out, values) = self.leaves[&id].clone();
        let exit = self.exit.clone().expect("a turn that leaves has an exit");
        let LOp::Ite(c, ..) = self.low.ops[id] else { panic!("operation {id} is no branch") };
        pending.extend(self.ops[id].iter().cloned());
        // Keep the source side in LEAVE. Only the physical JUMPI and its
        // cost annotation change when we peel the last zero test.
        let (test, flip, _) = self.predicate(&mut pending, need, c, true, true);
        let jump_out = out ^ flip;
        pending.extend(self.branch_ops(test, need));
        let at = self.run(&pending, at, need)?;
        let (taken, other) = self.arms[&id];
        let (gone, stays) = if out { (taken, other) } else { (other, taken) };
        let chosen = self.chosen(id);
        let to_taken = self.label();
        self.push_label(to_taken);
        self.cut(&format!("LEAVE {} {}", self.position[c as usize], out as u8));
        let mark = self.marks.len();
        self.marks.push((self.code.len(), Mark::Side(0, 0)));
        self.code.push(0x57);

        // Each component's name at the exit, and 0 for a counter if present.
        let name = |v: u32, name: u32| {
            let (req, imms) = match self.low.ops[v as usize] {
                LOp::Const(k) | LOp::Num(k) => (vec![IMM], vec![k]),
                _ => (vec![v], vec![]),
            };
            Op { req, imms, commutes: false, result: Some(name), tail: vec![], gas: 0, wit: None, places: vec![], more: vec![], call: None }
        };
        let mut ends: Vec<Op> = values.iter().zip(&exit.names).filter(|(_, to)| exit.layout.contains(to)).map(|(&v, &to)| name(v, to)).collect();
        if let Some(zero) = exit.zero {
            ends.push(Op { req: vec![IMM], imms: vec![U256::ZERO], commutes: false, result: Some(zero), tail: vec![], gas: 0, wit: None, places: vec![], more: vec![], call: None });
        }
        let mut need_gone = vec![0u32; need.len()];
        self.reads(gone, &mut need_gone);
        ends.iter().flat_map(|op| op.values()).chain(exit.layout.iter().copied()).for_each(|v| need_gone[v as usize] += 1);
        // What the side that goes on reads: everything ahead but the
        // other side, and what that side was kept for.
        let mut read = vec![0u32; need.len()];
        self.reads(gone, &mut read);
        for &(choice, x, y) in &chosen {
            self.arm_end(choice, if out { x } else { y }).iter().flat_map(|op| op.values()).for_each(|v| read[v as usize] += 1);
        }
        values.iter().filter(|&&v| !self.number(v)).for_each(|&v| read[v as usize] += 1);
        let mut need_stays: Vec<u32> = need.iter().zip(&read).map(|(n, r)| n - r).collect();

        if jump_out {
            self.set_apart();
            self.place(to_taken);
        }
        self.known.insert(c, out);
        let start = At { stack: at.stack.clone(), cost: at.cost + 13 + jump_out as u32 };
        let (there, mut last) = self.steps_of(gone, start, &mut need_gone, None, Vec::new())?;
        if values.iter().zip(&exit.names).any(|(v, to)| exit.layout.contains(to) && !self.number(*v) && !there.stack.contains(v) && !last.iter().any(|op| op.result == Some(*v))) {
            return Err("a way out of a turn leaves a value that is not computed by then".into());
        }
        last.extend(ends);
        let there = self.run(&last, there, &mut need_gone)?;
        let there = self.settle(there, &need_gone, |stack| stack == &exit.layout[..], Some(&exit.layout))?;
        self.push_label(exit.label);
        self.code.push(0x56);
        self.steps += 1;
        self.cut("OUT");
        self.left.push((mark, jump_out, there.cost + 11));
        if jump_out {
            self.rejoin();
        } else {
            self.place(to_taken);
        }

        self.known.insert(c, !out);
        let start = At { stack: at.stack, cost: at.cost + 14 - jump_out as u32 };
        let (at, mut pending) = self.steps_of(stays, start, &mut need_stays, None, Vec::new())?;
        pending.extend(chosen.iter().flat_map(|&(choice, x, y)| self.arm_end(choice, if out { y } else { x })));
        *need = need_stays;
        Ok((at, pending))
    }

    /// The requirements tested in the code of `marks` and in the pieces
    /// `apart` laid apart, with `steps` the same as they nest: the gas up
    /// to each is `by` more.
    fn dearer(&mut self, marks: std::ops::Range<usize>, apart: std::ops::Range<usize>, by: u32, steps: &mut [Step]) {
        let add = |mark: &mut (usize, Mark)| {
            if let Mark::Revert(upto, _) | Mark::Fail(upto) = &mut mark.1 {
                *upto += by as i64;
            }
        };
        self.marks[marks].iter_mut().for_each(add);
        self.apart[apart].iter_mut().flat_map(|apart| apart.marks.iter_mut()).for_each(add);
        raise(steps, by);
    }

    /// A chain of tests of one node, after the operations `pending`: the
    /// node, on top, picks a byte of a table, a literal of 32 bytes, and a
    /// JUMP goes to the place that byte gives. BYTE leaves 0 for a node of
    /// 32 or more, so nothing is asked of the node: 0 is the side taken
    /// where no test holds, the byte of every number not tested, and the
    /// other sides are counted from it. The sides follow, each a block
    /// that starts at a JUMPDEST and ends where `join` says, the costlier
    /// last (`fork`). Where that is the side of no test the others lie
    /// before it and the byte is subtracted from its place; else it comes
    /// first and the byte is added.
    ///
    /// A side that lays out nothing, the stack at the jump being the
    /// layout the sides meet in, has no block: its byte leads to the
    /// place they meet, which lies past every side. So the bytes are then
    /// added to a place before the sides. Where the node is known to be
    /// at most a number below 32 (`mask_of`) that place is the JUMP's own
    /// and every value up to the number has its byte, the side of no test
    /// like any other; a value past the number would find 0 and jump to
    /// the JUMP, which is no JUMPDEST. Where the node may be any word the
    /// byte 0 must stay the side of no test, so that side has to lie first
    /// and have a block.
    #[allow(clippy::too_many_arguments)]
    fn switch(&mut self, switch: Switch, pending: Vec<Op>, at: At, need: &mut Vec<u32>, tail: &[Op], join: &mut Join, falls: bool) -> Result<(), String> {
        let depth = switch.links.len();
        // Each side: its region, what gives its value the names of the
        // branches it lies in, and how deep in the chain it is.
        let link = |e: &Self, t: usize| e.arm_end(switch.links[t].0, switch.links[t + 1].0 as u32);
        let mut sides: Vec<(usize, Vec<Op>, usize)> = Vec::new();
        for (i, &(ite, _, taken)) in switch.links.iter().enumerate() {
            let LOp::Ite(_, x, _) = self.low.ops[ite] else { panic!("operation {ite} is no branch") };
            sides.push((taken, self.arm_end(ite, x), i));
        }
        let LOp::Ite(_, _, y) = self.low.ops[switch.links[depth - 1].0] else { panic!("the chain ends in no branch") };
        sides.push((switch.default, self.arm_end(switch.links[depth - 1].0, y), depth - 1));
        // The costlier side last, where it falls into the place they meet.
        let weights: Vec<u32> = sides.iter().map(|side| self.weight(side.0)).collect();
        let cheap = self.opt.fall_cheap;
        let last = (0..sides.len()).max_by_key(|&j| (if cheap { u32::MAX - weights[j] } else { weights[j] }, j)).expect("a chain has sides");
        let first = if last == depth { None } else { Some(depth) };
        let order: Vec<usize> = first.into_iter().chain((0..sides.len()).filter(|&j| j != last && Some(j) != first)).chain([last]).collect();

        // PUSH32 table, SWAP1, BYTE, PUSH2 the place of the side of no test,
        // ADD or SUB. Or the table pushed before the operations that
        // compute the node for this jump alone, so that the node comes to
        // lie over it and nothing is swapped; or that with those
        // operations run last, where nothing after them reads what they
        // make. Whichever costs least, the earlier on a tie. The table is
        // found again by its bytes, which are filled in below.
        let fold = if first.is_some() { 0x01 } else { 0x03 };
        let mark = [0xa5u8; 32];
        let table_push: Vec<u8> = std::iter::once(0x7f).chain(mark).collect();
        let op = |req: Vec<u32>, result: Option<u32>, tail: Vec<u8>, gas: u32, wit: Option<u32>| Op { req, imms: vec![], commutes: false, result, tail, gas, wit, places: vec![], more: vec![], call: None };
        let mut swapped = pending.clone();
        swapped.push(op(vec![switch.sel], None, table_push.iter().copied().chain([0x90, 0x1a, 0x61, 0, 0, fold]).collect(), 15, Some(switch.sel)));
        // The operation that makes the node, with those just before it
        // that make what this jump alone reads: the table goes before them.
        let mut wanted = vec![switch.sel];
        let made = pending.iter().rposition(|op| op.result == Some(switch.sel));
        let mut from = made.map_or(pending.len(), |at| at + 1);
        while from > 0 && pending[from - 1].result.is_some_and(|made| wanted.contains(&made)) && pending[from - 1].more.is_empty() && pending[from - 1].call.is_none() {
            from -= 1;
            wanted.extend(pending[from].values().filter(|&v| need[v as usize] == 1));
        }
        let push = op(vec![], Some(switch.table), table_push.clone(), 3, None);
        let read = op(vec![switch.table, switch.sel], None, vec![0x1a, 0x61, 0, 0, fold], 9, Some(switch.sel));
        let mut orders: Vec<Vec<Op>> = vec![swapped];
        if let Some(made) = made.filter(|&at| from <= at) {
            let (before, rest) = pending.split_at(from);
            let (own, after) = rest.split_at(made + 1 - from);
            orders.push(before.iter().chain([&push]).chain(own).chain(after).chain([&read]).cloned().collect());
            let makes = |v: u32| own.iter().any(|op| op.result == Some(v));
            if !after.is_empty() && !after.iter().any(|op| op.values().any(makes)) {
                orders.push(before.iter().chain(after).chain([&push]).chain(own).chain([&read]).cloned().collect());
            }
        }
        let start = self.code.len();
        let opt = if self.in_body { &self.body_opt } else { self.opt };
        // The switch consumes an implicit destination above the
        // visible stack. Its jump sequence must not leave any spills.
        let opt = &Options { places: 0, ..*opt };
        let cheapest = |ops: &[Op], need: &mut Vec<u32>| -> Result<State, String> {
            let beam = run_with(ops, vec![State { stack: at.stack.clone(), cost: 0, code: None, mem: vec![], top: 0 }], need, self.p, opt, false)?;
            Ok(beam.into_iter().min_by_key(|s| s.cost).expect("beam is never empty here"))
        };
        let mut found: Option<(State, Vec<u32>)> = None;
        let mut failed = None;
        for (i, order) in orders.iter().enumerate() {
            let mut left = need.clone();
            left[switch.table as usize] += (i > 0) as u32;
            match cheapest(order, &mut left) {
                Ok(state) if found.as_ref().is_none_or(|(best, _)| state.cost < best.cost) => found = Some((state, left)),
                Ok(_) => {}
                Err(why) => failed = failed.or(Some(why)),
            }
        }
        let Some((best, left)) = found else { return Err(failed.expect("an order was tried")) };
        *need = left;
        let saved = self.append(&best);
        let mut at = At { stack: best.stack.clone(), cost: at.cost + best.cost - saved };
        let found = (start..self.code.len().saturating_sub(32)).rev().find(|&i| self.code[i] == 0x7f && self.code[i + 1..i + 33] == mark).expect("the table's PUSH32");
        self.code[found + 1..found + 33].fill(0);
        let (table_at, mut base_at) = (found + 1, self.code.len() - 3);
        if opt.cascade {
            let LOp::Ite(_, value, _) = self.low.ops[switch.links[0].0] else { unreachable!() };
            let len = at.stack.len();
            if let Some(k) = at.stack.iter().position(|&v| v == value) {
                if k + 1 < len && len - k <= 16 {
                    self.code.extend([0x90, 0x8f + (len - k) as u8, 0x90]);
                    self.steps += 3;
                    at.cost += 9;
                    at.stack.swap(k, len - 1);
                }
            }
        }
        let shift_wit = if opt.cascade { self.wit.clone() } else { Vec::new() };
        let switch_steps = self.steps;
        self.cut(&format!("WAYS {} {}", self.position[switch.sel as usize], self.position[switch.links[0].0]));
        let mut jump_at = self.code.len();
        self.code.push(0x56);
        let bound = mask_of(self.low, switch.sel);
        let (mut labels, mut direct) = (vec![0usize; sides.len()], vec![false; sides.len()]);
        let leads = first.is_some();

        // What each side alone reads.
        let own: Vec<Vec<u32>> = sides
            .iter()
            .map(|(region, value, _)| {
                let mut reads = vec![0u32; need.len()];
                self.reads(*region, &mut reads);
                value.iter().flat_map(|op| op.values()).for_each(|v| reads[v as usize] += 1);
                reads
            })
            .collect();
        let mut targets = vec![0usize; sides.len()];
        // What each side costs at most, to where the sides meet.
        let mut most = vec![0u32; sides.len()];
        let (fix, plan, placed, costs) = (self.fixups.len(), self.plan.len(), self.placed.len(), join.costs.len());
        let metadata = |e: &Self| (e.marks.len(), e.calls.len(), e.ways.len(), e.loops_at.len(), e.apart.len());
        let before = metadata(self);
        for (nth, &j) in order.iter().enumerate() {
            let from = join.costs.len();
            self.plan.push(format!("CASE {j}"));
            let label = self.label();
            labels[j] = label;
            targets[j] = self.code.len();
            let (plan_from, fixups_from) = (self.plan.len(), self.fixups.len());
            self.place(label);
            // Not what the other sides read, nor the names of the branches
            // deeper in the chain than this side.
            let mut need_side = need.clone();
            for (_, reads) in own.iter().enumerate().filter(|(other, _)| *other != j) {
                need_side.iter_mut().zip(reads).for_each(|(n, r)| *n -= r);
            }
            for t in sides[j].2..depth - 1 {
                link(self, t).iter().flat_map(|op| op.values()).for_each(|v| need_side[v as usize] -= 1);
            }
            // What lay between the tests this side is past it computes first, and not the rest.
            let mut first: Vec<Op> = Vec::new();
            for id in self.order.clone() {
                let Some(&(_, test)) = switch.before.iter().find(|(op, _)| *op == id) else { continue };
                match test < j {
                    true => first.extend(self.ops[id].iter().cloned()),
                    false => self.ops[id].iter().flat_map(|op| op.values()).for_each(|v| need_side[v as usize] -= 1),
                }
            }
            let ends: Vec<Op> = sides[j].1.iter().cloned().chain((0..sides[j].2).rev().flat_map(|t| link(self, t))).chain(tail.iter().cloned()).collect();
            // The JUMP, and the JUMPDEST the side starts at.
            let start = At { stack: at.stack.clone(), cost: at.cost + 9 };
            self.side(sides[j].0, start, &mut need_side, first, ends, join, falls && nth + 1 == order.len())?;
            // A block that is its JUMPDEST and the jump to where the sides
            // meet is left out: the table leads there.
            let block = &self.code[targets[j]..];
            let nothing = block.len() == 5 && block[0] == 0x5b && block[1] == 0x61 && block[4] == 0x56;
            let only = self.plan.len() == plan_from + 1 && self.fixups.len() == fixups_from + 1;
            if nothing && only && !self.opt.cascade && (bound.is_some() || (leads && j != depth)) {
                self.code.truncate(targets[j]);
                self.plan.truncate(plan_from);
                self.fixups.truncate(fixups_from);
                self.placed.pop();
                *join.costs.last_mut().expect("the side's gas") -= 12;
                direct[j] = true;
            }
            most[j] = join.costs[from..].iter().copied().max().expect("a side has a way through");
        }
        // An unrestricted BYTE table has a zero displacement for its
        // default. Put that (longest) case first and fall through shorter
        // suffixes. Every path still starts at its own JUMPDEST.
        let mut folded = false;
        let mut strided = false;
        if self.opt.cascade && falls && first.is_none() && !direct.contains(&true)
            && self.placed.len() == placed + sides.len() && join.costs.len() == costs + sides.len()
            && metadata(self) == before
        {
            if let Some(arms) = cascade_arms(&self.code, &targets, &self.fixups[fix..], join.label, &mut self.plan[plan..]) {
                self.fixups.truncate(fix);
                self.code.truncate(targets[0]);
                self.placed.truncate(placed);
                let mut arms = arms;
                if found + 33 <= base_at - 2 && self.code[base_at - 2] == 0x1a && shift_wit.len() >= 3 {
                    let extract = &self.code[found + 33..base_at - 2];
                    if let Some((padded, r, a, m)) = stride_layout(self.low, &switch, &arms, extract) {
                        let n = shift_wit.len();
                        if shift_wit[n-2..] == [switch.sel, switch.sel] && matches!(self.low.ops[switch.sel as usize], LOp::And(s,_) if s == shift_wit[n-3]) {
                            let mut dispatch = vec![extract[0] - 1, 0x60, a, 0x1c, 0x60, m, 0x16];
                            dispatch.extend_from_slice(&extract[7..]);
                            dispatch.extend_from_slice(&self.code[base_at - 1..]);
                            self.code.truncate(found);
                            self.code.extend(dispatch);
                            jump_at -= 34;
                            base_at -= 34;
                            self.steps = switch_steps - 2;
                            self.wit.extend_from_slice(&shift_wit[..n-3]);
                            self.wit.extend([r, switch.sel]);
                            self.cut(&format!("WAYS {} {}", self.position[switch.sel as usize], self.position[switch.links[0].0]));
                            self.plan.swap_remove(plan - 1);
                            arms = padded;
                            strided = true;
                        }
                    }
                }
                // The empty suffix can enter the join itself.
                let shared = arms[0].is_empty();
                for j in (0..=depth).rev() {
                    targets[j] = self.code.len();
                    self.labels[labels[j]] = self.base + targets[j];
                    self.placed.push((labels[j], targets[j]));
                    if shared {
                        let seg = &mut self.plan[plan + 2*j + 1];
                        let (n, wit) = seg[4..].split_once(" : ").unwrap();
                        *seg = format!("SEG {} : {wit}", n.parse::<usize>().unwrap() - 1);
                    }
                    if !shared || j > 0 { self.code.push(0x5b); }
                    self.code.extend(&arms[j]);
                    most[j] = most[j] + j as u32 - if j < depth { 11 } else { 0 } - shared as u32 - 6 * strided as u32;
                    join.costs[costs + j] = most[j];
                }
                self.code[base_at + 2] = if strided { 0x03 } else { 0x01 };
                folded = true;
            }
        }
        let top = most.iter().copied().max().expect("a chain has sides");
        let ways = (0..sides.len()).map(|j| (if direct[j] { join.label } else { labels[j] }, top - most[j])).collect();
        self.marks.push((jump_at, Mark::Ways(ways)));
        self.trace.last_mut().expect("a list of steps").push(Step::Ways);
        if direct.iter().any(|&d| d) {
            let to = |j: usize| if direct[j] { join.label } else { labels[j] };
            let side_of = |value: usize| switch.links.iter().position(|link| link.1 == value).unwrap_or(depth);
            let base = match bound {
                Some(mask) => {
                    let base = self.label();
                    self.labels[base] = self.base + jump_at;
                    self.placed.push((base, jump_at));
                    self.code[base_at + 2] = 0x01;
                    self.ways.extend((0..=mask).map(|value| (table_at + value, base, to(side_of(value)))));
                    base
                }
                None => {
                    self.ways.extend(switch.links.iter().map(|link| (table_at + link.1, labels[depth], to(side_of(link.1)))));
                    labels[depth]
                }
            };
            self.fixups.push((base_at, base));
            self.plan.push(format!("JOIN {}", self.position[switch.links[0].0]));
            return Ok(());
        }
        if strided {
            self.fixups.push((base_at, labels[0]));
            self.plan.push(format!("JOIN {}", self.position[switch.links[0].0]));
            return Ok(());
        }
        self.fixups.push((base_at, labels[depth]));
        for &(_, value, _) in &switch.links {
            let side = switch.links.iter().position(|link| link.1 == value).expect("a test of the chain");
            let apart = if folded || first.is_some() { targets[side].checked_sub(targets[depth]) } else { targets[depth].checked_sub(targets[side]) };
            let Some(Ok(offset)) = apart.map(u8::try_from) else {
                return Err("the sides of a chain of tests lie too far apart for a table of bytes".into());
            };
            self.code[table_at + value] = offset;
        }
        self.plan.push(format!("JOIN {}", self.position[switch.links[0].0]));
        Ok(())
    }

    /// One side of a branch: the operations of `region`, then `tail`, then
    /// the swaps and pops to the layout the sides meet in, and a jump
    /// there unless the code falls into it. The first side laid out fixes
    /// the layout: one copy of each value still read, nothing else. A
    /// side that ends in a branch whose value is its own does not come back
    /// from it: that branch's sides go where this one would.
    fn side(&mut self, region: usize, at: At, need: &mut Vec<u32>, first: Vec<Op>, tail: Vec<Op>, join: &mut Join, falls: bool) -> Result<(), String> {
        let last = self.order.iter().rev().copied().find(|&id| self.region[id] == region);
        let inner = match self.together {
            false => last.filter(|&id| self.arms.contains_key(&id) && tail.first().is_some_and(|op| op.req == [id as u32])),
            // With several choices to a branch: the branch the side's last
            // operation belongs to, where nothing else of the side follows
            // its first choice, no requirement waits for its join, and it
            // is no jump by a table.
            true => self.members.iter().find(|(_, group)| last.is_some_and(|last| group.contains(&last))).map(|(&leader, _)| leader).filter(|leader| {
                let place = |id: usize| self.order.iter().position(|&at| at == id).expect("an operation of the order");
                let alone = self.order[place(*leader) + 1..].iter().all(|id| self.region[*id] != region || self.members[leader].contains(id));
                let waits = self.asks.get(&region).is_some_and(|asks| asks.iter().any(|ask| matches!(ask.2, Ask::Here(Some(after)) if after >= place(*leader))));
                alone && !waits && !self.switches.contains_key(leader)
            }),
        };
        let (at, mut pending) = self.steps_of(region, at, need, inner, first)?;
        if let Some(id) = inner {
            return self.fork(id, pending, at, need, &tail, join, falls);
        }
        if self.asks.get(&region).is_some_and(|asks| self.asked.get(&region).copied().unwrap_or(0) < asks.len()) {
            return Err("a side of a branch ends before a requirement it is to test".into());
        }
        pending.extend(tail);
        let at = self.run(&pending, at, need)?;
        let at = match join.meet.clone() {
            None => {
                let after = need.clone();
                let clean = |stack: &[u32]| stack.iter().all(|&v| after[v as usize] > 0 && stack.iter().filter(|&&s| s == v).count() == 1);
                let at = self.settle(at, &after, clean, None)?;
                (join.meet, join.after) = (Some(at.stack.clone()), after);
                at
            }
            Some(meet) => {
                assert_eq!(*need, join.after, "the sides of a branch leave different reads ahead");
                self.settle(at, need, |stack| stack == &meet[..], Some(&meet))?
            }
        };
        let mut cost = at.cost;
        if !falls {
            self.push_label(join.label);
            self.code.push(0x56);
            self.steps += 1;
            cost += 11;
        }
        self.cut("SEG");
        join.costs.push(cost);
        Ok(())
    }
}

/// The functions `low` calls, from its own code, its loops' bodies and
/// their own: each by its number, with its body and how many arguments.
fn gather<'a>(low: &'a Lowered, places: &'a Places, into: &mut BTreeMap<usize, (&'a Lowered, &'a Places, usize, usize)>) {
    for (l, lp) in low.loops.iter().enumerate() {
        gather(&lp.body, &places.inner[l], into);
        if lp.count.is_none() {
            into.entry(places.number[l]).or_insert((&lp.body, &places.inner[l], lp.init.len(), lp.number as usize));
        }
    }
}

/// Solve liveness on the physical loop frames. A forwarded variable
/// needs no slot unless its result is observed, including through an
/// enclosing loop. The two edges out of a live slot account for the
/// zero-turn result and the back edge. Ordinary operations, requirements
/// and stops are roots, so a store or failure can never disappear here.
fn strip_frames(low: &mut Lowered) -> bool {
    #[derive(Default)]
    struct Uses {
        edges: Vec<Vec<usize>>,
        roots: Vec<usize>,
    }
    impl Uses {
        fn scan(&mut self, g: &Lowered, parent: Option<usize>) {
            let starts: Vec<_> = g.loops.iter().map(|lp| {
                let start = self.edges.len();
                self.edges.resize_with(start + lp.init.len(), Vec::new);
                start
            }).collect();
            let slot = |id: u32| match g.ops[id as usize] {
                LOp::Var(j) => parent.map(|p| p + j as usize),
                LOp::LoopOut(l, j) if g.loops[l as usize].count.is_some() => Some(starts[l as usize] + j as usize),
                _ => None,
            };
            for op in &g.ops {
                self.roots.extend(op.reads(false).into_iter().filter_map(|(v, _)| slot(v)));
            }
            self.roots.extend(g.requires.iter().filter_map(|&(v, _)| slot(v)));
            self.roots.extend(g.stop_at.and_then(slot));
            for (j, &out) in g.outputs.iter().enumerate() {
                match (parent, slot(out)) {
                    (Some(p), Some(from)) => self.edges[p + j].push(from),
                    // Keep computed results, including all memory effects.
                    (Some(p), None) => self.roots.push(p + j),
                    (None, Some(from)) => self.roots.push(from),
                    _ => {}
                }
            }
            for (lp, &start) in g.loops.iter().zip(&starts) {
                self.roots.extend(lp.count.and_then(slot));
                for (j, &arg) in lp.init.iter().enumerate() {
                    self.edges[start + j].extend(slot(arg));
                    if lp.count.is_none() { self.roots.push(start + j); }
                }
            }
            for (lp, start) in g.loops.iter().zip(starts) {
                self.scan(&lp.body, lp.count.map(|_| start));
            }
        }
    }
    fn apply(g: &mut Lowered, live: &mut &[bool]) {
        for lp in &mut g.loops {
            let (slots, rest) = live.split_at(lp.init.len());
            lp.omitted = (0..slots.len()).filter(|&i| !slots[i]).collect();
            *live = rest;
        }
        for lp in &mut g.loops { apply(&mut lp.body, live); }
    }
    let mut uses = Uses::default();
    uses.scan(low, None);
    let mut live = vec![false; uses.edges.len()];
    while let Some(id) = uses.roots.pop() {
        if !std::mem::replace(&mut live[id], true) {
            uses.roots.extend(&uses.edges[id]);
        }
    }
    apply(low, &mut live.as_slice());
    live.contains(&false)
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
pub fn emit_structured(low: &Lowered, places: &Places, opt: &Options, base: usize) -> Result<Structured, String> {
    if opt.array_base == 0 && !places.regions && !any_op(low, &on_array) {
        return emit_whole(low, places, opt, base);
    }
    if any_op(low, &|op| matches!(op, LOp::HashAt(_) | LOp::HashPair(..))) {
        return Err("a kernel that keeps arrays and hashes two words a bit puts in order is not laid out: they would be stored where a read past an array's end finds zero".into());
    }
    let build_one = |low: &Lowered, opt: &Options| {
        emit_arrays(low, places, opt, base).or_else(|why| {
            if opt.places != 0 || !(why.contains("no stack arrangement") || why.contains("no swaps and pops")) {
                return Err(why);
            }
            // Prefer retaining every word a DUP reaches. Leave headroom
            // for operands if even that fails. Keep the ROM retry stable.
            let retry = |n| emit_arrays(low, places, &Options {
                places: n, beam: opt.beam.min(3), shapes: false, ..*opt
            }, base);
            let mut built = if opt.rom_scratch == 0 { retry(16).or_else(|_| retry(13))? } else { retry(13)? };
            built.notes.push(format!("local memory after {why}"));
            Ok(built)
        })
    };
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
        let scratch = 32 * (1 + low.scratch());
        if scratch > u16::MAX as usize {
            return Err("literal array scratch is beyond PUSH2".into());
        }
        let opt = &Options { rom_scratch: scratch, ..*opt };
        let mut built = build(&placed, opt)?;
        // The ROM is external to the emitted units. If its offsets would
        // overflow, collect relocations again with local frame PCs.
        let payload = built.data.len() + if opt.external_rom { 0 } else { data.iter().map(Vec::len).sum::<usize>() };
        let transfer = super::COPY_WORDS.len() + 6;
        if opt.project && !built.objects && built.code.len() + payload + transfer > 65536 {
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

/// Assign temporary table numbers only to reads that survive lowering. The
/// same table in two functions or turns shares one packed byte string.
fn place_rom(low: &mut Lowered, offsets: &mut HashMap<Vec<U256>, usize>, data: &mut Vec<Vec<u8>>) -> Result<(), String> {
    for op in &mut low.ops {
        if let LOp::Rom(t, _, _, off) = op {
            let table = &low.tables[*t as usize];
            if let Some(&at) = offsets.get(table) {
                *off = at;
                continue;
            }
            let width = rom_width(table);
            if table.len() > 65536 / width || data.len() > u16::MAX as usize {
                return Err("literal array data is beyond PUSH2".into());
            }
            *off = data.len();
            offsets.insert(table.clone(), *off);
            let mut bytes = Vec::with_capacity(width * table.len());
            for word in table {
                bytes.extend_from_slice(&word.to_be_bytes::<32>()[32 - width..]);
            }
            data.push(bytes);
        }
    }
    for lp in &mut low.loops {
        place_rom(&mut lp.body, offsets, data)?;
    }
    Ok(())
}

/// Recover relocation sites after scheduling, at instruction boundaries
/// only. The other CODECOPY (Pick) takes three consecutive PUSH2s.
fn link_rom(built: &mut Structured, data: Vec<Vec<u8>>, base: usize, external: bool) -> Result<(), String> {
    let code = &mut built.code;
    let mut pc = 0;
    let mut copies = Vec::new();
    while pc < code.len() {
        if code[pc..].starts_with(&super::CALL_COPY) { copies.push(pc); }
        pc += 1 + if (0x60..=0x7f).contains(&code[pc]) { (code[pc] - 0x5f) as usize } else { 0 };
    }
    if built.objects && !copies.is_empty() {
        // This preliminary object set only communicates oversize. The
        // partition pass emits each transfer inline at its owning frame.
        return Ok(());
    }
    if !copies.is_empty() {
        let entry = code.len();
        // Move the return address below the three arguments. The inline
        // body leaves dst above it, even when the byte count is zero.
        code.extend([0x5b,0x92,0x91,0x90]);
        code.extend(super::COPY_WORDS);
        code.extend([0x90,0x56]);
        for &site in &copies {
            if let Ok(to) = u16::try_from(base + entry) {
                code[site+1..site+3].copy_from_slice(&((base + site + 7) as u16).to_be_bytes());
                code[site+4..site+6].copy_from_slice(&to.to_be_bytes());
                code[site+6] = 0x56;
            }
        }
        built.plan.push(format!("TRANSFER {} {}", base + entry, copies.len()));
    }
    let data_len = built.data.len() + if external { 0 } else { data.iter().map(Vec::len).sum::<usize>() };
    if !built.objects && base + code.len() + data_len > 65536 {
        return Err(format!("layout beyond PUSH2 at {base} ({} code bytes, {data_len} data bytes)", code.len()));
    }
    let mut starts = vec![0];
    if built.objects {
        starts.extend(built.plan.iter().filter_map(|l| l.strip_prefix("FN ")?.split_whitespace().nth(1)?.parse::<usize>().ok()));
    }
    // place_rom already deduplicated the tables across every body.
    // Keep the complete last entry, including any low zero bytes.
    let mut offsets = Vec::new();
    let mut address = [0; 20];
    if external && !data.is_empty() {
        built.external_rom.push(0x00);
        for table in &data {
            offsets.push(built.external_rom.len());
            built.external_rom.extend(table);
        }
        let init = crate::pack::init_code(&built.external_rom)?;
        address.copy_from_slice(evmrun::create2_address(evmrun::PROXY, &[0; 32], &init).as_slice());
    }
    if !external { built.rom = data.into_iter().map(|bytes| (bytes, Vec::new())).collect(); }
    let mut at = 0;
    while at < code.len() {
        let frame = starts[starts.partition_point(|&s| s <= at) - 1];
        if let Some(&w) = code.get(at+19).filter(|&&w| (1..32).contains(&w)) {
            if code[at..].starts_with(&super::pack_low(w)) {
                for (site, target) in [(7, 26), (32, 10)] {
                    if built.objects { built.jumps.push(at+site); }
                    let pc = u16::try_from(base + at - frame + target).map_err(|_| "packed hash exceeds PUSH2")?;
                    code[at+site..at+site+2].copy_from_slice(&pc.to_be_bytes());
                }
                built.loops_at.push((at+34, 63));
            }
        }
        if code[at..].starts_with(&super::COPY_WORDS) {
            // A turn marker charges taken backedges and credits the
            // final fallthrough. This bottom-tested loop therefore has
            // a model price of two iterations (145), or 32 if empty.
            built.loops_at.push((at+36, 50));
            built.marks.push((at+4, Mark::Side(0, 113)));
            for (site, target) in [(2, 11), (8, 40), (34, 19)] {
                if built.objects { built.jumps.push(at+site); }
                let pc = u16::try_from(base + at - frame + target).map_err(|_| "copy exceeds PUSH2")?;
                code[at+site..at+site+2].copy_from_slice(&pc.to_be_bytes());
            }
        }
        if let [0x61, hi, lo, 0x01, 0x60, _, 0x90, 0x61, _, _, op, ..] = code[at..] {
            let off = u16::from_be_bytes([hi, lo]) as usize;
            if external && op == 0x73 && code.get(at + 31) == Some(&0x3c) {
                let target = *offsets.get(off).ok_or("invalid external table relocation")?;
                code[at+1..at+3].copy_from_slice(&(target as u16).to_be_bytes());
                code[at+11..at+31].copy_from_slice(&address);
            } else if !external && op == 0x39 {
                let (_, sites) = built.rom.get_mut(off).ok_or("invalid literal array relocation")?;
                sites.push(at + 1);
            }
        }
        at += if (0x60..=0x7f).contains(&code[at]) { code[at] as usize - 0x5e } else { 1 };
    }
    if built.objects {
        // A ROM can be referenced from independently deployed modules.
        // Give each relocation its own payload in the object archive.
        for (bytes, sites) in built.rom.drain(..) {
            for site in sites {
                built.refs.push((site, built.data.len()));
                built.data.extend(&bytes);
            }
        }
    }
    Ok(())
}

fn emit_arrays(low: &Lowered, places: &Places, opt: &Options, base: usize) -> Result<Structured, String> {
    // Where its own memory ends is asked of a build with one layout of
    // each loop: a layout moves the stack and no word of memory. Where
    // the build with every layout does end elsewhere, it is asked again
    // of that one.
    let ends = |built: &Structured| built.top.max(built.memory_end).max(opt.rom_scratch + 32).div_ceil(32) * 32;
    let whole = |from: usize| emit_whole(low, places, &Options { array_base: from, ..*opt }, base);
    let mut from = ends(&emit_whole(low, places, &Options { array_base: 1 << 15, shapes: false, hot_frames: [None; 16], ..*opt }, base)?);
    let mut built = whole(from)?;
    if (opt.shapes && ends(&built) != from) || (opt.hot_frames[0].is_some() && ends(&built) > from) {
        from = ends(&whole(1 << 15)?);
        built = whole(from)?;
    }
    if ends(&built) > from {
        return Err("scratch memory overlaps the first array".into());
    }
    built.grows = true;
    // Where the first array lies: the checker lays its regions from there.
    built.plan.insert(0, format!("REGIONS {from}"));
    // Its plan is followed against the copy with its arrays, whose bodies
    // keep the numbers the source gave them: the plan names them so.
    fn walk(low: &Lowered, places: &Places, source: &mut HashMap<usize, usize>) {
        for (l, lp) in low.loops.iter().enumerate() {
            source.insert(places.number[l], lp.number as usize);
            walk(&lp.body, &places.inner[l], source);
        }
    }
    let mut source = HashMap::new();
    walk(low, places, &mut source);
    if built.objects {
        for (_, id) in &mut built.calls { *id = source[id]; }
    }
    for line in built.plan.iter_mut() {
        let mut parts = line.splitn(3, ' ');
        if let (Some(head @ ("LOOP" | "CALL" | "FN" | "SEED")), Some(number), Some(rest)) = (parts.next(), parts.next(), parts.next()) {
            if let Some(to) = number.parse::<usize>().ok().and_then(|number| source.get(&number)) {
                *line = format!("{head} {to} {rest}");
            }
        }
    }
    Ok(built)
}

// Prefer the deepest counted bodies, leaving called functions to their
// own frame trials. A repeated body needs only one slot.
fn focus_loops(body: &Lowered, slots: &mut [usize; 3]) {
    for lp in body.loops.iter().filter(|lp| lp.count.is_some()) {
        focus_loops(&lp.body, slots);
        let id = lp.number as usize;
        if !slots.contains(&id) {
            let Some(slot) = slots.iter_mut().find(|s| **s == usize::MAX) else { return };
            *slot = id;
        }
    }
}

fn emit_whole(low: &Lowered, places: &Places, opt: &Options, base: usize) -> Result<Structured, String> {
    let mut found = BTreeMap::new();
    gather(low, places, &mut found);
    let mut functions: BTreeMap<usize, Function> = BTreeMap::new();
    // A function writes its results where a hash takes them, and leaves
    // none on the stack, where every call of it is of that shape
    // (`fed_hashes`) and is made by code laid out once, the kernel's own
    // or another function's, and by no turn of a loop: then what many
    // calls return need not lie on the stack together.
    let units: Vec<(&Lowered, &Places)> = std::iter::once((low, places)).chain(found.values().map(|&(body, inside, _, _)| (body, inside))).collect();
    let mut into: BTreeMap<usize, Vec<u8>> = BTreeMap::new();
    let lands = |into: &BTreeMap<usize, Vec<u8>>, l: u32| into.get(&places.number[l as usize]).cloned();
    let mut wanted: BTreeMap<usize, Vec<u8>> = BTreeMap::new();
    for &number in found.keys().filter(|&&number| opt.land && !turn_calls(low, places, number, false)) {
        let sites = units.iter().flat_map(|&(unit, inside)| (0..unit.loops.len()).filter(move |&l| unit.loops[l].count.is_none() && inside.number[l] == number).map(move |l| part_lengths(unit, l as u32)));
        let lens: Vec<Option<Vec<u8>>> = sites.collect();
        if let Some(Some(first)) = lens.first().filter(|first| lens.iter().all(|other| other == *first)) {
            wanted.insert(number, first.clone());
        }
    }
    // All of them together, where that lays the bytes out: the results of
    // one function may lie beside another's in the same hash. Else one at
    // a time, each kept if the hashes still come out with it.
    let fits = |into: &BTreeMap<usize, Vec<u8>>| units.iter().all(|&(unit, inside)| fed_hashes(unit, &|l| into.get(&inside.number[l as usize]).cloned()).is_some());
    if fits(&wanted) {
        into = wanted;
    } else {
        for (number, lens) in wanted {
            into.insert(number, lens);
            if !fits(&into) {
                into.remove(&number);
            }
        }
    }
    let feeds = fed_hashes(low, &|l| lands(&into, l)).unwrap_or_default();
    let fed: Vec<usize> = feeds.iter().map(|fed| fed.hash).collect();
    // Each keeps its tables in memory of its own, after the words any of
    // them hashes or returns: a call leaves the caller's memory outside
    // what the function writes, and the checker holds it to that.
    let mut memory = 32 * low.outputs.len().max(low.scratch_without(&fed));
    if opt.array_base > 0 {
        memory = memory.max(opt.rom_scratch + 32).max(32 * (low.scratch_without(&fed) + 1));
    }
    let mut notes: Vec<String> = Vec::new();
    for (&number, &(body, inside, args, source)) in &found {
        let lens = into.get(&number).cloned().unwrap_or_default();
        // Shared helpers amortize a deeper search across all call sites.
        let hot_leaf = opt.objects && opt.bounded_joins && body.loops.is_empty() && body.ops.len() <= 64;
        let helper = if (hot_leaf || opt.hot) && body.ops.len() <= 96 {
            Options { beam: opt.beam.max(16), max_moves: opt.max_moves.max(5), max_swap: opt.max_swap.max(6), ..*opt }
        } else { *opt };
        // Sibling leaf frames never coexist. Reuse the low scratch window
        // for their streamed outputs and advertise the entire clobber range.
        let local_feed = opt.cascade && opt.array_base == 0 && opt.rom_scratch == 0
            && body.loops.is_empty() && lens.is_empty() && !apart_hashes(body, &[], true).is_empty();
        let start = if local_feed { 0 } else { memory };
        let layout = |search: &Options| emit_unit(body, inside, search, 0, Some((args, &lens)), &functions, start);
        let mut built = layout(&helper).map_err(|why| format!("function {number}: {why}"))?;
        if (hot_leaf || opt.hot) && body.loops.is_empty() && body.ops.len() <= 96 {
            for pressure in [true, false] {
                for strict in [false, true] {
                    let trial = Options { beam: helper.beam.max(40), pressure, strict, ..helper };
                    if let Ok(other) = layout(&trial) {
                        if other.code.len() <= built.code.len() && other.gas < built.gas {
                            built = other;
                        }
                    }
                }
            }
        }
        // Compare complete functions with the same lowered graph, region
        // base and callee ABIs. Propagate only the winner's clobber set,
        // jump/data relocations and plan. Repeat on both scratch passes.
        if opt.objects && opt.hot_frames.contains(&Some(source)) {
            let mut hot = Options {
                beam: helper.beam.max(6),
                max_moves: 4,
                hot: true,
                shapes: true,
                again: 1_000_000,
                pin: true,
                immediate_offsets: true,
                entry_cost: true,
                fuse_count: true,
                align_turns: true,
                read_schedule: true,
                limit: work_done().saturating_add(6_000_000),
                ..helper
            };
            focus_loops(body, &mut hot.hot_bodies);
            let tiny = body.loops.is_empty() && built.code.len() <= 256;
            if tiny {
                hot.beam = if opt.deep_hot { 192 } else { 128 };
                hot.max_moves = if opt.deep_hot { 7 } else { 6 };
                if opt.deep_hot {
                    hot.max_swap = 12;
                    hot.lookahead = 6;
                    hot.slack = 1;
                }
            }
            let start_work = work_done();
            let price = |b: &Structured| (b.gas_at, b.gas, b.code.len());
            for strict in [false, true] {
                if strict && !tiny && work_done() - start_work > hot.again {
                    break;
                }
                if tiny {
                    hot.limit = work_done().saturating_add(8_000_000);
                }
                if let Ok(other) = layout(&Options {
                    strict,
                    pressure: strict && tiny,
                    ..hot
                }) {
                    if price(&other) < price(&built) {
                        built = other;
                    }
                }
            }
        }
        // What it may write: where it and what it calls hash, and its tables.
        let mut writes = vec![(0, 32 * body.scratch()), (start, built.memory_end)];
        if opt.rom_scratch != 0 { writes.push((opt.rom_scratch, opt.rom_scratch + 32)); }
        writes.extend(body.loops.iter().zip(&inside.number).filter(|(lp, _)| lp.count.is_none()).flat_map(|(_, n)| functions.get(n).map(|f| f.writes.clone()).unwrap_or_default()));
        memory = memory.max(built.memory_end);
        notes.extend(built.notes.iter().map(|note| format!("function {number} {note}")));
        functions.insert(number, Function { args, results: if lens.is_empty() { body.outputs.len() } else { 0 }, built, into: lens, writes });
    }
    let mut main = emit_unit(low, places, opt, base, None, &functions, memory)?;
    // Main has no FN number. Its sentinel cannot alias a source u32.
    if opt.objects && opt.hot_frames.contains(&Some(usize::MAX)) {
        let mut hot = Options {
            hot: true, beam: opt.beam.max(4), read_schedule: true,
            limit: work_done().saturating_add(6_000_000), ..*opt
        };
        focus_loops(low, &mut hot.hot_bodies);
        if let Ok(other) = emit_unit(low, places, &hot, base, None, &functions, memory) {
            if (other.gas_at, other.gas, other.code.len()) < (main.gas_at, main.gas, main.code.len()) {
                main = other;
            }
        }
    }
    main.notes.extend(notes);
    // Decide while every FN is still an independent PC-zero unit. Even
    // the last frame of a large project has only local PUSH2 operands.
    let size = main.code.len() + functions.values().map(|f| f.built.code.len()).sum::<usize>();
    let data = main.data.len() + functions.values().map(|f| f.built.data.len()).sum::<usize>();
    main.objects = opt.project && (opt.objects || size > crate::pack::CODE_LIMIT || size + data > 65536);
    if !main.objects && base + size > 65536 { return Err("layout beyond PUSH2".into()); }
    let mut entries: HashMap<usize, usize> = HashMap::new();
    for (&number, function) in &functions {
        let start = main.code.len();
        entries.insert(number, base + start);
        // For a function that writes at an address: the bounds it asks of
        // it, above all it writes and reads at literal offsets, and how
        // many bytes from it on it may write.
        let at = if function.into.is_empty() {
            String::new()
        } else {
            let reach = function.into.iter().map(|&len| len as usize).sum::<usize>() - *function.into.last().expect("a result") as usize + 32;
            format!(" {} {ADDRESS_BELOW} {reach}", function.built.memory_end)
        };
        main.plan.push(format!("FN {number} {} {} {}{at}", base + start, function.args, function.results));
        main.plan.extend(function.built.plan.iter().cloned());
        main.code.extend(&function.built.code);
        for &at in function.built.jumps.iter().filter(|_| !main.objects) {
            let target = ((main.code[start + at] as usize) << 8 | main.code[start + at + 1] as usize) + base + start;
            main.code[start + at] = (target >> 8) as u8;
            main.code[start + at + 1] = target as u8;
        }
        // Retain relocation sites when the finished layout is partitioned.
        main.jumps.extend(function.built.jumps.iter().map(|at| start + at));
        main.calls.extend(function.built.calls.iter().map(|&(at, called)| (start + at, called)));
        main.loops_at.extend(function.built.loops_at.iter().map(|&(at, gas)| (start + at, gas)));
        main.marks.extend(function.built.marks.iter().map(|(at, mark)| (start + at, mark.moved(start))));
        main.refs.extend(function.built.refs.iter().map(|&(at, offset)| (start + at, main.data.len() + offset)));
        main.data.extend(&function.built.data);
    }
    if main.objects { return Ok(main); }
    for &(at, number) in &main.calls {
        let entry = entries[&number];
        main.code[at] = (entry >> 8) as u8;
        main.code[at + 1] = entry as u8;
    }
    Ok(main)
}

/// Whether a turn of a loop calls function `number`: of a loop of `low`
/// or of a body inside it, or `low` itself where it is a loop's body
/// (`turn`).
fn turn_calls(low: &Lowered, places: &Places, number: usize, turn: bool) -> bool {
    low.loops.iter().enumerate().any(|(l, lp)| (turn && lp.count.is_none() && places.number[l] == number) || turn_calls(&lp.body, &places.inner[l], number, lp.count.is_some()))
}

/// The lengths of the parts of a hash that the results of call `l` are, if
/// they are consecutive parts of one, each from its first byte.
fn part_lengths(low: &Lowered, l: u32) -> Option<Vec<u8>> {
    let first = low.ops.iter().position(|op| *op == LOp::LoopOut(l, 0))? as u32;
    let count = low.loops[l as usize].body.outputs.len();
    low.ops.iter().find_map(|op| match *op {
        LOp::HashOf(parts) => {
            let (words, cuts) = (parts.words(), parts.cuts());
            let at = words.iter().position(|&w| w == first)?;
            (at + count <= cuts.len()).then(|| cuts[at..at + count].iter().map(|&(_, len)| len).collect())
        }
        _ => None,
    })
}

/// The kernel itself, or with `function` the body of a function of so many
/// arguments, which starts with them and a return address on the stack and
/// ends by jumping there with its results in their place: on the stack,
/// or, where the lengths of the parts they are in a hash are given, in
/// memory at an address it finds under its arguments.
fn emit_unit(low: &Lowered, places: &Places, opt: &Options, base: usize, function: Option<(usize, &[u8])>, functions: &BTreeMap<usize, Function>, memory: usize) -> Result<Structured, String> {
    let mut best = emit_unit_as(low, places, opt, base, function, functions, memory)?;
    if function.is_some() { return Ok(best); }

    let forks = low.ops.iter().any(|op| matches!(op, LOp::Ite(..)));
    let compact = if opt.array_base != 0 {
        forks && low.ops.iter().any(|op| matches!(op, LOp::HashMem(..)))
    } else {
        low.requires.iter().any(|&(id, ref data)| data.is_empty() && matches!(low.ops[id as usize], LOp::IsZero(_)))
            || low.ops.iter().any(|op| matches!(op, LOp::Ite(c, ..) if matches!(low.ops[*c as usize], LOp::IsZero(_))))
    };
    let countdown = opt.array_base == 0 && !forks && low.loops.iter().any(|lp| lp.count.is_some());
    // Scouting straight turns prices them before emission. Apply their
    // comparison savings only once the loop orders have been chosen.
    let orient = opt.shapes && opt.array_base == 0 && low.loops.iter().filter(|lp| lp.count.is_some()).nth(1).is_some()
        && best.code.windows(2).any(|w| matches!(w, [0x90, 0x10 | 0x12]));
    if !compact && !countdown && !orient { return Ok(best); }

    // Keep the winning loop orders and decrement positions. Trying a
    // different stack prefix must not exhaust later searches' work budget.
    let work = work_done();
    let flag = super::UNTRIED.with(|f| f.get());
    for (enabled, hoist, dual) in [(countdown, true, false), (compact, false, false), (orient, false, true)] {
        if !enabled { continue; }
        let variant = if dual { Variant { orient_turns: true, ..best.variant } }
            else { Variant { compact, hoist, ..best.variant } };
        let trial = emit_with(low, places, opt, base, &[], &best.shapes, function, functions, memory, variant, None);
        super::WORK.with(|w| w.set(work));
        super::UNTRIED.with(|f| f.set(flag));
        let Ok(mut new) = trial else { continue };
        // The price includes one turn. For a fixed layout, discounting a
        // turn must also leave the zero-turn cost no higher.
        let turns = |s: &Structured| s.turns.iter().map(|&n| u64::from(n)).sum::<u64>();
        let safe = if dual { new.gas + turns(&best) <= best.gas + turns(&new) }
            else { new.turns == best.turns };
        if safe && new.improves(&best) {
            // Empty arms and peeled tests often have no witnesses.
            for line in &mut new.plan {
                line.truncate(line.trim_end().len());
            }
            new.notes = best.notes;
            best = new;
        }
    }
    Ok(best)
}

fn emit_unit_as(low: &Lowered, places: &Places, opt: &Options, base: usize, function: Option<(usize, &[u8])>, functions: &BTreeMap<usize, Function>, memory: usize) -> Result<Structured, String> {
    let price = |built: &Structured| if opt.objects { u128::from(built.gas) }
        else { built.gas as u128 * opt.runs as u128 + 200 * built.code.len() as u128 };
    if opt.pressure {
        let mut tests = HashSet::new();
        let together = low.ops.iter().any(|op| matches!(op, LOp::Ite(c, ..) if !tests.insert(*c)));
        return emit_shaped(low, places, opt, base, function, functions, memory, Variant { together, ..Variant::default() });
    }
    let as_written = emit_shaped(low, places, opt, base, function, functions, memory, Variant::default());
    // With a small explicit move budget, avoid enumerating combinations
    // of speculative layouts over a large, deeply nested region graph.
    if !opt.shapes && opt.max_moves < 4 && low.ops.len() > 512 && opt.array_base > 0 {
        return as_written.or_else(|_| emit_shaped(low, places, opt, base, function, functions, memory,
            Variant { together: true, ..Variant::default() }));
    }
    if !low.ops.iter().any(|op| matches!(op, LOp::Ite(..))) {
        // With no branch the order as written is the only one tried, until
        // no copy of the kernel is laid out (`Options::by_need`): then, where
        // it fails, each operation is run where the first that reads it
        // needs it. A value read once, long after the source computes it,
        // does not wait on the stack under what is computed between.
        // A kernel in a straight line is then also laid out with values
        // sent to memory as it goes, and the cheaper of the two kept.
        let straight = low.loops.is_empty() && function.is_none();
        if as_written.is_err() && (needed_order(low).is_some() || straight) {
            if !opt.by_need {
                super::untried();
                return as_written;
            }
            let needed = needed_order(low).and_then(|_| emit_shaped(low, places, opt, base, function, functions, memory, Variant { needed: true, ..Variant::default() }).ok()).map(|mut built| {
                built.notes = vec!["laid out with each operation where it is first needed".into()];
                built
            });
            let sent = if straight && opt.places == 0 { emit_sent(low, places, opt, base, functions, memory) } else { None };
            return match (needed, sent) {
                (Some(needed), Some(sent)) => Ok(if price(&sent) < price(&needed) { sent } else { needed }),
                (needed, sent) => needed.or(sent).ok_or(()).or(as_written),
            };
        }
        return as_written;
    }
    // A kernel that branches is laid out again with what a branch reads
    // computed just before it, with the parts every hash takes stored
    // before the first branch, with each chain of tests of one node as a
    // jump by a table, and with each two and all three of these: the
    // cheapest is kept, by gas on the costlier path over `runs` calls plus
    // 200 a byte (execution alone for objects). A smaller version must not make
    // some way through dearer.
    let none_dearer = |new: &Structured, old: &Structured| new.paths.len() == old.paths.len() && new.paths.iter().zip(&old.paths).all(|(new, old)| new <= old);
    let mut best = as_written;
    let first: Option<(u64, Vec<u32>)> = best.as_ref().ok().map(|built| (built.gas, built.paths.clone()));
    let all = (1..8).map(|bits| Variant { late: bits & 1 != 0, ahead: bits & 2 != 0, ways: bits & 4 != 0, ..Variant::default() });
    for variant in all {
        let Ok(mut built) = emit_shaped(low, places, opt, base, function, functions, memory, variant) else { continue };
        if best.as_ref().map_or(true, |kept| price(&built) < price(kept) && (built.gas < kept.gas || none_dearer(&built, kept))) {
            let said = [
                (variant.late, "each operation just before its first reader"),
                (variant.ahead, "the parts every hash takes stored before the first branch"),
                (variant.ways, "a chain of tests of one node as a jump by a table"),
            ];
            let how = said.iter().filter(|(on, _)| *on).map(|(_, what)| *what).collect::<Vec<_>>().join(", and ");
            // The ways through that this makes dearer than the kernel as written.
            let dearer: Vec<String> = match &first {
                Some((_, paths)) if paths.len() == built.paths.len() => {
                    paths.iter().zip(&built.paths).filter(|(old, new)| new > old).map(|(old, new)| format!("{old} to {new}")).collect()
                }
                _ => Vec::new(),
            };
            let was = first.as_ref().map_or(String::new(), |(gas, _)| format!(", {gas} to {}", built.gas));
            let cost = if dearer.is_empty() { String::new() } else { format!("; dearer some way through: {}", dearer.join(", ")) };
            built.notes = vec![format!("laid out with {how}{was}{cost}")];
            best = Ok(built);
        }
    }
    // Then with the choices of one test as one branch, in the order as
    // written and with the parts stored ahead or not: taken where nothing
    // else was laid out, or where it is cheaper by the same price and no
    // way through, a call that returns or one that fails a requirement,
    // costs more than in what was kept without it.
    let mut one: Option<Structured> = None;
    for ahead in [false, true] {
        let Ok(mut built) = emit_shaped(low, places, opt, base, function, functions, memory, Variant { ahead, together: true, ..Variant::default() }) else { continue };
        let better = match &best {
            Ok(kept) => price(&built) < price(kept) && no_way_dearer(&built, kept),
            Err(_) => true,
        };
        if better && one.as_ref().is_none_or(|one| price(&built) < price(one)) {
            let was = best.as_ref().map_or(String::new(), |kept| format!(", {} to {}", kept.gas, built.gas));
            let with = if ahead { ", and the parts every hash takes stored before the first branch" } else { "" };
            built.notes = vec![format!("laid out with the choices of one test as one branch{with}{was}")];
            one = Some(built);
        }
    }
    match one {
        Some(built) => Ok(built),
        None => best,
    }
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
    /// branch: each side that hashes finds it, and a side that does not
    /// pays for the store.
    ahead: bool,
    /// A chain of tests of one node against numbers is one JUMP to a place
    /// read from a table (`Switch`).
    ways: bool,
    /// The choices of one test in one region are one branch, laid where
    /// the first of them is, and a requirement that is such a choice is
    /// tested inside the side that has something to test (`grouped`,
    /// `Asking`).
    together: bool,
    /// A loop that only one side of a branch reads is laid out before the
    /// branch and not on that side: tried where the side would not take it.
    outside: bool,
    /// Two tests whose taken sides are one value each lead to one block
    /// that computes it (`shared_pairs`); and whether that is settled,
    /// or `emit_laid` is still to try both.
    shared: bool,
    settled: bool,
    // Finish the turn and zero its counter when no single exit arm suffices.
    late_stop: bool,
}

/// A chain of tests of one node against numbers below 32, `ite (eq n c0)
/// x0 (ite (eq n c1) x1 ...)`: laid out as one JUMP to a place read from
/// a table of bytes by the node, each side a block of its own after it
/// (`Emitter::switch`).
#[derive(Clone)]
struct Switch {
    sel: u32,
    /// Each test, from the outermost: its branch, the number the node is
    /// compared with, and the side taken where they are equal.
    links: Vec<(usize, usize, usize)>,
    /// The side taken where the node is none of those.
    default: usize,
    /// The name the table has as a value on the stack, where it is pushed
    /// before the node is computed.
    table: u32,
    /// What the sides not taken compute beside the next test, each with
    /// the number of its test in the chain: no place lies between two
    /// tests, so every side past that test computes it for itself.
    before: Vec<(usize, usize)>,
}

/// The number a node is at most, where it is an AND with a number below
/// 32: the lower check then asks a place of the jump for each value up to
/// that number alone (`waysOf`, in `Check.lean`).
fn mask_of(low: &Lowered, sel: u32) -> Option<usize> {
    let number = |x: u32| match low.ops[x as usize] {
        LOp::Num(v) if v < U256::from(32) => Some(v.to::<usize>()),
        _ => None,
    };
    match low.ops[sel as usize] {
        LOp::And(a, b) => number(b).or(number(a)),
        _ => None,
    }
}

/// The chains of `low` that may be laid out so, by the branch each starts
/// with; the branches inside them; and their tests, which then no
/// instruction computes. A test is an `Eq` of the node and a number, read
/// by its branch alone, and the side not taken holds the next test, its
/// branch and nothing else but operations that only compute.
fn find_switches(low: &Lowered, region: &[usize], arms: &HashMap<usize, (usize, usize)>, uses: &[u32]) -> (HashMap<usize, Switch>, HashSet<usize>, Vec<usize>) {
    let n = low.ops.len();
    let number = |x: u32| match low.ops[x as usize] {
        LOp::Num(v) if v < U256::from(32) => Some(v.to::<usize>()),
        _ => None,
    };
    let test = |c: u32| match low.ops[c as usize] {
        LOp::Eq(a, b) if uses[c as usize] == 1 => number(b).map(|k| (a, k)).or(number(a).map(|k| (b, k))),
        _ => None,
    };
    let (mut switches, mut inside, mut tests) = (HashMap::new(), HashSet::new(), Vec::new());
    let computes = |op: &LOp| !matches!(op, LOp::Ite(..) | LOp::LoopOut(..) | LOp::Hash(..) | LOp::HashOf(_) | LOp::HashAt(_) | LOp::HashPair(..) | LOp::Sel(..) | LOp::Data(_) | LOp::Pick(..) | LOp::Turns);
    // From the outermost: a branch has a higher number than those inside it.
    for id in (0..n).rev() {
        let LOp::Ite(c, _, y) = low.ops[id] else { continue };
        if inside.contains(&id) || !arms.contains_key(&id) {
            continue;
        }
        let Some((sel, first)) = test(c) else { continue };
        // A node known to be at most a number is tested against less: the
        // number itself is the side of no test's, as the checker reads it.
        let within = |k: usize| mask_of(low, sel).is_none_or(|mask| k < mask);
        if !within(first) {
            continue;
        }
        let (mut links, mut conds, mut cur, mut next) = (vec![(id, first, arms[&id].0)], vec![c as usize], id, y);
        let mut before = Vec::new();
        loop {
            let other = arms[&cur].1;
            let LOp::Ite(c2, _, y2) = low.ops[next as usize] else { break };
            if region[next as usize] != other || !arms.contains_key(&(next as usize)) {
                break;
            }
            let Some((sel2, k)) = test(c2) else { break };
            let beside: Vec<usize> = (0..n).filter(|&i| region[i] == other && i != next as usize && i != c2 as usize).collect();
            let alone = beside.iter().all(|&i| computes(&low.ops[i]));
            if sel2 != sel || !alone || !within(k) || links.iter().any(|link| link.1 == k) {
                break;
            }
            before.extend(beside.into_iter().map(|i| (i, links.len() - 1)));
            links.push((next as usize, k, arms[&(next as usize)].0));
            conds.push(c2 as usize);
            (cur, next) = (next as usize, y2);
        }
        if links.len() < 2 {
            continue;
        }
        inside.extend(links[1..].iter().map(|link| link.0));
        tests.extend(conds);
        switches.insert(id, Switch { sel, links, default: arms[&cur].1, table: 0, before });
    }
    (switches, inside, tests)
}

/// The order of `low`'s operations with each that only computes moved to
/// just before the first that reads it. A reader inside a side of a branch
/// counts as the branch. None where that is the order as written, or where
/// the kernel has what is laid out by the place of an operation: a
/// requirement, a loop, a hash a bit places.
fn late_order(low: &Lowered, region: &[usize], arms: &HashMap<usize, (usize, usize)>) -> Option<Vec<usize>> {
    let n = low.ops.len();
    if !low.requires.is_empty() || low.loops.iter().any(|l| l.count.is_some()) || low.ops.iter().any(|op| matches!(op, LOp::HashAt(_) | LOp::HashPair(..) | LOp::Sel(..)) || on_array(op)) {
        return None;
    }
    // The branch each side belongs to.
    let owner: HashMap<usize, usize> = arms.iter().flat_map(|(&ite, &(taken, other))| [(taken, ite), (other, ite)]).collect();
    // Where a reader stands for an operation of region `home`: itself, or
    // the branch of `home` it lies inside; the end, if it is the branch a
    // side's value goes to.
    let seen_from = |reader: usize, home: usize| -> usize {
        let mut at = reader;
        while region[at] != home {
            match owner.get(&region[at]) {
                Some(&ite) => at = ite,
                None => return usize::MAX,
            }
        }
        at
    };
    let mut readers: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (id, op) in low.ops.iter().enumerate() {
        match *op {
            LOp::Ite(c, x, y) => {
                readers[c as usize].push(id);
                // A side's value is read where the side ends.
                for (value, side) in [(x, arms.get(&id).map(|a| a.0)), (y, arms.get(&id).map(|a| a.1))] {
                    readers[value as usize].push(if Some(region[value as usize]) == side { usize::MAX } else { id });
                }
            }
            LOp::LoopOut(l, _) => low.loops[l as usize].init.iter().for_each(|&x| readers[x as usize].push(id)),
            _ => op.reads(low.word[id]).into_iter().for_each(|(x, _)| readers[x as usize].push(id)),
        }
    }
    low.outputs.iter().for_each(|&o| readers[o as usize].push(usize::MAX));
    let moves = |op: &LOp| {
        !matches!(
            op,
            LOp::Ite(..) | LOp::LoopOut(..) | LOp::Hash(..) | LOp::HashOf(_) | LOp::HashAt(_) | LOp::HashPair(..) | LOp::Sel(..) | LOp::Data(_)
                | LOp::Input(_) | LOp::Const(_) | LOp::Var(_) | LOp::Word(_) | LOp::Num(_) | LOp::Pick(..) | LOp::Turns
        )
    };
    let mut anchor: Vec<usize> = (0..n).collect();
    for id in (0..n).rev() {
        if !moves(&low.ops[id]) || readers[id].is_empty() {
            continue;
        }
        anchor[id] = readers[id]
            .iter()
            .map(|&reader| if reader == usize::MAX { usize::MAX } else { anchor[seen_from(reader, region[id])] })
            .min()
            .expect("it has a reader");
    }
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|&id| (anchor[id], id));
    (order != (0..n).collect::<Vec<_>>()).then_some(order)
}

/// The order of `low`'s operations with each run where the first that reads
/// it needs it, from the words returned back: of the operands of one
/// operation, the one at the end of the longest chain first, so that the
/// fewest values wait on the stack for the others. The results of a call
/// are made together, where the first of them is needed. `late_order`
/// moves an operation to before the branch or the call that reads it, and
/// in a kernel with neither moves nothing. None where this is the order
/// as written, or where the kernel has what is laid out by the place of
/// an operation: a branch, a requirement, a loop, a hash.
fn needed_order(low: &Lowered) -> Option<Vec<usize>> {
    let n = low.ops.len();
    let placed_by_order = |op: &LOp| {
        matches!(op, LOp::Ite(..) | LOp::Hash(..) | LOp::HashOf(_) | LOp::HashAt(_) | LOp::HashPair(..) | LOp::Sel(..) | LOp::Data(_) | LOp::Pick(..) | LOp::Turns) || on_array(op)
    };
    if !low.requires.is_empty() || low.loops.iter().any(|l| l.count.is_some()) || low.ops.iter().any(placed_by_order) {
        return None;
    }
    let reads = |id: usize| -> Vec<usize> {
        match low.ops[id] {
            LOp::LoopOut(l, _) => low.loops[l as usize].init.iter().map(|&x| x as usize).collect(),
            op => op.reads(low.word[id]).into_iter().map(|(x, _)| x as usize).collect(),
        }
    };
    let mut height = vec![0usize; n];
    for id in 0..n {
        height[id] = reads(id).iter().map(|&x| height[x] + 1).max().unwrap_or(0);
    }
    // What is read from the call or pushed is made where it is first read
    // whatever its place (`Builder::load`): it keeps the place it has.
    let leaf = |op: &LOp| matches!(op, LOp::Input(_) | LOp::Const(_) | LOp::Var(_) | LOp::Word(_) | LOp::Num(_));
    let mut placed: Vec<bool> = low.ops.iter().map(leaf).collect();
    let mut order: Vec<usize> = (0..n).filter(|&id| placed[id]).collect();
    let mut todo: Vec<(usize, bool)> = low.outputs.iter().rev().map(|&o| (o as usize, false)).collect();
    while let Some((id, ready)) = todo.pop() {
        if placed[id] {
            continue;
        }
        if ready {
            let together: Vec<usize> = match low.ops[id] {
                LOp::LoopOut(l, _) => (0..n).filter(|&i| matches!(low.ops[i], LOp::LoopOut(of, _) if of == l)).collect(),
                _ => vec![id],
            };
            together.iter().for_each(|&i| placed[i] = true);
            order.extend(together);
            continue;
        }
        todo.push((id, true));
        // The last pushed is the first made: the tallest, and of two as
        // tall the one written first.
        let mut operands = reads(id);
        operands.reverse();
        operands.sort_by_key(|&x| height[x]);
        todo.extend(operands.into_iter().filter(|&x| !placed[x]).map(|x| (x, false)));
    }
    // What no word returned reads, after everything.
    order.extend((0..n).filter(|&id| !placed[id]));
    (order != (0..n).collect::<Vec<_>>()).then_some(order)
}

/// The parts of the hashes of `low` that are stored before its first
/// branch: the same word at the same place in hashes on more than one side
/// of its branches, a word that is there from the start, and bytes no
/// other part's store runs over. Each with the offset its word is stored at.
fn parts_ahead(low: &Lowered, region: &[usize], skip: &[usize], cascade: bool) -> Vec<(u32, usize)> {
    let mut found: BTreeMap<(usize, u32, (u8, u8)), HashSet<usize>> = BTreeMap::new();
    for (id, op) in low.ops.iter().enumerate() {
        let LOp::HashOf(parts) = *op else { continue };
        if skip.contains(&id) {
            continue;
        }
        let (words, cuts) = (parts.words(), parts.cuts());
        let (_, at) = window(&cuts);
        for i in (0..cuts.len()).filter(|&i| cuts[i].1 > 0) {
            found.entry((at[i], words[i], cuts[i])).or_default().insert(region[id]);
        }
    }
    // (the bytes a part's store runs over, the bytes it is to hold)
    let span = |&(at, _, (from, len)): &(usize, u32, (u8, u8))| match (from, len) {
        (31, 1) => (at, at + 1, at, at + 1),
        _ => (at - from as usize, at - from as usize + 32, at, at + len as usize),
    };
    let meet = |a: (usize, usize), b: (usize, usize)| a.0 < b.1 && b.0 < a.1;
    let leaf = |w: u32| matches!(low.ops[w as usize], LOp::Const(_) | LOp::Num(_) | LOp::Input(_) | LOp::Word(_) | LOp::Var(_));
    let mut kept: Vec<(usize, u32, (u8, u8))> = Vec::new();
    for (key, sides) in &found {
        if sides.len() < 2 || !leaf(key.1) || key.2 == (31, 1) {
            continue;
        }
        let holds = (span(key).2, span(key).3);
        // An earlier prologue store may overrun its own slice. The
        // present store restores the following bytes before any read.
        let run_over = found.keys().any(|other| other != key
            && (!cascade || !kept.contains(other))
            && meet((span(other).0, span(other).1), holds));
        let with_kept = kept.iter().any(|other|
            meet((span(key).0, span(key).1), (span(other).2, span(other).3)));
        if !run_over && !with_kept {
            kept.push(*key);
        }
    }
    kept.iter().map(|key| (key.1, span(key).0)).collect()
}

/// Replace the SSA edge with an indivisible PUSH/ADD. Even a pressure
/// schedule cannot separate the PUSH from its consumer, pool it or spill it.
/// Keep the original definition for mixed uses (e.g. a calldata copy).
fn immediate_offsets(low: &Lowered, places: &Places, opt: &Options, ops: &mut [Vec<Op>]) -> HashMap<u32, u32> {
    let mut literals = HashMap::new();
    for (&id, &offset) in &places.offsets {
        if !offset { continue; }
        let LOp::ShlBy(shift, index) = low.ops[id as usize] else { continue };
        let (LOp::Num(five), LOp::Num(k)) = (low.ops[shift as usize], low.ops[index as usize]) else { continue };
        if five != U256::from(5) || k > U256::from(u32::MAX) { continue; }
        let [op] = ops[id as usize].as_slice() else { continue };
        if op.result == Some(id) && op.wit == Some(id) && op.values().next().is_none() {
            literals.insert(id, k << 5);
        }
    }
    if literals.is_empty() { return HashMap::new(); }
    let mut keep = HashSet::new();
    keep.extend(low.outputs.iter().copied());
    keep.extend(low.stop_at);
    keep.extend(low.requires.iter().map(|r| r.0));
    for lp in &low.loops {
        keep.extend(lp.init.iter().copied());
        keep.extend(lp.count);
    }
    let mut witnesses = HashMap::new();
    // Fuse the literal with the memory instruction. Only the store's
    // value remains an input. The array rename still orders later uses.
    let mut direct = HashMap::new();
    if opt.static_entries {
        for (&addr, &d) in &places.entries {
            let LOp::WAdd(_, off) = low.ops[addr as usize] else { continue };
            let Some(address) = opt.array_base.checked_add(d) else { continue };
            if literals.contains_key(&off) {
                direct.insert(addr, (off, address));
            }
        }
    }
    for (i, group) in ops.iter_mut().enumerate() {
        // Branches read the test and arms directly, outside the scheduler.
        if let LOp::Ite(c, x, y) = low.ops[i] { keep.extend([c, x, y]); }
        for op in group {
            if let LOp::MLoad(addr) | LOp::MStore(addr, ..) = low.ops[i] {
                if let Some(&(off, address)) = direct.get(&addr) {
                    if matches!(op.tail.as_slice(), [0x51 | 0x52]) && op.req.last() == Some(&addr) && op.wit == Some(i as u32) {
                        op.req.pop();
                        let opcode = op.tail[0];
                        op.tail = push_bytes(U256::from(address));
                        op.tail.push(opcode);
                        op.gas += 3;
                        witnesses.insert(i as u32, off);
                    }
                }
            }
            if let LOp::WAdd(base, off) = low.ops[i] {
                if let Some(&bytes) = literals.get(&off) {
                    if op.tail == [0x01] && op.req == [base, off] && op.wit == Some(i as u32) {
                        op.req.pop();
                        op.commutes = false;
                        op.tail = push_bytes(bytes);
                        op.tail.push(0x01);
                        op.gas += if bytes.is_zero() { 2 } else { 3 };
                        witnesses.insert(i as u32, off);
                    }
                }
            }
            keep.extend(op.values());
        }
    }
    for addr in direct.keys() {
        if !keep.contains(addr) {
            ops[*addr as usize].clear();
            witnesses.remove(addr);
        }
    }
    for &off in witnesses.values() {
        if !keep.contains(&off) { ops[off as usize].clear(); }
    }
    witnesses
}

/// Reuse a scaled induction variable for constant displacements. Stay
/// within one region or use a definition before the first branch, so
/// the shift dominates the add. Keep the index witness for nextOff.
fn reduce_offsets(low: &Lowered, places: &Places, order: &[usize], region: &[usize], ops: &mut [Vec<Op>]) {
    let mut scaled = HashMap::new();
    let mut before = HashMap::new();
    let mut entry = true;
    for &id in order {
        entry &= region[id] == 0 && !matches!(low.ops[id], LOp::Ite(..) | LOp::LoopOut(..));
        let Some(&offset) = places.offsets.get(&(id as u32)) else { continue };
        let LOp::ShlBy(_, index) = low.ops[id] else { continue };
        if let LOp::Num(k) = low.ops[index as usize] {
            let [op] = ops[id].as_mut_slice() else { continue };
            if k > U256::ZERO && k <= U256::from(u32::MAX) && op.req == [IMM, IMM | 1] && op.wit.is_some() {
                op.req.clear();
                op.imms.clear();
                op.places.clear();
                op.tail = push_bytes(k << 5);
            }
            continue;
        }
        if !offset { continue; }
        scaled.insert((region[id], index), id as u32);
        if entry { before.insert(index, id as u32); }
        let LOp::WAdd(i, k) = low.ops[index as usize] else { continue };
        let LOp::Num(d) = low.ops[k as usize] else { continue };
        let Some(&prev) = scaled.get(&(region[id], i)).or_else(|| before.get(&i)) else { continue };
        if d > U256::from(u32::MAX) { continue; }
        let [op] = ops[id].as_mut_slice() else { continue };
        if op.tail != [0x1b] || op.req != [index, IMM] || op.wit.is_none() { continue; }
        op.req[0] = prev;
        op.imms[0] = d << 5;
        op.places = vec![None];
        op.tail[0] = 0x01;
        // If the unscaled increment served only this address, it
        // needn't run at all. Leave any load bundled with it alone.
        if matches!(ops[index as usize].as_slice(), [add] if add.tail == [0x01] && add.result == Some(index))
            && !low.outputs.contains(&index) && low.stop_at != Some(index)
            && !low.requires.iter().any(|&(v, _)| v == index)
            && !low.loops.iter().any(|lp| lp.init.contains(&index) || lp.count == Some(index))
            && !low.ops.iter().enumerate().any(|(j, op)| j != id && op.reads(false).iter().any(|&(v, _)| v == index)) {
            ops[index as usize].clear();
        }
    }
}

/// Stage the common leading slices of the first hashes of sibling
/// cases. Only literal and frame inputs dominate every branch. Other
/// writes (including overlapping tails) are tracked by Builder::held.
fn switch_prefix(b: &mut Builder, switch: &Switch, order: &[usize], region: &[usize], ops: &mut Vec<Op>) {
    let mut rows = Vec::new();
    for side in switch.links.iter().map(|l| l.2).chain([switch.default]) {
        if let Some(&id) = order.iter().find(|&&id| region[id] == side && b.writes(id)) {
            let LOp::HashOf(parts) = b.low.ops[id] else { return };
            rows.push(parts);
        }
    }
    if rows.len() < 2 { return; }
    let (words, cuts) = (rows[0].words(), rows[0].cuts());
    let (start, at) = window(&cuts);
    if start != 0 || rows.iter().any(|row| row.cuts() != cuts) { return; }
    let here = region[switch.links[0].0];
    let mut held = b.held.remove(&here).unwrap_or_default();
    for (i, &(from, len)) in cuts.iter().enumerate() {
        let word = words[i];
        if from != 0 || len == 0 || !matches!(b.low.ops[word as usize], LOp::Num(_) | LOp::Var(_))
            || rows.iter().any(|row| row.words()[i] != word) { break; }
        let to = at[i];
        held.resize(held.len().max(to + 32), None);
        if (0..len).all(|j| held[to + j as usize] == Some((word, j))) { continue; }
        b.emit(ops, &[word], false, false, None, 0x52, 3, Some(U256::from(to)));
        for j in 0..32 { held[to + j] = Some((word, j as u8)); }
    }
    b.held.insert(here, held);
}

/// The stack operations of each operation of `region`, in the order they
/// run, its branches' sides first. A side starts with what the bytes hashes
/// take held before the branch, and after it they hold what neither side
/// changed.
#[allow(clippy::too_many_arguments)]
fn build_ops(switches: &HashMap<usize, Switch>, b: &mut Builder, low: &Lowered, order: &[usize], region: &[usize], arms: &HashMap<usize, (usize, usize)>, which: usize, ops: &mut Vec<Vec<Op>>) {
    for &id in order.iter().filter(|&&id| region[id] == which) {
        let mut made = Vec::new();
        if let Some(sw) = switches.get(&id) { switch_prefix(b, sw, order, region, &mut made); }
        if let Some(&(taken, other)) = arms.get(&id) {
            let before = b.held.get(&which).cloned();
            for side in [other, taken] {
                match &before {
                    Some(held) => b.held.insert(side, held.clone()),
                    None => b.held.remove(&side),
                };
                build_ops(switches, b, low, order, region, arms, side, ops);
            }
            if let Some(before) = before {
                let same = |side: usize, k: usize| b.held.get(&side).and_then(|held| held.get(k)) == Some(&before[k]);
                let kept: Vec<Option<(u32, u8)>> = (0..before.len()).map(|k| before[k].filter(|_| same(other, k) && same(taken, k))).collect();
                b.held.insert(which, kept);
            }
        }
        // A branch's test that is a word of the call as it is, read by
        // nothing before, is loaded for the branch (`fork`).
        if let LOp::Ite(c, ..) = low.ops[id] {
            b.load(c, &mut made);
        }
        b.node(id, &mut made);
        ops[id] = made;
    }
}

/// A register-only exchange does not touch memory. When a hash immediately
/// follows it, the stores independent of both results can run before the
/// branch. Move the initial stores only, retaining their overlap order.
fn before_exchange(low: &Lowered, order: &[usize], groups: &[Vec<usize>], arms: &HashMap<usize, (usize, usize)>, region: &[usize], ops: &mut [Vec<Op>]) {
    for group in groups {
        let &[left, right] = group.as_slice() else { continue };
        let (LOp::Ite(c, a, b), LOp::Ite(d, x, y)) = (low.ops[left], low.ops[right]) else { continue };
        if (c, a, b) != (d, y, x) || a == b { continue; }
        let (t, f) = arms[&left];
        if region.contains(&t) || region.contains(&f) { continue; }
        let Some(window) = order.windows(3).find(|w| w[..2] == [left, right]) else { continue };
        let hash = window[2];
        if region[hash] != region[left] || !matches!(low.ops[hash], LOp::HashOf(_)) { continue; }
        let early = ops[hash].iter().take_while(|op| {
            op.tail == [0x52] && op.values().all(|v| v as usize != left && v as usize != right)
        }).count();
        let stores: Vec<_> = ops[hash].drain(..early).collect();
        ops[left].extend(stores);
    }
}

/// Each store of a hash is run as soon as the last value it reads is
/// made, before the operation of `mine` that follows, and not at the hash:
/// the word does not lie on the stack till then. `mine` is the operations
/// of one stretch that runs in order, a region of the kernel or a loop's
/// body. A store goes no further back than the last operation before its
/// hash that writes or reads such memory (`Builder::writes`) or that
/// `stays` names, a branch or a requirement, so it is run on the same ways
/// through the code as before and memory holds at each hash what it held;
/// and the stores of one hash keep their order, one that runs over what
/// another is to hold coming first as `hash_of` put it. The checker has
/// no rule for this: its memory is the writes made, in the order they
/// are made.
fn stores_early(cascade: bool, b: &Builder, mine: &[usize], stays: &dyn Fn(usize) -> bool, ops: &mut [Vec<Op>]) {
    for (at, &hash) in mine.iter().enumerate() {
        let Some(&(first, count)) = b.stores.get(&hash) else { continue };
        // A hash with memory of its own: only what may write there holds
        // a store back, and a loop laid out here does not.
        let own = b.apart(hash);
        let holds = |k: usize| match own {
            Some(span) => b.writes_in(mine[k], span),
            None => b.writes(mine[k]),
        };
        // Only a dedicated stream in a call-free frame may span a branch.
        let stream = cascade && own.is_some() && b.low.loops.is_empty();
        let floor = (0..at).rev().find(|&k| (stays(mine[k]) && !stream) || holds(k)).map_or(0, |k| k + 1);
        let made = |v: u32| mine[..at].iter().position(|&id| id == v as usize).map_or(0, |k| k + 1);
        let (mut place, mut go, mut stay) = (floor, Vec::new(), Vec::new());
        for op in ops[hash].drain(first..first + count).collect::<Vec<Op>>() {
            place = op.values().map(made).fold(place, usize::max);
            if stream {
                while place < at && matches!(b.low.ops[mine[place]], LOp::Ite(..)) { place += 1; }
            }
            if place < at && stay.is_empty() {
                go.push((place, op));
            } else {
                stay.push(op);
            }
        }
        ops[hash].splice(first..first, stay);
        // At the head of the operation each goes before, in their order;
        // but the end of a loop laid out here is stored at the loop's
        // end, and not after the loop that may follow.
        let ended = |k: usize| own.is_some() && k > 0 && matches!(b.low.ops[mine[k - 1]], LOp::LoopOut(l, _) if b.low.loops[l as usize].count.is_some());
        let (after, before): (Vec<(usize, Op)>, Vec<(usize, Op)>) = go.into_iter().partition(|&(k, _)| ended(k));
        for (k, op) in after {
            ops[mine[k - 1]].push(op);
        }
        for (k, op) in before.into_iter().rev() {
            ops[mine[k]].insert(0, op);
        }
    }
}

/// The region of each operation, and the two sides of each branch by its
/// first choice: (taken where nonzero, the other). A side is what the
/// outputs reach only through that edge of the branch's choices, and an
/// operation in several sides belongs to the smallest, the innermost.
fn sides(low: &Lowered, all: &[bool], groups: &[Vec<usize>], pairs: &[(usize, usize)]) -> (Vec<usize>, HashMap<usize, (usize, usize)>) {
    let n = low.ops.len();
    let mut region = vec![0usize; n];
    let mut size = vec![usize::MAX; n];
    let mut arms = HashMap::new();
    let mut regions = 1;
    for group in groups {
        for taken in [true, false] {
            let skip: Vec<(usize, bool)> = group.iter().map(|&id| (id, taken)).collect();
            let without = reach(low, &skip);
            let arm: Vec<usize> = (0..n).filter(|&i| all[i] && !without[i]).collect();
            for &i in &arm {
                if arm.len() < size[i] {
                    size[i] = arm.len();
                    region[i] = regions;
                }
            }
            regions += 1;
        }
        arms.insert(group[0], (regions - 2, regions - 1));
    }
    // What only the taken sides of two tests reach, through either, is
    // the taken side of the first: the block both lead to.
    for &(first, second) in pairs {
        let skip: Vec<(usize, bool)> = groups[first].iter().chain(&groups[second]).map(|&id| (id, true)).collect();
        let without = reach(low, &skip);
        let block: Vec<usize> = (0..n).filter(|&i| all[i] && !without[i]).collect();
        for &i in &block {
            if block.len() < size[i] {
                size[i] = block.len();
                region[i] = arms[&groups[first][0]].0;
            }
        }
    }
    (region, arms)
}

/// The branches, two and two by their places in `groups`, whose taken
/// sides are one block: each choice of the first has on its other side
/// a choice of the second, read by nothing else, and the two have the
/// same value on the side taken. A test taken a side at a time comes
/// so: `Ite(a, s, Ite(b, s, r))`. The block that computes `s` is then
/// laid out once, in the first's taken side, and the second's taken
/// side goes on into it (`Emitter::fork`). No branch is in two pairs.
fn shared_pairs(low: &Lowered, all: &[bool], groups: &[Vec<usize>]) -> Vec<(usize, usize)> {
    let n = low.ops.len();
    let mut uses = vec![0usize; n];
    for id in (0..n).filter(|&id| all[id]) {
        match low.ops[id] {
            LOp::Ite(c, x, y) => [c, x, y].iter().for_each(|&v| uses[v as usize] += 1),
            LOp::LoopOut(l, _) => low.loops[l as usize].init.iter().chain(&low.loops[l as usize].count).for_each(|&v| uses[v as usize] += 1),
            op => op.reads(false).iter().for_each(|&(v, _)| uses[v as usize] += 1),
        }
    }
    for &v in low.outputs.iter().chain(low.requires.iter().map(|(node, _)| node)).chain(&low.stop_at) {
        uses[v as usize] += 1;
    }
    let sides = |id: usize| match low.ops[id] {
        LOp::Ite(_, x, y) => (x, y as usize),
        _ => unreachable!("a choice"),
    };
    let (mut pairs, mut paired) = (Vec::new(), HashSet::new());
    for first in 0..groups.len() {
        for second in 0..groups.len() {
            if first == second || paired.contains(&first) || paired.contains(&second) || groups[first].len() != groups[second].len() {
                continue;
            }
            let mut met = HashSet::new();
            let fits = groups[first].iter().all(|&id| {
                let (value, rest) = sides(id);
                groups[second].contains(&rest) && sides(rest).0 == value && uses[rest] == 1 && met.insert(rest)
            });
            if fits {
                pairs.push((first, second));
                paired.extend([first, second]);
            }
        }
    }
    pairs
}

/// The regions once each call is where it can be made. A call is one
/// operation that leaves every result, made where the first of them is.
/// Where another result lies on a side that place is not on the way to,
/// as with a value and a condition one test chooses, no side can make the
/// call: it is made in the innermost region that holds every result,
/// whichever side is then taken, and what it reads with it. A loop is
/// outside every side.
fn settled(low: &Lowered, all: &[bool], mut region: Vec<usize>, arms: &HashMap<usize, (usize, usize)>, outside: bool, sink: bool) -> Vec<usize> {
    let n = low.ops.len();
    let owner: HashMap<usize, usize> = arms.iter().flat_map(|(&ite, &(taken, other))| [(taken, ite), (other, ite)]).collect();
    let up = |from: usize, region: &[usize]| -> Vec<usize> {
        let mut chain = vec![from];
        while let Some(&ite) = owner.get(chain.last().expect("it starts with one")) {
            chain.push(region[ite]);
        }
        chain
    };
    let within = |a: usize, b: usize, region: &[usize]| -> usize {
        let above = up(b, region);
        up(a, region).into_iter().find(|r| above.contains(r)).expect("region 0 holds every other")
    };
    let mut moved = false;
    // What reads or writes an array's memory runs where the source has
    // it, on every way: a side would run it later, past a store. But an
    // entry read or written with no test of its index is an entry only
    // where its side is taken, and stays on it, where that moves it past
    // nothing else on memory: all between it and the branch of each side
    // it is in is on that side too. A read held to tests passes other
    // reads: the two leave memory as it was, in either order.
    let plain = |at: u32| !matches!(low.ops[at as usize], LOp::WMul(..));
    let free = |id: usize| matches!(low.ops[id], LOp::MLoad(at) | LOp::MStore(at, ..) if plain(at));
    let effect = |id: usize| all[id] && (on_array(&low.ops[id]) || matches!(low.ops[id], LOp::LoopOut(..)));
    // HashMem consumes a region without writing scratch. Leave it on its
    // exclusive side only across other reads. Calls and loop projections
    // are barriers even if their result is dead.
    let hash = |id: usize| sink && matches!(low.ops[id], LOp::HashMem(..));
    let mut stays: Vec<bool> = (0..n).map(|id| all[id] && (free(id) || hash(id)) && region[id] != 0).collect();
    loop {
        let now: Vec<usize> = (0..n).map(|id| if on_array(&low.ops[id]) && !stays[id] { 0 } else { region[id] }).collect();
        let passes = |id: usize| {
            up(now[id], &now).into_iter().filter(|&side| side != 0).any(|side| {
                let branch = owner[&side];
                if hash(id) {
                    return (id + 1..branch).any(|y| {
                        let op = &low.ops[y];
                        matches!(op, LOp::LoopOut(..) | LOp::Hash(..) | LOp::HashOf(_) | LOp::HashAt(_) | LOp::HashPair(..))
                            || on_array(op) && !matches!(op, LOp::MLoad(_) | LOp::HashMem(..))
                    });
                }
                let reads = matches!(low.ops[id], LOp::MLoad(_)) && low.held.contains_key(&(id as u32));
                (id + 1..branch).any(|y| effect(y) && !(reads && matches!(low.ops[y], LOp::MLoad(_))) && !up(now[y], &now).contains(&side))
            })
        };
        let Some(id) = (0..n).find(|&id| stays[id] && passes(id)) else { break };
        stays[id] = false;
    }
    for id in (0..n).filter(|&id| all[id] && on_array(&low.ops[id]) && !stays[id]) {
        moved |= std::mem::replace(&mut region[id], 0) != 0;
    }
    for l in (0..low.loops.len() as u32).filter(|&l| !outside || low.loops[l as usize].count.is_none()) {
        let results: Vec<usize> = (0..n).filter(|&i| all[i] && matches!(low.ops[i], LOp::LoopOut(of, _) if of == l)).collect();
        let Some(made) = (0..n).find(|&i| matches!(low.ops[i], LOp::LoopOut(of, _) if of == l)) else { continue };
        if results.iter().all(|&i| up(region[i], &region).contains(&region[made])) {
            continue;
        }
        let home = results.iter().fold(region[made], |home, &i| within(home, region[i], &region));
        region[made] = home;
        results.iter().for_each(|&i| region[i] = home);
        moved = true;
    }
    // With `outside` a loop is laid out in no side: one that only a side
    // reads runs before the branch, whichever side is then taken, with
    // what it starts from. Else it is where a call would be.
    for id in (0..n).filter(|&id| outside && all[id]) {
        if matches!(low.ops[id], LOp::LoopOut(l, _) if low.loops[l as usize].count.is_some()) && region[id] != 0 {
            region[id] = 0;
            moved = true;
        }
    }
    while moved {
        moved = false;
        for id in (0..n).rev().filter(|&id| all[id]) {
            let reads: Vec<u32> = match low.ops[id] {
                LOp::Ite(c, ..) => vec![c],
                LOp::LoopOut(l, _) => low.loops[l as usize].init.iter().copied().chain(low.loops[l as usize].count).collect(),
                op => op.reads(low.word[id]).into_iter().map(|(x, _)| x).collect(),
            };
            for x in reads {
                let home = within(region[x as usize], region[id], &region);
                if home != region[x as usize] {
                    region[x as usize] = home;
                    moved = true;
                }
            }
        }
    }
    region
}

/// The choices of one test in one region as one branch, laid where the
/// first of them is: a choice joins the first group of its test and region
/// whose leader comes after everything its sides read of that region. The
/// regions are those the groups so far give, with each call where it is
/// made (`settled`: a side that is a call's result made outside reads it
/// there), so this is done again till the groups stay; none where they do
/// not, or do not end in one region each.
///
/// A group that only requirements read (`asked_only`) waits for a choice
/// that cannot join it: the later one leads, and the branch is laid where
/// it is. This also joins an adjacent requirement with the values of
/// the same test when neither arm has a path-dependent access.
fn grouped(low: &Lowered, all: &[bool], alone: Vec<Vec<usize>>, outside: bool) -> Option<Vec<Vec<usize>>> {
    let n = low.ops.len();
    // A choice nothing reads but requirements: itself required, or the
    // side of such a choice.
    let mut asked_only = vec![false; n];
    if !low.requires.is_empty() {
        // From the requirements down: a side is read by the choice above.
        let mut todo: Vec<usize> = low.requires.iter().map(|&(node, _)| node as usize).collect();
        while let Some(id) = todo.pop() {
            let LOp::Ite(_, x, y) = low.ops[id] else { continue };
            let readers = (0..n).filter(|&by| all[by] && by != id).filter(|&by| match low.ops[by] {
                LOp::Ite(c, x, y) => c as usize == id || (!asked_only[by] && (x as usize == id || y as usize == id)),
                LOp::LoopOut(l, _) => low.loops[l as usize].init.iter().chain(&low.loops[l as usize].count).any(|&v| v as usize == id),
                op => op.reads(low.word[by]).iter().any(|(v, _)| *v as usize == id),
            }).count();
            if readers == 0 && !asked_only[id] && !low.outputs.contains(&(id as u32)) && low.stop_at != Some(id as u32) {
                asked_only[id] = true;
                todo.extend([x as usize, y as usize]);
            }
        }
    }
    let mut groups = alone;
    for _ in 0..8 {
        let (region, arms) = sides(low, all, &groups, &[]);
        let region = settled(low, all, region, &arms, outside, false);
        let owner: HashMap<usize, usize> = arms.iter().flat_map(|(&ite, &(taken, other))| [(taken, ite), (other, ite)]).collect();
        let mut next: Vec<Vec<usize>> = Vec::new();
        let mut open: HashMap<(usize, u32), Vec<usize>> = HashMap::new();
        for id in (0..low.ops.len()).filter(|&id| all[id]) {
            let LOp::Ite(c, x, y) = low.ops[id] else { continue };
            let home = region[id];
            let mut above = vec![home];
            while let Some(&ite) = owner.get(above.last().expect("it starts with one")) {
                above.push(region[ite]);
            }
            // The latest operation of its region that its sides read: what
            // lies deeper is theirs, and what lies above is there already.
            let (mut latest, mut seen, mut todo) = (None, HashSet::new(), vec![c, x, y]);
            while let Some(v) = todo.pop() {
                if !seen.insert(v) {
                    continue;
                }
                if region[v as usize] == home {
                    latest = latest.max(Some(v as usize));
                } else if !above.contains(&region[v as usize]) {
                    match low.ops[v as usize] {
                        LOp::Ite(c, x, y) => todo.extend([c, x, y]),
                        LOp::LoopOut(l, _) => todo.extend(low.loops[l as usize].init.iter().chain(&low.loops[l as usize].count)),
                        op => todo.extend(op.reads(low.word[v as usize]).into_iter().map(|(x, _)| x)),
                    }
                }
            }
            let found = open.entry((home, c)).or_default();
            // The first choice that gives a value leads those only asked.
            let waits = found.iter().copied().find(|&g| asked_only[next[g][0]] && !asked_only[id]);
            match waits.map(Err).or_else(|| found.iter().copied().find(|&g| latest.is_none_or(|latest| latest < next[g][0])).map(Ok)) {
                Some(Err(g)) => next[g].insert(0, id),
                Some(Ok(g)) => next[g].push(id),
                None => {
                    found.push(next.len());
                    next.push(vec![id]);
                }
            }
        }
        if next == groups {
            return groups.iter().all(|group| group.iter().all(|&id| region[id] == region[group[0]])).then_some(groups);
        }
        groups = next;
    }
    None
}

/// How a requirement is tested in a region of the code.
#[derive(Clone, Copy, PartialEq)]
enum Ask {
    /// Here, once the operation at this place in the order is done; where
    /// none, from the region's start.
    Here(Option<usize>),
    /// Inside the sides of the branch this choice leads.
    Inside(usize),
}

/// Each region's requirements in their order: the requirement's place
/// among the kernel's, the value tested for it, and how.
type Asks = HashMap<usize, Vec<(usize, u32, Ask)>>;

/// Where each requirement is tested (`lay`).
struct Asking<'a> {
    low: &'a Lowered,
    region: &'a [usize],
    arms: &'a HashMap<usize, (usize, usize)>,
    members: &'a HashMap<usize, Vec<usize>>,
    led: &'a HashSet<usize>,
    order: &'a [usize],
    /// Whether a side of a branch may test a requirement.
    inside: bool,
    asks: Asks,
}

impl Asking<'_> {
    /// The requirements of `queue`, each with the value region `which`
    /// would test for it, in the order they must be tested. One is tested
    /// once its value is made and those before it are tested. Where the
    /// next to be tested are choices of a branch about to be laid, each
    /// with sides that are a value or a number that is not zero, the sides
    /// test them: the side with a value tests that, and the side with the
    /// number has nothing to test. A requirement that another, no choice
    /// of the branch, comes before is tested after the branch, on the
    /// value the join gives it.
    fn lay(&mut self, which: usize, queue: Vec<(usize, u32)>) -> Result<(), String> {
        let (order, members, region) = (self.order, self.members, self.region);
        let place = |id: usize| order.iter().position(|&at| at == id).expect("an operation of the order");
        // Where a value is made: by its own operation, or its branch.
        let made = |v: u32| {
            let leader = members.iter().find(|(_, group)| group.contains(&(v as usize))).map_or(v as usize, |(&leader, _)| leader);
            (region[v as usize] == which).then(|| place(leader))
        };
        // A loop can revert as soon as its first projection is emitted.
        // Only schedule a direct test in the interval between its preceding
        // and following failing loops. Discard variants that cross a barrier.
        let mut barriers = Vec::new();
        if which == 0 {
            for &(index, l) in &self.low.ran {
                let first = self.low.ops.iter().position(|op| matches!(op, LOp::LoopOut(of, _) if *of == l)).ok_or("missing required loop")?;
                let pos = place(first);
                if region[first] != which || barriers.last().is_some_and(|&(_, prev)| prev > pos) {
                    return Err("nested loop cannot execute in requirement order".into());
                }
                barriers.push((index, pos));
            }
        }
        let ready = |k: usize, upto: Option<usize>| barriers.iter().all(|&(i,p)| k < i || upto.is_some_and(|u| u >= p));
        let (mut out, mut next) = (Vec::new(), 0);
        let here = |next: &mut usize, out: &mut Vec<(usize, u32, Ask)>, upto: Option<usize>| {
            while *next < queue.len() && ready(queue[*next].0, upto) && made(queue[*next].1).is_none_or(|made| upto.is_some_and(|upto| made <= upto)) {
                out.push((queue[*next].0, queue[*next].1, Ask::Here(upto)));
                *next += 1;
            }
        };
        here(&mut next, &mut out, None);
        let mine: Vec<usize> = order.iter().copied().filter(|&id| region[id] == which).collect();
        for id in mine {
            if barriers.iter().any(|&(i,p)| p == place(id) && next < i) {
                return Err("nested failure precedes an earlier required test".into());
            }
            if self.led.contains(&id) {
                continue;
            }
            if let (true, Some(group)) = (self.inside, members.get(&id)) {
                let (taken, other) = self.arms[&id];
                let (mut in_taken, mut in_other) = (Vec::new(), Vec::new());
                while next < queue.len() {
                    let (k, v) = queue[next];
                    if !ready(k, Some(place(id))) { break; }
                    let LOp::Ite(_, x, y) = self.low.ops[v as usize] else { break };
                    let (Some(x), Some(y)) = (self.side_asks(x), self.side_asks(y)) else { break };
                    if !group.contains(&(v as usize)) {
                        break;
                    }
                    in_taken.extend(x.map(|x| (k, x)));
                    in_other.extend(y.map(|y| (k, y)));
                    out.push((k, v, Ask::Inside(id)));
                    next += 1;
                }
                self.lay(taken, in_taken)?;
                self.lay(other, in_other)?;
            }
            here(&mut next, &mut out, Some(place(id)));
        }
        if next < queue.len() {
            return Err("a requirement is asked of a value its side does not make".into());
        }
        if !out.is_empty() {
            self.asks.insert(which, out);
        }
        Ok(())
    }

    /// What a side tests for a requirement whose value there is `value`:
    /// nothing where that is a number other than zero, else the value. None
    /// for a zero: such a requirement is no side's to test.
    fn side_asks(&self, value: u32) -> Option<Option<u32>> {
        match self.low.ops[value as usize] {
            LOp::Num(c) => (!c.is_zero()).then_some(None),
            LOp::Const(c) => (!c.is_zero() && c < self.low.modulus).then_some(None),
            _ => Some(Some(value)),
        }
    }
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
fn emit_shaped(low: &Lowered, places: &Places, opt: &Options, base: usize, function: Option<(usize, &[u8])>, functions: &BTreeMap<usize, Function>, memory: usize, variant: Variant) -> Result<Structured, String> {
    let scouted = |shapes: &[Shape], l: usize, tried: &[Shape]| -> Option<Vec<Option<u32>>> {
        let built = emit_with(low, places, opt, base, &[], shapes, function, functions, memory, variant, Some((l, tried))).ok()?;
        (built.scores.len() == tried.len()).then_some(built.scores)
    };
    let emit_with = |spill: &[u32], shapes: &[Shape]| emit_with(low, places, opt, base, spill, shapes, function, functions, memory, variant, None);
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
            if built.turns[l] <= best.turns[l] && built.gas <= best.gas && (built.turns[l], built.gas, built.code.len()) < (best.turns[l], best.gas, best.code.len()) {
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
    if (first.is_ok() && opt.spill == 0) || !straight || opt.places > 0 {
        return first;
    }
    // The stack cannot hold it all: the most read of the computed values go
    // to memory, as few as make a build.
    let uses = Builder::new(low, opt).uses;
    let required: HashSet<u32> = low.requires.iter().map(|(node, _)| *node).collect();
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
    // Each one more costs a PUSH and an MLOAD a read where a DUP did: the
    // fewest that make a build are the cheapest.
    for count in 1..=wanted.len().min(16) {
        if let Ok(built) = emit_with(&wanted[..count], &shapes) {
            return Ok(built);
        }
    }
    first
}

/// A kernel in a straight line that the stack cannot hold, with values
/// sent to memory as the code is laid out (`evict`), where the stack is
/// longer than so many before an operation: the longest stack that makes
/// a build, and then each shorter while the price falls.
fn emit_sent(low: &Lowered, places: &Places, opt: &Options, base: usize, functions: &BTreeMap<usize, Function>, memory: usize) -> Option<Structured> {
    let price = |built: &Structured| built.gas + if opt.objects { 0 } else { (built.linked().len() as u64 * 200).div_ceil(opt.runs.max(1)) };
    let mut best: Option<Structured> = None;
    for most in (4..=MOST_PLACES).rev() {
        match emit_shaped(low, places, &Options { places: most, ..*opt }, base, None, functions, memory, Variant::default()) {
            Ok(built) if best.as_ref().is_none_or(|kept| price(&built) < price(kept)) => best = Some(built),
            Ok(_) => break,
            Err(_) if best.is_some() => break,
            Err(_) => {}
        }
    }
    best.map(|mut built| {
        built.notes = vec!["laid out with values sent to memory as the stack is laid out".into()];
        built
    })
}

/// The longest stack the scheduler is asked to keep where it sends values
/// to memory (`Options::places`): one more and an operand lies past
/// DUP16 with the others copied above it.
const MOST_PLACES: usize = 17;

/// The same, with the values `spill` kept in memory.
#[allow(clippy::too_many_arguments)]
fn emit_with(low: &Lowered, places: &Places, opt: &Options, base: usize, spill: &[u32], shapes: &[Shape], function: Option<(usize, &[u8])>, functions: &BTreeMap<usize, Function>, memory: usize, variant: Variant, scout: Option<(usize, &[Shape])>) -> Result<Structured, String> {
    let lay = |variant: Variant| match emit_laid(low, places, opt, base, spill, shapes, function, functions, memory, variant, None, scout) {
        Ok(Laid::Whole(built)) => Ok(built),
        Ok(Laid::Turn(_)) => unreachable!("no turn was asked for"),
        Err(why) => Err(why),
    };
    let inside = lay(variant);
    // A loop its side of a branch would not take: before the branch.
    let on_a_side = low.loops.iter().any(|lp| lp.count.is_some()) && low.ops.iter().any(|op| matches!(op, LOp::Ite(..)));
    match inside {
        Err(_) if on_a_side && !variant.outside => lay(Variant { outside: true, ..variant }).or(inside),
        inside => inside,
    }
}

/// The same; or, with `turn`, a turn of a loop from the layout its head has
/// to the layout its test finds, the last piece left open. With `scout`,
/// a turn of that loop is priced in each of the layouts given as well.
/// Where two tests lead to one block it is laid out so and as before,
/// and the dearer on its costlier path is left.
#[allow(clippy::too_many_arguments)]
fn emit_laid(low: &Lowered, places: &Places, opt: &Options, base: usize, spill: &[u32], shapes: &[Shape], function: Option<(usize, &[u8])>, functions: &BTreeMap<usize, Function>, memory: usize, variant: Variant, turn: Option<&TurnFrame>, scout: Option<(usize, &[Shape])>) -> Result<Laid, String> {
    let lay = |shared: bool| emit_laid_as(low, places, opt, base, spill, shapes, function, functions, memory, Variant { shared, settled: true, ..variant }, turn, scout);
    if !opt.shapes && opt.array_base > 0 && opt.max_moves < 4 { return lay(false); }
    if variant.settled {
        return lay(variant.shared);
    }
    let Ok(shared) = lay(true) else { return lay(false) };
    let price = |laid: &Laid| match laid {
        Laid::Whole(built) => (built.gas, built.code.len()),
        Laid::Turn(piece) => (piece.cost as u64, piece.code.len()),
    };
    match lay(false) {
        Ok(plain) if price(&plain).0 < price(&shared).0 => Ok(plain),
        _ => Ok(shared),
    }
}

fn stack_only_code(mut code: &[u8]) -> bool {
    while let Some((&op, rest)) = code.split_first() {
        code = match op {
            0x01..=0x0b | 0x10..=0x1e | 0x34..=0x36 | 0x50 | 0x56..=0x58 | 0x5b | 0x5f | 0x80..=0x9f => rest,
            0x60..=0x7f => match rest.get((op - 0x5f) as usize..) {
                Some(next) => next,
                None => return false,
            },
            _ => return false,
        };
    }
    true
}

/// `emit_laid`, with or without a block two tests lead to, as `variant`
/// says.
#[allow(clippy::too_many_arguments)]
fn emit_laid_as(low: &Lowered, places: &Places, opt: &Options, base: usize, spill: &[u32], shapes: &[Shape], function: Option<(usize, &[u8])>, functions: &BTreeMap<usize, Function>, memory: usize, variant: Variant, turn: Option<&TurnFrame>, scout: Option<(usize, &[Shape])>) -> Result<Laid, String> {
    let original = (opt, memory);
    let n = low.ops.len();
    let several = low.loops.iter().filter(|lp| lp.count.is_some()).count() > 1;
    // A loop of a kernel that keeps arrays starts from where each array
    // lies and how long it is besides its words: as deep, in any unit.
    let opt = &Options { deep_entry: several || opt.array_base > 0, ..*opt };
    // A turn whose stop is a choice of numbers on a test no other choice
    // takes (its words are all stored, none chosen) branches on the stop
    // itself: there is no other place to leave from.
    let branched;
    let low = match stop_alone(low).filter(|_| turn.is_some()).or(variant.late_stop.then_some(())) {
        Some(()) => {
            let mut with_stop = low.clone();
            with_stop.stop_branch = true;
            branched = with_stop;
            &branched
        }
        None => low,
    };
    let mut b = Builder::new(low, opt);
    if let Some(frame) = turn {
        // A turn pushes its own constants, and finds its tables in memory.
        b.pin = false;
        b.table_base = frame.table_base.clone();
    }
    // What a call costs is what the function does.
    let cost_of = |numbers: &[usize], loops: &[crate::lower::LoopLow]| -> HashMap<u32, u32> {
        let called = (0..loops.len()).filter(|&l| loops[l].count.is_none());
        called.filter_map(|l| functions.get(&numbers[l]).map(|f| (l as u32, f.built.gas as u32))).collect()
    };
    let writes_of = |numbers: &[usize], loops: &[crate::lower::LoopLow]| -> HashMap<u32, Vec<(usize, usize)>> {
        let called = (0..loops.len()).filter(|&l| loops[l].count.is_none());
        called.filter_map(|l| functions.get(&numbers[l]).map(|f| (l as u32, f.writes.clone()))).collect()
    };
    b.fn_gas = cost_of(&places.number, &low.loops);
    b.fn_writes = writes_of(&places.number, &low.loops);
    // The hashes that calls write into, in this code alone: the kernel's
    // own, or a function's.
    let lands = |l: u32| functions.get(&places.number[l as usize]).filter(|f| !f.into.is_empty()).map(|f| f.into.clone());
    let any_lands = (0..low.loops.len() as u32).any(|l| low.loops[l as usize].count.is_none() && lands(l).is_some());
    let feeds = match any_lands {
        false => Vec::new(),
        true => fed_hashes(low, &lands).ok_or("a function that writes its results in memory is called where no hash takes them")?,
    };
    if any_lands && function.is_some_and(|(_, lens)| !lens.is_empty()) {
        return Err("a function that writes its results in memory calls another that does".into());
    }
    // And the hashes that take the ends of several loops laid out here.
    let mut feeds = feeds;
    if turn.is_none() {
        let taken: Vec<usize> = feeds.iter().map(|fed| fed.hash).collect();
        feeds.extend(apart_hashes(low, &taken, opt.cascade));
        feeds.sort_by_key(|fed| fed.hash);
    }
    let fed: Vec<usize> = feeds.iter().map(|fed| fed.hash).collect();
    if function.is_some() {
        if low.ops.iter().any(|op| matches!(op, LOp::Turns)) {
            return Err("a function reads the turns left: it has none".into());
        }
        if !low.requires.is_empty() {
            return Err("a requirement in a function".into());
        }
    }
    // What is kept in memory starts after the words returned, and after
    // those a hash is taken from.
    let kept_from = low.outputs.len().max(if opt.rom_scratch == 0 { 0 } else { opt.rom_scratch / 32 + 1 }).max(low.scratch_without(&fed) + usize::from(opt.array_base > 0));
    // The hashes calls write into come first in this code's own memory.
    let fed_top = b.feed(feeds, memory.max(32 * kept_from));
    // A kernel with a table has no such value.
    for (i, &id) in spill.iter().enumerate() {
        b.spilled.insert(id, 32 * (kept_from + i));
    }
    // And what the scheduler sends there as it goes, after those.
    // Straight lines keep transient slots. Structured control can
    // carry only dominating spills in a separate parking window.
    let straight = low.loops.is_empty() && !low.ops.iter().any(|op| matches!(op, LOp::Ite(..))) && function.is_none() && turn.is_none();
    let counted = opt.array_base > 0 && functions.is_empty() && !low.loops.is_empty() && function.is_none() && turn.is_none() && low.requires.is_empty()
        && !any_op(low, &|op| matches!(op, LOp::Ite(..) | LOp::Pick(..)))
        && low.loops.iter().all(|lp| lp.count.is_some() && lp.body.loops.is_empty() && lp.body.requires.is_empty() && lp.body.stop_at.is_none());
    // Check every callee, including transitive calls. A helper that
    // touches memory would need a frame disjoint from caller parking.
    let stack_only = functions.values().all(|f| stack_only_code(&f.built.code));
    // A relocatable array frame can spill above the previous frames'
    // high-water mark. Propagate its end to later frames and array placement.
    let private_window = opt.objects && opt.bounded_joins && opt.array_base > 0;
    let local = opt.places > 0 && opt.array_base > 0 && (private_window || (function.is_none() && stack_only))
        && !any_op(low, &|op| matches!(op, LOp::Pick(..))) && !straight && !counted;
    let reserve = local && opt.max_moves < 4 && opt.reduce && n > 150 && !low.loops.is_empty();
    let transient = (32 * (kept_from + spill.len())).max(opt.kept_from);
    // Intern large constants shared by many turns. This window is
    // initialized once, below all local parking and spill slots.
    let mut pool = turn.map_or_else(BTreeMap::new, |t| t.pool.clone());
    let mut bottom = if private_window { transient.max(fed_top) } else { transient };
    if reserve && turn.is_none() && function.is_none() {
        fn counts(g: &Lowered, seen: &mut BTreeMap<U256,usize>) {
            for op in &g.ops {
                if let LOp::Num(v) | LOp::Const(v) = op {
                    if push_const(*v, Some(500)).0.len() > 12 {
                        *seen.entry(*v).or_default() += 1;
                    }
                }
            }
            for lp in &g.loops { counts(&lp.body, seen); }
        }
        let mut seen = BTreeMap::new();
        counts(low, &mut seen);
        for (v, uses) in seen {
            if uses >= 2 {
                pool.insert(v, bottom);
                bottom += 32;
            }
        }
    }
    let park_from = if reserve { bottom } else { 0 };
    let opt = &Options { kept_from: bottom + if reserve { 128 * 32 } else { 0 }, places: if straight || counted || local { opt.places } else { 0 }, ..*opt };

    // An arm is what the outputs reach only through one edge of an `Ite`,
    // or of every `Ite` laid out as one branch with it (`grouped`). A node
    // in several arms belongs to the smallest, the innermost.
    let all = reach(low, &[]);
    let alone: Vec<Vec<usize>> = (0..n).filter(|&id| all[id] && matches!(low.ops[id], LOp::Ite(..))).map(|id| vec![id]).collect();
    if alone.iter().any(|ite| matches!(low.ops[ite[0]], LOp::Ite(c, ..) if matches!(low.ops[c as usize], LOp::Const(_)))) {
        return Err("a branch on a constant".into());
    }
    let groups = match variant.together {
        true => grouped(low, &all, alone, variant.outside).ok_or("the choices of one test do not settle into branches")?,
        false => alone,
    };
    let blocks = if variant.shared { shared_pairs(low, &all, &groups) } else { Vec::new() };
    if variant.shared && blocks.is_empty() {
        return Err("no two tests lead to one block".into());
    }
    if variant.shared && (variant.late || variant.needed || variant.ways) {
        return Err("a block two tests lead to is laid out in the order as written, with no jump by a table".into());
    }
    let (region, arms) = sides(low, &all, &groups, &blocks);
    let region = settled(low, &all, region, &arms, variant.outside, variant.compact && !variant.shared);

    if groups.iter().any(|group| group.iter().any(|&id| region[id] != region[group[0]])) {
        return Err("the choices of one branch do not lie in one region".into());
    }
    let members: HashMap<usize, Vec<usize>> = groups.iter().map(|group| (group[0], group.clone())).collect();
    let led: HashSet<usize> = groups.iter().flat_map(|group| group[1..].iter().copied()).collect();

    // An input is loaded where it is first read if every reader is a plain
    // operation of one region: then the first reader comes before the others
    // on every path. Any other input is loaded before everything.
    let mut readers: Vec<Option<usize>> = vec![None; n];
    let mut early = vec![false; n];
    let mut read = |x: u32, by: Option<usize>, early: &mut Vec<bool>| match (by, readers[x as usize]) {
        (Some(r), None) => readers[x as usize] = Some(r),
        (Some(r), Some(seen)) if r == seen => {}
        _ => early[x as usize] = true,
    };
    for id in 0..n {
        match low.ops[id] {
            LOp::Ite(c, x, y) => {
                read(c, Some(region[id]), &mut early);
                read(x, None, &mut early);
                read(y, None, &mut early);
            }
            // A call reads its arguments where it is made.
            LOp::LoopOut(l, _) if low.loops[l as usize].count.is_none() => {
                low.loops[l as usize].init.iter().for_each(|&x| read(x, Some(region[id]), &mut early));
            }
            op => op.reads(low.word[id]).into_iter().for_each(|(x, _)| read(x, Some(region[id]), &mut early)),
        }
    }
    let roots = low.outputs.iter().chain(low.requires.iter().map(|(node, _)| node));
    for &x in roots.chain(low.loops.iter().filter(|l| l.count.is_some()).flat_map(|l| &l.init)) {
        early[x as usize] = true;
    }

    // Everything every path needs first: p, the wide constants, those inputs.
    let mut prologue = b.pins(0..0);
    let reduces = |ops: &[LOp]| ops.iter().any(|op| matches!(op, LOp::AddMod(..) | LOp::MulMod(..) | LOp::Mod(_) | LOp::Neg(_)));
    // A turn finds p under its state.
    prologue.retain(|op| turn.is_none() || op.result != Some(b.p));
    if turn.is_none() && !reduces(&low.ops) && low.loops.iter().any(|l| reduces(&l.body.ops)) {
        // Only a loop body reduces: it still finds p where the kernel keeps it.
        prologue.insert(0, Op { req: vec![], imms: vec![], commutes: false, result: Some(b.p), tail: push_bytes(low.modulus), gas: 3, wit: None, places: vec![], more: vec![], call: None });
    }
    for id in (0..n as u32).filter(|&id| early[id as usize]) {
        b.load(id, &mut prologue);
    }
    let pins: HashSet<u32> = (0..n as u32).filter(|&id| matches!(low.ops[id as usize], LOp::Const(_) | LOp::Num(_)) && b.pinned(id)).collect();
    b.regions = region.clone();
    if variant.together && (variant.late || variant.ways) {
        return Err("the choices of one test as one branch are laid out in the order as written, with no jump by a table".into());
    }
    let order: Vec<usize> = match (variant.late, variant.needed) {
        (true, _) => late_order(low, &region, &arms).ok_or("the order as written is the only one")?,
        (false, true) => needed_order(low).ok_or("the order as written is the only one")?,
        (false, false) => (0..n).collect(),
    };
    // Where each requirement is tested: after the operation that makes its
    // node, or inside the sides of the branch that chooses it.
    let mut asking = Asking { low, region: &region, arms: &arms, members: &members, led: &led, order: &order, inside: variant.together, asks: HashMap::new() };
    asking.lay(0, low.requires.iter().enumerate().map(|(k, &(node, _))| (k, node)).collect())?;
    let asks = asking.asks;
    if variant.together && groups.iter().all(|group| group.len() == 1) && asks.values().flatten().all(|ask| matches!(ask.2, Ask::Here(_))) {
        return Err("no two choices of one test, and no requirement a side of a branch asks".into());
    }
    // A choice no join gives a value: every reader of it is a requirement
    // tested inside its sides, or the side of such a choice.
    let mut loose: HashSet<usize> = HashSet::new();
    for id in (0..n).rev().filter(|&id| all[id] && matches!(low.ops[id], LOp::Ite(..))) {
        let read = |by: usize| match low.ops[by] {
            LOp::Ite(c, x, y) => [c, x, y].iter().enumerate().filter(|&(i, &v)| v as usize == id && !(i > 0 && loose.contains(&by))).count(),
            LOp::LoopOut(l, _) => low.loops[l as usize].init.iter().chain(&low.loops[l as usize].count).filter(|&&v| v as usize == id).count(),
            op => op.reads(low.word[by]).iter().filter(|(v, _)| *v as usize == id).count(),
        };
        let reads: usize = (0..n).filter(|&by| all[by]).map(read).sum::<usize>() + low.outputs.iter().filter(|&&o| o as usize == id).count();
        let here = asks.values().flatten().filter(|ask| ask.1 as usize == id && matches!(ask.2, Ask::Here(_))).count();
        let inside = asks.values().flatten().any(|ask| ask.1 as usize == id && matches!(ask.2, Ask::Inside(_)));
        if inside && reads + here == 0 {
            loose.insert(id);
        }
    }
    if variant.ahead {
        let ahead = parts_ahead(low, &region, &fed, opt.cascade);
        if ahead.is_empty() {
            return Err("no part is stored ahead of the branches".into());
        }
        let mut held: Vec<Option<(u32, u8)>> = Vec::new();
        for (word, to) in ahead {
            b.emit(&mut prologue, &[word], false, false, None, 0x52, 3, Some(U256::from(to)));
            held.resize(held.len().max(to + 32), None);
            (0..32).for_each(|j| held[to + j] = Some((word, j as u8)));
        }
        b.held.insert(0, held);
    }
    let mut ops: Vec<Vec<Op>> = vec![Vec::new(); n];
    // The tests of a chain laid out as a jump by a table are not computed.
    let (switches, chained, tests) = match variant.ways {
        true => find_switches(low, &region, &arms, &b.uses),
        false => (HashMap::new(), HashSet::new(), Vec::new()),
    };
    if variant.ways && switches.is_empty() {
        return Err("no chain of tests of one node of few values".into());
    }
    let empty = HashMap::new();
    build_ops(if opt.cascade && opt.array_base == 0 && low.loops.is_empty() { &switches } else { &empty }, &mut b, low, &order, &region, &arms, 0, &mut ops);
    if opt.reduce { reduce_offsets(low, places, &order, &region, &mut ops); }
    let mut offsets = if opt.immediate_offsets || opt.static_entries { immediate_offsets(low, places, opt, &mut ops) } else { HashMap::new() };
    tests.iter().for_each(|&test| ops[test].clear());
    // A stop that is the ISZERO of a test and that nothing reads is, as a
    // choice of numbers nothing reads, a word the branches that leave
    // stand for (`leaving`): it is not computed.
    if let Some(stop) = low.stop_at.filter(|&stop| matches!(low.ops[stop as usize], LOp::IsZero(_))) {
        let read = low.ops.iter().any(|op| match *op {
            LOp::Ite(c, x, y) => [c, x, y].contains(&stop),
            LOp::LoopOut(l, _) => low.loops[l as usize].init.contains(&stop) || low.loops[l as usize].count == Some(stop),
            op => op.reads(false).iter().any(|&(x, _)| x == stop),
        });
        if !variant.late_stop && !read && !low.outputs.contains(&stop) {
            ops[stop as usize].clear();
        }
    }
    let regions: BTreeSet<usize> = region.iter().copied().collect();
    for which in regions {
        let mine: Vec<usize> = order.iter().copied().filter(|&id| region[id] == which).collect();
        let stays = |id: usize| matches!(low.ops[id], LOp::Ite(..)) || low.requires.iter().any(|&(node, _)| node as usize == id) || asks.values().flatten().any(|ask| ask.1 as usize == id);
        stores_early(opt.cascade, &b, &mine, &stays, &mut ops);
    }
    if opt.cascade && variant.together && !variant.shared && !variant.ways && low.requires.is_empty() && low.stop_at.is_none() && low.loops.is_empty() {
        before_exchange(low, &order, &groups, &arms, &region, &mut ops);
    }
    // Each call by its place among the calls, with the function's number.
    let mut sites: Vec<(usize, Vec<u32>)> = Vec::new();
    let landed = b.landed.clone();
    let mut site = |op: &mut Op, numbers: &[usize], landed: Option<&HashMap<u32, Vec<u32>>>| {
        if let Some(l) = op.call {
            op.call = Some(sites.len() as u32);
            // The results: left on the stack, or in memory.
            let results = landed.and_then(|landed| landed.get(&l)).cloned().unwrap_or_else(|| op.more.iter().rev().copied().collect());
            sites.push((numbers[l as usize], results));
        }
    };
    ops.iter_mut().flatten().for_each(|op| site(op, &places.number, Some(&landed)));
    let mut values = b.values() as u32;
    let minus = (variant.hoist && turn.is_none()).then(|| {
        let id = values;
        values += 1;
        prologue.insert(0, Op { req: vec![], imms: vec![], commutes: false, result: Some(id),
            tail: vec![0x5f, 0x19], gas: 5, wit: None, places: vec![], more: vec![], call: None });
        id
    });
    let mut switches = switches;
    let mut chains: Vec<usize> = switches.keys().copied().collect();
    chains.sort();
    for id in chains {
        switches.get_mut(&id).expect("a chain").table = values;
        values += 1;
    }
    // A function starts with its arguments on the stack, the first on top,
    // and the return address over them. It ends with its results in their
    // place, the first on top, under that address, and nothing else of its
    // own: a result takes a name of its own where two are one value or one
    // is a number, and else is the value where it lies.
    let mut tail = Vec::new();
    let mut frame: Option<(Vec<u32>, Vec<u32>)> = None;
    let mut leaving: Option<Exit> = None;
    if let Some((args, lens)) = function.filter(|(_, lens)| !lens.is_empty()) {
        // A function that writes its results in memory finds the address
        // under its arguments, stores each result as a whole word at its
        // place past it, the first lowest, and leaves only the return
        // address.
        let mut fresh = || {
            values += 1;
            values - 1
        };
        let given: Vec<u32> = (0..args as u32).map(|j| low.ops.iter().position(|op| *op == LOp::Var(j)).map_or_else(&mut fresh, |i| i as u32)).collect();
        let (back, address) = (fresh(), fresh());
        let mut past = 0usize;
        for (&o, &len) in low.outputs.iter().zip(lens) {
            let to = if past == 0 {
                address
            } else {
                let to = fresh();
                tail.push(Op { req: vec![address, IMM], imms: vec![U256::from(past)], commutes: true, result: Some(to), tail: vec![0x01], gas: 3, wit: None, places: vec![], more: vec![], call: None });
                to
            };
            let (mut req, imms) = match low.ops[o as usize] {
                LOp::Const(c) | LOp::Num(c) if !b.pinned(o) => (vec![IMM], vec![c]),
                _ => (vec![o], vec![]),
            };
            req.push(to);
            tail.push(Op { req, imms, commutes: false, result: None, tail: vec![0x52], gas: 3, wit: None, places: vec![], more: vec![], call: None });
            past += len as usize;
        }
        let start: Vec<u32> = std::iter::once(address).chain(given.iter().rev().copied()).chain([back]).collect();
        frame = Some((start, vec![back]));
    } else if let Some((args, _)) = function {
        let mut fresh = || {
            values += 1;
            values - 1
        };
        let given: Vec<u32> = (0..args as u32).map(|j| low.ops.iter().position(|op| *op == LOp::Var(j)).map_or_else(&mut fresh, |i| i as u32)).collect();
        let back = fresh();
        let plain = |o: u32| !matches!(low.ops[o as usize], LOp::Const(_) | LOp::Num(_)) || b.pinned(o);
        let distinct = low.outputs.iter().all(|&o| plain(o) && low.outputs.iter().filter(|&&other| other == o).count() == 1);
        let results: Vec<u32> = if distinct { low.outputs.clone() } else { low.outputs.iter().map(|_| fresh()).collect() };
        if !distinct {
            for (&o, &name) in low.outputs.iter().zip(&results).rev() {
                let (req, imms) = match low.ops[o as usize] {
                    LOp::Const(c) | LOp::Num(c) if !b.pinned(o) => (vec![IMM], vec![c]),
                    _ => (vec![o], vec![]),
                };
                tail.push(Op { req, imms, commutes: false, result: Some(name), tail: vec![], gas: 0, wit: None, places: vec![], more: vec![], call: None });
            }
        }
        let start: Vec<u32> = given.iter().rev().copied().chain([back]).collect();
        let end: Vec<u32> = results.iter().rev().copied().chain([back]).collect();
        frame = Some((start, end));
    } else if let Some(turn) = turn {
        // A turn starts with what lies under the state, then the state in
        // the loop's order. It ends with the counter (if present) one
        // less and each component's next value in its place: a next value
        // is the value where it lies, and takes a name of its own where it
        // is a number or another component's as well.
        let mut fresh = || {
            values += 1;
            values - 1
        };
        let size = low.outputs.len();
        let under: Vec<u32> = (0..turn.rest).map(|i| if turn.p == Some(i) { b.p } else { fresh() }).collect();
        let state: Vec<u32> = (0..size as u32).map(|j| low.ops.iter().position(|op| *op == LOp::Var(j)).map_or_else(&mut fresh, |i| i as u32)).collect();
        let less = fresh();
        if turn.guard.is_none() {
            tail.push(Op { req: vec![b.ptr, IMM], imms: vec![U256::MAX], commutes: true, result: Some(less), tail: vec![0x01], gas: 3, wit: None, places: vec![], more: vec![], call: None });
        }

        let mut next: Vec<u32> = Vec::new();
        for (j, &o) in low.outputs.iter().enumerate() {
            if !turn.order.contains(&j) {
                next.push(o);
                continue;
            }
            let number = matches!(low.ops[o as usize], LOp::Const(_) | LOp::Num(_));
            if !number && !low.outputs[..j].contains(&o) {
                next.push(o);
                continue;
            }
            let (req, imms) = match low.ops[o as usize] {
                LOp::Const(c) | LOp::Num(c) => (vec![IMM], vec![c]),
                _ => (vec![o], vec![]),
            };
            let name = fresh();
            tail.push(Op { req, imms, commutes: false, result: Some(name), tail: vec![], gas: 0, wit: None, places: vec![], more: vec![], call: None });
            next.push(name);
        }
        let lay = |state: &[u32], counter: u32| -> Vec<u32> { under.iter().copied().chain(turn.order.iter().map(|&slot| if slot == size { counter } else { state[slot] })).collect() };
        frame = Some((lay(&state, b.ptr), lay(&next, less)));
        // A stop that is the number 0 is no way out: the turn of a loop
        // that only requires, as a reader of a function writes it.
        if !variant.late_stop && low.stop_at.is_some_and(|stop| !matches!(low.ops[stop as usize], LOp::Num(zero) if zero.is_zero())) {
            // A counted loop leaves 0 in its counter slot.
            let zero = fresh();
            let names: Vec<u32> = (0..size).map(|_| fresh()).collect();
            leaving = Some(Exit { label: 0, layout: lay(&names, zero), names, zero: turn.guard.is_none().then_some(zero) });
        }
    } else {
        b.outputs(&mut tail);
    }

    for &(r, _) in &low.requires {
        if matches!(low.ops[r as usize], LOp::Const(_) | LOp::Num(_)) {
            return Err("a requirement on a constant".into());
        }
        if region[r as usize] != 0 {
            return Err("a requirement inside a branch".into());
        }
    }

    // Each loop body gets its own stretch of value numbers, and so do the
    // names its state takes around a turn.
    let body_opt = Options { beam: if opt.hot { opt.beam.max(3) } else { opt.beam }, runs: if opt.max_moves < 4 && local { opt.runs.saturating_mul(opt.turns.max(1)) } else { u64::MAX }, ..*opt };
    let mut position: Vec<u32> = places.node.clone();
    let mut loops = Vec::new();
    let mut pairs = b.pairs.clone();
    let mut tables: Vec<Vec<(usize, usize)>> = Vec::new();
    let mut nested: Vec<Option<(Lowered, Vec<usize>)>> = Vec::new();
    let mut memory_top = fed_top;
    let mut first: HashMap<usize, usize> = HashMap::new();
    for (l, lp) in low.loops.iter().enumerate() {
        let Some(at) = (0..n).find(|&id| matches!(low.ops[id], LOp::LoopOut(of, _) if of as usize == l)) else {
            loops.push(LoopIds { ops: vec![], state: vec![], out: vec![], after: vec![], ctr: 0, ctr2: 0, spent: 0, loaded: 0, moved: vec![], pre: vec![], literals: vec![] });
            tables.push(Vec::new());
            nested.push(None);
            continue;
        };
        if lp.count.is_none() {
            // A function: its code is its own, and a call is one operation.
            loops.push(LoopIds { ops: vec![], state: vec![], out: vec![], after: vec![], ctr: 0, ctr2: 0, spent: 0, loaded: 0, moved: vec![], pre: vec![], literals: vec![] });
            tables.push(Vec::new());
            nested.push(None);
            continue;
        }
        first.insert(at, l);
        // A turn containing a range needs its own value numbers, just
        // like a turn that branches. The recursive layout emits its plan.
        let contains_loop = lp.body.loops.iter().any(|inner| inner.count.is_some());
        // A choice between words was lowered to a mask. A choice left a
        // choice (`lower::turn_jumps`) is a branch of the turn, and the
        // turn a code of its own: `lay_loop`.
        let branched = lp.body.ops.iter().any(|op| matches!(op, LOp::Ite(..)));
        // A turn that requires, or that ends the loop by a node of its
        // own (`Lowered::stop_at`), is a code of its own too: its REVERT
        // and its way out are laid out as a kernel's are.
        let branched = contains_loop || branched || lp.body.stop_at.is_some() || !lp.body.requires.is_empty();
        if branched && lp.body.ops.iter().enumerate().any(|(id, op)| matches!(op, LOp::Ite(..)) && !lp.body.word[id]) {
            return Err("a branch inside a loop's body is not laid out: there a `choose` between residues may only put in order the two words of a hash, on a comparison, an ISZERO or an AND with 1".into());
        }
        let (size, nb) = (lp.init.len(), lp.body.ops.len() as u32);
        let base = values;
        values += nb;
        let mut fresh = || {
            values += 1;
            values - 1
        };
        let state: Vec<u32> = (0..size as u32)
            .map(|j| lp.body.ops.iter().position(|op| *op == LOp::Var(j)).map_or_else(&mut fresh, |i| base + i as u32))
            .collect();
        let out: Vec<u32> = (0..size).map(|_| fresh()).collect();
        let after: Vec<u32> = (0..size as u32)
            .map(|j| (0..n).find(|&id| low.ops[id] == LOp::LoopOut(l as u32, j)).map_or_else(&mut fresh, |id| id as u32))
            .collect();
        let (ctr, ctr2, spent, loaded) = (fresh(), fresh(), fresh(), fresh());

        // The body sees p where the kernel keeps it, and pushes its own constants.
        // The parts of the body's hash that are components of the state no
        // turn changes, kept as words: (the word, where its bytes begin,
        // the first of its bytes and how many, the value it starts from).
        let hashes: Vec<Parts> = lp.body.ops.iter().filter_map(|op| match *op {
            LOp::HashOf(parts) | LOp::HashPair(parts, ..) => Some(parts),
            _ => None,
        }).collect();
        let mut seeds: Vec<(u32, usize, (u8, u8), u32)> = Vec::new();
        if let [parts] = &hashes[..] {
            let (words, cuts) = (parts.words(), parts.cuts());
            let (_, at) = window(&cuts);
            for i in 0..cuts.len() {
                if let LOp::Var(j) = lp.body.ops[words[i] as usize] {
                    let j = j as usize;
                    if cuts[i].1 > 0 && lp.words.get(j) == Some(&true) && lp.body.outputs.get(j) == Some(&words[i]) {
                        seeds.push((words[i], at[i], cuts[i], lp.init[j]));
                    }
                }
            }
        }
        let mut inner = Builder::new(&lp.body, &body_opt);
        inner.pin = false;
        inner.fn_gas = cost_of(&places.inner[l].number, &lp.body.loops);
        inner.fn_writes = writes_of(&places.inner[l].number, &lp.body.loops);
        // Tables go in memory after the words the outputs are returned in.
        let mut placed = Vec::new();
        // Sibling loops have disjoint table lifetimes. Each entry
        // fully initializes its tables with CODECOPY, even on re-entry.
        let mut cursor = fed_top;
        for t in 0..lp.body.tables.len() as u32 {
            let mask = lp.body.ops.iter().find_map(|op| match *op {
                LOp::Pick(of, mask) if of == t => Some(mask as usize),
                _ => None,
            });
            let words = mask.map_or(0, |mask| mask + 1);
            placed.push((cursor, words));
            cursor += 32 * words;
            memory_top = memory_top.max(cursor);
        }
        inner.table_base = placed.iter().map(|&(place, _)| place).collect();
        tables.push(placed);
        if branched {
            nested.push(Some((lp.body.clone(), inner.table_base.clone())));
            loops.push(LoopIds { ops: vec![], state, out, after, ctr, ctr2, spent, loaded, moved: vec![], pre: vec![], literals: vec![] });
            continue;
        }
        nested.push(None);
        // Every writer of a slot must agree. Other scratch users, nested
        // loops and calls invalidate the argument. A zero-trip path must
        // not pay for a pre-store, so require a known positive count.
        let mut literals = Vec::new();
        let mut slots = Vec::new();
        if opt.pressure && opt.array_base > 0 && lp.body.loops.is_empty()
            && matches!(low.ops[lp.count.unwrap() as usize], LOp::Num(n) if n > U256::ONE)
            && !lp.body.ops.iter().any(|op| matches!(op, LOp::HashOf(_) | LOp::HashPair(..) | LOp::HashAt(_) | LOp::Slice(..) | LOp::Rom(..))) {
            for i in 0..4 {
                let mut writers = lp.body.ops.iter().filter_map(|op| match op {
                    LOp::Hash(n, xs) if i < *n as usize => Some(xs[i]),
                    _ => None,
                });
                let Some(x) = writers.next() else { continue };
                if let LOp::Num(value) = lp.body.ops[x as usize] {
                    if writers.all(|y| y == x) {
                        slots.push((x, 32 + 32 * i));
                        literals.push((32 + 32 * i, value));
                    }
                }
            }
        }
        // The body is built as if memory held those parts; one that a store
        // of the turn runs over is stored in the turn after all, and is then
        // not stored before the loop.
        let mut ops: Vec<Op>;
        let mut inner_offsets = HashMap::new();
        loop {
            let mut tried = Builder::new(&lp.body, &body_opt);
            tried.pin = false;
            tried.fn_gas = inner.fn_gas.clone();
            tried.fn_writes = inner.fn_writes.clone();
            tried.table_base = inner.table_base.clone();
            if !seeds.is_empty() {
                let top = seeds.iter().map(|&(_, at, cut, _)| at + cut.1 as usize).max().unwrap_or(0);
                let mut held = vec![None; top];
                for &(word, at, cut, _) in &seeds {
                    (0..cut.1 as usize).for_each(|j| held[at + j] = Some((word, cut.0 + j as u8)));
                }
                tried.held.insert(0, held);
                tried.seeded = seeds.iter().map(|&(word, at, ..)| (word, at)).collect();
            }
            tried.seeded.extend_from_slice(&slots);
            let mut made: Vec<Vec<Op>> = vec![Vec::new(); nb as usize];
            for id in 0..nb as usize {
                tried.node(id, &mut made[id]);
            }
            let turn: Vec<usize> = (0..nb as usize).collect();
            if opt.reduce { reduce_offsets(&lp.body, &places.inner[l], &turn, &vec![0; turn.len()], &mut made); }
            if opt.immediate_offsets || opt.static_entries { inner_offsets = immediate_offsets(&lp.body, &places.inner[l], opt, &mut made); }
            stores_early(false, &tried, &turn, &|_| false, &mut made);
            ops = made.into_iter().flatten().collect();
            let found = seeds.iter().filter(|&&(word, at, ..)| tried.seed_used.contains(&(word, at))).count();
            if found == seeds.len() {
                inner = tried;
                break;
            }
            seeds.retain(|&(word, at, ..)| tried.seed_used.contains(&(word, at)));
        }
        seeds.sort_by_key(|&(_, at, cut, _)| at - cut.0 as usize);
        let pre: Vec<(u32, usize)> = seeds.iter().map(|&(_, at, cut, from)| (from, at - cut.0 as usize)).collect();
        let (inner_p, outer_p, inner_counter) = (inner.p, b.p, inner.ptr);
        let global = |v: u32| {
            if v & IMM != 0 {
                v
            } else if v == inner_p {
                outer_p
            } else if v == inner_counter {
                ctr
            } else {
                base + v
            }
        };
        offsets.extend(inner_offsets.into_iter().map(|(add, off)| (global(add), global(off))));
        pairs.extend(inner.pairs.iter().map(|(&first, &second)| (global(first), global(second))));
        for op in &mut ops {
            op.req = op.req.iter().map(|&v| global(v)).collect();
            op.result = op.result.map(global);
            op.wit = op.wit.map(global);
            op.more = op.more.iter().map(|&v| global(v)).collect();
            site(op, &places.inner[l].number, None);
        }
        // A straight turn can share its descending index with the next
        // countdown. The ADD produces a .pred tag. Lean checks every use
        // of that tag against a subtraction by literal one from this slot.
        let descending = if opt.fuse_count && !branched {
            ops.iter().enumerate().find_map(|(i, op)| {
                let id = op.result?.checked_sub(base)?;
                let &LOp::WSub(a, b) = lp.body.ops.get(id as usize)? else { return None };
                (lp.body.ops[a as usize] == LOp::Turns && lp.body.ops[b as usize] == LOp::Num(U256::ONE)
                    && !lp.body.outputs.contains(&id) && op.tail == [0x03]).then_some((i, base + a, base + id))
            })
        } else { None };
        let ctr2 = descending.map_or(ctr2, |(_, _, index)| index);
        let decrement = Op { req: vec![ctr, minus.unwrap_or(IMM)], imms: if minus.is_some() { vec![] } else { vec![U256::MAX] }, commutes: true, result: Some(ctr2),
            tail: vec![0x01], gas: 3, wit: None, places: vec![], more: vec![], call: None };
        let dec = if let Some((i, alias, _)) = descending {
            ops[i] = decrement;
            // Erase the zero-instruction Turns rename if the index
            // was its last reader. Otherwise the original count stays live.
            if !ops.iter().any(|op| op.req.contains(&alias)) && !lp.body.outputs.contains(&(alias - base)) {
                ops.retain(|op| op.result != Some(alias));
            }
            ops.len()
        } else {
            ops.push(decrement);
            ops.len() - 1
        };
        for (j, &next) in lp.body.outputs.iter().enumerate() {
            if lp.omitted.contains(&j) { continue; }
            let (req, imms) = match lp.body.ops[next as usize] {
                LOp::Const(c) | LOp::Num(c) => (vec![IMM], vec![c]),
                _ => (vec![base + next], vec![]),
            };
            ops.push(Op { req, imms, commutes: false, result: Some(out[j]), tail: vec![], gas: 0, wit: None, places: vec![], more: vec![], call: None });
        }
        position.resize(values as usize, 0);
        for (i, &node) in places.inner[l].node.iter().enumerate() {
            position[base as usize + i] = node;
        }
        // What only the next turn reads, made by one instruction from what the
        // operations that stay put have computed by then.
        let mut moved = Vec::new();
        if descending.is_none() { moved.push((dec, 0)); }
        let movable = if descending.is_some() { 0 } else { dec };
        for at in 0..movable {
            let Some(result) = ops[at].result else { continue };
            let readers: Vec<usize> = (0..ops.len()).filter(|&j| j != at && ops[j].values().any(|v| v == result)).collect();
            // A load stays where it is written: before the stores after it.
            if ops[at].tail.len() != 1 || ops[at].tail == [0x51] || readers.len() != 1 || readers[0] <= dec {
                continue;
            }
            let made = |v: u32| (0..at).rev().find(|&j| ops[j].result == Some(v));
            let makers: Vec<usize> = ops[at].values().filter_map(made).collect();
            if makers.iter().any(|j| moved.iter().any(|(m, _)| m == j)) {
                continue;
            }
            moved.push((at, makers.iter().map(|&j| j + 1).max().unwrap_or(0)));
        }
        loops.push(LoopIds { ops, state, out, after, ctr, ctr2, spent, loaded, moved, pre, literals });
    }
    position.resize(values as usize, 0);

    let mut e = Emitter {
        low,
        opt,
        functions,
        inner: &places.inner,
        memory,
        nested,
        keeps_p: turn.is_some_and(|turn| turn.p.is_some()),
        numbers: &places.number,
        sites,
        rets: Vec::new(),
        calls: Vec::new(),
        body_opt,
        orient_turns: variant.orient_turns,
        in_body: false,
        turn: turn.is_some(),
        focused: turn.is_some_and(|t| t.focused),
        arrays: opt.array_base > 0,
        minus, delayed: HashMap::new(),
        compact: variant.compact && frame.is_none() && opt.array_base == 0,
        failure: None,
        position,
        p: b.p,
        ops,
        region,
        tables,
        data: Vec::new(),
        refs: Vec::new(),
        arms,
        pins,
        required: low.requires.iter().map(|(node, data)| (*node as usize, data.clone())).collect(),
        asks,
        asked: HashMap::new(),
        members,
        led,
        loose,
        together: variant.together,
        trace: vec![Vec::new()],
        turns: vec![0; loops.len()],
        offsets,
        pairs,
        paths: Vec::new(),
        shapes: shapes.to_vec(),
        loops,
        first,
        code: Vec::new(),
        fixups: Vec::new(),
        labels: Vec::new(),
        base,
        plan: Vec::new(),
        steps: 0,
        wit: Vec::new(),
        order,
        switches,
        chained,
        placed: Vec::new(),
        apart: Vec::new(),
        aside: Vec::new(),
        ways: Vec::new(),
        loops_at: Vec::new(),
        marks: Vec::new(),
        lead: Vec::new(),
        exit: None,
        leaves: HashMap::new(),
        known: HashMap::new(),
        left: Vec::new(),
        path: Vec::new(),
        shared: blocks.iter().map(|&(first, second)| (groups[first][0], groups[second][0])).collect(),
        scout: scout.map(|(l, tried)| (l, tried.to_vec())),
        scores: Vec::new(),
        mem: Vec::new(),
        mem_top: 0,
        inner_end: 0,
        pool,
        parked: turn.map_or_else(HashMap::new, |t| t.inherited.clone()),
        park_from,
        park_under: turn.map_or(0, |t| t.rest),
        local,
        under: turn.map_or(0, |t| t.p.unwrap_or(t.rest)),
    };
    let mut prologue = if e.switches.is_empty() { prologue } else { e.lead = prologue; Vec::new() };
    let mut need = vec![0u32; values as usize];
    for op in prologue.iter().chain(&e.lead).chain(&tail) {
        op.values().for_each(|v| need[v as usize] += 1);
    }
    e.reads(0, &mut need);
    if let Some(id) = minus {
        need[id as usize] += 1;
        // Move single-use calldata loads next to the loop using them.
        // This frees stack slots and can pay for PUSH0 NOT even at zero turns.
        for (l, lp) in low.loops.iter().enumerate().filter(|(_, lp)| lp.count.is_some()) {
            prologue.retain(|op| {
                if op.tail == [0x35] && op.result.is_some_and(|v| need[v as usize] == 1 && lp.init.contains(&v)) {
                    e.delayed.entry(l).or_default().push(op.clone());
                    return false;
                }
                true
            });
        }
    }
    // A loop body reads p from under its state on every turn: p is never spent.
    let turn_reduces = e.nested.iter().flatten().any(|(body, _)| reduces(&body.ops));
    if turn_reduces || e.loops.iter().any(|l| l.ops.iter().any(|op| op.values().any(|v| v == e.p))) {
        need[e.p as usize] += 1;
    }

    // Where the memory of its own that it touches ends: its tables, and
    // the hashes its calls write into.
    let table_end = if memory_top > fed_top || !fed.is_empty() { memory_top } else { 0 };
    let (mut memory, mut highest) = (0, 0);
    if let (Some(turn), Some((start, end))) = (turn, &frame) {
        e.steps = turn.steps;
        end.iter().for_each(|&v| need[v as usize] += 1);
        // What says the turn leaves: the body's own stop.
        if turn.guard.is_some() && leaving.is_none() {
            return Err("no exit for the stop comparison".into());
        }
        if let (Some(done), Some(mut exit)) = (low.stop_at, leaving) {
            exit.label = e.label();
            e.exit = Some(exit);
            e.leaves = match e.leaving(done) {
                Err(_) if turn.guard.is_none() && !e.number(done) => {
                    return emit_laid_as(low, places, original.0, base, spill, shapes, function, functions, original.1,
                        Variant { late_stop: true, ..variant }, Some(turn), scout);
                }
                result => result?,
            };
            if let Some(lt) = turn.guard {
                e.take_guard(lt, &mut need)?;
            }
            // What a side that leaves reads is kept until its branch.
            for (_, values) in e.leaves.values() {
                values.iter().filter(|&&v| !e.number(v)).for_each(|&v| need[v as usize] += 1);
            }
        }
        let at = e.run(&prologue, At { stack: start.clone(), cost: 0 }, &mut need)?;
        let at = if variant.late_stop {
            // Test the actual stop after computing all projections. The
            // continuing path has its ordinary predecessor. On the other
            // path replace it by zero before jumping to the common exit.
            let stop = low.stop_at.expect("late stop");
            let size = low.outputs.len();
            let depth = turn.order.iter().rev().position(|&j| j == size)
                .filter(|&i| i <= 16).ok_or("counter out of reach at late exit")?;
            let mut finish = end.clone();
            finish.push(stop);
            need[stop as usize] += 1;
            let mut at = e.region(0, at, &mut need, tail, Some(&finish))?;
            let label = e.label();
            let jump = e.label();
            e.exit = Some(Exit { label, layout: end.clone(), names: Vec::new(), zero: None });
            e.push_label(jump);
            e.cut(&format!("LEAVE {} 1", places.node[stop as usize]));
            let mark = e.marks.len();
            e.marks.push((e.code.len(), Mark::Side(0,0)));
            e.code.push(0x57);
            at.stack.pop();
            at.cost += 13;
            e.set_apart();
            e.place(jump);
            if depth != 0 { e.code.push(0x8f + depth as u8); }
            e.code.extend([0x50, 0x5f]);
            if depth != 0 { e.code.push(0x8f + depth as u8); }
            e.steps += if depth == 0 { 2 } else { 4 };
            e.push_label(label);
            e.code.push(0x56);
            e.steps += 1;
            e.cut("OUT");
            e.left.push((mark, true, at.cost + 16 + if depth == 0 { 0 } else { 6 }));
            e.rejoin();
            at
        } else { e.region(0, at, &mut need, tail, Some(end))? };
        if !(e.ways.is_empty() && e.data.is_empty()) {
            return Err("a turn with a branch has a table of its own".into());
        }
        // A way that leaves saves a call the rest of its turn, the test
        // the head would make after it, and the turn the model counts for
        // a loop's JUMPI taken and never passed again.
        for &(mark, taken, upto) in &e.left {
            let Some(less) = (2 * (at.cost + turn.head_gas) + 1).checked_sub(upto) else {
                if turn.guard.is_none() && low.stop_at.is_some_and(|s| !e.number(s)) && !variant.late_stop {
                    return emit_laid_as(low, places, original.0, base, spill, shapes, function, functions, original.1,
                        Variant { late_stop: true, ..variant }, Some(turn), scout);
                }
                return Err("a way out of a turn is dearer than two turns".into());
            };
            e.marks[mark].1 = if taken { Mark::Side(less, 0) } else { Mark::Side(0, less) };
        }
        let wit = e.wit.iter().flat_map(|id| [e.offsets.get(id), Some(id), e.pairs.get(id)]).flatten().map(|&id| e.position[id as usize].to_string()).collect();
        let scratch_end = e.inner_end.max(if e.mem_top > 0 { opt.kept_from + 32 * e.mem_top as usize } else { 0 });
        return Ok(Laid::Turn(Piece { scratch_end, loops_at: e.loops_at, code: e.code, placed: e.placed, fixups: e.fixups, calls: e.calls, marks: e.marks, apart: e.apart, labels: e.labels.len(), plan: e.plan, steps: e.steps, wit, cost: at.cost, exit: e.exit.map(|exit| exit.label) }));
    }
    let gas = match &frame {
        None => {
            for (&v, &addr) in &e.pool {
                e.code.extend(push_bytes(v));
                e.code.extend(push_bytes(U256::from(addr)));
                e.code.push(0x52);
                e.inner_end = e.inner_end.max(addr+32);
                e.steps += 3;
            }
            let init = 9 * e.pool.len() as u32;
            let at = e.run(&prologue, At { stack: vec![], cost: init }, &mut need)?;
            let at = e.region(0, at, &mut need, tail, None)?;
            let end = if opt.dynamic_return {
                // Adder.Kernel.DynamicReturn.check verifies the entire suffix.
                // END_DYNAMIC counts only the preceding ordinary instructions.
                let slots = low.outputs.len().checked_sub(3).ok_or("missing return descriptor")?;
                e.cut("END_DYNAMIC");
                e.code.extend([0x5f, 0x51, 0x80]);
                e.code.extend(push_bytes(U256::from(slots + 1)));
                e.code.extend([
                    0x90, 0x10, 0x02, 0x60, 5, 0x1b, 0x60, 32, // bounded head size
                    0x51, 0x60, 1, 0x60, 248, 0x1b, 0x60, 64, 0x51, 0x06, // n, off, head
                    0x5f, 0x83, 0x60, 96, 0x01, 0x82, 0x01, 0x52, // clear padding
                    0x80, 0x82, 0x84, 0x60, 96, 0x01, 0x37, // copy n bytes
                    0x90, 0x50, 0x60, 31, 0x01, 0x60, 5, 0x1c, 0x60, 5, 0x1b,
                    0x01, 0x60, 96, 0xf3, // RETURN(96, head + ceil32(n))
                ]);
                // Base opcode cost. Project selection measures copy and expansion in revm.
                121
            } else if opt.counted_return {
                // [n, payload ...] is a bounded response buffer. Never
                // let a malformed count return unrelated scratch data.
                if low.outputs.is_empty() { return Err("counted return requires a count".into()); }
                e.code.extend([0x5f, 0x51, 0x80]); // n, n
                e.code.extend(push_bytes(U256::from(low.outputs.len())));
                e.code.extend([0x90, 0x10, 0x02, 0x60, 5, 0x1b, 0x60, 32, 0xf3]);
                e.steps += 11;
                e.cut("COUNTED_RETURN");
                31
            } else {
                e.code.extend(push_bytes(U256::from(32 * low.outputs.len())));
                e.code.extend([0x5f, 0xf3]);
                e.steps += 3;
                e.cut("END");
                if low.outputs.is_empty() { 4 } else { 5 }
            };
            // Memory is paid for up to the highest byte the code touches:
            // the words returned, what it hashes, the values kept there,
            // the hashes calls write into, and the tables, the functions'
            // among them.
            let kept = if spill.is_empty() && e.mem_top == 0 { 0 } else { opt.kept_from + 32 * e.mem_top as usize };
            let fed_end = if fed.is_empty() { 0 } else { fed_top };
            let tables = functions.values().map(|function| function.built.table_end).max().unwrap_or(0).max(table_end);
            let top = (32 * low.outputs.len()).max(low.reach_without(&fed)).max(kept).max(e.inner_end).max(fed_end).max(tables)
                .max(if opt.rom_scratch == 0 { 0 } else { opt.rom_scratch + 32 });
            memory = memory_gas(top.div_ceil(32) as u64);
            highest = top;
            at.cost as u64 + end + memory
        }
        Some((start, end)) => {
            // The entry is a JUMPDEST; the last piece ends at the JUMP back.
            e.code.push(0x5b);
            e.steps = 1;
            end.iter().for_each(|&v| need[v as usize] += 1);
            let at = e.run(&prologue, At { stack: start.clone(), cost: 1 }, &mut need)?;
            let at = e.region(0, at, &mut need, tail, Some(end))?;
            e.cut("RET");
            e.code.push(0x56);
            at.cost as u64 + 8
        }
    };

    if let Some(label) = e.failure {
        e.place(label);
        e.code.extend([0x5f, 0x5f, 0xfd]);
    }
    e.gather_apart();
    // The gas at the turns expected: the mean over the counts around that
    // number, the same counts whatever the form, so that a form that takes
    // its loop several turns at a time is priced on as many steps as one
    // that does not. A loop whose count is the number shifted right takes
    // that many turns, one whose count is the number under a mask those.
    let turns_of = |count: u32, n: u64| -> i64 {
        let number = |id: u32| match low.ops[id as usize] {
            LOp::Num(c) | LOp::Const(c) => Some(c.saturating_to::<u64>()),
            _ => None,
        };
        let shifted = |by: u64| if by < 64 { n >> by } else { 0 };
        (match low.ops[count as usize] {
            LOp::Shr(by, _) => shifted(by as u64),
            LOp::ShrBy(by, _) => number(by).map_or(n, shifted),
            LOp::And(a, b) => number(a).or(number(b)).map_or(n, |mask| n & mask),
            _ => n,
        }) as i64
    };
    let half = opt.turns.min(8);
    let counts: Vec<u64> = if half == 0 { vec![opt.turns] } else { (opt.turns - half..opt.turns + half).collect() };
    let at = |n: u64| gas as i64 + low.loops.iter().enumerate().filter_map(|(l, lp)| lp.count.map(|count| (turns_of(count, n) - 1) * e.turns[l] as i64)).sum::<i64>();
    let gas_at = (counts.iter().map(|&n| at(n)).sum::<i64>() / counts.len() as i64).max(0) as u64;
    let mut jumps = e.rets;
    for (at, label) in e.fixups {
        let target = e.labels[label];
        e.code[at] = (target >> 8) as u8;
        e.code[at + 1] = target as u8;
        jumps.push(at);
    }
    for (at, base, to) in e.ways {
        let Some(Ok(offset)) = e.labels[to].checked_sub(e.labels[base]).map(u8::try_from) else {
            return Err("the sides of a chain of tests lie too far apart for a table of bytes".into());
        };
        e.code[at] = offset;
    }
    // The places a jump by a table leads to, within this code.
    let marks = e
        .marks
        .into_iter()
        .map(|(at, mark)| match mark {
            Mark::Ways(ways) => (at, Mark::Ways(ways.into_iter().map(|(label, less)| (e.labels[label] - e.base, less)).collect())),
            mark => (at, mark),
        })
        .collect();
    if private_window {
        memory_top = memory_top.max(e.inner_end);
        if e.mem_top > 0 { memory_top = memory_top.max(opt.kept_from + 32 * e.mem_top as usize); }
    }
    Ok(Laid::Whole(Structured { variant, shapes: shapes.to_vec(), objects: false, rom: Vec::new(), external_rom: Vec::new(), notes: Vec::new(), gas_at, code: e.code, gas, plan: e.plan, data: e.data, refs: e.refs, turns: e.turns, places: e.loops.iter().map(|ids| ids.ranges()).collect(), paths: e.paths, jumps, calls: e.calls, memory_end: memory_top, table_end, loops_at: e.loops_at, marks, memory, trace: e.trace.pop().expect("the kernel's steps"), top: highest, grows: false, scores: e.scores }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn early_literal_keeps_operand_order_and_dup_sources() {
        for op in [0x03, 0x04, 0x05, 0x06, 0x07, 0x10, 0x11, 0x12, 0x13, 0x1a, 0x1b, 0x1c, 0x1d] {
            // PUSH 7, DUP1, PUSH 2, ADD, PUSH 0x9003, SWAP1, op.
            let mut code = vec![
                0x60, 7, 0x80, 0x60, 2, 1, 0x61, 0x90, 3, 0x90, op, 0x5f, 0x52, 0x60, 32, 0x5f,
                0xf3,
            ];
            let before = evmrun::World::new(&code).call(&[]);
            assert_eq!(early_literals(&mut code, 2), 3);
            let after = evmrun::World::new(&code).call(&[]);
            assert_eq!(after.error, None);
            assert_eq!(before.output, after.output);
            assert_eq!(before.gas, after.gas + 3);
        }
        for prefix in [0x8f, 0x5b, 0x91] {
            let mut code = vec![prefix, 0x60, 2, 0x90, 0x06];
            assert_eq!(early_literals(&mut code, 0), 0);
        }
    }

    #[test]
    fn early_modulus_preserves_the_rom_reload() {
        for copy in [0x39, 0x3c] {
            let mut code = vec![copy, 0x61, 0, 32, 0x51, 0x60, 240, 0x1c, 0x60, 36, 0x35, 0x61, 48, 1, 0x91, 9];
            let before = code.clone();
            assert_eq!(early_literals(&mut code, 0), 0);
            assert_eq!(code, before);
        }
        // Bytes inside PUSH data must not create a false boundary.
        let mut code = vec![0x60, 0x39, 0x60, 32, 0x51, 0x60, 7, 0x90, 3];
        assert_eq!(early_literals(&mut code, 0), 3);
    }

    #[test]
    fn early_copies_cross_only_self_contained_expressions() {
        for (mut code, gas) in [
            (vec![0x60, 7, 0x60, 2, 0x81, 0x90, 3, 0x81, 0x90, 4], 6),
            (vec![0x60, 7, 0x60, 2, 0x80, 0x82, 0x91, 8], 3),
            (vec![0x60, 7, 0x60, 2, 0x81, 0x90, 0x60, 9, 0x91, 9], 3),
        ] {
            code.extend([0x5f, 0x52, 0x60, 32, 0x5f, 0xf3]);
            let before = evmrun::World::new(&code).call(&[]);
            assert_eq!(early_literals(&mut code, 2), gas);
            let after = evmrun::World::new(&code).call(&[]);
            assert_eq!(after.error, None);
            assert_eq!(before.output, after.output);
            assert_eq!(before.gas, after.gas + u64::from(gas));
        }
        for mut code in [vec![0x5f, 0x80, 0x90, 3], vec![0x5f, 0x5f, 0x81, 0x91, 8]] {
            assert_eq!(early_literals(&mut code, 0), 0);
        }
    }

    #[test]
    fn stride_needs_a_matching_shift_and_ordered_cases() {
        let graph = crate::graph::FGraph::over(U256::from(17));
        let mut low = crate::lower::lower(&graph, &[], None, false);
        low.ops = vec![LOp::Var(0), LOp::Num(U256::from(8)), LOp::ShrBy(1, 0),
            LOp::Num(U256::from(3)), LOp::And(2, 3), LOp::Num(U256::from(6)), LOp::ShrBy(5, 0)];
        let mut sw = Switch { sel: 4, links: vec![(0,0,0), (0,1,0), (0,2,0)],
            default: 0, table: 0, before: vec![] };
        let arms = [vec![], vec![0x60, 2], vec![0x60, 1, 1], vec![0x60, 3]];
        let extract = [0x81, 0x60, 8, 0x1c, 0x60, 3, 0x16];
        let (steps, witness, shift, mask) = stride_layout(&low, &sw, &arms, &extract).unwrap();
        assert_eq!((witness, shift, mask), (6, 6, 12));
        assert!(steps[1..].iter().all(|s| s.len() == 3));
        sw.links.swap(0, 1);
        assert!(stride_layout(&low, &sw, &arms, &extract).is_none());
        sw.links.swap(0, 1);
        low.ops.pop();
        assert!(stride_layout(&low, &sw, &arms, &extract).is_none());
    }

    #[test]
    fn stride_padding_changes_only_the_width_of_a_push() {
        assert_eq!(pad_step(&[0x5f,0x60,7,0x52], 6), Some(vec![0x5f,0x62,0,0,7,0x52]));
        assert_eq!(pad_step(&[0x5f], 2), None);
        assert_eq!(pad_step(&[0x60,7], 1), None);
        assert_eq!(pad_step(&[0x60,7], 34), None);
        assert_eq!(pad_step(&[0x61,0x60], 4), None);
    }

    #[test]
    fn cascading_preserves_each_witness_and_counts_fallthrough_destinations() {
        // Three paths that compute x, x + 2, and (x * 3) + 2.
        let code = [0x5b,0x61,0,0,0x56, 0x5b,0x60,2,1,0x61,0,0,0x56, 0x5b,0x60,3,2,0x60,2,1];
        let mut plan = ["CASE 0","SEG 3 : ","CASE 1","SEG 5 : 1","CASE 2","SEG 5 : 2 3"].map(str::to_owned);
        let arms = cascade_arms(&code, &[0,5,13], &[(2,7),(10,7)], 7, &mut plan).unwrap();
        assert_eq!(arms, [vec![], vec![0x60,2,1], vec![0x60,3,2]]);
        assert_eq!(plan[1], "SEG 1 : ");
        assert_eq!(plan[3], "SEG 4 : 1");
        assert_eq!(plan[5], "SEG 7 : 2 3");
    }

    #[test]
    fn cascade_rejects_push_data_control_flow_and_other_exits_atomically() {
        let original = ["CASE 0","SEG 4 : 1","CASE 1","SEG 3 : 2"].map(str::to_owned);
        let mut plan = original.clone();
        for prefix in [0x60, 0x56, 0x58, 0x5b] {
            let code = [0x5b,1,0x61,0,0,0x56,0x5b,prefix,1];
            assert!(cascade_arms(&code, &[0,6], &[(3,7)], 7, &mut plan).is_none());
            assert_eq!(plan, original);
        }
        let code = [0x5b,1,0x61,0,0,0x56,0x5b,2,1];
        assert!(cascade_arms(&code, &[0,6], &[(3,6)], 7, &mut plan).is_none());
        assert_eq!(plan, original);
    }

    #[test]
    fn cascade_swaps_two_live_words_without_a_second_jump() {
        let (low, words, _) = laid("W 0\nW 32\nW 64\nT 0 1 2\nT 0 2 1\nO 3 4\n");
        let opt = Options { cascade: true, ..Options::default() };
        let built = emit_structured(&low, &words.places, &opt, 0).unwrap();
        assert_eq!(count_of(&built.code, 0x57), 1);
        assert_eq!(count_of(&built.code, 0x56), 0);
        assert!(built.plan.iter().any(|line| line == "SEG 0 : "));
    }

    #[test]
    fn cascade_stages_only_registers_and_respects_dependencies() {
        let call = Op { req: vec![IMM, 0, 1, 3, 2], imms: vec![U256::from(32u32)],
            commutes: false, result: None, tail: vec![0x56], gas: 8, wit: None,
            places: vec![], more: vec![], call: Some(0) };
        let read = |v, result| Op { req: vec![v], imms: vec![], tail: vec![0x35],
            result: Some(result), call: None, ..call.clone() };
        let mut ops = [call.clone(), read(0, 2), read(1, 3), call.clone(), call.clone()];
        let stage = |ops: &[Op]| stage_calls(ops, &mut vec![2; 4]);
        let trial = stage(&ops).unwrap();
        assert_eq!(trial[6].req, [4, 5, 6, 3, 2]);
        assert_eq!((trial[4].result, trial[5].result), (Some(3), Some(2)));
        ops[2].req = vec![2];
        assert_eq!(stage(&ops).unwrap()[4].result, Some(2));
        ops[3].places = vec![Some(64)];
        assert!(stage(&ops).is_none());
    }

    #[test]
    fn pin_reuses_only_immediate_operands_and_preserves_witnesses() {
        let wide = U256::from(u64::MAX);
        let op = Op {
            req: vec![IMM, 0, IMM | 1], imms: vec![wide, wide], commutes: false,
            result: Some(1), tail: vec![0x08], gas: 8, wit: Some(5),
            places: vec![None, Some(32)], more: vec![], call: None,
        };
        assert!(pinned(std::slice::from_ref(&op), 3).is_none());
        let (trial, count) = pinned(&[op.clone(), op], 3).unwrap();
        assert_eq!(count, 2);
        assert_eq!(trial.len(), 3);
        assert_eq!(trial[0].tail, push_bytes(wide));
        assert_eq!(trial[0].result, Some(3));
        assert_eq!(trial[0].wit, None);
        for use_op in &trial[1..] {
            assert_eq!(use_op.req, [3, 0, IMM | 1]);
            assert_eq!(use_op.wit, Some(5));
        }
    }

    #[test]
    fn hot_prices_extra_nested_trips_and_respects_the_runtime_limit() {
        let (_, _, mut code) = laid(summing(false));
        let opt = Options { hot: true, turns: 4, runs: 10, ..Options::default() };
        code.plan = ["LOOP 1", "LOOP 2", "BODY 3", "BODY 4"].map(str::to_owned).to_vec();
        code.loops_at = vec![(2, 10), (8, 50)];
        let bytes = code.linked().len();
        assert_eq!(code.hot_cost(&opt), (false, 200 * bytes as u128 + 10 * (code.gas as u128 + 270), bytes));
        code.code.resize(crate::pack::CODE_LIMIT + 1, 1);
        assert!(code.hot_cost(&opt).0);
    }

    #[test]
    fn only_dominating_spills_stay_parked_below_the_transient_area() {
        let mut state = State { stack: vec![], mem: vec![(2, 0), (3, 1), (4, 2)], top: 3, cost: 0, code: None };
        let mut bytes = vec![];
        let mut stack = vec![];
        // Slot 1 holds p, and slot 2 overflows into the transient area.
        finish_spills(&mut state, &mut stack, &mut bytes, 1, 32, 96, 3);
        assert_eq!(state.mem, [(2, 0)]);
        assert_eq!(stack, [3, 4]);
        assert_eq!(bytes, [0x60, 64, 0x51, 0x90, 0x60, 96, 0x51, 0x90]);
        assert_eq!(state.cost, 18);
        // No reservation on an arm. Slot zero must return to the stack.
        bytes.clear();
        finish_spills(&mut state, &mut stack, &mut bytes, 0, 96, 96, 3);
        assert_eq!(bytes, [0x60, 96, 0x51]);
        assert!(state.mem.is_empty());
    }

    #[test]
    fn caller_parking_requires_stack_only_callees() {
        assert!(stack_only_code(&[0x5b, 0x61, 0x51, 0x52, 0x90, 0x01, 0x56]));
        for op in [0x20, 0x39, 0x51, 0x52, 0x5e, 0xfa, 0xff, 0x61] {
            assert!(!stack_only_code(&[0x60, 0x42, op, 0x56]));
        }
    }

    /// The next number below `below` of a fixed sequence.
    fn next(seed: &mut u64, below: u64) -> u32 {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        (*seed % below) as u32
    }

    /// A few steps over six tests and three requirements: branches, some
    /// with steps inside them down to `depth`, and requirements.
    fn steps(seed: &mut u64, depth: usize) -> Vec<Step> {
        let mut steps = Vec::new();
        for _ in 0..next(seed, 5) {
            let inside = |seed: &mut u64| if depth > 0 && next(seed, 3) == 0 { self::steps(seed, depth - 1) } else { Vec::new() };
            steps.push(match next(seed, 4) {
                0 => Step::Revert { asked: next(seed, 3) as usize, upto: next(seed, 200), tail: next(seed, 50) },
                _ => Step::Fork { test: next(seed, 6), less: (next(seed, 20), next(seed, 20)), taken: inside(seed), other: inside(seed) },
            });
        }
        steps
    }

    #[test]
    fn only_failures_can_spend_the_revert_allowance() {
        let trace = |upto| [Step::Revert { asked: 0, upto, tail: 4 }];
        let old = trace(20);
        let compare = |gas, upto, allowance| {
            none_dearer((gas, &trace(upto)), (100, &old), &HashSet::new(), allowance)
        };
        assert!(compare(99, 36, 16));
        assert!(!compare(99, 37, 16));
        assert!(!compare(100, 21, 0));
        assert!(!compare(101, 19, 16));
    }

    #[test]
    fn tests_counted_apart_give_the_answer_of_the_walk() {
        // Arrange: pairs of traces, the second's costlier path dearer by
        // up to 60, so that some pairs have a way that is dearer and some
        // have none.
        let mut seed = 0x2545f4914f6cdd1d;
        let pairs: Vec<(Vec<Step>, Vec<Step>, i64)> = (0..4000).map(|_| (steps(&mut seed, 2), steps(&mut seed, 2), next(&mut seed, 60) as i64)).collect();

        // Act: each pair compared with its bare tests counted apart, and
        // with every test walked both ways.
        let answers: Vec<(bool, bool, usize)> = pairs
            .iter()
            .map(|(new, old, more)| {
                let mut tests = HashMap::new();
                bare(new, &mut tests);
                bare(old, &mut tests);
                let alone: HashSet<u32> = tests.into_iter().filter(|&(_, bare)| bare).map(|(test, _)| test).collect();
                (none_dearer((1000, new), (1000 + more, old), &alone, 16), none_dearer((1000, new), (1000 + more, old), &HashSet::new(), 16), alone.len())
            })
            .collect();

        // Assert: the same answer for every pair, with both answers and
        // tests counted apart among them.
        assert!(answers.iter().all(|(apart, walked, _)| apart == walked));
        assert!(answers.iter().filter(|(_, walked, alone)| *walked && *alone > 0).count() > 100);
        assert!(answers.iter().filter(|(_, walked, alone)| !*walked && *alone > 0).count() > 100);
    }

    /// A kernel's text lowered and laid out as `adder lean` does its shared
    /// copy: what was lowered, the kernel of words and the code.
    fn laid(text: &str) -> (Lowered, crate::words::Words, Structured) {
        laid_with_stops(text, true)
    }

    fn laid_with_stops(text: &str, stops: bool) -> (Lowered, crate::words::Words, Structured) {
        use crate::words::{words, AtOnce, Shared};
        let source = crate::graph::parse(text);
        let shared = Shared::with_stops(&source.graph, &source.outputs, &source.bodies, &source.requires, true, AtOnce::Nowhere, stops).expect("a copy that is laid out");
        let low = crate::lower::lower_structured(&shared.graph, &shared.outputs, &shared.bodies, &shared.requires);
        let words = words(&source.graph, &source.outputs, &source.bodies, &source.requires, &source.ran, &shared, &low).unwrap();
        let built = emit_structured(&low, &words.places, &Options::default(), 0).unwrap();
        (low, words, built)
    }

    /// A turn adds n to a sum and takes one from n. With `ends` it stops
    /// at n = 0 and requires the sum not to wrap.
    fn summing(ends: bool) -> &'static str {
        if ends {
            "B\nWV 0\nWV 1\nZ 1\nwadd 0 1\nS 3 0\nZ 4\nU 1\nT 2 6 5\nU 1\nwsub 1 8\nT 2 0 3\nT 2 1 9\nQ 7:01\nstop 2\nN 10 11\nW 4\nW 36\nU 20\nWL 0 2 0 0 1\nO 3\nQ ran:3\n"
        } else {
            "B\nWV 0\nWV 1\nwadd 0 1\nU 1\nwsub 1 3\nN 2 4\nW 4\nW 36\nU 20\nWL 0 2 0 0 1\nO 3\n"
        }
    }

    #[test]
    fn break_and_revert_do_not_read_the_remaining_words() {
        // Scan up to n words, stopping on zero and rejecting x >= 128.
        // An unreachable suffix must cost no loop iterations.
        let (_, _, built) = laid("B\nWV 0\nWV 1\nWV 2\nwsub 1 2\nU 1\nwadd 3 4\nU 4\nU 20\nwmul 7 5\nwadd 6 8\nread 9\nZ 10\nwadd 0 10\nU 1\nU 0\nT 11 13 14\nT 11 0 12\nU 1\nU 80\nS 10 18\nZ 19\nZ 20\nT 11 17 21\nQ 22:42\nstop 15\nN 16 1\nW 4\nU 101\nS 0 1\nW 4\nW 4\nU 0\nWL 0 3 0 5 4\nWL 0 3 1 5 4\nO 6\nQ 2 ran:6\n");
        let world = evmrun::World::new(&built.linked());
        let run = |n: usize, at: usize, value: u8| {
            let mut data = vec![0; 36 + 32 * n];
            data[35] = n as u8;
            for i in 0..n {
                data[67 + 32*i] = if i == at { value } else { 1 };
            }
            world.profile(&data)
        };
        let (_, empty) = run(0, 0, 0);
        let header = empty.ops["CALLDATALOAD"].1;
        for at in [0, 7, 15, 16] {
            for value in [0, 128] {
                let (out, trace) = run(16, at, value);
                assert_eq!(trace.ops["CALLDATALOAD"].1, header + (at+1).min(16) as u64);
                if at < 16 && value == 128 {
                    assert!(out.reverted);
                    assert_eq!(out.output, [0x42]);
                } else {
                    assert!(out.error.is_none());
                    assert_eq!(out.output, U256::from(at).to_be_bytes::<32>());
                }
                if at < 16 {
                    assert_eq!(out.gas, run(64, at, value).0.gas);
                }
            }
        }
    }

    #[test]
    fn single_contract_schedules_a_literal_before_the_expression() {
        let (_, _, built) = laid("W 4\nU 7\nwsub 0 1\nO 2\n");
        assert_eq!(count_of(&built.code, 0x90), 0);
        let mut data = [0; 36];
        data[35] = 10;
        assert_eq!(evmrun::World::new(&built.linked()).call(&data).output[31], 3);
    }

    #[test]
    fn bounded_turn_prices_counter_decrements_by_literal_trips() {
        let source = summing(true).replace("U 1\nwsub 1 8", &format!("U {:x}\nwadd 1 8", U256::MAX));
        let pushes = |count: &str| {
            let (low, words, _) = laid(&source.replace("U 20", count));
            let opt = Options { runs: 200, turns: 1, max_moves: 3, places: 14, array_base: 4096, ..Options::default() };
            let built = emit_with(&low, &words.places, &opt, 0, &[], &[Shape::plain(2)], None,
                &BTreeMap::new(), 128, Variant::default(), None).unwrap();
            count_of(&built.code, 0x7f)
        };
        assert_eq!(pushes("U 1"), 0);
        assert!(pushes("U 20") > 0);
    }

    #[test]
    fn nested_focus_prefers_inner_loops_and_skips_function_frames() {
        let (mut low, _, _) = laid(summing(false));
        let mut outer = low.loops[0].clone();
        outer.number = 3;
        outer.body = low.clone();
        low.loops = vec![outer.clone(), outer];
        low.loops[1].count = None;
        low.loops[1].number = 4;
        let mut slots = [usize::MAX; 3];
        focus_loops(&low, &mut slots);
        assert_eq!(slots, [0, 3, usize::MAX]);
    }

    #[test]
    fn strict_search_spends_work_only_in_selected_bodies() {
        use crate::codegen::{worked, HOT_LEFT, HOT_WORK};
        let (low, words, _) = laid(summing(false));
        let remaining = |id| {
            let opt = Options { shapes: false, beam: 3, max_moves: 3, again: 0,
                hot_bodies: [id, usize::MAX, usize::MAX], ..Options::default() };
            worked(|| {
                emit_structured(&low, &words.places, &opt, 0).unwrap();
                HOT_LEFT.with(|left| left.get())
            }).0
        };
        assert_eq!(remaining(1), HOT_WORK);
        assert!(remaining(0) < HOT_WORK);
    }

    #[test]
    fn a_reverse_scan_reuses_only_the_unit_decrement() {
        let text = "B\nWV 0\nWV 1\nU 1\nwsub 1 2\nwadd 0 3\nN 4\nW 4\nW 36\nWL 0 1 0 0\nO 2\n";
        for (source, expected) in [(text.to_string(), 0), (text.replace("U 1", "U 2"), 1)] {
            let (low, words, _) = laid(&source);
            let opt = Options { shapes: false, align_turns: true, fuse_count: true, ..Options::default() };
            let built = emit_structured(&low, &words.places, &opt, 0).unwrap();
            assert_eq!(count_of(&built.code, 0x03), expected);
            assert_eq!(count_of(&built.code, 0x57), 1);
        }
    }

    #[test]
    fn a_turn_is_priced_in_a_layout_at_what_the_kernel_built_in_it_gives() {
        for ends in [false, true] {
            // Arrange: a loop whose turn is a straight line, and one whose
            // turn branches; every layout of its state.
            let (low, words, _) = laid(summing(ends));
            let (opt, none) = (Options::default(), BTreeMap::new());
            let memory = 32 * low.outputs.len().max(low.scratch_without(&[]));
            let all = Shape::all(low.loops[0].init.len());
            let build = |shape: &Shape, scout| emit_with(&low, &words.places, &opt, 0, &[], std::slice::from_ref(shape), None, &none, memory, Variant::default(), scout);

            // Act: a turn priced in each, where the loop lies in the
            // plain build.
            let priced = build(&Shape::plain(low.loops[0].init.len()), Some((0, &all[..]))).ok().expect("the plain build").scores;

            // Assert: the price is the turn of the kernel built so, and
            // some layout has one.
            assert_eq!(priced.len(), all.len());
            assert!(priced.iter().any(|turn| turn.is_some()));
            for (shape, turn) in all.iter().zip(&priced) {
                if let (Some(turn), Ok(built)) = (turn, build(shape, None)) {
                    assert_eq!(built.turns[0], *turn);
                }
            }
        }
    }

    /// A word that is `v * v` where word 0 of the call is not zero, and
    /// else where word 0x20 is not; `v + 1` where both are zero: two
    /// tests whose taken sides are one value. With `asks`, the kernel
    /// requires `v` to be below word 0x60 where either test is taken.
    fn two_tests(asks: bool) -> String {
        let value = "W 0\nW 32\nW 64\nU 1\nwmul 2 2\nwadd 2 3\nT 1 4 5\nT 0 4 6\n";
        if asks { format!("{value}W 96\nS 2 8\nT 1 9 3\nT 0 9 10\nO 7\nQ 11\n") } else { format!("{value}O 7\n") }
    }

    #[test]
    fn two_tests_with_one_value_on_their_taken_sides_lead_to_one_block() {
        // Arrange, Act
        let (_, _, built) = laid(&two_tests(false));

        // Assert: the product is computed once, past the first test and
        // not before it, and the second test's taken side goes on into
        // the first's.
        assert_eq!(count_of(&built.code, 0x02), 1);
        assert_eq!(count_of(&built.code, 0x57), 2);
        assert!(first_of(&built.code, 0x57) < first_of(&built.code, 0x02));
        assert_eq!(built.plan.iter().filter(|line| *line == "INTO").count(), 1);
    }

    #[test]
    fn a_requirement_in_a_block_two_tests_lead_to_is_tested_once_at_one_price() {
        // Arrange: the choices of one test laid out as one branch, so
        // that the sides test the requirement.
        let (low, words, _) = laid(&two_tests(true));
        let memory = 32 * low.outputs.len().max(low.scratch_without(&[]));

        // Act
        let built = emit_with(&low, &words.places, &Options::default(), 0, &[], &[], None, &BTreeMap::new(), memory, Variant { together: true, shared: true, settled: true, ..Variant::default() }, None);
        let built = built.map_err(|why| panic!("{why}")).ok().expect("a build");

        // Assert: the comparison and its REVERT lie once in the code,
        // past the first test; the call that fails it has one mark, and
        // the steps say the same gas up to it by either test.
        assert!(built.plan.iter().any(|line| line == "INTO"));
        assert_eq!(built.plan.iter().filter(|line| *line == "INTO").count(), built.plan.iter().filter(|line| *line == "BLOCK").count());
        assert_eq!(count_of(&built.code, 0x11), 1);
        assert_eq!(count_of(&built.code, 0xfd), 1);
        assert!(first_of(&built.code, 0x57) < first_of(&built.code, 0x11));
        assert_eq!(built.marks.iter().filter(|(_, mark)| matches!(mark, Mark::Revert(..))).count(), 1);
        let upto = |steps: &[Step]| steps.iter().find_map(|step| if let Step::Revert { upto, .. } = step { Some(*upto) } else { None });
        let first = built.trace.iter().find_map(|step| match step {
            Step::Fork { taken, other, .. } if upto(taken).is_some() => Some((taken, other)),
            _ => None,
        });
        let Some((taken, other)) = first else { panic!("no branch whose taken side requires") };
        let Some(Step::Fork { taken: block, .. }) = other.last() else { panic!("no second test") };
        assert_eq!(upto(taken), upto(block));
    }

    #[test]
    fn a_test_of_two_that_must_both_hold_leads_to_one_block_where_either_fails() {
        // Arrange: an array of n entries; where word 0x20 is below n
        // and the entry there is word 0x40, that word, and else the
        // square of word 0x60 more than it.
        let text = "W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 32\nS 5 0\naget 4 5\nW 64\nE 7 8\nD 6 9\nW 96\nwmul 11 11\nwadd 12 8\nT 10 8 13\nO 14\nQ 2\n";

        // Act
        let (_, _, built) = laid(text);

        // Assert: the square is computed at one place, which the first
        // test jumps to and the second's taken side goes on into.
        assert_eq!(count_of(&built.code, 0x02), 1);
        assert_eq!(built.plan.iter().filter(|line| *line == "INTO").count(), 1);
        assert_eq!(built.plan.iter().filter(|line| *line == "BLOCK").count(), 1);
    }

    /// How many of the code's bytes are the opcode, outside what a PUSH
    /// carries.
    fn count_of(code: &[u8], opcode: u8) -> usize {
        let (mut at, mut count) = (0, 0);
        while at < code.len() {
            count += (code[at] == opcode) as usize;
            at += if (0x60..=0x7f).contains(&code[at]) { code[at] as usize - 0x5e } else { 1 };
        }
        count
    }

    #[test]
    fn consecutive_indices_share_one_scaled_word() {
        let text = "U 20\nU 0\nanew 0 1\nW 4\nU f\nD 3 4\naget 2 5\nU 1\nwadd 5 7\naget 2 8\nwadd 6 9\nO 10\n";
        let (_, _, built) = laid(text);
        assert_eq!(count_of(&built.code, 0x1b), 1);
        assert_eq!(count_of(&built.code, 0x51), 2);
        assert!(built.code.windows(3).any(|w| w == [0x60, 32, 0x01]));
    }

    #[test]
    fn reversed_words_share_the_stores_and_the_hash() {
        let text = "U 4\nU 0\nanew 0 1\naget 2 1\nW 4\nW 36\nkeccak 3 4\nkeccak 4 3\nT 5 6 7\nO 8\n";
        let (_, _, built) = laid(text);
        assert_eq!(count_of(&built.code, 0x20), 1);
        assert_eq!(count_of(&built.code, 0x56), 0);
        assert!(built.code.windows(3).any(|w| w == [0x57, 0x90, 0x5b]));
    }

    #[test]
    fn sibling_tables_are_initialized_separately_in_one_range() {
        let text = "B\nV 0\nK 3 1 0 1 2 3\nA 0 1\nN 2\nB\nV 0\nK 1 1 4 5\nM 0 1\nN 2\nI 4\nW 36\nL 0 1 0 0\nL 1 1 0 2\nO 3\n";
        let (_, _, built) = laid(text);
        assert_eq!(count_of(&built.code, 0x39), 2);
        assert_eq!(built.table_end, 32 * (1 + 4));
    }

    #[test]
    fn a_pass_through_is_live_only_if_observed() {
        let text = "B\nWV 0\nWV 1\nU 1\nwadd 0 2\nN 3 1\nW 4\nW 36\nU 20\nWL 0 2 0 0 1\nWL 0 2 1 0 1\nO 3\n";
        let (mut low, _, _) = laid(text);
        assert!(strip_frames(&mut low));
        assert_eq!(low.loops[0].omitted, [1]);
        let (mut both, _, _) = laid(&text.replace("O 3", "O 3 4"));
        assert!(!strip_frames(&mut both));
    }

    #[test]
    fn literal_reads_copy_one_big_endian_entry_at_each_width() {
        for width in [1usize, 2, 4, 8, 16, 32] {
            // One byte more than the preceding width forces rounding up.
            let last = (U256::ONE << (4 * width)) | U256::ONE;
            let (_, _, built) = laid(&format!("W 4\nalit 1 {last:x}\naget 1 0\nO 2\n"));
            let code = built.linked();
            let data = &code[built.code.len()..];
            assert_eq!(data.len(), 2 * width);
            assert_eq!(&data[..width], &U256::ONE.to_be_bytes::<32>()[32 - width..]);
            assert_eq!(&data[width..], &last.to_be_bytes::<32>()[32 - width..]);
            assert_eq!(count_of(&built.code, 0x39), 1);
            assert_eq!(count_of(&built.code, 0x10), 1);
            assert_eq!(count_of(&built.code, 0x1c), usize::from(width != 32));
        }
    }

    #[test]
    fn external_tables_share_one_pinned_image_and_preserve_zero_suffixes() {
        let (low, words, _) = laid("W 4\nW 36\nalit 1 2\nalit 102 300\naget 2 0\naget 3 1\naget 2 1\nO 4 5 6\n");
        let opt = Options { external_rom: true, ..Options::default() };
        let built = emit_structured(&low, &words.places, &opt, 0).unwrap();
        let code = built.linked();
        assert_eq!(count_of(&code, 0x3c), 3);
        assert_eq!(count_of(&code, 0x39), 0);
        assert_eq!(built.external_rom, [0, 1, 2, 1, 2, 3, 0]);
        let mut world = evmrun::World::new(&code);
        let init = crate::pack::init_code(&built.external_rom).unwrap();
        assert_eq!(world.create(&[0; 32], &init).unwrap().code, built.external_rom);
        for (i, j, expected) in [(0, 1, [1, 0x300, 2]), (2, 0, [0, 0x102, 1]), (255, 2, [0; 3])] {
            let mut input = [0; 68];
            input[35] = i;
            input[67] = j;
            let out = world.call(&input);
            assert_eq!(out.output, expected.map(|x| U256::from(x).to_be_bytes::<32>()).concat());
        }
    }

    #[test]
    fn selector_entries_share_a_literal_and_both_read_from_after_the_code() {
        let (_, _, part) = laid("W 4\nalit 1 2\nU 1\nD 2 0\naget 1 3\nO 4\n");
        assert_eq!(count_of(&part.code, 0x10), 0);
        let n = part.code.len();
        let both = link(part.code.repeat(2), &[(0, &part), (n, &part)]);
        assert_eq!(&both[2*n..], &[1, 2]);
        let at = part.rom[0].1[0];
        for i in [at, n + at] {
            assert_eq!(u16::from_be_bytes([both[i], both[i+1]]) as usize, 2*n);
        }
    }

    #[test]
    fn an_empty_table_needs_no_codecopy_even_with_a_variable_index() {
        let (_, _, built) = laid("W 4\nalit\naget 1 0\nO 2\n");
        assert_eq!(count_of(&built.code, 0x39), 0);
        assert_eq!(built.code, built.linked());
    }

    #[test]
    fn reloaded_turn_words_can_be_reordered_only_with_reachable_swaps() {
        let start: Vec<_> = (0..17).collect();
        let goal: Vec<_> = start.iter().rev().copied().collect();
        let (stack, gas, moves) = restore_order(&start, &goal).unwrap();
        assert_eq!(stack, goal);
        assert_eq!(gas, moves.len() as u32 * 3);
        let mut copy = start;
        for op in moves { copy.swap(16, 16 - (op - 0x8f) as usize); }
        assert_eq!(copy, goal);
        copy.push(17);
        assert!(restore_order(&copy, &(0..18).collect::<Vec<_>>()).is_none());
    }

    #[test]
    fn cycles_place_reachable_words_and_refuse_invalid_targets() {
        let mut start: Vec<_> = (0..6).collect();
        let mut goals = vec![];
        permutations(&mut start, 0, &mut goals);
        for goal in goals {
            let goal: Vec<u32> = goal.into_iter().map(|v| v as u32).collect();
            let (stack, gas, moves) = cycle_order(&[0,1,2,3,4,5], &goal).unwrap();
            assert_eq!(gas, moves.len() as u32 * 3);
            let mut replay = [0,1,2,3,4,5];
            for op in moves { replay.swap(5, 5 - (op - 0x8f) as usize); }
            assert_eq!(stack, goal);
            assert_eq!(replay.as_slice(), goal);
        }
        let mut wide: Vec<_> = (0..18).collect();
        let goal = wide.clone();
        wide[1..].rotate_right(1);
        let (_, gas, _) = cycle_order(&wide, &goal).unwrap();
        assert_eq!(gas, 16 * 3);
        assert!(gas < restore_order(&wide, &goal).unwrap().1);
        wide.swap(0, 1);
        assert!(cycle_order(&wide, &goal).is_none());
        assert!(cycle_order(&[1,1], &[2,1]).is_none());
        assert!(cycle_order(&[1,2], &[1]).is_none());
        assert!(cycle_order(&[0,1,0], &[1,0,0]).is_some());
    }

    /// n words of the call into an array, and its entry 1 returned.
    const FILL: &str = "B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU 20\nwmul 4 3\nread 5\naset 2 3 6\nAN 7\nN 0\nW 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nXL 0 0 a 0 0 | 4\nU 1\naget 5 6\n";

    #[test]
    fn literal_entries_fold_the_prefix_and_index_into_the_memory_instruction() {
        let text = "U 9\nU 0\nanew 0 1\nU a\nanew 3 1\nU 3\nW 4\naset 4 5 6\naget 7 5\naget 2 5\nwadd 8 9\nO 10\n";
        let (low, words, _) = laid(text);
        let opt = Options { static_entries: true, places: 16, ..Options::default() };
        let built = emit_structured(&low, &words.places, &opt, 0).unwrap();
        let code = built.linked();
        let base: usize = built.plan[0].strip_prefix("REGIONS ").unwrap().parse().unwrap();
        // Only the second allocation and the sum of the two loads add.
        assert_eq!(count_of(&code, 0x01), 2);
        for (index, opcode) in [(3, 0x51), (12, 0x51), (12, 0x52)] {
            let mut bytes = push_bytes(U256::from(base + 32 * index));
            bytes.push(opcode);
            assert!(code.windows(bytes.len()).any(|w| w == bytes), "{code:02x?}");
        }
    }

    #[test]
    fn each_array_base_gets_an_adjacent_literal_without_spill_traffic() {
        for (index, push_add) in [("0", &[0x5f, 1][..]), ("3", &[0x60, 0x60, 1]), ("8", &[0x61, 1, 0, 1])] {
            let text = format!("U 9\nU 0\nanew 0 1\nU a\nanew 3 1\nU {index}\naget 2 5\naget 4 5\nwadd 6 7\nO 8\n");
            let (low, words, _) = laid(&text);
            let opt = Options { immediate_offsets: true, places: 16, ..Options::default() };
            let built = emit_structured(&low, &words.places, &opt, 0).unwrap();
            let code = built.linked();
            assert_eq!(code.windows(push_add.len()).filter(|w| *w == push_add).count(), 2, "{code:02x?}");
            // Only the array loads and the return store remain.
            assert_eq!((count_of(&code, 0x51), count_of(&code, 0x52)), (2, 1));
        }
    }

    #[test]
    fn an_array_lies_past_the_code_s_own_memory_and_word_0_is_kept() {
        // Arrange
        let text = format!("{FILL}O 7\nQ 2\n");

        // Act
        let (_, _, built) = laid(&text);

        // Assert: a store a turn and the read, then the result stored
        // for the return; the array past word 0, its base pushed; and a
        // model that says memory is as long as the call says.
        let code = built.linked();
        assert_eq!((count_of(&code, 0x52), count_of(&code, 0x51)), (2, 1));
        assert!(built.grows && built.memory_end >= 32);
        let base = [0x60, built.memory_end.div_ceil(32) as u8 * 32];
        assert!(code.windows(2).any(|pair| pair == base));
        assert!(built.model().lines().any(|line| line == "grows"));
    }

    #[test]
    fn a_kernel_that_keeps_an_array_hashes_words_past_word_0() {
        // Arrange: the entry and the hash of the count, added.
        let text = format!("{FILL}keccak 0\nwadd 7 8\nO 9\nQ 2\n");
        let source = crate::graph::parse(&text);
        let shared = crate::words::Shared::of(&source.graph, &source.outputs, &source.bodies, &source.requires, true, crate::words::AtOnce::Nowhere).expect("a copy that is laid out");
        let low = crate::lower::lower_structured(&shared.graph, &shared.outputs, &shared.bodies, &shared.requires);
        let words = crate::words::words(&source.graph, &source.outputs, &source.bodies, &source.requires, &source.ran, &shared, &low).unwrap();

        // Act
        let built = emit_structured(&low, &words.places, &Options::default(), 0);

        // Assert: the word hashed is stored at 32 and hashed from there,
        // so that word 0 stays the 0 a read past an array's end finds.
        let built = built.expect("a kernel that is laid out");
        assert!(built.code.windows(5).any(|at| at == [0x60, 0x20, 0x60, 0x20, 0x20]));
    }

    #[test]
    fn a_turn_that_stops_and_requires_leaves_and_reverts_inside_the_loop() {
        // Arrange
        let text = summing(true);

        // Act
        let (low, words, built) = laid(text);

        // Assert: the stop and the requirement are tests of the turn, one
        // JUMPI each beside the loop's own, and the model has the revert.
        let body = &low.loops[0].body;
        assert!(body.stop_at.is_some());
        assert_eq!(body.requires.len(), 1);
        let line = |head: &str| built.plan.iter().filter(|line| line.starts_with(head)).count();
        assert_eq!((line("LEAVES stop"), line("REQUIRE"), line("REVERT")), (1, 1, 1));
        assert_eq!(count_of(&built.linked(), 0x57), 3);
        assert_eq!(built.model().lines().filter(|line| line.starts_with("revert")).count(), 1);
        // The kernel of words says the same of its body, and asks the loop.
        let has = |head: &str| words.graph.lines().any(|line| line.starts_with(head));
        assert!(has("stop ") && has("Q ran:"));
        assert!(words.graph.lines().any(|line| line.starts_with("Q ") && line.ends_with(":01")));
        assert!(words.facts.lines().any(|line| line.starts_with("S ")));
    }

    #[test]
    fn nested_turns_relocate_both_tests_and_the_inner_revert() {
        // The outer turn keeps its own count while the inner adds one
        // per turn, failing at zero. Both Q lines name a loop result.
        let text = "B\nWV 0\nU 1\nwadd 0 1\nQ 0:42\nN 2\n\
                    B\nWV 0\nWV 1\nWL 0 1 0 0\nQ ran:2\nN 2 1\n\
                    W 4\nW 36\nW 68\nWL 1 0 0 1 2\nO 3\nQ ran:3\n";
        let (_, words, built) = laid(text);
        let code = built.linked();
        assert_eq!(words.graph.lines().filter(|l| l.starts_with("Q ran:")).count(), 2);
        assert_eq!(built.loops_at.len(), 2);
        assert!(built.loops_at.iter().all(|&(pc, gas)| code[pc] == 0x57 && gas > 0));
        let tests: Vec<_> = built.marks.iter().filter(|(_, m)| matches!(m, Mark::Revert(..))).collect();
        assert_eq!(tests.len(), 1);
        assert_eq!(code[tests[0].0], 0x57);
        assert!(tests[0].0 < built.loops_at[0].0 && built.loops_at[0].0 < built.loops_at[1].0);
    }

    #[test]
    fn a_nested_failure_cannot_silently_pass_another_check() {
        use crate::words::{AtOnce, Shared};
        let p = crate::graph::parse("B\nWV 0\nQ 0:42\nN 0\n\
            B\nWV 0\nWL 0 0 0 0\nQ 0:41 ran:1\nN 1\n\
            W 4\nWL 1 0 0 0\nO 1\nQ ran:1\n");
        let copy = Shared::with_stops(&p.graph, &p.outputs, &p.bodies, &p.requires, true, AtOnce::Nowhere, true);
        let copy = copy.unwrap();
        assert_eq!(copy.bodies[1].ran, [(1, 1)]);
    }

    const SHIFT: &str = "B\nWV 0\nWV 1\nU 0\nU 1\nAV 0\nwsub 0 3\naget 4 5\nS 2 0\nZ 7\nS 1 6\nZ 9\nor 8 10\naset 4 0 6\nZ 11\naite 13 12 4\nT 11 3 2\nT 11 0 5\nstop 15\nAN 14\nN 16 1\nW 0\nU 100000000\nS 0 1\nU 0\nU 1\nS 3 0\nwsub 0 4\nanew 0 3\nW 20\nXL 0 0 a 0 6 8 | 7\naget 9 3\nO 10\nQ 2 5\n";

    #[test]
    fn a_stop_that_is_an_or_leaves_at_each_side_and_reads_past_the_first() {
        // Arrange: a turn that moves entry j - 1 to entry j and stops
        // where j is 0 or the entry is not above a key; n entries, n
        // above 0, from j = n - 1.
        let text = SHIFT;

        // Act
        let (_, _, built) = laid_with_stops(text, false);

        // Assert: two ways out; before the first only the test of j is
        // made, a single comparison, and the read comes after it.
        let leaves: Vec<&String> = built.plan.iter().filter(|line| line.starts_with("LEAVE ")).collect();
        assert_eq!(leaves.len(), 2);
        let made = |line: &str| line.split(" : ").nth(1).map_or(0, |nodes| nodes.split_whitespace().count());
        assert_eq!(made(leaves[0]), 1);
        assert!(made(leaves[1]) > 2);
        assert_eq!(built.plan.iter().filter(|line| line.starts_with("OUT")).count(), 2);
    }

    #[test]
    fn the_first_stop_replaces_the_counter_and_the_other_still_leaves() {
        // Arrange, Act
        let (_, _, counted) = laid_with_stops(SHIFT, false);
        let (_, words, guarded) = laid(SHIFT);

        // Assert: one fewer conditional jump, an LT at the head instead
        // of the DUP, the other exit still inside the turn.
        assert!(words.facts.lines().any(|line| line.starts_with("BZ ")));
        assert!(guarded.plan.iter().any(|line| line.starts_with("GUARD ")));
        assert_eq!(guarded.plan.iter().filter(|line| line.starts_with("LEAVE ")).count(), 1);
        assert_eq!(count_of(&guarded.linked(), 0x57) + 1, count_of(&counted.linked(), 0x57));
        assert!(guarded.turns[0] < counted.turns[0]);
    }

    #[test]
    fn a_short_count_or_a_stop_that_updates_the_state_keeps_the_counter() {
        // Arrange: the count can be too small, or the first exit
        // changes the key even when j is zero.
        for text in [SHIFT.replace("XL 0 0 a", "XL 0 3 a"), SHIFT.replace("N 16 1", "N 16 3")] {
            // Act
            let (_, _, guarded) = laid(&text);

            // Assert
            assert!(!guarded.plan.iter().any(|line| line.starts_with("GUARD ")));
            assert_eq!(guarded.linked(), laid_with_stops(&text, false).2.linked());
        }
    }

    #[test]
    fn the_stop_replaces_only_a_test_before_which_nothing_can_fail() {
        // Arrange: advance i from zero to n, requiring entry i to be
        // nonzero. A second body requires i itself at the stop.
        let text = "B\nWV 0\nWV 1\nAV 0\nU 1\nS 0 1\nZ 4\naget 2 0\nwadd 0 3\nT 5 0 7\nT 5 3 6\nU 0\nT 5 3 10\nQ 9:01\nstop 11\nAN 2\nN 8 1\nW 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nXL 0 0 w 0 3 0 | 4\nO 5\nQ 2 ran:5\n";

        // Act
        let (_, _, guarded) = laid(text);
        let (_, _, counted) = laid(&text.replace("T 5 3 6", "T 5 0 6"));

        // Assert
        assert!(guarded.plan.iter().any(|line| line.starts_with("GUARD ")));
        assert!(!guarded.plan.iter().any(|line| line.starts_with("LEAVE")));
        assert_eq!(guarded.model().lines().filter(|line| line.starts_with("revert")).count(), 2);
        assert!(!counted.plan.iter().any(|line| line.starts_with("GUARD ")));
    }

    /// The first place of an opcode in a code, past the data of pushes.
    fn first_of(code: &[u8], opcode: u8) -> Option<usize> {
        let mut at = 0;
        while at < code.len() {
            if code[at] == opcode {
                return Some(at);
            }
            at += if (0x60..=0x7f).contains(&code[at]) { code[at] as usize - 0x5e } else { 1 };
        }
        None
    }

    #[test]
    fn a_read_only_its_side_s_test_shows_is_laid_inside_that_side_with_no_test() {
        // Arrange: an array of n entries; a choice on word 0x20 of the
        // call being below n and the entry there being word 0x40.
        let text = "W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\nS 5 0\naget 4 5\nW 40\nE 7 8\nD 6 9\nT 10 8 3\nO 11\nQ 2\n";

        // Act
        let (low, _, built) = laid(text);

        // Assert: the read is held to the test of the index, no product
        // masks its address, and its MLOAD comes after a JUMPI: the
        // branch on the first side of the AND.
        assert_eq!(low.held.len(), 1);
        assert_eq!(count_of(&built.code, 0x02), 0);
        assert_eq!(count_of(&built.code, 0x51), 1);
        assert!(first_of(&built.code, 0x57) < first_of(&built.code, 0x51));
    }

    #[test]
    fn empty_arm_jumps_to_the_join_on_the_unmodified_word() {
        // The bit mask can produce 2. Only the branch choice is reversed.
        let (_, _, built) = laid("W 4\nW 36\nU 2\nD 1 2\nZ 3\nU 3\nwmul 0 5\nT 4 6 0\nO 7\n");
        assert_eq!(count_of(&built.code, 0x15), 0);
        assert_eq!(count_of(&built.code, 0x56), 0);
        assert_eq!(count_of(&built.code, 0x57), 1);
        assert!(built.plan.iter().any(|line| line.trim_end() == "SEG 0 :"));
    }

    #[test]
    fn countdown_reuses_the_word_under_the_loop_state() {
        // A Merkle fold with a root read only after the last turn.
        let body = "B\nWV 0\nWV 1\nread 1\nS 2 0\nT 3 2 0\nT 3 0 2\nkeccak 4 5\nU 20\nwadd 1 7\nN 6 8\n";
        let main = "W 4\nW 36\nW 68\nU 4\nwadd 0 3\nU 20\nwadd 4 5\nread 4\nWL 0 7 0 2 6\nWL 0 7 1 2 6\nE 8 1\nO 10\n";
        let (_, _, built) = laid(&format!("{body}{main}"));
        assert!(built.hoisted());
        assert!(built.code.starts_with(&[0x5f, 0x19]));
        assert_eq!(count_of(&built.code, 0x7f), 0);
    }

    #[test]
    fn an_exclusive_hash_can_pass_a_read_but_not_a_write() {
        use crate::graph::{FGraph, FNode};
        let mut graph = FGraph::default();
        let base = graph.node(FNode::Word(0));
        let len = graph.node(FNode::Word(32));
        let hash = graph.node(FNode::HashMem(base, len));
        let read = graph.node(FNode::MLoad(base));
        let choice = graph.node(FNode::Ite(len, hash, read));
        let mut low = crate::lower::lower_structured(&graph, &[choice, read], &[], &[]);
        let side = |low: &Lowered| {
            let all = reach(low, &[]);
            let (regions, arms) = sides(low, &all, &[vec![low.outputs[0] as usize]], &[]);
            settled(low, &all, regions, &arms, false, true)[low.at(hash).unwrap() as usize]
        };
        assert_eq!(side(&low), 1);
        low.ops[low.outputs[1] as usize] = LOp::MStore(base, len, base);
        assert_eq!(side(&low), 0);
    }

    #[test]
    fn adjacent_zero_requirements_share_only_empty_failures() {
        let checks = "value\nZ 0\nsize\nU 24\nS 2 3\nZ 4\nW 4\nZ 6\nU 1\nO 8\nQ 1 5 7\n";
        let (_, _, built) = laid(checks);
        assert!(built.plan.iter().any(|line| line.starts_with("BOTH ")));
        assert_eq!(count_of(&built.code, 0xfd), 1);
        assert_eq!(count_of(&built.code, 0x57), 2);
        let (_, _, payload) = laid(&checks.replace("Q 1 ", "Q 1:ab "));
        assert!(!payload.plan.iter().any(|line| line.starts_with("BOTH ")));
        assert_eq!(count_of(&payload.code, 0xfd), 2);
    }

    #[test]
    fn a_held_read_stays_on_its_side_past_a_read_but_not_a_store() {
        // Arrange: only the taken side reads the first entry. The second
        // read, also an output, occurs between that read and the branch.
        use crate::graph::{FGraph, FNode};
        let mut graph = FGraph::default();
        let a = graph.node(FNode::Word(0));
        let b = graph.node(FNode::Word(32));
        let first = graph.node(FNode::MLoad(a));
        let second = graph.node(FNode::MLoad(b));
        let choice = graph.node(FNode::Ite(b, first, second));
        graph.held.insert(first, vec![(b, true)]);
        let mut low = crate::lower::lower_structured(&graph, &[choice, second], &[], &[]);
        let side = |low: &Lowered| {
            let all = reach(low, &[]);
            let (regions, arms) = sides(low, &all, &[vec![low.outputs[0] as usize]], &[]);
            settled(low, &all, regions, &arms, false, false)[low.at(first).unwrap() as usize]
        };

        // Act
        let across_read = side(&low);
        low.ops[low.outputs[1] as usize] = LOp::MStore(b, a, a);
        let across_store = side(&low);

        // Assert
        assert_eq!(across_read, 1);
        assert_eq!(across_store, 0);
    }

    #[test]
    fn a_held_read_is_not_laid_where_its_test_is_not_known() {
        // Arrange: the same kernel, lowered, and its one held read said
        // to wait on a test no branch of the code is on.
        use crate::words::{words, AtOnce, Shared};
        let source = crate::graph::parse("W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\nS 5 0\naget 4 5\nW 40\nE 7 8\nD 6 9\nT 10 8 3\nO 11\nQ 2\n");
        let shared = Shared::of(&source.graph, &source.outputs, &source.bodies, &source.requires, true, AtOnce::Nowhere).expect("a copy that is laid out");
        let mut low = crate::lower::lower_structured(&shared.graph, &shared.outputs, &shared.bodies, &shared.requires);
        let words = words(&source.graph, &source.outputs, &source.bodies, &source.requires, &source.ran, &shared, &low).unwrap();
        let other = low.ops.iter().position(|op| matches!(op, LOp::Eq(..))).expect("the second side's test") as u32;
        low.held.values_mut().for_each(|tests| *tests = vec![(other, true)]);

        // Act
        let built = emit_structured(&low, &words.places, &Options::default(), 0);

        // Assert
        assert!(built.is_err_and(|why| why.contains("no test of its index")));
    }

    #[test]
    fn where_a_turn_s_requirement_is_written_does_not_change_its_code() {
        // Arrange: the same turn, what it requires written after what it
        // leaves, as a reader of a function writes it.
        let late = "B\nWV 0\nWV 1\nZ 1\nwadd 0 1\nU 1\nwsub 1 4\nT 2 0 3\nT 2 1 5\nS 3 0\nZ 8\nU 1\nT 2 10 9\nQ 11:01\nstop 2\nN 6 7\nW 4\nW 36\nU 20\nWL 0 2 0 0 1\nO 3\nQ ran:3\n";

        // Act
        let ((_, _, first), (_, _, second)) = (laid(summing(true)), laid(late));

        // Assert
        assert_eq!(first.linked(), second.linked());
    }

    #[test]
    fn a_stop_that_is_a_choice_of_numbers_is_the_test_it_chooses_on() {
        // Arrange: the same turn, its stop 1 where n is 0 and 0 elsewhere.
        let chosen = "B\nWV 0\nWV 1\nZ 1\nwadd 0 1\nS 3 0\nZ 4\nU 1\nT 2 6 5\nU 1\nwsub 1 8\nT 2 0 3\nT 2 1 9\nU 1\nU 0\nT 2 12 13\nQ 7:01\nstop 14\nN 10 11\nW 4\nW 36\nU 20\nWL 0 2 0 0 1\nO 3\nQ ran:3\n";

        // Act
        let ((_, _, first), (_, _, second)) = (laid(summing(true)), laid(chosen));

        // Assert: the choice is never made.
        assert_eq!(first.linked(), second.linked());
    }

    #[test]
    fn a_turn_whose_stop_is_zero_requires_and_has_no_way_out() {
        // Arrange: the turn requires the sum not to wrap and never stops,
        // its stop the number 0, as a `for` with a `throw` alone is read.
        let text = "B\nWV 0\nWV 1\nwadd 0 1\nS 2 0\nZ 3\nU 1\nwsub 1 5\nU 0\nQ 4:01\nstop 7\nN 2 6\nW 4\nW 36\nU 20\nWL 0 2 0 0 1\nO 3\nQ ran:3\n";

        // Act
        let (low, _, built) = laid(text);

        // Assert: the requirement's JUMPI and the loop's, and no exit.
        assert!(low.loops[0].body.stop_at.is_some());
        let line = |head: &str| built.plan.iter().filter(|line| line.starts_with(head)).count();
        assert_eq!((line("LEAVES"), line("REQUIRE"), line("REVERT")), (0, 1, 1));
        assert_eq!(count_of(&built.linked(), 0x57), 2);
    }

    #[test]
    fn a_turn_that_neither_stops_nor_requires_is_laid_out_as_before() {
        // Arrange
        let text = summing(false);

        // Act
        let (low, words, built) = laid(text);

        // Assert: one JUMPI, the loop's, and nothing of a stop anywhere.
        assert!(low.loops[0].body.stop_at.is_none());
        assert!(!built.plan.iter().any(|line| line.starts_with("LEAVES") || line.starts_with("REVERT")));
        assert_eq!(count_of(&built.linked(), 0x57), 1);
        assert!(!words.graph.lines().any(|line| line.starts_with("stop ") || line.starts_with("Q ")));
        assert!(!words.facts.lines().any(|line| line.starts_with("S ") || line.starts_with("Q ")));
    }

    #[test]
    fn a_loop_that_may_fail_and_that_nothing_reads_is_refused() {
        // Arrange: the loop's result is asked to have run and not returned.
        use crate::words::{words, AtOnce, Shared};
        let text = summing(true).replace("O 3\n", "O 0\n");
        let source = crate::graph::parse(&text);
        let shared = Shared::of(&source.graph, &source.outputs, &source.bodies, &source.requires, true, AtOnce::Nowhere).expect("a copy that is laid out");
        let low = crate::lower::lower_structured(&shared.graph, &shared.outputs, &shared.bodies, &shared.requires);

        // Act
        let refused = words(&source.graph, &source.outputs, &source.bodies, &source.requires, &source.ran, &shared, &low);

        // Assert
        assert!(refused.is_err_and(|why| why.contains("nothing reads")));
    }
}
