//! Gas by frame, over every contract that a call ran.
//!
//! A frame is a stretch of one contract's code with a name: a function that
//! the linker laid out, or all of a code whose functions nobody named. Its
//! exclusive gas is what its own instructions cost, a call's overhead among
//! them, and its inclusive gas adds what it called. An offset means nothing
//! without its contract, so everything here is keyed by both.

use crate::Profile;
use revm::bytecode::opcode::OpCode;
use revm::primitives::{Address, U256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;

#[derive(Clone, Debug, PartialEq)]
pub struct Frame {
    pub code: Address,
    /// Its first byte. It ends where the next frame of the code starts.
    pub start: usize,
    pub name: String,
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Spent {
    pub entries: u64,
    pub exclusive: u64,
    pub inclusive: u64,
}

impl Spent {
    pub fn add(&mut self, other: Spent, times: u64) {
        self.entries += other.entries * times;
        self.exclusive += other.exclusive * times;
        self.inclusive += other.inclusive * times;
    }
}

/// What the instruction at one offset of one contract cost, over its runs.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct At {
    pub op: u8,
    pub runs: u64,
    pub exclusive: u64,
    /// With the gas of the contracts that it called.
    pub inclusive: u64,
}

struct Open {
    frame: usize,
    depth: usize,
    /// The gas of the trace before it was entered.
    before: u64,
}

impl Profile {
    /// Each instruction that ran, by contract and offset.
    pub fn by_offset(&self) -> Offsets {
        let mut found = Offsets::new();
        // The calls that are open: where each was made, and the gas before.
        let (mut open, mut spent, mut last): (Vec<(Address, usize, u64)>, u64, Option<(Address, usize)>) = (vec![], 0, None);
        for (range, call) in self.stretches() {
            while open.len() + 1 > call.depth {
                let Some((code, pc, before)) = open.pop() else { break };
                found.entry((code, pc)).or_default().inclusive += spent - before;
            }
            if let Some((code, pc)) = last.filter(|_| open.len() + 1 < call.depth) {
                open.push((code, pc, spent));
            }
            for &(pc, op, gas) in &self.steps[range] {
                let at = found.entry((call.code, pc)).or_default();
                at.op = op;
                at.runs += 1;
                at.exclusive += gas;
                at.inclusive += gas;
                spent += gas;
                last = Some((call.code, pc));
            }
        }
        for (code, pc, before) in open {
            found.entry((code, pc)).or_default().inclusive += spent - before;
        }
        found
    }

    /// What each frame of `map` spent, and each contract that ran and has no
    /// frame there, as one. The exclusive gas adds up to that of the trace.
    pub fn by_frame(&self, map: &[Frame]) -> Vec<(Frame, Spent)> {
        let frames = self.known(map);
        let mut total = vec![Spent::default(); frames.len()];
        self.follow(&frames, |open, event| match event {
            Event::Entered => total[open.last().expect("a frame").frame].entries += 1,
            Event::Spent(gas) => total[open.last().expect("a frame").frame].exclusive += gas,
            // A frame that a call entered again counts once, for the outer one.
            Event::Left(done, spent) => if open.iter().all(|o| o.frame != done.frame) {
                total[done.frame].inclusive += spent - done.before;
            },
        });
        frames.into_iter().zip(total).collect()
    }

    /// The frames as they called each other, each after its caller and one
    /// level below it. What a caller calls again adds to the same row.
    pub fn tree(&self, map: &[Frame]) -> Vec<(usize, Frame, Spent)> {
        struct Node { frame: usize, spent: Spent, calls: Vec<usize> }
        let frames = self.known(map);
        // The first is no frame: it holds the outermost ones.
        let mut nodes = vec![Node { frame: usize::MAX, spent: Spent::default(), calls: vec![] }];
        let mut way = vec![0];
        self.follow(&frames, |open, event| match event {
            Event::Entered => {
                let (frame, caller) = (open.last().expect("a frame").frame, *way.last().expect("the root"));
                let known = nodes[caller].calls.iter().copied().find(|&n| nodes[n].frame == frame);
                let node = known.unwrap_or_else(|| {
                    nodes.push(Node { frame, spent: Spent::default(), calls: vec![] });
                    let new = nodes.len() - 1;
                    nodes[caller].calls.push(new);
                    new
                });
                nodes[node].spent.entries += 1;
                way.push(node);
            }
            Event::Spent(gas) => nodes[*way.last().expect("a frame")].spent.exclusive += gas,
            Event::Left(done, spent) => nodes[way.pop().expect("a frame")].spent.inclusive += spent - done.before,
        });
        let (mut rows, mut work) = (vec![], vec![(0, 0)]);
        while let Some((node, depth)) = work.pop() {
            if node > 0 {
                rows.push((depth - 1, frames[nodes[node].frame].clone(), nodes[node].spent));
            }
            work.extend(nodes[node].calls.iter().rev().map(|&n| (n, depth + 1)));
        }
        rows
    }

    /// `map` with each contract that ran and has no frame there, as one.
    fn known(&self, map: &[Frame]) -> Vec<Frame> {
        let mut frames = map.to_vec();
        let known: BTreeSet<_> = map.iter().filter(|f| f.start == 0).map(|f| f.code).collect();
        let ran: BTreeSet<_> = self.calls.iter().map(|c| c.code).collect();
        frames.extend(ran.difference(&known).map(|&code| Frame { code, start: 0, name: "-".into() }));
        frames
    }

    /// Say when a frame is entered and left, and what each step costs. `on`
    /// sees the frames that are open then, the innermost last.
    fn follow(&self, frames: &[Frame], mut on: impl FnMut(&[Open], Event)) {
        let mut starts: HashMap<Address, Vec<(usize, usize)>> = HashMap::new();
        for (i, frame) in frames.iter().enumerate() {
            starts.entry(frame.code).or_default().push((frame.start, i));
        }
        starts.values_mut().for_each(|rows| rows.sort_unstable());
        let (mut open, mut spent): (Vec<Open>, u64) = (vec![], 0);
        for (range, call) in self.stretches() {
            let rows = &starts[&call.code];
            close(&mut open, spent, &mut on, |o| o.depth > call.depth);
            for &(pc, _, gas) in &self.steps[range] {
                let (start, frame) = rows[rows.partition_point(|r| r.0 <= pc) - 1];
                let here = |o: &Open| o.depth == call.depth;
                if !open.last().is_some_and(|o| here(o) && o.frame == frame) {
                    if open.iter().any(|o| here(o) && o.frame == frame) {
                        // Back in a frame that called: what it called is over.
                        close(&mut open, spent, &mut on, |o| o.frame != frame);
                    } else if pc == start || !open.last().is_some_and(here) {
                        open.push(Open { frame, depth: call.depth, before: spent });
                        on(&open, Event::Entered);
                    }
                    // Else it jumped into a tail that lies in another frame,
                    // and the gas is still that of the frame that jumped.
                }
                on(&open, Event::Spent(gas));
                spent += gas;
            }
        }
        close(&mut open, spent, &mut on, |_| true);
    }

    /// The steps between two changes of the running call, with that call.
    fn stretches(&self) -> impl Iterator<Item = (std::ops::Range<usize>, &crate::Running)> {
        self.calls.iter().enumerate().map(|(i, call)| {
            let end = self.calls.get(i + 1).map_or(self.steps.len(), |next| next.step);
            (call.step..end, call)
        })
    }
}

enum Event {
    Entered,
    Spent(u64),
    /// The frame that ended, and the gas of the trace until then.
    Left(Open, u64),
}

/// End the innermost frames while `over` holds.
fn close(open: &mut Vec<Open>, spent: u64, on: &mut impl FnMut(&[Open], Event), over: impl Fn(&Open) -> bool) {
    while open.last().is_some_and(&over) {
        let done = open.pop().expect("an open frame");
        on(open, Event::Left(done, spent));
    }
}

/// What a test guards, by what the code reverts with where it fails.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Guard {
    /// Panic(0x32): the index of an array.
    Bounds,
    /// Panic(0x11) or Panic(0x12): checked arithmetic.
    Overflow,
    /// Any other revert: a requirement, the selector, the call's value.
    Check,
}

/// How many tests of each kind a frame has.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Guards {
    pub bounds: usize,
    pub overflow: usize,
    pub check: usize,
}

impl Guards {
    pub fn count(&mut self, guard: Guard) {
        *match guard {
            Guard::Bounds => &mut self.bounds,
            Guard::Overflow => &mut self.overflow,
            Guard::Check => &mut self.check,
        } += 1;
    }
}

/// The instructions of `code`: offset, opcode, immediate.
pub fn instructions(code: &[u8]) -> Vec<(usize, u8, &[u8])> {
    let (mut found, mut pc) = (vec![], 0);
    while pc < code.len() {
        let n = usize::from(code[pc].saturating_sub(0x5f)) * usize::from((0x60..=0x7f).contains(&code[pc]));
        let end = code.len().min(pc + 1 + n);
        found.push((pc, code[pc], &code[pc + 1..end]));
        pc = end;
    }
    found
}

/// The JUMPIs of `code` with a side that does nothing but revert. Data in the
/// code is not read as code: a jump target counts where reached code pushes it.
pub fn guards(code: &[u8]) -> BTreeMap<usize, Guard> {
    let all = instructions(code);
    let place: HashMap<usize, usize> = all.iter().enumerate().map(|(i, row)| (row.0, i)).collect();
    let mut reached = vec![false; all.len()];
    let mut work = vec![0];
    let mut leaders = BTreeSet::from([0]);
    while let Some(mut i) = work.pop() {
        while i < all.len() && !std::mem::replace(&mut reached[i], true) {
            let (_, op, imm) = all[i];
            let target = usize::try_from(U256::from_be_slice(imm)).ok().and_then(|t| place.get(&t));
            if let Some(&t) = target.filter(|&&t| !imm.is_empty() && all[t].1 == 0x5b) {
                leaders.insert(t);
                work.push(t);
            }
            if matches!(op, 0x00 | 0x56 | 0xf3 | 0xfd..=0xff) {
                break;
            }
            i += 1;
            if op == 0x57 {
                leaders.insert(i);
            }
        }
    }
    let mut found = BTreeMap::new();
    for (i, &(pc, op, _)) in all.iter().enumerate() {
        if op != 0x57 || !reached[i] {
            continue;
        }
        let from = *leaders.range(..=i).next_back().expect("the code's start");
        let mut state = Tail::default();
        for &(_, op, imm) in &all[from..i] {
            state.step(code, op, imm);
        }
        let taken = state.pop().and_then(|t| place.get(&usize::try_from(t).ok()?).copied());
        state.pop();
        let sides = taken.into_iter().chain((i + 1 < all.len()).then_some(i + 1));
        if let Some(guard) = sides.filter_map(|side| state.clone().reverts(code, &all, &place, side)).next() {
            found.insert(pc, guard);
        }
    }
    found
}

/// What is known of the stack and of memory on the way to a revert.
#[derive(Clone, Default)]
struct Tail {
    stack: Vec<Option<U256>>,
    memory: BTreeMap<usize, Option<u8>>,
}

impl Tail {
    /// A word that lies below what was seen is not known.
    fn pop(&mut self) -> Option<U256> {
        self.stack.pop().flatten()
    }

    fn near(value: Option<U256>) -> Option<usize> {
        usize::try_from(value?).ok().filter(|&n| n < 1 << 16)
    }

    fn write(&mut self, at: Option<U256>, bytes: impl IntoIterator<Item = Option<u8>>) {
        match Self::near(at) {
            Some(at) => self.memory.extend(bytes.into_iter().enumerate().map(|(i, b)| (at + i, b))),
            None => self.memory.clear(),
        }
    }

    fn step(&mut self, code: &[u8], op: u8, imm: &[u8]) {
        let deep = |stack: &mut Vec<Option<U256>>, n: usize| {
            while stack.len() < n {
                stack.insert(0, None);
            }
        };
        match op {
            0x5f..=0x7f => self.stack.push(Some(U256::from_be_slice(imm))),
            0x80..=0x8f => {
                let n = usize::from(op - 0x7f);
                deep(&mut self.stack, n);
                self.stack.push(self.stack[self.stack.len() - n]);
            }
            0x90..=0x9f => {
                let n = usize::from(op - 0x8f);
                deep(&mut self.stack, n + 1);
                let top = self.stack.len() - 1;
                self.stack.swap(top, top - n);
            }
            0x01 | 0x03 | 0x17 | 0x1b => {
                let (a, b) = (self.pop(), self.pop());
                self.stack.push(a.zip(b).map(|(a, b)| match op {
                    0x01 => a.wrapping_add(b),
                    0x03 => a.wrapping_sub(b),
                    0x17 => a | b,
                    _ => usize::try_from(a).map_or(U256::ZERO, |n| if n < 256 { b << n } else { U256::ZERO }),
                }));
            }
            0x52 => {
                let (at, value) = (self.pop(), self.pop());
                let bytes = value.map(|v| v.to_be_bytes::<32>());
                self.write(at, (0..32).map(|i| bytes.map(|b| b[i])));
            }
            0x53 => {
                let (at, value) = (self.pop(), self.pop());
                self.write(at, [value.map(|v| v.byte(0))]);
            }
            0x39 => {
                let (to, from, len) = (self.pop(), self.pop(), self.pop());
                match Self::near(from).zip(Self::near(len)) {
                    Some((from, len)) => self.write(to, (from..from + len).map(|i| Some(code.get(i).copied().unwrap_or(0)))),
                    None => self.memory.clear(),
                }
            }
            _ => {
                let io = OpCode::new(op).map_or((0, 0), |op| (op.info().inputs(), op.info().outputs()));
                for _ in 0..io.0 {
                    self.pop();
                }
                self.stack.extend((0..io.1).map(|_| None));
                // A copy or a call may have written anywhere.
                if matches!(op, 0x37 | 0x3c | 0x3e | 0x5e | 0xf0..=0xfa) {
                    self.memory.clear();
                }
            }
        }
    }

    /// What the code from instruction `at` reverts with, if it runs straight
    /// to a revert.
    fn reverts(mut self, code: &[u8], all: &[(usize, u8, &[u8])], place: &HashMap<usize, usize>, mut at: usize) -> Option<Guard> {
        for _ in 0..256 {
            let &(_, op, imm) = all.get(at)?;
            match op {
                0xfe => return Some(Guard::Check),
                0xfd => {
                    let from = Self::near(self.pop());
                    let byte = |i: usize| self.memory.get(&(from? + i)).copied().flatten();
                    let panic = [0x4e, 0x48, 0x7b, 0x71].iter().enumerate().all(|(i, &b)| byte(i) == Some(b));
                    return Some(match byte(35).filter(|_| panic) {
                        Some(0x32) => Guard::Bounds,
                        Some(0x11 | 0x12) => Guard::Overflow,
                        _ => Guard::Check,
                    });
                }
                0x00 | 0x57 | 0xf3 | 0xff => return None,
                0x56 => at = *place.get(&usize::try_from(self.pop()?).ok()?)?,
                _ => {
                    self.step(code, op, imm);
                    at += 1;
                }
            }
        }
        None
    }
}

/// One line of a report.
struct Row<'a> {
    contract: &'a str,
    frame: &'a str,
    spent: Spent,
    guards: Guards,
    /// How often a test of the frame ran.
    tests: u64,
}

impl fmt::Display for Row<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self { contract, frame, spent, guards, tests } = self;
        write!(
            f,
            "{contract} · {frame} · {} entries · {} exclusive gas · {} inclusive gas · guards {} bounds, {} overflow, {} check ({tests} run)",
            spent.entries, spent.exclusive, spent.inclusive, guards.bounds, guards.overflow, guards.check
        )
    }
}

/// What `Profile::by_offset` finds.
pub type Offsets = BTreeMap<(Address, usize), At>;

/// Every contract that a call can run, cut into its frames.
pub struct Contracts<'a> {
    /// The address, the name and the code of each.
    all: Vec<(Address, String, &'a [u8])>,
    pub frames: Vec<Frame>,
    /// Of each frame. A caller may add guards that no branch makes.
    pub guards: Vec<Guards>,
    /// The offsets of the tests.
    tests: BTreeSet<(Address, usize)>,
}

impl<'a> Contracts<'a> {
    /// `frames` has one at offset 0 of each contract.
    pub fn new(all: Vec<(Address, String, &'a [u8])>, frames: Vec<Frame>) -> Self {
        let mut guards = vec![Guards::default(); frames.len()];
        let mut tests = BTreeSet::new();
        for &(at, _, code) in &all {
            for (pc, guard) in self::guards(code) {
                tests.insert((at, pc));
                if let Some(i) = holding(&frames, at, pc) {
                    guards[i].count(guard);
                }
            }
        }
        Self { all, frames, guards, tests }
    }

    fn named(&self, at: Address) -> Option<&(Address, String, &'a [u8])> {
        self.all.iter().find(|c| c.0 == at)
    }

    /// One line for each frame that was entered. `spent` is by frame.
    pub fn rows(&self, spent: &[Spent], ran: &Offsets) -> Vec<String> {
        let mut tests = vec![0; self.frames.len()];
        for &(at, pc) in &self.tests {
            if let (Some(i), Some(row)) = (holding(&self.frames, at, pc), ran.get(&(at, pc))) {
                tests[i] += row.runs;
            }
        }
        let entered = self.frames.iter().enumerate().filter(|&(i, _)| spent[i].entries > 0);
        entered
            .map(|(i, frame)| {
                let contract = self.named(frame.code).map_or("-", |c| &c.1);
                Row { contract, frame: &frame.name, spent: spent[i], guards: self.guards[i], tests: tests[i] }.to_string()
            })
            .collect()
    }

    /// The instructions of the frames called `name`, or of all that ran.
    pub fn listing(&self, name: Option<&str>, spent: &[Spent], ran: &Offsets) -> Result<String, String> {
        let mut text = String::new();
        for (i, frame) in self.frames.iter().enumerate() {
            if name.map_or(spent[i].entries == 0, |name| name != frame.name) {
                continue;
            }
            let Some((_, contract, code)) = self.named(frame.code) else { continue };
            let end = self.frames.iter().filter(|f| f.code == frame.code && f.start > frame.start).map(|f| f.start).min();
            text += &format!("{contract} · {} · at 0x{}\n", frame.name, crate::to_hex(frame.code.as_slice()));
            text += &listing(frame.code, code, frame.start..end.unwrap_or(code.len()), ran);
        }
        if text.is_empty() {
            let known: BTreeSet<_> = self.frames.iter().map(|f| f.name.as_str()).collect();
            let known = known.into_iter().collect::<Vec<_>>().join(", ");
            return Err(format!("no frame `{}` in the runtime. It has: {known}", name.unwrap_or_default()));
        }
        Ok(text)
    }
}

/// The frame of the byte at `pc` of the contract at `at`.
fn holding(frames: &[Frame], at: Address, pc: usize) -> Option<usize> {
    let mine = frames.iter().enumerate().filter(|(_, f)| f.code == at && f.start <= pc);
    mine.max_by_key(|(_, f)| f.start).map(|(i, _)| i)
}

/// The instructions of `range` with the runs and the gas of each.
fn listing(contract: Address, code: &[u8], range: std::ops::Range<usize>, ran: &Offsets) -> String {
    let mut text = String::new();
    for (pc, op, imm) in instructions(code).into_iter().filter(|row| range.contains(&row.0)) {
        let name = OpCode::new(op).map_or("INVALID", |op| op.as_str());
        let shown = if imm.is_empty() { name.into() } else { format!("{name} 0x{}", crate::to_hex(imm)) };
        let line = match ran.get(&(contract, pc)) {
            Some(at) if at.inclusive > at.exclusive => {
                format!("{pc:#06x}  {shown:<24} {:>8} runs {:>10} gas {:>10} with its calls", at.runs, at.exclusive, at.inclusive)
            }
            Some(at) => format!("{pc:#06x}  {shown:<24} {:>8} runs {:>10} gas", at.runs, at.exclusive),
            None => format!("{pc:#06x}  {shown}"),
        };
        text.push_str(&line);
        text.push('\n');
    }
    text
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{from_hex, World, TARGET};
    use revm::primitives::address;

    const CHILD: Address = address!("0x0000000000000000000000000000000000000b0b");

    #[test]
    fn a_frame_pays_for_itself_and_includes_what_it_called() {
        // Arrange: STATICCALL a child that runs PUSH0 POP STOP, then jump to
        // a function at 0x11 that runs PUSH0 POP and jumps back.
        let main = "5f5f5f5f610b0b5afa50600f6011565b005b5f5056";
        let mut world = World::new(&from_hex(main));
        world.deploy(CHILD, &from_hex("5f5000"));
        let frame = |start, name: &str| Frame { code: TARGET, start, name: name.into() };

        // Act
        let (out, trace) = world.profile(&[]);
        let rows = trace.by_frame(&[frame(0, "main"), frame(0x11, "leaf")]);
        let tree = trace.tree(&[frame(0, "main"), frame(0x11, "leaf")]);
        let at = trace.by_offset();

        // Assert
        let spent = |entries, exclusive, inclusive| Spent { entries, exclusive, inclusive };
        assert_eq!(rows[0], (frame(0, "main"), spent(1, 2630, out.gas)));
        assert_eq!(rows[1], (frame(0x11, "leaf"), spent(1, 13, 13)));
        assert_eq!(rows[2], (Frame { code: CHILD, start: 0, name: "-".into() }, spent(1, 4, 4)));
        assert_eq!(rows.iter().map(|r| r.1.exclusive).sum::<u64>(), out.gas);
        let tree: Vec<_> = tree.iter().map(|(depth, frame, spent)| (*depth, frame.name.as_str(), spent.inclusive)).collect();
        assert_eq!(tree, [(0, "main", out.gas), (1, "-", 4), (1, "leaf", 13)]);
        assert_eq!(at[&(TARGET, 8)], At { op: 0xfa, runs: 1, exclusive: 2600, inclusive: 2604 });
        assert_eq!(at[&(CHILD, 1)].exclusive, 2);
        assert_eq!(at.values().map(|a| a.exclusive).sum::<u64>(), out.gas);
    }

    #[test]
    fn a_frame_that_calls_itself_includes_the_inner_call_once() {
        // Arrange: with calldata, call the same contract without any.
        let world = World::new(&from_hex("3615600d575f5f5f5f305afa505b00"));

        // Act
        let (out, trace) = world.profile(&[1]);
        let rows = trace.by_frame(&[]);

        // Assert
        assert!(out.error.is_none(), "{:?}", out.error);
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].1, Spent { entries: 2, exclusive: out.gas, inclusive: out.gas });
    }

    #[test]
    fn a_library_is_the_contract_whose_code_runs() {
        // Arrange: DELEGATECALL, and CALL, of a child that runs PUSH0 POP STOP.
        for (call, inputs) in [("f4", "5f5f5f5f"), ("f1", "5f5f5f5f5f")] {
            let mut world = World::new(&from_hex(&format!("{inputs}610b0b5a{call}00")));
            world.deploy(CHILD, &from_hex("5f5000"));

            // Act
            let (out, trace) = world.profile(&[]);
            let rows = trace.by_frame(&[]);

            // Assert
            let child = rows.iter().find(|r| r.0.code == CHILD).expect("the child's code");
            assert_eq!(child.1, Spent { entries: 1, exclusive: 4, inclusive: 4 }, "{call}");
            assert_eq!(rows.iter().map(|r| r.1.exclusive).sum::<u64>(), out.gas, "{call}");
        }
    }

    #[test]
    fn a_test_is_known_by_what_it_reverts_with() {
        // Arrange: four tests of calldata. The first two carry the code of a
        // Panic to one tail, the third reverts with nothing, the fourth goes
        // to a STOP. Bytes that look like a fifth lie behind the code.
        let code = [
            "5f35601757", "5f35601d57", "5f35602357", "5f35601557", "00", "5b00",
            "5b6032602756", "5b6011602756", "5b5f5ffd",
            "5b602052634e487b715f526024601cfd", "5f600057", "5f5ffd",
        ]
        .concat();

        // Act
        let found = guards(&from_hex(&code));

        // Assert
        let expected = [(4, Guard::Bounds), (9, Guard::Overflow), (14, Guard::Check)];
        assert_eq!(found, expected.into());
    }
}
