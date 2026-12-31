//! One body for a computation whose copies were laid out in different ways.
//! `outline` takes stretches of the same instructions. A helper inlined at
//! eight places finds its arguments at eight depths, so its copies differ in
//! their DUPs and SWAPs and in nothing else.
//!
//! A stretch is read here as what it computes (`Trace`): its instructions
//! without those that compute nothing (`Program::idle`), each with the words
//! it takes. The words that the stretch finds on the stack are named in the
//! order of their first use, so two stretches of one text compute the same of
//! their arguments.
//! The body is laid out anew over a stack of its arguments alone (`Bare`), and
//! each place where a copy stood brings them to the top, calls it and puts
//! what comes back where the copy left it (`around`).
//!
//! Only instructions that read the stack and leave one word are taken, with
//! jumps forward and tests that end the call. No order of effects can change.
//! Nothing here is trusted: the checker follows each use through the body, and
//! `outline` says when such bodies are looked for.
use super::*;
use super::outline::{Copy, Item, Program, Step, THERE_AND_BACK};
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::cell::RefCell;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::rc::Rc;

/// The fewest instructions of a stretch, without those that compute nothing.
const SEED: usize = 8;

/// The fewest bytes of a copy: a call and the moves around it take 12 or more.
const LEAST: usize = 40;

/// What a call may cost over the copy in place.
const MOVED_GAS: u32 = 60;

/// The most words that a body takes, and that it leaves.
const TAKES: usize = 5;
const LEAVES: usize = 6;

/// How many words below the top a stretch may see. No instruction reaches
/// further than 17, and a stretch that takes many words is none for a body.
const SIGHT: usize = 24;

/// How many stacks a search for moves goes through before it gives up.
const TRIES: usize = 20_000;

/// A word on the stack of a stretch.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
enum Word {
    /// What lay that far below the top at the start.
    Found(usize),
    /// What the instruction of that number leaves.
    Made(usize),
    /// Of two ways that meet: the number of `Trace::meets`.
    Met(usize),
}

/// A word that depends on the way: at the label that was the `place`th
/// instruction, the way that came there as number `way` has `new` and those
/// before it `old`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Meet {
    place: usize,
    way: usize,
    old: Word,
    new: Word,
}

/// An instruction of a stretch that does more than move words.
#[derive(Clone, Debug)]
struct Act {
    at: usize,
    /// The words it takes, the topmost first.
    takes: Vec<Word>,
}

/// The stack at a label, for the ways that have come there, and how many.
struct Known {
    stack: Vec<Word>,
    ways: usize,
}

/// What a stretch from `from` on computes, as far as it was followed.
struct Trace {
    acts: Vec<Act>,
    meets: Vec<Meet>,
    /// The words on the stack, the topmost last, after the last of `acts`.
    stack: Vec<Word>,
    /// The words found, in the order in which they are first read.
    names: Vec<usize>,
}

/// After how many instructions a stretch can end, and what tells it from
/// another up to there.
struct End<'a> {
    text: u64,
    trace: &'a Trace,
}

/// Stretches that compute the same.
struct Same {
    acts: usize,
    from: Vec<usize>,
    ends: Vec<usize>,
    /// The bytes that may go at most.
    saves: usize,
}

/// A body and, for each copy, what stands in its place, the bytes of it, and
/// what a call pays over the copy at most.
pub(super) struct Moved {
    pub copies: Vec<Copy>,
    pub len: Vec<usize>,
    pub calls: Vec<(Vec<Step>, Vec<Step>)>,
    pub costs: Vec<(isize, u32)>,
    pub body: Vec<Step>,
    pub bytes: isize,
}

/// DUP, SWAP and POP.
fn moves(op: u8) -> bool { matches!(op, 0x50 | 0x80..=0x9f) }

/// An instruction whose one word follows from the words it takes, whenever it
/// runs in a call.
fn plain(item: &Item) -> bool {
    matches!(item, Item::Code(bytes) if matches!(bytes[0], 0x01..=0x0b | 0x10..=0x1e | 0x30 | 0x32..=0x36 | 0x38 | 0x3a | 0x41..=0x46 | 0x48 | 0x5f..=0x7f))
        && item.words().is_some_and(|(_, give)| give == 1)
}

fn either(op: u8) -> bool { matches!(op, 0x01 | 0x02 | 0x14 | 0x16 | 0x17 | 0x18) }

fn code(op: u8) -> Step { Step::of(Item::Code(vec![op])) }

fn gas_of(steps: &[Step]) -> i64 {
    steps.iter().map(|s| match s.item.op() { 0x50 => 2, 0x5b => 1, _ => 3 }).sum()
}

/// The name of a word that says nothing of the stack it was on.
fn named(word: Word, meets: &[Meet], names: &mut Vec<usize>, seen: &mut HashMap<Word, u64>) -> u64 {
    if let Some(&name) = seen.get(&word) { return name; }
    let mut hash = DefaultHasher::new();
    match word {
        Word::Found(k) => {
            names.push(k);
            (0, names.len()).hash(&mut hash);
        }
        Word::Made(n) => (1, n).hash(&mut hash),
        Word::Met(k) => {
            let Meet { place, way, old, new } = meets[k];
            (2, place, way, named(old, meets, names, seen), named(new, meets, names, seen)).hash(&mut hash);
        }
    }
    let name = hash.finish();
    seen.insert(word, name);
    name
}

impl Trace {
    /// Follow the code from `from` on, over `most` instructions at most that
    /// are not idle. `end` is told where a stretch can end.
    fn read(program: &Program, from: usize, most: usize, mut end: impl FnMut(End)) -> Self {
        let mut trace = Trace { acts: Vec::new(), meets: Vec::new(), stack: (0..SIGHT).rev().map(Word::Found).collect(), names: Vec::new() };
        let mut known: HashMap<usize, Known> = HashMap::new();
        let (mut seen, mut text, mut runs) = (HashMap::new(), DefaultHasher::new(), true);
        // The labels that jumps lead to and that did not come yet.
        let mut open = 0;
        let mut at = from;
        while trace.acts.len() < most {
            let Some(step) = program.steps.get(at) else { break };
            if step.is_shared() { break; }
            let op = step.item.op();
            if program.idle(step) {
                if !runs || !shift(&mut trace.stack, op) { break; }
                at += 1;
                continue;
            }
            let place = trace.acts.len();
            let mut takes = Vec::new();
            match &step.item {
                item if plain(item) && runs => {
                    let (take, _) = item.words().expect("a plain one");
                    if trace.stack.len() < take { break; }
                    takes = (0..take).map(|_| trace.stack.pop().expect("as many")).collect();
                    trace.stack.push(Word::Made(place));
                    if let Item::Code(bytes) = item { bytes.hash(&mut text); }
                }
                &Item::Push(label) if runs => {
                    let Some(jump) = program.steps.get(at + 1).filter(|s| matches!(s.item, Item::Code(_))) else { break };
                    let test = match jump.item.op() { 0x56 => false, 0x57 => true, _ => break };
                    if test {
                        let Some(word) = trace.stack.pop() else { break };
                        takes.push(word);
                    }
                    let to = program.dest[label];
                    if test && program.closes(to, 0, 0) {
                        // An end that both have, or one that says the same.
                        (3, program.ending(to)).hash(&mut text);
                    } else {
                        if to <= at { break; }
                        let way = known.get(&label).map_or(0, |known| known.ways);
                        (4, test, way).hash(&mut text);
                        open += usize::from(way == 0);
                        if !trace.come(&mut known, label) { break; }
                    }
                    runs = test;
                    trace.acts.push(Act { at, takes: takes.clone() });
                    for &word in &takes { named(word, &trace.meets, &mut trace.names, &mut seen).hash(&mut text); }
                    at += 2;
                    continue;
                }
                &Item::Dest(label) => {
                    // From elsewhere too, or from below: `outline` asks that.
                    let ways = known.get(&label).map_or(0, |known| known.ways);
                    if ways == 0 || ways != program.pushes[label].len() { break; }
                    if runs && !trace.come(&mut known, label) { break; }
                    let met = known.remove(&label).expect("it is there");
                    for meet in trace.meets.iter_mut().filter(|meet| meet.place == usize::MAX - label) { meet.place = place; }
                    trace.stack = met.stack;
                    (5, ways, runs).hash(&mut text);
                    // Which label this is.
                    trace.acts.iter().rposition(|act| program.steps[act.at].item == Item::Push(label)).hash(&mut text);
                    runs = true;
                    open -= 1;
                }
                _ => break,
            }
            if takes.len() == 2 && either(op) {
                let mut pair: Vec<u64> = takes.iter().map(|&word| named(word, &trace.meets, &mut trace.names, &mut seen)).collect();
                pair.sort_unstable();
                pair.hash(&mut text);
            } else {
                for &word in &takes { named(word, &trace.meets, &mut trace.names, &mut seen).hash(&mut text); }
            }
            trace.acts.push(Act { at, takes });
            at += 1;
            if open == 0 && runs { end(End { text: text.finish(), trace: &trace }); }
        }
        trace
    }

    /// One more way to `label`. False where it comes with another height.
    fn come(&mut self, known: &mut HashMap<usize, Known>, label: usize) -> bool {
        let Some(old) = known.get_mut(&label) else {
            known.insert(label, Known { stack: self.stack.clone(), ways: 1 });
            return true;
        };
        if old.stack.len() != self.stack.len() { return false; }
        for (old_word, &new) in old.stack.iter_mut().zip(&self.stack) {
            if *old_word == new { continue; }
            // The place of the label is not known yet.
            let meet = Meet { place: usize::MAX - label, way: old.ways, old: *old_word, new };
            let k = self.meets.iter().position(|m| *m == meet).unwrap_or_else(|| { self.meets.push(meet); self.meets.len() - 1 });
            *old_word = Word::Met(k);
        }
        old.ways += 1;
        true
    }

    /// The word that `word` is on the way `way` to the label at `place`.
    fn on(&self, mut word: Word, place: usize, way: usize) -> Word {
        while let Word::Met(k) = word {
            let meet = self.meets[k];
            if meet.place != place || meet.way < way { break; }
            if meet.way == way { return meet.new; }
            word = meet.old;
        }
        word
    }

    /// Which instruction `label` is.
    fn place(&self, program: &Program, label: usize) -> Option<usize> {
        self.acts.iter().position(|act| program.steps[act.at].item == Item::Dest(label))
    }

    /// How many of the first `k` instructions jump to `label`.
    fn ways(&self, program: &Program, label: usize, k: usize) -> usize {
        self.acts[..k].iter().filter(|act| program.steps[act.at].item == Item::Push(label)).count()
    }

    /// The words that were made here and are on the stack at the end.
    fn left(&self) -> Vec<Word> {
        let mut left: Vec<Word> = self.stack.iter().copied().filter(|w| !matches!(w, Word::Found(_))).collect();
        left.sort_unstable();
        left.dedup();
        left
    }

    /// The end of the stretch, behind its last instruction.
    fn end(&self, program: &Program) -> usize {
        let last = self.acts.last().expect("a stretch has some").at;
        last + if matches!(program.steps[last].item, Item::Push(_)) { 2 } else { 1 }
    }
}

/// Run a DUP, SWAP or POP. False where it goes past what is seen.
fn shift(stack: &mut Vec<Word>, op: u8) -> bool {
    let len = stack.len();
    match op {
        0x5b => {}
        0x50 => { if stack.pop().is_none() { return false; } }
        0x80..=0x8f => {
            let k = usize::from(op - 0x7f);
            if k > len { return false; }
            stack.push(stack[len - k]);
        }
        _ => {
            let k = usize::from(op - 0x8f);
            if k >= len { return false; }
            stack.swap(len - 1, len - 1 - k);
        }
    }
    true
}

/// What a search for moves is to reach.
enum Goal<'a> {
    /// This stack.
    Whole(&'a [Word]),
    /// These words on top, the topmost first, in any order where `either`,
    /// and below them each of `keep`.
    Over { top: &'a [Word], either: bool, keep: &'a [Word] },
}

impl Goal<'_> {
    fn met(&self, stack: &[Word]) -> bool {
        match self {
            Goal::Whole(whole) => stack == *whole,
            Goal::Over { top, either, keep } => {
                let Some(below) = stack.len().checked_sub(top.len()) else { return false };
                let is = |words: &mut dyn Iterator<Item = &Word>| stack[below..].iter().rev().eq(words);
                (is(&mut top.iter()) || *either && is(&mut top.iter().rev())) && keep.iter().all(|w| stack[..below].contains(w))
            }
        }
    }

    fn words(&self) -> impl Iterator<Item = &Word> {
        let (a, b) = match self { Goal::Whole(whole) => (*whole, &[][..]), Goal::Over { top, keep, .. } => (*top, *keep) };
        a.iter().chain(b)
    }

    /// How often a word has to be on the stack.
    fn asks(&self, word: Word) -> usize {
        let of = |words: &[Word]| words.iter().filter(|&&w| w == word).count();
        match self { Goal::Whole(whole) => of(whole), Goal::Over { top, keep, .. } => of(top) + of(keep).min(1) }
    }
}

/// For a wide return, balance multiplicities first. A swap then either
/// places the top word or starts a cycle. Never touch the fixed prefix
/// below the reach of DUP16 and SWAP16.
fn arrange(start: &[Word], target: &[Word]) -> Option<Vec<u8>> {
    let mut stack = start.to_vec();
    let mut ops = Vec::new();
    fn swap(stack: &mut [Word], ops: &mut Vec<u8>, i: usize) -> Option<()> {
        let top = stack.len() - 1;
        if top - i > 16 { return None; }
        if i < top {
            stack.swap(i, top);
            ops.push(0x8f + (top - i) as u8);
        }
        Some(())
    }
    let count = |xs: &[Word], w| xs.iter().filter(|&&v| v == w).count();
    for &w in target {
        if count(&stack, w) >= count(target, w) { continue; }
        let n = stack.len() - stack.iter().rposition(|&x| x == w)?;
        if n > 16 { return None; }
        ops.push(0x7f + n as u8);
        stack.push(w);
    }
    while stack.len() > target.len() {
        let i = stack.iter().rposition(|&w| count(&stack, w) > count(target, w))?;
        swap(&mut stack, &mut ops, i)?;
        stack.pop();
        ops.push(0x50);
    }
    while stack != target {
        let top = stack.len() - 1;
        let i = (0..top).rev().filter(|&i| stack[i] != target[i])
            .min_by_key(|&i| (target[i] != stack[top], stack[i] != target[top]))?;
        swap(&mut stack, &mut ops, i)?;
    }
    Some(ops)
}

/// The cheapest DUPs, SWAPs and POPs that lead from `stack` to `goal`.
fn settle(stack: &[Word], goal: &Goal) -> Option<Vec<u8>> {
    if let Goal::Whole(target) = goal {
        if stack.len() > TAKES { return arrange(stack, target); }
    }
    if !goal.words().all(|w| stack.contains(w)) { return None; }
    let mut best: HashMap<Vec<Word>, u32> = HashMap::from([(stack.to_vec(), 0)]);
    let mut todo = BinaryHeap::from([(Reverse(0), 0usize)]);
    let mut paths: Vec<(Vec<Word>, Vec<u8>)> = vec![(stack.to_vec(), Vec::new())];
    while let Some((Reverse(cost), k)) = todo.pop() {
        let (stack, path) = paths[k].clone();
        if best[&stack] < cost { continue; }
        if goal.met(&stack) { return Some(path); }
        if paths.len() > TRIES { return None; }
        let len = stack.len();
        let count = |word: Word| stack.iter().filter(|&&w| w == word).count();
        let mut go = |op: u8, more: u32| {
            let mut next = stack.clone();
            if !shift(&mut next, op) || best.get(&next).is_some_and(|&old| old <= cost + more) { return; }
            best.insert(next.clone(), cost + more);
            paths.push((next, [&path[..], &[op]].concat()));
            todo.push((Reverse(cost + more), paths.len() - 1));
        };
        if stack.last().is_some_and(|&w| count(w) > goal.asks(w)) { go(0x50, 3); }
        for k in 1..=len.min(16) { if count(stack[len - k]) < goal.asks(stack[len - k]) { go(0x7f + k as u8, 4); } }
        for k in 1..len.min(17) { go(0x8f + k as u8, 4); }
    }
    None
}

/// The words that are needed before each instruction and after it, on the ways
/// that go on from there.
struct Needs {
    before: Vec<Vec<Word>>,
    after: Vec<Vec<Word>>,
}

impl Needs {
    fn of(program: &Program, trace: &Trace, left: &[Word]) -> Self {
        let count = trace.acts.len();
        let mut needs = Needs { before: vec![Vec::new(); count], after: vec![Vec::new(); count] };
        for (k, act) in trace.acts.iter().enumerate().rev() {
            // What the label at `place` asks for on the way `way` to it.
            let asked = |place: usize, way: usize| needs.before[place].iter().map(|&w| trace.on(w, place, way)).collect::<Vec<_>>();
            let item = |k: usize| &program.steps[trace.acts[k].at].item;
            let next = match (k + 1 < count).then(|| item(k + 1)) {
                None => left.to_vec(),
                // The way that falls into a label is the last.
                Some(&Item::Dest(label)) => asked(k + 1, trace.ways(program, label, k + 1)),
                Some(_) => needs.before[k + 1].clone(),
            };
            let mut after = match *item(k) {
                Item::Push(label) => match trace.place(program, label) {
                    None => next,
                    Some(place) => {
                        let mut there = asked(place, trace.ways(program, label, k));
                        if !act.takes.is_empty() { there.extend(next); }
                        there
                    }
                },
                _ => next,
            };
            after.sort_unstable();
            after.dedup();
            let mut before: Vec<Word> = after.iter().copied().filter(|&w| w != Word::Made(k)).chain(act.takes.iter().copied()).collect();
            before.sort_unstable();
            before.dedup();
            needs.before[k] = before;
            needs.after[k] = after;
        }
        needs
    }
}

/// The code of a trace over a stack that holds the arguments and nothing else.
struct Bare<'a> {
    program: &'a Program,
    trace: &'a Trace,
    needs: Needs,
    /// The words at a label, in the order of the way that came first.
    at: HashMap<usize, Vec<Word>>,
    out: Vec<Step>,
    stack: Vec<Word>,
}

impl<'a> Bare<'a> {
    fn lay(program: &'a Program, trace: &'a Trace, args: &[Word], left: &[Word]) -> Option<Vec<Step>> {
        let mut bare = Bare { program, trace, needs: Needs::of(program, trace, left), at: HashMap::new(), out: Vec::new(), stack: args.to_vec() };
        let mut runs = true;
        for k in 0..trace.acts.len() {
            let act = &trace.acts[k];
            match program.steps[act.at].item {
                Item::Push(label) => {
                    let test = !act.takes.is_empty();
                    if test && program.closes(program.dest[label], 0, 0) {
                        let keep = bare.live(k);
                        bare.moves(&Goal::Over { top: &act.takes, either: false, keep: &keep })?;
                    } else {
                        bare.leave(k, label, &act.takes)?;
                    }
                    bare.stack.truncate(bare.stack.len() - act.takes.len());
                    bare.out.push(Step::of(Item::Push(label)));
                    bare.out.push(program.steps[act.at + 1].clone());
                    runs = test;
                }
                Item::Dest(label) => {
                    if runs {
                        bare.leave(k, label, &[])?;
                        // As `moves_last` has it: the checker names the words
                        // of a join before an instruction that is no effect.
                        if !matches!(bare.out.last()?.item.op(), 0x50 | 0x5b | 0x90..=0x9f) { bare.out.push(code(0x5b)); }
                    }
                    bare.stack = bare.at.remove(&label)?;
                    bare.out.push(Step::of(Item::Dest(label)));
                    runs = true;
                }
                ref item => {
                    let keep = bare.live(k);
                    bare.moves(&Goal::Over { top: &act.takes, either: act.takes.len() == 2 && either(item.op()), keep: &keep })?;
                    bare.stack.truncate(bare.stack.len() - act.takes.len());
                    bare.stack.push(Word::Made(k));
                    bare.out.push(Step::of(item.clone()));
                }
            }
        }
        bare.moves(&Goal::Whole(left))?;
        Some(bare.out)
    }

    /// The words on the stack that are needed after instruction `k`.
    fn live(&self, k: usize) -> Vec<Word> {
        let mut live: Vec<Word> = self.stack.iter().copied().filter(|w| self.needs.after[k].contains(w)).collect();
        live.sort_unstable();
        live.dedup();
        live
    }

    fn moves(&mut self, goal: &Goal) -> Option<()> {
        for op in settle(&self.stack, goal)? {
            shift(&mut self.stack, op);
            self.out.push(code(op));
        }
        Some(())
    }

    /// Bring the stack to what `label` has, below the words `over`. The first
    /// way there says in what order the words lie.
    fn leave(&mut self, k: usize, label: usize, over: &[Word]) -> Option<()> {
        let trace = self.trace;
        let place = trace.place(self.program, label)?;
        let (way, pushes) = (trace.ways(self.program, label, k), trace.ways(self.program, label, place));
        let falls = match self.program.steps[trace.acts[place - 1].at].item { Item::Push(_) => !trace.acts[place - 1].takes.is_empty(), _ => true };
        let alone = pushes + usize::from(falls) == 1;
        if let Some(there) = self.at.get(&label).cloned() {
            let goal: Vec<Word> = there.iter().map(|&w| trace.on(w, place, way)).chain(over.iter().rev().copied()).collect();
            if !over.is_empty() && self.live(k).iter().any(|w| !goal[..there.len()].contains(w)) { return None; }
            return self.moves(&Goal::Whole(&goal));
        }
        // The words needed from the label on, and what they are on this way.
        let mut needs = self.needs.before[place].clone();
        if !needs.iter().all(|&w| self.stack.contains(&trace.on(w, place, way))) { return None; }
        if alone {
            self.moves(&Goal::Over { top: over, either: false, keep: &self.live(k) })?;
            self.at.insert(label, self.stack[..self.stack.len() - over.len()].to_vec());
            return Some(());
        }
        // In the order in which they lie now, where that is one.
        needs.sort_by_key(|&w| self.stack.iter().position(|&x| x == trace.on(w, place, way)));
        let goal: Vec<Word> = needs.iter().map(|&w| trace.on(w, place, way)).chain(over.iter().rev().copied()).collect();
        // A test keeps what its other way needs, which has no place here.
        if !over.is_empty() && self.live(k).iter().any(|w| !goal[..needs.len()].contains(w)) { return None; }
        self.moves(&Goal::Whole(&goal))?;
        self.at.insert(label, needs);
        Some(())
    }
}

/// A stack of up to `SIGHT` words as one number, five bits for each word, the
/// topmost in the lowest. No word is 0.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Packed(u128);

impl Packed {
    /// The bit that says that the call was made.
    const CALLED: u128 = 1 << 127;

    fn len(self) -> usize { (128 - (self.0 & !Self::CALLED).leading_zeros() as usize).div_ceil(5) }

    /// The word `k` below the top.
    fn word(self, k: usize) -> u8 { (self.0 >> (5 * k)) as u8 & 31 }

    fn of(words: &[u8]) -> Self { Packed(words.iter().fold(0, |all, &w| all << 5 | u128::from(w))) }

    /// How often each word is there.
    fn counts(self) -> [u8; 32] {
        let mut counts = [0; 32];
        for k in 0..self.len() { counts[usize::from(self.word(k))] += 1; }
        counts
    }

    fn dup(self, k: usize) -> Self { self.push(self.word(k)) }

    fn push(self, word: u8) -> Self {
        let called = self.0 & Self::CALLED;
        Packed(called | (self.0 & !Self::CALLED) << 5 | u128::from(word))
    }

    fn pop(self) -> Self { Packed(self.0 & Self::CALLED | (self.0 & !Self::CALLED) >> 5) }

    fn swap(self, k: usize) -> Self {
        let other = u128::from(self.word(0) ^ self.word(k));
        Packed(self.0 ^ other ^ other << (5 * k))
    }
}

// Different stretches often need exactly the same moves. Once numbered,
// the stacks, arguments, results and gas budget determine the entire search.
type Moves = Option<(Vec<u8>, Vec<u8>)>;
type MoveCache = HashMap<([Vec<u8>; 4], i64), Moves>;

/// The moves before a call that takes `args` and those behind it, where the
/// stack was `start` and is `end` after the copy. `left` is what comes back.
/// None where they take more than `most` gas.
fn around(start: &[Word], end: &[Word], args: &[Word], left: &[Word], most: i64, cache: &mut MoveCache) -> Moves {
    // For wide tuples, retain the original stack below the arguments.
    // Searching all subsets of words to carry over the call is exponential.
    if left.len() > 2 {
        let mut stack = start.to_vec();
        let mut before = Vec::new();
        for &word in args {
            let n = stack.len() - stack.iter().rposition(|&w| w == word)?;
            if n > 16 { return None; }
            stack.push(word);
            before.push(0x7f + n as u8);
        }
        stack.truncate(start.len());
        stack.extend_from_slice(left);
        let after = arrange(&stack, end)?;
        return (3 * (before.len() + after.len()) as i64 <= most).then_some((before, after));
    }
    // What neither touches stays below.
    let same = start.iter().zip(end).take_while(|(a, b)| a == b).count().min(start.len().saturating_sub(1));
    let deep = start.iter().position(|w| args.contains(w)).unwrap_or(start.len()).min(same);
    let mut names: Vec<Word> = Vec::new();
    let mut number = |words: &[Word]| -> Option<Vec<u8>> {
        words.iter().map(|&word| {
            let k = names.iter().position(|&w| w == word).unwrap_or_else(|| { names.push(word); names.len() - 1 });
            u8::try_from(k + 1).ok().filter(|&k| k < 32)
        }).collect()
    };
    let key = [number(&start[deep..])?, number(&end[deep..])?, number(args)?, number(left)?];
    cache.entry((key, most)).or_insert_with_key(|(words, most)| moves_for(words, *most)).clone()
}

fn moves_for([start, end, args, left]: &[Vec<u8>; 4], most: i64) -> Moves {
    let (wants, takes, gives) = (Packed::of(end).counts(), Packed::of(args).counts(), Packed::of(left).counts());
    // Each word that is missing takes a DUP and each that is over a POP: the
    // least that is still to pay, and its gas.
    let rest = |stack: Packed| {
        let (counts, called) = (stack.counts(), stack.0 & Packed::CALLED != 0);
        (0..32).fold((0u32, 0i64), |(cost, gas), w| {
            let has = counts[w] + if called { 0 } else { gives[w] };
            let asks = wants[w] + if called { 0 } else { takes[w] };
            let (missing, over) = (asks.saturating_sub(has), has.saturating_sub(asks));
            (cost + 4 * u32::from(missing) + 3 * u32::from(over), gas + 3 * i64::from(missing) + 2 * i64::from(over))
        })
    };
    let goal = Packed(Packed::of(end).0 | Packed::CALLED);
    // Each stack with the one before it and what led from there: 0 is the call.
    let mut seen: Vec<(Packed, usize, u8, i64)> = vec![(Packed::of(start), 0, 0, 0)];
    let mut best = rustc_hash::FxHashMap::default();
    best.insert(seen[0].0, 0u32);
    let mut todo = BinaryHeap::from([(Reverse(0u32), 0u32, 0usize)]);
    while let Some((_, cost, at)) = todo.pop() {
        let (stack, _, _, gas) = seen[at];
        if best[&stack] < cost { continue; }
        if stack == goal {
            let (mut before, mut after, mut at) = (Vec::new(), Vec::new(), at);
            let mut called = true;
            while at > 0 {
                let (_, last, op, _) = seen[at];
                if op == 0 { called = false; } else if called { after.push(op); } else { before.push(op); }
                at = last;
            }
            before.reverse();
            after.reverse();
            return Some((before, after));
        }
        if seen.len() > TRIES { return None; }
        let (len, counts, called) = (stack.len(), stack.counts(), stack.0 & Packed::CALLED != 0);
        let mut go = |next: Packed, op: u8, more: u32, spent: i64| {
            if best.get(&next).is_some_and(|&old| old <= cost + more) { return; }
            let (still, least) = rest(next);
            if gas + spent + least > most { return; }
            best.insert(next, cost + more);
            seen.push((next, at, op, gas + spent));
            todo.push((Reverse(cost + more + still), cost + more, seen.len() - 1));
        };
        if !called && len >= args.len() && args.iter().rev().enumerate().all(|(k, &arg)| stack.word(k) == arg) {
            let below = args.iter().fold(stack, |stack, _| stack.pop());
            if below.len() + left.len() <= SIGHT {
                go(Packed(left.iter().fold(below, |stack, &w| stack.push(w)).0 | Packed::CALLED), 0, 0, 0);
            }
        }
        let asks = |word: u8| wants[usize::from(word)] + if called { 0 } else { takes[usize::from(word)] };
        if len > 0 && counts[usize::from(stack.word(0))] > asks(stack.word(0)) { go(stack.pop(), 0x50, 3, 2); }
        // An argument that nothing else needs can stay for what comes back to
        // take its place.
        let bound = |word: u8| asks(word) + u8::from(!called && takes[usize::from(word)] > 0);
        for k in 0..len.min(16) {
            let word = stack.word(k);
            if len < SIGHT && counts[usize::from(word)] < bound(word) { go(stack.dup(k), 0x80 + k as u8, 4, 3); }
        }
        // A SWAP moves a word that the call or the end wants elsewhere.
        let astray = |k: usize| end.get(len - 1 - k) != Some(&stack.word(k)) || !called && takes[usize::from(stack.word(k))] > 0;
        for k in 1..len.min(17) { if astray(0) || astray(k) { go(stack.swap(k), 0x8f + k as u8, 4, 3); } }
    }
    None
}

impl Program {
    /// Whether a step computes nothing: one that moves words, or a JUMPDEST
    /// that no jump leads to.
    fn idle(&self, step: &Step) -> bool {
        match &step.item {
            Item::Code(bytes) => bytes[0] == 0x5b || moves(bytes[0]),
            &Item::Dest(label) => self.pushes.get(label).is_none_or(|pushes| pushes.is_empty()),
            _ => false,
        }
    }

    /// What an end of the call does, as a number: the same for the same code.
    fn ending(&self, mut at: usize) -> u64 {
        let mut hash = DefaultHasher::new();
        while let Some(step) = self.steps.get(at) {
            match &step.item {
                Item::Code(bytes) => bytes.hash(&mut hash),
                &Item::Push(label) => self.ending(self.dest[label]).hash(&mut hash),
                Item::Data(site) => format!("{site:?}").hash(&mut hash),
                Item::Dest(_) | Item::Hop => {}
            }
            if step.item.ends() { break; }
            at += 1;
        }
        hash.finish()
    }

    /// Every pair of stretches or more that compute the same, by what they
    /// may save, the most first.
    fn same(&self) -> Vec<Same> {
        let mut groups: HashMap<(usize, u64), Vec<usize>> = HashMap::new();
        for at in 0..self.steps.len() {
            let from = at == 0 || !self.idle(&self.steps[at - 1]);
            if !from || self.steps[at].is_shared() || !self.parts(at) { continue; }
            Trace::read(self, at, usize::MAX, |end| {
                let acts = end.trace.acts.len();
                if acts >= SEED && end.trace.names.len() <= TAKES && (1..=LEAVES).contains(&end.trace.left().len()) {
                    groups.entry((acts, end.text)).or_default().push(at);
                }
            });
        }
        let mut all: Vec<Same> = groups.into_iter().filter(|(_, from)| from.len() > 1).filter_map(|((acts, _), from)| {
            let (from, ends): (Vec<usize>, Vec<usize>) = from.into_iter().map(|at| (at, Trace::read(self, at, acts, |_| {}).end(self)))
                .filter(|&(at, end)| self.alone(&Copy { from: at, apart: Vec::new() }, end - at)).unzip();
            let bytes = self.steps[*from.first()?..ends[0]].iter().map(|s| s.item.size()).sum::<usize>();
            (bytes >= LEAST && from.len() > 1).then(|| Same { acts, saves: bytes * (from.len() - 1), from, ends })
        }).collect();
        all.sort_by(|a, b| (b.saves, a.acts, &a.from).cmp(&(a.saves, b.acts, &b.from)));
        all
    }

    /// The gas of the idle steps of a stretch before each other one, and
    /// behind the last.
    fn between(&self, steps: &[Step]) -> Vec<i64> {
        let mut all = vec![0];
        for step in steps {
            if self.idle(step) {
                *all.last_mut().expect("one") += gas_of(std::slice::from_ref(step));
            } else {
                all.push(0);
            }
        }
        all
    }

    /// What a way through `new` costs more than through `old` at most. Both
    /// have the same instructions but for the idle ones.
    fn dearer(&self, old: &[Step], new: &[Step]) -> Option<i64> {
        let acts: Vec<&Step> = old.iter().filter(|s| !self.idle(s)).collect();
        let (old, new) = (self.between(old), self.between(new));
        if old.len() != new.len() || old.len() != acts.len() + 1 { return None; }
        let mut known: HashMap<usize, i64> = HashMap::new();
        let mut here = Some(0i64);
        for (k, act) in acts.iter().enumerate() {
            here = here.map(|more| more + new[k] - old[k]);
            match act.item {
                Item::Push(label) => {
                    let more = here?;
                    known.entry(label).and_modify(|old| *old = (*old).max(more)).or_insert(more);
                }
                Item::Dest(label) => here = here.max(known.get(&label).copied()),
                _ => if act.item.op() == 0x56 { here = None; },
            }
        }
        Some(here? + new[acts.len()] - old[acts.len()])
    }

    /// The copies of `same` with nothing in them that is `used`, none of which
    /// has a part of another.
    fn free(&self, same: &Same, used: &[bool]) -> Vec<usize> {
        let mut last = 0;
        same.from.iter().zip(&same.ends).filter(|&(&from, &end)| {
            let free = from >= last && !used[from..end].contains(&true);
            if free { last = end; }
            free
        }).map(|(&from, _)| from).collect()
    }

    /// The body for the stretches of `acts` instructions from each of `copies`
    /// on, and what each becomes.
    fn moved(&self, acts: usize, copies: &[usize], cache: &mut MoveCache) -> Option<Moved> {
        let traces: Vec<(usize, usize, Trace)> = copies.iter().map(|&from| {
            let trace = Trace::read(self, from, acts, |_| {});
            (from, trace.end(self), trace)
        }).collect();
        if traces[0].2.names.len() > TAKES { return None; }
        // The words of each copy by the names of the first.
        let first = &traces[0].2;
        let mut left: Vec<Word> = Vec::new();
        let mut stacks: Vec<(Vec<Word>, Vec<Word>)> = Vec::new();
        for (_, _, trace) in &traces {
            if trace.names.len() != first.names.len() { return None; }
            let to = |word: Word| first.like(trace, word);
            let start: Vec<Word> = (0..SIGHT).rev().map(|k| to(Word::Found(k)).expect("found")).collect();
            // A word of two ways that nothing needs has no name in the first.
            let end: Option<Vec<Word>> = trace.stack.iter().map(|&w| to(w)).collect();
            stacks.push((start, end?));
            left.extend(trace.left().into_iter().filter_map(to));
        }
        left.sort_unstable();
        left.dedup();
        if left.is_empty() || left.len() > LEAVES { return None; }
        let args: Vec<Word> = first.names.iter().map(|&k| Word::Found(k)).collect();
        // Above three results, orders keeps just the proposed order.
        // Match the first caller and allow two swaps per live slot for
        // wide returns. The price of the actual moves is checked below.
        if left.len() > 3 { left.sort_by_key(|w| stacks[0].1.iter().position(|v| v == w)); }
        let budget = MOVED_GAS + if left.len() > 2 { 6 * SIGHT as u32 } else { 0 };
        let mut best: Option<(i64, Moved)> = None;
        for args in orders(&args) {
            for left in orders(&left) {
                let Some(bare) = Bare::lay(self, first, &args, &left) else { continue };
                let Some(body) = self.carried(bare) else { continue };
                let bytes = 1 + body.iter().map(|s| s.item.size()).sum::<usize>() as isize;
                let inner = &body[..body.len() - 1];
                let (mut calls, mut costs) = (Vec::new(), Vec::new());
                for ((from, end, _), (start, after)) in traces.iter().zip(&stacks) {
                    let old = &self.steps[*from..*end];
                    let Some(more) = self.dearer(old, inner) else { break };
                    let most = i64::from(budget) - i64::from(THERE_AND_BACK) - more;
                    let Some((before, behind)) = around(start, after, &args, &left, most, cache) else { break };
                    let steps = |ops: &[u8]| ops.iter().map(|&op| code(op)).collect::<Vec<_>>();
                    let (before, behind) = (steps(&before), steps(&behind));
                    let gas = i64::from(THERE_AND_BACK) + gas_of(&before) + gas_of(&behind) + more;
                    let site = 8 + before.len() + behind.len();
                    costs.push((old.iter().map(|s| s.item.size()).sum::<usize>() as isize - site as isize, u32::try_from(gas.max(0)).ok()?));
                    calls.push((before, behind));
                }
                if calls.len() < traces.len() { continue; }
                let price = bytes as i64 * 4 + costs.iter().map(|&(saved, gas)| i64::from(gas) - saved as i64 * 4).sum::<i64>();
                if best.as_ref().is_none_or(|best| price < best.0) {
                    let copies = traces.iter().map(|&(from, ..)| Copy { from, apart: Vec::new() }).collect();
                    let len = traces.iter().map(|&(from, end, _)| end - from).collect();
                    best = Some((price, Moved { copies, len, calls, costs, body, bytes }));
                }
            }
        }
        best.map(|best| best.1)
    }

    /// `bare` with a return address carried along, and the jump back.
    fn carried(&self, bare: Vec<Step>) -> Option<Vec<Step>> {
        // The labels of the copy lie in the code as well: `body` looks for
        // them in the stretch that it is given.
        let mut alone = Program { steps: bare, dest: self.dest.clone(), pushes: Vec::new(), by: Vec::new(), kinds: Vec::new() };
        let len = alone.steps.len();
        let inside: HashSet<usize> = alone.steps.iter().filter_map(|s| if let Item::Dest(label) = s.item { Some(label) } else { None }).collect();
        alone.steps.extend(self.steps.iter().cloned());
        for (label, dest) in alone.dest.iter_mut().enumerate().filter(|(label, _)| !inside.contains(label)) {
            let _ = label;
            *dest += len;
        }
        for (at, step) in alone.steps[..len].iter().enumerate() {
            if let Item::Dest(label) = step.item { alone.dest[label] = at; }
        }
        let body = alone.body(&Copy { from: 0, apart: Vec::new() }, len)?;
        (body.back && body.apart.is_empty()).then_some(body.steps)
    }
}

/// The computations of one code, whatever a byte is worth.
pub(super) struct Shapes {
    same: Vec<Same>,
    moves: RefCell<MoveCache>,
    /// The bodies made so far, by the number in `same` and the copies.
    known: RefCell<HashMap<(usize, Vec<usize>), Option<Rc<Moved>>>>,
}

impl Shapes {
    pub(super) fn of(program: &Program) -> Self {
        Shapes { same: program.same(), moves: RefCell::default(), known: RefCell::default() }
    }

    /// The bodies that `keep` finds worth it, none of which has a part of
    /// another. `keep` says which copies go. `program` is the code of `of`.
    pub(super) fn unified(&self, program: &Program, mut keep: impl FnMut(&Moved) -> Option<Vec<usize>>) -> Vec<(Rc<Moved>, Vec<usize>)> {
        let mut used = vec![false; program.steps.len()];
        let mut found = Vec::new();
        for (k, same) in self.same.iter().enumerate() {
            let free = program.free(same, &used);
            if free.len() < 2 { continue; }
            let moved = self.known.borrow_mut().entry((k, free)).or_insert_with_key(|(_, free)| program.moved(same.acts, free, &mut self.moves.borrow_mut()).map(Rc::new)).clone();
            let Some(moved) = moved else { continue };
            let Some(kept) = keep(&moved) else { continue };
            for &k in &kept { used[moved.copies[k].from..moved.copies[k].from + moved.len[k]].fill(true); }
            found.push((moved, kept));
        }
        found
    }
}

impl Trace {
    /// The word of this trace that `word` of `other`, which computes the same,
    /// stands for. A word found that none reads keeps its place, past those
    /// that this one has.
    fn like(&self, other: &Trace, word: Word) -> Option<Word> {
        match word {
            Word::Found(k) => Some(match other.names.iter().position(|&name| name == k) {
                Some(n) => Word::Found(self.names[n]),
                None => Word::Found(SIGHT + k),
            }),
            Word::Made(n) => Some(Word::Made(n)),
            Word::Met(k) => {
                let meet = other.meets[k];
                let (old, new) = (self.like(other, meet.old)?, self.like(other, meet.new)?);
                let like = Meet { old, new, ..meet };
                self.meets.iter().position(|m| *m == like).map(Word::Met)
            }
        }
    }
}

/// Every order of up to three words, and more as they are.
fn orders(words: &[Word]) -> Vec<Vec<Word>> {
    if words.len() > 3 { return vec![words.to_vec()]; }
    let mut all = vec![Vec::new()];
    for _ in words {
        all = all.into_iter().flat_map(|some: Vec<Word>| words.iter().filter(|w| !some.contains(w)).map(|&w| [&some[..], &[w]].concat()).collect::<Vec<_>>()).collect();
    }
    all
}

#[cfg(test)]
mod tests {
    use super::super::outline::tests::{program, unified, words};
    use super::*;

    const RETURN: &str = "5f 52 6020 5f f3";

    /// `x` through a test, a product and a sum with constants, then a test
    /// that ends the call: `y` lies at depth `y` and `x` at depth `x`, which
    /// gets what comes out.
    fn helper(k: usize, x: usize, y: usize) -> String {
        let dup = |n: usize| format!("{:02x}", 0x7f + n);
        let swap = |n: usize| if n == 1 { String::new() } else { format!("{:02x}", 0x8e + n) };
        let arm = |m: usize, factor: &str| format!("{} 60{m:02x} 16 @a{k}x{m} 57 @b{k}x{m} 56 a{k}x{m}: {s} 6b{factor} 02 6010 1c {s} b{k}x{m}:", dup(y), s = swap(x));
        [arm(1, "112233445566778899aabbcc"), arm(2, "aabbccddeeff001122334455"), arm(4, "0102030405060708090a0b0c")].join(" ")
    }

    #[test]
    fn cached_moves_respect_the_gas_budget_and_ignore_word_names() {
        let mut cache = MoveCache::new();
        let mut call = |word, gas| {
            let x = Word::Found(word);
            let y = Word::Made(word);
            around(&[x], &[x, y], &[x], &[y], gas, &mut cache)
        };
        assert_eq!(call(0, 3), Some((vec![0x80], vec![])));
        assert_eq!(call(1, 3), Some((vec![0x80], vec![])));
        assert_eq!(call(0, 2), None);
        assert_eq!(cache.len(), 2);
    }

    #[test]
    fn wide_returns_restore_duplicates_and_respect_opcode_reach() {
        let start: Vec<_> = (0..SIGHT).map(Word::Found).collect();
        let mut target = start.clone();
        target.swap(10, 20);
        target.swap(14, 21);
        target[19] = target[18];
        let mut stack = start.clone();
        for op in arrange(&start, &target).unwrap() {
            assert!(op <= 0x9f && shift(&mut stack, op));
        }
        assert_eq!(stack, target);
        target.swap(0, 23);
        assert!(arrange(&start, &target).is_none());
        assert!(arrange(&start, &[Word::Made(0)]).is_none());
    }

    #[test]
    fn copies_at_other_depths_get_one_body() {
        // Arrange: four words, and the same of two of them at three depths.
        let text = format!("5f35 6020 35 6040 35 6060 35 {} {} {} 01 01 01 {RETURN}", helper(0, 1, 2), helper(1, 2, 3), helper(2, 4, 1));
        let inputs: Vec<Vec<u8>> = (0..8).map(|k| words(&[k + 9, 8 - k, 77 * k + 1, k])).chain([words(&[1 << 40, 3, 5, 1 << 50])]).collect();

        // Act
        let (_, alike) = unified(&text, &inputs, false);
        let (after, done) = unified(&text, &inputs, true);

        // Assert
        assert_eq!((alike.bodies, done.bodies, done.calls), (0, 1, 3));
        assert!(done.gas <= MOVED_GAS, "{}", done.gas);
        assert!(after.steps.len() < program(&text).steps.len());
    }
}
