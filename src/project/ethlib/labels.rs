//! The table for the label pass of `Bridge/Labels.lean`: what each run that
//! gets to a JUMPDEST is known to have on its stack, as far as a later jump,
//! STATICCALL or REVERT needs it.
//!
//! Not trusted. The kernel runs the pass with this table over the same bytes
//! and refuses a wrong one. A code that no table fits is refused here, with
//! the place and the reason.
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::{self, Write};

type Word = [u8; 32];
/// The known words on top of a stack, as `Known` there.
type Known = Vec<Option<Word>>;

/// `Osaka.Tx.arities`, a hex digit for each byte from 255 down: the words that
/// it takes, and 8 more if it leaves one. 7 is a byte that `block` names, or
/// that no code here has.
const ARITIES: &str = "7777777777ce7ffb777777777777777777777777777777777777777777777777777777777777777777777777777654327777777777777777777777777777777777777777777777777777777777777777732908777729229177777898888888899384983738988898777777777777777a79aaaa7aaa9aaaaa7777aabbaaaaaaa7";

/// Bounds for a code that puts one constant on another in a loop: the words of
/// a stack in the EVM, and the known words of all stacks together.
const DEEP: usize = 1024;
pub(super) const MOST: usize = 1 << 22;

/// Why no table fits.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Why {
    /// A closed call of another address than 1, or of one that is not known.
    Address,
    /// A STATICCALL whose gas is not known.
    Gas,
    /// Where a closed call answered zero the code does not revert, or not
    /// without data, or it makes another closed call.
    Doomed,
    /// A jump to a place that is not known, or that is no JUMPDEST of the code.
    Jump,
    /// The last instruction falls through, or its data is cut.
    Falls,
    /// An opcode that the pass does not know.
    Opcode,
    /// Too many different stacks.
    Many,
}

impl fmt::Display for Why {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(match self {
            Why::Address => "a closed STATICCALL of another address than 1",
            Why::Gas => "a STATICCALL whose gas is no constant",
            Why::Doomed => "with the status 0 of a closed STATICCALL the code does more than revert without data",
            Why::Jump => "a jump whose destination is no constant inside the code",
            Why::Falls => "the end of the code falls through",
            Why::Opcode => "an opcode without a rule",
            Why::Many => "too many different stacks",
        })
    }
}

/// Contexts by JUMPDEST, and what else a run reaches.
#[derive(Debug, Default, PartialEq)]
pub(super) struct Labels {
    at: BTreeMap<usize, BTreeSet<(Known, bool)>>,
    /// Each closed call.
    pub closed: Vec<usize>,
    pub copies: Vec<usize>,
    /// Each CREATE and CREATE2.
    pub makes: Vec<usize>,
    /// The words that count against `MOST`: one for each stack that the walk
    /// met, and those known on it.
    pub walked: usize,
}

/// A word on the stack: its value if known, and where on the stack at the
/// head of the block it was.
#[derive(Clone, Copy, Default)]
struct Slot {
    word: Option<Word>,
    from: Option<usize>,
}

/// The stack of a block, without an end: below it nothing is known.
struct Stack {
    top: Vec<Slot>,
    /// How many words of the head are gone or in `top`.
    taken: usize,
    used: BTreeSet<usize>,
}

impl Stack {
    fn reach(&mut self, n: usize) {
        while self.top.len() < n {
            self.top.insert(0, Slot { word: None, from: Some(self.taken) });
            self.taken += 1;
        }
    }

    fn pop(&mut self) -> Slot {
        self.reach(1);
        self.top.pop().unwrap()
    }

    fn drop(&mut self, n: usize) {
        self.reach(n);
        self.top.truncate(self.top.len() - n);
    }

    fn push(&mut self, word: Option<Word>) {
        self.top.push(Slot { word, from: None });
    }

    /// The word `n` below the top.
    fn peek(&mut self, n: usize) -> Slot {
        self.reach(n + 1);
        self.top[self.top.len() - 1 - n]
    }

    /// The value of a word that the pass reads.
    fn read(&mut self, slot: Slot) -> Option<Word> {
        self.used.extend(slot.from.filter(|_| slot.word.is_some()));
        slot.word
    }
}

/// A place where a block begins, with what is known there.
type Node = (usize, Known, bool);

/// The way to a node, and for each word that is known there its place at the
/// head of the block that it comes from.
struct Edge {
    to: usize,
    from: Vec<Option<usize>>,
}

struct Block {
    used: BTreeSet<usize>,
    edges: Vec<Edge>,
}

struct Walk<'a> {
    code: &'a [u8],
    dests: BTreeSet<usize>,
    index: HashMap<Node, usize>,
    nodes: Vec<Node>,
    reached: [BTreeSet<usize>; 3],
}

fn small(word: Word) -> Option<usize> {
    let (high, low) = word.split_at(28);
    high.iter().all(|&b| b == 0).then(|| u32::from_be_bytes(low.try_into().unwrap()) as usize)
}

const ZERO: Word = [0; 32];
const FULL: Word = [0xff; 32];

impl Walk<'_> {
    fn edge(&mut self, to: usize, stack: &Stack, doomed: bool) -> Edge {
        let slots = stack.top.iter().rev();
        let mut known: Known = slots.clone().map(|slot| slot.word).collect();
        while known.last().is_some_and(Option::is_none) {
            known.pop();
        }
        let from = slots.take(known.len()).map(|slot| slot.from).collect();
        let next = self.nodes.len();
        let node = (to, known, doomed);
        let to = *self.index.entry(node.clone()).or_insert(next);
        if to == next {
            self.nodes.push(node);
        }
        Edge { to, from }
    }

    fn dest(&self, word: Option<Word>, pc: usize) -> Result<usize, (usize, Why)> {
        word.and_then(small).filter(|to| self.dests.contains(to)).ok_or((pc, Why::Jump))
    }

    /// From a node to the next JUMPDEST, branch, closed call or end.
    fn block(&mut self, (mut pc, known, doomed): Node) -> Result<Block, (usize, Why)> {
        let taken = known.len();
        let top = known.iter().enumerate().rev().map(|(i, &word)| Slot { word, from: Some(i) }).collect();
        let mut stack = Stack { top, taken, used: BTreeSet::new() };
        let head = pc;
        let mut edges = vec![];
        loop {
            let Some(&op) = self.code.get(pc) else { return Err((self.code.len(), Why::Falls)) };
            let mut next = pc + 1;
            match op {
                0x5b if pc != head => {
                    edges.push(self.edge(pc, &stack, doomed));
                    break;
                }
                0x5f..=0x7f => {
                    next += usize::from(op - 0x5f);
                    let data = self.code.get(pc + 1..next).ok_or((pc, Why::Falls))?;
                    let mut word = ZERO;
                    word[32 - data.len()..].copy_from_slice(data);
                    stack.push(Some(word));
                }
                0x80..=0x8f => {
                    let slot = stack.peek(usize::from(op - 0x80));
                    stack.top.push(slot);
                }
                0x90..=0x9f => {
                    let n = usize::from(op - 0x8f);
                    stack.peek(n);
                    let last = stack.top.len() - 1;
                    stack.top.swap(last, last - n);
                }
                0x19 => {
                    let Slot { word, from } = stack.pop();
                    stack.top.push(Slot { word: word.map(|word| word.map(|b| !b)), from });
                }
                0x56 => {
                    let to = stack.pop();
                    let to = stack.read(to);
                    let to = self.dest(to, pc)?;
                    edges.push(self.edge(to, &stack, doomed));
                    break;
                }
                0x57 => {
                    let (to, status) = (stack.pop(), stack.pop());
                    // Only a doomed run has to know which way it goes.
                    let status = if doomed { stack.read(status) } else { None };
                    if status != Some(ZERO) {
                        let to = stack.read(to);
                        let to = self.dest(to, pc)?;
                        edges.push(self.edge(to, &stack, doomed));
                    }
                    if status.is_none_or(|word| word == ZERO) {
                        edges.push(self.edge(next, &stack, doomed));
                    }
                    break;
                }
                0xfa => {
                    let (gas, address) = (stack.pop(), stack.pop());
                    let gas = stack.read(gas).ok_or((pc, Why::Gas))?;
                    stack.drop(4);
                    stack.push(None);
                    if gas == FULL {
                        if doomed {
                            return Err((pc, Why::Doomed));
                        }
                        if stack.read(address).and_then(small) != Some(1) {
                            return Err((pc, Why::Address));
                        }
                        self.reached[0].insert(pc);
                        edges.push(self.edge(next, &stack, false));
                        stack.pop();
                        stack.push(Some(ZERO));
                        edges.push(self.edge(next, &stack, true));
                        break;
                    }
                }
                0xfd => {
                    let size = stack.peek(1);
                    if doomed && stack.read(size) != Some(ZERO) {
                        return Err((pc, Why::Doomed));
                    }
                    break;
                }
                0x00 | 0xf3 | 0xff if doomed => return Err((pc, Why::Doomed)),
                0x00 | 0xf3 | 0xff => break,
                _ => {
                    let digit = char::from(ARITIES.as_bytes()[255 - usize::from(op)]).to_digit(16).unwrap();
                    if digit == 7 {
                        return Err((pc, Why::Opcode));
                    }
                    match op {
                        0x3c => drop(self.reached[1].insert(pc)),
                        0xf0 | 0xf5 => drop(self.reached[2].insert(pc)),
                        _ => {}
                    }
                    stack.drop(digit as usize % 8);
                    if digit >= 8 {
                        stack.push(None);
                    }
                }
            }
            pc = next;
        }
        Ok(Block { used: stack.used, edges })
    }
}

impl Labels {
    /// Follow the code from its first byte, then keep of each stack only what
    /// some later instruction reads.
    pub(super) fn of(code: &[u8]) -> Result<Self, (usize, Why)> {
        let mut dests = BTreeSet::new();
        let mut at = 0;
        while let Some(&op) = code.get(at) {
            if op == 0x5b {
                dests.insert(at);
            }
            at += 1 + if (0x60..=0x7f).contains(&op) { usize::from(op - 0x5f) } else { 0 };
        }
        let first: Node = (0, vec![], false);
        let mut walk = Walk { code, dests, index: HashMap::from([(first.clone(), 0)]), nodes: vec![first], reached: Default::default() };
        let mut blocks = vec![];
        let mut words = 0;
        while let Some(node) = walk.nodes.get(blocks.len()).cloned() {
            words += 1 + node.1.len();
            if node.1.len() > DEEP || words > MOST {
                return Err((node.0, Why::Many));
            }
            blocks.push(walk.block(node)?);
        }

        let mut before = vec![vec![]; blocks.len()];
        for (i, block) in blocks.iter().enumerate() {
            for edge in &block.edges {
                before[edge.to].push((i, &edge.from));
            }
        }
        let mut needs: Vec<_> = blocks.iter().map(|block| block.used.clone()).collect();
        let mut work: Vec<_> = (0..blocks.len()).collect();
        while let Some(i) = work.pop() {
            for &(j, from) in &before[i] {
                let more: Vec<_> = needs[i].iter().filter_map(|&k| from[k]).filter(|k| !needs[j].contains(k)).collect();
                if !more.is_empty() {
                    needs[j].extend(more);
                    work.push(j);
                }
            }
        }

        let mut at: BTreeMap<_, BTreeSet<_>> = BTreeMap::new();
        for ((pc, known, doomed), need) in walk.nodes.iter().zip(&needs) {
            if walk.dests.contains(pc) {
                let depth = need.last().map_or(0, |last| last + 1);
                let known = (0..depth).map(|i| known[i].filter(|_| need.contains(&i))).collect();
                at.entry(*pc).or_default().insert((known, *doomed));
            }
        }
        let [closed, copies, makes] = walk.reached.map(|pcs| pcs.into_iter().collect());
        Ok(Self { at, closed, copies, makes, walked: words })
    }

    /// The table as a term of Lean, a literal that the kernel reads at once.
    pub(super) fn term(&self) -> String {
        let mut entries = BTreeMap::new();
        for (&pc, labels) in &self.at {
            let labels: Vec<_> = labels.iter().map(|(known, doomed)| {
                let words: Vec<_> = known.iter().map(|word| match word {
                    None => "none".to_owned(),
                    Some(word) => format!("some {}", number(word)),
                }).collect();
                format!("([{}],{doomed})", words.join(","))
            }).collect();
            entries.insert(pc, format!("[{}]", labels.join(",")));
        }
        let mut text = String::new();
        trie(&entries, &mut text);
        text
    }

    /// How many contexts there are, at how many places.
    pub(super) fn size(&self) -> (usize, usize) {
        (self.at.values().map(BTreeSet::len).sum(), self.at.len())
    }
}

fn number(word: &Word) -> String {
    match small(*word) {
        Some(n) => n.to_string(),
        None => word.iter().fold("0x".to_owned(), |mut hex, b| {
            write!(hex, "{b:02x}").unwrap();
            hex
        }),
    }
}

/// `Tarn.Trie`: 0 is at the root, odd places go left and even ones right.
fn trie(entries: &BTreeMap<usize, String>, text: &mut String) {
    if entries.is_empty() {
        text.push_str(".nil");
        return;
    }
    let side = |odd: usize| entries.iter().filter(|(pc, _)| **pc > 0 && *pc % 2 == odd)
        .map(|(pc, entry)| ((pc - 1) / 2, entry.clone())).collect();
    match entries.get(&0) {
        Some(entry) => write!(text, ".node (some {entry})").unwrap(),
        None => text.push_str(".node none"),
    }
    for odd in [1, 0] {
        let part: BTreeMap<_, _> = side(odd);
        // One line for each entry keeps the lines of a long table short.
        text.push_str(if part.is_empty() { " " } else { "\n (" });
        trie(&part, text);
        text.push_str(if part.is_empty() { "" } else { ")" });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The routine of `Bridge/Labels.lean`: at 7 a closed call of ecrecover,
    /// back to 5 by the word below its own.
    const ROUTINE: [u8; 25] = [0x60, 5, 0x60, 7, 0x56, 0x5b, 0, 0x5b, 0x5f, 0x5f, 0x5f, 0x5f, 0x60, 1, 0x5f, 0x19, 0xfa,
        0x60, 23, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x56];

    fn with(changes: &[(usize, u8)]) -> Vec<u8> {
        let mut code = ROUTINE.to_vec();
        for &(at, byte) in changes {
            code[at] = byte;
        }
        code
    }

    #[test]
    fn the_arities_are_those_that_the_kernel_reads() {
        let source = include_str!("../../../bridges/ethlib/Bridge/Labels.lean");

        assert!(source.contains(&format!("  0x{ARITIES}\n")));
        assert_eq!(ARITIES.len(), 256);
    }

    #[test]
    fn the_table_keeps_the_return_address_and_nothing_else() {
        let five = |n| BTreeSet::from([((0..n).map(|_| Some({ let mut w = ZERO; w[31] = 5; w })).collect::<Known>(), false)]);

        let labels = Labels::of(&ROUTINE).unwrap();

        assert_eq!(labels.at, BTreeMap::from([(5, five(0)), (7, five(1)), (23, five(1))]));
        assert_eq!((labels.closed.as_slice(), labels.size(), labels.walked), (&[16][..], (3, 3), 16));
        assert_eq!(labels.term().split_whitespace().collect::<Vec<_>>().join(" "),
            ".node none (.node none (.node none (.node (some [([some 5],false)]) .nil (.node (some [([some 5],false)]) .nil .nil)) .nil) (.node (some [([],false)]) .nil .nil)) .nil");
    }

    #[test]
    fn a_routine_has_a_label_for_each_caller_and_a_loop_an_end() {
        // One way of a branch jumps to the routine at 14 and the other falls
        // into it. It returns to 16 or 18.
        let calls = [0x36, 0x60, 9, 0x57, 0x60, 16, 0x60, 14, 0x56, 0x5b, 0x60, 18, 0x5f, 0x50, 0x5b, 0x56, 0x5b, 0, 0x5b, 0];
        let turns = [0x5f, 0x5b, 0x60, 1, 0x01, 0x80, 0x60, 1, 0x57, 0x00];
        let grows = [0x5b, 0x60, 1, 0x5f, 0x56];

        assert_eq!(Labels::of(&calls).unwrap().at[&14].len(), 2);
        assert_eq!(Labels::of(&turns).unwrap().at[&1], BTreeSet::from([(vec![], false)]));
        assert_eq!(Labels::of(&grows), Err((0, Why::Many)));
    }

    #[test]
    fn each_step_that_the_kernel_refuses_has_its_reason() {
        for (changes, at, why) in [
            (&[(1, 6)][..], 24, Why::Jump),
            (&[(1, 25)], 24, Why::Jump),
            (&[(13, 2)], 16, Why::Address),
            (&[(12, 0x36), (13, 0x35)], 16, Why::Address),
            (&[(14, 0x5a)], 16, Why::Gas),
            (&[(22, 0xf3)], 22, Why::Doomed),
            (&[(22, 0x00)], 22, Why::Doomed),
            (&[(20, 0x36)], 22, Why::Doomed),
            (&[(17, 0x50), (18, 0x5b)], 6, Why::Doomed),
            (&[(21, 0xe6)], 21, Why::Opcode),
        ] {
            let found = Labels::of(&with(changes));
            assert_eq!(found.as_ref().map(|_| ()), Err(&(at, why)), "{changes:?}");
        }
        assert_eq!(Labels::of(&ROUTINE[..23]), Err((19, Why::Jump)));
        assert_eq!(Labels::of(&[0x61, 0]), Err((0, Why::Falls)));
    }

    #[test]
    fn a_call_with_another_gas_is_a_question_and_dead_code_is_not_read() {
        let open = [&ROUTINE[..12], &[0x5f, 0x60, 1, 0x19], &ROUTINE[16..]].concat();
        let dead = [0x5f, 0x3c, 0xf0, 0x00, 0x3c, 0xf5, 0xfe];

        assert!(Labels::of(&open).unwrap().closed.is_empty());
        let found = Labels::of(&dead).unwrap();
        assert_eq!((found.copies, found.makes), (vec![1], vec![2]));
    }
}
