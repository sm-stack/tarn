//! Field graph -> EVM word operations, choosing where additions reduce mod p.
//!
//! Every value carries an upper bound. An addition whose operand bounds sum below
//! 2^256 is a plain ADD and stays unreduced, and so is a product whose
//! operand bounds multiply below it, a plain MUL; MULMOD and ADDMOD accept any
//! word. With a modulus of 31 or 64 bits most products fit; with one of 254
//! only a product with a small constant does.
//!
//! A function of the kernel is lowered once for the bounds every call gives
//! it: a field element reduced, a word as it is. A call reduces an argument
//! that is not so. Where its own additions reduce is searched as for the
//! kernel (`lower_fn`).

use crate::graph::{Requirement, hashed, Body, FGraph, FNode, Parts};
use crate::period::{self, Period, Shape};
use ruint::aliases::U256;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LOp {
    Effect(crate::graph::Effect, crate::graph::Parts, Option<u32>),
    Input(u32),
    Const(U256),
    Add(u32, u32),
    AddMod(u32, u32),
    MulMod(u32, u32),
    /// A product left unreduced: its operands' bounds multiply below 2^256.
    Mul(u32, u32),
    /// `a << k`, standing for k doublings.
    Shl(u32, u32),
    Mod(u32),
    /// The second where the first is not zero, the third where it is: a branch.
    Ite(u32, u32, u32),
    /// A word choice checked in one Select.run block by the region checker.
    Select(u32, u32, u32),
    /// Parameter `j` of the loop this is the body of.
    Var(u32),
    /// Component (second) of the state loop (first) of `Lowered::loops` ends in.
    LoopOut(u32, u32),
    /// p minus a word that is at most p: the field element `-x`.
    Neg(u32),
    /// The calldata word at this byte offset, as it is.
    Word(u32),
    /// This number, as it is.
    Num(U256),
    /// A word read as a field element: no instruction, another name.
    OfWord(u32),
    /// The second, shifted right by as many bits as the first says.
    Shr(u32, u32),
    Eq(u32, u32),
    /// 1 where the first is below the second.
    Lt(u32, u32),
    IsZero(u32),
    And(u32, u32),
    /// Arithmetic on exact words, one instruction each.
    WAdd(u32, u32),
    WSub(u32, u32),
    WMul(u32, u32),
    WDiv(u32, u32),
    WMod(u32, u32),
    Or(u32, u32),
    Xor(u32, u32),
    Not(u32),
    Clz(u32),
    WShl(u32, u32),
    WAddMod(u32, u32, u32),
    WMulMod(u32, u32, u32),
    ShlBy(u32, u32),
    ShrBy(u32, u32),
    Sar(u32, u32),
    SDiv(u32, u32),
    SMod(u32, u32),
    SLt(u32, u32),
    WExp(u32, u32),
    /// The entry of this table (first) of the body at the turns left, within
    /// the mask (second): read from memory, where the table is copied.
    Pick(u32, u32),
    /// Table, index, range check and relocation number at layout.
    Rom(u32, u32, bool, usize),
    /// The calldata word at the offset this word is.
    Read(u32),
    /// The length of the call's data, and the value sent with it.
    Size,
    Value,
    /// The turns a loop's body has left, as a word: its counter.
    Turns,
    /// The hash of that many of these words: stored from offset 0 on, then
    /// KECCAK256.
    Hash(u8, [u32; 4]),
    /// As `Ite`, but never on the stack: one of the two words of a `HashAt`,
    /// which memory comes to hold.
    Sel(u32, u32, u32),
    /// The hash of two words that a bit `b` puts in order, `[s, x, o0, o1,
    /// m0, m1]`: `m0` is `Sel(b, o0, x)`, `m1` is `Sel(b, x, o1)`, and `s` is
    /// `b` shifted left by 5, which is 0 or 32. `o0` is stored at 0 and `o1`
    /// at 32, then `x` at `s`: memory then holds `m0` and `m1`, with no
    /// branch.
    HashAt([u32; 6]),
    /// Byte `i` of a word: `(i, word)`.
    Byte(u32, u32),
    /// As `Read`, but never on the stack: its bytes are copied from the
    /// call's data to where a `HashPair` takes them.
    Data(u32),
    /// The hash of bytes of words: of each, as many bytes
    /// as its cut's second number from the byte that is its first. The
    /// bytes lie in memory one part after another from `window` on, each
    /// word stored so that its bytes come there; what is there already is
    /// not stored again (`Builder::hash_of`).
    HashOf(Parts),
    /// A `HashOf` whose parts `at` and `at + 1` are two `Sel` on a bit that
    /// puts a word and a calldata word in order. The last five are `[p, q,
    /// y, data, bit]`: `y` is stored at `p`, the place the bit gives it,
    /// and the bytes of `data`, a `Data`, are copied to `q`, the other.
    HashPair(Parts, u32, [u32; 5]),
    /// The word of memory at an address: an entry of an array
    /// (`arrays::flatten`).
    MLoad(u32),
    /// A word (second) stored at an address (first); its value is the
    /// base (third) of the array written, under a new name.
    MStore(u32, u32, u32),
    /// The base of a new array: where the code's own memory ends, or the
    /// address this is, the end of the array before.
    Base(Option<u32>),
    /// The hash of as many bytes of memory as (second) says from an
    /// address (first): of an array's entries.
    HashMem(u32, u32),
    HashPrefix(u32, u32, u32),
    /// Array, first entry, count, and the length where a clamp is needed.
    HashWindow(u32, u32, u32, Option<u32>),
    /// A single scratch lifetime, from the first write through KECCAK256.
    Slice(u32, u32, u32, Option<u32>),
    Pre(u32, u8, crate::graph::CallInput, Parts, (u32, bool)),
    /// As many bytes (second) of the call's data from an offset (first)
    /// copied to an address (third), an array's base; its value is that
    /// base, under a new name.
    CdCopy(u32, u32, u32),
    /// Select the payload length for a new array region.
    JoinLen(u32, u32, u32),
    /// Select the source and copy its payload into the reserved region.
    JoinCopy(u32, u32, u32, u32, u32),
    /// Bytes from one array region to a disjoint destination, leaving its base.
    MemCopy(u32, u32, u32),
    Reserve(u32, u32),
    Fill(u32, u32, u32),
    PackLow(u32, u32, u32, u8),
    After(u32, u32),
    Forward(u32, u32),
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum CostClass { O1, Dynamic, Call }

/// Logical memory windows, not absolute byte offsets. ZERO is the
/// out-of-bounds sentinel. NONE is the empty set. UNKNOWN is all of memory,
/// spills included: the checker holds no word of it after such a write.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MemDomain(u8);

impl MemDomain {
    pub const NONE: Self = Self(0);
    pub const ZERO: Self = Self(1);
    pub const HASH_SCRATCH: Self = Self(2);
    pub const ROM_SCRATCH: Self = Self(4);
    pub const ARRAYS: Self = Self(8);
    pub const PRECOMPILE_SCRATCH: Self = Self(16);
    pub const CALLDATA: Self = Self(32);
    pub const TABLES: Self = Self(64);
    pub const UNKNOWN: Self = Self(128);

    pub fn intersects(self, other: Self) -> bool { self.0 & other.0 != 0 }
}

impl std::ops::BitOr for MemDomain {
    type Output = Self;
    fn bitor(self, rhs: Self) -> Self { Self(self.0 | rhs.0) }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct OpTraits {
    pub pure: bool,
    pub may_trap: bool,
    pub cost: CostClass,
    pub reads: MemDomain,
    pub writes: MemDomain,
    pub speculatable: bool,
    /// Of an instruction while a buffer of bytes of any length is open.
    pub buffer: Option<Beneath>,
    /// The buffer that opens right after it. What is read from memory once it has
    /// run is read while that one is open.
    pub opens: Option<Beneath>,
}

/// What memory a buffer leaves to the words that outlast it.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Beneath {
    /// The operation that opens it.
    pub start: u32,
    /// How many words have room below it and the words in front of its bytes.
    pub places: u16,
    /// Whether there may be bytes in it already.
    pub filled: bool,
}

impl OpTraits {
    pub fn touches(self, domains: MemDomain) -> bool {
        (self.reads | self.writes).intersects(domains)
    }

    pub fn conflicts(self, other: Self) -> bool {
        self.touches(other.writes) || other.touches(self.writes)
    }
}

/// All projections of a physical operation share a single execution site.
#[derive(Clone, Copy, Eq, PartialEq, Hash)]
pub(crate) enum Invocation {
    Pre(u32, crate::graph::CallInput, Parts, (u32, bool)),
    Frame(u32),
}

impl LOp {
    pub(crate) fn invocation(&self) -> Option<Invocation> {
        match *self {
            Self::Pre(addr, _, kind, args, slot) => Some(Invocation::Pre(addr, kind, args, slot)),
            Self::LoopOut(l, _) => Some(Invocation::Frame(l)),
            _ => None,
        }
    }

    /// Exhaustive so every new lowering must declare its effects. Reads
    /// of immutable calldata are pure. Control and witness-only nodes
    /// are pinned even if they have no memory footprint.
    pub fn traits(&self) -> OpTraits {
        use CostClass::*;
        use LOp::*;
        use MemDomain as M;
        let pure = OpTraits { pure: true, may_trap: false, cost: O1,
            reads: M::NONE, writes: M::NONE, speculatable: true, buffer: None, opens: None };
        let pinned = OpTraits { speculatable: false, ..pure };
        let memory = |reads, writes, cost| OpTraits {
            pure: false, may_trap: true, reads, writes, cost, speculatable: false, buffer: None, opens: None,
        };
        let arrays = M::ARRAYS;
        let hash = M::HASH_SCRATCH;
        match *self {
            Const(_) | Num(_) | Var(_) | Value | Add(..) | AddMod(..) | Mul(..) | MulMod(..)
            | Mod(_) | Neg(_) | Shl(..) | OfWord(_) | Shr(..) | Eq(..) | Lt(..) | IsZero(_)
            | And(..) | WAdd(..) | WSub(..) | WMul(..) | WDiv(..) | WMod(..) | Or(..)
            | Xor(..) | Not(_) | Clz(_) | WShl(..) | WAddMod(..) | WMulMod(..) | ShlBy(..)
            | ShrBy(..) | Sar(..) | SDiv(..) | SMod(..) | SLt(..) | Byte(..) | JoinLen(..) => pure,
            Input(_) | Word(_) | Read(_) | Size => OpTraits { reads: M::CALLDATA, ..pure },
            WExp(..) => OpTraits { cost: Dynamic, ..pinned },
            Ite(..) | Sel(..) | Select(..) | Turns => pinned,
            Data(_) => OpTraits { reads: M::CALLDATA, ..pinned },
            Base(_) | After(..) | Forward(..) => OpTraits { reads: arrays, ..pinned },
            Pick(..) => memory(M::TABLES, M::NONE, O1),
            Rom(..) => memory(M::ROM_SCRATCH, M::ROM_SCRATCH, O1),
            MLoad(_) => memory(arrays | M::ZERO, M::NONE, O1),
            MStore(..) => memory(M::NONE, arrays | M::ZERO, O1),
            Effect(..) => memory(hash, hash, Dynamic),
            Hash(..) | HashOf(_) | HashAt(_) => memory(hash, hash, O1),
            HashPair(..) => memory(hash | M::CALLDATA, hash, O1),
            HashMem(..) | HashPrefix(..) | HashWindow(..) => memory(arrays, M::NONE, Dynamic),
            Slice(..) => memory(arrays | M::CALLDATA, arrays, Dynamic),
            CdCopy(..) => memory(M::CALLDATA, arrays, Dynamic),
            Reserve(..) => memory(M::NONE, arrays, Dynamic),
            MemCopy(..) | JoinCopy(..) | PackLow(..) | Fill(..) => memory(arrays, arrays, Dynamic),
            Pre(_, _, kind, ..) => {
                use crate::graph::CallInput::*;
                let input = match kind {
                    Words => M::NONE,
                    Calldata => M::CALLDATA,
                    Memory | BytePrefix => arrays,
                };
                memory(input | M::PRECOMPILE_SCRATCH, M::PRECOMPILE_SCRATCH, Call)
            }
            LoopOut(..) => {
                let frame = arrays | hash | M::ROM_SCRATCH | M::PRECOMPILE_SCRATCH | M::TABLES | M::ZERO;
                memory(frame | M::CALLDATA, frame, Call)
            }
        }
    }
}

/// Where in memory the bytes a hash of parts takes begin, so that every
/// word can be stored with its bytes in place, and where each part's lie.
pub fn window(cuts: &[(u8, u8)]) -> (usize, Vec<usize>) {
    let mut at = Vec::new();
    let mut total = 0usize;
    for &(_, len) in cuts {
        at.push(total);
        total += len as usize;
    }
    // A low byte is written by MSTORE8 at its destination. It needs
    // no leading space, even when it patches the first byte of a word.
    let start = (0..cuts.len()).filter(|&i| cuts[i] != (31, 1))
        .map(|i| (cuts[i].0 as usize).saturating_sub(at[i])).max().unwrap_or(0);
    (start, at.iter().map(|&a| start + a).collect())
}

impl LOp {
    /// The operations this one reads, each with whether it must be read as
    /// the exact word it is (a comparison, a shift, a branch condition) and
    /// not merely as a field element.
    pub fn reads(&self, word: bool) -> Vec<(u32, bool)> {
        match *self {
            LOp::Add(a, b) | LOp::AddMod(a, b) | LOp::MulMod(a, b) | LOp::Mul(a, b) => vec![(a, false), (b, false)],
            LOp::Shl(_, a) | LOp::Mod(a) | LOp::Neg(a) | LOp::OfWord(a) => vec![(a, false)],
            // The arms of an `Ite` that is a word are words too.
            LOp::Ite(c, x, y) => vec![(c, true), (x, word), (y, word)],
            LOp::Shr(_, a) | LOp::IsZero(a) | LOp::Not(a) | LOp::Clz(a) | LOp::WShl(_, a) => vec![(a, true)],
            LOp::Eq(a, b) | LOp::Lt(a, b) | LOp::And(a, b) => vec![(a, true), (b, true)],
            LOp::WAdd(a, b) | LOp::WSub(a, b) | LOp::WMul(a, b) | LOp::WDiv(a, b) | LOp::WMod(a, b) => vec![(a, true), (b, true)],
            LOp::Or(a, b) | LOp::Xor(a, b) => vec![(a, true), (b, true)],
            LOp::ShlBy(a, b) | LOp::ShrBy(a, b) | LOp::Sar(a, b) => vec![(a, true), (b, true)],
            LOp::SDiv(a, b) | LOp::SMod(a, b) | LOp::SLt(a, b) | LOp::WExp(a, b) => vec![(a, true), (b, true)],
            LOp::WAddMod(a, b, n) | LOp::WMulMod(a, b, n) => vec![(a, true), (b, true), (n, true)],
            LOp::Read(a) | LOp::Data(a) => vec![(a, true)],
            LOp::Byte(a, b) => vec![(a, true), (b, true)],
            LOp::Effect(_, xs, prev) => xs.words().into_iter().chain(prev).map(|i| (i, true)).collect(),
            LOp::HashOf(parts) => parts.words().into_iter().map(|word| (word, true)).collect(),
            LOp::HashPair(parts, _, place) => parts.words().into_iter().chain(place).map(|word| (word, true)).collect(),
            LOp::Hash(count, words) => hashed(count, &words).iter().map(|&word| (word, true)).collect(),
            LOp::JoinCopy(c, x, y, n, d) => [c, x, y, n, d].map(|a| (a, true)).to_vec(),
            LOp::Select(c, x, y) | LOp::JoinLen(c, x, y) | LOp::Sel(c, x, y) => vec![(c, true), (x, true), (y, true)],
            LOp::HashAt(all) => all.iter().map(|&word| (word, true)).collect(),
            LOp::Forward(a, _) | LOp::Rom(_, a, ..) | LOp::MLoad(a) => vec![(a, true)],
            LOp::MStore(a, v, base) => vec![(a, true), (v, true), (base, true)],
            LOp::Base(end) => end.map(|end| (end, true)).into_iter().collect(),
            LOp::Pre(_, _, _, xs, (b, _)) => xs.words().into_iter().chain([b]).map(|x| (x, true)).collect(),
            LOp::Slice(b, o, n, p) => [b, o, n].into_iter().chain(p).map(|x| (x, true)).collect(),
            LOp::HashPrefix(a, l, n) => vec![(a, true), (l, true), (n, true)],
            LOp::HashWindow(a, s, n, l) => [a, s, n].into_iter().chain(l).map(|x| (x, true)).collect(),
            LOp::HashMem(a, len) => vec![(a, true), (len, true)],
            LOp::Reserve(a, b) | LOp::After(a, b) => vec![(a, true), (b, true)],
            LOp::Fill(off, len, base) | LOp::PackLow(off, len, base, _) | LOp::MemCopy(off, len, base) => vec![(off, true), (len, true), (base, true)],
            LOp::CdCopy(off, len, base) => vec![(off, true), (len, true), (base, true)],
            LOp::Input(_) | LOp::Const(_) | LOp::Var(_) | LOp::LoopOut(..) | LOp::Word(_) | LOp::Num(_) | LOp::Pick(..) => vec![],
            LOp::Size | LOp::Value | LOp::Turns => vec![],
        }
    }

    /// The same operation reading other values, in the order `reads` gives.
    pub fn reading(&self, to: &[u32]) -> LOp {
        match *self {
            LOp::Add(..) => LOp::Add(to[0], to[1]),
            LOp::AddMod(..) => LOp::AddMod(to[0], to[1]),
            LOp::MulMod(..) => LOp::MulMod(to[0], to[1]),
            LOp::Mul(..) => LOp::Mul(to[0], to[1]),
            LOp::Shl(k, _) => LOp::Shl(k, to[0]),
            LOp::Mod(_) => LOp::Mod(to[0]),
            LOp::Neg(_) => LOp::Neg(to[0]),
            LOp::OfWord(_) => LOp::OfWord(to[0]),
            LOp::Ite(..) => LOp::Ite(to[0], to[1], to[2]),
            LOp::Shr(k, _) => LOp::Shr(k, to[0]),
            LOp::IsZero(_) => LOp::IsZero(to[0]),
            LOp::Eq(..) => LOp::Eq(to[0], to[1]),
            LOp::Lt(..) => LOp::Lt(to[0], to[1]),
            LOp::And(..) => LOp::And(to[0], to[1]),
            LOp::WAdd(..) => LOp::WAdd(to[0], to[1]),
            LOp::WSub(..) => LOp::WSub(to[0], to[1]),
            LOp::WMul(..) => LOp::WMul(to[0], to[1]),
            LOp::WDiv(..) => LOp::WDiv(to[0], to[1]),
            LOp::WMod(..) => LOp::WMod(to[0], to[1]),
            LOp::Or(..) => LOp::Or(to[0], to[1]),
            LOp::Xor(..) => LOp::Xor(to[0], to[1]),
            LOp::Clz(_) => LOp::Clz(to[0]),
            LOp::Not(_) => LOp::Not(to[0]),
            LOp::WShl(k, _) => LOp::WShl(k, to[0]),
            LOp::WAddMod(..) => LOp::WAddMod(to[0], to[1], to[2]),
            LOp::WMulMod(..) => LOp::WMulMod(to[0], to[1], to[2]),
            LOp::ShlBy(..) => LOp::ShlBy(to[0], to[1]),
            LOp::ShrBy(..) => LOp::ShrBy(to[0], to[1]),
            LOp::Sar(..) => LOp::Sar(to[0], to[1]),
            LOp::SDiv(..) => LOp::SDiv(to[0], to[1]),
            LOp::SMod(..) => LOp::SMod(to[0], to[1]),
            LOp::SLt(..) => LOp::SLt(to[0], to[1]),
            LOp::WExp(..) => LOp::WExp(to[0], to[1]),
            LOp::Read(_) => LOp::Read(to[0]),
            LOp::Data(_) => LOp::Data(to[0]),
            LOp::Byte(..) => LOp::Byte(to[0], to[1]),
            LOp::Effect(op, xs, prev) => {
                let n = xs.words().len();
                LOp::Effect(op, xs.of(&to[..n]), prev.map(|_| to[n]))
            }
            LOp::HashOf(parts) => LOp::HashOf(parts.of(&to[..parts.words().len()])),
            LOp::HashPair(parts, at, _) => {
                let count = parts.words().len();
                let mut place = [0u32; 5];
                place.copy_from_slice(&to[count..count + 5]);
                LOp::HashPair(parts.of(&to[..count]), at, place)
            }
            LOp::Hash(count, _) => {
                let mut words = [0u32; 4];
                words[..count as usize].copy_from_slice(&to[..count as usize]);
                LOp::Hash(count, words)
            }
            LOp::Select(..) => LOp::Select(to[0], to[1], to[2]),
            LOp::Sel(..) => LOp::Sel(to[0], to[1], to[2]),
            LOp::Rom(t, _, test, off) => LOp::Rom(t, to[0], test, off),
            LOp::MLoad(_) => LOp::MLoad(to[0]),
            LOp::MStore(..) => LOp::MStore(to[0], to[1], to[2]),
            LOp::Base(Some(_)) => LOp::Base(Some(to[0])),
            LOp::Pre(a, ok, data, xs, (_, clear)) => LOp::Pre(a, ok, data, xs.of(&to[..to.len()-1]), (to[to.len()-1], clear)),
            LOp::Slice(_, _, _, p) => LOp::Slice(to[0], to[1], to[2], p.map(|_| to[3])),
            LOp::HashPrefix(..) => LOp::HashPrefix(to[0], to[1], to[2]),
            LOp::HashWindow(_, _, _, l) => LOp::HashWindow(to[0], to[1], to[2], l.map(|_| to[3])),
            LOp::HashMem(..) => LOp::HashMem(to[0], to[1]),
            LOp::PackLow(_, _, _, w) => LOp::PackLow(to[0], to[1], to[2], w),
            LOp::Reserve(..) => LOp::Reserve(to[0], to[1]),
            LOp::Fill(..) => LOp::Fill(to[0], to[1], to[2]),
            LOp::Forward(_, id) => LOp::Forward(to[0], id),
            LOp::After(..) => LOp::After(to[0], to[1]),
            LOp::JoinLen(..) => LOp::JoinLen(to[0], to[1], to[2]),
            LOp::JoinCopy(..) => LOp::JoinCopy(to[0], to[1], to[2], to[3], to[4]),
            LOp::MemCopy(..) => LOp::MemCopy(to[0], to[1], to[2]),
            LOp::CdCopy(..) => LOp::CdCopy(to[0], to[1], to[2]),
            LOp::HashAt(_) => {
                let mut all = [0u32; 6];
                all.copy_from_slice(&to[..6]);
                LOp::HashAt(all)
            }
            leaf => leaf,
        }
    }
}

/// A loop whose number of turns is an input, lowered.
#[derive(Clone)]
pub struct LoopLow {
    /// Physical stack slots elided by the array layout. Logical indices,
    /// including those of the bounds certificates, never change.
    pub omitted: Vec<usize>,
    /// The body; its outputs are the next state.
    pub body: Lowered,
    /// Upper bound of each state component at the head of every turn.
    pub head: Vec<U256>,
    /// The kernel's operations the state starts from.
    pub init: Vec<u32>,
    /// The kernel's operation that is the number of turns, an exact word;
    /// none where the body is a function, called once on `init`.
    pub count: Option<u32>,
    /// Which components of the state are kept as words.
    pub words: Vec<bool>,
    /// The body's number in the source.
    pub number: u32,
    /// For a function, which of its results are read as words: those leave
    /// it as the exact word. Empty for a loop.
    pub exact: Vec<bool>,
}

impl LoopLow {
    /// A word-only helper is total if every operation it can reach is
    /// total. This permits an ordered mask to consume its projection.
    /// The call still has its ordinary stack and memory clobbers.
    fn total(&self) -> bool {
        self.count.is_none() && self.body.requires.is_empty() && self.body.ran.is_empty()
            && self.body.stop_at.is_none() && self.body.held.is_empty()
            && self.body.ops.iter().all(|op| matches!(op, LOp::LoopOut(..)) || op.traits().speculatable)
            && self.body.loops.iter().all(Self::total)
    }
}

#[derive(Clone)]
pub struct Lowered {
    /// Live operations only, in dependency order.
    pub ops: Vec<LOp>,
    pub outputs: Vec<u32>,
    /// Modelled gas, used only to compare reduction placements.
    pub cost: u64,
    /// Lowered id of each recorded node, or u32::MAX where it is dead.
    index_of: Vec<u32>,
    /// Upper bound of each operation's value.
    pub bound: Vec<U256>,
    /// The recorded node each operation computes; for a MOD, the node it reduces.
    pub origin: Vec<u32>,
    /// Whether each operation's value is a word kept as it is, not a field element.
    pub word: Vec<bool>,
    pub loops: Vec<LoopLow>,
    /// Live body effects, shared by all projections in the caller.
    effects: Option<(MemDomain, MemDomain)>,
    /// The operations whose exact word must be nonzero, each with the data the
    /// kernel reverts with if it is the first that is not.
    pub requires: Vec<Requirement>,
    /// (number of preceding direct tests, required loop). These are
    /// scheduling barriers, never extra nonzero checks on a projection.
    pub ran: Vec<(usize, u32)>,
    /// The tables `Pick` operations name.
    pub tables: crate::graph::Tables,
    /// The graph's modulus: p, where a comment here says p.
    pub modulus: U256,
    /// Of a loop's body: the operation that ends the loop where its word is
    /// not zero (`Body::stop`). A body with one, or that requires, keeps its
    /// choices as choices: a turn of it is laid out by its ways.
    pub stop_at: Option<u32>,
    /// Set by the layout of a turn that branches on the stop itself
    /// (`structured::stop_alone`): the stop is then among what is laid out.
    pub stop_branch: bool,
    /// The operations that may run only on a way where tests came out
    /// so (`FGraph::held`), each test an operation here.
    pub held: HashMap<u32, Vec<(u32, bool)>>,
}

pub(crate) fn slice_cost(prefix: Option<u32>) -> u32 {
    if prefix.is_some() { 66 } else { 42 }
}

/// WindowHash.program, or WindowHash.direct without a length.
pub(crate) fn window_cost(len: Option<u32>) -> u32 {
    if len.is_some() { 109 } else { 51 }
}

/// Warm STATICCALL and its surrounding instructions. Variable callee
/// work is charged by revm, outside the layout model.
pub(crate) fn pre_cost(data: crate::graph::CallInput, count: u32, clear: bool) -> u32 {
    if data == crate::graph::CallInput::Memory { return 140; }
    let input = if data == crate::graph::CallInput::Calldata { 21 } else { 15 * count + if count == 0 { 5 } else { 6 } };
    let wipe = if clear { 28 + 3 * (count + 1) } else { 0 };
    149 + input + wipe
}

fn model_cost(op: &LOp) -> u64 {
    match op {
        LOp::Input(_) => 6,
        LOp::Const(_) => 0,
        LOp::Add(..) => 3,
        LOp::Mul(..) => 5,
        LOp::Shl(..) => 6,
        // ADDMOD/MULMOD 8, MOD 5, plus the DUP that fetches p.
        LOp::AddMod(..) | LOp::MulMod(..) => 11,
        LOp::Mod(_) => 8,
        // PUSH2 and JUMPI, and on one side the jump to the join.
        LOp::Ite(..) => 25,
        LOp::Var(_) | LOp::LoopOut(..) | LOp::OfWord(_) | LOp::Num(_) | LOp::Turns => 0,
        LOp::Read(_) => 3,
        LOp::Data(_) => 0,
        LOp::Byte(..) => 3,
        // A store a part, the length and the offset, and 30 with 6 a word.
        LOp::HashOf(parts) | LOp::HashPair(parts, ..) => {
            let cuts = parts.cuts();
            let bytes: u64 = cuts.iter().map(|&(_, len)| len as u64).sum();
            36 + 6 * cuts.len() as u64 + 6 * bytes.div_ceil(32)
        }
        // A PUSH and an MSTORE a word, the length and the offset, and 30 with 6 a word.
        LOp::Effect(..) => 0, // State-dependent. Never price competing storage rewrites.
        LOp::Hash(count, _) => 35 + 12 * *count as u64,
        LOp::Sel(..) => 0,
        // Two words stored at fixed places, a third where the bit says, and the hash of both.
        LOp::HashAt(_) => 14 + 3 + 47,
        LOp::Size | LOp::Value => 2,
        LOp::Word(_) => 6,
        LOp::Neg(_) => 6,
        LOp::Shr(..) | LOp::Eq(..) | LOp::Lt(..) | LOp::IsZero(_) | LOp::And(..) => 3,
        LOp::Clz(_) => 5,
        LOp::WAdd(..) | LOp::WSub(..) | LOp::Or(..) | LOp::Xor(..) | LOp::Not(_) | LOp::WShl(..) => 3,
        LOp::WMul(..) | LOp::WDiv(..) | LOp::WMod(..) => 5,
        LOp::WAddMod(..) | LOp::WMulMod(..) => 8,
        LOp::ShlBy(..) | LOp::ShrBy(..) | LOp::Sar(..) | LOp::SLt(..) => 3,
        LOp::SDiv(..) | LOp::SMod(..) => 5,
        // 10, and 50 for each byte of the exponent: here, one byte.
        LOp::WExp(..) => 60,
        // DUP, mask, AND, shift, SHL, base, ADD, MLOAD.
        LOp::Pick(..) => 24,
        LOp::Forward(..) => 1,
        LOp::Rom(_, _, test, _) => 39 + if *test { 25 } else { 0 },
        LOp::MLoad(_) | LOp::MStore(..) | LOp::Base(None) => 3,
        LOp::JoinLen(..) | LOp::Select(..) => 23,
        LOp::JoinCopy(..) => 29,
        // And 3 a word, which the call gives.
        LOp::PackLow(..) | LOp::Reserve(..) | LOp::Fill(..) | LOp::After(..) | LOp::MemCopy(..) => 3,
        LOp::CdCopy(..) => 3,
        LOp::Base(Some(_)) => 0,
        LOp::Pre(_, _, data, xs, (_, clear)) => u64::from(pre_cost(*data, xs.words().len() as u32, *clear)),
        // The model adds 3 per copied word and 6 per hashed word at run time.
        LOp::Slice(_, _, _, p) => u64::from(slice_cost(*p)),
        LOp::HashPrefix(..) => 70,
        LOp::HashWindow(_, _, _, l) => u64::from(window_cost(*l)),
        LOp::HashMem(..) => 30,
    }
}

/// Lower with the additions in `forced` reduced even where a plain ADD would fit.
fn lower_with(g: &FGraph, outputs: &[u32], forced: &HashSet<u32>, shifts: bool) -> Lowered {
    lower_graph(g, outputs, forced, shifts, &[], true, &[], &[], &[], false, Choices::default())
}

thread_local! {
    /// The functions lowered so far for the kernel being lowered, by the
    /// body's number, the bounds of its arguments and which results are
    /// read as words: the search over the kernel's own reductions lowers
    /// the kernel many times, and each function once.
    static FUNCTIONS: std::cell::RefCell<HashMap<(u32, Vec<U256>, Vec<bool>), Lowered>> = std::cell::RefCell::new(HashMap::new());
}

/// Scalar certificates name intermediate arithmetic nodes. Region witnesses
/// name only the final choice, so its mask must stay local to one instruction
/// sequence, even when several limbs test the same condition.
#[derive(Clone, Copy, Default)]
pub struct Choices {
    pub jumps: bool,
    pub regions: bool,
}

/// A function's body, lowered for arguments within `args`: field elements
/// reduced, words as they are. Result `j` leaves it as the exact word where
/// `exact[j]`, and within whatever bound it comes to where not. Where to reduce
/// is searched as for the kernel itself, by the same hill-climb over its
/// additions and the products left unreduced. Without it the permutation
/// as a function kept 194 ADDMODs where the kernel's own search leaves 92.
fn lower_fn(number: u32, body: &Body, bodies: &[Body], args: &[U256], exact: &[bool], choices: Choices) -> Lowered {
    let key = (number, args.to_vec(), exact.to_vec());
    if let Some(found) = FUNCTIONS.with(|known| known.borrow().get(&key).cloned()) {
        return found;
    }
    let g = &body.graph;
    let asks = body_checks(body);
    let run = |forced: &HashSet<u32>| {
        let mut forced = forced.clone();
        loop {
            let mut low = lower_graph(g, &body.next, &forced, false, args, false, bodies, &asks, exact, false, choices);
            attach_checks(body, &mut low);
            // A product left unreduced and then reduced is one MULMOD instead.
            let again = low.reduced_products();
            if again.is_empty() {
                return low;
            }
            forced.extend(again);
        }
    };
    let mut forced: HashSet<u32> = HashSet::new();
    let mut best = run(&forced);
    let mut candidates: Vec<u32> = (0..g.nodes.len() as u32).filter(|id| is_add(g, *id)).collect();
    candidates.extend(best.lazy_products());
    loop {
        let mut improved = false;
        for &id in &candidates {
            let was = forced.contains(&id);
            flip(&mut forced, &[id], !was);
            let trial = run(&forced);
            if trial.cost < best.cost {
                best = trial;
                improved = true;
            } else {
                flip(&mut forced, &[id], was);
            }
        }
        if !improved {
            break;
        }
    }
    FUNCTIONS.with(|known| known.borrow_mut().insert(key, best.clone()));
    best
}

fn body_checks(body: &Body) -> Vec<u32> {
    // What a turn asks and its stop are read as exact words, after what it leaves.
    let mut asks: Vec<u32> = body.requires.iter().map(|(r, _, _)| *r).chain(body.stop).collect();
    // Keep a projection even if the only observable result is failure.
    asks.extend(body.ran.iter().map(|r| r.1));
    asks.extend(body.requires.iter().flat_map(|q| q.2.iter().copied()));
    asks
}

fn attach_checks(body: &Body, low: &mut Lowered) {
    let direct = body.requires.len() + usize::from(body.stop.is_some());
    let mut payloads = low.requires.split_off(direct + body.ran.len()).into_iter();
    for ((at, _), (projection, _, _)) in body.ran.iter().zip(low.requires.drain(direct..)) {
        let LOp::LoopOut(l, _) = low.ops[projection as usize] else { panic!("expected loop projection") };
        low.ran.push((*at, l));
    }
    if body.stop.is_some() {
        low.stop_at = low.requires.pop().map(|(at, _, _)| at);
    }
    for (lowered, (_, data, args)) in low.requires.iter_mut().zip(&body.requires) {
        lowered.1 = data.clone();
        lowered.2 = payloads.by_ref().take(args.len()).map(|q| q.0).collect();
    }
}

/// One turn of a loop whose state starts within `init`: its body lowered, and
/// the bound each state component keeps at the head of every turn.
fn lower_body(body: &Body, bodies: &[Body], init: &[U256], choices: Choices) -> (Lowered, Vec<U256>) {
    // A component kept as a word leaves the turn as the exact word.
    let words = body.words();
    // What is carried to the next turn is reduced, so the bounds settle.
    let forced: HashSet<u32> = body.next.iter().copied().filter(|&o| is_sum_or_product(&body.graph, o)).collect();
    let mut forced = forced;
    let mut head = init.to_vec();
    let asks = body_checks(body);
    forced.extend(asks.iter().copied().filter(|&r| is_sum_or_product(&body.graph, r)));
    loop {
        let mut low = lower_graph(&body.graph, &body.next, &forced, false, &head, false, bodies, &asks, &words, !body.ends(), choices);
        attach_checks(body, &mut low);
        // A product left unreduced and then reduced is one MULMOD instead.
        let again = low.reduced_products();
        if !again.is_empty() {
            forced.extend(again);
            continue;
        }
        let widened: Vec<U256> = head.iter().zip(&low.outputs).map(|(h, &o)| (*h).max(low.bound[o as usize])).collect();
        if widened == head {
            return (low, head);
        }
        head = widened;
    }
}

/// `vars` bounds the graph's parameters, if it is a loop body. Outputs are made
/// canonical only where `canonical`: a body's are not, they are the next state.
///
/// Where an operation must read a field element as the exact word it is, and
/// the element is not known to be below p, a MOD right after the element's own
/// operation gives the copy that is read.
///
/// With `masks` the graph is a turn of a loop, where no branch is laid out:
/// a choice between words is computed with no branch, an ADD of one and
/// the product of their difference with ISZERO of the condition (the
/// upper checker's `maskOk`).
#[allow(clippy::too_many_arguments)]
fn lower_graph(
    g: &FGraph,
    outputs: &[u32],
    forced: &HashSet<u32>,
    shifts: bool,
    vars: &[U256],
    canonical: bool,
    bodies: &[Body],
    requires: &[u32],
    exact_outs: &[bool],
    masks: bool,
    choices: Choices,
) -> Lowered {
    // Output `i` is the exact value: all of a kernel's, and of a body's the
    // components kept as words.
    let canon = |i: usize| canonical || exact_outs.get(i).copied().unwrap_or(false);
    let n = g.nodes.len();
    let mut ops: Vec<LOp> = Vec::with_capacity(n);
    let mut bound: Vec<U256> = Vec::with_capacity(n);
    let mut word: Vec<bool> = Vec::with_capacity(n);
    // The nodes some reader needs reduced.
    let mut reduce = vec![false; n];
    // The nodes every reader takes the reduced copy of.
    let mut early = vec![false; n];
    let p = g.modulus;
    let reduced = p - U256::from(1);
    let mut loops: Vec<Option<LoopLow>> = g.loops.iter().map(|_| None).collect();
    let exact = |x: u32, ops: &[LOp], bound: &[U256], word: &[bool]| word[x as usize] || matches!(ops[x as usize], LOp::Const(_)) || bound[x as usize] < p;
    for (id, node) in g.nodes.iter().enumerate() {
        let (op, b, w) = match *node {
            FNode::Var(j) => (LOp::Var(j), vars[j as usize], false),
            // A component kept as a word; past the state, the turns left.
            FNode::WVar(j) if (j as usize) < vars.len() => (LOp::Var(j), U256::MAX, true),
            FNode::WVar(_) => (LOp::Turns, U256::MAX, true),
            FNode::Read(a) => (LOp::Read(a), U256::MAX, true),
            FNode::Size => (LOp::Size, U256::MAX, true),
            FNode::Effect(op, xs, prev) => (LOp::Effect(op, xs, prev), U256::MAX, true),
            FNode::Hash(count, words) => (LOp::Hash(count, words), U256::MAX, true),
            FNode::HashOf(parts) => (LOp::HashOf(parts), U256::MAX, true),
            FNode::Byte(i, a) => (LOp::Byte(i, a), U256::from(255), true),
            FNode::Value => (LOp::Value, U256::MAX, true),
            // The checker wants every entry below p.
            FNode::Pick(t, mask, _) => (LOp::Pick(t, mask), reduced, false),
            FNode::Loop(l, j) | FNode::WLoop(l, j) => {
                let spec = &g.loops[l as usize];
                // A function: each argument a word as it is or a field element
                // reduced, so that every call of it is of one body.
                if spec.count.is_none() {
                    let body = &bodies[spec.body as usize];
                    let words = body.params(spec.init.len());
                    for (&i, &w) in spec.init.iter().zip(&words) {
                        if (w && !exact(i, &ops, &bound, &word)) || (!w && bound[i as usize] > reduced) {
                            reduce[i as usize] = true;
                        }
                    }
                    let lowered = loops[l as usize].get_or_insert_with(|| {
                        let head: Vec<U256> = words.iter().map(|&w| if w { U256::MAX } else { reduced }).collect();
                        let used: Vec<bool> = (0..body.next.len() as u32)
                            .map(|j| g.nodes.iter().any(|n| matches!(*n, FNode::WLoop(other, k) if k == j && g.loops[other as usize].body == spec.body && g.loops[other as usize].count.is_none())))
                            .collect();
                        let low = lower_fn(spec.body, body, bodies, &head, &used, choices);
                        LoopLow { omitted: vec![], body: low, head, init: spec.init.clone(), count: None, number: spec.body, words, exact: used }
                    });
                    let out = lowered.body.outputs[j as usize] as usize;
                    if matches!(node, FNode::WLoop(..)) { (LOp::LoopOut(l, j), U256::MAX, true) } else { (LOp::LoopOut(l, j), lowered.body.bound[out], false) }
                } else {
                let count = spec.count.expect("a loop has a count");
                // The count is read as the word it is.
                if !exact(count, &ops, &bound, &word) {
                    reduce[count as usize] = true;
                }
                // So is what a component kept as a word starts from.
                let words = bodies[spec.body as usize].words();
                for (&i, _) in spec.init.iter().zip(&words).filter(|(_, &w)| w) {
                    if !exact(i, &ops, &bound, &word) {
                        reduce[i as usize] = true;
                    }
                }
                let lowered = loops[l as usize].get_or_insert_with(|| {
                    let init: Vec<U256> = spec.init.iter().zip(&words).map(|(&i, &w)| if w { U256::MAX } else { bound[i as usize] }).collect();
                    let (body, head) = lower_body(&bodies[spec.body as usize], bodies, &init, choices);
                    LoopLow { omitted: vec![], body, head, init: spec.init.clone(), count: spec.count, number: spec.body, words, exact: Vec::new() }
                });
                if matches!(node, FNode::WLoop(..)) {
                    (LOp::LoopOut(l, j), U256::MAX, true)
                } else {
                    (LOp::LoopOut(l, j), lowered.head[j as usize], false)
                }
                }
            }
            // A calldata word every reader takes reduced, where that was chosen:
            // its products may then stay unreduced.
            FNode::Input(i) if forced.contains(&(id as u32)) => {
                reduce[id] = true;
                early[id] = true;
                (LOp::Input(i), reduced, false)
            }
            FNode::Input(i) => (LOp::Input(i), U256::MAX, false),
            FNode::Const(c) => (LOp::Const(c), c, false),
            FNode::Mul(a, b) => match bound[a as usize].checked_mul(bound[b as usize]) {
                Some(product) if !forced.contains(&(id as u32)) => (LOp::Mul(a, b), product, false),
                _ => (LOp::MulMod(a, b), reduced, false),
            },
            FNode::Ite(c, x, y) => {
                let is_word = word[x as usize] || word[y as usize];
                let b = if is_word { U256::MAX } else { bound[x as usize].max(bound[y as usize]) };
                (LOp::Ite(c, x, y), b, is_word)
            }
            FNode::Neg(a) => (LOp::Neg(a), p, false),
            FNode::Word(offset) => (LOp::Word(offset), U256::MAX, true),
            FNode::Num(c) => (LOp::Num(c), c, true),
            FNode::OfWord(a) => (LOp::OfWord(a), bound[a as usize], false),
            // The checker keeps no bound for a computed word, so neither may
            // this: a shifted word read as a field element is reduced again.
            FNode::Shr(k, a) => (LOp::Shr(k, a), U256::MAX, true),
            FNode::Eq(a, b) => (LOp::Eq(a, b), U256::MAX, true),
            FNode::Lt(a, b) => (LOp::Lt(a, b), U256::MAX, true),
            FNode::IsZero(a) => (LOp::IsZero(a), U256::MAX, true),
            FNode::And(a, b) => (LOp::And(a, b), U256::MAX, true),
            FNode::WAdd(a, b) => (LOp::WAdd(a, b), U256::MAX, true),
            FNode::WSub(a, b) => (LOp::WSub(a, b), U256::MAX, true),
            FNode::WMul(a, b) => (LOp::WMul(a, b), U256::MAX, true),
            FNode::WDiv(a, b) => (LOp::WDiv(a, b), U256::MAX, true),
            FNode::WMod(a, b) => (LOp::WMod(a, b), U256::MAX, true),
            FNode::Or(a, b) => (LOp::Or(a, b), U256::MAX, true),
            FNode::Xor(a, b) => (LOp::Xor(a, b), U256::MAX, true),
            FNode::Clz(a) => (LOp::Clz(a), U256::MAX, true),
            FNode::Not(a) => (LOp::Not(a), U256::MAX, true),
            FNode::WShl(k, a) => (LOp::WShl(k, a), U256::MAX, true),
            FNode::WAddMod(a, b, n) => (LOp::WAddMod(a, b, n), U256::MAX, true),
            FNode::WMulMod(a, b, n) => (LOp::WMulMod(a, b, n), U256::MAX, true),
            FNode::ShlBy(s, a) => (LOp::ShlBy(s, a), U256::MAX, true),
            FNode::ShrBy(s, a) => (LOp::ShrBy(s, a), U256::MAX, true),
            FNode::Sar(s, a) => (LOp::Sar(s, a), U256::MAX, true),
            FNode::SDiv(a, b) => (LOp::SDiv(a, b), U256::MAX, true),
            FNode::SMod(a, b) => (LOp::SMod(a, b), U256::MAX, true),
            FNode::SLt(a, b) => (LOp::SLt(a, b), U256::MAX, true),
            FNode::WExp(a, b) => (LOp::WExp(a, b), U256::MAX, true),
            FNode::Rom(t, i, test) => (LOp::Rom(t, i, test, 0), U256::MAX, true),
            FNode::MLoad(a) => (LOp::MLoad(a), U256::MAX, true),
            FNode::MStore(a, v, base) => (LOp::MStore(a, v, base), U256::MAX, true),
            FNode::Base(end) => (LOp::Base(end), U256::MAX, true),
            FNode::Pre(a, ok, data, xs, b) => (LOp::Pre(a, ok, data, xs, b.expect("precompile scratch")), U256::MAX, true),
            FNode::Slice(b, o, n, p) => (LOp::Slice(b, o, n, p), U256::MAX, true),
            FNode::HashPrefix(a, l, n) => (LOp::HashPrefix(a, l, n), U256::MAX, true),
            FNode::HashWindow(a, s, n, l) => (LOp::HashWindow(a, s, n, l), U256::MAX, true),
            FNode::HashMem(a, len) => (LOp::HashMem(a, len), U256::MAX, true),
            FNode::PackLow(a,b,c,w) => (LOp::PackLow(a,b,c,w), U256::MAX, true),
            FNode::Reserve(a, b) => (LOp::Reserve(a, b), U256::MAX, true),
            FNode::Fill(a, b, v) => (LOp::Fill(a, b, v), U256::MAX, true),
            FNode::Forward(a, id) => (LOp::Forward(a, id), U256::MAX, true),
            FNode::After(a, b) => (LOp::After(a, b), U256::MAX, true),
            FNode::JoinLen(c, x, y, _) => (LOp::JoinLen(c, x, y), U256::MAX, true),
            FNode::JoinCopy(c, x, y, n, d) => (LOp::JoinCopy(c, x, y, n, d), U256::MAX, true),
            FNode::MemCopy(off, len, base) => (LOp::MemCopy(off, len, base), U256::MAX, true),
            FNode::CdCopy(off, len, base) => (LOp::CdCopy(off, len, base), U256::MAX, true),
            FNode::ALit(_) | FNode::ANew(..) | FNode::ASet(..) | FNode::AIte(..) | FNode::AVar(_) | FNode::AGet(..) | FNode::ALen(_) | FNode::HashData(..) | FNode::HashArr(..) | FNode::ALoop(..) | FNode::ACopy(..) => {
                panic!("an array is memory before it is lowered (`arrays::flatten`)")
            }
            FNode::Add(a, b) => {
                let lazy = !forced.contains(&(id as u32));
                if a == b {
                    // Repeated doubling becomes one SHL, unless the caller wants additions only.
                    let (base, k) = match ops[a as usize] {
                        LOp::Shl(k, base) if shifts => (base, k + 1),
                        _ => (a, 1),
                    };
                    match bound[base as usize].checked_shl(k as usize) {
                        Some(shifted) if lazy => (LOp::Shl(k, base), shifted, false),
                        _ => (LOp::AddMod(a, a), reduced, false),
                    }
                } else {
                    match bound[a as usize].checked_add(bound[b as usize]) {
                        Some(sum) if lazy => (LOp::Add(a, b), sum, false),
                        _ => (LOp::AddMod(a, b), reduced, false),
                    }
                }
            }
        };
        for (x, as_word) in op.reads(w) {
            if as_word && !exact(x, &ops, &bound, &word) {
                reduce[x as usize] = true;
            }
        }
        // p - x must not wrap: x at most p.
        if let LOp::Neg(a) = op {
            if bound[a as usize] > p {
                reduce[a as usize] = true;
            }
        }
        ops.push(op);
        bound.push(b);
        word.push(w);
    }
    // A requirement tests the exact word.
    for &r in requires {
        if !exact(r, &ops, &bound, &word) {
            reduce[r as usize] = true;
        }
    }
    // An output is the exact value. Additions were forced by the caller; any
    // other field element not known to be below p gets a MOD.
    for (i, &o) in outputs.iter().enumerate() {
        if canon(i) && !word[o as usize] && bound[o as usize] >= p {
            reduce[o as usize] = true;
        }
    }
    // Which copy a reader takes: the reduced one where it reads the exact word
    // (or negates) and there is one.
    let takes_reduced = |op: &LOp, w: bool| -> Vec<(u32, bool)> {
        op.reads(w).into_iter().map(|(x, as_word)| (x, reduce[x as usize] && (as_word || early[x as usize] || matches!(op, LOp::Neg(_))))).collect()
    };

    // Keep what the outputs reach: each node, and separately its reduced copy.
    let (mut live, mut live_reduced) = (vec![false; n], vec![false; n]);
    for (i, &o) in outputs.iter().enumerate() {
        live[o as usize] = true;
        live_reduced[o as usize] |= (canon(i) || early[o as usize]) && reduce[o as usize];
    }
    for &r in requires {
        live[r as usize] = true;
        live_reduced[r as usize] |= reduce[r as usize];
    }
    for id in (0..n).rev() {
        if !live[id] {
            continue;
        }
        for (x, from_reduced) in takes_reduced(&ops[id], word[id]) {
            live[x as usize] = true;
            live_reduced[x as usize] |= from_reduced;
        }
        // A loop needs all it starts from, whichever of its results is
        // read, and its count.
        if let LOp::LoopOut(l, _) = ops[id] {
            let spec = &g.loops[l as usize];
            match spec.count {
                Some(count) => {
                    let words = bodies[spec.body as usize].words();
                    for (j, &i) in spec.init.iter().enumerate() {
                        live[i as usize] = true;
                        live_reduced[i as usize] |= (words[j] || early[i as usize]) && reduce[i as usize];
                    }
                    live[count as usize] = true;
                    live_reduced[count as usize] |= reduce[count as usize];
                }
                // A function takes the reduced copy of whatever was reduced for it.
                None => {
                    for &i in &spec.init {
                        live[i as usize] = true;
                        live_reduced[i as usize] |= reduce[i as usize];
                    }
                }
            }
        }
    }
    // A call leaves every result of its function: where one is read, the
    // others are kept too, to be named and dropped. What they start from
    // the one read has kept already.
    for id in 0..n {
        if let LOp::LoopOut(l, _) = ops[id] {
            if g.loops[l as usize].count.is_none() && (0..n).any(|other| live[other] && matches!(ops[other], LOp::LoopOut(of, _) if of == l)) {
                live[id] = true;
            }
        }
    }
    // PureCall checks the status and value together even when the
    // source consumes just one. Both projections read the same inputs.
    for id in 0..n {
        if let LOp::Pre(addr, _, data, xs, slot) = ops[id] {
            if live[id] {
                for (j, op) in ops.iter().enumerate() {
                    if matches!(op, LOp::Pre(a, _, d, x, s) if (*a,*d,*x,*s) == (addr,data,xs,slot)) {
                        live[j] = true;
                    }
                }
            }
        }
    }
    // A hash of two words that a bit puts in order, each read by nothing
    // else, takes them from memory: see `LOp::HashAt`. The bit is a
    // comparison, an ISZERO or an AND with 1, which the checker can see is
    // 0 or 1.
    let bit = |c: u32| match ops[c as usize] {
        LOp::Lt(..) | LOp::Eq(..) | LOp::IsZero(_) | LOp::SLt(..) => true,
        LOp::And(a, b) => [a, b].iter().any(|&k| matches!(ops[k as usize], LOp::Num(one) | LOp::Const(one) if one == U256::from(1))),
        _ => false,
    };
    let mut readers = vec![0u32; n];
    for id in (0..n).filter(|&id| live[id]) {
        for (x, _) in ops[id].reads(word[id]) {
            readers[x as usize] += 1;
        }
    }
    for &o in outputs.iter().chain(requires) {
        readers[o as usize] += 1;
    }
    for l in loops.iter().flatten() {
        for &i in l.init.iter().chain(l.count.iter()) {
            readers[i as usize] += 1;
        }
    }
    // Masking and HashAt erase branches before region building. Include
    // effects reached through pure consumers, even in a straight turn.
    let mut effect = vec![false; n];
    for (id, op) in ops.iter().enumerate() {
        effect[id] = (!op.traits().speculatable && !matches!(op, LOp::Ite(..) | LOp::Turns))
            || op.reads(word[id]).iter().any(|&(x, _)| effect[x as usize]);
    }
    let mut placed: HashMap<usize, [u32; 4]> = HashMap::new();
    let mut chosen: HashSet<usize> = HashSet::new();
    for id in (0..n).filter(|&id| live[id]) {
        let LOp::Hash(2, [m0, m1, ..]) = ops[id] else { continue };
        let (LOp::Ite(b, o0, x), LOp::Ite(b1, x1, o1)) = (ops[m0 as usize], ops[m1 as usize]) else { continue };
        let alone = m0 != m1 && readers[m0 as usize] == 1 && readers[m1 as usize] == 1;
        // x runs on either path. Distinct outer words become eager.
        if o0 != o1 && (effect[o0 as usize] || effect[o1 as usize]) { continue; }
        if alone && b == b1 && x == x1 && bit(b) && word[m0 as usize] && word[m1 as usize] {
            placed.insert(id, [b, x, o0, o1]);
            chosen.extend([m0 as usize, m1 as usize]);
        }
    }
    // A hash of bytes two of whose parts a bit puts in order, one a calldata
    // word and each read by nothing else: see `LOp::HashPair`. The part and,
    // of the two words the bit orders, the one stored and the one copied,
    // with whether the copied one comes first where the bit is set.
    let mut paired: HashMap<usize, (u32, u32, u32, u32, bool)> = HashMap::new();
    let mut copied: HashSet<usize> = HashSet::new();
    for id in (0..n).filter(|&id| live[id]) {
        let LOp::HashOf(parts) = ops[id] else { continue };
        let (words, cuts) = (parts.words(), parts.cuts());
        let (_, at) = window(&cuts);
        for i in 0..words.len().saturating_sub(1) {
            let ((m0, m1), (len, same)) = ((words[i], words[i + 1]), (cuts[i].1 as usize, cuts[i] == cuts[i + 1] && cuts[i].0 == 0));
            let (LOp::Ite(b, x, y), LOp::Ite(b1, y1, x1)) = (ops[m0 as usize], ops[m1 as usize]) else { continue };
            let alone = m0 != m1 && readers[m0 as usize] == 1 && readers[m1 as usize] == 1;
            // The other place is the first with one bit changed.
            let fits = same && len.is_power_of_two() && len <= 32 && at[i] & len == 0;
            if !(alone && fits && b == b1 && x == x1 && y == y1 && bit(b) && word[m0 as usize] && word[m1 as usize]) {
                continue;
            }
            // A calldata word at an offset that is computed, read by the two alone.
            let data = |d: u32| matches!(ops[d as usize], LOp::Read(a) if !matches!(ops[a as usize], LOp::Num(_) | LOp::Const(_))) && readers[d as usize] == 2;
            let found = if data(x) && !copied.contains(&(x as usize)) {
                Some((y, x, true))
            } else if data(y) && !copied.contains(&(y as usize)) {
                Some((x, y, false))
            } else {
                None
            };
            if let Some((stored, from, first)) = found {
                paired.insert(id, (i as u32, b, stored, from, first));
                chosen.extend([m0 as usize, m1 as usize]);
                copied.insert(from as usize);
                break;
            }
        }
    }
    // Ordered control uses Effect::Select, never a scalar Ite. Values
    // already produced on the effect chain can feed an arithmetic mask.
    // Do not promote an effect that is reachable only through a value.
    let ordered = canonical && !choices.regions && !outputs.is_empty()
        && outputs.iter().all(|&o| matches!(ops[o as usize], LOp::Effect(..)));
    let mut sequenced = vec![false; n];
    if ordered {
        for &o in outputs { sequenced[o as usize] = true; }
        for id in (0..n).rev() {
            if !sequenced[id] { continue; }
            if let LOp::Effect(op, args, prev) = ops[id] {
                if let Some(p) = prev { sequenced[p as usize] = true; }
                if matches!(op, crate::graph::Effect::Select | crate::graph::Effect::Join) {
                    for &arm in args.words().iter().skip(1) { sequenced[arm as usize] = true; }
                }
            }
        }
    }
    // Eager evaluation must preserve every guarded access and the
    // branch that witnesses its predicate. Unrelated pure arithmetic
    // can still use a mask in the same turn.
    let mut guarded = vec![false; n];
    let mut guards = HashSet::new();
    if !g.held.is_empty() {
        for (&id, tests) in &g.held {
            guarded[id as usize] = true;
            guards.extend(tests.iter().map(|&(c, _)| c));
        }
        for id in 0..n {
            guarded[id] |= takes_reduced(&ops[id], word[id]).into_iter().any(|(v,_)| guarded[v as usize]);
            if let LOp::LoopOut(l, _) = ops[id] {
                guarded[id] |= g.loops[l as usize].init.iter().any(|&v| guarded[v as usize]);
            }
        }
    }
    if masks || ordered {
        for (id, op) in ops.iter().enumerate() {
            if ordered {
                effect[id] = !sequenced[id] && match *op {
                    LOp::LoopOut(l, _) => loops[l as usize].as_ref().is_none_or(|call|
                        !call.total() || call.init.iter().any(|&x| effect[x as usize])),
                    _ => (!op.traits().speculatable && !matches!(op, LOp::Ite(..)))
                        || op.reads(word[id]).iter().any(|&(x, _)| effect[x as usize]),
                };
            }
            if let LOp::Ite(_, x, y) = *op {
                // A digest of explicit word slices has no external input
                // beyond those words. Its scratch writes remain scheduled
                // and checked. Never speculate a read that supplies a slice.
                let blocked = |v: u32| match ops[v as usize] {
                    LOp::HashOf(parts) if ordered => parts.words().iter().any(|&i| effect[i as usize]),
                    _ => effect[v as usize],
                };
                guarded[id] |= blocked(x) || blocked(y);
            }
        }
    }
    let mask_turn = ordered || masks && !choices.jumps;
    // A returned min or max already needs both exact words for the
    // comparison. Use the same certified arithmetic as in a straight turn.
    // No other branch is made eager, including a held memory access.
    let masked: HashSet<usize> = (0..n)
        .filter(|&id| {
            let LOp::Ite(c, x, y) = ops[id] else { return false };
            if !live[id] || !word[id] || guarded[id] || guards.contains(&c) || chosen.contains(&id) {
                return false;
            }
            mask_turn || (canonical && outputs == [id as u32] && word[x as usize] && word[y as usize]
                && matches!(ops[c as usize], LOp::Lt(a, b) | LOp::SLt(a, b) if (a, b) == (x, y) || (a, b) == (y, x)))
        })
        .collect();
    let mut renumber = vec![u32::MAX; n];
    let mut renumber_reduced = vec![u32::MAX; n];
    let (mut dense, mut dense_bound, mut dense_word, mut origin) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let mut zeros: HashMap<u32, u32> = HashMap::new();
    let mut cost = 0;
    for id in 0..n {
        if !live[id] {
            continue;
        }
        // The complement is synthetic and has no source-level slot
        // across an ordered fork or back edge. Reuse it within a block
        // only, so a sibling turn cannot hoist it across a loop head.
        if ordered {
            use crate::graph::Effect::{Head, Join, Next, Pass, Quit, Select};
            if matches!(ops[id], LOp::Effect(Head | Join | Select | Next(_) | Pass(_) | Quit(_), ..)) {
                zeros.clear();
            }
        }
        let to: Vec<u32> = takes_reduced(&ops[id], word[id])
            .into_iter()
            .map(|(x, from_reduced)| if from_reduced { renumber_reduced[x as usize] } else { renumber[x as usize] })
            .collect();
        let exact_copy = |x: u32, renumber: &[u32], renumber_reduced: &[u32]| if reduce[x as usize] { renumber_reduced[x as usize] } else { renumber[x as usize] };
        let op = match (ops[id], placed.get(&id)) {
            (LOp::Ite(..), _) if chosen.contains(&id) => LOp::Sel(to[0], to[1], to[2]),
            (LOp::Ite(..), _) if choices.regions && masked.contains(&id) => {
                LOp::Select(to[0], to[1], to[2])
            }
            (LOp::Ite(..), _) if masked.contains(&id) => {
                // ISZERO of the condition, once for the choices on it, the
                // difference and their product: none is a node of the source.
                let zero = *zeros.entry(to[0]).or_insert_with(|| {
                    dense.push(LOp::IsZero(to[0]));
                    dense_bound.push(U256::from(1));
                    dense_word.push(true);
                    origin.push(u32::MAX);
                    cost += 3;
                    dense.len() as u32 - 1
                });
                let base = dense.len() as u32;
                dense.push(LOp::WSub(to[2], to[1]));
                dense.push(LOp::WMul(base, zero));
                for _ in 0..2 {
                    dense_bound.push(U256::MAX);
                    dense_word.push(true);
                    origin.push(u32::MAX);
                }
                cost += 8;
                LOp::WAdd(to[1], base + 1)
            }
            (LOp::Read(_), _) if copied.contains(&id) => LOp::Data(to[0]),
            (LOp::HashOf(parts), _) if paired.contains_key(&id) => {
                let (i, b, stored, from, first) = paired[&id];
                let cuts = parts.cuts();
                let (len, place) = (cuts[i as usize].1 as u64, window(&cuts).1[i as usize] as u64);
                // The place of the word that comes first where the bit is
                // clear, and the other place. None is a node of the source.
                let base = dense.len() as u32;
                let copy = |x: u32| exact_copy(x, &renumber, &renumber_reduced);
                dense.push(LOp::Num(U256::from(len.trailing_zeros())));
                dense.push(LOp::ShlBy(base, copy(b)));
                dense.push(LOp::Num(U256::from(place)));
                dense.push(LOp::WAdd(base + 2, base + 1));
                dense.push(LOp::Num(U256::from(len)));
                dense.push(LOp::Xor(base + 3, base + 4));
                for at_most in [len.trailing_zeros() as u64, len, place, place + len, len, place + len] {
                    dense_bound.push(U256::from(at_most));
                    dense_word.push(true);
                    origin.push(u32::MAX);
                }
                cost += 9;
                // `Sel(b, x, y)` first: `x` is first where the bit is set, so
                // `y` is at the place the bit adds to, and `x` at the other.
                let (clear, set) = (base + 3, base + 5);
                let (p, q) = if first { (clear, set) } else { (set, clear) };
                LOp::HashPair(parts.of(&to[..cuts.len()]), i, [p, q, copy(stored), copy(from), copy(b)])
            }
            (_, Some(&[b, x, o0, o1])) => {
                // The place: the bit times 32. Neither is a node of the source.
                let five = dense.len() as u32;
                dense.push(LOp::Num(U256::from(5)));
                dense.push(LOp::ShlBy(five, exact_copy(b, &renumber, &renumber_reduced)));
                for at_most in [U256::from(5), U256::from(32)] {
                    dense_bound.push(at_most);
                    dense_word.push(true);
                    origin.push(u32::MAX);
                }
                cost += 6;
                let copy = |x: u32| exact_copy(x, &renumber, &renumber_reduced);
                LOp::HashAt([five + 1, copy(x), copy(o0), copy(o1), to[0], to[1]])
            }
            (LOp::Effect(crate::graph::Effect::Check | crate::graph::Effect::Panic(_), ..), _) => {
                // A test of two words for equality may jump on their XOR
                // where it fails (`polarity.rs`). It is no node of the source.
                if let LOp::Eq(a, b) = dense[to[0] as usize] {
                    dense.push(LOp::Xor(a, b));
                    dense_bound.push(U256::MAX);
                    dense_word.push(true);
                    origin.push(u32::MAX);
                }
                ops[id].reading(&to)
            }
            _ => ops[id].reading(&to),
        };
        cost += model_cost(&op);
        renumber[id] = dense.len() as u32;
        dense.push(op);
        dense_bound.push(bound[id]);
        dense_word.push(word[id]);
        origin.push(id as u32);
        if live_reduced[id] {
            let copy = LOp::Mod(renumber[id]);
            cost += model_cost(&copy);
            renumber_reduced[id] = dense.len() as u32;
            dense.push(copy);
            dense_bound.push(reduced);
            dense_word.push(false);
            origin.push(id as u32);
        }
    }
    let output_of = |o: u32, reduced: bool| if reduced { renumber_reduced[o as usize] } else { renumber[o as usize] };
    let output = |i: usize, o: u32| output_of(o, (canon(i) || early[o as usize]) && reduce[o as usize]);
    // Factoring a parent procedure can make an entire inner call dead.
    // Its inputs have no dense IDs. Compact the call table in source
    // order and translate surviving projections along with it.
    if !loops.is_empty() {
        let mut labels = vec![None; loops.len()];
        for op in &dense {
            if let LOp::LoopOut(l, _) = *op {
                labels[l as usize] = Some(0);
            }
        }
        let mut next = 0;
        for (slot, label) in loops.iter_mut().zip(&mut labels) {
            if let Some(id) = label {
                *id = next;
                next += 1;
            } else {
                *slot = None;
            }
        }
        for op in &mut dense {
            if let LOp::LoopOut(l, _) = op {
                *l = labels[*l as usize].expect("a surviving projection has a call");
            }
        }
    }
    let loops = loops
        .into_iter()
        .flatten()
        .map(|l| LoopLow {
            init: l.init.iter().zip(&l.words).map(|(&i, &w)| output_of(i, (l.count.is_none() || w || early[i as usize]) && reduce[i as usize])).collect(),
            count: l.count.map(|c| output_of(c, reduce[c as usize])),
            ..l
        })
        .collect();
    let requires = requires.iter().map(|&r| (output_of(r, reduce[r as usize]), Vec::new(), Vec::new())).collect();
    Lowered {
        ops: dense,
        outputs: outputs.iter().enumerate().map(|(i, &o)| output(i, o)).collect(),
        cost,
        held: g.held.iter().filter(|(node, _)| renumber[**node as usize] != u32::MAX).map(|(&node, tests)| (renumber[node as usize], tests.iter().map(|&(t, nz)| (renumber[t as usize], nz)).collect())).collect(),
        index_of: renumber,
        bound: dense_bound,
        origin,
        word: dense_word,
        loops,
        effects: None,
        requires,
        ran: Vec::new(),
        tables: g.tables.clone(),
        modulus: p,
        stop_at: None,
        stop_branch: false,
    }
}

fn is_add(g: &FGraph, id: u32) -> bool {
    matches!(g.nodes[id as usize], FNode::Add(..))
}

/// A node that may be left unreduced or not: where to reduce is a choice.
fn is_sum_or_product(g: &FGraph, id: u32) -> bool {
    matches!(g.nodes[id as usize], FNode::Add(..) | FNode::Mul(..))
}

/// The modulus is small enough for a product of two residues to fit a word.
fn small(g: &FGraph) -> bool {
    let reduced = g.modulus - U256::from(1);
    reduced.checked_mul(reduced).is_some()
}

/// With every calldata word reduced first, if that lowers the cost: one
/// such reduction alone never pays, since a product needs both operands
/// small, so the search below would not find them one at a time.
fn with_inputs<'a>(g: &FGraph, forced: &HashSet<u32>, run: &dyn Fn(&HashSet<u32>) -> Lowered) -> (HashSet<u32>, Lowered) {
    let plain = run(forced);
    if !small(g) {
        return (forced.clone(), plain);
    }
    let mut all = forced.clone();
    all.extend((0..g.nodes.len() as u32).filter(|&id| matches!(g.nodes[id as usize], FNode::Input(_))));
    let reduced = run(&all);
    if reduced.cost < plain.cost {
        (all, reduced)
    } else {
        (forced.clone(), plain)
    }
}

/// Lower `g`, then hill-climb: reduce one more addition whenever that lowers the
/// modelled total (an early reduction can let several later additions stay lazy).
///
/// With a loop, every value carried between iterations is reduced, so each
/// iteration starts from the same bounds and lowers to the same operations;
/// additions inside the loop are then tried one offset at a time, all iterations
/// together.
pub fn lower(g: &FGraph, outputs: &[u32], looped: Option<&Period>, shifts: bool) -> Lowered {
    let mut forced: HashSet<u32> = outputs.iter().copied().filter(|&o| is_sum_or_product(g, o)).collect();
    // A branch tests a reduced word: reduce in the addition rather than after it.
    for node in &g.nodes {
        if let FNode::Ite(c, ..) = *node {
            if is_sum_or_product(g, c) {
                forced.insert(c);
            }
        }
    }
    let mut groups: Vec<Vec<u32>> = Vec::new();
    let mut grouped: HashSet<u32> = HashSet::new();
    if let Some(p) = looped {
        let orbit = |off: usize| (0..p.reps).map(move |k| (p.start + k * p.len + off) as u32);
        for &(entering, off) in &p.carried {
            forced.extend(std::iter::once(entering).chain(orbit(off)).filter(|&id| is_sum_or_product(g, id)));
        }
        for off in 0..p.len {
            grouped.extend(orbit(off));
            if is_add(g, (p.start + off) as u32) {
                groups.push(orbit(off).collect());
            }
        }
    }
    groups.extend((0..g.nodes.len() as u32).filter(|id| is_add(g, *id) && !grouped.contains(id)).map(|id| vec![id]));
    groups.retain(|group| !group.iter().any(|id| forced.contains(id)));

    let run = |forced: &HashSet<u32>| lower_with(g, outputs, forced, shifts);
    let (mut forced, mut best) = with_inputs(g, &forced, &run);
    // The products left unreduced, each of which may be reduced at once
    // instead, all turns of a repetition together; and each calldata word,
    // reduced first or not.
    let lazy = best.lazy_products();
    if let Some(p) = looped {
        let orbit = |off: usize| (0..p.reps).map(move |k| (p.start + k * p.len + off) as u32);
        groups.extend((0..p.len).filter(|&off| lazy.contains(&((p.start + off) as u32))).map(|off| orbit(off).collect()));
    }
    groups.extend(lazy.iter().filter(|id| !grouped.contains(id)).map(|&id| vec![id]));
    if small(g) {
        groups.extend((0..g.nodes.len() as u32).filter(|&id| matches!(g.nodes[id as usize], FNode::Input(_))).map(|id| vec![id]));
    }
    loop {
        let mut improved = false;
        for group in &groups {
            // The other choice for this group: taken if it lowers the cost.
            let was = forced.contains(&group[0]);
            flip(&mut forced, group, !was);
            let trial = run(&forced);
            if trial.cost < best.cost {
                best = trial;
                improved = true;
            } else {
                flip(&mut forced, group, was);
            }
        }
        if !improved {
            if crate::verify_ir::enabled() {
                crate::verify_ir::hold("lowering", crate::verify_ir::lowered(&best));
            }
            return best;
        }
    }
}

/// Puts the nodes of `group` in `forced`, or takes them out.
fn flip(forced: &mut HashSet<u32>, group: &[u32], on: bool) {
    for &id in group {
        if on {
            forced.insert(id);
        } else {
            forced.remove(&id);
        }
    }
}

/// A kernel that branches, loops on an input or requires something: the same
/// hill-climb over its own additions; a loop body is lowered as it is.
pub fn lower_structured(g: &FGraph, outputs: &[u32], bodies: &[Body], requires: &[Requirement]) -> Lowered {
    lower_structured_with(g, outputs, bodies, requires, Choices::default())
}

pub fn lower_structured_with(
    g: &FGraph, outputs: &[u32], bodies: &[Body], requires: &[Requirement], choices: Choices,
) -> Lowered {
    if crate::verify_ir::enabled() {
        crate::verify_ir::hold("structured input", crate::verify_ir::graph(g, outputs, bodies, requires));
    }
    // The functions are this kernel's own.
    FUNCTIONS.with(|known| known.borrow_mut().clear());
    let mut nodes: Vec<u32> = requires.iter().map(|(node, _, _)| *node).collect();
    let direct_count = nodes.len();
    nodes.extend(requires.iter().flat_map(|q| q.2.iter().copied()));
    let mut forced: HashSet<u32> = outputs.iter().chain(&nodes).copied().filter(|&o| is_sum_or_product(g, o)).collect();
    // A branch tests a reduced word: reduce in the addition rather than after it.
    for node in &g.nodes {
        if let FNode::Ite(c, ..) = *node {
            if is_sum_or_product(g, c) {
                forced.insert(c);
            }
        }
    }
    let run = |forced: &HashSet<u32>| lower_graph(g, outputs, forced, false, &[], true, bodies, &nodes, &[], false, choices);
    let mut candidates: Vec<u32> = (0..g.nodes.len() as u32).filter(|id| is_add(g, *id) && !forced.contains(id)).collect();
    let (mut forced, mut best) = with_inputs(g, &forced, &run);
    // And the products left unreduced, and each calldata word: see `lower`.
    candidates.extend(best.lazy_products());
    if small(g) {
        candidates.extend((0..g.nodes.len() as u32).filter(|&id| matches!(g.nodes[id as usize], FNode::Input(_))));
    }
    loop {
        let mut improved = false;
        for &id in &candidates {
            let was = forced.contains(&id);
            flip(&mut forced, &[id], !was);
            let trial = run(&forced);
            if trial.cost < best.cost {
                best = trial;
                improved = true;
            } else {
                flip(&mut forced, &[id], was);
            }
        }
        if !improved {
            break;
        }
    }
    let mut payloads = best.requires.split_off(direct_count).into_iter();
    for (lowered, (_, data, args)) in best.requires.iter_mut().zip(requires) {
        lowered.1 = data.clone();
        lowered.2 = payloads.by_ref().take(args.len()).map(|q| q.0).collect();
    }
    best.refresh_effects();
    if crate::verify_ir::enabled() {
        crate::verify_ir::hold("structured lowering", crate::verify_ir::lowered(&best));
    }
    crate::verify_ir::hold("residue", crate::verify_ir::unreduced(g, bodies, &best));
    best
}

/// The straightforward placement: reduce only where an addition would overflow.
pub fn lower_greedy(g: &FGraph, outputs: &[u32]) -> Lowered {
    let forced = outputs.iter().copied().filter(|&o| is_add(g, o)).collect();
    lower_with(g, outputs, &forced, true)
}

pub fn graph_shapes(g: &FGraph) -> Vec<Shape> {
    g.nodes
        .iter()
        .enumerate()
        .map(|(id, node)| match *node {
            FNode::Input(i) => Shape { kind: 1 << 32 | i as u64, args: vec![] },
            FNode::Const(_) => Shape { kind: 2, args: vec![] },
            FNode::Add(a, b) => Shape { kind: 3, args: vec![a, b] },
            FNode::Mul(a, b) => Shape { kind: 4, args: vec![a, b] },
            FNode::Ite(c, x, y) => Shape { kind: 5, args: vec![c, x, y] },
            FNode::Var(j) => Shape { kind: 6 << 32 | j as u64, args: vec![] },
            FNode::Loop(l, j) => Shape { kind: 7 << 32 | (l as u64) << 16 | j as u64, args: vec![] },
            // No two of the rest are alike, so no repetition is found among them.
            _ => Shape { kind: 8 << 32 | id as u64, args: vec![] },
        })
        .collect()
}

/// The number each body of a lowered kernel has among the bodies of the
/// kernel of words: of each of `Lowered::loops`, and the same for the loops
/// of each loop's own body. A body comes after the bodies it holds, so
/// that it sees them; a loop has a body of its own, and the calls of a
/// function lowered the same way share one.
#[derive(Clone)]
pub struct Numbers {
    pub of: Vec<usize>,
    pub inner: Vec<Numbers>,
}

/// The functions numbered so far, each by what tells two apart, and the
/// next number.
#[derive(Default)]
pub struct Numbering {
    known: Vec<(String, usize, Numbers)>,
    pub count: usize,
}

impl Numbering {
    pub fn of(&mut self, low: &Lowered) -> Numbers {
        let (mut of, mut inner) = (Vec::new(), Vec::new());
        for lp in &low.loops {
            let key = lp.count.is_none().then(|| format!("{} {:?} {:?} {:?} {:?}", lp.number, lp.head, lp.words, lp.body.ops, lp.body.outputs));
            if let Some((_, at, tree)) = key.as_ref().and_then(|key| self.known.iter().find(|(known, ..)| known == key)) {
                of.push(*at);
                inner.push(tree.clone());
                continue;
            }
            let tree = self.of(&lp.body);
            if let Some(key) = key {
                self.known.push((key, self.count, tree.clone()));
            }
            of.push(self.count);
            inner.push(tree);
            self.count += 1;
        }
        Numbers { of, inner }
    }
}

/// Log2 of the padded dispatch step, including its JUMPDEST.
pub(crate) const STRIDE_BITS: u8 = 4;

impl Lowered {
    /// Summarize the selected lowering bottom up, after array flattening
    /// and reduction search. Later ROM placement and frame stripping
    /// change only offsets and omitted slots, preserving these domains.
    fn refresh_effects(&mut self) {
        for lp in &mut self.loops {
            lp.body.refresh_effects();
        }
        let (mut reads, mut writes) = (MemDomain::NONE, MemDomain::NONE);
        for id in 0..self.ops.len() {
            let t = self.op_traits(id);
            reads = reads | t.reads;
            writes = writes | t.writes;
        }
        self.effects = Some((reads, writes));
    }

    pub(crate) fn op_traits(&self, id: usize) -> OpTraits {
        let op = self.ops[id];
        let mut t = op.traits();
        if let LOp::LoopOut(l, _) = op {
            let Some((reads, writes)) = self.loops[l as usize].body.effects else { return t };
            // Split stubs stage requests and results in reusable scratch.
            // An array transform writes its result back to the same array.
            t.reads = reads | MemDomain::PRECOMPILE_SCRATCH;
            t.writes = writes | MemDomain::PRECOMPILE_SCRATCH;
        }
        t
    }

    /// Extra pure words for a scaled switch. These live only in the word
    /// graph, outside the dataflow graph whose uses drive allocation.
    /// The checker evaluates SHR itself. No source fact is needed.
    pub(crate) fn stride_shifts(&self) -> Vec<(u32, u8)> {
        let mut tests = HashMap::<u32, u32>::new();
        let mut have = HashSet::new();
        for &op in &self.ops {
            match op {
                LOp::Eq(a,b) => {
                    for (sel, k) in [(a,b),(b,a)] {
                        if let LOp::Num(v) = self.ops[k as usize] {
                            if v < U256::from(32) { *tests.entry(sel).or_default() |= 1 << v.to::<u32>(); }
                        }
                    }
                }
                LOp::ShrBy(k,x) => {
                    if let LOp::Num(v) = self.ops[k as usize] {
                        if let Ok(s) = u8::try_from(v) { have.insert((x,s)); }
                    }
                }
                _ => {}
            }
        }
        let mut extra = Vec::new();
        for (i, op) in self.ops.iter().enumerate() {
            let LOp::And(s,k) = *op else { continue };
            let (LOp::ShrBy(b,x), LOp::Num(m)) = (self.ops[s as usize], self.ops[k as usize]) else { continue };
            if m < U256::from(2) || m >= U256::from(32) { continue; }
            let domain = (1u32 << m.to::<u32>()) - 1;
            if tests.get(&(i as u32)).is_none_or(|t| t & domain != domain) { continue; }
            let LOp::Num(v) = self.ops[b as usize] else { continue };
            let Some(a) = u8::try_from(v).ok().and_then(|s| s.checked_sub(STRIDE_BITS)) else { continue };
            if have.insert((x,a)) { extra.push((x,a)); }
        }
        extra
    }

    pub(crate) fn source_len(&self) -> usize {
        self.index_of.len()
    }

    /// The operation a node of the graph it was lowered from became, where
    /// it is live.
    pub fn at(&self, node: u32) -> Option<u32> {
        self.index_of.get(node as usize).copied().filter(|&op| op != u32::MAX)
    }

    /// The words of memory from offset 0 that hashing uses, here and in the
    /// loop bodies: what else is kept in memory starts after them.
    pub fn scratch(&self) -> usize {
        self.scratch_without(&[])
    }

    /// The same, but for the hashes `skip` of this kernel's own, which are
    /// given memory elsewhere.
    pub fn scratch_without(&self, skip: &[usize]) -> usize {
        let own = self.ops.iter().enumerate().filter(|(id, _)| !skip.contains(id)).filter_map(|(_, op)| match op {
            LOp::Hash(count, _) => Some(*count as usize),
            LOp::HashAt(_) => Some(2),
            // Each word is stored whole: the last may reach 32 bytes past
            // its part, and the word a bit places as far past the other.
            LOp::HashOf(parts) | LOp::HashPair(parts, ..) => {
                let cuts = parts.cuts();
                let (_, at) = window(&cuts);
                let reach = (0..cuts.len()).map(|i| at[i] + 2 * cuts[i].1 as usize + 32).max().unwrap_or(0);
                Some(reach.div_ceil(32))
            }
            _ => None,
        });
        own.chain(self.loops.iter().map(|l| l.body.scratch())).max().unwrap_or(0)
    }

    /// The bytes of memory from offset 0 that the effects write their words
    /// to or read them from: inputs, logs, answers, what a frame ends with.
    /// A word spilled below them could be gone before it is read, or be
    /// where one of theirs was. What an effect copies over its words is not
    /// counted, since no spilled word is read after the copy. `under` leaves the
    /// buffers out.
    pub fn windows(&self, image: usize, under: bool) -> usize {
        use crate::graph::{Effect::*, Form};
        self.ops.iter().map(|op| match *op {
            LOp::Effect(effect, xs, _) => {
                let input = xs.words().len().saturating_sub(effect.operands());
                match effect {
                    // One operand is the size of the bytes.
                    Call(Form::Whole) | CallCode(Form::Whole) | Delegate(Form::Whole) | Static(Form::Whole)
                    | Create(Form::Whole) | Create2(Form::Whole) => 0,
                    // Four operands are no words, and a zero word ends them.
                    Call(Form::Tail) | CallCode(Form::Tail) | Delegate(Form::Tail) | Static(Form::Tail) => 32 * (input - 4),
                    Create(Form::Image) | Create2(Form::Image) | Deploy => image + 32 * input,
                    Call(_) | CallCode(_) | Delegate(_) | Static(_) | Create(_) | Create2(_)
                    | Return | Revert => 32 * input,
                    // The answer lies after the input.
                    Closed(_) => 32 * (input + 1),
                    ClosedSlice(_) => 32,
                    Probe(..) => 128 + 32 * input,
                    LogWords(n) | CodeCopy(n) => 32 * n as usize,
                    // Nothing lies above a buffer, and the words of its bytes are below.
                    Open(base) if !under => usize::from(base),
                    Log | CodeArg(_) | ReplyWord | Data(_) => 32,
                    _ => 0,
                }
            }
            _ => 0,
        }).max().unwrap_or(0)
    }

    /// The bytes of memory from offset 0 that hashing touches, here and in
    /// the loop bodies, but for the hashes `skip` of this kernel's own:
    /// what the code pays to have. `scratch` is where other memory may
    /// start, and is more; this is each store as `Builder::hash_of` makes
    /// it.
    pub fn reach_without(&self, skip: &[usize]) -> usize {
        let own = self.ops.iter().enumerate().filter(|(id, _)| !skip.contains(id)).filter_map(|(_, op)| match *op {
            LOp::Hash(count, _) => Some(32 * count as usize),
            LOp::HashAt(_) => Some(64),
            LOp::HashOf(parts) | LOp::HashPair(parts, ..) => {
                let cuts = parts.cuts();
                let (start, at) = window(&cuts);
                let pair = match *op {
                    LOp::HashPair(_, first, _) => Some(first as usize),
                    _ => None,
                };
                let total: usize = cuts.iter().map(|&(_, len)| len as usize).sum();
                let stores = (0..cuts.len()).filter(|&i| cuts[i].1 > 0 && pair != Some(i.wrapping_sub(1))).map(|i| match cuts[i] {
                    // The word a bit places, and the copy beside it.
                    (_, len) if pair == Some(i) => at[i] + len as usize + 32,
                    (31, 1) => at[i] + 1,
                    (first, _) => at[i] - first as usize + 32,
                });
                Some(stores.max().unwrap_or(0).max(start + total))
            }
            _ => None,
        });
        own.chain(self.loops.iter().map(|l| l.body.reach_without(&[]))).max().unwrap_or(0)
    }

    /// The recorded products that were left unreduced.
    fn lazy_products(&self) -> Vec<u32> {
        (0..self.ops.len()).filter(|&i| matches!(self.ops[i], LOp::Mul(..))).map(|i| self.origin[i]).collect()
    }

    /// Those of them that are reduced right after: a MOD reads them.
    fn reduced_products(&self) -> Vec<u32> {
        self.ops
            .iter()
            .filter_map(|op| match *op {
                LOp::Mod(a) if matches!(self.ops[a as usize], LOp::Mul(..)) => Some(self.origin[a as usize]),
                _ => None,
            })
            .collect()
    }

    /// The loop `p` of the recorded graph in lowered ids, if every iteration
    /// lowered to the same operations.
    pub fn period(&self, p: &Period) -> Option<Period> {
        let live: Vec<u32> = (p.start..p.start + p.len).map(|id| self.index_of[id]).filter(|&id| id != u32::MAX).collect();
        let (start, len) = (*live.first()? as usize, live.len());
        let shapes: Vec<Shape> = self
            .ops
            .iter()
            .map(|op| match *op {
                LOp::Input(i) => Shape { kind: 1 << 32 | i as u64, args: vec![] },
                LOp::Const(_) => Shape { kind: 2, args: vec![] },
                LOp::Add(a, b) => Shape { kind: 3, args: vec![a, b] },
                LOp::AddMod(a, b) => Shape { kind: 4, args: vec![a, b] },
                LOp::MulMod(a, b) => Shape { kind: 5, args: vec![a, b] },
                LOp::Shl(k, a) => Shape { kind: 6 << 32 | k as u64, args: vec![a] },
                LOp::Mod(a) => Shape { kind: 7, args: vec![a] },
                LOp::Ite(c, x, y) => Shape { kind: 8, args: vec![c, x, y] },
                LOp::Var(j) => Shape { kind: 9 << 32 | j as u64, args: vec![] },
                LOp::LoopOut(l, j) => Shape { kind: 10 << 32 | (l as u64) << 16 | j as u64, args: vec![] },
                other => Shape { kind: 11, args: other.reads(false).into_iter().map(|(x, _)| x).collect() },
            })
            .collect();
        let carried = period::check(&shapes, start, len, p.reps)?;
        Some(Period { start, len, reps: p.reps, carried })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_total_word_calls_can_supply_an_ordered_mask() {
        let branches = |body: &str, input: &str| {
            let text = format!("B\nWV 0\n{body}\nN 1\nW 0\n{input}\nwcall 0 0 1\nZ 0\nT 3 2 0\neffect Return - 4\nO 5\n");
            let p = crate::graph::parse(&text);
            let low = lower_structured(&p.graph, &p.outputs, &p.bodies, &[]);
            low.ops.iter().any(|op| matches!(op, LOp::Ite(..)))
        };
        assert!(!branches("wmul 0 0", "W 32"));
        assert!(branches("wmul 0 0\nQ 0", "W 32"));
        assert!(branches("wmul 0 0", "keccak 0"));
    }

    #[test]
    fn a_mask_complement_is_shared_only_inside_its_ordered_block() {
        let p = crate::graph::parse("W 0\nW 32\nW 64\nZ 2\nU 0\nU 1\neffect Carry - 4\neffect Head 6 6\nS 6 0\n\
            T 3 0 1\nT 3 1 0\neffect Log 7 9 10\nwadd 6 5\neffect Carry 11 12\neffect Next 13 13\n\
            T 3 0 2\neffect Return 7 15\neffect Select 7 8 14 16\nO 17\n");
        let low = lower_structured(&p.graph, &p.outputs, &[], &[]);
        let complements: Vec<_> = low.ops.iter().enumerate().filter_map(|(id, op)|
            (matches!(op, LOp::IsZero(_)) && low.origin[id] == u32::MAX).then_some(id)).collect();
        let latch = low.at(14).unwrap() as usize;
        assert_eq!(complements.len(), 2);
        assert!(complements[0] < latch && latch < complements[1]);
    }

    #[test]
    fn an_ordered_digest_must_have_all_its_inputs_before_selection() {
        for (source, branch) in [("W 32", false), ("wexp 0 0", true)] {
            let text = format!("W 0\n{source}\nhash 1:0:32\nZ 0\nT 3 2 0\neffect Return - 4\nO 5\n");
            let p = crate::graph::parse(&text);
            let low = lower_structured(&p.graph, &p.outputs, &[], &[]);
            assert_eq!(low.ops.iter().any(|op| matches!(op, LOp::Ite(..))), branch);
        }
    }

    #[test]
    fn dead_procedure_arguments_have_no_dense_slots() {
        let mut graph = FGraph::over(U256::from(17));
        let mut callee = FGraph::over(graph.modulus);
        let x = callee.node(FNode::WVar(0));
        let body = Body::plain(callee, vec![x]);
        let mut output = 0;
        for index in 0..2 {
            let arg = graph.node(FNode::Word(32 * index));
            graph.loops.push(crate::graph::LoopSpec { body: 0, count: None, init: vec![arg], ainit: vec![] });
            output = graph.node(FNode::WLoop(index, 0));
        }
        let low = lower_structured(&graph, &[output], &[body], &[]);
        assert_eq!(low.loops.len(), 1);
        assert_eq!(low.loops[0].init, [0]);
        assert_eq!(low.ops[low.outputs[0] as usize], LOp::LoopOut(0, 0));
    }

    #[test]
    fn loop_out_keeps_conservative_traits_until_effects_are_refreshed() {
        let mut graph = FGraph::over(U256::from(17));
        let word = graph.node(FNode::Word(4));
        let mut low = lower_with(&graph, &[word], &HashSet::new(), false);
        let body = low.clone();
        low.loops.push(LoopLow {
            body, number: 0, count: Some(0), init: vec![0], words: vec![true],
            head: vec![U256::MAX], omitted: vec![], exact: vec![],
        });
        let projection = LOp::LoopOut(0, 0);
        low.ops.push(projection);
        assert_eq!(low.op_traits(1), projection.traits());

        low.refresh_effects();
        assert_eq!(low.op_traits(1), OpTraits {
            reads: MemDomain::CALLDATA | MemDomain::PRECOMPILE_SCRATCH,
            writes: MemDomain::PRECOMPILE_SCRATCH,
            ..projection.traits()
        });
    }

    #[test]
    fn min_and_max_reuse_the_compared_words() {
        let mut graph = FGraph::over(U256::from(17));
        let a = graph.node(FNode::Word(4));
        let b = graph.node(FNode::Word(36));
        let c = graph.node(FNode::Lt(a, b));
        let other = graph.node(FNode::Word(68));
        for (x, y, branch) in [(a, b, false), (b, a, false), (a, other, true)] {
            let answer = graph.node(FNode::Ite(c, x, y));
            let low = lower_with(&graph, &[answer], &HashSet::new(), false);
            assert_eq!(low.ops.iter().any(|op| matches!(op, LOp::Ite(..))), branch);
        }
    }

    #[test]
    fn four_limb_selection_shares_the_test_but_only_scalar_masks() {
        let mut graph = FGraph::over(U256::from(17));
        let test = graph.node(FNode::WVar(0));
        let limbs = [1, 2, 3, 4].map(|i| {
            let yes = graph.node(FNode::WVar(i));
            let no = graph.node(FNode::WVar(i + 4));
            graph.node(FNode::Ite(test, yes, no))
        });
        let turn = |regions, jumps| lower_graph(&graph, &limbs, &HashSet::new(), false,
            &[U256::MAX; 9], false, &[], &[], &[true; 4], true, Choices { regions, jumps });

        let region = turn(true, false);
        let condition = region.at(test).unwrap();
        assert!(region.outputs.iter().all(|&id|
            matches!(region.ops[id as usize], LOp::Select(c, ..) if c == condition)));
        assert!(!region.origin.contains(&u32::MAX));
        let scalar = turn(false, false);
        assert_eq!(scalar.ops.iter().filter(|op| matches!(op, LOp::IsZero(_))).count(), 1);
        let branches = turn(true, true);
        assert_eq!(branches.ops.iter().filter(|op| matches!(op, LOp::Ite(..))).count(), 4);
    }

    #[test]
    fn a_held_load_keeps_its_turn_branch() {
        let mut graph = FGraph::over(U256::from(17));
        let input = graph.node(FNode::WVar(0));
        let zero = graph.node(FNode::Num(U256::ZERO));
        let load = graph.node(FNode::MLoad(input));
        let answer = graph.node(FNode::Ite(input, load, zero));
        let lower = |g: &FGraph| lower_graph(g, &[answer], &HashSet::new(), false, &[U256::MAX], false, &[], &[], &[true], true, Choices::default());
        let branches = |low: Lowered| low.ops.iter().any(|op| matches!(op, LOp::Ite(..)));
        assert!(branches(lower(&graph)));
        graph.held.insert(load, vec![(input, true)]);
        assert!(branches(lower(&graph)));
        let other = graph.node(FNode::WVar(1));
        let pure = graph.node(FNode::Ite(other, input, zero));
        let low = lower_graph(&graph, &[answer, pure], &HashSet::new(), false,
            &[U256::MAX; 2], false, &[], &[], &[true, true], true, Choices::default());
        assert_eq!(low.ops.iter().filter(|op| matches!(op, LOp::Ite(..))).count(), 1);
    }
}
