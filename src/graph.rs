//! Field-level operation graph, its text form, and the recorder that builds it
//! from a kernel written in Rust.

use crate::field::{Scalar, P};
use ruint::aliases::U256;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::ops::{Add, Mul};
use std::sync::Arc;

/// Precompile input in the graph and in the lowered instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CallInput {
    Words = 0,
    Calldata = 1,
    Memory = 2,
    BytePrefix = 3,
}

/// What a call of unknown code sends: whole words, the last four bytes of a
/// word and then words, or all of the calldata. A creation can also run the
/// image that follows the code, with words after it, and a call can send
/// bytes of the calldata after typed words. The operands of `Tail` are the
/// selector, where the bytes are and how many, where they end in memory, how
/// long all of it is, and the words.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Form {
    Words, Typed, Whole, Image, Tail,
}

/// Ordered operations. Check and Panic consume a success predicate.
/// Select connects a predicate to two terminal control edges. Return
/// consumes every word in one arm. Neither produces a value.
/// Finish anchors an arm's last effect to its returned word.
/// Carry renames a word a loop starts from or a turn ends with. Head reads
/// the index and the carried words where a turn starts, and Next, the end
/// of a turn's arm, the words that take their places. Quit ends an arm of a
/// turn too: the loop is over, and what follows it finds these words in the
/// places of the carried ones. The number of the head in both is the
/// layout's (`structured/turns.rs`).
/// Join is a Select whose arms can both lead to what follows it: an arm that
/// does ends in Pass, with a word for each Joined right after the Join. The
/// number in Pass is the layout's too (`structured/meets.rs`).
/// Closed calls a known precompile and reverts on failure.
/// Call, CallCode, Delegate and Static take the address, the value where
/// there is one, the gas and the input, and answer with the status. Relay
/// and Bubble end an arm with the bytes of the last reply, and Revert with
/// four bytes of its first operand and the words after it.
/// Create and Create2 take the value, the salt of CREATE2 and the initcode,
/// and answer with the address, zero where the creation failed.
/// CodeCopy(n) puts n words of an account's code in memory, from the byte
/// at its second operand on, and CodeWord reads one of them right after.
/// SelfDestruct ends an arm and names who takes the balance.
/// Enter runs a region, which is a graph of its own (`structured/region.rs`),
/// with its operands as arguments. There Param(j) is argument j, and Back,
/// which comes last, goes on after the Enter.
/// Open(base) starts bytes of any length at that offset, where nothing else is
/// written until a Built takes them. Put writes a word at its first operand,
/// where they end so far, PutBytes calldata with zeros up to a whole word,
/// from the place of that word on, and PutRaw calldata alone. PutReply and
/// PutReplyRaw do the same with the first bytes of the last reply. Peek reads
/// the word at its operand, and a Put may also go to one that is there. A Built can
/// also hand over what lies there and leave it, so that more is put behind it.
/// Over takes bytes that were put past those: it names where they start and how
/// many they are, and the words before them are Puts like the others.
/// Panic(n) is Solidity's Panic with that number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Effect {
    Caller, Address, SLoad, SStore, TLoad, TStore, Log, LogWords(u8), Check, Panic(u8), Finish, Select, Return,
    Carry, Head, Next(u32), Quit(u32), Join, Joined, Pass(u32), Closed(u16), ClosedSlice(u16),
    /// Byte prefix, returning status and four padded CodeWord projections.
    Probe(u16, u16),
    Call(Form), CallCode(Form), Delegate(Form), Static(Form), Create(Form), Create2(Form), CodeSize, ReplyWord, Relay, Bubble, Revert,
    Gas, Balance, CodeHash, BlobHash, CodeCopy(u8), CodeWord(u8), SelfDestruct,
    /// Word `i` of what follows the code and its image, and a return of
    /// the image with every operand after it. `Options::image` is its size.
    CodeArg(u16), Deploy,
    /// Entry `x` of a table of constants, by its place in `FGraph::tables`. A
    /// line of a graph has the entries themselves (`Effect::line`).
    Data(u32),
    /// `Check`, or `Panic` where it has a number, of a word that must be zero.
    /// Only the layout of a frame has it (`codegen/structured/polarity.rs`).
    Refuse(Option<u8>),
    Origin, GasPrice, BlockHash, Coinbase, Timestamp, Number, PrevRandao,
    GasLimit, ChainId, SelfBalance, BaseFee, BlobBaseFee, ReturnDataSize,
    Enter, Param(u8), Back,
    /// A word returned by Enter, top first. Only in a scheduled projection.
    LocalResult(u8),
    Open(u16), Put, Peek, PutBytes, PutRaw, PutReply, PutReplyRaw, Built(Taker, Span), Over(Taker),
    ZeroWords,
}

/// What takes the bytes of a buffer.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Taker { Hash, Log, Return, Revert, Call, CallCode, Delegate, Static }

/// The words right below a buffer that go with it: `words` of them end at
/// `base`, and below them is a selector where `typed`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Span { pub base: u16, pub words: u8, pub typed: bool }

impl Span {
    /// How many words are stored for it, the selector's among them.
    pub fn stored(self) -> usize {
        usize::from(self.words) + usize::from(self.typed)
    }

    /// Where the first of those is.
    pub fn start(self) -> usize {
        usize::from(self.base) - 32 * self.stored()
    }

    /// Where the bytes start.
    pub fn first(self) -> usize {
        self.start() + if self.typed { 28 } else { 0 }
    }
}

impl Effect {
    /// How many operands of a call or a creation come before its input.
    pub fn operands(self) -> usize {
        use Effect::*;
        match self {
            Call(_) | CallCode(_) => 3,
            Delegate(_) | Static(_) | Create2(_) | ClosedSlice(_) => 2,
            Create(_) => 1,
            Built(Taker::Call | Taker::CallCode, _) | Over(Taker::Call | Taker::CallCode) => 3,
            Built(Taker::Delegate | Taker::Static, _) | Over(Taker::Delegate | Taker::Static) => 2,
            _ => 0,
        }
    }

    /// Whether nothing is known of memory after it: bytes of the calldata or
    /// of a code are copied there, a region runs or the frame ends. The words of the
    /// others are counted where they are stored (`Builder::store_words`),
    /// and a call names no output window.
    pub fn forgets(self) -> bool {
        use Effect::*;
        match self {
            Call(form) | CallCode(form) | Delegate(form) | Static(form) | Create(form) | Create2(form) =>
                !matches!(form, Form::Words | Form::Typed),
            _ => matches!(self, Finish | Return | Relay | Bubble | Revert | ClosedSlice(_) | Probe(..) | CodeCopy(_) | CodeWord(_) | SelfDestruct | Deploy | Enter | Back),
        }
    }

    /// Where its own result lies in memory after it: the word it copies
    /// there and reads back.
    pub fn result_at(self, inputs: usize) -> Option<usize> {
        match self {
            Effect::Closed(_) => Some(32 * inputs),
            Effect::ReplyWord | Effect::CodeArg(_) | Effect::ClosedSlice(_) => Some(0),
            _ => None,
        }
    }

    /// Whether an arm ends here with what it returns or reverts with.
    pub fn exits(self) -> bool {
        matches!(self, Effect::Return | Effect::Deploy | Effect::Relay | Effect::Bubble | Effect::Revert | Effect::SelfDestruct | Effect::Back
            | Effect::Built(Taker::Return | Taker::Revert, _) | Effect::Over(Taker::Return | Taker::Revert))
    }

    /// How a line of a graph names it.
    pub fn line(self, tables: &[Vec<U256>]) -> String {
        match self {
            Effect::Probe(addr, len) => format!("Probe({addr},{len})"),
            Effect::Data(t) => format!("Data({})", tables[t as usize].iter().map(U256::to_string).collect::<Vec<_>>().join(",")),
            _ => format!("{self:?}"),
        }
    }

    fn parse(s: &str, arity: usize) -> Self {
        use Effect::*;
        if let Some(address) = s.strip_prefix("ClosedSlice(").and_then(|n| n.strip_suffix(')')) {
            let address = address.parse().expect("precompile address");
            assert!(matches!(address, 1..=17 | 256) && arity == 2, "invalid closed slice");
            return ClosedSlice(address);
        }
        if let Some(args) = s.strip_prefix("Probe(").and_then(|n| n.strip_suffix(')')) {
            let (addr, len) = args.split_once(',').expect("precompile address and byte count");
            let addr = addr.parse().expect("precompile address");
            let len = len.parse().expect("precompile byte count");
            assert!(matches!(addr, 1..=17 | 256) && usize::from(len) <= 32 * arity, "invalid precompile prefix");
            return Probe(addr, len);
        }
        if let Some(address) = s.strip_prefix("Closed(").and_then(|n| n.strip_suffix(')')) {
            let address = address.parse().expect("precompile address");
            assert!(matches!(address, 1..=17 | 256) && arity <= 2047, "invalid closed call");
            return Closed(address);
        }
        if let Some(count) = s.strip_prefix("LogWords(").and_then(|n| n.strip_suffix(')')) {
            let n: u8 = count.parse().expect("LOG data words");
            assert!(n <= 7 && (n as usize..=n as usize + 4).contains(&arity));
            return LogWords(n);
        }
        if let Some(n) = s.strip_prefix("Panic(").and_then(|n| n.strip_suffix(')')) {
            assert_eq!(arity, 1);
            return Panic(n.parse().expect("number of a panic"));
        }
        if let Some(base) = s.strip_prefix("Open(").and_then(|n| n.strip_suffix(')')) {
            assert_eq!(arity, 0);
            return Open(base.parse().ok().filter(|n: &u16| n.is_multiple_of(32)).expect("offset of a buffer"));
        }
        let taker = |by: &str| match by {
            "Hash" => Taker::Hash, "Log" => Taker::Log, "Return" => Taker::Return, "Revert" => Taker::Revert,
            "Call" => Taker::Call, "CallCode" => Taker::CallCode, "Delegate" => Taker::Delegate, "Static" => Taker::Static,
            _ => panic!("invalid effect {s}"),
        };
        if let Some(by) = s.strip_suffix("Over").map(taker) {
            let more = arity.checked_sub(Over(by).operands() + 2).expect("where bytes start and how many they are");
            assert!(more <= if by == Taker::Log { 4 } else { 0 });
            return Over(by);
        }
        if let Some((by, span)) = s.strip_suffix(')').and_then(|s| s.split_once("Bytes(")).filter(|(by, _)| *by != "Put") {
            let numbers: Vec<u16> = span.split(',').map(|n| n.parse().expect("span of a buffer")).collect();
            let &[base, words, typed @ (0 | 1)] = &numbers[..] else { panic!("invalid span {s}") };
            let span = Span { base, words: words.try_into().expect("words of a buffer"), typed: typed == 1 };
            let by = taker(by);
            let op = Built(by, span);
            assert!(32 * span.stored() <= usize::from(base), "words below offset 0");
            let more = arity.checked_sub(op.operands() + 1 + span.stored()).expect("operands of a buffer");
            assert!(more <= if by == Taker::Log { 4 } else { 0 });
            return op;
        }
        if let Some(i) = s.strip_prefix("CodeArg(").and_then(|n| n.strip_suffix(')')) {
            assert_eq!(arity, 0);
            return CodeArg(i.parse().expect("code argument index"));
        }
        if let Some(j) = s.strip_prefix("Param(").and_then(|n| n.strip_suffix(')')) {
            assert_eq!(arity, 0);
            return Param(j.parse().ok().filter(|j| *j < 16).expect("parameter of a region"));
        }
        if let Some(n) = s.strip_prefix("CodeCopy(").and_then(|n| n.strip_suffix(')')) {
            assert_eq!(arity, 2);
            return CodeCopy(n.parse().ok().filter(|n| (1..=7).contains(n)).expect("words of code"));
        }
        if let Some(i) = s.strip_prefix("CodeWord(").and_then(|n| n.strip_suffix(')')) {
            assert_eq!(arity, 0);
            return CodeWord(i.parse().ok().filter(|i| *i < 7).expect("word of code"));
        }
        if let Some((call, form)) = s.strip_suffix(')').and_then(|s| s.split_once('(')) {
            let (form, least) = match form {
                "Words" => (Form::Words, 0),
                "Typed" => (Form::Typed, 1),
                "Whole" => (Form::Whole, 1),
                "Image" => (Form::Image, 0),
                "Tail" => (Form::Tail, 5),
                _ => panic!("invalid call input {form}"),
            };
            let op = match call {
                "Call" => Call(form),
                "CallCode" => CallCode(form),
                "Delegate" => Delegate(form),
                "Static" => Static(form),
                "Create" => Create(form),
                "Create2" => Create2(form),
                _ => panic!("invalid effect {s}"),
            };
            assert!(form != Form::Image || matches!(op, Create(_) | Create2(_)), "a call cannot send the image");
            assert!(form != Form::Tail || !matches!(op, Create(_) | Create2(_)), "a creation sends no bytes of the calldata");
            assert!(arity >= op.operands() + least && (form != Form::Whole || arity == op.operands() + 1));
            return op;
        }
        match (s, arity) {
            ("CodeSize", 1) => CodeSize, ("ReplyWord", 1) => ReplyWord,
            ("Gas", 0) => Gas, ("Balance", 1) => Balance, ("CodeHash", 1) => CodeHash,
            ("BlobHash", 1) => BlobHash, ("SelfDestruct", 1) => SelfDestruct,
            ("Relay", 0) => Relay, ("Bubble", 0) => Bubble, ("Revert", _) => Revert,
            ("Origin", 0) => Origin,
            ("GasPrice", 0) => GasPrice,
            ("BlockHash", 1) => BlockHash,
            ("Coinbase", 0) => Coinbase,
            ("Timestamp", 0) => Timestamp,
            ("Number", 0) => Number,
            ("PrevRandao", 0) => PrevRandao,
            ("GasLimit", 0) => GasLimit,
            ("ChainId", 0) => ChainId,
            ("SelfBalance", 0) => SelfBalance,
            ("BaseFee", 0) => BaseFee,
            ("BlobBaseFee", 0) => BlobBaseFee,
            ("ReturnDataSize", 0) => ReturnDataSize,
            ("Caller", 0) => Caller, ("Address", 0) => Address,
            ("SLoad", 1) => SLoad, ("SStore", 2) => SStore,
            ("TLoad", 1) => TLoad, ("TStore", 2) => TStore,
            ("Log", 1..=5) => Log, ("Check", 1) => Check,
            ("Select", 3) => Select, ("Return", _) => Return, ("Deploy", _) => Deploy,
            ("Panic", 1) => Panic(0x11), ("Put", 2) => Put, ("ZeroWords", 2) => ZeroWords, ("Peek", 1) => Peek, ("PutBytes", 4) => PutBytes, ("PutRaw", 3) => PutRaw, ("Finish", 1) => Finish,
            ("PutReply", 3) => PutReply, ("PutReplyRaw", 2) => PutReplyRaw,
            ("Carry", 1) => Carry, ("Head", 1..) => Head, ("Next", 1..) => Next(0), ("Quit", _) => Quit(0),
            ("Join", 3) => Join, ("Joined", 0) => Joined, ("Pass", _) => Pass(0),
            ("Recover", 4) => Closed(1), ("Enter", _) => Enter, ("Back", 0) => Back,
            _ => panic!("invalid effect {s} with {arity} operands"),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FNode {
    /// The predecessor is a control dependency, never an EVM stack argument.
    Effect(Effect, Parts, Option<u32>),
    /// The calldata word at this byte offset, read as its residue mod p.
    Input(u32),
    Const(U256),
    Add(u32, u32),
    Mul(u32, u32),
    /// The second where the first is not zero, the third where it is.
    Ite(u32, u32, u32),
    /// Parameter `j` of the loop this graph is the body of.
    Var(u32),
    /// Component (second) of the state the graph's loop (first) ends in.
    Loop(u32, u32),
    /// The field element `-x`.
    Neg(u32),
    /// The calldata word at this byte offset, as it is.
    Word(u32),
    /// This number, as it is.
    Num(U256),
    /// A word read as a field element.
    OfWord(u32),
    /// The second, shifted right by as many bits as the first says.
    Shr(u32, u32),
    /// 1 where the two are equal, else 0.
    Eq(u32, u32),
    /// 1 where the first is below the second, else 0.
    Lt(u32, u32),
    /// 1 where it is zero, else 0.
    IsZero(u32),
    /// Bitwise and.
    And(u32, u32),
    /// Arithmetic on words as the EVM does it: wrapping at 2^256, and 0 for a
    /// division or a remainder by zero.
    WAdd(u32, u32),
    WSub(u32, u32),
    WMul(u32, u32),
    WDiv(u32, u32),
    WMod(u32, u32),
    Or(u32, u32),
    Xor(u32, u32),
    Not(u32),
    Clz(u32),
    /// The second, shifted left by as many bits as the first says.
    WShl(u32, u32),
    /// The sum or the product of the first two, modulo the third.
    WAddMod(u32, u32, u32),
    WMulMod(u32, u32, u32),
    /// The second, shifted by as many bits as the first, a word, says: left,
    /// right, and right as a signed number.
    ShlBy(u32, u32),
    ShrBy(u32, u32),
    Sar(u32, u32),
    /// Quotient, remainder and comparison of signed numbers.
    SDiv(u32, u32),
    SMod(u32, u32),
    SLt(u32, u32),
    /// The first to the power of the second, within 2^256.
    WExp(u32, u32),
    /// The entry of table (first) of this graph at the bits of parameter
    /// (third) that the mask (second) keeps.
    Pick(u32, u32, u32),
    /// Parameter `j` of the loop this graph is the body of, as the word it
    /// is: a component kept as a word, or the turns left.
    WVar(u32),
    /// Component (second) of the state the graph's loop (first) ends in, as
    /// the word it is.
    WLoop(u32, u32),
    /// The calldata word at the byte offset this node is.
    Read(u32),
    /// The length of the call's data, and the value sent with the call.
    Size,
    Value,
    /// The hash of that many of these words, one after another: up to four.
    Hash(u8, [u32; 4]),
    /// The hash of bytes of that many of these words: of each, as many bytes
    /// as its cut's second number from the byte that is its first, byte 0
    /// being the most significant.
    HashOf(Parts),
    /// Byte `i` of a word, the first the most significant: `(i, word)`.
    Byte(u32, u32),
    /// An array of as many entries as the first says, each the second.
    ANew(u32, u32),
    /// The array (first) with its entry (second) set to (third); itself
    /// where the entry is past its end.
    ASet(u32, u32, u32),
    /// The second array where the first is not zero, the third where it is.
    AIte(u32, u32, u32),
    /// Array parameter `j` of the body this graph is.
    AVar(u32),
    /// Immutable words in this graph's table pool.
    ALit(u32),
    /// Read table t at i, with a range test unless proved in bounds.
    Rom(u32, u32, bool),
    /// Entry (second) of the array (first); 0 past its end.
    AGet(u32, u32),
    /// The number of entries of an array.
    ALen(u32),
    /// The hash of entries of the array (first): as many as (third) says
    /// from entry (second) on, each as its last (fourth, a number) bytes.
    HashArr(u32, u32, u32, u32),
    /// Calldata offset, length in bytes and an optional leading word.
    HashData(u32, u32, Option<u32>),
    /// Address, projection (0 legacy result, 1 flag, 2–9 output words), input mode, arguments, (scratch, clear after use) after layout.
    Pre(u32, u8, CallInput, Parts, Option<(u32, bool)>),
    /// Array (second) of the state the graph's loop (first) ends in, or
    /// of what its function returns.
    ALoop(u32, u32),
    /// An array as long as the first, an array: entry `i` is the word of
    /// the call's data at the second, a word, plus 32 times `i`. What a
    /// loop that fills a new array from the call's data becomes
    /// (`arrays::copies`).
    ACopy(u32, u32),
    /// What `arrays::flatten` leaves of those. The word of memory at an
    /// address.
    MLoad(u32),
    /// A word (second) stored at an address (first): the node is the base
    /// (third) of the array written, as it is after the store.
    MStore(u32, u32, u32),
    /// The base of a new array: the first, or the address the node given
    /// is, where the array before it ends.
    Base(Option<u32>),
    /// The hash of as many bytes of memory as (second) says from an
    /// address (first).
    HashMem(u32, u32),
    HashPrefix(u32, u32, u32),
    /// The hash of a window of an array in place: its base, the first entry,
    /// how many, and the length where the window may pass the end.
    HashWindow(u32, u32, u32, Option<u32>),
    /// Scratch base, calldata offset, byte count and optional prefix.
    Slice(u32, u32, u32, Option<u32>),
    /// As many bytes (second) of the call's data from an offset (first)
    /// copied to an address (third), an array's base: the node is that
    /// base, as it is after the copy.
    CdCopy(u32, u32, u32),
    /// Select the unscaled capacity of an array choice. Keep the owner
    /// distinct even when two joins select the same pair of lengths.
    JoinLen(u32, u32, u32, u32),
    /// A MemCopy with a selected source. The transient pointer must
    /// never be scheduled or witnessed as an ordinary scalar.
    JoinCopy(u32, u32, u32, u32, u32),
    /// Bytes from one array region to a disjoint destination, leaving its base.
    MemCopy(u32, u32, u32),
    /// Initialize a packed object at a cursor, leaving the payload address.
    Reserve(u32, u32),
    Fill(u32, u32, u32),
    /// Source, packed byte length, destination, bytes per entry.
    PackLow(u32, u32, u32, u8),
    /// Return the first word only after consuming the second.
    After(u32, u32),
    /// Proven in-bounds read, with the stored word and the read's source id.
    Forward(u32, u32),
}

/// The words a hash takes.
/// The parts of a hash of bytes, any number of them: of each, the word, and
/// its cut, the first byte taken and how many. A node holds a number for
/// the list, so that it stays a small value to copy and to compare: equal
/// lists have the same number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Parts(u32);

pub(crate) type PartList = (Vec<u32>, Vec<(u8, u8)>);

thread_local! {
    static PARTS: std::cell::RefCell<(Vec<PartList>, HashMap<PartList, u32>)> =
        std::cell::RefCell::new((Vec::new(), HashMap::new()));
}

impl Parts {
    pub(crate) fn since(first: usize) -> Vec<PartList> {
        PARTS.with_borrow(|parts| parts.0[first..].to_vec())
    }

    /// Replay in insertion order. A fresh worker gets the caller's IDs
    /// exactly. On return, equal additions from several workers coalesce.
    pub(crate) fn intern(lists: &[PartList]) {
        for (words, cuts) in lists { Self::new(words, cuts); }
    }

    /// Run `work` on a thread of its own, with the IDs of the caller. All else
    /// that a search keeps is of its thread, and how much work it took decides
    /// what else it tries: so one that goes on here afterwards finds what it
    /// finds without `work`. The IDs that `work` adds end with it, so it may
    /// return none.
    pub fn apart<T: Send>(work: impl FnOnce() -> T + Send) -> std::io::Result<T> {
        let parts = Self::since(0);
        std::thread::scope(|scope| {
            // As large a stack as that of a main thread, since the search nests as deep.
            let thread = std::thread::Builder::new().stack_size(8 << 20).spawn_scoped(scope, || {
                Self::intern(&parts);
                work()
            })?;
            Ok(thread.join().unwrap_or_else(|why| std::panic::resume_unwind(why)))
        })
    }

    pub fn new(words: &[u32], cuts: &[(u8, u8)]) -> Parts {
        assert_eq!(words.len(), cuts.len(), "a cut for each word of a hash");
        PARTS.with(|parts| {
            let mut parts = parts.borrow_mut();
            let key = (words.to_vec(), cuts.to_vec());
            if let Some(&id) = parts.1.get(&key) {
                return Parts(id);
            }
            let id = parts.0.len() as u32;
            parts.0.push(key.clone());
            parts.1.insert(key, id);
            Parts(id)
        })
    }

    pub fn words(self) -> Vec<u32> {
        PARTS.with(|parts| parts.borrow().0[self.0 as usize].0.clone())
    }

    pub fn cuts(self) -> Vec<(u8, u8)> {
        PARTS.with(|parts| parts.borrow().0[self.0 as usize].1.clone())
    }

    /// The same cuts of other words.
    pub fn of(self, words: &[u32]) -> Parts {
        Parts::new(words, &self.cuts())
    }
}

pub fn hashed(count: u8, words: &[u32; 4]) -> &[u32] {

    &words[..count as usize]
}

impl FNode {
    /// Whether it is one instruction by itself, or none.
    pub fn leaf(&self) -> bool {
        matches!(self, FNode::Num(_) | FNode::Word(_) | FNode::Size | FNode::Value)
    }

    /// Whether it is one instruction of three gas on its operands.
    fn cheap(&self) -> bool {
        use FNode::*;
        matches!(self, WAdd(..) | WSub(..) | And(..) | Or(..) | Xor(..) | Not(_) | Shr(..) | WShl(..) | ShlBy(..) | ShrBy(..) | Sar(..)
            | Eq(..) | Lt(..) | SLt(..) | IsZero(_) | Byte(..) | Read(_))
    }

    /// The nodes it reads, in the order it has them. A `Loop` node reads
    /// where its loop starts from, which only its graph knows.
    pub fn reads(&self) -> Vec<u32> {
        let mut reads = Vec::new();
        self.reading(|a| {
            reads.push(a);
            a
        });
        reads
    }

    /// The same node reading `to` of each node it reads.
    pub fn reading(&self, mut to: impl FnMut(u32) -> u32) -> FNode {
        use FNode::*;
        match *self {
            Input(_) | Const(_) | Var(_) | Loop(..) | Word(_) | Num(_) | Pick(..) => *self,
            ALit(_) | AVar(_) | ALoop(..) | Base(None) => *self,
            ANew(n, v) => ANew(to(n), to(v)),
            ASet(a, i, v) => ASet(to(a), to(i), to(v)),
            AIte(c, x, y) => AIte(to(c), to(x), to(y)),
            Rom(t, i, test) => Rom(t, to(i), test),
            AGet(a, i) => AGet(to(a), to(i)),
            ALen(a) => ALen(to(a)),
            ACopy(a, off) => ACopy(to(a), to(off)),
            PackLow(a, b, c, w) => PackLow(to(a), to(b), to(c), w),
            Reserve(base, n) => Reserve(to(base), to(n)),
            Fill(base, n, v) => Fill(to(base), to(n), to(v)),
            Forward(a, id) => Forward(to(a), id),
            After(a, b) => After(to(a), to(b)),
            JoinLen(c, x, y, r) => JoinLen(to(c), to(x), to(y), r),
            JoinCopy(c, x, y, n, d) => JoinCopy(to(c), to(x), to(y), to(n), to(d)),
            MemCopy(off, len, base) => MemCopy(to(off), to(len), to(base)),
            CdCopy(off, len, base) => CdCopy(to(off), to(len), to(base)),
            Pre(a, ok, data, xs, b) => Pre(a, ok, data, xs.of(&xs.words().into_iter().map(&mut to).collect::<Vec<_>>()), b.map(|(x, clear)| (to(x), clear))),
            HashData(o, n, p) => HashData(to(o), to(n), p.map(to)),
            Slice(b, o, n, p) => Slice(to(b), to(o), to(n), p.map(to)),
            HashArr(a, start, count, width) => HashArr(to(a), to(start), to(count), width),
            MLoad(a) => MLoad(to(a)),
            MStore(a, v, base) => MStore(to(a), to(v), to(base)),
            Base(Some(end)) => Base(Some(to(end))),
            HashPrefix(a, l, n) => HashPrefix(to(a), to(l), to(n)),
            HashWindow(a, s, n, l) => HashWindow(to(a), to(s), to(n), l.map(to)),
            HashMem(a, len) => HashMem(to(a), to(len)),
            WVar(_) | WLoop(..) | Size | Value => *self,
            Effect(op, xs, prev) => Effect(op, xs.of(&xs.words().into_iter().map(&mut to).collect::<Vec<_>>()), prev.map(to)),
            Read(a) => Read(to(a)),
            Hash(count, words) => {
                let mut read = words;
                for word in &mut read[..count as usize] {
                    *word = to(*word);
                }
                Hash(count, read)
            }
            HashOf(parts) => {
                let words: Vec<u32> = parts.words().into_iter().map(&mut to).collect();
                HashOf(parts.of(&words))
            }
            Byte(a, b) => Byte(to(a), to(b)),
            Add(a, b) => Add(to(a), to(b)),
            Mul(a, b) => Mul(to(a), to(b)),
            Ite(c, x, y) => Ite(to(c), to(x), to(y)),
            Neg(a) => Neg(to(a)),
            OfWord(a) => OfWord(to(a)),
            Shr(k, a) => Shr(k, to(a)),
            Eq(a, b) => Eq(to(a), to(b)),
            Lt(a, b) => Lt(to(a), to(b)),
            IsZero(a) => IsZero(to(a)),
            And(a, b) => And(to(a), to(b)),
            WAdd(a, b) => WAdd(to(a), to(b)),
            WSub(a, b) => WSub(to(a), to(b)),
            WMul(a, b) => WMul(to(a), to(b)),
            WDiv(a, b) => WDiv(to(a), to(b)),
            WMod(a, b) => WMod(to(a), to(b)),
            Or(a, b) => Or(to(a), to(b)),
            Xor(a, b) => Xor(to(a), to(b)),
            Not(a) => Not(to(a)),
            Clz(a) => Clz(to(a)),
            WShl(k, a) => WShl(k, to(a)),
            WAddMod(a, b, n) => WAddMod(to(a), to(b), to(n)),
            WMulMod(a, b, n) => WMulMod(to(a), to(b), to(n)),
            ShlBy(a, b) => ShlBy(to(a), to(b)),
            ShrBy(a, b) => ShrBy(to(a), to(b)),
            Sar(a, b) => Sar(to(a), to(b)),
            SDiv(a, b) => SDiv(to(a), to(b)),
            SMod(a, b) => SMod(to(a), to(b)),
            SLt(a, b) => SLt(to(a), to(b)),
            WExp(a, b) => WExp(to(a), to(b)),
        }
    }
}

/// Test node, fixed revert bytes, and ordered word nodes appended on failure.
pub type Requirement = (u32, Vec<u8>, Vec<u32>);

/// Argument-bearing reverts use the region checker even for scalar code.
pub fn has_payloads(reqs: &[Requirement], bodies: &[Body]) -> bool {
    reqs.iter().chain(bodies.iter().flat_map(|b| &b.requires)).any(|q| !q.2.is_empty())
}

/// A loop of a graph: start from the nodes `init` and run body number `body`
/// as many times as the word that node `count` is says.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LoopSpec {
    pub body: u32,
    /// The node that is the number of turns; none where the body is a
    /// function, called once on `init`, its arguments.
    pub count: Option<u32>,
    pub init: Vec<u32>,
    /// The arrays it starts from, or the function is given.
    pub ainit: Vec<u32>,
}

/// A loop body: its nodes, and for each component of the state the node that
/// is its next value.
#[derive(Clone)]
pub struct Body {
    pub graph: FGraph,
    pub next: Vec<u32>,
    /// The same for each array of the state; of a function, the arrays it
    /// returns.
    pub anext: Vec<u32>,
    /// The nodes a turn requires to be nonzero, each with the data the call
    /// reverts with from inside the loop where it is the first that is not.
    pub requires: Vec<Requirement>,
    /// Each required inner loop and how many direct checks precede it.
    pub ran: Vec<(usize, u32)>,
    /// The node that ends the loop where it is not zero: the state the loop
    /// ends in is then what this turn leaves, and no turn follows.
    pub stop: Option<u32>,
    /// The parameters it takes as residues, as the source has them. Every
    /// other is a word, also one whose node a pass left out: nothing reads
    /// that one, and a word is never reduced for a call. No pass may read a
    /// parameter by another kind than this set gives it.
    pub residues: BTreeSet<u32>,
}

impl Body {
    /// A body with no requirement and no stop.
    pub fn plain(graph: FGraph, next: Vec<u32>) -> Body {
        let residues = graph.residues();
        Body { graph, next, anext: Vec::new(), requires: Vec::new(), ran: Vec::new(), stop: None, residues }
    }

    /// Whether a turn may end the loop or the call by itself.
    pub fn ends(&self) -> bool {
        self.stop.is_some() || !self.requires.is_empty() || !self.ran.is_empty()
    }

    /// Which components of the state the body takes as words.
    pub fn words(&self) -> Vec<bool> {
        self.params(self.next.len())
    }

    /// Which of its first `k` parameters the body takes as words: a
    /// function has as many parameters as it has arguments.
    pub fn params(&self, k: usize) -> Vec<bool> {
        (0..k as u32).map(|j| !self.residues.contains(&j)).collect()
    }
}

/// Projections and lowered functions keep the source's table numbering.
/// Share the entire pool, including its index, until a writer adds a table.
pub type Tables = Arc<Vec<Vec<U256>>>;

/// Untrusted call boundary hint in the original ordered graph numbering.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct HeldArg {
    pub helper: u32,
    pub site: u32,
    pub argument: u32,
    pub node: u32,
}

impl HeldArg {
    fn read(row: &[&str]) -> Option<Self> {
        let ["HELD", h, s, i, n] = row else { return None };
        let decimal = |v: &str| v.bytes().all(|b| b.is_ascii_digit()).then(|| v.parse().ok()).flatten();
        Some(Self { helper: decimal(h)?, site: decimal(s)?, argument: decimal(i)?, node: decimal(n)? })
    }
}

/// Hash-consed graph. Operands are sorted, so equal terms up to commutativity share an id.
///
/// A `faithful` graph instead keeps every node it is given, unfolded and
/// unshared, at the position it was given. The Lean checker tags a word with
/// the source node it is, so a graph read from Lean must keep the source's
/// nodes one for one.
#[derive(Clone)]
pub struct FGraph {
    pub held_args: Vec<HeldArg>,
    pub nodes: Vec<FNode>,
    index: HashMap<FNode, u32>,
    faithful: bool,
    /// The offsets whose calldata words stay as many nodes in each copy as
    /// they are here, also where all else is shared (`words_apart`). In order.
    apart: Vec<u32>,
    /// The loops `Loop` nodes name.
    pub loops: Vec<LoopSpec>,
    /// The tables of constants named by Pick and ALit.
    pub tables: Tables,
    /// What `Add`, `Mul`, `Neg` and `OfWord` reduce by: one number for the
    /// kernel and its loop bodies. Nothing here needs it to be prime.
    pub modulus: U256,
    /// The reads and stores of memory that may run only on a way where
    /// tests came out so, each test a node with whether it is not zero
    /// (`arrays::flatten`): an entry laid with no test of its index,
    /// which those tests show to be one. The layout holds to it.
    pub held: std::collections::BTreeMap<u32, Vec<(u32, bool)>>,
}

/// A copy of a whole array: `AIte(1, source, ANew(ALen(source), _))`.
#[derive(Clone, Copy)]
pub(crate) struct Snapshot {
    pub source: u32,
    pub length: u32,
    /// The new array that the copy fills.
    pub place: u32,
}

impl Default for FGraph {
    /// An empty graph with the modulus a kernel has when it names none.
    fn default() -> Self {
        FGraph::over(P)
    }
}

/// A shift amount as a number of bits, if it is below 256.
fn shift(amount: U256) -> Option<usize> {
    (amount < U256::from(256)).then(|| amount.to::<usize>())
}

/// The magnitude of a word read as a signed number.
fn magnitude(x: U256) -> U256 {
    if x.bit(255) {
        x.wrapping_neg()
    } else {
        x
    }
}

impl FGraph {
    /// An empty graph of the modulus `modulus`.
    pub fn over(modulus: U256) -> Self {
        FGraph { held_args: Vec::new(), nodes: Vec::new(), index: HashMap::new(), faithful: false, apart: Vec::new(), loops: Vec::new(), tables: Tables::default(), modulus, held: Default::default() }
    }

    /// The place of `table` among the tables, where it is put if it is new.
    fn table(&mut self, table: Vec<U256>) -> u32 {
        let at = self.tables.iter().position(|other| *other == table).unwrap_or(self.tables.len());
        if at == self.tables.len() { Arc::make_mut(&mut self.tables).push(table); }
        at as u32
    }

    /// An empty graph for a copy of this one: with its modulus and tables.
    pub(crate) fn empty(&self) -> Self {
        FGraph { tables: self.tables.clone(), apart: self.apart.clone(), ..FGraph::over(self.modulus) }
    }

    /// This graph, whose copies have a calldata word as often as it is read
    /// here. A word that a length, an index, the number of turns or a test of
    /// size is made of is still one node: the bounds of an access and the proof
    /// of its memory know those by their nodes.
    pub fn words_apart(&self) -> Self {
        use FNode::*;
        let mut one: Vec<u32> = self.loops.iter().filter_map(|l| l.count).collect();
        for node in &self.nodes {
            match *node {
                ASet(_, i, _) | AGet(_, i) => one.push(i),
                ANew(n, _) => one.push(n),
                Lt(..) | SLt(..) | Slice(..) | Pre(..) | HashData(..) | HashArr(..) | ACopy(..) => one.extend(node.reads()),
                _ => {}
            }
        }
        let mut placed = vec![false; self.nodes.len()];
        while let Some(id) = one.pop() {
            if !std::mem::replace(&mut placed[id as usize], true) {
                one.extend(self.reads(id));
            }
        }
        let offsets = |placed_too: bool| self.nodes.iter().zip(&placed).filter(move |(_, &p)| p || !placed_too)
            .filter_map(|(node, _)| if let Word(o) = node { Some(*o) } else { None });
        let shared: std::collections::HashSet<u32> = offsets(true).collect();
        let mut apart: Vec<u32> = offsets(false).filter(|o| !shared.contains(o)).collect();
        apart.sort_unstable();
        apart.dedup();
        FGraph { apart, ..self.clone() }
    }

    fn intern(&mut self, node: FNode) -> u32 {
        // A new array is a place of its own, though another of its
        // length is the same array: the two are written apart.
        if self.faithful || matches!(node, FNode::ANew(..) | FNode::Effect(..)) || matches!(node, FNode::Word(o) if self.apart.binary_search(&o).is_ok()) {
            self.nodes.push(node);
            return self.nodes.len() as u32 - 1;
        }
        if let Some(&id) = self.index.get(&node) {
            return id;
        }
        let id = self.nodes.len() as u32;
        self.nodes.push(node);
        self.index.insert(node, id);
        id
    }

    fn as_const(&self, id: u32) -> Option<U256> {
        match self.nodes[id as usize] {
            FNode::Const(c) => Some(c),
            _ => None,
        }
    }

    pub fn input(&mut self, offset: u32) -> u32 {
        self.intern(FNode::Input(offset))
    }

    pub fn constant(&mut self, value: U256) -> u32 {
        self.intern(FNode::Const(value % self.modulus))
    }

    pub fn add(&mut self, a: u32, b: u32) -> u32 {
        if self.faithful {
            return self.intern(FNode::Add(a.min(b), a.max(b)));
        }
        match (self.as_const(a), self.as_const(b)) {
            (Some(x), Some(y)) => return self.constant(x.add_mod(y, self.modulus)),
            (Some(x), _) if x.is_zero() => return b,
            (_, Some(y)) if y.is_zero() => return a,
            _ => {}
        }
        self.intern(FNode::Add(a.min(b), a.max(b)))
    }

    pub fn mul(&mut self, a: u32, b: u32) -> u32 {
        if self.faithful {
            return self.intern(FNode::Mul(a.min(b), a.max(b)));
        }
        match (self.as_const(a), self.as_const(b)) {
            (Some(x), Some(y)) => return self.constant(x.mul_mod(y, self.modulus)),
            (Some(x), _) if x.is_zero() => return a,
            (_, Some(y)) if y.is_zero() => return b,
            (Some(x), _) if x == U256::from(1) => return b,
            (_, Some(y)) if y == U256::from(1) => return a,
            _ => {}
        }
        self.intern(FNode::Mul(a.min(b), a.max(b)))
    }

    /// Never folded: the checker tags a word with the source node it is, so
    /// the node must survive.
    pub fn ite(&mut self, c: u32, x: u32, y: u32) -> u32 {
        self.intern(FNode::Ite(c, x, y))
    }

    pub fn var(&mut self, j: u32) -> u32 {
        self.intern(FNode::Var(j))
    }

    /// A node as it is given: for the kinds that are never folded.
    pub fn node(&mut self, node: FNode) -> u32 {
        self.intern(node)
    }

    /// Only field arithmetic on inputs and constants: what `lift` can check.
    pub fn plain(&self) -> bool {
        self.nodes.iter().all(|node| matches!(node, FNode::Input(_) | FNode::Const(_) | FNode::Add(..) | FNode::Mul(..)))
    }

    /// The number of a loop among the graph's.
    fn spec_at(&mut self, spec: LoopSpec) -> u32 {
        let at = self.loops.iter().position(|known| *known == spec).unwrap_or_else(|| {
            self.loops.push(spec);
            self.loops.len() - 1
        });
        at as u32
    }

    /// Component `j` of the state a loop ends in: as a residue, or with
    /// `word` as the word it is.
    pub fn loop_out(&mut self, spec: LoopSpec, j: u32, word: bool) -> u32 {
        let at = self.spec_at(spec);
        self.intern(if word { FNode::WLoop(at, j) } else { FNode::Loop(at, j) })
    }

    /// Array `j` of the state a loop ends in.
    pub fn loop_arr(&mut self, spec: LoopSpec, j: u32) -> u32 {
        let at = self.spec_at(spec);
        self.intern(FNode::ALoop(at, j))
    }

    /// The region checker also proves direct reverts across internal calls.
    pub fn needs_regions(&self, bodies: &[Body]) -> bool {
        self.has_arrays() || bodies.iter().any(|b| b.graph.has_arrays()) ||
            std::iter::once(self).chain(bodies.iter().map(|b| &b.graph))
                .flat_map(|g| &g.loops)
                .any(|s| s.count.is_none() && bodies[s.body as usize].ends())
    }

    /// Whether some node is an array, or reads one.
    pub fn has_arrays(&self) -> bool {
        use FNode::*;
        self.nodes.iter().any(|node| matches!(node, ALit(_) | ANew(..) | ASet(..) | AIte(..) | AVar(_) | AGet(..) | ALen(_) | Pre(..) | HashData(..) | HashArr(..) | ALoop(..) | ACopy(..)))
    }

    /// The same graph with equal nodes shared and constants folded, and
    /// where each node of this one went. The optimizer lowers the copy; the
    /// certificate says what each of its nodes is in this one.
    pub fn shared(&self) -> (FGraph, Vec<u32>) {
        self.copied(true, false, false)
    }

    /// A copy with numbers added to a word or taken from it one after
    /// another added at once: `(p + a) + b` is `p + (a + b)`, and the same
    /// with a SUB for any of the steps. Each step of a walk through
    /// calldata is then an offset from where the walk began, and what the
    /// steps before it computed is not kept for it. The number stands for
    /// no node of this graph. With `share` the copy is the shared one;
    /// without, every other node is kept as it is written.
    pub fn at_once(&self, share: bool) -> (FGraph, Vec<u32>) {
        self.copied(share, true, false)
    }

    /// A node as a node and a number added to it, as words, where it is a
    /// sum with a number or a number taken from a node: the second operand
    /// first, as the checker reads the source (`peel`).
    fn step(&self, node: FNode) -> Option<(u32, U256)> {
        let num = |x: u32| match self.nodes[x as usize] {
            FNode::Num(c) => Some(c),
            _ => None,
        };
        match node {
            FNode::WAdd(x, y) => num(y).map(|c| (x, c)).or_else(|| num(x).map(|c| (y, c))),
            FNode::WSub(x, y) => num(y).map(|c| (x, c.wrapping_neg())),
            _ => None,
        }
    }

    /// `node`, a step from a node that is a step itself, as one step: the
    /// node the first starts from first, and the number added or, where
    /// that is the shorter to push, taken.
    fn one_step(&mut self, node: FNode) -> Option<u32> {
        let (inner, outer) = self.step(node)?;
        let (start, c) = self.step(self.nodes[inner as usize])?;
        let total = outer.wrapping_add(c);
        let back = total.wrapping_neg();
        Some(if back.byte_len() < total.byte_len() {
            let back = self.node(FNode::Num(back));
            self.node(FNode::WSub(start, back))
        } else {
            let total = self.node(FNode::Num(total));
            self.node(FNode::WAdd(start, total))
        })
    }

    /// Keep short-lived calldata products and comparisons available to DUP
    /// without pinning every shared subexpression across branch boundaries.
    pub fn local_words(&self) -> (FGraph, Vec<u32>) {
        self.copied(false, false, true)
    }

    /// The first effect of all sides of the fork `args`, with `before` as below.
    fn first_of_sides(&self, args: &Parts, before: Option<u32>) -> u32 {
        args.words()[1..].iter().map(|&end| self.first_effect(end, before)).min().expect("a fork has sides")
    }

    /// The first effect of the arm that ends in `end`, where `before` is the
    /// last one before its fork. An arm that begins with a fork begins with
    /// the first arm of that.
    fn first_effect(&self, end: u32, before: Option<u32>) -> u32 {
        let mut at = end;
        while let FNode::Effect(op, args, prev) = &self.nodes[at as usize] {
            at = match prev {
                Some(prev) if Some(*prev) != before => *prev,
                _ if matches!(op, Effect::Select | Effect::Join) => args.words()[1],
                _ => break,
            };
        }
        at
    }

    /// Ask for a copy of all of `source`. The true choice keeps what the array
    /// is, and the other side gives the layout an allocation to copy it to.
    pub(crate) fn take_snapshot(&mut self, source: u32) -> u32 {
        // The length stays at the copy: an interned one can precede a loop
        // that passes the array through, and tidy would then rename the source
        // of the copy alone at that loop.
        let length = self.nodes.len() as u32;
        self.nodes.push(FNode::ALen(source));
        let zero = self.node(FNode::Num(U256::ZERO));
        let one = self.node(FNode::Num(U256::from(1)));
        let place = self.node(FNode::ANew(length, zero));
        self.node(FNode::AIte(one, source, place))
    }

    /// The copy that `take_snapshot` asks for, if this node is one. Every pass
    /// that treats a copy apart from a choice asks here.
    pub(crate) fn snapshot(&self, id: usize) -> Option<Snapshot> {
        let FNode::AIte(c, source, place) = self.nodes[id] else { return None };
        let FNode::ANew(length, _) = self.nodes[place as usize] else { return None };
        (self.nodes[c as usize] == FNode::Num(U256::from(1)) && self.nodes[length as usize] == FNode::ALen(source))
            .then_some(Snapshot { source, length, place })
    }

    fn copied(&self, share: bool, fold: bool, local: bool) -> (FGraph, Vec<u32>) {
        // Keep snapshot lengths at their own observation point until tidy
        // has followed each source through intervening pass-through loops.
        let lengths: std::collections::HashSet<_> = (0..self.nodes.len()).filter_map(|id| Some(self.snapshot(id)?.length as usize)).collect();
        let mut out = FGraph { faithful: !share, ..self.empty() };
        let step = |out: &mut FGraph, node: FNode| match if fold { out.one_step(node) } else { None } {
            Some(sum) => sum,
            None => out.node(node),
        };
        let mut to: Vec<u32> = Vec::with_capacity(self.nodes.len());
        // At the end of a terminal arm, restore the set of available
        // expressions at its fork. In particular retain hashes computed
        // before a nested branch, never hoist sibling-only mapping keys.
        // Beside each end stand the last effect before the fork and the first
        // of all its sides.
        let mut resume = HashMap::new();
        if share {
            for node in &self.nodes {
                match node {
                    FNode::Effect(Effect::Select, args, prev) => { resume.insert(args.words()[1], (*prev, self.first_of_sides(args, *prev))); }
                    // Nor is what the other arm has there where they meet.
                    FNode::Effect(Effect::Join, args, prev) => {
                        let first = self.first_of_sides(args, *prev);
                        resume.extend(args.words()[1..].iter().map(|&end| (end, (*prev, first))));
                    }
                    _ => {}
                }
            }
        }
        for node in &self.nodes {
            if let Some((prev, first)) = resume.get(&(to.len() as u32)) {
                let limit = prev.map(|id| to[id as usize]);
                // A shift, as that of the selector, is one for both arms only
                // where it has a place before the first effect of either. Both
                // read it, so it is computed before the fork, and no word on
                // the stack may have a later place in the witness than an
                // answer that comes on top of it (`fresh` in Tx/Graph.lean).
                let first = to.get(*first as usize).copied().unwrap_or(out.nodes.len() as u32);
                out.index.retain(|n, id| limit.is_some_and(|last| *id <= last)
                    || matches!(n, FNode::Word(0) | FNode::Num(_)) || matches!(n, FNode::ShrBy(..)) && *id < first);
            }
            if local {
                use FNode::*;
                if matches!(node, Ite(..) | WLoop(..) | Loop(..)) || out.index.len() >= 16 {
                    out.index.clear();
                }
                out.faithful = !matches!(node, Word(_) | Num(_) | WMul(..) | Eq(..) | IsZero(_) | Lt(..));
            }
            let t = |x: u32| to[x as usize];
            let id = match *node {
                FNode::Input(offset) => out.input(offset),
                FNode::Const(c) => out.constant(c),
                FNode::Add(a, b) => out.add(t(a), t(b)),
                FNode::Mul(a, b) => out.mul(t(a), t(b)),
                FNode::Loop(l, j) | FNode::WLoop(l, j) | FNode::ALoop(l, j) => {
                    let spec = &self.loops[l as usize];
                    let spec = LoopSpec { body: spec.body, count: spec.count.map(|c| t(c)), init: spec.init.iter().map(|&i| t(i)).collect(), ainit: spec.ainit.iter().map(|&i| t(i)).collect() };
                    match node {
                        FNode::ALoop(..) => out.loop_arr(spec, j),
                        _ => out.loop_out(spec, j, matches!(node, FNode::WLoop(..))),
                    }
                }
                FNode::AVar(_) | FNode::Base(None) => out.node(*node),
                FNode::ALen(a) if lengths.contains(&to.len()) => {
                    out.nodes.push(FNode::ALen(t(a)));
                    out.nodes.len() as u32 - 1
                }
                array @ (FNode::ALit(_) | FNode::ANew(..) | FNode::ASet(..) | FNode::AIte(..) | FNode::AGet(..) | FNode::ALen(_) | FNode::Pre(..) | FNode::HashData(..) | FNode::HashArr(..) | FNode::ACopy(..)) => out.node(array.reading(t)),
                memory @ (FNode::Slice(..) | FNode::Rom(..) | FNode::MLoad(_) | FNode::MStore(..) | FNode::Base(Some(_)) | FNode::HashPrefix(..) | FNode::HashWindow(..) | FNode::HashMem(..) | FNode::PackLow(..) | FNode::Reserve(..) | FNode::Fill(..) | FNode::Forward(..) | FNode::After(..) | FNode::JoinLen(..) | FNode::JoinCopy(..) | FNode::MemCopy(..) | FNode::CdCopy(..)) => out.node(memory.reading(t)),
                FNode::Read(a) => out.node(FNode::Read(t(a))),
                hash @ (FNode::Effect(..) | FNode::Hash(..) | FNode::HashOf(..)) => out.node(hash.reading(t)),
                FNode::Byte(a, b) => out.node(FNode::Byte(t(a), t(b))),
                FNode::Ite(c, x, y) => out.node(FNode::Ite(t(c), t(x), t(y))),
                FNode::Neg(a) => out.node(FNode::Neg(t(a))),
                FNode::OfWord(a) => out.node(FNode::OfWord(t(a))),
                FNode::Shr(k, a) => out.node(FNode::Shr(k, t(a))),
                FNode::Eq(a, b) => out.node(FNode::Eq(t(a), t(b))),
                FNode::Lt(a, b) => out.node(FNode::Lt(t(a), t(b))),
                FNode::IsZero(a) => out.node(FNode::IsZero(t(a))),
                FNode::And(a, b) => out.node(FNode::And(t(a), t(b))),
                FNode::WAdd(a, b) => step(&mut out, FNode::WAdd(t(a), t(b))),
                FNode::WSub(a, b) => step(&mut out, FNode::WSub(t(a), t(b))),
                FNode::WMul(a, b) => out.node(FNode::WMul(t(a), t(b))),
                FNode::WDiv(a, b) => out.node(FNode::WDiv(t(a), t(b))),
                FNode::WMod(a, b) => out.node(FNode::WMod(t(a), t(b))),
                FNode::Or(a, b) => out.node(FNode::Or(t(a), t(b))),
                FNode::Xor(a, b) => out.node(FNode::Xor(t(a), t(b))),
                FNode::Clz(a) => out.node(FNode::Clz(t(a))),
                FNode::Not(a) => out.node(FNode::Not(t(a))),
                FNode::WShl(k, a) => out.node(FNode::WShl(k, t(a))),
                FNode::WAddMod(a, b, n) => out.node(FNode::WAddMod(t(a), t(b), t(n))),
                FNode::WMulMod(a, b, n) => out.node(FNode::WMulMod(t(a), t(b), t(n))),
                FNode::ShlBy(a, b) => out.node(FNode::ShlBy(t(a), t(b))),
                FNode::ShrBy(a, b) => out.node(FNode::ShrBy(t(a), t(b))),
                FNode::Sar(a, b) => out.node(FNode::Sar(t(a), t(b))),
                FNode::SDiv(a, b) => out.node(FNode::SDiv(t(a), t(b))),
                FNode::SMod(a, b) => out.node(FNode::SMod(t(a), t(b))),
                FNode::SLt(a, b) => out.node(FNode::SLt(t(a), t(b))),
                FNode::WExp(a, b) => out.node(FNode::WExp(t(a), t(b))),
                leaf @ (FNode::Var(_) | FNode::Word(_) | FNode::Num(_) | FNode::Pick(..)) => out.node(leaf),
                leaf @ (FNode::WVar(_) | FNode::Size | FNode::Value) => out.node(leaf),
            };
            to.push(id);
        }
        out.faithful = !share;
        (out, to)
    }

    /// What a node reads. A `Loop` node reads where its loop starts from,
    /// then its count.
    pub(crate) fn reads(&self, id: u32) -> Vec<u32> {
        match self.nodes[id as usize] {
            FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) => {
                let spec = &self.loops[l as usize];
                spec.init.iter().chain(&spec.ainit).copied().chain(spec.count).collect()
            }
            node => node.reads(),
        }
    }

    /// The same graph with its constants, calldata words and operands in an
    /// order the source's own order has no part in, and where each node
    /// went. `roots` are the nodes the kernel returns and requires.
    ///
    /// First the parameters of a body, then the constants and calldata words
    /// read from more than one place, each kind by its value. One read from
    /// a single place comes just before the node that reads it, so that a
    /// constant of one turn of a repetition stays within that turn. The
    /// nodes that compute come as the source computes them: that order is
    /// the schedule, and it is the source's to give. What no root needs
    /// comes last. A sum or a product then names first the operand that
    /// comes first.
    ///
    /// `asked` are the requirements of a turn. What each needs comes
    /// before what only the rest of the turn needs, the first asked
    /// first: a requirement is a root, with no place among the nodes, so
    /// where its nodes are written is not the source's order of asking.
    pub fn ordered(&self, roots: &[u32], asked: &[u32]) -> (FGraph, Vec<u32>) {
        let n = self.nodes.len();
        let leaf = |id: u32| matches!(self.nodes[id as usize], FNode::Var(_) | FNode::WVar(_) | FNode::Input(_) | FNode::Word(_) | FNode::Const(_) | FNode::Num(_));
        // The nodes of each loop: all are kept where one is needed.
        let mut of_loop: HashMap<u32, Vec<u32>> = HashMap::new();
        for (id, node) in self.nodes.iter().enumerate() {
            if let FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) = *node {
                of_loop.entry(l).or_default().push(id as u32);
            }
        }
        let mut live = vec![false; n];
        let mut uses = vec![0u32; n];
        let mut stack: Vec<u32> = roots.to_vec();
        for &r in roots {
            uses[r as usize] += 1;
        }
        while let Some(id) = stack.pop() {
            if std::mem::replace(&mut live[id as usize], true) {
                continue;
            }
            let first_of_loop = match self.nodes[id as usize] {
                FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) => {
                    stack.extend(of_loop[&l].iter().copied());
                    of_loop[&l][0] == id
                }
                _ => true,
            };
            for a in self.reads(id) {
                // A loop reads where it starts from once, not once a component.
                if first_of_loop {
                    uses[a as usize] += 1;
                }
                stack.push(a);
            }
        }
        let key = |id: u32| match self.nodes[id as usize] {
            FNode::Var(j) | FNode::WVar(j) => (0, U256::from(j)),
            FNode::Input(o) => (1, U256::from(o)),
            FNode::Word(o) => (2, U256::from(o)),
            FNode::Const(c) => (3, c),
            FNode::Num(c) => (4, c),
            _ => unreachable!("not a leaf"),
        };
        let mut placed = vec![false; n];
        let mut sequence: Vec<u32> = (0..n as u32)
            .filter(|&id| leaf(id) && (matches!(self.nodes[id as usize], FNode::Var(_) | FNode::WVar(_)) || (live[id as usize] && uses[id as usize] > 1)))
            .collect();
        sequence.sort_by_key(|&id| key(id));
        for &id in &sequence {
            placed[id as usize] = true;
        }
        let mut early = vec![usize::MAX; n];
        for (k, &ask) in asked.iter().enumerate() {
            let mut stack = vec![ask];
            while let Some(id) = stack.pop() {
                if early[id as usize] == usize::MAX {
                    early[id as usize] = k;
                    stack.extend(self.reads(id));
                }
            }
        }
        let mut computed: Vec<u32> = (0..n as u32).collect();
        computed.sort_by_key(|&id| early[id as usize]);
        for id in computed {
            if live[id as usize] && !leaf(id) {
                for a in self.reads(id) {
                    if leaf(a) && !std::mem::replace(&mut placed[a as usize], true) {
                        sequence.push(a);
                    }
                }
                placed[id as usize] = true;
                sequence.push(id);
            }
        }
        // A root that is a leaf read once, then what nothing needs.
        for pass in [true, false] {
            for id in 0..n as u32 {
                if live[id as usize] == pass && !std::mem::replace(&mut placed[id as usize], true) {
                    sequence.push(id);
                }
            }
        }
        let mut to = vec![0u32; n];
        for (at, &id) in sequence.iter().enumerate() {
            to[id as usize] = at as u32;
        }
        let mut out = self.empty();
        out.loops = self
            .loops
            .iter()
            .map(|spec| LoopSpec { body: spec.body, count: spec.count.map(|c| to[c as usize]), init: spec.init.iter().map(|&i| to[i as usize]).collect(), ainit: spec.ainit.iter().map(|&i| to[i as usize]).collect() })
            .collect();
        for &id in &sequence {
            let node = match self.nodes[id as usize].reading(|a| to[a as usize]) {
                FNode::Add(a, b) => FNode::Add(a.min(b), a.max(b)),
                FNode::Mul(a, b) => FNode::Mul(a.min(b), a.max(b)),
                node => node,
            };
            out.index.insert(node, out.nodes.len() as u32);
            out.nodes.push(node);
        }
        (out, to)
    }

    /// An ordered frame as its source has it with no word named: each word is
    /// computed where it is first needed, once on each side of a fork that
    /// needs it, and equal words are shared where both are at hand. None
    /// where no word stands before a fork that only its sides read, since no
    /// name moved one then, or where an effect does not lead to the last, and
    /// none of any other graph. Where a turn leaves its loop there is always
    /// one: what a turn and the code after the loop both make of a carried
    /// word has to be made in each, since a way out has another value for it.
    ///
    /// With `steady` a word that a loop reads and no turn changes is computed before
    /// the loop (`FirstUse::steady`), for one more word on the stack in its turns.
    ///
    /// Also where each node of this graph went, `u32::MAX` for one nothing
    /// needs, and for each node of the copy the first that is the same word.
    pub fn first_use(&self, steady: bool) -> Option<(FGraph, Vec<u32>, Vec<u32>)> {
        use FNode::*;
        let last = self.nodes.iter().rposition(|node| matches!(node, Effect(..)))? as u32;
        let known = |node: &FNode| !matches!(node, Input(_) | Const(_) | Var(_) | WVar(_) | Loop(..) | WLoop(..) | Pick(..));
        if self.has_arrays() || !self.loops.is_empty() || !self.nodes.iter().all(known) {
            return None;
        }
        let mut walk = FirstUse {
            source: self,
            out: FGraph { tables: self.tables.clone(), ..FGraph::over(self.modulus) },
            at: vec![u32::MAX; self.nodes.len()],
            first: vec![u32::MAX; self.nodes.len()],
            same: Vec::new(),
            made: Vec::new(),
            fork: 0,
            moved: false,
            readers: vec![(0, 0); self.nodes.len()],
            wide: self.wide_hashes(),
            steady: if steady { Steady::of(self, last) } else { None },
        };
        for (id, node) in self.nodes.iter().enumerate() {
            for x in if let Effect(_, args, _) = node { args.words() } else { node.reads() } {
                walk.readers[x as usize] = (walk.readers[x as usize].0 + 1, id as u32);
            }
        }
        walk.arm(last, None)?;
        let whole = self.nodes.iter().zip(&walk.first).all(|(node, &to)| to != u32::MAX || !matches!(node, Effect(..)));
        walk.out.faithful = true;
        let leaves = self.nodes.iter().any(|node| matches!(node, Effect(self::Effect::Quit(_), ..)));
        (whole && (walk.moved || leaves)).then_some((walk.out, walk.first, walk.same))
    }

    /// The hashes of three parts or more that each node is made of, with no
    /// effect between. Empty where there is none.
    fn wide_hashes(&self) -> Vec<BTreeSet<u32>> {
        let wide = |node: &FNode| matches!(node, FNode::HashOf(parts) if parts.words().len() > 2);
        if !self.nodes.iter().any(wide) { return Vec::new(); }
        let mut of: Vec<BTreeSet<u32>> = Vec::with_capacity(self.nodes.len());
        for (id, node) in self.nodes.iter().enumerate() {
            let mut own = BTreeSet::new();
            if !matches!(node, FNode::Effect(..)) {
                node.reads().into_iter().for_each(|x| own.extend(&of[x as usize]));
                if wide(node) { own.insert(id as u32); }
            }
            of.push(own);
        }
        of
    }

    /// An ordered frame with each word that is computed before a fork before the
    /// effects of its arms as well, and where each node went. A word that both
    /// arms read, or what follows them, is computed before the fork wherever it
    /// stands among the nodes. The checker takes the place of a node for the
    /// order in which it is made (`fresh` in Tx/Graph.lean). None where every
    /// word has such a place, and of any other graph.
    pub fn before_forks(&self) -> Option<(FGraph, Vec<u32>)> {
        use FNode::*;
        let n = self.nodes.len();
        let last = self.nodes.iter().rposition(|node| matches!(node, Effect(..)))? as u32;
        if self.has_arrays() || !self.loops.is_empty() { return None; }
        // The arm of each effect, and of each arm its fork and how deep it is.
        let mut arm = vec![usize::MAX; n];
        let mut arms: Vec<(u32, usize)> = vec![(u32::MAX, 0)];
        let mut todo = vec![(last, None, 0)];
        while let Some((end, before, own)) = todo.pop() {
            let mut at = Some(end);
            while at != before {
                let Effect(op, args, prev) = &self.nodes[at? as usize] else { return None };
                arm[at? as usize] = own;
                if matches!(op, self::Effect::Select | self::Effect::Join) {
                    for &end in &args.words()[1..] {
                        arms.push((at?, arms[own].1 + 1));
                        todo.push((end, *prev, arms.len() - 1));
                    }
                }
                at = *prev;
            }
        }
        let up = |own: usize, arm: &[usize]| arm[arms[own].0 as usize];
        // That of a word is the innermost with all that read it.
        if self.nodes.iter().zip(&arm).any(|(node, &own)| matches!(node, Effect(..)) && own == usize::MAX) { return None; }
        for id in (0..n).rev() {
            let own = arm[id];
            if own == usize::MAX { continue; }
            let reads = if let Effect(_, args, _) = &self.nodes[id] { args.words() } else { self.nodes[id].reads() };
            for x in reads.into_iter().map(|x| x as usize).filter(|&x| !matches!(self.nodes[x], Effect(..))) {
                let (mut a, mut b) = (own, if arm[x] == usize::MAX { own } else { arm[x] });
                while a != b {
                    if arms[a].1 >= arms[b].1 { a = up(a, &arm) } else { b = up(b, &arm) }
                }
                arm[x] = a;
            }
        }
        // Each goes before the first effect of the arms that it stands among.
        let forks: Vec<(u32, u32)> = self.nodes.iter().enumerate().filter_map(|(id, node)| match node {
            Effect(self::Effect::Select | self::Effect::Join, args, prev) => Some((self.first_of_sides(args, *prev), id as u32)),
            _ => None,
        }).collect();
        let mut to: Vec<(u32, bool)> = (0..n as u32).map(|id| (id, true)).collect();
        for (first, fork) in forks {
            for id in first..fork {
                let node = &self.nodes[id as usize];
                if !matches!(node, Effect(..)) && arm[id as usize] == arm[fork as usize] { to[id as usize] = (first, false); }
            }
        }
        if !to.iter().zip(&self.nodes).any(|(place, node)| !place.1 && !node.leaf()) { return None; }
        let mut order: Vec<u32> = (0..n as u32).collect();
        order.sort_by_key(|&id| (to[id as usize], id));
        let mut went = vec![u32::MAX; n];
        let mut out = FGraph { faithful: self.faithful, ..self.empty() };
        for id in order {
            let node = &self.nodes[id as usize];
            let reads = if let Effect(_, args, prev) = node { args.words().into_iter().chain(*prev).collect() } else { node.reads() };
            if reads.iter().any(|&x| went[x as usize] == u32::MAX) { return None; }
            let node = node.reading(|x| went[x as usize]);
            went[id as usize] = out.nodes.len() as u32;
            out.index.insert(node, went[id as usize]);
            out.nodes.push(node);
        }
        Some((out, went))
    }

    /// The parameters read as residues.
    fn residues(&self) -> BTreeSet<u32> {
        self.nodes.iter().filter_map(|node| if let FNode::Var(j) = node { Some(*j) } else { None }).collect()
    }

    /// Some node branches or loops on an input, so the code is not one straight run.
    pub fn structured(&self) -> bool {
        self.nodes.iter().any(|node| matches!(node, FNode::Ite(..) | FNode::Loop(..) | FNode::WLoop(..) | FNode::ALoop(..)))
    }

    /// Value of every node for the given calldata, which reads as zeros past
    /// its end, in a graph without arrays, hashes and loops.
    pub fn eval(&self, calldata: &[u8]) -> Vec<U256> {
        let mut v: Vec<U256> = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            let value = match *node {
                FNode::Value => U256::ZERO,
                FNode::Input(offset) => load(calldata, U256::from(offset)) % self.modulus,
                node => node
                    .read(calldata, |i| v[i as usize])
                    .or_else(|| node.computed(self.modulus, |i| v[i as usize]))
                    .unwrap_or_else(|| panic!("{node:?} is not evaluated here")),
            };
            v.push(value);
        }
        v
    }
}

/// A walk over an ordered frame for `FGraph::first_use`.
struct FirstUse<'a> {
    source: &'a FGraph,
    out: FGraph,
    /// Where each node is that is at hand here, and where it went first.
    at: Vec<u32>,
    first: Vec<u32>,
    /// For each node of the copy the first that is the same word.
    same: Vec<u32>,
    /// The words made so far, to forget at the end of an arm those it made.
    made: Vec<u32>,
    /// The test of the fork that this arm is a side of, and whether some word
    /// that stands before such a test is computed after it here.
    fork: u32,
    moved: bool,
    /// How often each node is read, and by which node last.
    readers: Vec<(u32, u32)>,
    /// See `FGraph::wide_hashes`.
    wide: Vec<BTreeSet<u32>>,
    /// Whether what no turn of a loop changes goes before it.
    steady: Option<Steady>,
}

impl FirstUse<'_> {
    /// The wide hashes that every way from after `start` to `end` reads. One
    /// that reverts or turns back to the head of a loop is no such way, and
    /// where all are of that kind there is nothing to say.
    fn hashed(&self, end: u32, start: Option<u32>) -> Option<BTreeSet<u32>> {
        use Effect::*;
        let mut all = BTreeSet::new();
        let mut at = end;
        loop {
            let FNode::Effect(op, args, prev) = self.source.nodes[at as usize] else { return None };
            let words = args.words();
            let forks = matches!(op, Select | Join);
            let own = if forks { &words[..1] } else { &words[..] };
            own.iter().for_each(|&x| all.extend(&self.wide[x as usize]));
            if forks {
                let mut sides = words[1..].iter().filter_map(|&end| self.hashed(end, prev));
                let first = sides.next()?;
                all.extend(sides.fold(first, |a, b| &a & &b));
            } else if matches!(op, Revert | Bubble | Next(_) | Quit(_) | Built(Taker::Revert, _) | Over(Taker::Revert)) {
                return None;
            }
            if prev == start { return Some(all); }
            at = prev?;
        }
    }

    /// Computes here, where the loop of `fork` starts with the word `carry`, what it
    /// reads and no turn changes, if every call that returns computes that anyway:
    /// for the test at the head, behind the loop, or on every path of a guaranteed
    /// first turn. A loop that can run zero times pays nothing extra.
    fn steady(&mut self, carry: u32, fork: u32) {
        let Some(reads) = &self.steady else { return };
        let Some(turn) = reads.turns.get(&fork) else { return };
        let source = self.source;
        let mut here = Vec::new();
        let mut chosen = HashSet::new();
        for &Candidate { id, always, first } in turn {
            let key = reads.alike[id as usize] as usize;
            if reads.live[key] != 0 || chosen.contains(&key) { continue; }
            let node = &source.nodes[id as usize];
            let ready = node.reads().into_iter().all(|x| source.nodes[x as usize].leaf()
                || self.at[x as usize] != u32::MAX || reads.live[reads.alike[x as usize] as usize] != 0);
            // A cheap operation on words already at hand saves too little
            // for one more of them. Never speculate a read on the first turn.
            if (always && (!node.cheap() || !ready)) || (!always && first && ready) {
                here.push(id);
                chosen.insert(key);
            }
        }
        // Hoisting identical expressions from both arms can be the
        // only change, even when no word is sunk past a fork.
        self.moved |= here.iter().any(|&id| id >= carry);
        self.words(here);
    }

    /// The effects from the one after `start` to `end`, and what they need.
    fn arm(&mut self, end: u32, start: Option<u32>) -> Option<()> {
        let mut effects = Vec::new();
        let mut at = Some(end);
        while at != start {
            let FNode::Effect(op, args, prev) = self.source.nodes[at? as usize] else { return None };
            effects.push((at?, op, args, prev));
            at = prev;
        }
        // A hash of many words is one word in place of them, so it is made where
        // the source has it, if it is read whatever way the call goes.
        let early = Some(()).filter(|_| !self.wide.is_empty()).and_then(|_| self.hashed(end, start)).unwrap_or_default();
        effects.reverse();
        let named = effects.iter().map(|e| e.1 == Effect::Carry).collect::<Vec<_>>();
        for (k, &(id, op, args, prev)) in effects.iter().enumerate() {
            let next = if matches!(op, Effect::Select | Effect::Join) { self.source.first_of_sides(&args, prev) } else { id };
            let stands = |&k: &u32| k < next && (k..next).all(|k| !matches!(self.source.nodes[k as usize], FNode::Effect(..)));
            let here: Vec<u32> = early.iter().copied().filter(stands).collect();
            self.words(here);
            if self.steady.is_some() && named[k] && (k == 0 || !named[k - 1]) {
                let head = k + named[k..].iter().take_while(|&&named| named).count();
                if let Some(&[(_, Effect::Head, ..), (fork, Effect::Select, ..)]) = effects.get(head..head + 2) { self.steady(id, fork); }
            }
            let words = args.words();
            if matches!(op, Effect::Select | Effect::Join) {
                let (&test, ends) = words.split_first()?;
                self.words(vec![test]);
                let outer = std::mem::replace(&mut self.fork, test);
                for &end in ends {
                    let (nodes, made) = (self.out.nodes.len() as u32, self.made.len());
                    self.arm(end, prev)?;
                    for id in self.made.drain(made..) {
                        // Roll back this arm's additions without scanning the
                        // entire enclosing frame at every loop exit.
                        let at = std::mem::replace(&mut self.at[id as usize], u32::MAX);
                        if at >= nodes { self.out.index.remove(&self.out.nodes[at as usize]); }
                        if let Some(r) = &mut self.steady { r.live[r.alike[id as usize] as usize] -= 1; }
                    }
                }
                self.fork = outer;
            } else {
                self.words(words);
            }
            let node = self.source.nodes[id as usize].reading(|x| self.at[x as usize]);
            self.at[id as usize] = self.out.node(node);
            self.first[id as usize] = self.at[id as usize];
            self.same.push(self.at[id as usize]);
            // Of the words that the source has right after an effect and
            // makes of its answer, two kinds stay. One that is read once, by
            // a later effect than the next, has no name to move it. And the
            // next index of a loop is among the words the loop starts from:
            // the checker takes no word made later for one a turn ends with.
            let next: Vec<u32> = (id + 1..self.source.nodes.len() as u32).take_while(|&k| !matches!(self.source.nodes[k as usize], FNode::Effect(..))).collect();
            let mut made = BTreeSet::from([id]);
            for &k in &next {
                if self.source.nodes[k as usize].reads().iter().any(|x| made.contains(x)) { made.insert(k); }
            }
            let end = id + 1 + next.len() as u32;
            let stays = next.into_iter().filter(|&k| made.contains(&k) && (op == Effect::Carry || matches!(self.readers[k as usize], (1, last) if last > end))).collect();
            self.words(stays);
        }
        Some(())
    }

    /// Computes here the words `xs` and what they need, those that are not at
    /// hand, as the source writes a term: the size and the value of the call
    /// first, and each operand after the ones before it.
    fn words(&mut self, xs: Vec<u32>) {
        let (mut todo, mut seen) = (xs.clone(), BTreeSet::new());
        while let Some(id) = todo.pop() {
            if self.at[id as usize] == u32::MAX && seen.insert(id) {
                todo.extend(self.source.nodes[id as usize].reads());
            }
        }
        seen.into_iter().filter(|&id| matches!(self.source.nodes[id as usize], FNode::Size | FNode::Value)).for_each(|id| self.word(id));
        xs.into_iter().for_each(|x| self.word(x));
    }

    /// Computes the word of node `id` here if it is not at hand, and before
    /// it what it reads.
    fn word(&mut self, id: u32) {
        if self.at[id as usize] != u32::MAX {
            return;
        }
        let node = self.source.nodes[id as usize];
        self.moved |= id < self.fork && !node.leaf();
        node.reads().into_iter().for_each(|x| self.word(x));
        let to = self.out.node(node.reading(|x| self.at[x as usize]));
        if to as usize == self.same.len() {
            self.same.push(to);
        }
        // Two nodes of the source that went to one are one word wherever
        // either is computed again.
        let first = &mut self.first[id as usize];
        if *first == u32::MAX {
            *first = to;
        }
        join(&mut self.same, *first, to);
        self.at[id as usize] = to;
        self.made.push(id);
        if let Some(r) = &mut self.steady { r.live[r.alike[id as usize] as usize] += 1; }
    }
}

/// Per-frame identities and availability. Each turn holds only its own
/// candidates, in source order, never a copy of the whole continuation.
struct Steady {
    alike: Vec<u32>,
    live: Vec<usize>,
    turns: HashMap<u32, Vec<Candidate>>,
    #[cfg(test)]
    visits: usize,
}

#[derive(Clone, Copy)]
struct Candidate {
    id: u32,
    always: bool,
    first: bool,
}

impl Steady {
    fn of(source: &FGraph, last: u32) -> Option<Self> {
        if !source.nodes.iter().any(|n| matches!(n, FNode::Effect(Effect::Head, ..))) { return None; }
        let n = source.nodes.len();
        let mut first = HashMap::new();
        let mut alike = Vec::with_capacity(n);
        // One past the latest effect an expression depends on. Comparing
        // this with Carry replaces a fresh variance scan of each prefix.
        let mut after = Vec::with_capacity(n);
        let mut size = n;
        for (id, node) in source.nodes.iter().enumerate() {
            let own = id as u32;
            let args = node.reads();
            size += args.len();
            if matches!(node, FNode::Effect(..)) {
                alike.push(own);
                after.push(own + 1);
            } else {
                alike.push(*first.entry(node.reading(|x| alike[x as usize])).or_insert(own));
                after.push(args.iter().map(|&x| after[x as usize]).max().unwrap_or(0));
            }
        }
        let allowance = size.saturating_mul(64);
        let mut reads = Reads {
            source, alike: &alike, after, by_word: vec![Vec::new(); n],
            remaining: allowance,
        };
        reads.always(last, None, Some(&Marked::new()), false).ok()?;
        // Transpose once, so neither node order nor tie breaking depends
        // on the iteration order of a sparse set.
        let mut turns = HashMap::<_, Vec<_>>::new();
        for (id, uses) in reads.by_word.into_iter().enumerate() {
            for (fork, always, first) in uses {
                turns.entry(fork).or_default().push(Candidate { id: id as u32, always, first });
            }
        }
        Some(Self {
            #[cfg(test)]
            visits: allowance - reads.remaining,
            alike, live: vec![0; n], turns,
        })
    }
}

type Marked = HashSet<u32>;

struct Reads<'a> {
    source: &'a FGraph,
    alike: &'a [u32],
    after: Vec<u32>,
    by_word: Vec<Vec<(u32, bool, bool)>>,
    remaining: usize,
}

impl Reads<'_> {
    // Nested turns, joins and shared expression DAGs can revisit the same
    // edges. Bound even those by a linear allowance for this optional order.
    fn spend(&mut self, n: usize) -> Result<(), ()> {
        self.remaining = self.remaining.checked_sub(n).ok_or(())?;
        Ok(())
    }

    fn add(&mut self, id: u32, to: &mut Marked, canonical: bool) -> Result<(), ()> {
        let mut todo = vec![id];
        while let Some(id) = todo.pop() {
            self.spend(1)?;
            let id = if canonical { self.alike[id as usize] } else { id };
            let node = &self.source.nodes[id as usize];
            if matches!(node, FNode::Effect(..)) || !to.insert(id) { continue; }
            todo.extend(node.reads());
        }
        Ok(())
    }

    /// Walk backwards once through consecutive loops. The exit set moves
    /// into the enclosing arm. Only a join's Pass needs a copy of its rest.
    /// None excludes a reverting path or a back edge from the intersection.
    fn always(&mut self, end: u32, start: Option<u32>, rest: Option<&Marked>, within: bool) -> Result<Option<Marked>, ()> {
        use Effect::*;
        let mut all = Some(Marked::new());
        let mut at = Some(end);
        while at != start {
            self.spend(1)?;
            let id = at.ok_or(())?;
            let FNode::Effect(op, args, prev) = self.source.nodes[id as usize] else { return Err(()) };
            let words = args.words();
            match op {
                Revert | Bubble | Built(Taker::Revert, _) | Over(Taker::Revert) => all = None,
                Next(_) | Quit(_) if within => all = None,
                Pass(_) => {
                    self.spend(rest.map_or(0, Marked::len))?;
                    all = rest.cloned();
                }
                _ => {}
            }
            let forks = matches!(op, Select | Join);
            let of_loop = op == Select && prev.is_some_and(|p| matches!(self.source.nodes[p as usize], FNode::Effect(Head, ..)));
            if forks {
                let mut common: Option<Marked> = None;
                for (k, &side) in words[1..].iter().enumerate() {
                    let Some(side) = self.always(side, prev, all.as_ref(), within || of_loop && k == 0)? else { continue };
                    common = Some(if let Some(a) = common {
                        self.spend(a.len().min(side.len()))?;
                        a.intersection(&side).copied().collect()
                    } else { side });
                }
                all = common;
            }
            if let Some(set) = &mut all {
                for &x in &words[..if forks { 1 } else { words.len() }] { self.add(x, set, true)?; }
            }
            if of_loop && !within {
                self.record(id, prev.ok_or(())?, words[0], words[1], &mut all)?;
            }
            at = prev;
        }
        Ok(all)
    }

    fn record(&mut self, fork: u32, head: u32, test: u32, body: u32, all: &mut Option<Marked>) -> Result<(), ()> {
        let nodes = &self.source.nodes;
        let mut carry = head;
        while let FNode::Effect(_, _, Some(p)) = nodes[carry as usize] {
            if !matches!(nodes[p as usize], FNode::Effect(Effect::Carry, ..)) { break; }
            carry = p;
            if let (Some(set), FNode::Effect(_, args, _)) = (all.as_mut(), nodes[p as usize]) {
                for x in args.words() { self.add(x, set, true)?; }
            }
        }
        // Count Next and Quit as ends when pricing a guaranteed first
        // iteration. This walk also records the loops nested in this turn.
        let first = self.always(body, Some(head), Some(&Marked::new()), false)?;
        let bound = match nodes[test as usize] {
            FNode::Lt(i, n) if i == carry => match nodes[n as usize] {
                FNode::Num(n) => n,
                _ => U256::ZERO,
            },
            _ => U256::ZERO,
        };
        let forced = !bound.is_zero() && matches!(nodes[carry as usize], FNode::Effect(Effect::Carry, init, _)
            if matches!(init.words()[..], [x] if nodes[x as usize] == FNode::Num(U256::ZERO)));
        // Use original IDs here: the first equal word could belong to a
        // different method.
        let mut turn = Marked::new();
        self.add(test, &mut turn, false)?;
        self.some(body, Some(head), &mut turn)?;
        for id in turn {
            let node = &nodes[id as usize];
            if self.after[id as usize] > carry || node.leaf() { continue; }
            let key = &self.alike[id as usize];
            let digest = bound > U256::ONE && id < carry && matches!(node, FNode::Hash(..) | FNode::HashOf(..));
            let always = digest || all.as_ref().is_some_and(|s| s.contains(key));
            let once = forced && id < carry && matches!(node, FNode::WDiv(..) | FNode::WMod(..) | FNode::WMul(..))
                && first.as_ref().is_some_and(|s| s.contains(key));
            if always || once { self.by_word[id as usize].push((fork, always, once)); }
        }
        Ok(())
    }

    /// Marks what some way from after start to end reads.
    fn some(&mut self, end: u32, start: Option<u32>, to: &mut Marked) -> Result<(), ()> {
        let mut todo = vec![(end, start)];
        while let Some((end, start)) = todo.pop() {
            let mut at = Some(end);
            while let Some(id) = at.filter(|_| at != start) {
                self.spend(1)?;
                let FNode::Effect(op, args, prev) = self.source.nodes[id as usize] else { return Err(()) };
                let words = args.words();
                let forks = matches!(op, Effect::Select | Effect::Join);
                for &x in &words[..if forks { 1 } else { words.len() }] { self.add(x, to, false)?; }
                if forks { todo.extend(words[1..].iter().map(|&side| (side, prev))); }
                at = prev;
            }
        }
        Ok(())
    }
}

/// Has two nodes be the same word. `same` leads from each to an earlier
/// one, and from the first to itself.
pub(crate) fn join(same: &mut [u32], a: u32, b: u32) {
    let [a, b] = [a, b].map(|mut id| {
        while same[id as usize] != id {
            id = same[id as usize];
        }
        id
    });
    same[a.max(b) as usize] = a.min(b);
}

/// The word of the calldata at `offset`, with zeros past its end.
pub fn load(calldata: &[u8], offset: U256) -> U256 {
    let from = usize::try_from(offset).unwrap_or(usize::MAX);
    U256::from_be_bytes(std::array::from_fn::<u8, 32, _>(|i| {
        from.checked_add(i).and_then(|at| calldata.get(at)).copied().unwrap_or(0)
    }))
}

impl FNode {
    /// The value of a node that reads the calldata, from those it names.
    pub fn read(&self, calldata: &[u8], v: impl Fn(u32) -> U256) -> Option<U256> {
        Some(match *self {
            FNode::Word(offset) => load(calldata, U256::from(offset)),
            FNode::Read(a) => load(calldata, v(a)),
            FNode::Size => U256::from(calldata.len()),
            _ => return None,
        })
    }

    /// The value of a node that only computes, from those it names. None for
    /// one that asks for the call, a parameter, a loop, a hash or an array.
    pub fn computed(&self, p: U256, v: impl Fn(u32) -> U256) -> Option<U256> {
        Some(match *self {
            FNode::Const(c) | FNode::Num(c) => c,
            FNode::Add(a, b) => v(a).add_mod(v(b), p),
            FNode::Mul(a, b) => v(a).mul_mod(v(b), p),
            FNode::Ite(c, x, y) => if v(c).is_zero() { v(y) } else { v(x) },
            FNode::Byte(i, a) => match u32::try_from(v(i)) {
                Ok(i) if i < 32 => (v(a) >> (248 - 8 * i as usize)) & U256::from(0xffu64),
                _ => U256::ZERO,
            },
            FNode::Neg(a) => (p - v(a) % p) % p,
            FNode::OfWord(a) => v(a) % p,
            FNode::Shr(k, a) => v(a) >> k as usize,
            FNode::Eq(a, b) => U256::from(v(a) == v(b)),
            FNode::Lt(a, b) => U256::from(v(a) < v(b)),
            FNode::IsZero(a) => U256::from(v(a).is_zero()),
            FNode::And(a, b) => v(a) & v(b),
            FNode::WAdd(a, b) => v(a).wrapping_add(v(b)),
            FNode::WSub(a, b) => v(a).wrapping_sub(v(b)),
            FNode::WMul(a, b) => v(a).wrapping_mul(v(b)),
            FNode::WDiv(a, b) => v(a).checked_div(v(b)).unwrap_or_default(),
            FNode::WMod(a, b) => v(a).checked_rem(v(b)).unwrap_or_default(),
            FNode::Or(a, b) => v(a) | v(b),
            FNode::Xor(a, b) => v(a) ^ v(b),
            FNode::Clz(a) => U256::from(v(a).leading_zeros()),
            FNode::Not(a) => !v(a),
            FNode::WShl(k, a) => v(a) << k as usize,
            FNode::WAddMod(a, b, n) => v(a).add_mod(v(b), v(n)),
            FNode::WMulMod(a, b, n) => v(a).mul_mod(v(b), v(n)),
            FNode::ShlBy(s, a) => shift(v(s)).map_or(U256::ZERO, |s| v(a) << s),
            FNode::ShrBy(s, a) => shift(v(s)).map_or(U256::ZERO, |s| v(a) >> s),
            FNode::Sar(s, a) => {
                let (x, negative) = (v(a), v(a).bit(255));
                match (shift(v(s)), negative) {
                    (Some(s), false) => x >> s,
                    (Some(s), true) => !(!x >> s),
                    (None, false) => U256::ZERO,
                    (None, true) => U256::MAX,
                }
            }
            FNode::SDiv(a, b) => {
                let (x, y) = (v(a), v(b));
                let quotient = magnitude(x).checked_div(magnitude(y)).unwrap_or_default();
                if x.bit(255) != y.bit(255) { quotient.wrapping_neg() } else { quotient }
            }
            FNode::SMod(a, b) => {
                let (x, y) = (v(a), v(b));
                let remainder = magnitude(x).checked_rem(magnitude(y)).unwrap_or_default();
                if x.bit(255) { remainder.wrapping_neg() } else { remainder }
            }
            FNode::SLt(a, b) => {
                let (x, y) = (v(a), v(b));
                U256::from(if x.bit(255) == y.bit(255) { x < y } else { x.bit(255) })
            }
            FNode::WExp(a, b) => v(a).wrapping_pow(v(b)),
            _ => return None,
        })
    }
}

/// A kernel read from its text form: one node per line (`I offset`, `C hex`,
/// `A x y`, `M x y`, `T c x y`, `L body count j init...`, `G x` for a negation,
/// `W offset`, `U hex`, `F x`, `R bits x`, `E x y`, `S x y`, `Z x` and `D x y`
/// for the words, `read x` for the calldata word at a computed offset,
/// `size` and `value` for the call's, `keccak x...` for a hash, `WV j` and `WL body count j init...`
/// for a parameter and a loop's result kept as words, `wadd x y` and the like for their arithmetic, `K mask j
/// entries...` for a table entry chosen by parameter `j`, naming earlier
/// lines by position), then `O` and the outputs,
/// then `Q` and the nodes required to be nonzero, if any, each as `node` or
/// `node:hex` with the bytes it reverts with. Loop bodies come
/// first, each from a `B` line to an `N next...` line, with `V j` for its
/// parameters; before its `N` line a body may have a `Q` line of its own,
/// what a turn requires, and a `stop node` line, the node that ends the
/// loop where it is not zero. An entry `ran:node` of either `Q` line
/// asks that the loop node `node` is a component of did not fail, and
/// the kernel's `ranif:c:node` asks it only where node `c` is not zero. A `P hex` line before them all names the modulus, where it
/// is not the one a kernel has by default.
///
/// Arrays: `anew n v`, `aset a i v`, `aite c x y`, `aget a i`, `alen a` and
/// `AV j` for an array parameter; `harr a start count width` for the hash
/// of entries; `XL body count kind j init... | ainit...` for what a loop
/// with arrays in its state ends in, `kind` being `r` for a residue, `w`
/// for a word and `a` for an array, and `xcall body kind j args... |
/// aargs...` the same of a function; and in a body an `AN anext...` line
/// before its `N` line, the next arrays or the arrays returned.
#[derive(Clone)]
pub struct Parsed {
    pub graph: FGraph,
    pub outputs: Vec<u32>,
    /// Calldata offsets read, in rising order.
    pub inputs: Vec<u32>,
    /// Text position of each node here: the node's own id, as the graph is faithful.
    pub position: HashMap<u32, u32>,
    pub bodies: Vec<Body>,
    /// Nodes the kernel requires to be nonzero, each with the data it reverts
    /// with: the call reverts with the data of the first that is zero.
    pub requires: Vec<Requirement>,
    /// Loops asked not to have failed: where in `requires` each stands, a
    /// node that is a component of the loop, and the node it is asked
    /// under, if any. The code has nothing to do for one, since a turn
    /// that fails reverts where it does.
    pub ran: Vec<(usize, u32, Option<u32>)>,
}

/// The functions of a contract's text, each with its selector: an `X hex`
/// line starts one. Nothing if the text is one kernel.
pub fn parse_contract(text: &str) -> Vec<(u32, Parsed)> {
    let mut functions: Vec<(u32, String)> = Vec::new();
    for line in text.lines() {
        if let Some(selector) = line.strip_prefix("X ") {
            functions.push((u32::from_str_radix(selector.trim(), 16).expect("selector"), String::new()));
        } else if let Some((_, body)) = functions.last_mut() {
            body.push_str(line);
            body.push('\n');
        }
    }
    functions.into_iter().map(|(selector, body)| (selector, parse(&body))).collect()
}

pub fn parse(text: &str) -> Parsed {
    // The modulus is the kernel's and its bodies': read before any node.
    let modulus = text
        .lines()
        .find_map(|line| line.strip_prefix("P "))
        .map_or(P, |value| crate::field::hex(value.trim()));
    assert!(!modulus.is_zero(), "a kernel's modulus is not zero");
    let faithful = || FGraph { faithful: true, ..FGraph::over(modulus) };
    let mut graph = faithful();
    let mut here: Vec<u32> = Vec::new();
    let mut position: HashMap<u32, u32> = HashMap::new();
    let mut outputs: Vec<u32> = Vec::new();
    let mut inputs: Vec<u32> = Vec::new();
    let mut bodies: Vec<Body> = Vec::new();
    let mut requires: Vec<Requirement> = Vec::new();
    let mut ran: Vec<(usize, u32, Option<u32>)> = Vec::new();
    // What the body being read requires, and its stop.
    let mut body_ran = Vec::new();
    let mut asked: Vec<Requirement> = Vec::new();
    let mut stop: Option<u32> = None;
    let mut anext: Vec<u32> = Vec::new();
    // The kernel's own graph and positions, set aside while a body is read.
    let mut outer: Option<(FGraph, Vec<u32>)> = None;
    for line in text.lines() {
        let mut parts = line.split_whitespace();
        let Some(kind) = parts.next() else { continue };
        let args: Vec<&str> = parts.collect();
        let number = |i: usize| args[i].parse::<u32>().expect("number");
        let at = |i: usize| here[number(i) as usize];
        let id = match kind {
            "PROC" => {
                if outer.is_none() {
                    graph.held_args.extend(HeldArg::read(&args));
                }
                continue;
            }
            "P" | "DYNAMIC_RETURN" | "PAIR_RETURN" | "RAW_RETURN" => continue,
            "B" => {
                outer = Some((std::mem::replace(&mut graph, faithful()), std::mem::take(&mut here)));
                continue;
            }
            "N" => {
                let next = (0..args.len()).map(at).collect();
                let (kernel, positions) = outer.take().expect("N without B");
                bodies.push(Body { residues: graph.residues(), graph: std::mem::replace(&mut graph, kernel), next, anext: std::mem::take(&mut anext), requires: std::mem::take(&mut asked), ran: std::mem::take(&mut body_ran), stop: stop.take() });
                here = positions;
                continue;
            }
            "I" => {
                let offset = number(0);
                if outer.is_none() && !inputs.contains(&offset) {
                    inputs.push(offset);
                }
                graph.input(offset)
            }
            "C" => graph.constant(crate::field::hex(args[0])),
            "A" => graph.add(at(0), at(1)),
            "M" => graph.mul(at(0), at(1)),
            "T" => graph.ite(at(0), at(1), at(2)),
            "V" => graph.var(number(0)),
            "G" => graph.node(FNode::Neg(at(0))),
            "W" => graph.node(FNode::Word(number(0))),
            "U" => graph.node(FNode::Num(crate::field::hex(args[0]))),
            "F" => graph.node(FNode::OfWord(at(0))),
            "R" => graph.node(FNode::Shr(number(0), at(1))),
            "E" => graph.node(FNode::Eq(at(0), at(1))),
            "S" => graph.node(FNode::Lt(at(0), at(1))),
            "Z" => graph.node(FNode::IsZero(at(0))),
            "D" => graph.node(FNode::And(at(0), at(1))),
            "wadd" => graph.node(FNode::WAdd(at(0), at(1))),
            "wsub" => graph.node(FNode::WSub(at(0), at(1))),
            "wmul" => graph.node(FNode::WMul(at(0), at(1))),
            "wdiv" => graph.node(FNode::WDiv(at(0), at(1))),
            "wmod" => graph.node(FNode::WMod(at(0), at(1))),
            "or" => graph.node(FNode::Or(at(0), at(1))),
            "xor" => graph.node(FNode::Xor(at(0), at(1))),
            "clz" => graph.node(FNode::Clz(at(0))),
            "not" => graph.node(FNode::Not(at(0))),
            "shl" => graph.node(FNode::WShl(number(0), at(1))),
            "waddmod" => graph.node(FNode::WAddMod(at(0), at(1), at(2))),
            "wmulmod" => graph.node(FNode::WMulMod(at(0), at(1), at(2))),
            "shlby" => graph.node(FNode::ShlBy(at(0), at(1))),
            "shrby" => graph.node(FNode::ShrBy(at(0), at(1))),
            "sar" => graph.node(FNode::Sar(at(0), at(1))),
            "sdiv" => graph.node(FNode::SDiv(at(0), at(1))),
            "smod" => graph.node(FNode::SMod(at(0), at(1))),
            "slt" => graph.node(FNode::SLt(at(0), at(1))),
            "wexp" => graph.node(FNode::WExp(at(0), at(1))),
            "K" => {
                Arc::make_mut(&mut graph.tables).push(args[2..].iter().map(|entry| crate::field::hex(entry)).collect());
                graph.node(FNode::Pick(graph.tables.len() as u32 - 1, number(0), number(1)))
            }
            "L" => {
                let init = (3..args.len()).map(at).collect();
                graph.loop_out(LoopSpec { body: number(0), count: Some(at(1)), init, ainit: Vec::new() }, number(2), false)
            }
            "WL" => {
                let init = (3..args.len()).map(at).collect();
                graph.loop_out(LoopSpec { body: number(0), count: Some(at(1)), init, ainit: Vec::new() }, number(2), true)
            }
            // A function's result: the body, which result, then the arguments.
            "call" | "wcall" => {
                let init = (2..args.len()).map(at).collect();
                graph.loop_out(LoopSpec { body: number(0), count: None, init, ainit: Vec::new() }, number(1), kind == "wcall")
            }
            // With arrays: the words, a bar, the arrays.
            "XL" | "xcall" => {
                let from = if kind == "XL" { 4 } else { 3 };
                let bar = args.iter().position(|&arg| arg == "|").expect("a bar before the arrays");
                let spec = LoopSpec { body: number(0), count: (kind == "XL").then(|| at(1)), init: (from..bar).map(at).collect(), ainit: (bar + 1..args.len()).map(at).collect() };
                let j = number(from - 1);
                match args[from - 2] {
                    "a" => graph.loop_arr(spec, j),
                    out => graph.loop_out(spec, j, out == "w"),
                }
            }
            "AV" => graph.node(FNode::AVar(number(0))),
            "anew" => graph.node(FNode::ANew(at(0), at(1))),
            "aset" => graph.node(FNode::ASet(at(0), at(1), at(2))),
            "aite" => graph.node(FNode::AIte(at(0), at(1), at(2))),
            "alit" => {
                assert!(u32::try_from(args.len()).is_ok(), "literal array length");
                let t = graph.table(args.iter().map(|x| crate::field::hex(x)).collect());
                graph.node(FNode::ALit(t))
            }
            "aget" => graph.node(FNode::AGet(at(0), at(1))),
            "alen" => graph.node(FNode::ALen(at(0))),
            "acopy" => graph.node(FNode::ACopy(at(0), at(1))),
            "pre" => {
                let (addr, status, data) = (number(0), number(1), number(2));
                assert!(matches!(addr, 1..=17 | 256) && status <= 9 && ((data == 0 && status <= 1) || (data == 1 && args.len() == 5) || (data == 2 && args.len() == 6) || (data == 3 && status > 0 && args.len() == 5)), "invalid precompile");
                let xs: Vec<_> = (3..args.len()).map(at).collect();
                let input = match data { 0 => CallInput::Words, 1 => CallInput::Calldata, 2 => CallInput::Memory, _ => CallInput::BytePrefix };
                graph.node(FNode::Pre(addr, status as u8, input, Parts::new(&xs, &vec![(0, 32); xs.len()]), None))
            }
            "hdata" if matches!(args.len(), 2 | 3) => graph.node(FNode::HashData(at(0), at(1), (args.len() == 3).then(|| at(2)))),
            "harr" => graph.node(FNode::HashArr(at(0), at(1), at(2), number(3))),
            "AN" => {
                assert!(outer.is_some(), "next arrays outside a body");
                anext = (0..args.len()).map(at).collect();
                continue;
            }
            "WV" => graph.node(FNode::WVar(number(0))),
            "read" => graph.node(FNode::Read(at(0))),
            "size" => graph.node(FNode::Size),
            "effect" => {
                let xs: Vec<_> = (2..args.len()).map(at).collect();
                let prev = (args[1] != "-").then(|| at(1));
                let op = match args[0].strip_prefix("Data(").and_then(|list| list.strip_suffix(')')) {
                    Some(list) => {
                        assert_eq!(xs.len(), 1, "a table is read at one index");
                        assert!(list.split(',').all(|n| !n.is_empty()), "an entry with no digits");
                        let table: Vec<U256> = list.split(',').map(|n| n.parse().expect("entry of a table")).collect();
                        Effect::Data(graph.table(table))
                    }
                    None => Effect::parse(args[0], xs.len()),
                };
                graph.node(FNode::Effect(op, Parts::new(&xs, &vec![(0, 32); xs.len()]), prev))
            }
            "keccak" => {
                assert!(args.len() <= 4, "a hash of more than four words");
                let mut words = [0u32; 4];
                for (i, word) in words.iter_mut().enumerate().take(args.len()) {
                    *word = at(i);
                }
                graph.node(FNode::Hash(args.len() as u8, words))
            }
            "hash" => {
                let (mut words, mut cuts) = (Vec::new(), Vec::new());
                for part in &args {
                    let fields: Vec<u32> = part.split(':').map(|field| field.parse().expect("number")).collect();
                    words.push(here[fields[0] as usize]);
                    cuts.push((fields[1] as u8, fields[2] as u8));
                }
                graph.node(FNode::HashOf(Parts::new(&words, &cuts)))
            }
            "byte" => graph.node(FNode::Byte(at(0), at(1))),
            "value" => graph.node(FNode::Value),
            "O" => {
                outputs = (0..args.len()).map(at).collect();
                continue;
            }
            "Q" => {
                for arg in &args {
                    let place = |node: &str| here[node.parse::<usize>().expect("number")];
                    if let Some(node) = arg.strip_prefix("ran:") {
                        if outer.is_some() {
                            body_ran.push((asked.len(), place(node)));
                        } else {
                            ran.push((requires.len(), place(node), None));
                        }
                        continue;
                    }
                    if let Some((under, node)) = arg.strip_prefix("ranif:").and_then(|rest| rest.split_once(':')) {
                        assert!(outer.is_none(), "a body cannot ask conditionally about an inner loop");
                        ran.push((requires.len(), place(node), Some(place(under))));
                        continue;
                    }
                    let mut fields = arg.split(':');
                    let node = fields.next().unwrap();
                    let data = fields.next().unwrap_or("");
                    let args: Vec<_> = fields.map(place).collect();
                    assert!(args.is_empty() || (args.len() <= 8 && data.len() == 8));
                    let bytes = (0..data.len() / 2).map(|i| u8::from_str_radix(&data[2 * i..2 * i + 2], 16).expect("hex")).collect();
                    let asks = (here[node.parse::<usize>().expect("number")], bytes, args);
                    if outer.is_some() { asked.push(asks) } else { requires.push(asks) }
                }
                continue;
            }
            "stop" => {
                assert!(outer.is_some(), "a stop outside a body");
                stop = Some(at(0));
                continue;
            }
            other => panic!("unknown node kind {other}"),
        };
        if outer.is_none() {
            position.entry(id).or_insert(here.len() as u32);
        }
        here.push(id);
    }
    graph.held_args.retain(|a| (a.node as usize) < graph.nodes.len());
    graph.held_args.sort_unstable();
    graph.held_args.dedup();
    inputs.sort();
    let parsed = Parsed { graph, outputs, inputs, position, bodies, requires, ran };
    if crate::verify_ir::enabled() {
        crate::verify_ir::hold("parsing", crate::verify_ir::parsed(&parsed));
    }
    parsed
}

impl FGraph {
    /// How many buffers of bytes of any length it opens.
    pub fn opens(&self) -> usize {
        self.nodes.iter().filter(|node| matches!(node, FNode::Effect(Effect::Open(_), ..))).count()
    }

    /// The text form `parse` reads.
    pub fn to_text(&self, outputs: &[u32]) -> String {
        let mut text = String::new();
        if self.modulus != P {
            text += &format!("P {:x}\n", self.modulus);
        }
        for node in &self.nodes {
            text += &match *node {
                FNode::Input(i) => format!("I {i}\n"),
                FNode::Const(c) => format!("C {c:x}\n"),
                FNode::Add(a, b) => format!("A {a} {b}\n"),
                FNode::Mul(a, b) => format!("M {a} {b}\n"),
                FNode::Ite(c, x, y) => format!("T {c} {x} {y}\n"),
                FNode::Var(j) => format!("V {j}\n"),
                FNode::Neg(a) => format!("G {a}\n"),
                FNode::Word(offset) => format!("W {offset}\n"),
                FNode::Num(c) => format!("U {c:x}\n"),
                FNode::OfWord(a) => format!("F {a}\n"),
                FNode::Shr(k, a) => format!("R {k} {a}\n"),
                FNode::Eq(a, b) => format!("E {a} {b}\n"),
                FNode::Lt(a, b) => format!("S {a} {b}\n"),
                FNode::IsZero(a) => format!("Z {a}\n"),
                FNode::And(a, b) => format!("D {a} {b}\n"),
                FNode::WAdd(a, b) => format!("wadd {a} {b}\n"),
                FNode::WSub(a, b) => format!("wsub {a} {b}\n"),
                FNode::WMul(a, b) => format!("wmul {a} {b}\n"),
                FNode::WDiv(a, b) => format!("wdiv {a} {b}\n"),
                FNode::WMod(a, b) => format!("wmod {a} {b}\n"),
                FNode::Or(a, b) => format!("or {a} {b}\n"),
                FNode::Xor(a, b) => format!("xor {a} {b}\n"),
                FNode::Clz(a) => format!("clz {a}\n"),
                FNode::Not(a) => format!("not {a}\n"),
                FNode::WShl(k, a) => format!("shl {k} {a}\n"),
                FNode::WAddMod(a, b, n) => format!("waddmod {a} {b} {n}\n"),
                FNode::WMulMod(a, b, n) => format!("wmulmod {a} {b} {n}\n"),
                FNode::ShlBy(s, a) => format!("shlby {s} {a}\n"),
                FNode::ShrBy(s, a) => format!("shrby {s} {a}\n"),
                FNode::Sar(s, a) => format!("sar {s} {a}\n"),
                FNode::SDiv(a, b) => format!("sdiv {a} {b}\n"),
                FNode::SMod(a, b) => format!("smod {a} {b}\n"),
                FNode::SLt(a, b) => format!("slt {a} {b}\n"),
                FNode::WExp(a, b) => format!("wexp {a} {b}\n"),
                FNode::Pick(t, mask, j) => {
                    let entries: Vec<String> = self.tables[t as usize].iter().map(|entry| format!("{entry:x}")).collect();
                    format!("K {mask} {j} {}\n", entries.join(" "))
                }
                FNode::Loop(l, j) | FNode::WLoop(l, j) | FNode::ALoop(l, j) if matches!(node, FNode::ALoop(..)) || !self.loops[l as usize].ainit.is_empty() => {
                    let spec = &self.loops[l as usize];
                    let list = |nodes: &[u32]| nodes.iter().map(|i| i.to_string()).collect::<Vec<_>>().join(" ");
                    let kind = match node {
                        FNode::ALoop(..) => "a",
                        FNode::WLoop(..) => "w",
                        _ => "r",
                    };
                    match spec.count {
                        Some(count) => format!("XL {} {count} {kind} {j} {} | {}\n", spec.body, list(&spec.init), list(&spec.ainit)),
                        None => format!("xcall {} {kind} {j} {} | {}\n", spec.body, list(&spec.init), list(&spec.ainit)),
                    }
                }
                FNode::ALoop(..) => unreachable!("an array of a loop is written above"),
                FNode::AVar(j) => format!("AV {j}\n"),
                FNode::ANew(n, v) => format!("anew {n} {v}\n"),
                FNode::ASet(a, i, v) => format!("aset {a} {i} {v}\n"),
                FNode::AIte(c, x, y) => format!("aite {c} {x} {y}\n"),
                FNode::ALit(t) => {
                    let words = self.tables[t as usize].iter().map(|x| format!(" {x:x}")).collect::<String>();
                    format!("alit{words}\n")
                }
                FNode::Rom(t, i, test) => format!("rom {t} {i} {}\n", test as u8),
                FNode::AGet(a, i) => format!("aget {a} {i}\n"),
                FNode::ALen(a) => format!("alen {a}\n"),
                FNode::ACopy(a, off) => format!("acopy {a} {off}\n"),
                FNode::PackLow(a,b,c,w) => format!("packlow {a} {b} {c} {w}\n"),
                FNode::Reserve(b, n) => format!("reserve {b} {n}\n"),
                FNode::Fill(b, n, v) => format!("fill {b} {n} {v}\n"),
                FNode::Forward(a, id) => format!("forward {a} {id}\n"),
                FNode::After(a, b) => format!("after {a} {b}\n"),
                FNode::JoinLen(c, x, y, _) => format!("joinlen {c} {x} {y}\n"),
                FNode::JoinCopy(c, x, y, n, d) => format!("joincopy {c} {x} {y} {n} {d}\n"),
                FNode::MemCopy(off, len, base) => format!("memcopy {off} {len} {base}\n"),
                FNode::CdCopy(off, len, base) => format!("cdcopy {off} {len} {base}\n"),
                FNode::Pre(a, ok, data, xs, b) => {
                    let op = b.map_or("pre".to_string(), |(base, clear)| format!("static {base} {}", clear as u8));
                    let args = xs.words().iter().map(|x| format!(" {x}")).collect::<String>();
                    format!("{op} {a} {} {}{args}\n", ok, data as u8)
                }
                FNode::HashData(o, n, p) => format!("hdata {o} {n}{}\n", p.map_or(String::new(), |x| format!(" {x}"))),
                FNode::Slice(b, o, n, p) => format!("slice {b} {o} {n}{}\n", p.map_or(String::new(), |x| format!(" {x}"))),
                FNode::HashArr(a, start, count, width) => format!("harr {a} {start} {count} {width}\n"),
                FNode::MLoad(a) => format!("mload {a}\n"),
                FNode::MStore(a, v, base) => format!("mstore {a} {v} {base}\n"),
                FNode::Base(None) => "base\n".to_string(),
                FNode::Base(Some(end)) => format!("base {end}\n"),
                FNode::HashPrefix(a, l, n) => format!("hashprefix {a} {l} {n}\n"),
                FNode::HashWindow(a, s, n, l) => format!("hashwindow {a} {s} {n}{}\n", l.map_or(String::new(), |x| format!(" {x}"))),
                FNode::HashMem(a, len) => format!("hashmem {a} {len}\n"),
                FNode::Loop(l, j) | FNode::WLoop(l, j) => {
                    let spec = &self.loops[l as usize];
                    let init: Vec<String> = spec.init.iter().map(|i| i.to_string()).collect();
                    let word = matches!(node, FNode::WLoop(..));
                    match spec.count {
                        Some(count) => format!("{} {} {count} {j} {}\n", if word { "WL" } else { "L" }, spec.body, init.join(" ")),
                        None => format!("{} {} {j} {}\n", if word { "wcall" } else { "call" }, spec.body, init.join(" ")),
                    }
                }
                FNode::WVar(j) => format!("WV {j}\n"),
                FNode::Read(a) => format!("read {a}\n"),
                FNode::Effect(op, xs, prev) => format!("effect {} {} {}\n", op.line(&self.tables),
                    prev.map_or("-".into(), |i| i.to_string()),
                    xs.words().iter().map(u32::to_string).collect::<Vec<_>>().join(" ")),
                FNode::Size => "size\n".to_string(),
                FNode::Hash(count, words) => {
                    let words: Vec<String> = hashed(count, &words).iter().map(|word| word.to_string()).collect();
                    format!("keccak {}\n", words.join(" "))
                }
                FNode::HashOf(parts) => {
                    let parts: Vec<String> = parts.words().iter().zip(parts.cuts()).map(|(word, cut)| format!("{}:{}:{}", word, cut.0, cut.1)).collect();
                    format!("hash {}\n", parts.join(" "))
                }
                FNode::Byte(i, a) => format!("byte {i} {a}\n"),
                FNode::Value => "value\n".to_string(),
            };
        }
        let outs: Vec<String> = outputs.iter().map(|o| o.to_string()).collect();
        text + "O " + &outs.join(" ") + "\n"
    }
}

thread_local! {
    static RECORDER: RefCell<FGraph> = RefCell::new(FGraph::default());
}

/// Recording value: writes down each operation instead of computing it.
#[derive(Clone, Copy)]
pub struct Sym(pub u32);

impl Add for Sym {
    type Output = Sym;
    fn add(self, rhs: Sym) -> Sym {
        RECORDER.with(|g| Sym(g.borrow_mut().add(self.0, rhs.0)))
    }
}

impl Mul for Sym {
    type Output = Sym;
    fn mul(self, rhs: Sym) -> Sym {
        RECORDER.with(|g| Sym(g.borrow_mut().mul(self.0, rhs.0)))
    }
}

impl Scalar for Sym {
    fn constant(value: U256) -> Sym {
        RECORDER.with(|g| Sym(g.borrow_mut().constant(value)))
    }
}

/// Run `kernel` once on symbolic inputs, word `i` of a call with no selector
/// being input `i`, and return what it did.
pub fn record(inputs: usize, kernel: impl FnOnce(&[Sym]) -> Vec<Sym>) -> (FGraph, Vec<u32>) {
    RECORDER.with(|g| *g.borrow_mut() = FGraph::default());
    let syms: Vec<Sym> = (0..inputs as u32)
        .map(|i| RECORDER.with(|g| Sym(g.borrow_mut().input(32 * i))))
        .collect();
    let outputs = kernel(&syms).iter().map(|s| s.0).collect();
    (RECORDER.with(|g| g.take()), outputs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn precompile_preserves_the_exact_prefix() {
        let probe = Effect::Probe(2, 45);
        assert_eq!(Effect::parse(&probe.line(&[]), 2), probe);
    }

    #[test]
    #[should_panic(expected = "invalid precompile prefix")]
    fn precompile_rejects_missing_input_words() {
        Effect::parse("Probe(2,45)", 1);
    }

    #[test]
    fn worker_parts_are_interned_in_caller_order() {
        // Arrange
        let source = Parts::new(&[4], &[(2, 8)]);
        let before = Parts::since(0);
        let worker = |word| std::thread::scope(|scope| {
            scope.spawn(|| {
                Parts::intern(&before);
                assert_eq!(source.words(), [4]);
                source.of(&[word]);
                source.of(&[7]);
                Parts::since(before.len())
            }).join().unwrap()
        });

        // Act
        let second = worker(6);
        let first = worker(5);
        Parts::intern(&first);
        Parts::intern(&second);

        // Assert
        assert_eq!(Parts::since(before.len()), [5, 7, 6].map(|v| (vec![v], vec![(2, 8)])));
    }

    /// The analysis that finds which arrays need memory of their own and the
    /// pass that lays them out have to agree on what a copy is.
    #[test]
    fn a_choice_is_a_copy_only_of_what_it_was_asked_of() {
        let start = "U 3\nU 0\nanew 0 1\nanew 0 1\naset 2 1 0\nU 1\n";
        let copies = |text: &str| {
            let g = parse(&format!("{start}{text}O 1\n")).graph;
            (0..g.nodes.len()).filter(|&id| g.snapshot(id).is_some()).count()
        };
        for (text, count) in [
            ("alen 4\nanew 6 1\naite 5 4 7\n", 1),
            // As long as another array, the other way round, or under a test.
            ("alen 2\nanew 6 1\naite 5 4 7\n", 0),
            ("alen 4\nanew 6 1\naite 5 7 4\n", 0),
            ("alen 4\nanew 6 1\naite 6 4 7\n", 0),
            ("aite 5 4 2\n", 0),
        ] {
            assert_eq!(copies(text), count, "{text}");
        }
        let mut g = parse(&format!("{start}alen 4\nO 6\n")).graph;
        let id = g.take_snapshot(4);
        let copy = g.snapshot(id as usize).unwrap();
        assert_eq!((copy.source, copy.length), (4, 7), "its length is a node of its own");
        assert!(matches!(g.nodes[copy.place as usize], FNode::ANew(7, _)));
    }

    /// The copy a graph text is lowered from, and its outputs there.
    fn copy(text: &str) -> (Vec<FNode>, Vec<u32>) {
        let parsed = parse(text);
        let (shared, to) = parsed.graph.shared();
        let roots: Vec<u32> = parsed.outputs.iter().map(|&o| to[o as usize]).collect();
        let (ordered, moved) = shared.ordered(&roots, &[]);
        (ordered.nodes, roots.iter().map(|&r| moved[r as usize]).collect())
    }

    #[test]
    fn precompile_addresses_and_input_shapes() {
        for addr in (1..=17).chain([256]) {
            let text = format!("W 4\nW 36\npre {addr} 1 1 0 1\npre {addr} 0 0 0 1\nO 2 3\n");
            let parsed = parse(&text);
            assert_eq!(parsed.graph.to_text(&parsed.outputs), text);
        }
        for bad in ["0 1 0", "18 1 0", "257 0 0", "5 2 0", "13 10 1 0 0", "2 0 1 0", "1 1 2"] {
            let text = format!("W 4\npre {bad}\nO 1\n");
            assert!(std::panic::catch_unwind(|| parse(&text)).is_err());
        }
    }

    #[test]
    fn a_buffer_says_where_its_words_are() {
        // Arrange: a selector and two words end at 96. As many operands as
        // are named, and a base with room for the words.
        let text = |op: &str| format!("W 4\neffect Open(96) -\neffect {op}\neffect Return 2\nO 3\n");
        let bad = ["HashBytes(96,2,1) 1 0 0 0", "HashBytes(96,2,1) 1 0 0 0 0 0", "HashBytes(64,2,1) 1 0 0 0 0",
            "HashBytes(96,2,2) 1 0 0 0 0", "HashBytes(96,2) 1 0 0 0", "KeepBytes(96,2,1) 1 0 0 0 0", "Open(33) 1"];

        // Act
        let parsed = parse(&text("HashBytes(96,2,1) 1 0 0 0 0"));

        // Assert
        let span = parsed.graph.nodes.iter().find_map(|n| match n { FNode::Effect(Effect::Built(Taker::Hash, span), ..) => Some(*span), _ => None }).unwrap();
        assert_eq!((span.stored(), span.start(), span.first()), (3, 0, 28));
        for op in bad {
            assert!(std::panic::catch_unwind(|| parse(&text(op))).is_err(), "{op}");
        }
    }

    #[test]
    fn a_table_is_kept_once_and_its_lines_have_the_entries() {
        // Arrange: two reads of one table and one of another, whose last entry
        // is the largest word.
        let read = "effect Data(7,0,9)";
        let most = format!("effect Data(1,{})", U256::MAX);
        let text = format!("W 4\n{read} - 0\n{read} 1 1\n{most} 2 0\neffect Return 3 3\nO 4\n");
        let bad = ["Data() - 0", "Data(1,x) - 0", "Data(1,2) - 0 0", "Data(1,2) -"];

        // Act
        let graph = parse(&text).graph;

        // Assert
        assert_eq!(*graph.tables, [vec![U256::from(7), U256::ZERO, U256::from(9)], vec![U256::ONE, U256::MAX]]);
        let lines: Vec<_> = graph.nodes.iter().filter_map(|n| match n { FNode::Effect(op, ..) => Some(op.line(&graph.tables)), _ => None }).collect();
        assert_eq!(lines[..3], [&read[7..], &read[7..], &most[7..]]);
        for op in bad {
            assert!(std::panic::catch_unwind(|| parse(&format!("W 4\neffect {op}\nO 1\n"))).is_err(), "{op}");
        }
    }

    #[test]
    fn bytes_past_a_buffer_have_a_place_and_a_length() {
        // Arrange
        let text = |op: &str| format!("W 4\neffect Open(96) -\neffect {op}\neffect Return 2\nO 3\n");

        // Act and Assert
        for op in ["HashOver 1 0 0", "LogOver 1 0 0", "LogOver 1 0 0 0 0 0 0", "CallOver 1 0 0 0 0 0", "StaticOver 1 0 0 0 0"] {
            let parsed = parse(&text(op));
            assert!(parsed.graph.nodes.iter().any(|n| matches!(n, FNode::Effect(Effect::Over(_), ..))), "{op}");
        }
        for op in ["HashOver 1 0", "HashOver 1 0 0 0", "LogOver 1 0 0 0 0 0 0 0", "CallOver 1 0 0 0 0", "KeepOver 1 0 0"] {
            assert!(std::panic::catch_unwind(|| parse(&text(op))).is_err(), "{op}");
        }
    }

    #[test]
    fn numbers_added_one_after_another_are_added_at_once() {
        // Arrange: p + 32 + 32 and 32 + (p + 32) - 96, p a calldata word.
        let text = "W 4\nU 20\nwadd 0 1\nU 20\nwadd 2 3\nU 60\nwadd 1 2\nwsub 6 5\nO 4 7\n";
        let parsed = parse(text);

        // Act
        let (copy, to) = parsed.graph.at_once(true);

        // Assert: p + 64, and p - 32 where the source comes to p + 64 - 96.
        let (word, at) = (|c: u64| FNode::Num(U256::from(c)), |s: u32| copy.nodes[to[s as usize] as usize]);
        let p = to[0];
        assert_eq!(at(2), FNode::WAdd(p, to[1]));
        let FNode::WAdd(start, total) = at(4) else { panic!("no sum") };
        assert_eq!((start, copy.nodes[total as usize]), (p, word(64)));
        let FNode::WSub(start, back) = at(7) else { panic!("no difference") };
        assert_eq!((start, copy.nodes[back as usize]), (p, word(32)));
    }

    #[test]
    fn a_copy_as_written_with_sums_at_once_keeps_every_other_node() {
        // Arrange: p + 32 + 32, the 32 written twice.
        let text = "W 4\nU 20\nwadd 0 1\nU 20\nwadd 2 3\nO 4\n";
        let parsed = parse(text);

        // Act
        let (copy, to) = parsed.graph.at_once(false);

        // Assert: the source's five nodes in their order, and the 64 before its sum.
        let word = |c: u64| FNode::Num(U256::from(c));
        assert_eq!(copy.nodes, vec![FNode::Word(4), word(32), FNode::WAdd(0, 1), word(32), word(64), FNode::WAdd(0, 4)]);
        assert_eq!(to, vec![0, 1, 2, 3, 5]);
    }

    #[test]
    fn two_new_arrays_of_one_length_are_two() {
        // Arrange: two arrays of the call's length, and the length of each.
        let text = "W 36\nU 0\nanew 0 1\nanew 0 1\nalen 2\nalen 3\nO 4 5\n";

        // Act
        let (nodes, _) = copy(text);

        // Assert
        let news = nodes.iter().filter(|node| matches!(node, FNode::ANew(..))).count();
        assert_eq!(news, 2);
    }

    #[test]
    fn where_a_shared_constant_is_first_written_does_not_matter() {
        // Arrange: (x + 7) * 5 + (x * 5), the 5 written before all or at each use.
        let before = "C 5\nI 4\nC 7\nA 1 2\nM 3 0\nM 1 0\nA 4 5\nO 6\n";
        let at_use = "I 4\nC 7\nA 0 1\nC 5\nM 2 3\nI 4\nC 5\nM 5 6\nA 4 7\nO 8\n";

        // Act
        let (first, second) = (copy(before), copy(at_use));

        // Assert
        assert_eq!(first, second);
    }

    #[test]
    fn a_name_has_no_part_in_what_is_computed_where_it_is_needed() {
        // Arrange: both sides of a fork store x * x and return x * x + 5. In
        // the first the source names the product and the sum before the fork.
        let named = "W 4\nwmul 0 0\nU 5\nwadd 1 2\nU 1\nZ 0\neffect SStore - 4 1\neffect Return 6 3\neffect SStore - 0 1\neffect Return 8 3\neffect Select - 5 7 9\nO\n";
        let written = "W 4\nZ 0\nU 1\nwmul 0 0\neffect SStore - 2 3\nU 5\nwadd 3 5\neffect Return 4 6\n\
            wmul 0 0\neffect SStore - 0 8\nU 5\nwadd 8 10\neffect Return 9 11\neffect Select - 1 7 12\nO\n";

        // Act
        let (first, to, same) = parse(named).graph.first_use(true).unwrap();
        let second = parse(written).graph;

        // Assert: the second graph, with the product once on each side.
        assert_eq!(first.nodes, second.nodes);
        assert!(second.first_use(true).is_none());
        let products: Vec<u32> = (0..first.nodes.len() as u32).filter(|&id| matches!(first.nodes[id as usize], FNode::WMul(..))).collect();
        assert_eq!(products.len(), 2);
        assert_eq!((to[1], same[products[1] as usize]), (products[0], products[0]));
    }

    #[test]
    fn a_hash_of_many_words_stays_where_every_way_reads_it() {
        // Arrange: a hash of three words before a write and a fork, and a
        // product that has a name there too. Of the sides one reads the hash
        // or both do, and a third way reverts.
        let text = |other: &str| format!("W 4\nW 36\nhash 0:0:32 1:0:32 0:0:32\nwmul 0 1\nZ 0\neffect SStore - 1 1\neffect SStore 5 0 0\n\
            effect Return 6 2 3\neffect {other}\neffect Select 6 4 7 8\nO\n");
        let place = |other: &str| {
            let (copy, to, _) = parse(&text(other)).graph.first_use(true).unwrap();
            assert_eq!(copy.nodes.iter().filter(|n| matches!(n, FNode::HashOf(_))).count(), 1, "{other}");
            (to[2] < to[5], to[3] < to[5])
        };

        // Act, Assert
        assert_eq!(place("Return 6 2"), (true, false));
        assert_eq!(place("Revert 6 0"), (true, false));
        assert_eq!(place("Return 6 1"), (false, false));
    }

    #[test]
    fn what_a_way_has_before_a_fork_is_not_computed_again() {
        // Arrange: x * x is stored before the fork and returned on one side.
        // The other returns x + x twice, which has a name before the fork.
        let text = "W 4\nwmul 0 0\neffect SStore - 0 1\nwadd 0 0\nZ 0\neffect Return 2 1\neffect Return 2 3 3\neffect Select 2 4 5 6\nO\n";

        // Act
        let (copy, _, same) = parse(text).graph.first_use(true).unwrap();

        // Assert
        assert_eq!(copy.nodes.iter().filter(|node| matches!(node, FNode::WMul(..))).count(), 1);
        assert!((0..same.len() as u32).eq(same));
    }

    /// Which of the first words of a frame, a count, x * x, a sum and x * 3, stand
    /// before the head of its loop by first use. A turn stores by the last two.
    /// `leaves` is what it may do first, and `ends` ends the code after the loop.
    fn ahead(sum: &str, leaves: &str, ends: &str) -> [bool; 4] {
        let last = 16 + ends.lines().count();
        let text = format!("W 4\nU 3\nwdiv 0 1\nwmul 0 0\nwadd {sum}\nwmul 0 1\nU 0\neffect Carry - 6\nU 1\nwadd 7 8\neffect Head 7 7\nS 7 2\n\
            effect {leaves}\neffect SStore 10 4 5\neffect Carry 13 9\neffect Next 14 14\neffect Select 10 11 12 15\n{ends}\neffect Select 10 11 16 {last}\nO\n");
        let (copy, to, _) = parse(&text).graph.first_use(true).unwrap();
        let head = copy.nodes.iter().position(|node| matches!(node, FNode::Effect(Effect::Head, ..))).unwrap() as u32;
        [2, 3, 4, 5].map(|id| to[id] < head)
    }

    #[test]
    fn steady_analysis_reuses_the_exit_of_each_consecutive_loop() {
        // Each turn and the common exit use the same product. Walking
        // the entire remaining chain per head would quadruple the work.
        let visits = |count| {
            let mut text = String::from("W 0\nwmul 0 0\nU 0\nU 1\n");
            let mut prev = "-".to_owned();
            let mut forks = Vec::new();
            let mut next = 4;
            for _ in 0..count {
                let (i, inc, head, test, put, carry, back) = (next, next+1, next+2, next+3, next+4, next+5, next+6);
                text += &format!("effect Carry {prev} 2\nwadd {i} 3\neffect Head {i} {i}\nS {i} 0\n\
                    effect SStore {head} {i} 1\neffect Carry {put} {inc}\neffect Next {carry} {carry}\n");
                forks.push((head, test, back));
                prev = head.to_string();
                next += 7;
            }
            text += &format!("effect Return {prev} 1\n");
            for (head, test, back) in forks.into_iter().rev() {
                text += &format!("effect Select {head} {test} {back} {next}\n");
                next += 1;
            }
            let g = parse(&(text + &format!("O {next}\n"))).graph;
            let analysis = Steady::of(&g, next).unwrap();
            assert_eq!(analysis.turns.len(), count);
            assert!(analysis.turns.values().all(|v| v.len() == 1 && v[0].id == 1 && v[0].always));
            analysis.visits
        };
        assert!(visits(128) <= 2 * visits(64));
    }

    #[test]
    fn what_no_turn_changes_is_computed_before_the_loop_if_a_call_computes_it_anyway() {
        // Arrange, Act, Assert: the sum is x * x + 3. What only a turn reads stays.
        let ahead = |leaves, ends| ahead("3 1", leaves, ends);
        assert_eq!(ahead("Revert 10 0", "effect Return 10 0"), [true, false, false, false]);
        assert_eq!(ahead("Revert 10 0", "effect Return 10 3"), [true, true, false, false]);
        assert_eq!(ahead("Revert 10 0", "effect Return 10 4"), [true, true, true, false]);
        // The source writes the product again behind the loop.
        assert_eq!(ahead("Revert 10 0", "wmul 0 0\neffect Return 10 17"), [true, true, false, false]);
        // A turn that returns by itself does not come to what follows, and what
        // follows may revert.
        assert_eq!(ahead("Return 10 0", "effect Return 10 4"), [true, false, false, false]);
        assert_eq!(ahead("Return 10 3", "effect Return 10 4"), [true, true, false, false]);
        assert_eq!(ahead("Return 10 4", "effect Revert 10 0"), [true, true, true, false]);
    }

    #[test]
    fn only_a_guaranteed_turn_can_lift_a_guard_operand() {
        let ahead = |bound: &str, initial: &str| {
            let text = format!("W 4\n{bound}\nwdiv 0 1\nU {initial}\neffect Carry - 3\nU 1\nwadd 4 5\neffect Head 4 4\nS 4 1\n\
                effect Panic(18) 7 2\neffect Carry 9 6\neffect Quit 10 10\neffect Return 7 0\neffect Select 7 8 11 12\nO\n");
            let (copy, to, _) = parse(&text).graph.first_use(true).unwrap();
            to[2] < to[7] && matches!(copy.nodes[to[2] as usize], FNode::WDiv(..))
        };
        assert!(ahead("U 3", "0"));
        assert!(!ahead("U 0", "0"));
        assert!(!ahead("W 36", "0"));
        assert!(!ahead("U 3", "3"));
    }

    #[test]
    fn a_packed_hash_before_a_fixed_loop_is_not_sunk_into_its_turns() {
        let text = "W 4\nW 36\nhash 0:0:32 1:24:8\nU 10\nU 0\neffect Carry - 4\nU 1\nwadd 5 6\neffect Head 5 5\nS 5 3\n\
            effect SStore 8 5 2\neffect Carry 10 7\neffect Next 11 11\neffect Return 8 0\neffect Select 8 9 12 13\nO\n";
        let g = parse(text).graph;
        // The only move in the alternative schedule is sinking this hash.
        let (_, to, _) = g.first_use(false).unwrap();
        assert!(to[2] > to[8]);
        assert!(g.first_use(true).is_none());
    }

    #[test]
    fn one_cheap_operation_on_words_at_hand_stays_in_the_loop() {
        // Arrange, Act, Assert: x + 3 and x * x + 3, both read by the turn and behind it.
        assert_eq!(ahead("0 1", "Revert 10 0", "effect Return 10 4"), [true, false, false, false]);
        assert_eq!(ahead("3 1", "Revert 10 0", "effect Return 10 4"), [true, true, true, false]);
    }

    #[test]
    fn a_side_of_a_join_that_returns_is_a_way_whatever_ends_the_code_behind_it() {
        // Arrange: a turn may do `leaves` on one side of a join. The other goes on
        // to a store by x * x and to the next turn. `ends` follows the loop.
        let ahead = |leaves: &str, ends: &str| {
            let last = 15 + ends.lines().count();
            let text = format!("W 4\nU 3\nwmul 0 0\nwmul 0 1\nU 0\neffect Carry - 4\nU 1\nwadd 5 6\neffect Head 5 5\nS 5 0\n\
                effect {leaves}\neffect Pass 8\neffect Join 8 0 10 11\neffect SStore 12 2 3\neffect Carry 13 7\neffect Next 14 14\n\
                {ends}\neffect Select 8 9 15 {last}\nO\n");
            let (copy, to, _) = parse(&text).graph.first_use(true).unwrap();
            to[2] < copy.nodes.iter().position(|node| matches!(node, FNode::Effect(Effect::Head, ..))).unwrap() as u32
        };
        let joined = |word: u32| format!("effect Return 8 {word}\neffect Pass 8\neffect Join 8 0 16 17\neffect Revert 18 0");

        // Assert: before the end of a turn.
        assert!(!ahead("Return 8 0", "effect Return 8 2"));
        assert!(ahead("Return 8 2", "effect Return 8 2"));
        assert!(ahead("Revert 8 0", "effect Return 8 2"));
        // Before a revert.
        assert!(!ahead("Return 8 2", &joined(0)));
        assert!(ahead("Return 8 2", &joined(2)));
    }

    #[test]
    fn what_a_turn_changes_stays_in_the_loop() {
        // Arrange: the count is the index and x, and what follows returns the
        // product of the index and x, which the turn stores as well.
        let text = "W 4\nwmul 0 0\nU 0\neffect Carry - 2\nU 1\nwadd 3 4\neffect Head 3 3\nwadd 3 0\nS 3 7\nwmul 3 0\n\
            effect SStore 6 9 1\neffect Carry 10 5\neffect Next 11 11\neffect Return 6 9\neffect Select 6 8 12 13\nO\n";

        // Act
        let (copy, to, _) = parse(text).graph.first_use(true).unwrap();

        // Assert
        let head = copy.nodes.iter().position(|node| matches!(node, FNode::Effect(Effect::Head, ..))).unwrap() as u32;
        assert!(to[7] > head && to[9] > head && to[1] > head, "{:?}", copy.nodes);
    }

    #[test]
    fn what_is_made_of_an_answer_stays_beside_it_if_read_once() {
        // Arrange: the time, its double and its square. One side of the fork
        // reads, after a write, the double once and the square, which has a
        // name, twice.
        let text = "W 4\neffect Timestamp -\nwadd 1 1\nwmul 1 1\nZ 0\neffect SStore 1 0 0\neffect Return 5 2 3 3\neffect Return 1 0\neffect Select 1 4 6 7\nO\n";

        // Act
        let (copy, to, _) = parse(text).graph.first_use(true).unwrap();

        // Assert
        assert!(to[2] < to[4] && to[3] > to[4], "{:?}", copy.nodes);
    }

    #[test]
    fn only_a_frame_with_one_end_and_a_word_to_move_is_put_by_first_use() {
        // Arrange: no effect, a word that the last effect does not lead to
        // beside one to move, and words that all stand where they are read.
        let apart = [
            "W 4\nwmul 0 0\nO 1\n",
            "W 4\neffect SStore - 0 0\nwadd 0 0\nZ 0\neffect Return - 2 2\neffect Return - 0\neffect Select - 3 4 5\nO\n",
            "W 4\nZ 0\nwadd 0 0\neffect Return - 2\nwadd 0 0\neffect Return - 4\neffect Select - 1 3 5\nO\n",
        ];

        for text in apart {
            // Act, Assert
            assert!(parse(text).graph.first_use(true).is_none(), "{text}");
        }
    }

    #[test]
    fn a_shift_after_an_effect_is_not_one_for_both_sides() {
        // Arrange: both sides of a fork shift one word. The first reads
        // storage, and then `shifted` says where the shift stands.
        let sides = |before: &str, after: &str, word: u32| format!("W 0\nW 32\nU 1\nU 80\n{before}effect SLoad - 2\n{after}\
            effect SStore {} 2 {word}\neffect Return 6 {}\nshrby 3 1\neffect SStore - 2 8\neffect Return 9\neffect Select - 0 7 10\nO 11\n",
            if before.is_empty() { 4 } else { 5 }, if before.is_empty() { 4 } else { 5 });
        let shifts = |text: &str| parse(text).graph.shared().0.nodes.iter().filter(|node| matches!(node, FNode::ShrBy(..))).count();

        // Assert: one shift if it has a place before the answer, else two.
        assert_eq!(shifts(&sides("shrby 3 1\n", "", 4)), 1);
        assert_eq!(shifts(&sides("", "shrby 3 1\n", 5)), 2);
    }

    #[test]
    fn a_shift_of_the_second_side_is_not_one_with_what_follows_a_join() {
        // Arrange: the first side stores a word. The second shifts one before
        // its own first effect, and so does what follows both.
        let sides = |before: &str, at: [u32; 8]| {
            let [first, a, shift, b, join, joined, after, last] = at;
            format!("W 0\nW 32\nU 1\nU 80\n{before}effect SStore - 2 1\neffect Pass {first} 1\n{}effect SStore - 2 {shift}\neffect Pass {b} 1\n\
                effect Join - 0 {a} {join}\neffect Joined {joined}\nshrby 3 1\neffect Return {after} {last}\nO {}\n",
                if before.is_empty() { "shrby 3 1\n" } else { "" }, last + 1)
        };
        let shifts = |text: &str| parse(text).graph.shared().0.nodes.iter().filter(|node| matches!(node, FNode::ShrBy(..))).count();

        // Assert: the store of the first side is before the shift, so there are
        // two. A shift before both sides is the only one.
        assert_eq!(shifts(&sides("", [4, 5, 6, 7, 8, 9, 10, 11])), 2);
        assert_eq!(shifts(&sides("shrby 3 1\n", [5, 6, 4, 7, 8, 9, 10, 11])), 1);
    }

    #[test]
    fn a_side_that_begins_with_a_fork_begins_with_its_first_effect() {
        // Arrange: the first side of a fork is a fork, whose first side reads
        // storage and shifts a word after it. So does the other side.
        let text = "W 0\nW 32\nU 1\nU 80\neffect SLoad - 2\nshrby 3 1\neffect Return 4 5\neffect Return - 0\neffect Select - 1 6 7\n\
            shrby 3 1\neffect Return - 9\neffect Select - 0 8 10\nO 11\n";
        let graph = parse(text).graph;

        // Act
        let shared = graph.shared().0;

        // Assert
        assert_eq!(graph.first_effect(8, None), 4);
        assert_eq!(shared.nodes.iter().filter(|node| matches!(node, FNode::ShrBy(..))).count(), 2);
    }

    #[test]
    fn a_word_that_both_sides_read_stands_before_their_effects() {
        // Arrange: x * x stands after the answer of one side, and the other
        // reads it too. In the second graph it stands before.
        let after = "W 0\nW 32\nU 1\neffect SLoad - 2\nwmul 1 1\neffect Return 3 4 3\neffect Return - 4\neffect Select - 0 5 6\nO 7\n";
        let before = "W 0\nW 32\nU 1\nwmul 1 1\neffect SLoad - 2\neffect Return 4 3 4\neffect Return - 3\neffect Select - 0 5 6\nO 7\n";
        // A word that one side alone reads stays after its answer.
        let own = "W 0\nW 32\nU 1\neffect SLoad - 2\nwmul 1 1\neffect Return 3 4 3\neffect Return - 1\neffect Select - 0 5 6\nO 7\n";

        // Act
        let (placed, went) = parse(after).graph.before_forks().expect("a word to move");

        // Assert
        assert_eq!(placed.nodes, parse(before).graph.nodes);
        assert_eq!(went, [0, 1, 2, 4, 3, 5, 6, 7]);
        assert!(parse(before).graph.before_forks().is_none());
        assert!(parse(own).graph.before_forks().is_none());
    }

    #[test]
    fn a_constant_read_once_stays_before_its_reader() {
        // Arrange: x * 5 + 7, each constant read once.
        let text = "I 4\nC 5\nC 7\nM 0 1\nA 3 2\nO 4\n";

        // Act
        let (nodes, outputs) = copy(text);

        // Assert
        let five = U256::from(5);
        let seven = U256::from(7);
        assert_eq!(nodes, vec![FNode::Input(4), FNode::Const(five), FNode::Mul(0, 1), FNode::Const(seven), FNode::Add(2, 3)]);
        assert_eq!(outputs, vec![4]);
    }

    #[test]
    fn a_graph_computes_modulo_the_number_it_names() {
        // Arrange: x + 0x60 modulo 0x61, and the same with no modulus named.
        let named = parse("P 61\nI 4\nC 60\nA 0 1\nO 2\n");
        let default = parse("I 4\nC 60\nA 0 1\nO 2\n");
        let mut calldata = vec![0u8; 36];
        calldata[35] = 2;

        // Act
        let (small, wide) = (named.graph.eval(&calldata), default.graph.eval(&calldata));
        let (shared, _) = named.graph.shared();

        // Assert
        assert_eq!(named.graph.modulus, U256::from(0x61));
        assert_eq!(small[2], U256::from(1));
        assert_eq!(default.graph.modulus, P);
        assert_eq!(wide[2], U256::from(0x62));
        assert_eq!(shared.modulus, U256::from(0x61));
    }

    #[test]
    fn a_constant_folds_modulo_the_graph_s_number() {
        // Arrange: 0x60 + 5 modulo 0x61, both constants.
        let parsed = parse("P 61\nC 60\nC 5\nA 0 1\nO 2\n");

        // Act
        let (shared, to) = parsed.graph.shared();

        // Assert
        assert_eq!(shared.nodes[to[2] as usize], FNode::Const(U256::from(4)));
    }

    #[test]
    fn a_body_s_requirements_and_stop_are_read_with_the_loop_asked_to_have_run() {
        // Arrange: a turn adds n to a sum and takes one from n, stops at
        // n = 0 and requires the sum not to wrap; the kernel asks the loop
        // to have run.
        let text = "B\nWV 0\nWV 1\nZ 1\nwadd 0 1\nS 3 0\nZ 4\nU 1\nT 2 6 5\nU 1\nwsub 1 8\nT 2 0 3\nT 2 1 9\nQ 7:01\nstop 2\nN 10 11\nW 4\nW 36\nU 20\nWL 0 2 0 0 1\nO 3\nQ ran:3\n";

        // Act
        let parsed = parse(text);

        // Assert: the requirement and the stop are the body's, not the kernel's.
        let body = &parsed.bodies[0];
        assert_eq!(body.requires, vec![(7, vec![1u8], vec![])]);
        assert_eq!(body.stop, Some(2));
        assert!(body.ends());
        assert!(parsed.requires.is_empty());
        assert_eq!(parsed.ran, vec![(0, 3, None)]);
    }

    #[test]
    fn a_loop_asked_under_a_node_stands_among_the_kernel_s_requirements() {
        // Arrange: the same turn, the loop asked to have run where the first
        // word is not zero, after a requirement of the kernel's own.
        let text = "B\nWV 0\nWV 1\nZ 1\nwadd 0 1\nT 2 0 3\nstop 2\nN 4 1\nW 4\nW 36\nU 20\nWL 0 2 0 0 1\nO 3\nQ 1:02 ranif:0:3\n";

        // Act
        let parsed = parse(text);

        // Assert
        assert_eq!(parsed.requires, vec![(1, vec![2u8], vec![])]);
        assert_eq!(parsed.ran, vec![(1, 3, Some(0))]);
        assert_eq!((parsed.bodies[0].stop, parsed.bodies[0].requires.len()), (Some(2), 0));
    }

    #[test]
    fn a_body_with_no_requirement_and_no_stop_ends_nowhere() {
        // Arrange: a turn that adds its two words.
        let text = "B\nWV 0\nWV 1\nwadd 0 1\nN 2 1\nW 4\nW 36\nU 20\nWL 0 2 0 0 1\nO 3\n";

        // Act
        let parsed = parse(text);

        // Assert
        assert!(!parsed.bodies[0].ends());
        assert!(parsed.ran.is_empty());
    }
}
