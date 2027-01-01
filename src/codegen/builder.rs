use super::{push_bytes, push_const, Fed, MemoryMap, Op, Options, IMM};
use super::structured::joins;
use crate::graph::Parts;
use crate::lower::{window, LOp, Lowered, MemDomain};
use ruint::aliases::U256;
use std::collections::{BTreeSet, HashMap, HashSet};

/// Turns lowered nodes into stack operations. Ids past the lowered nodes name
/// p, the loop's table pointer, and that pointer after its increment.
pub(super) struct Builder<'a> {
    pub(super) ordered: bool,
    pub(super) hot_heads: HashSet<usize>,
    pub(super) low: &'a Lowered,
    pub(super) uses: Vec<u32>,
    pub(super) p: u32,
    pub(super) ptr: u32,
    pub(super) ptr_next: u32,
    pub(super) loaded: Vec<bool>,
    /// Whether a wide constant read more than once may live on the stack.
    pub(super) pin: bool,
    /// First-iteration constants that change per iteration -> table column.
    pub(super) columns: HashMap<u32, usize>,
    fetched: HashSet<u32>,
    /// Memory offset of each table of a loop body. There `ptr` names the
    /// loop's counter.
    pub(super) table_base: Vec<usize>,
    /// Wide constants read more than once that are kept in memory, where the
    /// stack has no room for them all, each with its offset.
    pub(super) stored: HashMap<u32, usize>,
    /// Computed values kept in memory, each with its offset: stored once
    /// where it is computed, and loaded at each read.
    pub(super) spilled: HashMap<u32, usize>,
    /// The second node the checker takes at an instruction that takes two,
    /// by the first: both are named in the witness, one after the other.
    pub(super) pairs: HashMap<u32, Vec<u32>>,
    /// For a bit that a `HashAt` right after it is placed by: that hash. Its
    /// two fixed stores then come before the bit is computed, which may
    /// take a word they read for the last time.
    pub(super) ahead: HashMap<u32, u32>,
    /// What the bytes of memory that hashes of parts use are known to
    /// hold, by region: for each offset the value and which of its bytes.
    /// The arms of a branch begin with none of it, but in an ordered frame
    /// they know what was known before it, and a head what no turn changes.
    pub(super) held: HashMap<usize, Vec<Option<(u32, u8)>>>,
    /// The operations from the start of a buffer to what takes its bytes, each
    /// with the buffer.
    pub(super) open: HashMap<usize, Buffer>,
    /// The effect right before each buffer and the words between the two, with
    /// the buffer.
    pub(super) eve: HashMap<usize, Buffer>,
    /// `Options::under`.
    pub(super) free: bool,
    /// Each word that is in memory already where an operation would store it.
    pub(super) reused: Vec<(usize, usize)>,
    /// The words of memory below each buffer that hold something while it is
    /// open (`held`), by the operation that opens it.
    pub(super) under: HashMap<usize, BTreeSet<usize>>,
    /// The region of each operation, where the kernel branches.
    pub(crate) regions: Vec<usize>,
    /// Nothing is taken to be in memory already: where an operation may run
    /// more than once.
    pub(super) forgetful: bool,
    /// The branches whose sides meet (`joins`).
    pub(super) joins: HashSet<usize>,
    /// The loops of an ordered frame, by their heads.
    pub(crate) turns: HashMap<usize, Turns>,
    /// The modelled gas of each function, by its loop of `Lowered::loops`:
    /// what a call of it costs beyond getting there and back.
    pub(crate) fn_gas: HashMap<u32, u32>,
    /// The region it enters.
    pub(crate) region: Option<super::Callee>,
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
    /// what it reads is made (`stores_early`). For a hash fed by calls
    /// only the late stores may move, after the final call.
    pub(crate) stores: HashMap<usize, (usize, usize)>,
    pub(super) runs: Option<u64>,
    /// `Options::small`, for the same.
    pub(super) small: bool,
    /// See `Options::image`.
    pub(super) image: usize,
    pub(super) zero_offset: Option<u32>,
    /// See `Options::array_base`.
    pub(super) array_base: usize,
    pub(super) rom_scratch: usize,
    pub(super) external_rom: bool,
}

/// A loop of an ordered frame, for what memory holds at its head.
#[derive(Clone)]
pub(crate) struct Turns {
    /// The operations of its turns, and in their order those that run on
    /// every way from the last turn on.
    pub ops: Vec<usize>,
    pub after: Vec<usize>,
    /// No operation before this one reads what a turn binds.
    pub steady: u32,
}

/// Bytes of any length in memory from `base` on: the operation that opens
/// them, the one that takes them, and the first that writes some, none where only
/// the words of a `Built` are written.
#[derive(Clone, Copy)]
pub(super) struct Buffer {
    pub start: usize,
    pub base: usize,
    pub first: usize,
    pub end: usize,
    /// The bytes of the words in front of its own.
    pub lead: usize,
    /// How many words have room below those, from `Builder::keep_from` on.
    pub places: u16,
}

/// All operations between an `Open` and what takes its bytes after it. They are
/// in the order of their effects.
fn opened(low: &Lowered) -> HashMap<usize, Buffer> {
    use crate::graph::Effect::{Built, Finish, Next, Open, Over, Peek, Quit, ZeroWords};
    let mut open = HashMap::new();
    if !low.ops.iter().any(|op| matches!(op, LOp::Effect(Open(_), ..))) { return open; }

    // Follow effect edges, not textual adjacency: the continuation of a
    // loop follows its head, not its Next. An Over borrows a suffix and a
    // Built can take the current contents without closing the list. Neither
    // ends the lifetime of the words a later effect still needs.
    let mut active = vec![None; low.ops.len()];
    let mut buffers = Vec::new();
    for (id, op) in low.ops.iter().enumerate() {
        let LOp::Effect(effect, _, before) = *op else { continue };
        if let Open(base) = effect {
            active[id] = Some(buffers.len());
            let buffer = Buffer { start: id, base: base.into(), first: usize::MAX, end: id, lead: 0, places: 0 };
            buffers.push((buffer, false));
            continue;
        }
        let Some(index) = before.and_then(|prev| active[prev as usize]) else { continue };
        active[id] = Some(index);
        // A turn can be the first to read a table initialized by Put.
        // Keep that fact on the opening shared by the head, its back
        // edges and the continuation, even across nested turns.
        let (buffer, table) = &mut buffers[index];
        *table |= matches!(effect, ZeroWords | Peek);
        if let Built(_, span) = effect {
            buffer.lead = buffer.lead.max(32 * span.stored());
        }
        // A table may survive until a scalar exit, even past its last Peek.
        if matches!(effect, Built(..) | Over(_))
            || *table && (matches!(effect, Next(_) | Quit(_) | Finish) || effect.exits())
        {
            buffer.end = id;
        }
        if !matches!(effect, Built(..) | Over(_)) { buffer.first = buffer.first.min(id); }
    }
    // Expand each interval once, even for a long chain of borrowers.
    for (buffer, _) in buffers.into_iter().filter(|(b, _)| b.end > b.start) {
        open.extend((buffer.start..=buffer.end).map(|id| (id, buffer)));
    }
    open
}

/// Whether a word can be kept below a buffer: with `Options::under` below each,
/// and else below one that has more than `end` bytes in front of its words.
pub(super) fn has_room(low: &Lowered, opt: &Options, end: usize) -> bool {
    opened(low).values().any(|buffer| opt.under || buffer.base - buffer.lead > end)
}

/// Whether an ordered frame would keep a wide constant on its stack. Where it
/// has none, `Options::sink` changes nothing.
pub fn keeps_constants(low: &Lowered) -> bool {
    let builder = Builder::new(low, &Options::default());
    (0..low.ops.len()).any(|id| matches!(low.ops[id], LOp::Const(_) | LOp::Num(_)) && builder.pinned(id as u32))
}

impl<'a> Builder<'a> {
    pub(super) fn new(low: &'a Lowered, opt: &Options) -> Self {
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
            let LOp::HashAt([s, _, o0, o1, ..]) = *op else {
                continue;
            };
            let LOp::ShlBy(_, bit) = low.ops[s as usize] else {
                continue;
            };
            let between = (bit as usize + 1..h)
                .all(|i| matches!(low.ops[i], LOp::Sel(..) | LOp::Num(_) | LOp::ShlBy(..)));
            if o0 < bit && o1 < bit && between {
                ahead.insert(bit, h as u32);
            }
        }
        Builder {
            joins: joins(low),
            ordered: low.ops.iter().any(|op| matches!(op, LOp::Effect(..))),
            low,
            uses,
            p: n as u32,
            ptr: n as u32 + 1,
            ptr_next: n as u32 + 2,
            loaded: vec![false; n],
            pin: opt.pin_wide
                && !(opt.bare && low.ops.iter().any(|op| matches!(op, LOp::Effect(..))))
                && !(opt.cascade && low.ops.iter().any(|op| matches!(op, LOp::Ite(..)))),
            columns: HashMap::new(),
            fetched: HashSet::new(),
            table_base: Vec::new(),
            stored: HashMap::new(),
            hot_heads: HashSet::new(),
            spilled: HashMap::new(),
            pairs: HashMap::new(),
            ahead,
            held: HashMap::new(),
            open: opened(low),
            eve: HashMap::new(),
            free: opt.under,
            reused: Vec::new(),
            under: HashMap::new(),
            regions: Vec::new(),
            forgetful: false,
            turns: HashMap::new(),
            fn_gas: HashMap::new(),
            region: opt.region,
            seeded: Vec::new(),
            seed_used: Vec::new(),
            feeds: Vec::new(),
            landed: HashMap::new(),
            fn_writes: HashMap::new(),
            stores: HashMap::new(),
            runs: (!opt.objects).then_some(opt.runs),
            small: opt.small,
            image: opt.image,
            zero_offset: opt.zero_offset.filter(|_| !opt.marked && !low.ops.iter().any(|op| {
                matches!(op, LOp::Effect(crate::graph::Effect::Deploy, ..))
            })),
            array_base: opt.array_base,
            rom_scratch: opt.rom_scratch,
            external_rom: opt.external_rom,
        }
    }

    /// Words are kept in memory from `from` on.
    pub(super) fn keep_from(&mut self, from: usize) {
        use crate::graph::Effect::{Carry, Check, Head, Panic, Refuse};
        for buffer in self.open.values_mut() {
            let room = (buffer.base - buffer.lead).saturating_sub(from) / 32;
            buffer.places = if self.free { u16::MAX } else { room.min(usize::from(u16::MAX)) as u16 };
        }
        for buffer in self.open.iter().filter_map(|(&id, b)| (id == b.start && b.places > 0).then_some(b)) {
            let LOp::Effect(_, _, mut before) = self.low.ops[buffer.start] else { continue };
            while let Some(id) = before.map(|id| id as usize) {
                let LOp::Effect(op, _, prev) = self.low.ops[id] else { break };
                if op == Carry { before = prev; continue; }
                // What a test puts in memory is read before its jump.
                let first = id + usize::from(matches!(op, Check | Head | Panic(..) | Refuse(..)));
                self.eve.extend((first..buffer.start).map(|id| (id, *buffer)));
                break;
            }
        }
    }

    /// The parts of a hash that no call writes: those stored before the
    /// first of the calls that do, or with `late` those stored after the
    /// last.
    pub(super) fn feed_stores(
        &mut self,
        k: usize,
        late: bool,
        ops: &mut Vec<Op>,
    ) -> Result<(), String> {
        let (fed, base) = self.feeds[k].clone();
        let LOp::HashOf(parts) = self.low.ops[fed.hash] else {
            return Err(format!("operation {} is no hash of parts", fed.hash));
        };
        let (words, cuts) = (parts.words(), parts.cuts());
        for (i, byte) in if late { fed.late } else { fed.stores } {
            if byte {
                self.emit(
                    ops,
                    &[words[i]],
                    false,
                    false,
                    None,
                    0x53,
                    3,
                    Some(U256::from(base + fed.at[i])),
                );
            } else {
                self.emit(
                    ops,
                    &[words[i]],
                    false,
                    false,
                    None,
                    0x52,
                    3,
                    Some(U256::from(base + fed.at[i] - cuts[i].0 as usize)),
                );
            }
        }
        Ok(())
    }

    pub(super) fn values(&self) -> usize {
        self.low.ops.len() + 3
    }

    /// A wide constant read more than once lives on the stack, unless it is
    /// kept in memory; others are pushed where used.
    pub(super) fn pinned(&self, id: u32) -> bool {
        match self.low.ops[id as usize] {
            LOp::Const(c) | LOp::Num(c) => {
                self.pin
                    && self.uses[id as usize] >= 2
                    && c.byte_len() >= 8
                    && !self.stored.contains_key(&id)
            }
            _ => true,
        }
    }

    /// Keeps on the stack only the `keep` most read of the constants that
    /// would live there, and the rest in memory from offset `from` on.
    pub(super) fn store_beyond(&mut self, keep: usize, from: usize) {
        let mut ids: Vec<u32> = (0..self.low.ops.len() as u32)
            .filter(|&id| {
                matches!(self.low.ops[id as usize], LOp::Const(_) | LOp::Num(_)) && self.pinned(id)
            })
            .collect();
        ids.sort_by_key(|&id| std::cmp::Reverse(self.uses[id as usize]));
        for (at, &id) in ids.iter().skip(keep).enumerate() {
            self.stored.insert(id, MemoryMap::slot(from, at));
        }
    }

    /// The instructions that put each constant kept in memory there.
    pub(super) fn stores(&self) -> Vec<Op> {
        let mut kept: Vec<(usize, u32)> = self.stored.iter().map(|(&id, &at)| (at, id)).collect();
        kept.sort();
        kept.into_iter()
            .map(|(at, id)| {
                let (LOp::Const(c) | LOp::Num(c)) = self.low.ops[id as usize] else {
                    unreachable!()
                };
                let mut tail = push_bytes(c);
                tail.extend(push_bytes(U256::from(at)));
                tail.push(0x52);
                Op {
                    req: vec![],
                    imms: vec![],
                    commutes: false,
                    result: None,
                    tail,
                    gas: 9,
                    wit: None,
                    places: vec![],
                    more: vec![],
                    traits: None,
                    call: None,
                }
            })
            .collect()
    }

    pub(super) fn pins(&self, skip: std::ops::Range<usize>) -> Vec<Op> {
        let op = |result: u32, value: U256| {
            let (tail, gas) = push_const(value, self.runs, self.small);
            Op {
                req: vec![],
                imms: vec![],
                commutes: false,
                result: Some(result),
                tail,
                gas,
                wit: None,
                places: vec![],
                more: vec![],
                traits: None,
                call: None,
            }
        };
        let mut ops = Vec::new();
        if self.low.ops.iter().any(|op| {
            matches!(
                op,
                LOp::AddMod(..) | LOp::MulMod(..) | LOp::Mod(_) | LOp::Neg(_)
            )
        }) {
            ops.push(op(self.p, self.low.modulus));
        }
        let mut ids: Vec<u32> = (0..self.low.ops.len() as u32)
            .filter(|&id| {
                matches!(self.low.ops[id as usize], LOp::Const(_) | LOp::Num(_))
                    && self.pinned(id)
                    && !skip.contains(&(id as usize))
            })
            .collect();
        ids.sort_by_key(|&id| std::cmp::Reverse(self.uses[id as usize]));
        for id in ids {
            let (LOp::Const(c) | LOp::Num(c)) = self.low.ops[id as usize] else {
                unreachable!()
            };
            ops.push(op(id, c));
        }
        ops
    }

    pub(super) fn load(&mut self, id: u32, ops: &mut Vec<Op>) {
        let (LOp::Input(offset) | LOp::Word(offset)) = self.low.ops[id as usize] else {
            return;
        };
        if !self.loaded[id as usize] {
            self.loaded[id as usize] = true;
            ops.push(Op {
                req: vec![IMM],
                imms: vec![U256::from(offset)],
                commutes: false,
                result: Some(id),
                tail: vec![0x35],
                gas: 3,
                wit: None,
                places: vec![],
                more: vec![],
                traits: None,
                call: None,
            });
        }
    }

    pub(super) fn emit(
        &mut self,
        ops: &mut Vec<Op>,
        args: &[u32],
        with_p: bool,
        commutes: bool,
        result: Option<u32>,
        tail: u8,
        gas: u32,
        extra: Option<U256>,
    ) {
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
                            Op {
                                req: vec![self.ptr],
                                imms: vec![],
                                commutes: false,
                                result: Some(a),
                                tail: vec![0x51],
                                gas: 3,
                                wit: None,
                                places: vec![],
                                more: vec![],
                                traits: None,
                                call: None,
                            }
                        } else {
                            Op {
                                req: vec![self.ptr, IMM],
                                imms: vec![U256::from(MemoryMap::words(column))],
                                commutes: true,
                                result: Some(a),
                                tail: vec![0x01, 0x51],
                                gas: 6,
                                wit: None,
                                places: vec![],
                                more: vec![],
                                traits: None,
                                call: None,
                            }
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
        ops.push(Op {
            req,
            imms,
            commutes,
            result,
            tail: vec![tail],
            gas,
            wit: None,
            places,
            more: vec![],
            traits: None,
            call: None,
        });
    }

    /// The two words of a `HashAt` that stay where the bit does not say
    /// otherwise, stored at 0 and at 32.
    pub(super) fn old_words(&mut self, hash: usize, ops: &mut Vec<Op>) {
        let LOp::HashAt([_, _, o0, o1, ..]) = self.low.ops[hash] else {
            return;
        };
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
    pub(super) fn hash_of(
        &mut self,
        id: usize,
        parts: Parts,
        pair: Option<(u32, [u32; 5])>,
        ops: &mut Vec<Op>,
    ) -> Result<(), String> {
        let (words, cuts) = (parts.words(), parts.cuts());
        let (start, at) = window(&cuts);
        // In a kernel that keeps arrays, a word further on: the word at 0
        // stays 0 (`LOp::Hash`).
        let over = MemoryMap::hash_start(self.array_base);
        let (start, at): (usize, Vec<usize>) =
            (start + over, at.iter().map(|&a| a + over).collect());
        let total: usize = cuts.iter().map(|&(_, len)| len as usize).sum();
        // Calls wrote into it, and the rest was stored before them, or is
        // now where a result's store ran over it.
        if let Some(k) = self.feeds.iter().position(|(fed, _)| fed.hash == id) {
            let landed = !self.feeds[k].0.calls.is_empty();
            let first = ops.len();
            self.feed_stores(k, landed, ops)?;
            if !landed || self.feeds[k].0.late.len() > 1 {
                self.stores.insert(id, (first, ops.len() - first));
            }
            let base = self.feeds[k].1;
            let mut tail = push_bytes(U256::from(total));
            tail.extend(push_bytes(U256::from(base + start)));
            tail.push(0x20);
            let gas = 36 + 6 * total.div_ceil(32) as u32;
            ops.push(Op {
                req: vec![],
                imms: vec![],
                commutes: false,
                result: Some(id as u32),
                tail,
                gas,
                wit: Some(id as u32),
                places: vec![],
                more: vec![],
                traits: None,
                call: None,
            });
            self.pairs.insert(id as u32, vec![id as u32]);
            return Ok(());
        }
        let region = self.regions.get(id).copied().unwrap_or(0);
        let mut held = if self.forgetful {
            Vec::new()
        } else {
            self.held.remove(&region).unwrap_or_default()
        };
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
            Write::Word(i) => (
                at[i] - cuts[i].0 as usize,
                at[i] - cuts[i].0 as usize + 32,
                at[i],
                at[i] + cuts[i].1 as usize,
            ),
            Write::Byte(i) => (at[i], at[i] + 1, at[i], at[i] + 1),
            Write::Pair(i) => (
                at[i],
                at[i] + cuts[i].1 as usize + 32,
                at[i],
                at[i] + 2 * cuts[i].1 as usize,
            ),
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
            Write::Word(i) | Write::Byte(i) => (0..cuts[i].1 as usize)
                .all(|j| held[at[i] + j] == Some((words[i], cuts[i].0 + j as u8))),
        };
        let meet = |a: (usize, usize), b: (usize, usize)| a.0 < b.1 && b.0 < a.1;
        let mut due: Vec<Write> = all.iter().copied().filter(|&w| !there(w, &held)).collect();
        // A store that runs over a part in place: that part is stored again.
        loop {
            let more: Vec<Write> = all
                .iter()
                .copied()
                .filter(|w| !due.contains(w))
                .filter(|&w| {
                    due.iter()
                        .any(|&d| meet((span(d).0, span(d).1), (span(w).2, span(w).3)))
                })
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
        let identical = |a, b| {
            matches!((a, b), (Write::Word(i), Write::Word(j))
            if words[i] == words[j] && span(a).0 == span(b).0)
        };
        // Each after every other that runs over what it is to hold.
        let mut order: Vec<Write> = Vec::new();
        while order.len() < due.len() {
            let next = due
                .iter()
                .copied()
                .filter(|w| !order.contains(w))
                .find(|&w| {
                    due.iter().all(|&d| {
                        d == w
                            || identical(w, d)
                            || order.contains(&d)
                            || !meet((span(d).0, span(d).1), (span(w).2, span(w).3))
                    })
                });
            let Some(next) = next else {
                return Err(format!("the parts of the hash at operation {id} run over each other whatever the order they are stored in"));
            };
            order.push(next);
        }
        let first = ops.len();
        for w in order {
            if there(w, &held) {
                continue;
            }
            match w {
                Write::Word(i) => {
                    let to = span(w).0;
                    self.emit(
                        ops,
                        &[words[i]],
                        false,
                        false,
                        None,
                        0x52,
                        3,
                        Some(U256::from(to)),
                    );
                    (0..32).for_each(|j| held[to + j] = Some((words[i], j as u8)));
                }
                Write::Byte(i) => {
                    self.emit(
                        ops,
                        &[words[i]],
                        false,
                        false,
                        None,
                        0x53,
                        3,
                        Some(U256::from(at[i])),
                    );
                    held[at[i]] = Some((words[i], 31));
                }
                Write::Pair(i) => {
                    let (_, [p, q, y, data, bit]) = pair.ok_or("missing hash pair")?;
                    let LOp::Data(from) = self.low.ops[data as usize] else {
                        return Err(format!("operation {data} is not copied calldata"));
                    };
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
        ops.push(Op {
            req: vec![],
            imms: vec![],
            commutes: false,
            result: Some(id as u32),
            tail,
            gas,
            wit: Some(id as u32),
            places: vec![],
            more: vec![],
            traits: None,
            call: None,
        });
        // The checker takes the hash, then the bit that places a pair, or
        // the hash again where none does.
        self.pairs.insert(
            id as u32,
            vec![pair.map_or(id as u32, |(_, place)| place[4])],
        );
        Ok(())
    }

    /// Two values that are one word wherever both are known.
    fn same_word(&self, a: u32, b: u32) -> bool {
        a == b || matches!((self.low.ops[a as usize], self.low.ops[b as usize]), (LOp::Num(x), LOp::Num(y)) if x == y)
    }

    /// Whole words into memory from `from` on, in an ordered frame. One that
    /// is there already is not stored again.
    pub(super) fn store_words(&mut self, id: usize, words: &[u32], from: usize, ops: &mut Vec<Op>) {
        let region = self.regions.get(id).copied().unwrap_or(0);
        let mut held = self.held.remove(&region).unwrap_or_default();
        for (i, &word) in words.iter().enumerate() {
            let at = from + 32 * i;
            held.resize(held.len().max(at + 32), None);
            if (0..32).all(|j| held[at + j].is_some_and(|(v, byte)| byte as usize == j && self.same_word(v, word))) {
                self.reused.push((id, at));
                continue;
            }
            self.emit(ops, &[word], false, false, None, 0x52, 3, Some(U256::from(at)));
            (0..32).for_each(|j| held[at + j] = Some((word, j as u8)));
        }
        self.held.insert(region, held);
    }

    /// The words that operation `id` stores from where on, if it writes no
    /// other memory.
    fn stored_words(&self, id: usize) -> Option<(usize, Vec<u32>)> {
        use crate::graph::Effect::*;
        match self.low.ops[id] {
            LOp::Hash(count, words) => Some((MemoryMap::hash_start(self.array_base), words[..count as usize].to_vec())),
            LOp::Effect(Log, xs, _) => Some((0, xs.words()[..1].to_vec())),
            LOp::Effect(LogWords(n), xs, _) => Some((0, xs.words()[..n as usize].to_vec())),
            LOp::Effect(op @ Built(_, span), xs, _) =>
                Some((span.start(), xs.words()[op.operands() + 1..][..span.stored()].to_vec())),
            // The bytes themselves lie above every word at a fixed place.
            LOp::Effect(Put | PutBytes | PutRaw | PutReply | PutReplyRaw | Over(_), ..) => Some((0, Vec::new())),
            LOp::Effect(Open(_), ..) => None,
            LOp::Effect(op, ..) if op.forgets() => None,
            LOp::Effect(op @ (Call(_) | CallCode(_) | Delegate(_) | Static(_) | Create(_) | Create2(_)), xs, _) =>
                Some((0, xs.words()[op.operands()..].to_vec())),
            // The answer lies right after the input.
            LOp::Effect(Closed(_), xs, _) => Some((0, [xs.words(), vec![id as u32]].concat())),
            LOp::Effect(ReplyWord | CodeArg(_) | Data(_), ..) => Some((0, vec![id as u32])),
            LOp::Effect(..) => Some((0, Vec::new())),
            LOp::Ite(..) if self.joins.contains(&id) => None,
            _ if self.low.ops[id].traits().writes == crate::lower::MemDomain::NONE => Some((0, Vec::new())),
            _ => None,
        }
    }

    /// Where a word can wait for a moment at each operation while a buffer is
    /// open: below it, in no word of memory that something reads later. A word
    /// above its start would go over its bytes, and the checker allows none there.
    pub(super) fn asides(&self, pool: impl Iterator<Item = usize>) -> HashMap<usize, std::rc::Rc<[usize]>> {
        // Constants are live across every open buffer, including inherited
        // slots. Exclude them before taking the stack-sized scratch window.
        let permanent: BTreeSet<_> = pool.flat_map(|addr| addr / 32..=(addr + 31) / 32).collect();
        // All operations in the buffer must respect the same held words.
        // A redraw may reserve up to one EVM stack, once per open buffer.
        let mut windows = HashMap::new();
        self.open.iter().filter(|(&id, buffer)| {
            // A final Next still has to restore the stack for another
            // turn, even when the exit path opens a different buffer.
            id != buffer.end || matches!(self.low.ops[id], LOp::Effect(crate::graph::Effect::Next(_), ..))
        }).map(|(&id, buffer)| {
            let slots = windows.entry(buffer.start).or_insert_with(|| {
                let held = self.under.get(&buffer.start);
                let end = if self.free { usize::MAX } else { (buffer.base - buffer.lead) / 32 };
                (0..end).filter(|word| !permanent.contains(word) && held.is_none_or(|held| !held.contains(word)))
                    .take(1024).map(|word| 32 * word).collect::<std::rc::Rc<[_]>>()
            });
            (id, slots.clone())
        }).collect()
    }

    /// The operation right before each buffer whose first loop is in the same
    /// region, with the head of that loop.
    pub(super) fn eves(&self) -> HashMap<usize, usize> {
        let region = |id: usize| self.regions.get(id);
        self.open.iter().filter_map(|(&id, buffer)| {
            if id != buffer.start { return None; }
            let LOp::Effect(_, _, Some(eve)) = self.low.ops[buffer.start] else { return None };
            let head = (buffer.start..buffer.end).find(|&id| matches!(self.low.ops[id], LOp::Effect(crate::graph::Effect::Head, ..)))?;
            let same = region(eve as usize) == region(buffer.start) && region(head) == region(buffer.start);
            let starts = (buffer.start + 1..head).all(|id| !matches!(self.low.ops[id], LOp::Effect(op, ..) if op != crate::graph::Effect::Carry));
            (same && starts).then_some((eve as usize, head))
        }).collect()
    }

    /// Memory at the head of a loop: what was there and no turn stores
    /// anything else over. A word that the turns and the code after the last
    /// one store at one place is stored here instead, once: a call without a
    /// turn pays no more for it.
    pub(super) fn enter_turns(&mut self, head: usize, ops: &mut Vec<Op>) {
        let region = self.regions.get(head).copied().unwrap_or(0);
        let mut held = self.held.remove(&region).unwrap_or_default();
        let Some(turn) = self.turns.get(&head).cloned() else { return };
        let Some(writes) = turn.ops.iter().map(|&id| self.stored_words(id)).collect::<Option<Vec<_>>>() else { return };
        let writes: Vec<(usize, u32)> = writes.iter().flat_map(|(from, words)| words.iter().enumerate().map(move |(i, &w)| (from + 32 * i, w))).collect();
        // The head also reads immutable calldata words first mentioned
        // inside the turn. Their node number need not precede the carries.
        let steady = |v: u32| v < turn.steady || matches!(self.low.ops[v as usize],
            LOp::Num(_) | LOp::Input(_) | LOp::Word(_));
        // One word, and nothing else, at a place where the turns store.
        let alone = |at: usize, w: u32| steady(w) && writes.iter().all(|&(to, v)| to + 32 <= at || at + 32 <= to || to == at && self.same_word(v, w));
        for (k, byte) in held.iter_mut().enumerate() {
            *byte = byte.filter(|&(v, j)| k >= j as usize && alone(k - j as usize, v));
        }
        // The first that the code after the loop stores at each place.
        let (mut seen, mut ahead) = (Vec::new(), Vec::new());
        for &id in &turn.after {
            let Some((from, words)) = self.stored_words(id) else { break };
            for (i, &w) in words.iter().enumerate() {
                let at = from + 32 * i;
                if !seen.contains(&at) && writes.iter().any(|&(to, _)| to == at) && alone(at, w) {
                    ahead.push((at, w));
                }
                seen.push(at);
            }
        }
        // On a repeated turn a stable hash prefix repays its single store
        // even when the exit never hashes. The all-writes check includes
        // overlapping buffers and every path back to the head.
        if self.hot_heads.contains(&head) {
            for &id in &turn.ops {
                let LOp::Hash(count, words) = self.low.ops[id] else { continue };
                for (i, &w) in words[..count as usize].iter().enumerate() {
                    let at = MemoryMap::hash_start(self.array_base) + 32 * i;
                    if !alone(at, w) { break; }
                    if !ahead.iter().any(|&(a, _)| a == at) { ahead.push((at, w)); }
                }
            }
        }
        self.held.insert(region, held);
        for (at, w) in ahead { self.store_words(head, &[w], at, ops); }
    }

    /// Whether the operations of node `id` write memory that a hash takes
    /// its bytes from, or read it: a hash, a call, a loop, the stores made
    /// ahead of a hash.
    pub(crate) fn writes(&self, id: usize) -> bool {
        self.low.ops[id].traits().touches(MemDomain::HASH_SCRATCH)
            || self.ahead.contains_key(&(id as u32))
            || self.feeds.iter().any(|(fed, _)| fed.first == id)
    }

    /// A call may clobber the requested range. Locally laid out loops
    /// and other hashes use separate memory.
    pub(crate) fn writes_in(&self, at: usize, (from, to): (usize, usize)) -> bool {
        if !self.low.ops[at]
            .traits()
            .writes
            .intersects(MemDomain::HASH_SCRATCH)
        {
            return false;
        }
        match self.low.ops[at] {
            LOp::LoopOut(l, _) if self.low.loops[l as usize].count.is_none() => self
                .fn_writes
                .get(&l)
                .is_none_or(|writes| writes.iter().any(|&(a, b)| a < to && from < b)),
            _ => false,
        }
    }

    pub(super) fn outputs(&mut self, ops: &mut Vec<Op>) {
        for (word, &o) in self.low.outputs.iter().enumerate() {
            self.emit(
                ops,
                &[o],
                false,
                false,
                None,
                0x52,
                3,
                Some(U256::from(MemoryMap::words(word))),
            );
        }
    }
}
