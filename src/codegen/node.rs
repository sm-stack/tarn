use super::ops::pack_low;
use super::structured::joined;
use super::{
    push2, push_bytes, rom_width, Builder, MemoryMap, Op, RelocKind, TailSite, ARRAY_SELECT, HASH_PREFIX, closed_call,
    CALL_COPY, CLAMP_BYTES, COPY_WORDS, IMM,
};
use crate::lower::{LOp, MemDomain};
use ruint::aliases::U256;

/// The opcode that takes bytes of the memory, and its gas without its operands.
fn taking(by: crate::graph::Taker, topics: usize) -> (u8, u32) {
    use crate::graph::Taker::*;
    match by {
        Hash => (0x20, 30),
        Log => (0xa0 + topics as u8, 375 * (1 + topics as u32)),
        Return => (0xf3, 0),
        Revert => (0xfd, 0),
        Call => (0xf1, 100),
        CallCode => (0xf2, 100),
        Delegate => (0xf4, 100),
        Static => (0xfa, 100),
    }
}

impl<'a> Builder<'a> {
    // PureCall.wideProgram starts with [scratch, offset, length]. Clear the
    // entire output with CODECOPY from beyond the runtime before STATICCALL.
    // Leave the status on top and the requested words in increasing order.
    pub(super) fn wide_call(
        addr: u32,
        data: crate::graph::CallInput,
        last: u8,
        lanes: &[(u32, u8)],
    ) -> (Vec<u8>, u32) {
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
            tail.extend([
                0x82, 0x82, 0x82, 0x61, 1, 0, 1, 0x37, 0x90, 0x50, 0x80, 0x61, 1, 0, 1, 0x90,
            ]);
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

    /// A call whose reply is a status and the return buffer: it names no
    /// output window. The input is written from 0, a selector as the end of
    /// the word before the arguments. The gas is the call's own on a warm
    /// account without a value, and not what the callee takes.
    fn call_unknown(&mut self, id: usize, ops: &mut Vec<Op>, call: crate::graph::Effect, form: crate::graph::Form,
        mut args: Vec<u32>, input: &[u32]) {
        let r = Some(id as u32);
        use crate::graph::{Effect, Form};
        let words = match form {
            Form::Whole => vec![],
            Form::Tail => [&input[..1], &input[5..]].concat(),
            _ => input.to_vec(),
        };
        self.store_words(id, &words, 0, ops);
        // The address is on top of the value, and the gas on top of both.
        if args.len() == 3 {
            args.swap(0, 1);
        }
        if form == Form::Whole {
            args.insert(0, input[0]);
        }
        // From the bottom: the size below all, and what the copy takes on top.
        if form == Form::Tail {
            args.insert(0, input[4]);
            args.extend([input[2], input[1], input[3]]);
        }
        self.emit(ops, &args, false, false, r, 0, 100, None);
        let op = ops.last_mut().unwrap();
        let imm = |op: &mut Op, at: usize, value: usize| {
            op.req.insert(at, IMM | op.imms.len() as u32);
            op.imms.push(U256::from(value));
            op.gas += 3 - u32::from(value == 0);
        };
        let (offset, len) = if form == Form::Typed { (28, 32 * words.len() - 28) } else { (0, 32 * words.len()) };
        if form == Form::Whole {
            imm(op, 1, 0);
            op.tail = vec![0x36, 0x5f, 0x5f, 0x37];
            op.gas += 9;
        } else if form == Form::Tail {
            // A zero where the bytes end, and then the bytes: MSTORE takes
            // the last operand and 0, CALLDATACOPY the end of the words.
            let top = args.len() - 1;
            imm(op, top, 0);
            imm(op, top, 32 * words.len());
            imm(op, 1, 28);
            op.tail = vec![0x52, 0x37];
            op.gas += 6;
        } else {
            imm(op, 0, offset);
            imm(op, 0, len);
            op.tail.clear();
        }
        imm(op, 0, 0);
        imm(op, 0, 0);
        op.tail.push(match call {
            Effect::Call(_) => 0xf1,
            Effect::CallCode(_) => 0xf2,
            Effect::Delegate(_) => 0xf4,
            _ => 0xfa,
        });
    }

    /// The words of a buffer below it, and what takes them all. The operands
    /// are the size of the bytes, the words, and before or after them what
    /// else a call or a log takes.
    fn take(&mut self, id: usize, ops: &mut Vec<Op>, by: crate::graph::Taker, span: crate::graph::Span, mut args: Vec<u32>) {
        use crate::graph::{Effect, Taker::*};
        let input = args.split_off(Effect::Built(by, span).operands());
        let (words, topics) = input[1..].split_at(span.stored());
        self.store_words(id, words, span.start(), ops);
        // The address is on top of the value, and the gas on top of both.
        if args.len() == 3 {
            args.swap(0, 1);
        }
        args.extend(topics.iter().rev());
        let sends = matches!(by, Call | CallCode | Delegate | Static);
        args.insert(if sends { 0 } else { args.len() }, input[0]);
        let (opcode, gas) = taking(by, topics.len());
        let result = (sends || by == Hash).then_some(id as u32);
        if !sends {
            self.emit(ops, &args, false, false, result, opcode, gas, Some(U256::from(span.first())));
            return;
        }
        self.emit(ops, &args, false, false, result, opcode, gas, None);
        let op = ops.last_mut().unwrap();
        for (at, value) in [(1, span.first()), (0, 0), (0, 0)] {
            op.req.insert(at, IMM | op.imms.len() as u32);
            op.imms.push(U256::from(value));
            op.gas += 3 - u32::from(value == 0);
        }
    }

    /// The same for bytes past those of the buffer. Where they start is an
    /// operand, and their words are there already.
    fn take_over(&mut self, id: usize, ops: &mut Vec<Op>, by: crate::graph::Taker, mut args: Vec<u32>) {
        use crate::graph::{Effect, Taker::*};
        let input = args.split_off(Effect::Over(by).operands());
        let &[offset, size, ref topics @ ..] = &input[..] else { unreachable!() };
        if args.len() == 3 {
            args.swap(0, 1);
        }
        let sends = matches!(by, Call | CallCode | Delegate | Static);
        let args: Vec<u32> = if sends { [&[size, offset], &args[..]].concat() } else { topics.iter().rev().copied().chain([size, offset]).collect() };
        let (opcode, gas) = taking(by, topics.len());
        self.emit(ops, &args, false, false, (sends || by == Hash).then_some(id as u32), opcode, gas, None);
        if sends {
            let op = ops.last_mut().unwrap();
            for _ in 0..2 {
                op.req.insert(0, IMM | op.imms.len() as u32);
                op.imms.push(U256::ZERO);
                op.gas += 2;
            }
        }
    }

    /// CREATE or CREATE2. The initcode is written from 0, or its words are
    /// and the image goes below them right before the instruction. The gas
    /// is without what the initcode itself takes and its deposit.
    fn creation(&mut self, id: usize, ops: &mut Vec<Op>, form: crate::graph::Form, salted: bool, mut args: Vec<u32>) {
        let r = Some(id as u32);
        use crate::graph::Form;
        let input = args.split_off(1 + usize::from(salted));
        let words: &[u32] = if form == Form::Whole { &[] } else { &input };
        let base = if form == Form::Image { self.image } else { 0 };
        self.store_words(id, words, base, ops);
        // From the bottom: the salt, the size, the offset and the value.
        args.reverse();
        let above = usize::from(salted);
        if form == Form::Whole {
            args.insert(above, input[0]);
        }
        let (offset, len) = if form == Form::Typed { (28, 32 * words.len() - 28) } else { (0, base + 32 * words.len()) };
        let hashed = len.div_ceil(32) as u32 * if salted { 8 } else { 2 };
        self.emit(ops, &args, false, false, r, 0, 32000 + hashed, None);
        let op = ops.last_mut().unwrap();
        let mut imm = |at: usize, value: usize| {
            op.req.insert(at, IMM | op.imms.len() as u32);
            op.imms.push(U256::from(value));
            op.gas += 3 - u32::from(value == 0);
        };
        if form == Form::Whole {
            imm(above + 1, 0);
        } else {
            imm(above, offset);
            imm(above, len);
        }
        let mut site = None;
        op.tail = match form {
            Form::Whole => vec![0x36, 0x5f, 0x5f, 0x37],
            Form::Image => {
                let mut tail = push_bytes(U256::from(self.image));
                site = Some(tail.len());
                tail.extend([0x61, 0, 0, 0x5f, 0x39]);
                op.gas += 11 + 3 * self.image.div_ceil(32) as u32;
                tail
            }
            _ => vec![],
        };
        op.tail.push(if salted { 0xf5 } else { 0xf0 });
        if let Some(at) = site {
            op.relocate(RelocKind::CodeEnd(0), at, 3);
        }
    }

    pub(super) fn node(&mut self, id: usize, ops: &mut Vec<Op>) -> Result<(), String> {
        let r = Some(id as u32);
        // A loop, a call or a hash of whole words may write where the
        // hashes of parts keep theirs. A branch keeps what neither of its
        // sides changed (`build_ops`).
        let op = self.low.ops[id];
        // HashOf and HashPair update the byte-level cache themselves, and in
        // an ordered frame so do Hash and the effects.
        let threaded = self.ordered && matches!(op, LOp::Hash(..) | LOp::Effect(..));
        if !threaded
            && op
            .traits()
            .writes
            .intersects(MemDomain::HASH_SCRATCH | MemDomain::ARRAYS | MemDomain::PRECOMPILE_SCRATCH)
            && !matches!(op, LOp::HashOf(_) | LOp::HashPair(..))
        {
            self.held
                .remove(&self.regions.get(id).copied().unwrap_or(0));
        }
        if let Some(&hash) = self.ahead.get(&(id as u32)) {
            self.old_words(hash as usize, ops);
        }
        for k in 0..self.feeds.len() {
            if self.feeds[k].0.first == id && !self.feeds[k].0.calls.is_empty() {
                self.feed_stores(k, false, ops)?;
            }
        }
        if let Some(buffer) = self.open.get(&id) {
            let words = self.held.values().flat_map(|held| held.iter().take(if self.free { usize::MAX } else { buffer.base }).enumerate())
                .filter(|(_, byte)| byte.is_some()).map(|(at, _)| at / 32);
            self.under.entry(buffer.start).or_default().extend(words);
        }
        let before = ops.len();
        match self.low.ops[id] {
            // A branch or a loop is not one instruction: `structured` lays it out.
            // A function's results: at the first of them, the call. The
            // arguments on top, the first topmost; then the return address,
            // the entry and JUMP, and the JUMPDEST the function comes back
            // to with its results in the arguments' place, the first topmost.
            LOp::LoopOut(l, _) if self.low.loops[l as usize].count.is_none() => {
                let result = |j: u32| {
                    (0..self.low.ops.len())
                        .find(|&i| self.low.ops[i] == LOp::LoopOut(l, j))
                        .map(|i| i as u32)
                };
                let lp = &self.low.loops[l as usize];
                let count = lp.body.outputs.len() as u32;
                if (0..count).filter_map(result).min() == Some(id as u32) {
                    let args: Vec<u32> = lp.init.iter().rev().copied().collect();
                    self.emit(
                        ops,
                        &args,
                        false,
                        false,
                        None,
                        0x56,
                        15 + self.fn_gas.get(&l).copied().unwrap_or(0),
                        None,
                    );
                    let call = ops.last_mut().expect("just pushed");
                    call.tail = vec![0x61, 0, 0, 0x61, 0, 0, 0x56, 0x5b];
                    call.more = (0..count)
                        .rev()
                        .map(|j| result(j))
                        .collect::<Option<Vec<_>>>()
                        .ok_or("missing call result")?;
                    call.call = Some(TailSite::Call(l));
                    // A function that writes its results where a hash takes
                    // them: the address under the arguments, nothing left.
                    let fed = self.feeds.iter().find_map(|(fed, base)| {
                        fed.calls
                            .iter()
                            .find(|&&(of, _)| of == l)
                            .map(|&(_, part)| base + fed.at[part])
                    });
                    if let Some(address) = fed {
                        call.req.insert(0, IMM | call.imms.len() as u32);
                        call.imms.push(U256::from(address));
                        let results: Vec<u32> =
                            std::mem::take(&mut call.more).into_iter().rev().collect();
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
            LOp::Input(_)
            | LOp::Const(_)
            | LOp::Ite(..)
            | LOp::Var(_)
            | LOp::LoopOut(..)
            | LOp::Word(_)
            | LOp::Num(_) => {}

            LOp::Effect(op, xs, _) => {
                use crate::graph::Effect::*;
                let mut args = xs.words();
                match op {
                    Caller | Address | Origin | GasPrice | BlockHash | Coinbase | Timestamp
                    | Number | PrevRandao | GasLimit | ChainId | SelfBalance | BaseFee
                    | BlobBaseFee | ReturnDataSize => {
                        let (opcode, gas) = match op {
                            Address => (0x30, 2), Origin => (0x32, 2), Caller => (0x33, 2),
                            GasPrice => (0x3a, 2), ReturnDataSize => (0x3d, 2),
                            BlockHash => (0x40, 20), Coinbase => (0x41, 2), Timestamp => (0x42, 2),
                            Number => (0x43, 2), PrevRandao => (0x44, 2), GasLimit => (0x45, 2),
                            ChainId => (0x46, 2), SelfBalance => (0x47, 5), BaseFee => (0x48, 2),
                            BlobBaseFee => (0x4a, 2),
                            _ => unreachable!(),
                        };
                        self.emit(ops, &args, false, false, r, opcode, gas, None);
                    }
                    SLoad | TLoad => self.emit(ops, &args, false, false, r,
                        if op == SLoad { 0x54 } else { 0x5c }, 100, None),
                    SStore | TStore => {
                        args.reverse();
                        self.emit(ops, &args, false, false, None,
                            if op == SStore { 0x55 } else { 0x5d }, 100, None);
                    }
                    Log | LogWords(_) => {
                        let count = if let LogWords(n) = op { n as usize } else { 1 };
                        self.store_words(id, &args[..count], 0, ops);
                        let topics = &mut args[count..];
                        topics.reverse();
                        let mut tail = push_bytes(U256::from(32 * count));
                        let gas = 380 - u32::from(count == 0) + 256 * count as u32 + 375 * topics.len() as u32;
                        self.emit(ops, topics, false, false, None, 0, gas, None);
                        tail.extend([0x5f, 0xa0 + topics.len() as u8]);
                        ops.last_mut().unwrap().tail = tail;
                    }
                    CodeArg(i) => {
                        self.emit(ops, &[], false, false, r, 0, 19, None);
                        let op = ops.last_mut().unwrap();
                        op.tail = vec![0x60, 32, 0x61, 0, 0, 0x5f, 0x39, 0x5f, 0x51];
                        op.relocate(RelocKind::CodeEnd(self.image + 32 * usize::from(i)), 2, 3);
                    }
                    Select | Join => return Err("unplanned branch".into()),
                    // The words of a join take their names in each arm.
                    Joined => {}
                    Pass(join) => {
                        for (&word, to) in args.iter().zip(joined(self.low, join)) {
                            self.emit(ops, &[word], false, false, Some(to), 0, 0, None);
                            ops.last_mut().unwrap().tail.clear();
                        }
                    }
                    Return | Deploy | Revert => {
                        let base = if op == Deploy { self.image } else { 0 };
                        for (i, &word) in args.iter().enumerate() {
                            self.emit(ops, &[word], false, false, None, 0x52, 3, Some(U256::from(base + i * 32)));
                        }
                    }
                    Call(form) | CallCode(form) | Delegate(form) | Static(form) => {
                        let input = args.split_off(op.operands());
                        self.call_unknown(id, ops, op, form, args, &input);
                    }
                    Create(form) | Create2(form) => self.creation(id, ops, form, matches!(op, Create2(_)), args),
                    CodeSize | Gas | Balance | CodeHash | BlobHash => {
                        let (opcode, gas) = match op {
                            CodeSize => (0x3b, 100), Gas => (0x5a, 2), Balance => (0x31, 100),
                            CodeHash => (0x3f, 100), _ => (0x49, 3),
                        };
                        self.emit(ops, &args, false, false, r, opcode, gas, None);
                    }
                    // To 0, from the bottom: length, offset, 0, address.
                    CodeCopy(n) => {
                        args.reverse();
                        self.emit(ops, &args, false, false, None, 0x3c, 105 + 3 * u32::from(n), None);
                        let op = ops.last_mut().unwrap();
                        for (at, value) in [(1, 0), (0, 32 * u32::from(n))] {
                            op.req.insert(at, IMM | op.imms.len() as u32);
                            op.imms.push(U256::from(value));
                        }
                    }
                    CodeWord(i) => self.emit(ops, &[], false, false, r, 0x51, 3, Some(U256::from(32 * u32::from(i)))),
                    SelfDestruct => self.emit(ops, &args, false, false, None, 0xff, 0, None),
                    // The word goes to 0 and is read back at once.
                    ReplyWord => {
                        self.emit(ops, &args, false, false, r, 0, 14, Some(U256::ZERO));
                        let op = ops.last_mut().unwrap();
                        op.req.insert(0, IMM | op.imms.len() as u32);
                        op.imms.push(U256::from(32));
                        op.tail = vec![0x3e, 0x5f, 0x51];
                    }
                    // The bytes of the entry go to 0, with what lies behind
                    // them, and are read back at once.
                    Data(t) => {
                        let table = self.low.tables.get(t as usize).ok_or("missing table")?;
                        let width = rom_width(table);
                        let (mut tail, mut gas) = (Vec::new(), 22);
                        if super::ops::framed_tables(self.low) {
                            // The table pointer skips the first PUSH opcode.
                            tail.extend([0x60, (width + 1) as u8, 0x02]);
                            gas += 8;
                        } else if width > 1 {
                            tail.extend([0x60, width.ilog2() as u8, 0x1b]);
                            gas += 6;
                        }
                        let site = tail.len();
                        tail.extend([0x61, 0, 0, 0x01, 0x5f, 0x39, 0x5f, 0x51]);
                        if width < 32 {
                            tail.extend([0x60, (256 - width * 8) as u8, 0x1c]);
                            gas += 6;
                        }
                        self.emit(ops, &args, false, false, r, 0, gas, None);
                        let op = ops.last_mut().unwrap();
                        op.req.insert(0, IMM | op.imms.len() as u32);
                        op.imms.push(U256::from(32));
                        op.tail = tail;
                        op.relocate(RelocKind::RomTable(t as usize), site, 3);
                    }
                    // What was at its place or above is lost.
                    Open(base) => {
                        let region = self.regions.get(id).copied().unwrap_or(0);
                        self.held.entry(region).or_default().truncate(usize::from(base));
                    }
                    // Leave the count in place as the final index. DUP2
                    // takes it from below the destination to form 32*n.
                    ZeroWords => {
                        let off = self.zero_offset.ok_or("zero fill requires a runtime with a known end")?;
                        self.emit(ops, &args, false, false, r, 0, 21, None);
                        let tail = &mut ops.last_mut().unwrap().tail;
                        *tail = vec![0x81, 0x60, 5, 0x1b, 0x90];
                        tail.extend(push_bytes(U256::from(off)));
                        tail.extend([0x90, 0x39]);
                    }
                    Put => {
                        args.reverse();
                        self.emit(ops, &args, false, false, None, 0x52, 3, None);
                    }
                    Peek => self.emit(ops, &args, false, false, r, 0x51, 3, None),
                    // From the bottom: length, offset, where the bytes go, and
                    // for the MSTORE before them zero and their last word.
                    PutBytes => {
                        args.reverse();
                        self.emit(ops, &args, false, false, None, 0, 8, None);
                        let op = ops.last_mut().unwrap();
                        op.req.insert(3, IMM | op.imms.len() as u32);
                        op.imms.push(U256::ZERO);
                        op.tail = vec![0x52, 0x37];
                    }
                    PutRaw => {
                        args.reverse();
                        self.emit(ops, &args, false, false, None, 0x37, 3, None);
                    }
                    // The same from the start of the reply: its offset is 0.
                    PutReply | PutReplyRaw => {
                        let full = op == PutReply;
                        args.reverse();
                        self.emit(ops, &args, false, false, None, 0, if full { 10 } else { 5 }, None);
                        let op = ops.last_mut().unwrap();
                        for at in if full { &[2, 1][..] } else { &[1] } {
                            op.req.insert(*at, IMM | op.imms.len() as u32);
                            op.imms.push(U256::ZERO);
                        }
                        op.tail = if full { vec![0x52, 0x3e] } else { vec![0x3e] };
                    }
                    Built(by, span) => self.take(id, ops, by, span, args),
                    Over(by) => self.take_over(id, ops, by, args),
                    // `return_tail` writes the exit.
                    Relay | Bubble => {}
                    // The emitter settles the stack there (`structured/turns.rs`).
                    Next(_) | Quit(_) => {}
                    // An argument lies on the stack, and `Back` is the end of the frame.
                    Param(_) | Back | LocalResult(_) => {}
                    // As a call of a function: the first argument on top, then
                    // the return address.
                    Enter => {
                        args.reverse();
                        self.emit(ops, &args, false, false, None, 0, 15 + self.region.map_or(0, |r| r.gas), None);
                        let call = ops.last_mut().unwrap();
                        call.tail = vec![0x61, 0, 0, 0x61, 0, 0, 0x56, 0x5b];
                        // The ordered result markers have no EVM instruction.
                        // All of them become available at the return JUMPDEST.
                        for (i, op) in self.low.ops[id + 1..].iter().enumerate() {
                            let LOp::Effect(LocalResult(k), _, Some(pred)) = *op else { break };
                            if usize::from(k) != i || pred as usize != id + i || i >= 15 {
                                return Err("invalid local result order".into());
                            }
                            call.more.push((id + 1 + i) as u32);
                        }
                        call.more.reverse();
                        call.call = Some(TailSite::Call(u32::MAX));
                    }
                    Head => self.enter_turns(id, ops),
                    ClosedSlice(address) => {
                        args.reverse();
                        self.emit(ops, &args, false, false, r, 0, 168, None);
                        let op = ops.last_mut().unwrap();
                        let [hi, lo] = address.to_be_bytes();
                        // DAG.sliceCode. Input at 32, cleared output at zero.
                        op.tail = vec![0x81,0x90,0x60,32,0x37,0x5f,0x5f,0x52,0x5f,0x60,32,0x91,0x60,32,
                            0x61,hi,lo,0x5f,0x19,0xfa,0x61,0,0,0x57,0x5f,0x5f,0xfd,0x5b,0x5f,0x51];
                        op.relocate(RelocKind::Closed { wide: true, room: 0 }, 0, op.tail.len());
                    }
                    Probe(address, len) => {
                        self.store_words(id, &args, 128, ops);
                        self.emit(ops, &[], false, false, r, 0, 152, None);
                        let [ah, al] = address.to_be_bytes();
                        let [hi, lo] = len.to_be_bytes();
                        // DAG.probeCode clears the four output words before the call.
                        ops.last_mut().unwrap().tail = vec![
                            0x5f, 0x5f, 0x52, 0x5f, 0x60, 32, 0x52, 0x5f, 0x60, 64, 0x52, 0x5f, 0x60, 96, 0x52,
                            0x60, 128, 0x5f, 0x61, hi, lo, 0x60, 128, 0x61, ah, al, 0x5f, 0x19, 0xfa,
                        ];
                    }
                    Closed(address) => {
                        self.store_words(id, &args, 0, ops);
                        let (bytes, kind) = closed_call(address, args.len());
                        // As for open calls, charge input-dependent work in the execution profile.
                        let words = args.len() as u32;
                        let work = match address {
                            1 => 3000,
                            2 => 60 + 12 * words,
                            3 => 600 + 120 * words,
                            4 => 15 + 3 * words,
                            6 => 150,
                            7 => 6000,
                            8 => 45000 + 34000 * (words / 6),
                            256 => 6900,
                            _ => 0,
                        };
                        self.emit(ops, &[], false, false, r, 0, 151 + work, None);
                        let op = ops.last_mut().unwrap();
                        op.tail = bytes;
                        op.relocate(kind, 0, op.tail.len());
                    }
                    Finish | Carry | Check | Panic(_) | Refuse(_) => {
                        self.emit(ops, &args, false, false, matches!(op, Finish | Carry).then_some(id as u32), 0, 0, None);
                        ops.last_mut().unwrap().tail.clear();
                    }
                }
                let region = self.regions.get(id).copied().unwrap_or(0);
                if op.forgets() {
                    self.held.remove(&region);
                }
                if let (Data(_), Some(held)) = (op, self.held.get_mut(&region)) {
                    held.iter_mut().take(32).for_each(|byte| *byte = None);
                }
                if let Some(at) = op.result_at(xs.words().len()) {
                    let held = self.held.entry(region).or_default();
                    held.resize(held.len().max(at + 32), None);
                    (0..32).for_each(|j| held[at + j] = Some((id as u32, j as u8)));
                }
            }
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
                    if self.ordered {
                        self.store_words(id, &words[i..=i], at, ops);
                    } else if from == 0
                        || !matches!(self.low.ops[words[i] as usize], LOp::Num(_))
                        || !self.seeded.contains(&(words[i], at))
                    {
                        self.emit(
                            ops,
                            &[words[i]],
                            false,
                            false,
                            None,
                            0x52,
                            3,
                            Some(U256::from(at)),
                        );
                    }
                }
                self.stores.insert(id, (first, ops.len() - first));
                let mut tail = push_bytes(U256::from(MemoryMap::words(count as usize)));
                tail.extend(push_bytes(U256::from(from)));
                tail.push(0x20);
                ops.push(Op {
                    req: vec![],
                    imms: vec![],
                    commutes: false,
                    result: r,
                    tail,
                    gas: 35 + 6 * count as u32 + u32::from(from > 0),
                    wit: None,
                    places: vec![],
                    more: vec![],
                    traits: None,
                    call: None,
                });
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
                ops.push(Op {
                    req: vec![],
                    imms: vec![],
                    commutes: false,
                    result: r,
                    tail: vec![0x60, 0x40, 0x5f, 0x20],
                    gas: 47,
                    wit: None,
                    places: vec![],
                    more: vec![],
                    traits: None,
                    call: None,
                });
            }
            LOp::Size => ops.push(Op {
                req: vec![],
                imms: vec![],
                commutes: false,
                result: r,
                tail: vec![0x36],
                gas: 2,
                wit: None,
                places: vec![],
                more: vec![],
                traits: None,
                call: None,
            }),
            LOp::Value => ops.push(Op {
                req: vec![],
                imms: vec![],
                commutes: false,
                result: r,
                tail: vec![0x34],
                gas: 2,
                wit: None,
                places: vec![],
                more: vec![],
                traits: None,
                call: None,
            }),
            // The counter under another name: no instruction.
            LOp::Turns => ops.push(Op {
                req: vec![self.ptr],
                imms: vec![],
                commutes: false,
                result: r,
                tail: vec![],
                gas: 0,
                wit: None,
                places: vec![],
                more: vec![],
                traits: None,
                call: None,
            }),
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
                ops.push(Op {
                    req: vec![self.ptr],
                    imms: vec![],
                    commutes: false,
                    result: r,
                    tail,
                    gas: 21,
                    wit: None,
                    places: vec![],
                    more: vec![],
                    traits: None,
                    call: None,
                });
            }
            LOp::Shr(k, a) => self.emit(ops, &[a], false, false, r, 0x1c, 3, Some(U256::from(k))),
            // In an ordered frame the source's order, which `Options::either`
            // lets go.
            LOp::Eq(a, b) if self.ordered => self.emit(ops, &[b, a], false, true, r, 0x14, 3, None),
            LOp::WAdd(a, b) if self.ordered => self.emit(ops, &[b, a], false, true, r, 0x01, 3, None),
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
                if test {
                    tail.push(0x02);
                }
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
                ops.push(Op {
                    req: vec![],
                    imms: vec![],
                    commutes: false,
                    result: r,
                    tail: push_bytes(U256::from(self.array_base)),
                    gas: 3,
                    wit: None,
                    places: vec![],
                    more: vec![],
                    traits: None,
                    call: None,
                });
            }
            // Where the array before it ends, under another name.
            LOp::Base(Some(end)) => {
                self.emit(ops, &[end], false, false, r, 0, 0, None);
                ops.last_mut().expect("just pushed").tail.clear();
            }
            LOp::Pre(addr, _, data, xs, (base, clear)) => {
                // Schedule the status and every requested word as one operation.
                // The witness names the status first, then words in stack order.
                let projection = |lane| {
                    self.low
                        .ops
                        .iter()
                        .position(|&op| op == LOp::Pre(addr, lane, data, xs, (base, clear)))
                };
                let (ok, val) = (projection(1), projection(0));
                let lanes: Vec<_> = (2..=9)
                    .filter_map(|lane| projection(lane).map(|v| (v as u32, lane - 2)))
                    .collect();
                if !ok.is_some_and(|x| self.pairs.contains_key(&(x as u32))) {
                    let words = xs.words();
                    let args = words
                        .iter()
                        .copied()
                        .rev()
                        .chain([base])
                        .collect::<Vec<_>>();
                    if let Some(&(_, last)) = lanes.last() {
                        let flag = ok.ok_or("wide precompile needs a status")? as u32;
                        if val.is_some() || clear {
                            return Err("invalid wide precompile output layout".into());
                        }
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
                            if clear {
                                tail.extend([0x90, 0x81]);
                            }
                            // d n -> d+32 n d 32 d. Clear the whole output first.
                            tail.extend([
                                0x5f, 0x81, 0x52, 0x90, 0x60, 32, 0x82, 0x90, 0x91, 0x81, 0x60, 32,
                                0x01,
                            ]);
                        }
                        tail.extend(push_bytes(U256::from(addr)));
                        tail.extend([0x5f, 0x19, 0xfa, 0x90, 0x51, 0x90]);
                        let mut gas = crate::lower::pre_cost(data, words.len() as u32, clear);
                        if clear {
                            let count = words.len() as u32 + 1;
                            tail.extend(push_bytes(U256::from(MemoryMap::words(count as usize))));
                            tail.extend([0x5f, 0x19, 0x84, 0x39, 0x91, 0x50, 0x90]);
                        }
                        if ok.is_none() {
                            tail.push(0x50);
                            gas += 2;
                        }
                        if val.is_none() {
                            tail.extend([0x90, 0x50]);
                            gas += 5;
                        }
                        self.emit(
                            ops,
                            &args,
                            false,
                            false,
                            val.map(|v| v as u32),
                            0,
                            gas,
                            None,
                        );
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
                if prefix.is_some() {
                    tail.extend([0x82, 0x52]);
                } // DUP3 MSTORE
                tail.extend([0x82, 0x90, 0x82]); // DUP3 SWAP1 DUP3
                if prefix.is_some() {
                    tail.extend([0x60, 32, 0x01]);
                }
                tail.push(0x37);
                if prefix.is_some() {
                    tail.extend([0x90, 0x60, 32, 0x01, 0x90]);
                }
                tail.push(0x20);
                self.emit(
                    ops,
                    &args,
                    false,
                    false,
                    r,
                    0,
                    crate::lower::slice_cost(prefix),
                    None,
                );
                ops.last_mut().expect("just pushed").tail = tail;
            }
            LOp::HashPrefix(a, len, count) => {
                // PrefixHash.program clamps count before scaling it to bytes.
                self.emit(ops, &[a, len, count], false, false, r, 0, 70, None);
                ops.last_mut().unwrap().tail = HASH_PREFIX.to_vec();
            }
            LOp::HashWindow(a, start, count, len) => {
                // WindowHash.program, or WindowHash.direct inside the array.
                let args: Vec<_> = [count, a, start].into_iter().chain(len).collect();
                let gas = crate::lower::window_cost(len);
                self.emit(ops, &args, false, false, r, 0, gas, None);
                let mut tail = Vec::new();
                if len.is_some() {
                    tail.extend([0x81, 0x81, 0x03, 0x90, 0x82, 0x10, 0x02]); // entries left
                    tail.extend([0x91, 0x90, 0x60, 5, 0x1b, 0x01, 0x91]); // address of the first
                    tail.extend(HASH_PREFIX);
                } else {
                    tail.extend([0x60, 5, 0x1b, 0x01, 0x90, 0x60, 5, 0x1b, 0x90, 0x20]);
                }
                ops.last_mut().ok_or("missing window hash")?.tail = tail;
            }
            LOp::HashMem(a, len) => self.emit(ops, &[len, a], false, false, r, 0x20, 30, None),
            // The place on top of the offset on top of the length; then
            // the base under its new name, as after a store. Its gas
            // grows with the length, 3 a word, which the model leaves
            // to the run.
            LOp::PackLow(src, bytes, dst, w) => {
                self.emit(ops, &[dst, src, bytes], false, false, r, 0, 124, None);
                if !(1..32).contains(&w) {
                    return Err("invalid packed word width".into());
                }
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
                    0x80, 0x82, 0x52, 0x60, 5, 0x1b, 0x90, 0x60, 32, 0x01, 0x90, 0x5f, 0x19, 0x82,
                    0x39,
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
            LOp::Select(c, x, y) => {
                // c :: y :: x -> y :: x :: iszero(c) :: x -> x + (y-x)*iszero(c).
                // Keep ISZERO through ADD indivisible for Select.run.
                self.emit(ops, &[x, y, c], false, false, r, 0, 23, None);
                ops.last_mut().unwrap().tail = vec![0x15, 0x82, 0x90, 0x91, 0x03, 0x02, 0x01];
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
            if instruction.result == r || matches!(op, LOp::Effect(..)) {
                let mut traits = op.traits();
                // Only these stores target fixed whole words that checkClosed
                // or checkProbe reads from memory when it reaches the call.
                use crate::graph::Effect::{Closed, Probe};
                if matches!(op, LOp::Effect(Closed(_) | Probe(..), ..)) && instruction.tail == [0x52] {
                    traits.writes = traits.writes | MemDomain::PRECOMPILE_SCRATCH;
                }
                instruction.traits = Some(traits);
            }
        }
        // Between the start of a buffer and what takes it a word that is kept
        // in memory lies below it: its bytes may go anywhere above.
        if let Some(&super::builder::Buffer { start, first, places, .. }) = self.open.get(&id) {
            for (i, instruction) in ops[before..].iter_mut().enumerate() {
                let filled = id > first || id == first && i > 0;
                instruction.traits.get_or_insert(op.traits()).buffer = Some(crate::lower::Beneath { start: start as u32, places, filled });
            }
        }
        // It has no instruction of its own at its start.
        if let Some(&super::builder::Buffer { start, places, .. }) = self.eve.get(&id) {
            let buffer = Some(crate::lower::Beneath { start: start as u32, places, filled: false });
            let effect = matches!(op, LOp::Effect(..));
            for instruction in ops[before..].iter_mut().rev().take(if effect { 1 } else { usize::MAX }) {
                let traits = instruction.traits.get_or_insert(op.traits());
                if effect { traits.opens = buffer; } else { traits.buffer = buffer; }
            }
        }
        // The last instruction of such an effect is the one that writes.
        if matches!(op, LOp::Effect(effect, ..) if effect.forgets()) {
            if let Some(traits) = ops[before..].last_mut().and_then(|last| last.traits.as_mut()) {
                traits.writes = traits.writes | MemDomain::UNKNOWN;
            }
        }
        // The checker takes a node for each of these: an addition or a product,
        // and the reduction of a raw calldata word.
        let asks = match self.low.ops[id] {
            LOp::Effect(..) => false,
            LOp::Add(..) | LOp::AddMod(..) | LOp::MulMod(..) | LOp::Mul(..) | LOp::Shl(1, _) => {
                true
            }
            LOp::Neg(_)
            | LOp::Shr(..)
            | LOp::Eq(..)
            | LOp::Lt(..)
            | LOp::IsZero(_)
            | LOp::And(..)
            | LOp::Pick(..) => true,
            LOp::Read(_) | LOp::Size | LOp::Value | LOp::Hash(..) | LOp::HashAt(_) => true,
            LOp::WAdd(..) | LOp::WSub(..) | LOp::WMul(..) | LOp::WDiv(..) | LOp::WMod(..) => true,
            LOp::Or(..)
            | LOp::Xor(..)
            | LOp::Not(_)
            | LOp::Clz(_)
            | LOp::WShl(..)
            | LOp::WAddMod(..)
            | LOp::WMulMod(..) => true,
            LOp::ShlBy(..)
            | LOp::ShrBy(..)
            | LOp::Sar(..)
            | LOp::SDiv(..)
            | LOp::SMod(..)
            | LOp::SLt(..)
            | LOp::WExp(..) => true,
            LOp::Mod(_)
            | LOp::Byte(..)
            | LOp::Rom(..)
            | LOp::MLoad(_)
            | LOp::Select(..)
            | LOp::JoinLen(..)
            | LOp::JoinCopy(..)
            | LOp::MemCopy(..)
            | LOp::Slice(..)
            | LOp::HashPrefix(..)
            | LOp::HashWindow(..)
            | LOp::HashMem(..) => true,
            _ => false,
        };
        if asks && ops.len() > before {
            ops.last_mut().expect("just pushed").wit = r;
        }
        // A value kept in memory goes there as soon as it is computed.
        if let Some(&at) = self.spilled.get(&(id as u32)) {
            let mut tail = push_bytes(U256::from(at));
            tail.push(0x52);
            ops.push(Op {
                req: vec![id as u32],
                imms: vec![],
                commutes: false,
                result: None,
                tail,
                gas: 6,
                wit: None,
                places: vec![],
                more: vec![],
                traits: None,
                call: None,
            });
        }
        Ok(())
    }
}
