use ruint::aliases::U256;

/// Gas to deploy one byte of code under Osaka, and under Glamsterdam
/// (EIP-8037).
pub const OSAKA_BYTE: u64 = 200;
pub const GLAMSTERDAM_BYTE: u64 = 1530;

/// The instructions that leave `value` on the stack, and their gas: a PUSH of
/// it, the NOT of a PUSH, or a PUSH shifted left, whichever costs least once
/// each byte is charged Osaka's deposit over `runs` calls: at a higher price
/// bytes would be bought with the gas of every call. A value of many ones
/// or many trailing zeros takes few bytes the second or the third way.
///
/// `small`, for `opt = "size"` alone, has one form more: 2^n - 1 as the NOT of
/// ones shifted left by n, in 6 bytes and 14 gas. It is taken where it is
/// shorter, whatever the gas. By the price above it would also be taken for
/// gas at 200 runs, where each use costs 11 gas more than a PUSH. SHR would
/// save a NOT, but the checker has no rule for SHR of a literal.
pub(super) fn push_const(value: U256, runs: Option<u64>, small: bool) -> (Vec<u8>, u32) {
    let plain = |v: U256| (push_bytes(v), if v.is_zero() { 2 } else { 3 });
    // Relocatable objects minimize execution gas. Even a much shorter
    // synthesized constant needs at least one additional instruction.
    let Some(runs) = runs else {
        return plain(value);
    };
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
    let cost = |form: &(Vec<u8>, u32)| {
        form.1 as u128 * runs.max(1) as u128 + (OSAKA_BYTE * form.0.len() as u64) as u128
    };
    let best = forms.iter().map(cost).min().expect("a form");
    let best = forms
        .into_iter()
        .find(|form| cost(form) == best)
        .expect("a form");
    let bits = value.bit_len();
    if small && bits < 256 && value.count_ones() == bits && best.0.len() > 6 {
        return (vec![0x5f, 0x19, 0x60, bits as u8, 0x1b, 0x19], 14);
    }
    best
}

/// Slot tag for the k-th immediate of the operation being prepared.
pub(super) const IMM: u32 = 1 << 31;

/// ArrayJoin.selectCode is checked as one block, including the operand shuffle.
pub(super) const ARRAY_SELECT: [u8; 7] = [0x82, 0x90, 0x03, 0x90, 0x15, 0x02, 0x01];
/// PrefixHash.program is checked as one block, also at the end of
/// WindowHash.program.
pub(super) const HASH_PREFIX: [u8; 14] = [
    0x81, 0x81, 0x10, 0x90, 0x82, 0x03, 0x02, 0x90, 0x03, 0x60, 5, 0x1b, 0x90, 0x20,
];
/// PureCall.clampBytes is checked as one block, including its leading swaps.
pub(super) const CLAMP_BYTES: [u8; 14] = [
    0x91, 0x90, 0x92, 0x81, 0x81, 0x10, 0x90, 0x82, 0x03, 0x02, 0x90, 0x03, 0x91, 0x90,
];

#[derive(Clone, Hash)]
pub(super) struct Op {
    /// Required stack top, deepest first: value ids, or IMM|k for `imms[k]`.
    pub(super) req: Vec<u32>,
    pub(super) imms: Vec<U256>,
    /// The two topmost operands may come in either order.
    pub(super) commutes: bool,
    pub(super) result: Option<u32>,
    pub(super) tail: Vec<u8>,
    pub(super) gas: u32,
    /// The lowered operation this instruction computes, where the Lean checker
    /// asks which node it is.
    pub(super) wit: Option<u32>,
    /// For an immediate that is kept in memory, where: it is then loaded
    /// from there and not pushed. Shorter than `imms` where none is.
    pub(super) places: Vec<Option<usize>>,
    /// What else it leaves, above `result`, the last on top: a call leaves
    /// each of the function's results.
    pub(super) more: Vec<u32>,
    /// Keep the source effects through loop renumbering and fusion.
    /// Synthetic stack instructions have no source operation.
    pub(super) traits: Option<crate::lower::OpTraits>,
    /// For a call: the loop, of `Lowered::loops`, that is the function.
    /// Its tail ends in the return address, the entry, JUMP and the
    /// JUMPDEST it comes back to, the two addresses to be filled in.
    pub(super) call: Option<TailSite>,
}

/// A scheduled tail either transfers control to a function or contains
/// a fixed-width linker operand. The scheduler treats both as barriers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum TailSite {
    Call(u32),
    Reloc {
        kind: RelocKind,
        len: usize,
        trailing: usize,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum RelocKind {
    PackLow,
    CopyWords,
    RomTable(usize),
    /// A run of literal arguments of one closed call.
    InputRun { node: usize, first: usize, count: usize },
    ExternalRom(usize),
    SwitchTable,
    CallCopy,
    /// The internal jump skips the failure path and any facet padding.
    Closed { wide: bool, room: usize },
    /// PUSH2 of an offset past the end of the linked code.
    CodeEnd(usize),
}

impl Op {
    pub(super) fn is_call(&self) -> bool {
        matches!(self.call, Some(TailSite::Call(_)))
    }

    /// CALL, CALLCODE, DELEGATECALL or STATICCALL with all its operands on
    /// the stack: more of them than a search of the moves reaches.
    pub(super) fn is_unknown_call(&self) -> bool {
        self.req.len() >= 6 && matches!(self.tail.last(), Some(0xf1 | 0xf2 | 0xf4 | 0xfa))
    }

    /// A call or a creation of any kind.
    pub(super) fn calls_out(&self) -> bool {
        matches!(self.tail.last(), Some(0xf0 | 0xf1 | 0xf2 | 0xf4 | 0xf5 | 0xfa))
    }

    /// Whether a word spilled before it is lost: nothing is known of memory
    /// after it.
    pub(super) fn forgets(&self) -> bool {
        self.traits.is_some_and(|t| t.writes.intersects(crate::lower::MemDomain::UNKNOWN))
    }

    /// The buffer that is open where it runs.
    pub(super) fn buffer(&self) -> Option<crate::lower::Beneath> {
        self.traits.and_then(|t| t.buffer)
    }

    /// That one and the one that opens after it.
    pub(super) fn buffers(&self) -> impl Iterator<Item = crate::lower::Beneath> {
        self.traits.into_iter().flat_map(|t| [t.buffer, t.opens]).flatten()
    }

    pub(super) fn relocate(&mut self, kind: RelocKind, start: usize, len: usize) {
        self.call = Some(TailSite::Reloc {
            kind,
            len,
            trailing: self.tail.len() - start - len,
        });
    }

    pub(super) fn scratch_access(&self) -> bool {
        // Ordered effects have no scalar witness. Their memory instruction
        // is still consumed by the buffer checker and cannot be forwarded.
        if self.wit.is_some() || self.call.is_some() || self.traits.is_some_and(|t| !t.pure) {
            return false;
        }
        match self.tail.as_slice() {
            [0x51 | 0x52] => true,
            [op @ 0x5f..=0x7f, data @ .., 0x51 | 0x52] => data.len() == usize::from(op - 0x5f),
            _ => false,
        }
    }

    /// A terminal SWAP1 changes only the two consumed operands. Drop it
    /// for commutative operations or use the dual comparison. Walk instruction
    /// boundaries because a PUSH immediate can also end in 0x90.
    pub(super) fn orient(bytes: &mut Vec<u8>, commutes: bool) -> u32 {
        let [.., 0x90, op] = bytes.as_slice() else {
            return 0;
        };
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
        if pc != swap {
            return 0;
        }
        bytes.pop();
        bytes[swap] = dual;
        3
    }

    pub(super) fn values(&self) -> impl Iterator<Item = u32> + '_ {
        self.req.iter().copied().filter(|r| r & IMM == 0)
    }
}

pub(super) fn push_bytes(value: U256) -> Vec<u8> {
    let len = value.byte_len();
    let mut out = vec![0x5f + len as u8];
    out.extend_from_slice(&value.to_be_bytes::<32>()[32 - len..]);
    out
}

/// A returning buffer can become a closed account. The independence
/// check scans every instruction boundary, including behind RETURN.
pub(super) fn framed_tables(low: &crate::lower::Lowered) -> bool {
    use crate::graph::Effect::{Back, Open};
    use crate::lower::LOp::Effect;
    low.ops.iter().any(|op| matches!(op, Effect(Back, ..)))
        && low.ops.iter().any(|op| matches!(op, Effect(Open(_), ..)))
}

pub(super) fn rom_width(table: &[U256]) -> usize {
    table
        .iter()
        .map(|x| x.byte_len())
        .max()
        .unwrap_or(0)
        .next_power_of_two()
}

pub(super) fn push2(value: usize) -> Result<[u8; 3], String> {
    let [hi, lo] = u16::try_from(value)
        .map_err(|_| "offset exceeds PUSH2")?
        .to_be_bytes();
    Ok([0x61, hi, lo])
}

/// Linear plus quadratic memory expansion for `words` words.
pub(super) fn memory_gas(words: u64) -> u64 {
    3 * words + words * words / 512
}

// Pack the low w bytes of each word. The next store covers the
// preceding store’s padding. The hash excludes the final padding.
pub(super) fn pack_low(w: u8) -> [u8; 38] {
    [
        0x82,
        0x80,
        0x91,
        0x01,
        0x91,
        0x90,
        0x61,
        0,
        0,
        0x56,
        0x5b,
        0x81,
        0x51,
        0x60,
        (32 - w) * 8,
        0x1b,
        0x81,
        0x52,
        0x60,
        w,
        0x01,
        0x90,
        0x60,
        32,
        0x01,
        0x90,
        0x5b,
        0x82,
        0x81,
        0x14,
        0x15,
        0x61,
        0,
        0,
        0x57,
        0x50,
        0x50,
        0x50,
    ]
}

// The relocation records both PUSH2 sites, including the continuation.
pub(super) const CALL_COPY: [u8; 8] = [0x61, 0, 0, 0x61, 0, 0, 0x56, 0x5b];

// bytes :: source :: destination. Skip an empty range, otherwise set
// up source :: displacement :: limit for WordCopy.back. Leave destination.
pub(super) const COPY_WORDS: [u8; 41] = [
    0x80, 0x61, 0, 0, 0x57, 0x50, 0x50, 0x61, 0, 0, 0x56, 0x5b, 0x81, 0x01, 0x81, 0x83, 0x03, 0x90,
    0x91, 0x5b, 0x80, 0x51, 0x82, 0x82, 0x01, 0x52, 0x60, 32, 0x01, 0x80, 0x83, 0x14, 0x15, 0x61,
    0, 0, 0x57, 0x50, 0x50, 0x50, 0x5b,
];

/// The same offsets as DAG.closedCode. Widen all five variable pushes
/// together when either the address or the input length needs two bytes.
pub(super) fn closed_call(address: u16, words: usize) -> (Vec<u8>, RelocKind) {
    let n = u16::try_from(words * 32).expect("precompile input fits PUSH2");
    let wide = address.max(n) >= 256;
    let push = |code: &mut Vec<u8>, value: u16| {
        if wide {
            code.push(0x61);
            code.extend(value.to_be_bytes());
        } else {
            code.extend([0x60, value as u8]);
        }
    };
    let mut code = vec![0x5f];
    push(&mut code, n);
    code.extend([0x52, 0x60, 32]);
    push(&mut code, n);
    push(&mut code, n);
    code.push(0x5f);
    push(&mut code, address);
    code.extend([0x5f, 0x19, 0xfa, 0x61, 0, 0, 0x57, 0x5f, 0x5f, 0xfd, 0x5b]);
    push(&mut code, n);
    code.push(0x51);
    (code, RelocKind::Closed { wide, room: 0 })
}
