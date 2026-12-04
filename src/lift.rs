//! Bytecode -> graph, and the check that it computes the recorded kernel.
//!
//! This file shares no code with `lower` or `codegen`. It runs the bytes with
//! symbolic calldata: control flow and memory addresses must be concrete, and
//! every word derived from calldata becomes a node. The check then requires
//! that (1) no plain addition or shift can overflow, (2) every output is below
//! p, and (3) read as field operations, the outputs are the recorded terms.

use crate::graph::{FGraph, FNode};
use ruint::aliases::U256;
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum WNode {
    Input(u32),
    Const(U256),
    Add(u32, u32),
    AddMod(u32, u32),
    MulMod(u32, u32),
    /// A plain MUL: exact only where the bounds of its operands allow.
    Mul(u32, u32),
    Mod(u32),
    Shl(u32, u32),
}

#[derive(Default)]
pub struct Lifted {
    pub nodes: Vec<WNode>,
    index: HashMap<WNode, u32>,
    pub outputs: Vec<u32>,
    pub steps: usize,
    /// Result node of each ADD, MUL, ADDMOD, MULMOD and MOD on calldata-derived words, in execution order.
    pub trace: Vec<u32>,
    /// The number every ADDMOD, MULMOD and MOD of the code reduces by.
    pub modulus: U256,
}

#[derive(Clone, Copy)]
enum Word {
    Known(U256),
    Sym(u32),
}

impl Lifted {
    fn intern(&mut self, node: WNode) -> u32 {
        if let Some(&id) = self.index.get(&node) {
            return id;
        }
        let id = self.nodes.len() as u32;
        self.nodes.push(node);
        self.index.insert(node, id);
        id
    }

    fn node_of(&mut self, word: Word) -> u32 {
        match word {
            Word::Sym(id) => id,
            Word::Known(c) => self.intern(WNode::Const(c)),
        }
    }
}

fn small(word: Word, what: &str) -> Result<usize, String> {
    match word {
        Word::Known(c) if c < U256::from(1u64 << 32) => Ok(c.as_limbs()[0] as usize),
        _ => Err(format!("{what} is not a small concrete word")),
    }
}

/// Symbolically execute `code` until RETURN.
pub fn lift(code: &[u8], modulus: U256) -> Result<Lifted, String> {
    lift_from(code, None, modulus)
}

/// Symbolically execute a stack fragment: the inputs (calldata offsets) on the
/// stack with the first on top, run to the end of the code, the outputs left
/// in their place.
pub fn lift_fragment(code: &[u8], inputs: &[u32], modulus: U256) -> Result<Lifted, String> {
    lift_from(code, Some(inputs), modulus)
}

fn lift_from(code: &[u8], fragment: Option<&[u32]>, modulus: U256) -> Result<Lifted, String> {
    let mut out = Lifted { modulus, ..Lifted::default() };
    let mut stack: Vec<Word> = Vec::new();
    for &offset in fragment.unwrap_or(&[]).iter().rev() {
        let id = out.intern(WNode::Input(offset));
        stack.push(Word::Sym(id));
    }
    // Code-copied bytes, and whole words written by MSTORE (which shadow the bytes).
    let mut bytes: Vec<u8> = Vec::new();
    let mut words: HashMap<usize, Word> = HashMap::new();
    let mut jumpdests = vec![false; code.len()];
    let mut scan = 0;
    while scan < code.len() {
        let op = code[scan];
        if op == 0x5b {
            jumpdests[scan] = true;
        }
        scan += if (0x60..=0x7f).contains(&op) { op as usize - 0x5e } else { 1 };
    }

    let mut pc = 0usize;
    loop {
        out.steps += 1;
        if out.steps > 1_000_000 {
            return Err("step limit".into());
        }
        if fragment.is_some() && pc == code.len() {
            for word in stack {
                let id = out.node_of(word);
                out.outputs.push(id);
            }
            return Ok(out);
        }
        let op = *code.get(pc).ok_or("ran off the end of the code")?;
        if fragment.is_some() && matches!(op, 0x35 | 0xf3) {
            return Err(format!("opcode {op:#x} at pc {pc} is not allowed in a fragment"));
        }
        let pop = |stack: &mut Vec<Word>| stack.pop().ok_or(format!("stack underflow at pc {pc}"));
        match op {
            0x5f..=0x7f => {
                let len = op as usize - 0x5f;
                let data = code.get(pc + 1..pc + 1 + len).ok_or("truncated PUSH")?;
                stack.push(Word::Known(U256::from_be_slice(data)));
                pc += len;
            }
            0x80..=0x8f => {
                let j = op as usize - 0x7f;
                let at = stack.len().checked_sub(j).ok_or(format!("DUP{j} underflow at pc {pc}"))?;
                stack.push(stack[at]);
            }
            0x90..=0x9f => {
                let j = op as usize - 0x8f;
                let top = stack.len().checked_sub(1).ok_or("SWAP underflow")?;
                let at = top.checked_sub(j).ok_or(format!("SWAP{j} underflow at pc {pc}"))?;
                stack.swap(top, at);
            }
            0x50 => {
                pop(&mut stack)?;
            }
            0x02 => {
                let (a, b) = (pop(&mut stack)?, pop(&mut stack)?);
                stack.push(match (a, b) {
                    (Word::Known(x), Word::Known(y)) => Word::Known(x.wrapping_mul(y)),
                    _ => {
                        let (x, y) = (out.node_of(a), out.node_of(b));
                        let id = out.intern(WNode::Mul(x.min(y), x.max(y)));
                        out.trace.push(id);
                        Word::Sym(id)
                    }
                });
            }
            0x01 | 0x03 | 0x10 | 0x11 | 0x14 => {
                let (a, b) = (pop(&mut stack)?, pop(&mut stack)?);
                stack.push(match (op, a, b) {
                    (0x01, Word::Known(x), Word::Known(y)) => Word::Known(x.wrapping_add(y)),
                    (0x03, Word::Known(x), Word::Known(y)) => Word::Known(x.wrapping_sub(y)),
                    (0x10, Word::Known(x), Word::Known(y)) => Word::Known(U256::from(x < y)),
                    (0x11, Word::Known(x), Word::Known(y)) => Word::Known(U256::from(x > y)),
                    (0x14, Word::Known(x), Word::Known(y)) => Word::Known(U256::from(x == y)),
                    (0x01, _, _) => {
                        let (x, y) = (out.node_of(a), out.node_of(b));
                        let id = out.intern(WNode::Add(x.min(y), x.max(y)));
                        out.trace.push(id);
                        Word::Sym(id)
                    }
                    _ => return Err(format!("opcode {op:#x} on calldata-derived words at pc {pc}")),
                });
            }
            0x15 => match pop(&mut stack)? {
                Word::Known(x) => stack.push(Word::Known(U256::from(x.is_zero()))),
                Word::Sym(_) => return Err(format!("ISZERO on a calldata-derived word at pc {pc}")),
            },
            0x06 | 0x08 | 0x09 => {
                let a = pop(&mut stack)?;
                let b = if op == 0x06 { None } else { Some(pop(&mut stack)?) };
                match pop(&mut stack)? {
                    Word::Known(n) if n == modulus => {}
                    _ => return Err(format!("modulus is not p at pc {pc}")),
                }
                let x = out.node_of(a);
                let node = match (op, b) {
                    (0x06, _) => WNode::Mod(x),
                    (_, Some(b)) => {
                        let y = out.node_of(b);
                        let (lo, hi) = (x.min(y), x.max(y));
                        if op == 0x08 { WNode::AddMod(lo, hi) } else { WNode::MulMod(lo, hi) }
                    }
                    _ => unreachable!(),
                };
                let id = out.intern(node);
                out.trace.push(id);
                stack.push(Word::Sym(id));
            }
            0x1b => {
                let shift = small(pop(&mut stack)?, "shift amount")?;
                let value = pop(&mut stack)?;
                if shift == 0 || shift > 255 {
                    return Err(format!("shift by {shift} at pc {pc}"));
                }
                let x = out.node_of(value);
                stack.push(Word::Sym(out.intern(WNode::Shl(shift as u32, x))));
            }
            0x35 => {
                let offset = small(pop(&mut stack)?, "calldata offset")?;
                stack.push(Word::Sym(out.intern(WNode::Input(offset as u32))));
            }
            0x39 => {
                let dest = small(pop(&mut stack)?, "CODECOPY destination")?;
                let from = small(pop(&mut stack)?, "CODECOPY source")?;
                let len = small(pop(&mut stack)?, "CODECOPY length")?;
                if bytes.len() < dest + len {
                    bytes.resize(dest + len, 0);
                }
                for i in 0..len {
                    bytes[dest + i] = code.get(from + i).copied().unwrap_or(0);
                }
                words.retain(|&at, _| at + 32 <= dest || at >= dest + len);
            }
            0x51 => {
                let at = small(pop(&mut stack)?, "MLOAD offset")?;
                if let Some(&word) = words.get(&at) {
                    stack.push(word);
                } else if words.keys().any(|&w| w < at + 32 && at < w + 32) {
                    return Err(format!("MLOAD overlaps a stored word at pc {pc}"));
                } else {
                    let mut buf = [0u8; 32];
                    for (i, b) in buf.iter_mut().enumerate() {
                        *b = bytes.get(at + i).copied().unwrap_or(0);
                    }
                    stack.push(Word::Known(U256::from_be_bytes(buf)));
                }
            }
            0x52 => {
                let at = small(pop(&mut stack)?, "MSTORE offset")?;
                let value = pop(&mut stack)?;
                if words.keys().any(|&w| w != at && w < at + 32 && at < w + 32) {
                    return Err(format!("MSTORE overlaps a stored word at pc {pc}"));
                }
                words.insert(at, value);
            }
            0x56 | 0x57 => {
                let dest = small(pop(&mut stack)?, "jump target")?;
                let taken = if op == 0x56 {
                    true
                } else {
                    match pop(&mut stack)? {
                        Word::Known(c) => !c.is_zero(),
                        Word::Sym(_) => return Err(format!("branch on a calldata-derived word at pc {pc}")),
                    }
                };
                if taken {
                    if !jumpdests.get(dest).copied().unwrap_or(false) {
                        return Err(format!("jump to a non-JUMPDEST at pc {pc}"));
                    }
                    pc = dest;
                    continue;
                }
            }
            0x5b => {}
            0xf3 => {
                let at = small(pop(&mut stack)?, "RETURN offset")?;
                let len = small(pop(&mut stack)?, "RETURN length")?;
                if len % 32 != 0 {
                    return Err("RETURN length is not whole words".into());
                }
                for word in 0..len / 32 {
                    let value = *words.get(&(at + 32 * word)).ok_or("RETURN reads memory never stored by MSTORE")?;
                    let id = out.node_of(value);
                    out.outputs.push(id);
                }
                return Ok(out);
            }
            _ => return Err(format!("opcode {op:#x} at pc {pc} is outside the kernel subset")),
        }
        pc += 1;
    }
}

/// For the Lean checker: the source node each traced instruction computes.
pub fn witness(lifted: &Lifted, source: &FGraph) -> Result<Vec<u32>, String> {
    let mut unified = FGraph::over(source.modulus);
    let mut of_term: HashMap<u32, u32> = HashMap::new();
    let mut expect: Vec<u32> = Vec::with_capacity(source.nodes.len());
    for (id, node) in source.nodes.iter().enumerate() {
        let term = match *node {
            FNode::Input(i) => unified.input(i),
            FNode::Const(c) => unified.constant(c),
            FNode::Add(a, b) => unified.add(expect[a as usize], expect[b as usize]),
            FNode::Mul(a, b) => unified.mul(expect[a as usize], expect[b as usize]),
            FNode::Ite(c, x, y) => unified.ite(expect[c as usize], expect[x as usize], expect[y as usize]),
            _ => panic!("the Rust check knows field arithmetic only"),
        };
        of_term.entry(term).or_insert(id as u32);
        expect.push(term);
    }
    let mut got: Vec<u32> = Vec::with_capacity(lifted.nodes.len());
    for node in &lifted.nodes {
        got.push(match *node {
            WNode::Input(i) => unified.input(i),
            WNode::Const(c) => unified.constant(c),
            WNode::Add(a, b) | WNode::AddMod(a, b) => unified.add(got[a as usize], got[b as usize]),
            WNode::MulMod(a, b) | WNode::Mul(a, b) => unified.mul(got[a as usize], got[b as usize]),
            WNode::Mod(a) => got[a as usize],
            WNode::Shl(k, a) => (0..k).fold(got[a as usize], |x, _| unified.add(x, x)),
        });
    }
    lifted
        .trace
        .iter()
        .map(|&l| of_term.get(&got[l as usize]).copied().ok_or("an instruction computes no source node".to_string()))
        .collect()
}

/// Check that the lifted bytecode computes `outputs` of `source` on every calldata.
pub fn check(lifted: &Lifted, source: &FGraph, outputs: &[u32]) -> Result<(), String> {
    let p = source.modulus;
    if lifted.modulus != p {
        return Err("the code reduces by another modulus than the source's".into());
    }
    // (1) Bounds: plain ADD and SHL must be exact integer operations.
    let mut bound: Vec<U256> = Vec::with_capacity(lifted.nodes.len());
    for (id, node) in lifted.nodes.iter().enumerate() {
        let b = match *node {
            WNode::Input(_) => U256::MAX,
            WNode::Const(c) => c,
            WNode::AddMod(..) | WNode::MulMod(..) | WNode::Mod(_) => p - U256::from(1),
            WNode::Add(a, b) => bound[a as usize]
                .checked_add(bound[b as usize])
                .ok_or(format!("node {id}: ADD may overflow"))?,
            WNode::Mul(a, b) => bound[a as usize]
                .checked_mul(bound[b as usize])
                .ok_or(format!("node {id}: MUL may overflow"))?,
            WNode::Shl(k, a) => bound[a as usize]
                .checked_shl(k as usize)
                .ok_or(format!("node {id}: SHL may overflow"))?,
        };
        bound.push(b);
    }
    // (2) Canonical outputs.
    if lifted.outputs.len() != outputs.len() {
        return Err(format!("{} outputs, expected {}", lifted.outputs.len(), outputs.len()));
    }
    for (i, &o) in lifted.outputs.iter().enumerate() {
        if bound[o as usize] >= p {
            return Err(format!("output {i} may be at or above p"));
        }
    }
    // (3) Same field terms. Both graphs are rebuilt in one hash-consed graph, so
    // equal terms (up to operand order) get equal ids.
    let mut unified = FGraph::over(source.modulus);
    let mut expect: Vec<u32> = Vec::with_capacity(source.nodes.len());
    for node in &source.nodes {
        expect.push(match *node {
            FNode::Input(i) => unified.input(i),
            FNode::Const(c) => unified.constant(c),
            FNode::Add(a, b) => unified.add(expect[a as usize], expect[b as usize]),
            FNode::Mul(a, b) => unified.mul(expect[a as usize], expect[b as usize]),
            FNode::Ite(c, x, y) => unified.ite(expect[c as usize], expect[x as usize], expect[y as usize]),
            _ => panic!("the Rust check knows field arithmetic only"),
        });
    }
    let mut got: Vec<u32> = Vec::with_capacity(lifted.nodes.len());
    for node in &lifted.nodes {
        got.push(match *node {
            WNode::Input(i) => unified.input(i),
            WNode::Const(c) => unified.constant(c),
            WNode::Add(a, b) | WNode::AddMod(a, b) => unified.add(got[a as usize], got[b as usize]),
            WNode::MulMod(a, b) | WNode::Mul(a, b) => unified.mul(got[a as usize], got[b as usize]),
            WNode::Mod(a) => got[a as usize],
            WNode::Shl(k, a) => (0..k).fold(got[a as usize], |x, _| unified.add(x, x)),
        });
    }
    for (i, (&l, &s)) in lifted.outputs.iter().zip(outputs).enumerate() {
        if got[l as usize] != expect[s as usize] {
            return Err(format!("output {i} is not the recorded term"));
        }
    }
    Ok(())
}
