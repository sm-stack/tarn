//! Field-level operation graph, its text form, and the recorder that builds it
//! from a kernel written in Rust.

use crate::field::{Scalar, P};
use ruint::aliases::U256;
use std::cell::RefCell;
use std::collections::HashMap;
use std::ops::{Add, Mul};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FNode {
    /// The calldata word at this byte offset, read as its residue mod p.
    Input(u32),
    Const(U256),
    Add(u32, u32),
    Mul(u32, u32),
    /// The second where the first is not zero, the third where it is.
    Ite(u32, u32, u32),
}

/// Hash-consed graph. Operands are sorted, so equal terms up to commutativity share an id.
///
/// A `faithful` graph instead keeps every node it is given, unfolded and
/// unshared, at the position it was given. The Lean checker tags a word with
/// the source node it is, so a graph read from Lean must keep the source's
/// nodes one for one.
#[derive(Default, Clone)]
pub struct FGraph {
    pub nodes: Vec<FNode>,
    index: HashMap<FNode, u32>,
    faithful: bool,
}

impl FGraph {
    fn intern(&mut self, node: FNode) -> u32 {
        if self.faithful {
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
        self.intern(FNode::Const(value % P))
    }

    pub fn add(&mut self, a: u32, b: u32) -> u32 {
        if self.faithful {
            return self.intern(FNode::Add(a.min(b), a.max(b)));
        }
        match (self.as_const(a), self.as_const(b)) {
            (Some(x), Some(y)) => return self.constant(x.add_mod(y, P)),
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
            (Some(x), Some(y)) => return self.constant(x.mul_mod(y, P)),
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

    /// Some node picks between values, so the bytecode will branch.
    pub fn branches(&self) -> bool {
        self.nodes.iter().any(|node| matches!(node, FNode::Ite(..)))
    }

    /// Value of every node for the given calldata, which reads as zeros past its end.
    pub fn eval(&self, calldata: &[u8]) -> Vec<U256> {
        let word = |offset: u32| {
            let mut bytes = [0u8; 32];
            for (i, byte) in bytes.iter_mut().enumerate() {
                *byte = calldata.get(offset as usize + i).copied().unwrap_or(0);
            }
            U256::from_be_bytes(bytes)
        };
        let mut v: Vec<U256> = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            v.push(match *node {
                FNode::Input(offset) => word(offset) % P,
                FNode::Const(c) => c,
                FNode::Add(a, b) => v[a as usize].add_mod(v[b as usize], P),
                FNode::Mul(a, b) => v[a as usize].mul_mod(v[b as usize], P),
                FNode::Ite(c, x, y) => {
                    if v[c as usize].is_zero() {
                        v[y as usize]
                    } else {
                        v[x as usize]
                    }
                }
            });
        }
        v
    }
}

/// A kernel read from its text form: one node per line (`I offset`, `C hex`,
/// `A x y`, `M x y`, `T c x y`, naming earlier lines by position), then `O` and
/// the outputs.
pub struct Parsed {
    pub graph: FGraph,
    pub outputs: Vec<u32>,
    /// Calldata offsets read, in rising order.
    pub inputs: Vec<u32>,
    /// Text position of each node here: the node's own id, as the graph is faithful.
    pub position: HashMap<u32, u32>,
}

pub fn parse(text: &str) -> Parsed {
    let mut graph = FGraph { faithful: true, ..FGraph::default() };
    let mut here: Vec<u32> = Vec::new();
    let mut position: HashMap<u32, u32> = HashMap::new();
    let mut outputs: Vec<u32> = Vec::new();
    let mut inputs: Vec<u32> = Vec::new();
    for line in text.lines() {
        let mut parts = line.split_whitespace();
        let Some(kind) = parts.next() else { continue };
        let args: Vec<&str> = parts.collect();
        let at = |i: usize| here[args[i].parse::<usize>().expect("node position")];
        let id = match kind {
            "I" => {
                let offset: u32 = args[0].parse().expect("input offset");
                if !inputs.contains(&offset) {
                    inputs.push(offset);
                }
                graph.input(offset)
            }
            "C" => graph.constant(crate::field::hex(args[0])),
            "A" => graph.add(at(0), at(1)),
            "M" => graph.mul(at(0), at(1)),
            "T" => graph.ite(at(0), at(1), at(2)),
            "O" => {
                outputs = (0..args.len()).map(at).collect();
                continue;
            }
            other => panic!("unknown node kind {other}"),
        };
        position.entry(id).or_insert(here.len() as u32);
        here.push(id);
    }
    inputs.sort();
    Parsed { graph, outputs, inputs, position }
}

impl FGraph {
    /// The text form `parse` reads.
    pub fn to_text(&self, outputs: &[u32]) -> String {
        let mut text = String::new();
        for node in &self.nodes {
            text += &match *node {
                FNode::Input(i) => format!("I {i}\n"),
                FNode::Const(c) => format!("C {c:x}\n"),
                FNode::Add(a, b) => format!("A {a} {b}\n"),
                FNode::Mul(a, b) => format!("M {a} {b}\n"),
                FNode::Ite(c, x, y) => format!("T {c} {x} {y}\n"),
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
