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
    /// Parameter `j` of the loop this graph is the body of.
    Var(u32),
    /// Component (second) of the state the graph's loop (first) ends in.
    Loop(u32, u32),
}

/// A loop of a graph: start from the nodes `init` and run body number `body`
/// as many times as the calldata word at byte offset `count` says.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LoopSpec {
    pub body: u32,
    pub count: u32,
    pub init: Vec<u32>,
}

/// A loop body: its nodes, and for each component of the state the node that
/// is its next value.
#[derive(Clone)]
pub struct Body {
    pub graph: FGraph,
    pub next: Vec<u32>,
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
    /// The loops `Loop` nodes name.
    pub loops: Vec<LoopSpec>,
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

    pub fn var(&mut self, j: u32) -> u32 {
        self.intern(FNode::Var(j))
    }

    pub fn loop_out(&mut self, spec: LoopSpec, j: u32) -> u32 {
        let at = self.loops.iter().position(|known| *known == spec).unwrap_or_else(|| {
            self.loops.push(spec);
            self.loops.len() - 1
        });
        self.intern(FNode::Loop(at as u32, j))
    }

    /// Some node branches or loops on an input, so the code is not one straight run.
    pub fn structured(&self) -> bool {
        self.nodes.iter().any(|node| matches!(node, FNode::Ite(..) | FNode::Loop(..)))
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
                FNode::Var(_) | FNode::Loop(..) => panic!("loops are not evaluated here"),
            });
        }
        v
    }
}

/// A kernel read from its text form: one node per line (`I offset`, `C hex`,
/// `A x y`, `M x y`, `T c x y`, `L body count j init...`, naming earlier lines by
/// position), then `O` and the outputs. Loop bodies come first, each from a
/// `B` line to an `N next...` line, with `V j` for its parameters.
pub struct Parsed {
    pub graph: FGraph,
    pub outputs: Vec<u32>,
    /// Calldata offsets read, in rising order.
    pub inputs: Vec<u32>,
    /// Text position of each node here: the node's own id, as the graph is faithful.
    pub position: HashMap<u32, u32>,
    pub bodies: Vec<Body>,
}

pub fn parse(text: &str) -> Parsed {
    let faithful = || FGraph { faithful: true, ..FGraph::default() };
    let mut graph = faithful();
    let mut here: Vec<u32> = Vec::new();
    let mut position: HashMap<u32, u32> = HashMap::new();
    let mut outputs: Vec<u32> = Vec::new();
    let mut inputs: Vec<u32> = Vec::new();
    let mut bodies: Vec<Body> = Vec::new();
    // The kernel's own graph and positions, set aside while a body is read.
    let mut outer: Option<(FGraph, Vec<u32>)> = None;
    for line in text.lines() {
        let mut parts = line.split_whitespace();
        let Some(kind) = parts.next() else { continue };
        let args: Vec<&str> = parts.collect();
        let number = |i: usize| args[i].parse::<u32>().expect("number");
        let at = |i: usize| here[number(i) as usize];
        let id = match kind {
            "B" => {
                outer = Some((std::mem::replace(&mut graph, faithful()), std::mem::take(&mut here)));
                continue;
            }
            "N" => {
                let next = (0..args.len()).map(at).collect();
                let (kernel, positions) = outer.take().expect("N without B");
                bodies.push(Body { graph: std::mem::replace(&mut graph, kernel), next });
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
            "L" => {
                let init = (3..args.len()).map(at).collect();
                graph.loop_out(LoopSpec { body: number(0), count: number(1), init }, number(2))
            }
            "O" => {
                outputs = (0..args.len()).map(at).collect();
                continue;
            }
            other => panic!("unknown node kind {other}"),
        };
        if outer.is_none() {
            position.entry(id).or_insert(here.len() as u32);
        }
        here.push(id);
    }
    inputs.sort();
    Parsed { graph, outputs, inputs, position, bodies }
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
                FNode::Var(j) => format!("V {j}\n"),
                FNode::Loop(l, j) => {
                    let spec = &self.loops[l as usize];
                    let init: Vec<String> = spec.init.iter().map(|i| i.to_string()).collect();
                    format!("L {} {} {j} {}\n", spec.body, spec.count, init.join(" "))
                }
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
