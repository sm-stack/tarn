//! Runs a kernel's exported graph on one call, as `WordOp.lean` and `Kernel.lean`
//! say what it means, and tells which requirement refused it: through which
//! loops and functions, in which turn. `project/backtrace.rs` asks this once
//! for a test that failed. No optimizer pass has touched the graph, so the
//! answer does not depend on how the code was laid out.
//!
//! It computes a node only when something asks for it: a loop behind a
//! requirement that fails never runs. It covers no effect of a stateful
//! project and no node that a pass makes.
use crate::graph::{load, CallInput, FGraph, FNode, LoopSpec, Parsed, Requirement};
use ruint::aliases::U256;
use std::rc::Rc;

/// The call, and what a precompile gives on it: none where it fails.
pub struct Call<'a> {
    pub data: &'a [u8],
    pub value: U256,
    pub precompile: &'a dyn Fn(u32, &[u8]) -> Option<Vec<u8>>,
}

/// What of a unit refused: its requirement of this number, or the loop or
/// function of this number that it asks not to fail.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Asked {
    Check(usize),
    Ran(usize),
}

/// One level of the way to the requirement that failed. Unit 0 is the entry
/// and unit b+1 is body b, as in `site.rs`.
#[derive(Clone, Debug, PartialEq)]
pub struct Level {
    pub unit: usize,
    pub asked: Asked,
    /// In a loop's body, the turn that failed, from 0.
    pub turn: Option<u64>,
}

#[derive(Debug, PartialEq)]
pub struct Refused {
    pub data: Vec<u8>,
    /// From the entry down to what failed.
    pub path: Vec<Level>,
    /// The words of the last unit that were computed, by node.
    pub words: Vec<Option<U256>>,
}

#[derive(Debug, PartialEq)]
pub enum Ended {
    Returned(Vec<U256>),
    Refused(Refused),
}

/// Why there is no answer: too much to compute, or a node this does not run.
#[derive(Debug, PartialEq)]
pub struct Unknown(pub String);

type Array = Rc<Vec<U256>>;

#[derive(Clone)]
enum Value {
    Word(U256),
    Array(Array),
}

/// What a loop ends in, or a function returns.
type State = (Vec<U256>, Vec<Array>);

enum Stop {
    Refused(Refused),
    Unknown(Unknown),
}

struct Machine<'a> {
    p: &'a Parsed,
    call: &'a Call<'a>,
    /// Nodes and entries of arrays that may still be computed.
    left: u64,
}

/// A graph that runs: the values so far, and how each of its loops ended.
struct Frame<'a> {
    g: &'a FGraph,
    words: &'a [U256],
    arrays: &'a [Array],
    values: Vec<Option<Value>>,
    runs: Vec<Option<Result<State, Refused>>>,
}

impl<'a> Frame<'a> {
    fn new(g: &'a FGraph, words: &'a [U256], arrays: &'a [Array]) -> Self {
        Self { g, words, arrays, values: vec![None; g.nodes.len()], runs: (0..g.loops.len()).map(|_| None).collect() }
    }

    fn word(&self, node: u32) -> U256 {
        match &self.values[node as usize] {
            Some(Value::Word(x)) => *x,
            _ => panic!("node {node} is asked for as a word"),
        }
    }

    fn array(&self, node: u32) -> &Array {
        match &self.values[node as usize] {
            Some(Value::Array(a)) => a,
            _ => panic!("node {node} is asked for as an array"),
        }
    }

    /// A node that has to be computed before `node`. Of a choice only the
    /// side that it takes.
    fn missing(&self, node: FNode) -> Option<u32> {
        let unknown = |i: &u32| self.values[*i as usize].is_none();
        match node {
            FNode::Ite(c, x, y) | FNode::AIte(c, x, y) => {
                if unknown(&c) { return Some(c) }
                Some(if self.word(c).is_zero() { y } else { x }).filter(unknown)
            }
            FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) => {
                let spec = &self.g.loops[l as usize];
                spec.count.iter().chain(&spec.init).chain(&spec.ainit).copied().find(unknown)
            }
            node => node.reads().into_iter().find(unknown),
        }
    }
}

/// As many entries as there are of the `count` from `start` on.
fn window(a: &[U256], start: U256, count: U256) -> &[U256] {
    let near = |x| usize::try_from(x).unwrap_or(usize::MAX);
    let start = near(start).min(a.len());
    &a[start..start + near(count).min(a.len() - start)]
}

fn bytes(words: &[U256]) -> Vec<u8> {
    words.iter().flat_map(|x| x.to_be_bytes::<32>()).collect()
}

/// Runs `p`, computing at most `limit` nodes and entries of arrays.
pub fn run(p: &Parsed, call: &Call, limit: u64) -> Result<Ended, Unknown> {
    let mut machine = Machine { p, call, left: limit };
    let mut frame = Frame::new(&p.graph, &[], &[]);
    let ran: Vec<_> = p.ran.iter().map(|&(at, node, under)| (at, node, under)).collect();
    let ended = machine.ask(&mut frame, 0, None, &p.requires, &ran)
        .and_then(|()| p.outputs.iter().map(|&x| machine.word(&mut frame, x)).collect());
    match ended {
        Ok(words) => Ok(Ended::Returned(words)),
        Err(Stop::Refused(refused)) => Ok(Ended::Refused(refused)),
        Err(Stop::Unknown(why)) => Err(why),
    }
}

impl Machine<'_> {
    fn spend(&mut self, n: usize) -> Result<(), Stop> {
        self.left = self.left.checked_sub(n as u64).ok_or_else(|| Stop::Unknown(Unknown("the call computes too much to follow".into())))?;
        Ok(())
    }

    fn word(&mut self, f: &mut Frame, node: u32) -> Result<U256, Stop> {
        self.need(f, node)?;
        Ok(f.word(node))
    }

    /// Hold every requirement of a unit in order.
    fn ask(&mut self, f: &mut Frame, unit: usize, turn: Option<u64>, checks: &[Requirement], ran: &[(usize, u32, Option<u32>)]) -> Result<(), Stop> {
        for i in 0..=checks.len() {
            for &(_, node, under) in ran.iter().filter(|r| r.0 == i) {
                if let Some(under) = under {
                    if self.word(f, under)?.is_zero() { continue }
                }
                self.need(f, node)?;
                let (FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _)) = f.g.nodes[node as usize] else {
                    return Err(Stop::Unknown(Unknown("a requirement names no loop".into())));
                };
                if let Some(Err(inner)) = &mut f.runs[l as usize] {
                    let mut path = vec![Level { unit, asked: Asked::Ran(l as usize), turn }];
                    path.append(&mut inner.path);
                    return Err(Stop::Refused(Refused { data: std::mem::take(&mut inner.data), path, words: std::mem::take(&mut inner.words) }));
                }
            }
            let Some((node, data, args)) = checks.get(i) else { break };
            if self.word(f, *node)?.is_zero() {
                let mut data = data.clone();
                for &arg in args {
                    data.extend(self.word(f, arg)?.to_be_bytes::<32>());
                }
                let words = f.values.iter().map(|v| if let Some(Value::Word(x)) = v { Some(*x) } else { None }).collect();
                return Err(Stop::Refused(Refused { data, path: vec![Level { unit, asked: Asked::Check(i), turn }], words }));
            }
        }
        Ok(())
    }

    fn need(&mut self, f: &mut Frame, node: u32) -> Result<(), Stop> {
        let mut work = vec![node];
        while let Some(&at) = work.last() {
            if f.values[at as usize].is_some() {
                work.pop();
                continue;
            }
            let node = f.g.nodes[at as usize];
            match f.missing(node) {
                Some(before) => work.push(before),
                None => {
                    self.spend(1)?;
                    f.values[at as usize] = Some(self.compute(f, node)?);
                    work.pop();
                }
            }
        }
        Ok(())
    }

    fn compute(&mut self, f: &mut Frame, node: FNode) -> Result<Value, Stop> {
        let (data, modulus) = (self.call.data, f.g.modulus);
        // A choice reads one side alone, and the other may be unknown.
        if let FNode::Ite(c, x, y) = node {
            return Ok(Value::Word(f.word(if f.word(c).is_zero() { y } else { x })));
        }
        if let Some(x) = node.read(data, |i| f.word(i)).or_else(|| node.computed(modulus, |i| f.word(i))) {
            return Ok(Value::Word(x));
        }
        let param = |j: u32| f.words.get(j as usize).copied().unwrap_or_default();
        let hash = |bytes: &[u8]| Value::Word(U256::from_be_bytes(evmrun::keccak(bytes)));
        let table = |t: u32| &f.g.tables[t as usize];
        Ok(match node {
            FNode::Input(offset) => Value::Word(load(data, U256::from(offset)) % modulus),
            FNode::Value => Value::Word(self.call.value),
            FNode::WVar(j) => Value::Word(param(j)),
            FNode::Var(j) => Value::Word(param(j) % modulus),
            FNode::Pick(t, mask, j) => {
                let i = param(j) & U256::from(mask);
                Value::Word(usize::try_from(i).ok().and_then(|i| table(t).get(i)).copied().unwrap_or_default() % modulus)
            }
            FNode::AVar(j) => Value::Array(f.arrays.get(j as usize).cloned().unwrap_or_default()),
            FNode::ALit(t) => Value::Array(Rc::new(table(t).clone())),
            FNode::ANew(n, x) => {
                let n = usize::try_from(f.word(n)).unwrap_or(usize::MAX);
                self.spend(n)?;
                Value::Array(Rc::new(vec![f.word(x); n]))
            }
            FNode::ASet(a, i, x) => {
                let (mut a, x) = (f.array(a).clone(), f.word(x));
                if let Some(i) = usize::try_from(f.word(i)).ok().filter(|&i| i < a.len()) {
                    self.spend(a.len())?;
                    Rc::make_mut(&mut a)[i] = x;
                }
                Value::Array(a)
            }
            FNode::AIte(c, x, y) => Value::Array(f.array(if f.word(c).is_zero() { y } else { x }).clone()),
            FNode::ACopy(a, from) => {
                let (n, from) = (f.array(a).len(), f.word(from));
                self.spend(n)?;
                Value::Array(Rc::new((0..n).map(|i| load(data, from.wrapping_add(U256::from(32 * i)))).collect()))
            }
            FNode::AGet(a, i) => Value::Word(usize::try_from(f.word(i)).ok().and_then(|i| f.array(a).get(i)).copied().unwrap_or_default()),
            FNode::ALen(a) => Value::Word(U256::from(f.array(a).len())),
            FNode::Hash(n, xs) => hash(&bytes(&xs[..n as usize].iter().map(|&x| f.word(x)).collect::<Vec<_>>())),
            FNode::HashOf(parts) => hash(&parts.words().iter().zip(parts.cuts())
                .flat_map(|(&x, (from, n))| f.word(x).to_be_bytes::<32>()[from as usize..][..n as usize].to_vec())
                .collect::<Vec<_>>()),
            FNode::HashData(from, n, before) => {
                let mut input = before.map_or(vec![], |x| f.word(x).to_be_bytes::<32>().to_vec());
                input.extend(self.stretch(f.word(from), f.word(n))?);
                hash(&input)
            }
            FNode::HashArr(a, start, count, width) => hash(&window(f.array(a), f.word(start), f.word(count)).iter()
                .flat_map(|x| x.to_be_bytes::<32>()[32 - width as usize..].to_vec())
                .collect::<Vec<_>>()),
            FNode::Pre(address, lane, form, xs, _) => {
                let xs = xs.words();
                let input = match form {
                    CallInput::Words => bytes(&xs.iter().map(|&x| f.word(x)).collect::<Vec<_>>()),
                    CallInput::Calldata => self.stretch(f.word(xs[0]), f.word(xs[1]))?,
                    CallInput::Memory => bytes(window(f.array(xs[0]), f.word(xs[1]), f.word(xs[2]))),
                    CallInput::BytePrefix => {
                        let mut all = bytes(f.array(xs[0]));
                        all.truncate(usize::try_from(f.word(xs[1])).unwrap_or(usize::MAX));
                        all
                    }
                };
                self.spend(input.len() / 32)?;
                let output = (self.call.precompile)(address, &input);
                Value::Word(match lane {
                    1 => U256::from(output.is_some()),
                    lane => output.map_or(U256::ZERO, |bytes| load(&bytes, U256::from(32 * u32::from(lane.saturating_sub(2))))),
                })
            }
            FNode::Loop(l, j) | FNode::WLoop(l, j) | FNode::ALoop(l, j) => {
                let l = l as usize;
                if f.runs[l].is_none() {
                    f.runs[l] = Some(match self.turns(f, &f.g.loops[l]) {
                        Ok(state) => Ok(state),
                        Err(Stop::Refused(refused)) => Err(refused),
                        Err(unknown) => return Err(unknown),
                    });
                }
                // One that failed is zero and the empty array: the
                // requirement that asks for it stops the call.
                let state = f.runs[l].as_ref().and_then(|run| run.as_ref().ok());
                match node {
                    FNode::ALoop(..) => Value::Array(state.and_then(|s| s.1.get(j as usize)).cloned().unwrap_or_default()),
                    _ => Value::Word(state.and_then(|s| s.0.get(j as usize)).copied().unwrap_or_default()),
                }
            }
            other => return Err(Stop::Unknown(Unknown(format!("{other:?} is not a node of an exported kernel without effects")))),
        })
    }

    /// Bytes of the calldata, with zeros past its end.
    fn stretch(&mut self, from: U256, n: U256) -> Result<Vec<u8>, Stop> {
        let n = usize::try_from(n).unwrap_or(usize::MAX);
        self.spend(n / 32)?;
        let from = usize::try_from(from).unwrap_or(usize::MAX);
        Ok((0..n).map(|i| from.checked_add(i).and_then(|at| self.call.data.get(at)).copied().unwrap_or(0)).collect())
    }

    /// Every turn of a loop, or one run of a function.
    fn turns(&mut self, f: &Frame, spec: &LoopSpec) -> Result<State, Stop> {
        let body = &self.p.bodies[spec.body as usize];
        let ran: Vec<_> = body.ran.iter().map(|&(at, node)| (at, node, None)).collect();
        let mut words: Vec<_> = spec.init.iter().map(|&x| f.word(x)).collect();
        let mut arrays: Vec<_> = spec.ainit.iter().map(|&x| f.array(x).clone()).collect();
        let mut left = spec.count.map_or(U256::from(1), |count| f.word(count));
        let mut turn = 0;
        while !left.is_zero() {
            // The turns left follow the words of the state.
            let mut env = words.clone();
            if spec.count.is_some() {
                env.push(left);
            }
            self.spend(1)?;
            let mut inner = Frame::new(&body.graph, &env, &arrays);
            self.ask(&mut inner, spec.body as usize + 1, spec.count.map(|_| turn), &body.requires, &ran)?;
            let next = body.next.iter().map(|&x| self.word(&mut inner, x)).collect::<Result<Vec<_>, _>>()?;
            let anext = body.anext.iter().map(|&x| self.need(&mut inner, x).map(|()| inner.array(x).clone())).collect::<Result<Vec<_>, _>>()?;
            let stop = body.stop.map_or(Ok(U256::ZERO), |x| self.word(&mut inner, x))?;
            (words, arrays) = (next, anext);
            if !stop.is_zero() {
                break;
            }
            (left, turn) = (left - U256::from(1), turn + 1);
        }
        Ok((words, arrays))
    }
}
