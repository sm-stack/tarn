//! The certificate of a kernel of words that was lowered from another graph
//! than the source: a second graph of the same function, written by anyone
//! and trusted for nothing. `words` cannot say what such a word is in the
//! source, since no node of the source became it. Here that is found again
//! by linear algebra modulo the kernel's modulus.
//!
//! Every value, of the source and of the kernel of words, is a sum of atoms
//! with a constant: an atom is what no sum explains, a calldata word or a
//! product of two values that are no constants. A product of the kernel of
//! words must be an atom of the source, the product of the same two sums:
//! its entry says it is that source node, and its operands are turned into
//! the source's own. Every other word is a sum of source nodes (`lin`), by
//! its instruction from the sums of what it takes. Where that sum has more
//! terms than need be, it is written again: as one source node and a
//! number where one has that value, or over the source nodes computed
//! since the last product the word depends on and before the next (a
//! stretch), found by solving for their coefficients. Of those nodes the
//! ones read past the stretch are tried first: the source goes on from
//! them, so the next sums meet them after few equations. The equations of
//! the source that turn one sum into another are found by unfolding
//! definitions from the latest node down until nothing is left.
//!
//! A sum stays of a fixed size only while each stretch of the source
//! spans what the words hold there. A word that is no sum of a stretch's
//! nodes is said over older ones and gains a term at each product it
//! takes in. Nothing here knows which kernel it reads: no matrix, no
//! round.
//!
//! The same for the body of a function (`certify_body`): its arguments are
//! the leaves, each the word it is given (`WV`), which the source reads as
//! a field element or holds as a residue within a bound, and what it
//! leaves are its results (`N`).
//!
//! Only field arithmetic in a straight line. Anything else is refused with
//! a reason, and so are a product the source does not compute (another
//! way to multiply, as Karatsuba's, is out of reach: the source has no
//! node for its products) and a product with a number that is left
//! unreduced, which no rule reads as a sum. Nothing here is checked: the
//! Lean checker reads what this writes, as it reads any certificate.

use crate::graph::{FGraph, FNode};
use ruint::aliases::U256;
use std::collections::{BTreeMap, HashMap};

/// A sum with a constant, modulo p: of atoms, or of source nodes. The terms
/// are in rising order and none is zero.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
struct Sum {
    c0: U256,
    terms: Vec<(u32, U256)>,
}

/// Arithmetic modulo p.
#[derive(Clone, Copy)]
struct Modulo(U256);

impl Modulo {
    fn neg(self, a: U256) -> U256 {
        if a.is_zero() { a } else { self.0 - a }
    }

    fn constant(self, c: U256) -> Sum {
        Sum { c0: c % self.0, terms: Vec::new() }
    }

    fn add(self, a: &Sum, b: &Sum) -> Sum {
        let mut terms = Vec::with_capacity(a.terms.len() + b.terms.len());
        let (mut i, mut j) = (0, 0);
        while i < a.terms.len() || j < b.terms.len() {
            let x = a.terms.get(i).filter(|x| b.terms.get(j).is_none_or(|y| x.0 <= y.0));
            match x {
                Some(&(at, c)) if b.terms.get(j).is_some_and(|y| y.0 == at) => {
                    let sum = c.add_mod(b.terms[j].1, self.0);
                    if !sum.is_zero() {
                        terms.push((at, sum));
                    }
                    (i, j) = (i + 1, j + 1);
                }
                Some(&term) => {
                    terms.push(term);
                    i += 1;
                }
                None => {
                    terms.push(b.terms[j]);
                    j += 1;
                }
            }
        }
        Sum { c0: a.c0.add_mod(b.c0, self.0), terms }
    }

    fn scale(self, k: U256, a: &Sum) -> Sum {
        let terms = a.terms.iter().map(|&(at, c)| (at, c.mul_mod(k, self.0))).filter(|term| !term.1.is_zero()).collect();
        Sum { c0: a.c0.mul_mod(k, self.0), terms }
    }

    fn sub(self, a: &Sum, b: &Sum) -> Sum {
        self.add(a, &self.scale(self.neg(U256::from(1) % self.0), b))
    }
}

fn single(at: u32) -> Sum {
    Sum { c0: U256::ZERO, terms: vec![(at, U256::from(1))] }
}

/// A node of the kernel of words.
#[derive(Clone, Copy)]
enum Word {
    Num(U256),
    Data(u32),
    /// An argument of the function this is the body of.
    Var(u32),
    Add(u32, u32),
    AddMod(u32, u32, u32),
    MulMod(u32, u32, u32),
    Mul(u32, u32),
    Mod(u32, u32),
    /// The first less the second: p less a word.
    Sub(u32, u32),
}

impl Word {
    fn reads(self) -> Vec<u32> {
        match self {
            Word::Num(_) | Word::Data(_) | Word::Var(_) => vec![],
            Word::Add(a, b) | Word::Mul(a, b) | Word::Mod(a, b) | Word::Sub(a, b) => vec![a, b],
            Word::AddMod(a, b, p) | Word::MulMod(a, b, p) => vec![a, b, p],
        }
    }
}

/// The nodes of a kernel of words as `words` writes them, and its outputs:
/// of a body, what it leaves.
fn parse(text: &str) -> Result<(Vec<Word>, Vec<u32>), String> {
    let (mut nodes, mut outputs) = (Vec::new(), Vec::new());
    for line in text.lines() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        let number = |at: usize| parts[at].parse::<u32>().map_err(|_| format!("the kernel of words has the line `{line}`"));
        nodes.push(match (parts[0], parts.len()) {
            ("U", 2) => Word::Num(U256::from_str_radix(parts[1], 16).map_err(|_| format!("the kernel of words has the line `{line}`"))?),
            ("W", 2) => Word::Data(number(1)?),
            ("WV", 2) => Word::Var(number(1)?),
            ("wadd", 3) => Word::Add(number(1)?, number(2)?),
            ("waddmod", 4) => Word::AddMod(number(1)?, number(2)?, number(3)?),
            ("wmulmod", 4) => Word::MulMod(number(1)?, number(2)?, number(3)?),
            ("wmul", 3) => Word::Mul(number(1)?, number(2)?),
            ("wmod", 3) => Word::Mod(number(1)?, number(2)?),
            ("wsub", 3) => Word::Sub(number(1)?, number(2)?),
            ("O" | "N", _) => {
                outputs = (1..parts.len()).map(number).collect::<Result<_, _>>()?;
                continue;
            }
            _ => return Err(format!("the kernel of words has `{line}`, which is no field arithmetic in a straight line")),
        });
    }
    Ok((nodes, outputs))
}

/// What the source computes, read for this.
struct Source<'a> {
    graph: &'a FGraph,
    field: Modulo,
    /// Each node as a sum of atoms.
    value: Vec<Sum>,
    /// Whether each node is computed from constants alone.
    constant: Vec<bool>,
    /// The source node each atom is: the first that is it.
    atoms: Vec<u32>,
    /// The atom a calldata word is, by its offset.
    data: HashMap<u32, u32>,
    /// The atom an argument is, by its number.
    vars: HashMap<u32, u32>,
    /// The atom a product is, by the sums it takes, the lesser first.
    product: HashMap<(Sum, Sum), u32>,
    /// The nodes whose sum has these terms, whatever its constant.
    alike: HashMap<Vec<(u32, U256)>, Vec<u32>>,
    /// The nodes whose latest atom is this one, in their order.
    since: Vec<Vec<u32>>,
    /// The first product after each atom's node that is an atom itself, or
    /// the number of nodes.
    until: Vec<u32>,
    /// The last node that reads each node, or itself.
    read: Vec<u32>,
}

impl<'a> Source<'a> {
    fn of(graph: &'a FGraph) -> Result<Source<'a>, String> {
        let field = Modulo(graph.modulus);
        let mut source = Source {
            graph,
            field,
            value: Vec::new(),
            constant: Vec::new(),
            atoms: Vec::new(),
            data: HashMap::new(),
            vars: HashMap::new(),
            product: HashMap::new(),
            alike: HashMap::new(),
            since: Vec::new(),
            until: Vec::new(),
            read: (0..graph.nodes.len() as u32).collect(),
        };
        let mut products = Vec::new();
        for (s, node) in graph.nodes.iter().enumerate() {
            let s = s as u32;
            node.reads().into_iter().for_each(|x| source.read[x as usize] = s);
            // An argument as the word it is has no value here: only its
            // reading as a field element has.
            let word = |x: u32| matches!(graph.nodes[x as usize], FNode::WVar(_));
            if !matches!(node, FNode::OfWord(_)) && node.reads().into_iter().any(word) {
                return Err(format!("source node {s} takes an argument as the word it is"));
            }
            let (value, constant) = match *node {
                FNode::Const(c) => (field.constant(c), true),
                FNode::WVar(_) => (Sum::default(), false),
                FNode::Var(j) => (single(source.argument(j, s)), false),
                FNode::OfWord(x) => match graph.nodes[x as usize] {
                    FNode::WVar(j) => (single(source.argument(j, s)), false),
                    ref other => return Err(format!("the source reads {other:?} as a field element, which is no field arithmetic in a straight line")),
                },
                FNode::Input(offset) => {
                    let known = source.data.get(&offset).copied();
                    let atom = known.unwrap_or_else(|| source.atom(s));
                    source.data.insert(offset, atom);
                    (single(atom), false)
                }
                FNode::Add(x, y) => (field.add(&source.value[x as usize], &source.value[y as usize]), source.constant[x as usize] && source.constant[y as usize]),
                FNode::Neg(x) => (field.scale(field.neg(U256::from(1) % field.0), &source.value[x as usize]), source.constant[x as usize]),
                FNode::Mul(x, y) => {
                    let (vx, vy) = (&source.value[x as usize], &source.value[y as usize]);
                    let constant = source.constant[x as usize] && source.constant[y as usize];
                    if vx.terms.is_empty() {
                        (field.scale(vx.c0, vy), constant)
                    } else if vy.terms.is_empty() {
                        (field.scale(vy.c0, vx), constant)
                    } else {
                        let key = if vx <= vy { (vx.clone(), vy.clone()) } else { (vy.clone(), vx.clone()) };
                        let known = source.product.get(&key).copied();
                        let atom = known.unwrap_or_else(|| {
                            products.push(s);
                            source.atom(s)
                        });
                        source.product.insert(key, atom);
                        (single(atom), false)
                    }
                }
                ref other => return Err(format!("the source has {other:?}, which is no field arithmetic in a straight line")),
            };
            if let Some(&(latest, _)) = value.terms.last() {
                source.alike.entry(value.terms.clone()).or_default().push(s);
                source.since[latest as usize].push(s);
            }
            source.value.push(value);
            source.constant.push(constant);
        }
        let end = graph.nodes.len() as u32;
        source.until = source.atoms.iter().map(|&at| products.iter().copied().find(|&product| product > at).unwrap_or(end)).collect();
        Ok(source)
    }

    fn atom(&mut self, node: u32) -> u32 {
        self.atoms.push(node);
        self.since.push(Vec::new());
        self.atoms.len() as u32 - 1
    }

    /// The atom argument `j` is: node `s`, where that is the first of it.
    fn argument(&mut self, j: u32, s: u32) -> u32 {
        let known = self.vars.get(&j).copied();
        let atom = known.unwrap_or_else(|| self.atom(s));
        self.vars.insert(j, atom);
        atom
    }

    /// The nodes computed since an atom and before the next product, in
    /// the order a sum is tried against them: those read from that product
    /// on first, which are what the source itself goes on with, so that a
    /// sum over them meets the source's next sums after few equations; then
    /// the others. The later of two comes first.
    fn stretch(&self, atom: u32) -> Vec<u32> {
        let until = self.until[atom as usize];
        let mut nodes: Vec<u32> = self.since[atom as usize].iter().copied().filter(|&s| s < until).collect();
        nodes.sort_by_key(|&s| (self.read[s as usize] < until, std::cmp::Reverse(s)));
        nodes
    }

    /// The source nodes of a sum of them, as a sum of atoms.
    fn meant(&self, sum: &Sum) -> Sum {
        sum.terms.iter().fold(self.field.constant(sum.c0), |all, &(s, c)| self.field.add(&all, &self.field.scale(c, &self.value[s as usize])))
    }

    /// Equations of the source that, added to `have`, leave `want`: each a
    /// number and a node, whose definition (`d`), value as a constant (`c`)
    /// or product with a constant (`m`) the equation is. The latest node of
    /// the difference is unfolded until nothing is left of it.
    fn equations(&self, have: &Sum, want: &Sum) -> Result<Vec<(U256, char, u32)>, String> {
        let p = self.field.0;
        let left = self.field.sub(have, want);
        let (mut c0, mut terms): (U256, BTreeMap<u32, U256>) = (left.c0, left.terms.into_iter().collect());
        let mut equations = Vec::new();
        let mut below = u32::MAX;
        while let Some((&r, &d)) = terms.range(..below).next_back() {
            below = r;
            let put = |terms: &mut BTreeMap<u32, U256>, at: u32, c: U256| {
                let sum = terms.get(&at).copied().unwrap_or_default().add_mod(c, p);
                if sum.is_zero() {
                    terms.remove(&at);
                } else {
                    terms.insert(at, sum);
                }
            };
            let kind = match self.graph.nodes[r as usize] {
                _ if self.constant[r as usize] => {
                    c0 = c0.add_mod(d.mul_mod(self.value[r as usize].c0, p), p);
                    'c'
                }
                FNode::Add(x, y) => {
                    put(&mut terms, x, d);
                    put(&mut terms, y, d);
                    'd'
                }
                FNode::Neg(x) => {
                    put(&mut terms, x, self.field.neg(d));
                    'd'
                }
                // The checker takes the first operand for the constant
                // where it is one.
                FNode::Mul(x, y) if self.constant[x as usize] => {
                    put(&mut terms, y, d.mul_mod(self.value[x as usize].c0, p));
                    'm'
                }
                FNode::Mul(x, y) if self.constant[y as usize] => {
                    put(&mut terms, x, d.mul_mod(self.value[y as usize].c0, p));
                    'm'
                }
                // An argument read as a field element is the word it is
                // given: two readings of one argument meet there.
                FNode::OfWord(x) => {
                    put(&mut terms, x, d);
                    'd'
                }
                // An atom: no equation says what it is.
                _ => continue,
            };
            terms.remove(&r);
            equations.push((self.field.neg(d), kind, r));
        }
        if !terms.is_empty() || !c0.is_zero() {
            return Err("two sums of source nodes that are the same number differ by no equations of the source".into());
        }
        Ok(equations)
    }
}

/// A row of a basis: a sum of atoms whose latest atom has the coefficient
/// one, and the sum of source nodes it is, their constants left out.
struct Row {
    atoms: Sum,
    nodes: Sum,
}

/// The source nodes a sum of atoms may be written over, reduced so that a
/// sum is tried against them by its latest atom: a row for each.
#[derive(Default)]
struct Basis {
    rows: HashMap<u32, Row>,
}

impl Basis {
    /// `atoms` less what the rows explain of it, and the source nodes that
    /// were taken off.
    fn reduce(&self, field: Modulo, mut atoms: Sum, mut nodes: Sum) -> (Sum, Sum) {
        let mut below = u32::MAX;
        while let Some(&(latest, c)) = atoms.terms.iter().rev().find(|term| term.0 < below) {
            below = latest;
            if let Some(row) = self.rows.get(&latest) {
                atoms = field.sub(&atoms, &field.scale(c, &row.atoms));
                nodes = field.sub(&nodes, &field.scale(c, &row.nodes));
            }
        }
        (atoms, nodes)
    }

    fn of(source: &Source, candidates: impl Iterator<Item = u32>) -> Basis {
        let field = source.field;
        let mut basis = Basis::default();
        for s in candidates {
            let line = Sum { c0: U256::ZERO, terms: source.value[s as usize].terms.clone() };
            let (atoms, nodes) = basis.reduce(field, line, single(s));
            let Some(&(latest, c)) = atoms.terms.last() else { continue };
            // A modulus that is no prime may have no inverse here: the
            // node is then left out.
            let Some(inverse) = c.inv_mod(field.0) else { continue };
            basis.rows.insert(latest, Row { atoms: field.scale(inverse, &atoms), nodes: field.scale(inverse, &nodes) });
        }
        basis
    }

    /// The terms of `value` as a sum of the basis's source nodes, if they are one.
    fn written(&self, field: Modulo, value: &Sum) -> Option<Sum> {
        let line = Sum { c0: U256::ZERO, terms: value.terms.clone() };
        let (left, nodes) = self.reduce(field, line, Sum::default());
        left.terms.is_empty().then(|| field.scale(field.neg(U256::from(1) % field.0), &nodes))
    }
}

/// What an entry says a word is.
#[derive(Clone)]
enum Said {
    /// This number.
    Number,
    /// This source node, by a tag of the word.
    Node(u32),
    /// This sum of source nodes.
    Sum(Sum),
}

/// The entry about a word that the entries about what reads it rest on.
#[derive(Clone)]
struct Known {
    entry: u32,
    said: Said,
    bound: U256,
    /// The word as a sum of atoms.
    value: Sum,
}

impl std::fmt::Display for Tally {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{} entries, {} of them sums of at most {} terms", self.entries, self.sums, self.widest)?;
        write!(f, " ({} written again as one node and a number, {} over the nodes between two products, {} over any since the last product)", self.as_one, self.in_stretch, self.since_product)?;
        write!(f, ", {} equations, at most {} an entry", self.equations, self.most_equations)
    }
}

/// What was written, for a build's report.
#[derive(Default)]
pub struct Tally {
    pub entries: usize,
    pub sums: usize,
    /// The most terms a sum has, and the most equations an entry adds.
    pub widest: usize,
    pub equations: usize,
    pub most_equations: usize,
    /// Sums written again: as one source node and a number, over the nodes
    /// of the stretch between two products, and over any nodes since the
    /// last product.
    pub as_one: usize,
    pub in_stretch: usize,
    pub since_product: usize,
}

struct Writer<'a> {
    source: Source<'a>,
    words: Vec<Word>,
    /// The bound of each argument, where the words are a function's body.
    head: &'a [U256],
    lines: Vec<String>,
    known: Vec<Option<Known>>,
    /// The entry that says a word is a source node, by a tag.
    tagged: HashMap<(u32, u32), u32>,
    /// The bases of the stretch after each atom, and of all since it.
    stretch: HashMap<u32, Basis>,
    after: HashMap<u32, Basis>,
    tally: Tally,
}

impl Writer<'_> {
    fn emit(&mut self, line: String) -> u32 {
        self.lines.push(line);
        self.lines.len() as u32 - 1
    }

    fn known(&self, w: u32) -> Result<&Known, String> {
        self.known[w as usize].as_ref().ok_or(format!("node {w} of the kernel of words is read before it is made"))
    }

    /// An entry about `w` as a premise of a sum: its number, the source node
    /// it is read as where it is a tag, and the sum.
    fn premise(&self, w: u32) -> Result<(String, Sum, U256), String> {
        let known = self.known(w)?;
        Ok(match &known.said {
            Said::Number => (format!("{}:0", known.entry), self.source.field.constant(known.bound), known.bound),
            Said::Node(s) => (format!("{}:{s}", known.entry), single(*s), known.bound),
            Said::Sum(sum) => (format!("{}:0", known.entry), sum.clone(), known.bound),
        })
    }

    fn equations(&mut self, have: &Sum, want: &Sum) -> Result<String, String> {
        let equations = self.source.equations(have, want)?;
        self.tally.equations += equations.len();
        self.tally.most_equations = self.tally.most_equations.max(equations.len());
        Ok(equations.iter().map(|(times, kind, r)| format!("{times:x}:{kind}:{r}")).collect::<Vec<_>>().join(" "))
    }

    /// The entry that says `w` is source node `r`, by a tag.
    fn tag(&mut self, w: u32, r: u32) -> Result<u32, String> {
        let known = self.known(w)?.clone();
        let nodes = &self.source.graph.nodes;
        // A calldata word, or an argument as a word, read at two nodes: the
        // entry is about the word.
        let same_word = |a: u32, b: u32| match (nodes[a as usize], nodes[b as usize]) {
            (FNode::Input(x), FNode::Input(y)) | (FNode::OfWord(x), FNode::OfWord(y)) => x == y,
            _ => false,
        };
        if let Said::Node(s) = known.said {
            if s == r || same_word(s, r) {
                return Ok(known.entry);
            }
        }
        if let Some(&entry) = self.tagged.get(&(w, r)) {
            return Ok(entry);
        }
        // The same argument at another node of the source: an entry of its own.
        if let Said::Node(s) = known.said {
            let again = match (nodes[s as usize], nodes[r as usize]) {
                (FNode::Var(a), FNode::Var(b)) if a == b => Some(format!("{w} val {r} {:x} |", known.bound)),
                (FNode::OfWord(x), FNode::OfWord(y)) => match (nodes[x as usize], nodes[y as usize]) {
                    (FNode::WVar(a), FNode::WVar(b)) if a == b => Some(format!("{w} is {y} |")),
                    _ => None,
                },
                _ => None,
            };
            if let Some(line) = again {
                let entry = self.emit(line);
                self.tagged.insert((w, r), entry);
                return Ok(entry);
            }
        }
        let (premise, have, bound) = self.premise(w)?;
        let from = if have == single(r) && matches!(known.said, Said::Sum(_)) {
            known.entry
        } else {
            let equations = self.equations(&have, &single(r))?;
            self.tally.sums += 1;
            self.emit(format!("{w} lin 1 | {premise} | {equations}"))
        };
        let entry = self.emit(format!("{w} val {r} {bound:x} | {from}"));
        self.tagged.insert((w, r), entry);
        Ok(entry)
    }

    /// The entry that says `p` is the modulus.
    fn modulus(&self, p: u32) -> Result<u32, String> {
        match (self.words[p as usize], self.known(p)?) {
            (Word::Num(c), known) if c == self.source.field.0 => Ok(known.entry),
            _ => Err(format!("node {p} of the kernel of words is reduced by and is not the modulus")),
        }
    }

    /// The sum to say a word is: `by`, what its instruction makes of the
    /// sums it takes, or one with fewer terms that is the same value.
    fn fewer(&mut self, value: &Sum, by: &Sum) -> Sum {
        let field = self.source.field;
        if value.terms.is_empty() {
            return field.constant(value.c0);
        }
        if by.terms.len() <= 1 {
            return by.clone();
        }
        // One source node and a number.
        if let Some(&s) = self.source.alike.get(&value.terms).and_then(|nodes| nodes.first()) {
            self.tally.as_one += 1;
            let mut one = single(s);
            one.c0 = field.sub(value, &self.source.value[s as usize]).c0;
            return one;
        }
        // The nodes computed since the latest atom of the value and before
        // the next product, the latest first; then any since that atom.
        let latest = value.terms.last().expect("a term").0;
        let source = &self.source;
        let stretch = self.stretch.entry(latest).or_insert_with(|| Basis::of(source, source.stretch(latest).into_iter()));
        let mut found = stretch.written(field, value).map(|nodes| (nodes, true));
        if found.is_none() {
            let after = self.after.entry(latest).or_insert_with(|| Basis::of(source, source.since[latest as usize].iter().rev().copied()));
            found = after.written(field, value).map(|nodes| (nodes, false));
        }
        match found {
            Some((mut nodes, near)) if nodes.terms.len() < by.terms.len() => {
                nodes.c0 = field.sub(value, &self.source.meant(&nodes)).c0;
                *if near { &mut self.tally.in_stretch } else { &mut self.tally.since_product } += 1;
                nodes
            }
            _ => by.clone(),
        }
    }

    /// The entry about node `w`, from those about what it reads.
    fn write(&mut self, w: u32) -> Result<(), String> {
        let (field, p) = (self.source.field, self.source.field.0);
        let word = self.words[w as usize];
        let value_of = |writer: &Self, x: u32| writer.known(x).map(|known| known.value.clone());
        let known = match word {
            Word::Num(c) => Known { entry: self.emit(format!("{w} lit {c:x} |")), said: Said::Number, bound: c, value: field.constant(c) },
            Word::Data(offset) => {
                let atom = *self.source.data.get(&offset).ok_or(format!("the source reads no calldata word at {offset}"))?;
                let entry = self.emit(format!("{w} word {offset} |"));
                Known { entry, said: Said::Node(self.source.atoms[atom as usize]), bound: U256::MAX, value: single(atom) }
            }
            Word::Var(j) => {
                let atom = *self.source.vars.get(&j).ok_or(format!("the source reads no argument {j}"))?;
                let s = self.source.atoms[atom as usize];
                let (entry, bound) = match self.source.graph.nodes[s as usize] {
                    // The word itself, which the source reads as a field element.
                    FNode::OfWord(x) => (self.emit(format!("{w} is {x} |")), U256::MAX),
                    _ => {
                        let bound = *self.head.get(j as usize).ok_or(format!("argument {j} of the function has no bound"))?;
                        (self.emit(format!("{w} val {s} {bound:x} |")), bound)
                    }
                };
                Known { entry, said: Said::Node(s), bound, value: single(atom) }
            }
            Word::MulMod(x, y, _) | Word::Mul(x, y) if !value_of(self, x)?.terms.is_empty() && !value_of(self, y)?.terms.is_empty() => {
                let (vx, vy) = (value_of(self, x)?, value_of(self, y)?);
                let key = if vx <= vy { (vx.clone(), vy.clone()) } else { (vy.clone(), vx.clone()) };
                let atom = *self.source.product.get(&key).ok_or(format!("node {w} of the kernel of words is a product the source does not compute"))?;
                let r = self.source.atoms[atom as usize];
                let FNode::Mul(sx, sy) = self.source.graph.nodes[r as usize] else { panic!("an atom that is no product") };
                let (sx, sy) = if self.source.value[sx as usize] == vx && self.source.value[sy as usize] == vy { (sx, sy) } else { (sy, sx) };
                let (i, j) = (self.tag(x, sx)?, self.tag(y, sy)?);
                let (entry, bound) = match word {
                    Word::MulMod(_, _, q) => {
                        let q = self.modulus(q)?;
                        (self.emit(format!("{w} val {r} {:x} | {i} {j} {q}", p - U256::from(1))), p - U256::from(1))
                    }
                    _ => {
                        // The bounds of the two tags, which a tag made from a
                        // sum has from the sum.
                        let bound = self.known(x)?.bound.checked_mul(self.known(y)?.bound).ok_or(format!("node {w} of the kernel of words is a product that may pass 2^256"))?;
                        (self.emit(format!("{w} val {r} {bound:x} | {i} {j}")), bound)
                    }
                };
                Known { entry, said: Said::Node(r), bound, value: single(atom) }
            }
            _ => {
                // A sum, by the instruction: the premises, the sum they
                // give, its bound and the value.
                let (premises, by, bound, value) = match word {
                    Word::Add(x, y) => {
                        let ((px, fx, bx), (py, fy, by)) = (self.premise(x)?, self.premise(y)?);
                        let bound = bx.checked_add(by).ok_or(format!("node {w} of the kernel of words is a sum that may pass 2^256"))?;
                        (format!("{px} {py}"), field.add(&fx, &fy), bound, field.add(&value_of(self, x)?, &value_of(self, y)?))
                    }
                    Word::AddMod(x, y, q) => {
                        let ((px, fx, _), (py, fy, _), q) = (self.premise(x)?, self.premise(y)?, self.modulus(q)?);
                        (format!("{px} {py} {q}:0"), field.add(&fx, &fy), p - U256::from(1), field.add(&value_of(self, x)?, &value_of(self, y)?))
                    }
                    // A product with a number: the number's entry first.
                    Word::MulMod(x, y, q) => {
                        let (x, y) = if value_of(self, x)?.terms.is_empty() { (x, y) } else { (y, x) };
                        let ((px, fx, _), (py, fy, _), q) = (self.premise(x)?, self.premise(y)?, self.modulus(q)?);
                        if !fx.terms.is_empty() {
                            return Err(format!("node {w} of the kernel of words multiplies by a word whose entry does not say it is a number"));
                        }
                        (format!("{px} {py} {q}:0"), field.scale(fx.c0, &fy), p - U256::from(1), field.scale(value_of(self, x)?.c0, &value_of(self, y)?))
                    }
                    Word::Mod(x, q) => {
                        let ((px, fx, _), q) = (self.premise(x)?, self.modulus(q)?);
                        (format!("{px} {q}:0"), fx, p - U256::from(1), value_of(self, x)?)
                    }
                    Word::Sub(q, x) => {
                        let ((px, fx, bx), q) = (self.premise(x)?, self.modulus(q)?);
                        if bx > p {
                            return Err(format!("node {w} of the kernel of words takes from the modulus a word that may be more"));
                        }
                        let minus = field.neg(U256::from(1) % p);
                        (format!("{q}:0 {px}"), field.scale(minus, &fx), p, field.scale(minus, &value_of(self, x)?))
                    }
                    Word::Mul(..) => return Err(format!("node {w} of the kernel of words is a product with a number that is not reduced: no rule reads it as a sum")),
                    Word::Num(_) | Word::Data(_) | Word::Var(_) => unreachable!(),
                };
                let sum = self.fewer(&value, &by);
                let equations = self.equations(&by, &sum)?;
                self.tally.sums += 1;
                self.tally.widest = self.tally.widest.max(sum.terms.len());
                let entry = self.emit(format!("{w} lin 0 | {premises} | {equations}"));
                Known { entry, said: Said::Sum(sum), bound, value }
            }
        };
        self.known[w as usize] = Some(known);
        Ok(())
    }
}

/// The certificate that the kernel of words `ir` computes `outputs` of
/// `source`, in the text `words` writes, or why none was found.
pub fn certify(source: &FGraph, outputs: &[u32], ir: &str) -> Result<(String, Tally), String> {
    // What a kernel returns is reduced.
    let most = vec![source.modulus - U256::from(1); outputs.len()];
    let (lines, paired, tally) = entries(source, outputs, ir, &[], &most)?;
    let paired: Vec<String> = paired.iter().map(u32::to_string).collect();
    Ok((format!("{}\nO {}\n", lines.join("\n"), paired.join(" ")), tally))
}

/// The same for the body of a function, whose words `ir` are: its entries
/// and the entry about each of its results, `next` in `source`. `head` is
/// the bound of each argument and `most` what each result may be at most.
pub fn certify_body(source: &FGraph, next: &[u32], ir: &str, head: &[U256], most: &[U256]) -> Result<(Vec<String>, Vec<u32>, Tally), String> {
    entries(source, next, ir, head, most)
}

/// The entries, and the entry about each output.
fn entries(source: &FGraph, outputs: &[u32], ir: &str, head: &[U256], most: &[U256]) -> Result<(Vec<String>, Vec<u32>, Tally), String> {
    let (words, made) = parse(ir)?;
    if made.len() != outputs.len() {
        return Err(format!("the kernel of words returns {} words and the source {}", made.len(), outputs.len()));
    }
    // Only what the outputs are computed from needs an entry.
    let mut needed = vec![false; words.len()];
    made.iter().for_each(|&w| needed[w as usize] = true);
    for w in (0..words.len()).rev() {
        if needed[w] {
            for x in words[w].reads() {
                if x as usize >= w {
                    return Err(format!("node {w} of the kernel of words reads a node that is not before it"));
                }
                needed[x as usize] = true;
            }
        }
    }
    let p = source.modulus;
    let mut writer = Writer {
        source: Source::of(source)?,
        known: vec![None; words.len()],
        words,
        head,
        lines: Vec::new(),
        tagged: HashMap::new(),
        stretch: HashMap::new(),
        after: HashMap::new(),
        tally: Tally::default(),
    };
    for w in (0..needed.len()).filter(|&w| needed[w]) {
        writer.write(w as u32)?;
    }
    let mut paired = Vec::new();
    for ((&o, &w), &most) in outputs.iter().zip(&made).zip(most) {
        let known = writer.known(w)?;
        if known.value != writer.source.value[o as usize] {
            return Err("what the kernel of words returns is not what the source returns: the second graph computes another function".into());
        }
        if known.bound > most {
            return Err(format!("node {w} of the kernel of words is returned and is not {}", if most < p { "reduced" } else { "within its bound" }));
        }
        paired.push(writer.tag(w, o)?);
    }
    writer.tally.entries = writer.lines.len();
    Ok((writer.lines, paired, writer.tally))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::P;

    /// `(2 * (a + b) + a)^2` for the calldata words `a` and `b`, and its
    /// output.
    fn squared() -> (FGraph, Vec<u32>) {
        let mut g = FGraph::over(P);
        let (a, b) = (g.input(4), g.input(36));
        let sum = g.add(a, b);
        let two = g.constant(U256::from(2));
        let twice = g.mul(sum, two);
        let base = g.add(twice, a);
        let square = g.mul(base, base);
        (g, vec![square])
    }

    /// A kernel of words that squares `x * a + 2 * b`.
    fn words(x: u64) -> String {
        format!("U {P:x}\nW 4\nW 36\nU {x:x}\nU 2\nwmulmod 1 3 0\nwmulmod 2 4 0\nwaddmod 5 6 0\nwmulmod 7 7 0\nO 8\n")
    }

    #[test]
    fn a_sum_computed_another_way_is_said_to_be_the_source_node() {
        // Arrange: the source adds and doubles; the words are 3a + 2b.
        let (source, outputs) = squared();

        // Act
        let (facts, tally) = certify(&source, &outputs, &words(3)).expect("a certificate");

        // Assert: the sum is the source's node 5 by the definitions of
        // nodes 5 and 2 and the product with a number that is node 4; the
        // word is then node 5, and the product the source's node 6.
        let lines: Vec<&str> = facts.lines().collect();
        assert_eq!(lines[7], "7 lin 0 | 5:0 6:0 0:0 | 1:d:5 1:m:4 2:d:2");
        assert!(lines[8].starts_with("7 val 5 ") && lines[8].ends_with("| 7"), "{facts}");
        assert!(lines[9].starts_with("8 val 6 ") && lines[9].ends_with("| 8 8 0"), "{facts}");
        assert_eq!(lines[10], "O 9");
        assert_eq!(tally.widest, 1);
    }

    #[test]
    fn a_product_the_source_does_not_compute_is_refused() {
        // Arrange: the words square 4a + 2b.
        let (source, outputs) = squared();

        // Act
        let refused = certify(&source, &outputs, &words(4));

        // Assert
        assert!(refused.is_err_and(|why| why.contains("a product the source does not compute")));
    }

    /// The same square as the body of a function of `a`, given as a word and
    /// read as a field element, and `b`, a residue.
    fn squared_body() -> (FGraph, Vec<u32>) {
        let mut g = FGraph::over(P);
        let word = g.node(FNode::WVar(0));
        let (a, b) = (g.node(FNode::OfWord(word)), g.var(1));
        let sum = g.add(a, b);
        let two = g.constant(U256::from(2));
        let twice = g.mul(sum, two);
        let base = g.add(twice, a);
        let square = g.mul(base, base);
        (g, vec![square])
    }

    /// A body of words that squares `x * a + 2 * b` of its two arguments.
    fn body_words(x: u64) -> String {
        format!("WV 0\nWV 1\nU {P:x}\nU {x:x}\nU 2\nwmulmod 0 3 2\nwmulmod 1 4 2\nwaddmod 5 6 2\nwmulmod 7 7 2\nN 8\n")
    }

    #[test]
    fn a_body_computed_another_way_has_its_arguments_for_leaves() {
        // Arrange: the first argument is any word, the second below p.
        let (source, next) = squared_body();
        let (head, most) = ([U256::MAX, P - U256::from(1)], [P - U256::from(1)]);

        // Act
        let (lines, results, tally) = certify_body(&source, &next, &body_words(3), &head, &most).expect("a certificate");

        // Assert: the word is the source's argument, which it reads as a
        // field element; the residue is its node, within its bound; and
        // the result is the source's product.
        assert_eq!(lines[0], "0 is 0 |");
        assert_eq!(lines[1], format!("1 val 2 {:x} |", P - U256::from(1)));
        let last = lines.len() - 1;
        assert!(lines[last].starts_with(&format!("8 val {} ", next[0])), "{lines:?}");
        assert_eq!(results, vec![last as u32]);
        assert_eq!(tally.widest, 1);
    }

    #[test]
    fn a_body_that_computes_another_function_is_refused() {
        // Arrange: the words square 4a + 2b.
        let (source, next) = squared_body();
        let (head, most) = ([U256::MAX, P - U256::from(1)], [P - U256::from(1)]);

        // Act
        let refused = certify_body(&source, &next, &body_words(4), &head, &most);

        // Assert
        assert!(refused.is_err_and(|why| why.contains("a product the source does not compute")));
    }

    #[test]
    fn words_that_return_another_sum_are_refused() {
        // Arrange: the source returns 2 * (a + b) + a, the words 4a + 2b.
        let (source, _) = squared();
        let words = words(4).replace("wmulmod 7 7 0\nO 8", "O 7");

        // Act
        let refused = certify(&source, &[5], &words);

        // Assert
        assert!(refused.is_err_and(|why| why.contains("computes another function")));
    }
}
