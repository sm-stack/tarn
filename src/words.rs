//! The kernel of words a lowered kernel is, and the certificate that it
//! computes the source.
//!
//! The source is kept node for node. The optimizer lowers a copy of it with
//! equal nodes shared and constants folded (`FGraph::shared`), so several
//! source nodes may be one node of the kernel of words: each then has an
//! entry of its own about that node. Where the copy folded a node away, its
//! entry is a sum of source nodes (`lin`), turned back into the node by the
//! equations of the source that the fold used.
//!
//! A body, of a loop or of a function, is written once under its number
//! (`lower::Numbering`), after the bodies it names; a function called from
//! several places is one body. A function's certificate has the bounds of
//! its arguments and, on an `R` line, of its results.
//!
//! A function's body may be lowered from a second graph of the function,
//! a hint, and not from the source's own (`Shared::with_hint`): no node of
//! the source became a word of it, and its certificate is `hint.rs`'s.
//!
//! A kernel that keeps arrays is lowered with them as memory
//! (`arrays::flatten`), and its text here is of that: `mload`, `mstore`,
//! `base` and `hashmem` lines. It has no certificate: its checks are of
//! the code against the copy that keeps the arrays and of that copy
//! against the kernel (`GenArr.lean`), from the lines that say what each
//! position is in the copy (`array_lines`), where each node went
//! (`map_lines`) and the bounds of what is laid with no test.
//!
//! Nothing here is checked: the Lean checker reads what this writes.

use crate::arrays;
use crate::graph::{Requirement, hashed, Body, FGraph, FNode};
use crate::hint;
use crate::lower::{LOp, Lowered, Numbering, Numbers};
use crate::site::{self, Site};
use ruint::aliases::U256;
use std::collections::{HashMap, HashSet};

/// Where numbers added to a word one after another are added at once
/// (`FGraph::at_once`): in the bodies of loops and functions, or in the
/// kernel's own nodes too.
#[derive(Clone, Copy, PartialEq)]
pub enum AtOnce {
    Nowhere,
    Bodies,
    Everywhere,
}

/// A kernel as the optimizer lowers it, and where each source node went.
#[derive(Clone)]
pub struct Shared {
    pub graph: FGraph,
    pub to: Vec<u32>,
    /// For each node of the copy the first that is the same source nodes'
    /// word (`first_use`), or empty where each is its own.
    pub same: Vec<u32>,
    pub outputs: Vec<u32>,
    pub requires: Vec<Requirement>,
    /// The loop bodies, and for each where its source nodes went.
    pub bodies: Vec<Body>,
    pub body_to: Vec<Vec<u32>>,
    /// The bodies that are a second graph of their function and not a copy
    /// of the source's: its nodes went nowhere.
    pub hinted: Vec<bool>,
    /// Of a copy whose arrays became memory: what each node made for one
    /// is to the checker, for the kernel and then each body.
    pub why: Vec<HashMap<u32, arrays::Why>>,
    /// The bounds of the accesses laid with no test, as lines of the facts.
    pub bounds: Vec<String>,
    /// For each loop that needs no counter, the comparison in its flat body.
    guards: HashMap<usize, u32>,
    /// And the copy with its arrays, which the lower check runs against.
    pub low: Option<Low>,
}

/// A copy of a kernel that keeps arrays before they became memory: the
/// kernel the lower check reads the code against, and the upper check
/// holds to the source. `to` is where each source node went in it
/// (`u32::MAX`: nowhere) and `flat` where each of its nodes went in the
/// copy that was lowered, for the kernel and for each body.
#[derive(Clone)]
pub struct Low {
    pub graph: FGraph,
    pub outputs: Vec<u32>,
    pub requires: Vec<Requirement>,
    pub bodies: Vec<Body>,
    pub to: Vec<u32>,
    pub body_to: Vec<Vec<u32>>,
    pub flat: Vec<u32>,
    pub body_flat: Vec<Vec<u32>>,
}

impl Shared {
    /// With `share`, equal nodes become one and constants are folded; without,
    /// the copy is the source itself. Where `fold` says, numbers added to a
    /// word one after another are added at once in either. A copy that
    /// keeps arrays is made ready for them (`arrays::tidy`) and then has
    /// them as memory; an error where that is not laid out.
    pub fn of(source: &FGraph, outputs: &[u32], bodies: &[Body], requires: &[Requirement], share: bool, fold: AtOnce) -> Result<Shared, String> {
        Self::with_stops(source, outputs, bodies, requires, share, fold, true)
    }

    /// Try the stop-only layout when enabled.
    pub fn with_stops(source: &FGraph, outputs: &[u32], bodies: &[Body], requires: &[Requirement], share: bool, fold: AtOnce, stops: bool) -> Result<Shared, String> {
        Self::with_options(source, outputs, bodies, requires, share, fold, arrays::Options { specialize: false, stops, simplify: false, satellites: false, split_reads: true, word_bounds: false, stride_bounds: false, forward: false, hot: false })
    }

    pub fn with_options(source: &FGraph, outputs: &[u32], bodies: &[Body], requires: &[Requirement], share: bool, fold: AtOnce, options: arrays::Options) -> Result<Shared, String> {
        Self::with_required(source, outputs, bodies, requires, share, fold, options, &[])
    }

    /// Required loop projections must stay live for failure ordering. They
    /// can be arrays, so keep them separate from the scalar return values.
    #[allow(clippy::too_many_arguments)]
    pub fn with_required(source: &FGraph, outputs: &[u32], bodies: &[Body], requires: &[Requirement], share: bool, fold: AtOnce, options: arrays::Options, ran: &[(usize, u32, Option<u32>)]) -> Result<Shared, String> {
        crate::verify_ir::graph(source, outputs, bodies, requires)?;
        let arrays = crate::graph::has_payloads(requires, bodies) || source.needs_regions(bodies);
        // Reject writes before tidy can eliminate an unused version.
        for (unit, g) in std::iter::once(source).chain(bodies.iter().map(|b| &b.graph)).enumerate() {
            for (id, node) in g.nodes.iter().enumerate() {
                if let FNode::ASet(a, ..) | FNode::ACopy(a, _) = *node {
                    if matches!(g.nodes[a as usize], FNode::ALit(_)) {
                        return Err(Site::node(unit, id).mark("a literal array is read-only"));
                    }
                }
            }
        }
        // The shared copy is put in order from what the kernel needs of
        // it: where each node went, and where `roots` went, the first
        // `asked` of them a turn's requirements.
        let copy = |g: &FGraph, roots: &[u32], asked: usize, fold: bool, below: &[Vec<bool>]| -> (FGraph, Vec<u32>, Vec<u32>) {
            if !share && !fold && options.hot && !arrays && g.nodes.iter().any(|n| matches!(n, FNode::WMul(..) | FNode::Eq(..))) {
                let (copy, to) = g.local_words();
                let roots = roots.iter().map(|&r| to[r as usize]).collect();
                return (copy, to, roots);
            }
            if !share && !fold {
                return (g.clone(), (0..g.nodes.len() as u32).collect::<Vec<u32>>(), roots.to_vec());
            }
            if !share {
                let (copy, to) = g.at_once(false);
                let roots = roots.iter().map(|&r| to[r as usize]).collect();
                return (copy, to, roots);
            }
            let (mut shared, mut to) = if fold { g.at_once(true) } else { g.shared() };
            let mut roots: Vec<u32> = roots.iter().map(|&r| to[r as usize]).collect();
            if arrays {
                if let Some((tidied, moved, went)) = arrays::tidy(&shared, &roots, below) {
                    (shared, roots) = (tidied, went);
                    to = to.iter().map(|&t| moved[t as usize]).collect();
                }
            }
            let (ordered, moved) = shared.ordered(&roots, &roots[..asked]);
            let through = |t: u32| if t == u32::MAX { t } else { moved[t as usize] };
            (ordered, to.iter().map(|&t| through(t)).collect(), roots.iter().map(|&r| through(r)).collect())
        };
        // Each body after those it names: which arrays it leaves as they
        // were is what the bodies and the kernel after it are tidied by.
        let mut below: Vec<Vec<bool>> = Vec::new();
        let (mut copies, mut body_to) = (Vec::new(), Vec::new());
        let counted: HashSet<u32> = bodies.iter().map(|b| &b.graph).chain([source]).flat_map(|g| &g.loops).filter(|l| arrays && l.count.is_some()).map(|l| l.body).collect();
        for (b, body) in bodies.iter().enumerate() {
            // A word that a turn leaves and no turn reads. What the loop leaves
            // of it is named by this node, so it stays.
            let left = body.graph.nodes.iter().enumerate().filter(|&(i, n)| matches!(*n, FNode::WVar(j) if counted.contains(&(b as u32)) && body.next.get(j as usize).is_some_and(|&x| x as usize != i))).map(|(i, _)| i as u32);
            // What a turn asks and its stop are kept as what it leaves is.
            let roots: Vec<u32> = body.requires.iter().map(|(r, _, _)| *r).chain(body.stop).chain(body.next.iter().copied()).chain(body.anext.iter().copied()).chain(body.ran.iter().map(|r| r.1)).chain(body.requires.iter().flat_map(|r| r.2.iter().copied())).chain(left).collect();
            // A turn that keeps arrays asks on a side of a test, where the
            // source asks: its nodes stay in the source's order.
            let asked = if body.anext.is_empty() && body.ran.is_empty() { body.requires.len() } else { 0 };
            let (graph, to, went) = copy(&body.graph, &roots, asked, fold != AtOnce::Nowhere, &below);
            let mut went = went.into_iter();
            let mut root = || went.next().ok_or("missing body root");
            let requires = body.requires.iter().map(|(_, data, args)| Ok((root()?, data.clone(), args.iter().map(|&i| to[i as usize]).collect()))).collect::<Result<_, String>>()?;
            let stop = body.stop.map(|_| root()).transpose()?;
            let next = body.next.iter().map(|_| root()).collect::<Result<_, _>>()?;
            let ran: Vec<_> = body.ran.iter().map(|&(i, r)| (i, to[r as usize])).collect();
            if ran.iter().any(|&(_, r)| !matches!(graph.nodes.get(r as usize),
                Some(FNode::Loop(..) | FNode::WLoop(..) | FNode::ALoop(..)))) {
                return Err("a nested failure must name a loop projection".into());
            }
            let copied = Body { next, anext: went.take(body.anext.len()).collect(), requires, ran, stop, graph, residues: body.residues.clone() };
            below.push(if arrays { arrays::carried(&copied, &below) } else { Vec::new() });
            copies.push(copied);
            body_to.push(to);
        }
        if ran.iter().any(|&(_, id, _)| id as usize >= source.nodes.len()) {
            return Err("failure requirement has no node".into());
        }
        let roots: Vec<u32> = requires.iter().map(|(r, _, _)| *r).chain(outputs.iter().copied()).chain(ran.iter().map(|r| r.1)).chain(requires.iter().flat_map(|r| r.2.iter().copied())).collect();
        let (mut graph, mut to, mut went) = copy(source, &roots, 0, fold == AtOnce::Everywhere, &below);
        if let Some((placed, moved)) = graph.before_forks() {
            let through = |t: u32| if t == u32::MAX { t } else { moved[t as usize] };
            (to, went) = (to.iter().map(|&t| through(t)).collect(), went.iter().map(|&r| through(r)).collect());
            graph = placed;
        }
        // A loop that fills a new array from the call's data is one node.
        if let Some((copied, moved)) = (arrays && share).then(|| arrays::copies_with(&graph, &copies, options.simplify)).flatten() {
            let through = |t: u32| if t == u32::MAX { t } else { moved[t as usize] };
            (to, went) = (to.iter().map(|&t| through(t)).collect(), went.iter().map(|&r| through(r)).collect());
            graph = copied;
        }
        let requires: Vec<Requirement> = requires.iter().zip(&went).map(|((_, data, args), &r)| (r, data.clone(), args.iter().map(|&i| to[i as usize]).collect())).collect();
        let copy = Shared { outputs: went[requires.len()..requires.len()+outputs.len()].to_vec(), requires, graph, to, same: Vec::new(), hinted: vec![false; copies.len()], bodies: copies, body_to, why: Vec::new(), bounds: Vec::new(), guards: HashMap::new(), low: None };
        // A place in the copy, as one of the source: the first node of the
        // same kind that became it, or else the first of any.
        let graphs: Vec<&FGraph> = std::iter::once(source).chain(bodies.iter().map(|b| &b.graph)).collect();
        let places: Vec<Vec<u32>> = std::iter::once(&copy.to).chain(&copy.body_to).cloned().collect();
        let kinds: Vec<Vec<_>> = std::iter::once(&copy.graph).chain(copy.bodies.iter().map(|b| &b.graph))
            .map(|g| g.nodes.iter().map(std::mem::discriminant).collect()).collect();
        let in_source = |why: String| site::renumber(&why, |unit, node| {
            let mut from = places.get(unit)?.iter().enumerate().filter(|&(_, &to)| to as usize == node).map(|(s, _)| s);
            let kind = kinds[unit].get(node)?;
            from.clone().find(|&s| std::mem::discriminant(&graphs[unit].nodes[s]) == *kind).or_else(|| from.next())
        });
        if crate::verify_ir::enabled() {
            crate::verify_ir::graph(&copy.graph, &copy.outputs, &copy.bodies, &copy.requires).map_err(in_source)?;
        }
        let flat = copy.flat(options).map_err(in_source)?;
        if crate::verify_ir::enabled() && flat.low.is_some() {
            crate::verify_ir::graph(&flat.graph, &flat.outputs, &flat.bodies, &flat.requires)
                .map_err(|why| site::renumber(&why, |_, _| None))?;
        }
        Ok(flat)
    }

    /// The shared copy of a kernel that keeps arrays, but with each calldata
    /// word as often as the source reads it, where it is not a place in memory
    /// (`FGraph::words_apart`). The proof follows memory by its nodes, so all
    /// else that is equal has to be one.
    pub fn words_apart(source: &FGraph, outputs: &[u32], bodies: &[Body], requires: &[Requirement], options: arrays::Options, ran: &[(usize, u32, Option<u32>)]) -> Result<Shared, String> {
        let bodies: Vec<Body> = bodies.iter().map(|body| Body { graph: body.graph.words_apart(), ..body.clone() }).collect();
        Self::with_required(&source.words_apart(), outputs, &bodies, requires, true, AtOnce::Nowhere, options, ran)
    }

    /// The most calldata reads that a function of this copy has over `other`.
    pub fn more_reads(&self, other: &Shared) -> usize {
        let reads = |graph: &FGraph| graph.nodes.iter().filter(|node| matches!(node, FNode::Word(_))).count();
        let more = |(a, b): (&FGraph, &FGraph)| reads(a).saturating_sub(reads(b));
        self.bodies.iter().zip(&other.bodies).map(|(a, b)| (&a.graph, &b.graph)).chain([(&self.graph, &other.graph)]).map(more).max().unwrap_or(0)
    }

    /// An ordered frame with each word computed where it is first needed
    /// (`FGraph::first_use`, which `steady` is for), and with `share` its constants
    /// folded too. None of any other kernel. Several nodes of the copy can be one
    /// node of the source then: `same` says which.
    pub fn first_use(source: &FGraph, outputs: &[u32], requires: &[Requirement], share: bool, steady: bool) -> Option<Shared> {
        let (mut graph, mut to, mut same) = source.first_use(steady)?;
        let gone = |id: &u32| to[*id as usize] == u32::MAX;
        if outputs.iter().chain(requires.iter().flat_map(|(r, _, args)| std::iter::once(r).chain(args))).any(gone) {
            return None;
        }
        if share {
            let roots: Vec<u32> = requires.iter().map(|r| r.0).chain(outputs.iter().copied()).map(|r| to[r as usize]).collect();
            let (shared, went) = graph.shared();
            let (ordered, moved) = shared.ordered(&roots.iter().map(|&r| went[r as usize]).collect::<Vec<_>>(), &[]);
            let through = |id: u32| moved[went[id as usize] as usize];
            let mut joined: Vec<u32> = (0..ordered.nodes.len() as u32).collect();
            for (id, &first) in same.iter().enumerate() {
                crate::graph::join(&mut joined, through(id as u32), through(first));
            }
            to = to.iter().map(|&t| if t == u32::MAX { t } else { through(t) }).collect();
            (graph, same) = (ordered, joined);
        }
        if let Some((placed, moved)) = graph.before_forks() {
            let mut joined: Vec<u32> = (0..placed.nodes.len() as u32).collect();
            for (id, &first) in same.iter().enumerate() {
                crate::graph::join(&mut joined, moved[id], moved[first as usize]);
            }
            to = to.iter().map(|&t| if t == u32::MAX { t } else { moved[t as usize] }).collect();
            (graph, same) = (placed, joined);
        }
        for id in 0..same.len() {
            same[id] = same[same[id] as usize];
        }
        let to: Vec<u32> = to.into_iter().map(|t| if t == u32::MAX { t } else { same[t as usize] }).collect();
        let at = |id: &u32| to[*id as usize];
        Some(Shared {
            outputs: outputs.iter().map(at).collect(),
            requires: requires.iter().map(|(r, data, args)| (at(r), data.clone(), args.iter().map(at).collect())).collect(),
            graph, same, hinted: Vec::new(), bodies: Vec::new(), body_to: Vec::new(), why: Vec::new(), bounds: Vec::new(), guards: HashMap::new(), low: None,
            to,
        })
    }

    /// Has each operation of `low` stand for the first node that is the
    /// same word: the certificate then has them as one (`nodes`).
    pub fn gather(&self, low: &mut Lowered) {
        for id in &mut low.origin {
            *id = self.same.get(*id as usize).copied().unwrap_or(*id);
        }
    }

    /// The copy with its arrays as memory, where it has any: what is
    /// lowered then.
    fn flat(mut self, options: arrays::Options) -> Result<Shared, String> {
        if !crate::graph::has_payloads(&self.requires, &self.bodies) && !self.graph.needs_regions(&self.bodies) {
            return Ok(self);
        }
        let flat = arrays::flatten_with(&self.graph, &self.bodies, &self.requires, options)?;
        // Supply an explicit zero-initialized allocation for each join.
        // Appending witnesses keeps the source map stable. The checker
        // validates the ALen edge and the actual reserve independently.
        for (g, lowered) in std::iter::once((&mut self.graph, &flat.graph)).chain(
            self.bodies
                .iter_mut()
                .zip(&flat.bodies)
                .map(|(a, b)| (&mut a.graph, &b.graph)),
        ) {
            if crate::verify_ir::enabled() {
                crate::verify_ir::regions(g, lowered)?;
            }
            for node in &lowered.nodes {
                if let FNode::JoinLen(_, _, _, r) = *node {
                    let z = g.nodes.len() as u32;
                    g.nodes.extend([
                        FNode::Num(U256::ZERO),
                        FNode::ALen(r),
                        FNode::ANew(z + 1, z),
                    ]);
                }
            }
        }
        let through = |to: &[u32], flat: &[u32]| -> Vec<u32> { to.iter().map(|&t| if t == u32::MAX { t } else { flat[t as usize] }).collect() };
        Ok(Shared {
            outputs: through(&self.outputs, &flat.to),
            requires: self.requires.iter().map(|(r, data, args)| (flat.to[*r as usize], data.clone(), args.iter().map(|&i| flat.to[i as usize]).collect())).collect(),
            to: through(&self.to, &flat.to),
            same: Vec::new(),
            body_to: self.body_to.iter().zip(&flat.body_to).map(|(to, flat)| through(to, flat)).collect(),
            graph: flat.graph,
            bodies: flat.bodies,
            hinted: self.hinted.clone(),
            // What each node of memory is for names nodes of the copy
            // with its arrays: the lower check runs against that.
            why: flat.why,
            bounds: flat.bounds,
            guards: flat.guards,
            low: Some(Low { graph: self.graph, outputs: self.outputs, requires: self.requires, bodies: self.bodies, to: self.to, body_to: self.body_to, flat: flat.to, body_flat: flat.body_to }),
        })
    }

    /// This copy with body `number`, a function's, computed as `body` does.
    pub fn with_hint(&self, number: usize, body: Body) -> Shared {
        let mut copy = self.clone();
        copy.bodies[number] = body;
        copy.body_to[number] = Vec::new();
        copy.hinted[number] = true;
        copy
    }
}

/// Where the nodes of a body's operations went, the number of each body its
/// loops and calls name, and the same for those bodies.
#[derive(Clone, Default)]
pub struct Places {
    /// (input, shift, word number) for witness-only right shifts.
    pub shifts: Vec<(u32, u8, u32)>,
    /// The checker needs a region plan even if packing the last ROM
    /// read left no memory operation in the live graph.
    pub regions: bool,
    /// The whole state consists of word columns, with no descriptors.
    pub scalar_state: bool,
    /// For each test, its head, incremented index and witness of the second LT.
    pub feet: HashMap<u32, (usize, u32, u32)>,
    /// Witness positions of inverse tests retained only in the checked graph.
    pub inverse: HashMap<u32, u32>,
    /// Lowered shifts carrying an Off (true) or Size (false) certificate.
    pub offsets: HashMap<u32, bool>,
    /// Displacement from the array base for direct literal accesses.
    pub entries: HashMap<u32, usize>,
    /// The lowered LT that can replace the count at this loop's head.
    pub guard: Option<u32>,
    pub node: Vec<u32>,
    /// Lowered Enter operations whose destinations are local update frames.
    pub updates: HashMap<u32, usize>,
    pub number: Vec<usize>,
    pub inner: Vec<Places>,
}

/// A lowered kernel as a kernel of words, for the Lean checker.
pub struct Words {
    /// Its graph text, and the entries that say what its nodes stand for.
    /// Each loop body comes first, with the bounds of its state.
    pub graph: String,
    foot_nodes: std::ops::Range<usize>,
    pub facts: String,
    /// The node of each lowered operation. An operation that is another's
    /// word under a new name has that one's node.
    pub node: Vec<u32>,
    /// The same for the bodies, as they nest, with the number of each.
    pub places: Places,
    /// What to tell of it: the certificate of a body lowered from a hint.
    pub notes: Vec<String>,
    /// Of a kernel that keeps arrays: the copy with its arrays, as graph
    /// text (`<name>.low`). Empty of any other.
    pub low: String,
}

impl Words {
    /// Only a layout with a test at the foot reads the extra comparisons.
    /// They are the final nodes, so removing them leaves all other IDs alone.
    pub fn omit_foot_tests(&mut self) {
        self.graph.replace_range(std::mem::take(&mut self.foot_nodes), "");
        self.places.feet.clear();
    }
}

/// The copy with its arrays as the graph text `parse` reads, each body
/// first.
fn low_text(low: &Low) -> String {
    let join = |nodes: &[u32]| nodes.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(" ");
    // A graph's own lines: its nodes, without the modulus and the outputs.
    let nodes = |g: &FGraph| g.to_text(&[]).lines().filter(|line| !line.starts_with("P ") && !line.starts_with('O')).map(|line| format!("{line}\n")).collect::<String>();
    let mut text = if low.graph.modulus == crate::field::P { String::new() } else { format!("P {:x}\n", low.graph.modulus) };
    for body in &low.bodies {
        text += &format!("B\n{}", nodes(&body.graph));
        let mut reqs: Vec<_> = body.requires.iter().map(|(r, data, args)| asked(*r, data, args, |x| x)).collect();
        for &(place, r) in body.ran.iter().rev() {
            reqs.insert(place, format!("ran:{r}"));
        }
        if !reqs.is_empty() {
            text += &format!("Q {}\n", reqs.join(" "));
        }
        if let Some(stop) = body.stop {
            text += &format!("stop {stop}\n");
        }
        if !body.anext.is_empty() {
            text += &format!("AN {}\n", join(&body.anext));
        }
        text += &format!("N {}\n", join(&body.next));
    }
    text += &format!("{}O {}\n", nodes(&low.graph), join(&low.outputs));
    if !low.requires.is_empty() {
        text += &format!("Q {}\n", low.requires.iter().map(|(r, data, args)| asked(*r, data, args, |x| x)).collect::<Vec<_>>().join(" "));
    }
    text
}

/// The upper check's certificate of a kernel that keeps arrays: for the
/// kernel (unit 0) and each body `b` (unit `b + 1`) a line `M <unit>`
/// and, for each source node in order, the node of the copy it is, or
/// `-` for one the copy left out.
fn map_lines(low: &Low) -> String {
    let line = |unit: usize, to: &[u32]| format!("M {unit} {}\n", to.iter().map(|&t| if t == u32::MAX { "-".to_string() } else { t.to_string() }).collect::<Vec<_>>().join(" "));
    std::iter::once(line(0, &low.to)).chain(low.body_to.iter().enumerate().map(|(b, to)| line(b + 1, to))).collect()
}

/// The instruction of an operation on exact words, by its name in the graph
/// text, and the operations it takes.
fn exact_op(op: &LOp) -> Option<(&'static str, Vec<u32>)> {
    Some(match *op {
        LOp::Eq(a, b) => ("E", vec![a, b]),
        LOp::Lt(a, b) => ("S", vec![a, b]),
        LOp::IsZero(a) => ("Z", vec![a]),
        LOp::And(a, b) => ("D", vec![a, b]),
        LOp::WAdd(a, b) => ("wadd", vec![a, b]),
        LOp::WSub(a, b) => ("wsub", vec![a, b]),
        LOp::WMul(a, b) => ("wmul", vec![a, b]),
        LOp::WDiv(a, b) => ("wdiv", vec![a, b]),
        LOp::WMod(a, b) => ("wmod", vec![a, b]),
        LOp::Or(a, b) => ("or", vec![a, b]),
        LOp::Xor(a, b) => ("xor", vec![a, b]),
        LOp::Clz(a) => ("clz", vec![a]),
        LOp::Not(a) => ("not", vec![a]),
        LOp::ShlBy(s, a) => ("shlby", vec![s, a]),
        LOp::ShrBy(s, a) => ("shrby", vec![s, a]),
        LOp::Sar(s, a) => ("sar", vec![s, a]),
        LOp::SDiv(a, b) => ("sdiv", vec![a, b]),
        LOp::SMod(a, b) => ("smod", vec![a, b]),
        LOp::SLt(a, b) => ("slt", vec![a, b]),
        LOp::WExp(a, b) => ("wexp", vec![a, b]),
        LOp::WAddMod(a, b, m) => ("waddmod", vec![a, b, m]),
        LOp::WMulMod(a, b, m) => ("wmulmod", vec![a, b, m]),
        LOp::Read(a) | LOp::Data(a) => ("read", vec![a]),
        LOp::Byte(i, a) => ("byte", vec![i, a]),
        LOp::Effect(_, xs, prev) => ("effect", xs.words().into_iter().chain(prev).collect()),
        LOp::HashOf(parts) | LOp::HashPair(parts, ..) => ("hash", parts.words()),
        LOp::Hash(count, words) => ("keccak", hashed(count, &words).to_vec()),
        LOp::HashAt([_, _, _, _, m0, m1]) => ("keccak", vec![m0, m1]),
        LOp::Size => ("size", vec![]),
        LOp::Value => ("value", vec![]),
        LOp::MLoad(a) => ("mload", vec![a]),
        LOp::MStore(a, v, base) => ("mstore", vec![a, v, base]),
        LOp::Base(end) => ("base", end.into_iter().collect()),
        LOp::Pre(_, _, _, xs, (b, _)) => ("static", xs.words().into_iter().chain([b]).collect()),
        LOp::Slice(b, o, n, p) => ("slice", [b, o, n].into_iter().chain(p).collect()),
        LOp::HashPrefix(a, l, n) => ("hashprefix", vec![a, l, n]),
        LOp::HashWindow(a, s, n, l) => ("hashwindow", [a, s, n].into_iter().chain(l).collect()),
        LOp::HashMem(a, len) => ("hashmem", vec![a, len]),
        LOp::PackLow(a, b, c, _) => ("packlow", vec![a, b, c]),
        LOp::Reserve(a, b) => ("reserve", vec![a, b]),
        LOp::Fill(a, b, v) => ("fill", vec![a, b, v]),
        LOp::Forward(a, _) => ("forward", vec![a]),
        LOp::After(a, b) => ("after", vec![a, b]),
        LOp::JoinLen(c, x, y) => ("joinlen", vec![c, x, y]),
        LOp::JoinCopy(c, x, y, n, d) => ("joincopy", vec![c, x, y, n, d]),
        LOp::MemCopy(off, len, base) => ("memcopy", vec![off, len, base]),
        LOp::CdCopy(off, len, base) => ("cdcopy", vec![off, len, base]),
        _ => return None,
    })
}

/// The nodes a source node on exact words takes, in its instruction's order.
fn exact_args(node: &FNode) -> Result<Vec<u32>, String> {
    Ok(match *node {
        FNode::IsZero(a) | FNode::Not(a) | FNode::Clz(a) | FNode::Read(a) => vec![a],
        FNode::Size | FNode::Value => vec![],
        FNode::Hash(count, words) => hashed(count, &words).to_vec(),
        FNode::Effect(_, xs, prev) => xs.words().into_iter().chain(prev).collect(),
        FNode::HashOf(parts) => parts.words(),
        FNode::Eq(a, b)
        | FNode::Lt(a, b)
        | FNode::And(a, b)
        | FNode::WAdd(a, b)
        | FNode::WSub(a, b)
        | FNode::WMul(a, b)
        | FNode::WDiv(a, b)
        | FNode::WMod(a, b)
        | FNode::Or(a, b)
        | FNode::Xor(a, b)
        | FNode::ShlBy(a, b)
        | FNode::ShrBy(a, b)
        | FNode::Sar(a, b)
        | FNode::Byte(a, b)
        | FNode::SDiv(a, b)
        | FNode::SMod(a, b)
        | FNode::SLt(a, b)
        | FNode::WExp(a, b) => vec![a, b],
        FNode::WAddMod(a, b, m) | FNode::WMulMod(a, b, m) => vec![a, b, m],
        ref other => return Err(format!("{other:?} is not an instruction on words")),
    })
}

/// The nodes of the kernel of words, one for each lowered operation that is
/// an instruction or a leaf. A loop body, whose state has `size` components,
/// starts with them as words, then p; a kernel starts with p. Returns the
/// text and the node of each operation. With `again` an operation done again
/// on another side of a fork is the first one's node (`Shared::gather`).
fn nodes(low: &Lowered, size: u32, numbers: &Numbers, regions: bool, again: bool) -> Result<(String, Vec<u32>, Vec<(u32, u8, u32)>), String> {
    let mut graph: String = (0..size).map(|j| format!("WV {j}\n")).collect();
    graph += &format!("U {:x}\n", low.modulus);
    let mut node = vec![u32::MAX; low.ops.len()];
    // An ordered slot survives a rebind only when its witness precedes
    // that effect. Give pure expressions their earliest possible witness
    // position, without moving instructions or changing the order of
    // effects. Stable sorting keeps dependencies with the same last
    // effect in topological order.
    let mut order: Vec<usize> = (0..low.ops.len()).collect();
    if !regions && low.loops.is_empty() && low.ops.iter().any(|op| matches!(op, LOp::Effect(..))) {
        let mut after = vec![0; low.ops.len()];
        for (id, op) in low.ops.iter().enumerate() {
            after[id] = if matches!(op, LOp::Effect(..)) {
                id + 1
            } else {
                op.reads(low.word[id]).into_iter().map(|(x, _)| after[x as usize]).max().unwrap_or(0)
            };
        }
        order.sort_by_key(|&id| after[id]);
    }
    let mut next = size + 1;
    let mut results: HashMap<u32, u32> = HashMap::new();
    let mut done: HashMap<(u32, String), u32> = HashMap::new();
    for id in order {
        let (op, origin) = (&low.ops[id], low.origin[id]);
        let n = |x: u32| node[x as usize];
        let text = match *op {
            LOp::OfWord(a) => {
                node[id] = n(a);
                continue;
            }
            LOp::Var(j) => {
                node[id] = j;
                continue;
            }
            // Every component of the result, read or not: the state after
            // the loop holds them all.
            LOp::LoopOut(l, j) => {
                if !results.contains_key(&l) {
                    let lp = &low.loops[l as usize];
                    let init: Vec<String> = lp.init.iter().map(|&x| n(x).to_string()).collect();
                    results.insert(l, next);
                    let body = numbers.of[l as usize];
                    match lp.count {
                        Some(count) => {
                            for component in 0..lp.head.len() {
                                graph += &format!("WL {body} {} {component} {}\n", n(count), init.join(" "));
                                next += 1;
                            }
                        }
                        // A function's results, one node each.
                        None => {
                            for result in 0..lp.body.outputs.len() {
                                graph += &format!("wcall {body} {result} {}\n", init.join(" "));
                                next += 1;
                            }
                        }
                    }
                }
                node[id] = results[&l] + j;
                continue;
            }
            LOp::Pre(addr, status, data, xs, (base, clear)) => {
                let args = xs.words().into_iter().map(|x| format!(" {}", n(x))).collect::<String>();
                format!("static {} {} {addr} {} {}{args}", n(base), clear as u8, status, data as u8)
            }
            LOp::Rom(t, i, test, _) => format!("rom {t} {} {}", n(i), test as u8),
            // The table is read by the turns left, the parameter after the state.
            LOp::Pick(t, mask) => {
                let table: Vec<String> = low.tables[t as usize].iter().map(|entry| format!("{entry:x}")).collect();
                format!("K {mask} {size} {}", table.join(" "))
            }
            // The turns left: the parameter after the state.
            LOp::Turns => format!("WV {size}"),
            LOp::Input(o) | LOp::Word(o) => format!("W {o}"),
            LOp::Const(c) | LOp::Num(c) => format!("U {c:x}"),
            LOp::Add(a, b) => format!("wadd {} {}", n(a), n(b)),
            LOp::Shl(1, a) => format!("wadd {} {}", n(a), n(a)),
            LOp::AddMod(a, b) => format!("waddmod {} {} {size}", n(a), n(b)),
            LOp::MulMod(a, b) => format!("wmulmod {} {} {size}", n(a), n(b)),
            LOp::Mul(a, b) => format!("wmul {} {}", n(a), n(b)),
            LOp::Mod(a) => format!("wmod {} {size}", n(a)),
            LOp::Neg(a) => format!("wsub {size} {}", n(a)),
            LOp::Ite(c, x, y) | LOp::Select(c, x, y) | LOp::Sel(c, x, y) => format!("T {} {} {}", n(c), n(x), n(y)),
            LOp::Effect(op, xs, prev) => format!("effect {} {} {}", op.line(&low.tables),
                prev.map_or("-".into(), |i| n(i).to_string()),
                xs.words().iter().map(|&x| n(x).to_string()).collect::<Vec<_>>().join(" ")),
            LOp::HashOf(parts) | LOp::HashPair(parts, ..) => {
                let parts: Vec<String> = parts.words().iter().zip(parts.cuts()).map(|(&word, cut)| format!("{}:{}:{}", n(word), cut.0, cut.1)).collect();
                format!("hash {}", parts.join(" "))
            }
            ref other => {
                let (name, args) = exact_op(other).ok_or_else(|| format!("no word form for {other:?}"))?;
                let args: Vec<String> = args.iter().map(|&x| n(x).to_string()).collect();
                format!("{name} {}", args.join(" "))
            }
        };
        if let Some(&first) = done.get(&(origin, text.clone())).filter(|_| again && origin != u32::MAX) {
            node[id] = first;
            continue;
        }
        graph += &text;
        graph.push('\n');
        node[id] = next;
        done.insert((origin, text), next);
        next += 1;
    }
    let mut shifts = Vec::new();
    if !regions {
        for (x, a) in low.stride_shifts() {
            graph += &format!("U {a:x}\nshrby {next} {}\n", node[x as usize]);
            shifts.push((x, a, next + 1));
            next += 2;
        }
    }
    Ok((graph, node, shifts))
}

fn entries(shared: &Shared, unit: usize, low: &Lowered) -> HashMap<u32, usize> {
    let Some(why) = shared.why.get(unit) else { return HashMap::new() };
    low.origin.iter().enumerate().filter_map(|(i, f)| match why.get(f)? {
        arrays::Why::Direct(d) => Some((i as u32, *d)),
        _ => None,
    }).collect()
}

fn offsets(shared: &Shared, unit: usize, low: &Lowered) -> HashMap<u32, bool> {
    let Some(why) = shared.why.get(unit) else { return HashMap::new() };
    low.origin.iter().enumerate().filter_map(|(i, f)| {
        if !matches!(low.ops[i], LOp::ShlBy(..)) { return None; }
        match why.get(f)? {
            arrays::Why::Off(_) => Some((i as u32, true)),
            arrays::Why::Size(_) => Some((i as u32, false)),
            _ => None,
        }
    }).collect()
}

/// A single guarded call can jump straight to its continuation. Its
/// ISZERO may have been pruned while flattening the graph, so give it
/// a witness position after the ordinary ones. GenArr checks the node.
fn inverse_tests(shared: &Shared, unit: usize, low: &Lowered, node: &[u32], facts: &mut String) -> HashMap<u32, u32> {
    let mut inverse = HashMap::new();
    let Some(kept) = &shared.low else { return inverse };
    let (g, to) = if unit == 0 { (&kept.graph, &kept.flat) }
        else { (&kept.bodies[unit-1].graph, &kept.body_flat[unit-1]) };
    let mut pos = node.iter().copied().max().unwrap_or(0);
    for c in low.loops.iter().filter_map(|lp| lp.count) {
        if inverse.contains_key(&c) { continue; }
        let Some(x) = to.iter().position(|&v| v == low.origin[c as usize]) else { continue };
        let Some(z) = g.nodes.iter().position(|&op| op == FNode::IsZero(x as u32)) else { continue };
        pos += 1;
        *facts += &format!("A {unit} {pos} is {z}\n");
        inverse.insert(c, pos);
    }
    inverse
}

/// For each position of the lowered kernel, its witness in the copy with arrays.
fn array_lines(shared: &Shared, unit: usize, to: &[u32], low: &Lowered, node: &[u32]) -> String {
    let Some(why) = shared.why.get(unit) else { return String::new() };
    let mut lines = String::new();
    for (op, &at) in node.iter().enumerate() {
        if matches!(low.ops[op], LOp::OfWord(_)) {
            continue;
        }
        let flat = low.origin[op];
        let line = match why.get(&flat) {
            Some(arrays::Why::Inside(i, a)) => format!("inside {i} {a}"),
            Some(arrays::Why::Off(i)) => format!("off {i}"),
            Some(arrays::Why::Size(a)) => format!("size {a}"),
            Some(arrays::Why::Plain | arrays::Why::Direct(_)) => "plain".to_string(),
            Some(arrays::Why::Mask(v)) => format!("mask {v}"),
            Some(arrays::Why::Read(r)) if matches!(low.ops[op], LOp::Forward(..)) => format!("forward {r}"),
            Some(arrays::Why::Read(r)) => format!("read {r}"),
            Some(arrays::Why::Store(r)) => format!("store {r}"),
            Some(arrays::Why::Hash(r)) => format!("hash {r}"),
            Some(arrays::Why::Put(r, v)) => format!("put {r} {v}"),
            Some(arrays::Why::Copy(r)) => format!("copy {r}"),
            None => match to.iter().position(|&t| t == flat) {
                Some(kept) => format!("is {kept}"),
                None => "none".to_string(),
            },
        };
        lines += &format!("A {unit} {at} {line}\n");
    }
    lines
}

/// A source node list, the copy that was lowered, and the result.
struct Side<'a> {
    source: &'a FGraph,
    to: &'a [u32],
    shared: &'a FGraph,
    low: &'a Lowered,
    /// The node of each lowered operation.
    node: &'a [u32],
    /// The bounds of the state, if this is a loop body, and which of its
    /// components are kept as words.
    head: &'a [U256],
    words: &'a [bool],
}

/// The entries about one node list, numbered from 0, and the entry that
/// says a lowered operation stands for a source node.
struct Certificate {
    lines: Vec<String>,
    of: HashMap<(u32, u32), u32>,
    /// Of a copy that keeps arrays: there is none, and no entry is asked.
    absent: bool,
}

impl Certificate {
    fn emit(&mut self, line: String) -> u32 {
        self.lines.push(line);
        self.lines.len() as u32 - 1
    }

    fn entry(&self, source: u32, op: u32) -> Result<u32, String> {
        if self.absent {
            return Ok(0);
        }
        self.of.get(&(source, op)).copied().ok_or_else(|| format!("no entry says operation {op} stands for source node {source}"))
    }
}

impl Side<'_> {
    /// The operand the copy folded source node `s` into, and the other: a
    /// sum with zero, or a product with one.
    fn folded_into(&self, s: u32) -> Result<Option<(u32, u32)>, String> {
        let (x, y) = match self.source.nodes[s as usize] {
            FNode::Add(x, y) | FNode::Mul(x, y) => (x, y),
            _ => return Ok(None),
        };
        let (h, hx, hy) = (self.to[s as usize], self.to[x as usize], self.to[y as usize]);
        let pair = (hx.min(hy), hx.max(hy));
        Ok(match (self.source.nodes[s as usize], self.shared.nodes[h as usize]) {
            (_, FNode::Const(_)) => None,
            (FNode::Add(..), FNode::Add(a, b)) | (FNode::Mul(..), FNode::Mul(a, b)) if (a, b) == pair => None,
            _ if h == hy => Some((y, x)),
            _ if h == hx => Some((x, y)),
            _ => return Err(format!("the shared copy folded source node {s} in a way no entry explains")),
        })
    }

    /// The node source node `s` adds numbers to and takes them from, one
    /// after another: itself where it is no such step. The second operand
    /// first, as the checker reads it (`peel`).
    fn start_of(&self, s: u32) -> u32 {
        let num = |x: u32| matches!(self.source.nodes[x as usize], FNode::Num(_));
        match self.source.nodes[s as usize] {
            FNode::WAdd(a, b) | FNode::WSub(a, b) if num(b) => self.start_of(a),
            FNode::WAdd(a, b) if num(a) => self.start_of(b),
            _ => s,
        }
    }

    /// Whether each source node is computed from constants alone.
    fn constants(&self) -> Vec<bool> {
        let mut constant: Vec<bool> = Vec::with_capacity(self.source.nodes.len());
        for node in &self.source.nodes {
            constant.push(match *node {
                FNode::Const(_) => true,
                FNode::Add(x, y) | FNode::Mul(x, y) => constant[x as usize] && constant[y as usize],
                FNode::Neg(x) => constant[x as usize],
                _ => false,
            });
        }
        constant
    }

    /// Equations of the source that add up to `times` of (node `u` minus the
    /// constant its shared copy is): a constant computed from constants, a
    /// sum of such, or a product with one, down to a factor of zero.
    fn constant_by(&self, u: u32, times: U256, constant: &[bool], equations: &mut Vec<String>) -> Result<(), String> {
        if constant[u as usize] {
            equations.push(format!("{times:x}:c:{u}"));
            return Ok(());
        }
        match self.source.nodes[u as usize] {
            FNode::Add(x, y) => {
                equations.push(format!("{times:x}:d:{u}"));
                self.constant_by(x, times, constant, equations)?;
                self.constant_by(y, times, constant, equations)?;
            }
            FNode::Mul(x, y) => {
                let (factor, other) = match (constant[x as usize], constant[y as usize]) {
                    (true, _) => (x, y),
                    (false, true) => (y, x),
                    _ => return Err(format!("source node {u} is a constant product of two the source does not compute from constants")),
                };
                equations.push(format!("{times:x}:m:{u}"));
                let FNode::Const(c) = self.shared.nodes[self.to[factor as usize] as usize] else { return Err("expected a constant factor".into()) };
                if !c.is_zero() {
                    self.constant_by(other, times.mul_mod(c, self.source.modulus), constant, equations)?;
                }
            }
            ref other => return Err(format!("{other:?} is not a constant the source computes")),
        }
        Ok(())
    }

    /// The certificate: for each source node, in order, an entry about each
    /// lowered operation of the node it became.
    /// The certificate; `arrays` where the copy keeps arrays, which is
    /// held to the kernel by the lines of its own (`map_lines`) with no
    /// kernel of words between, and has none.
    fn certify(&self, arrays: bool) -> Result<Certificate, String> {
        let (low, size) = (self.low, self.head.len() as u32);
        let mut cert = Certificate { lines: Vec::new(), of: HashMap::new(), absent: arrays };
        if arrays {
            return Ok(cert);
        }
        // p is the node after the state.
        let p = cert.emit(format!("{size} lit {:x} |", low.modulus));
        let mut ops_of: HashMap<u32, Vec<u32>> = HashMap::new();
        for (i, &h) in low.origin.iter().enumerate() {
            // One the lowering made is no node's.
            if h != u32::MAX {
                ops_of.entry(h).or_default().push(i as u32);
            }
        }
        let constant = self.constants();
        // The entry about a leaf, which says nothing of the source: one for all.
        let mut leaf: HashMap<u32, u32> = HashMap::new();
        for (s, source) in self.source.nodes.iter().enumerate() {
            let s = s as u32;
            // A parameter of the body, whether or not anything reads it.
            let parameter = match *source {
                FNode::Var(j) => Some(cert.emit(format!("{j} val {s} {:x} |", self.head.get(j as usize).ok_or("missing body parameter")?))),
                FNode::WVar(j) if self.words.get(j as usize) == Some(&true) => Some(cert.emit(format!("{j} is {s} |"))),
                _ => None,
            };
            let Some(ops) = ops_of.get(&self.to[s as usize]) else { continue };
            for &i in ops {
                let (w, bound) = (self.node[i as usize], low.bound[i as usize]);
                let array = matches!(source, FNode::ALit(_) | FNode::ANew(..) | FNode::ASet(..) | FNode::AIte(..) | FNode::AVar(_) | FNode::AGet(..) | FNode::ALen(_) | FNode::Pre(..) | FNode::HashData(..) | FNode::HashArr(..) | FNode::ALoop(..) | FNode::ACopy(..));
                let entry = if array {
                    cert.emit(format!("{w} arr {s} |"))
                } else if let Some((kept, gone)) = self.folded_into(s)? {
                    // The operand's word is this node's too: its sum, by the
                    // node's definition and the constant the other operand is.
                    let from = cert.entry(kept, i)?;
                    let mut equations = Vec::new();
                    match *source {
                        FNode::Add(..) => {
                            equations.push(format!("1:d:{s}"));
                            self.constant_by(gone, U256::from(1), &constant, &mut equations)?;
                        }
                        _ => {
                            if !constant[gone as usize] { return Err(format!("source node {s} is a product with a one the source does not compute from constants")); }
                            equations.push(format!("1:m:{s}"));
                        }
                    }
                    let sum = cert.emit(format!("{w} lin 1 | {from}:{kept} | {}", equations.join(" ")));
                    cert.emit(format!("{w} val {s} {bound:x} | {sum}"))
                } else {
                    match low.ops[i as usize] {
                        LOp::OfWord(a) => {
                            let FNode::OfWord(x) = *source else { return Err(format!("node {s} is not a word read as a field element")) };
                            cert.entry(x, a)?
                        }
                        LOp::Var(_) => parameter.ok_or("missing frame parameter")?,
                        LOp::Turns => cert.emit(format!("{w} is {s} |")),
                        LOp::Input(o) | LOp::Word(o) => *leaf.entry(i).or_insert_with(|| cert.emit(format!("{w} word {o} |"))),
                        LOp::Const(c) | LOp::Num(c) => {
                            let literal = *leaf.entry(i).or_insert_with(|| cert.emit(format!("{w} lit {c:x} |")));
                            if matches!(source, FNode::Const(_) | FNode::Num(_)) {
                                literal
                            } else {
                                // A constant the source computes: the literal, by
                                // the constants it is computed from.
                                let mut equations = Vec::new();
                                self.constant_by(s, U256::from(1), &constant, &mut equations)?;
                                let sum = cert.emit(format!("{w} lin 1 | {literal}:{s} | {}", equations.join(" ")));
                                cert.emit(format!("{w} val {s} {c:x} | {sum}"))
                            }
                        }
                        LOp::Mod(a) => {
                            let from = cert.entry(s, a)?;
                            cert.emit(format!("{w} val {s} {bound:x} | {from} {p}"))
                        }
                        LOp::Add(a, b) | LOp::AddMod(a, b) | LOp::MulMod(a, b) | LOp::Mul(a, b) => {
                            let (x, y) = match *source {
                                FNode::Add(x, y) | FNode::Mul(x, y) => (x, y),
                                ref other => return Err(format!("{other:?} lowered to a sum or a product")),
                            };
                            // Which operand each of the two operations is.
                            let (first, second) = if self.to[x as usize] == low.origin[a as usize] && self.to[y as usize] == low.origin[b as usize] {
                                (x, y)
                            } else {
                                (y, x)
                            };
                            let (first, second) = (cert.entry(first, a)?, cert.entry(second, b)?);
                            match low.ops[i as usize] {
                                LOp::Add(..) | LOp::Mul(..) => cert.emit(format!("{w} val {s} {bound:x} | {first} {second}")),
                                _ => cert.emit(format!("{w} val {s} {bound:x} | {first} {second} {p}")),
                            }
                        }
                        LOp::Shl(1, a) => {
                            let FNode::Add(x, y) = *source else { return Err(format!("node {s} is not a sum")) };
                            let (first, second) = (cert.entry(x, a)?, cert.entry(y, a)?);
                            cert.emit(format!("{w} val {s} {bound:x} | {first} {second}"))
                        }
                        LOp::Neg(a) => {
                            let FNode::Neg(x) = *source else { return Err(format!("node {s} is not a negation")) };
                            let from = cert.entry(x, a)?;
                            cert.emit(format!("{w} val {s} {bound:x} | {p} {from}"))
                        }
                        LOp::Ite(c, x, y) | LOp::Sel(c, x, y) => {
                            let FNode::Ite(sc, sx, sy) = *source else { return Err(format!("node {s} is not a branch")) };
                            let reads = format!("{} {} {}", cert.entry(sc, c)?, cert.entry(sx, x)?, cert.entry(sy, y)?);
                            let tag = if low.word[i as usize] { format!("is {s}") } else { format!("val {s} {bound:x}") };
                            cert.emit(format!("{w} {tag} | {reads}"))
                        }
                        LOp::LoopOut(l, _) => {
                            let (FNode::Loop(from, _) | FNode::WLoop(from, _)) = *source else { return Err(format!("node {s} is not a loop's result")) };
                            let (spec, lowered) = (&self.source.loops[from as usize], &low.loops[l as usize]);
                            // The count first, if it is a loop, then where it
                            // starts from: for a function, its arguments.
                            let count = spec.count.zip(lowered.count).map(|(s, c)| cert.entry(s, c));
                            let starts = spec.init.iter().zip(&lowered.init);
                            let reads: Vec<String> = count.into_iter().chain(starts.map(|(&x, &a)| cert.entry(x, a))).collect::<Result<Vec<_>, _>>()?.into_iter().map(|v| v.to_string()).collect();
                            let tag = if matches!(source, FNode::WLoop(..)) { format!("is {s}") } else { format!("val {s} {bound:x}") };
                            cert.emit(format!("{w} {tag} | {}", reads.join(" ")))
                        }
                        LOp::Pick(..) => cert.emit(format!("{w} val {s} {:x} |", low.modulus - U256::from(1))),
                        // A choice computed with no branch (`maskOk`): the
                        // condition and the two it chooses between.
                        LOp::WAdd(x, m) if matches!(source, FNode::Ite(..)) => {
                            let FNode::Ite(sc, sx, sy) = *source else { return Err("expected a masked choice".into()) };
                            let LOp::WMul(d, z) = low.ops[m as usize] else { return Err(format!("node {s} is a choice lowered to no mask")) };
                            let (LOp::WSub(y, _), LOp::IsZero(c)) = (low.ops[d as usize], low.ops[z as usize]) else { return Err(format!("node {s} is a choice lowered to no mask")) };
                            let reads = format!("{} {} {}", cert.entry(sc, c)?, cert.entry(sx, x)?, cert.entry(sy, y)?);
                            cert.emit(format!("{w} is {s} | {reads}"))
                        }
                        ref other => {
                            let (_, args) = exact_op(other).ok_or_else(|| format!("no word form for {other:?}"))?;
                            let reads = exact_args(source)?;
                            let same = reads.iter().zip(&args).all(|(&x, &a)| self.to[x as usize] == low.origin[a as usize]);
                            let reads: Vec<String> = match (other, source) {
                                // A number added or taken at once that the
                                // source adds in steps: the node they start
                                // from, and the number, which is no source node.
                                (&LOp::WAdd(word, number) | &LOp::WSub(word, number), FNode::WAdd(..) | FNode::WSub(..)) if !same => {
                                    let LOp::Num(c) = low.ops[number as usize] else { return Err(format!("source node {s} is a sum the copy changed in a way no entry explains")) };
                                    let literal = *leaf.entry(number).or_insert_with(|| cert.emit(format!("{} lit {c:x} |", self.node[number as usize])));
                                    vec![cert.entry(self.start_of(s), word)?.to_string(), literal.to_string()]
                                }
                                _ => reads.iter().zip(&args).map(|(&x, &a)| cert.entry(x, a).map(|v| v.to_string())).collect::<Result<_, _>>()?,
                            };
                            cert.emit(format!("{w} is {s} | {}", reads.join(" ")))
                        }
                    }
                };
                cert.of.insert((s, i), entry);
            }
        }
        Ok(cert)
    }
}

/// A turn ends before the carried words are renamed. A second LT
/// therefore needs a node on the incremented index, even where the
/// source only mentions the test at the head.
fn foot_tests(low: &Lowered, node: &[u32], text: &str, graph: &mut String) -> HashMap<u32, (usize, u32, u32)> {
    use crate::graph::Effect::{Head, Select};

    let mut feet = HashMap::new();
    if !low.ops.iter().any(|op| matches!(op, LOp::Effect(Head, ..))) { return feet; }
    let one = |v: u32| matches!(low.ops[v as usize], LOp::Num(n) if n == U256::from(1));
    let mut increments = HashMap::new();
    for (id, op) in low.ops.iter().enumerate() {
        if let LOp::WAdd(x, y) = *op {
            if one(y) { increments.insert(x, id as u32); }
            if one(x) { increments.insert(y, id as u32); }
        }
    }
    let mut next = text.lines().count() as u32;
    // A nested branch can have the same predecessor and read the
    // same index. Only the last Select is the fork of this head.
    let mut seen = HashSet::new();
    for op in low.ops.iter().rev() {
        let LOp::Effect(Select, args, Some(head)) = *op else { continue };
        let LOp::Effect(Head, first, _) = low.ops[head as usize] else { continue };
        if !seen.insert(head) { continue; }
        let test = args.words()[0];
        let LOp::Lt(i, count) = low.ops[test as usize] else { continue };
        if first.words().first() != Some(&i) || feet.contains_key(&test) { continue; }
        let Some(&up) = increments.get(&i) else { continue };
        *graph += &format!("S {} {}\n", node[up as usize], node[count as usize]);
        feet.insert(test, (head as usize, up, next));
        next += 1;
    }
    feet
}

/// The kernel of words and its certificate. `source` is the kernel as read,
/// with its outputs, bodies and requirements; `shared` the copy `low` was
/// lowered from. None where a body lowered from a hint has no certificate,
/// with the reason.
pub fn words(source: &FGraph, outputs: &[u32], bodies: &[Body], requires: &[Requirement], ran: &[(usize, u32, Option<u32>)], shared: &Shared, low: &Lowered) -> Result<Words, String> {
    let join = |numbers: &mut dyn Iterator<Item = u32>| numbers.map(|n| n.to_string()).collect::<Vec<_>>().join(" ");
    let (mut graph, mut facts, mut notes) = (String::new(), String::new(), Vec::new());
    crate::verify_ir::lowered(low)?;
    crate::verify_ir::held(&shared.graph, &shared.bodies, low)?;
    let numbers = Numbering::default().of(low);
    let mut written = 0;
    let inside = inner(low, &numbers, bodies, shared, &mut written, &mut graph, &mut facts, &mut notes)?;
    let (text, node, shifts) = nodes(low, 0, &numbers, shared.low.is_some(), !shared.same.is_empty())?;
    let cert = Side { source, to: &shared.to, shared: &shared.graph, low, node: &node, head: &[], words: &[] }.certify(shared.low.is_some())?;
    graph += &text;
    let start = graph.len();
    let feet = foot_tests(low, &node, &text, &mut graph);
    let foot_nodes = start..graph.len();
    graph += &format!("O {}\n", join(&mut low.outputs.iter().map(|&o| node[o as usize])));
    if !cert.absent {
        facts += &format!("{}\nO {}\n", cert.lines.join("\n"), join(&mut outputs.iter().zip(&low.outputs).map(|(&s, &o)| cert.entry(s, o)).collect::<Result<Vec<_>, _>>()?.into_iter()));
    }
    if let Some(kept) = &shared.low {
        facts += &array_lines(shared, 0, &kept.flat, low, &node);
    }
    if !low.requires.is_empty() || !ran.is_empty() {
        let mut reqs: Vec<String> = low.requires.iter().map(|(r, data, args)| asked(node[*r as usize], data, args, |x| node[x as usize])).collect();
        let mut known: Vec<String> = requires.iter().zip(&low.requires).map(|((s, _, _), (r, _, _))| cert.entry(*s, *r).map(|v| v.to_string())).collect::<Result<_, _>>()?;
        // A loop asked not to have failed, where it stands among them: the
        // first node of the loop's state after it, and the node it is
        // asked under with what that node stands for.
        for &(place, of, under) in ran.iter().rev() {
            let lowered = |s: u32| low.at(*shared.to.get(s as usize)?);
            // A requirement observes the application, independently of
            // which projection survived dead-result elimination.
            let site = |n| match n {
                FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) => Some(l),
                _ => None,
            };
            let l = site(*source.nodes.get(of as usize).ok_or("missing failure node")?).ok_or("expected a loop for ran")?;
            let first = source.nodes.iter().enumerate().find_map(|(s, &n)| {
                if site(n) != Some(l) { return None; }
                let op = lowered(s as u32)? as usize;
                let LOp::LoopOut(_, j) = low.ops[op] else { return None };
                node[op].checked_sub(j)
            }).ok_or_else(|| Site::unit(source.loops[l as usize].body as usize + 1).mark("a failure has no live projection (nothing reads its result)"))?;
            let (line, fact) = match under {
                None => (format!("ran:{first}"), "ran".to_string()),
                Some(c) => {
                    let at = lowered(c).ok_or("a loop is asked about under a node nothing reads")?;
                    (format!("ranif:{}:{first}", node[at as usize]), format!("ranif:{}", cert.entry(c, at)?))
                }
            };
            if place > reqs.len() || place > known.len() { return Err("invalid failure order".into()); }
            reqs.insert(place, line);
            known.insert(place, fact);
        }
        graph += &format!("Q {}\n", reqs.join(" "));
        if !cert.absent {
            facts += &format!("Q {}\n", known.join(" "));
        }
    }
    let kept = shared.low.as_ref().map_or(String::new(), low_text);
    if let Some(kept) = &shared.low {
        facts += &map_lines(kept);
    }
    shared.bounds.iter().for_each(|line| facts += &format!("{line}\n"));
    let inverse = inverse_tests(shared, 0, low, &node, &mut facts);
    Ok(Words { graph, foot_nodes, facts, node: node.clone(), places: Places { updates: HashMap::new(), feet, shifts, regions: !kept.is_empty(), scalar_state: false, inverse, entries: entries(shared, 0, low), offsets: offsets(shared, 0, low), guard: None, node, number: numbers.of.clone(), inner: inside }, notes, low: kept })
}

/// A requirement in the graph text: its node, and the bytes it reverts with.
fn asked(node: u32, data: &[u8], args: &[u32], at: impl Fn(u32) -> u32) -> String {
    if data.is_empty() {
        return node.to_string();
    }
    format!("{node}:{}{}", data.iter().map(|byte| format!("{byte:02x}")).collect::<String>(), args.iter().map(|&a| format!(":{}", at(a))).collect::<String>())
}

/// The bodies of `low`'s loops and functions, each after the bodies it
/// holds, written once: a function called from several places has one
/// body. Returns where the nodes of each went.
#[allow(clippy::too_many_arguments)]
fn inner(low: &Lowered, numbers: &Numbers, bodies: &[Body], shared: &Shared, written: &mut usize, graph: &mut String, facts: &mut String, notes: &mut Vec<String>) -> Result<Vec<Places>, String> {
    let join = |numbers: &mut dyn Iterator<Item = u32>| numbers.map(|n| n.to_string()).collect::<Vec<_>>().join(" ");
    let mut out = Vec::new();
    for (l, lp) in low.loops.iter().enumerate() {
        let deeper = inner(&lp.body, &numbers.inner[l], bodies, shared, written, graph, facts, notes)?;
        let number = lp.number as usize;
        let (text, node, shifts) = nodes(&lp.body, lp.head.len() as u32, &numbers.inner[l], shared.low.is_some(), false)?;
        if numbers.of[l] == *written {
            *written += 1;
            // What a turn requires and its stop, before what it leaves.
            let mut ends = String::new();
            let mut reqs: Vec<_> = lp.body.requires.iter().map(|(r, data, args)| asked(node[*r as usize], data, args, |x| node[x as usize])).collect();
            for &(place, r) in shared.bodies[number].ran.iter().rev() {
                // A requirement can name a dead projection (e.g. the
                // index) while the array of that same loop is live.
                let g = &shared.bodies[number].graph;
                let loop_of = |n: FNode| match n {
                    FNode::Loop(l, _) | FNode::WLoop(l, _) => Some(l),
                    _ => None,
                };
                let l = loop_of(g.nodes[r as usize]).ok_or("a nested failure must name a loop")?;
                let first = g.nodes.iter().enumerate().find_map(|(x, &n)| {
                    if loop_of(n) != Some(l) { return None; }
                    let op = lp.body.at(x as u32)? as usize;
                    let LOp::LoopOut(_, j) = lp.body.ops[op] else { return None };
                    node[op].checked_sub(j)
                }).ok_or("a nested failure must name a live loop")?;
                if place > reqs.len() { return Err("invalid nested failure order".into()); }
                reqs.insert(place, format!("ran:{first}"));
            }
            if !reqs.is_empty() {
                ends += &format!("Q {}\n", reqs.join(" "));
            }
            if let Some(stop) = lp.body.stop_at {
                ends += &format!("stop {}\n", node[stop as usize]);
            }
            let leaves = format!("{text}{ends}N {}\n", join(&mut lp.body.outputs.iter().map(|&o| node[o as usize])));
            // A result read as a word is one, and reduced.
            let exact = |j: usize, o: u32| lp.body.word[o as usize] || lp.exact.get(j) == Some(&true);
            let (lines, next) = if shared.hinted[number] {
                let most: Vec<U256> = lp.body.outputs.iter().enumerate().map(|(j, &o)| if exact(j, o) { low.modulus - U256::from(1) } else { lp.body.bound[o as usize] }).collect();
                let (lines, next, tally) = hint::certify_body(&bodies[number].graph, &bodies[number].next, &leaves, &lp.head, &most)?;
                notes.push(format!("function {number} as the hint computes it, certificate: {tally}"));
                (lines, join(&mut next.into_iter()))
            } else {
                let side = Side { source: &bodies[number].graph, to: &shared.body_to[number], shared: &shared.bodies[number].graph, low: &lp.body, node: &node, head: &lp.head, words: &lp.words };
                let cert = side.certify(shared.low.is_some())?;
                let mut next = join(&mut bodies[number].next.iter().zip(&lp.body.outputs).map(|(&s, &o)| cert.entry(s, o)).collect::<Result<Vec<_>, _>>()?.into_iter());
                // After what a turn leaves: what each requirement of the
                // turn stands for, and its stop.
                if !lp.body.requires.is_empty() {
                    next += &format!("\nQ {}", join(&mut bodies[number].requires.iter().zip(&lp.body.requires).map(|((s, _, _), (r, _, _))| cert.entry(*s, *r)).collect::<Result<Vec<_>, _>>()?.into_iter()));
                }
                if let (Some(s), Some(o)) = (bodies[number].stop, lp.body.stop_at) {
                    next += &format!("\nS {}", cert.entry(s, o)?);
                }
                (cert.lines, next)
            };
            *graph += &format!("B\n{leaves}");
            // A component kept as a word has 2^256 for its bound: the mark of one.
            let mark = |bound: &U256, word: bool| if word { format!("1{}", "0".repeat(64)) } else { format!("{bound:x}") };
            let bounds: Vec<String> = lp.head.iter().zip(&lp.words).map(|(bound, &word)| mark(bound, word)).collect();
            // A function: the bounds of its results too.
            let results = if lp.count.is_none() {
                // A result read as a word is one: its bound is the mark of a word.
                let outs: Vec<String> = lp.body.outputs.iter().enumerate().map(|(j, &o)| mark(&lp.body.bound[o as usize], exact(j, o))).collect();
                format!("R {}\n", outs.join(" "))
            } else {
                String::new()
            };
            if shared.low.is_none() {
                *facts += &format!("B {number}\nI {}\n{results}{}\nN {next}\n", bounds.join(" "), lines.join("\n"));
            }
            if let Some(kept) = shared.low.as_ref().filter(|_| !shared.hinted[number]) {
                *facts += &array_lines(shared, number + 1, &kept.body_flat[number], &lp.body, &node);
            }
        }
        let guard = shared.guards.get(&number).and_then(|&lt| lp.body.at(lt));
        let scalar_state = shared.low.as_ref().is_some_and(|kept| {
            let b = &kept.bodies[number];
            b.anext.is_empty() && b.next.len() == lp.init.len()
        });
        let inverse = inverse_tests(shared, number+1, &lp.body, &node, facts);
        out.push(Places { updates: HashMap::new(), feet: HashMap::new(), shifts, regions: shared.low.is_some(), scalar_state, inverse, entries: entries(shared, number + 1, &lp.body), offsets: offsets(shared, number + 1, &lp.body), guard, node, number: numbers.inner[l].of.clone(), inner: deeper });
    }
    Ok(out)
}


#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_word_computed_on_both_sides_of_a_fork_has_one_node() {
        // Arrange: x * x, named before the fork and stored on both sides.
        let text = "W 4\nwmul 0 0\nU 1\nZ 0\neffect SStore - 2 1\neffect Return 4 1\neffect SStore - 0 1\neffect Return 6 1\neffect Select - 3 5 7\nO 8\n";
        let source = crate::graph::parse(text);
        let g = &source.graph;

        for share in [false, true] {
            // Act
            let shared = Shared::first_use(g, &source.outputs, &source.requires, share, true).unwrap();
            let mut low = crate::lower::lower_structured_with(&shared.graph, &shared.outputs, &shared.bodies, &shared.requires, crate::lower::Choices::default());
            shared.gather(&mut low);
            let made = words(g, &source.outputs, &source.bodies, &source.requires, &source.ran, &shared, &low).unwrap();

            // Assert: two operations and one node of the kernel of words.
            assert_eq!(low.ops.iter().filter(|op| matches!(op, LOp::WMul(..))).count(), 2);
            assert_eq!(made.graph.matches("wmul").count(), 1, "{}", made.graph);
        }
    }

    #[test]
    fn a_word_that_a_function_does_not_read_stays_a_word() {
        // Arrange: a function takes a word for nothing.
        let body = "B\nWV 0\nWV 1\nAV 0\nU 0\nS 1 3\nZ 4\naset 2 3 1\naite 5 2 6\nAN 7\nN\n";
        let text = format!("{body}W 0\nW 32\nU 0\nU 4\nanew 3 2\nxcall 0 a 0 0 1 | 4\naget 5 2\nO 6\n");
        let source = crate::graph::parse(&text);

        // Act
        let shared = Shared::of(&source.graph, &source.outputs, &source.bodies, &source.requires, true, AtOnce::Nowhere).unwrap();

        // Assert: its node is gone and the call does not reduce it.
        assert!(!shared.bodies[0].graph.nodes.contains(&FNode::WVar(0)));
        assert_eq!(shared.bodies[0].params(2), [true, true]);
        crate::lower::lower_structured(&shared.graph, &shared.outputs, &shared.bodies, &shared.requires);
    }

    #[test]
    fn a_turn_that_keeps_an_array_does_not_move_its_test_ahead_of_a_read() {
        // Arrange: a turn reads entry zero before testing two parameters.
        let body = "B\nWV 0\nWV 1\nAV 0\nU 0\naget 2 3\nS 0 1\nQ 5:01\nAN 2\nN 4 1\n";
        let top = "U 1\nU 0\nanew 0 1\nW 4\nXL 0 0 w 0 1 3 | 2\nO 4\nQ ran:4\n";
        let source = crate::graph::parse(&format!("{body}{top}"));

        // Act
        let shared = Shared::of(&source.graph, &source.outputs, &source.bodies, &source.requires, true, AtOnce::Nowhere).unwrap();
        let copy = shared.low.unwrap();

        // Assert: the read still precedes the comparison, still required.
        let to = &copy.body_to[0];
        assert!(to[4] < to[5]);
        assert_eq!(copy.bodies[0].requires, [(to[5], vec![1], vec![])]);
    }

    #[test]
    fn a_word_that_a_turn_leaves_and_no_turn_reads_keeps_its_node() {
        // Arrange: a turn leaves its second word in the first, that it does not
        // read, and chooses between two arrays, so that its nodes are tidied.
        let body = "B\nWV 0\nWV 1\nAV 0\nU 0\nS 1 3\nZ 4\naset 2 3 1\naite 5 2 6\naget 7 3\nAN 7\nN 1 8\n";
        let top = |left: &str| format!("{body}U 3\nU 0\nU 1\nanew 2 1\nW 4\nXL 0 0 w {left} 1 4 | 3\nO 5\n");
        for left in ["0", "1"] {
            let source = crate::graph::parse(&top(left));

            // Act
            let shared = Shared::of(&source.graph, &source.outputs, &source.bodies, &source.requires, true, AtOnce::Nowhere).unwrap();

            // Assert: what the loop leaves is named by the words of a turn.
            for j in [0, 1] {
                assert!(shared.bodies[0].graph.nodes.contains(&FNode::WVar(j)), "{left} {j}");
            }
        }
    }
}

#[test]
fn malformed_certificate_inputs_are_errors() {
    assert!(exact_args(&FNode::ANew(0, 1)).is_err());
    let parsed = crate::graph::parse("W 0\nO 0\n");
    assert!(Shared::of(&parsed.graph, &[u32::MAX], &[], &[], true, AtOnce::Nowhere).is_err());
}
