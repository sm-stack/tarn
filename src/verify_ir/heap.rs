//! Replays the memory graph over abstract regions. Where the source reads
//! an array, no later write may have reached its region. The layout decides
//! the same from the source (`arrays::analysis`). This reads the graph it
//! made and shares no code with it.
//!
//! It does not cover: scratch space, the order of the copies that pack a
//! frame, and a choice between an array and its own update, whose store
//! runs under the choice's test.
use super::Check;
use crate::arrays::Flat;
use crate::graph::{Body, CallInput, FGraph, FNode, LoopSpec};
use std::collections::BTreeSet;
use FNode::*;

/// Memory of its own: what a parameter points to, what a node allocates, or
/// what a loop or a call leaves in a result.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Region {
    Param(u32),
    Made(u32),
    Left(u32, u32),
}

type Regions = BTreeSet<Region>;

/// What a body does to the arrays it takes, by number.
#[derive(Default)]
struct Effect {
    /// How many words it leaves, before the arrays.
    words: u32,
    reads: BTreeSet<u32>,
    writes: BTreeSet<u32>,
    /// Of each array it leaves: which of its own that may be, and whether
    /// it may be a new one.
    leaves: Vec<(BTreeSet<u32>, bool)>,
}

/// A loop or a call: its number in the memory graph, when it runs, the
/// regions of the arrays it takes, which of those each result may be, and
/// whether that may be a new one.
struct Run {
    flat: u32,
    at: u32,
    taken: Vec<Regions>,
    from: Vec<BTreeSet<usize>>,
    fresh: Vec<bool>,
}

struct Heap<'a> {
    source: &'a FGraph,
    flat: &'a FGraph,
    to: &'a [u32],
    regions: Vec<Regions>,
    /// Of each loop of the source, where the memory graph has it.
    runs: Vec<Option<Run>>,
    /// Each write, by the node that makes it.
    writes: Vec<(u32, Regions)>,
}

/// Fails where the memory graph reads an array after a write to its region.
pub(crate) fn replay(source: &FGraph, bodies: &[Body], flat: &Flat) -> Check {
    let mut below = Vec::new();
    for (i, body) in bodies.iter().enumerate() {
        let taken = |g: &FGraph| g.loops.iter().find(|l| l.body as usize == i).map(|l| (l.init.len(), l.ainit.len()));
        let shape = std::iter::once(source).chain(bodies.iter().map(|b| &b.graph)).find_map(taken);
        let Some((words, arrays)) = shape else {
            below.push(Effect::default());
            continue;
        };
        let heap = Heap::over(&body.graph, &flat.bodies[i].graph, &flat.body_to[i], &below).map_err(|e| crate::site::Site::unit(i + 1).mark(e))?;
        let effect = heap.effect(body, &flat.bodies[i].next, words as u32, arrays as u32, &below);
        below.push(effect.map_err(|e| crate::site::Site::unit(i + 1).mark(e))?);
    }
    Heap::over(source, &flat.graph, &flat.to, &below)?.reads(&[], &below).map(|_| ())
}

impl<'a> Heap<'a> {
    fn over(source: &'a FGraph, flat: &'a FGraph, to: &'a [u32], below: &[Effect]) -> Result<Heap<'a>, String> {
        let mut heap = Heap { source, flat, to, regions: Vec::new(), runs: Vec::new(), writes: Vec::new() };
        // Which loop of the source each one of the memory graph is: they
        // are made in the order of their first nodes.
        let mut order: Vec<usize> = Vec::new();
        for node in &source.nodes {
            if let Loop(l, _) | WLoop(l, _) | ALoop(l, _) = *node {
                if !order.contains(&(l as usize)) {
                    order.push(l as usize);
                }
            }
        }
        if order.len() != flat.loops.len() || order.iter().zip(&flat.loops).any(|(&l, f)| source.loops[l].body != f.body) {
            return Err("the loops of the memory graph are not those of the source".into());
        }
        heap.runs.resize_with(source.loops.len(), || None);
        for (id, node) in flat.nodes.iter().enumerate() {
            let own = |id: usize| Regions::from([Region::Made(id as u32)]);
            let of = |x: u32| heap.regions[x as usize].clone();
            let here = match *node {
                WVar(j) => [Region::Param(j)].into(),
                Base(_) | Reserve(..) | Fill(..) => own(id),
                MStore(_, _, base) | CdCopy(_, _, base) | MemCopy(_, _, base) | JoinCopy(.., base) => {
                    let base = of(base);
                    heap.writes.push((id as u32, base.clone()));
                    base
                }
                After(x, _) | WAdd(x, _) => of(x),
                Ite(_, x, y) => &of(x) | &of(y),
                Loop(f, j) | WLoop(f, j) => {
                    let l = order[f as usize];
                    let spec = &source.loops[l];
                    let effect = &below[spec.body as usize];
                    if heap.runs[l].is_none() {
                        let run = Run::of(f, id as u32, spec, &flat.loops[f as usize], effect, source, &heap.regions);
                        let written = effect.writes.iter().flat_map(|&k| turns(effect, spec, k)).flat_map(|k| run.taken[k].clone()).collect();
                        heap.writes.push((id as u32, written));
                        heap.runs[l] = Some(run);
                    }
                    let run = heap.runs[l].as_ref().ok_or("missing loop")?;
                    let slot = j.checked_sub(effect.words).map(|j| j as usize).filter(|&j| j < effect.leaves.len());
                    slot.map_or_else(Regions::new, |slot| {
                        let mut all: Regions = run.from[slot].iter().flat_map(|&k| run.taken[k].clone()).collect();
                        if run.fresh[slot] {
                            all.insert(Region::Left(f, j));
                        }
                        all
                    })
                }
                _ => Regions::new(),
            };
            heap.regions.push(here);
        }
        Ok(heap)
    }

    /// The write that array `a` does not outlive until node `until`, but
    /// for those in `own`.
    fn hit(&self, a: u32, until: u32, own: &[u32]) -> Option<u32> {
        let p = self.to[a as usize];
        let mine = self.regions.get(p as usize)?;
        let since = match self.flat.nodes[p as usize] {
            // All results of a loop are there at once.
            Loop(f, _) | WLoop(f, _) => self.runs.iter().flatten().find(|r| r.flat == f)?.at,
            _ => p,
        };
        self.writes.iter().find(|(w, r)| (since + 1..until).contains(w) && !own.contains(w) && !r.is_disjoint(mine)).map(|w| w.0)
    }

    /// The writes that a choice at `at` between `x` and `y`, one of which
    /// may be the other's update, makes for the updated side.
    fn updates(&self, at: u32, x: u32, y: u32) -> Vec<u32> {
        let mut own = Vec::new();
        let mut todo = vec![at];
        while let Some(p) = todo.pop() {
            match self.flat.nodes[p as usize] {
                Ite(_, a, b) => todo.extend([a, b]),
                After(a, _) => todo.push(a),
                _ => own.push(p),
            }
        }
        for side in [x, y] {
            match self.source.nodes[side as usize] {
                ASet(..) => own.push(self.to[side as usize]),
                ALoop(l, _) => own.extend(self.runs[l as usize].as_ref().map(|r| r.at)),
                _ => {}
            }
        }
        own
    }

    /// Checks every read of the source, and `ends`, what is read last. Gives
    /// the regions that are read.
    fn reads(&self, ends: &[u32], below: &[Effect]) -> Result<Regions, String> {
        let mut seen = Regions::new();
        // Of an array that a loop or a choice passes on, the write that had
        // reached it already.
        let mut lost: Vec<Option<u32>> = vec![None; self.source.nodes.len()];
        let mut ran = vec![false; self.runs.len()];
        for (id, node) in self.source.nodes.iter().enumerate() {
            let at = self.to[id];
            let Some(&made) = self.flat.nodes.get(at as usize) else { continue };
            // A table is read from the code and has no memory.
            if super::is_array(*node) && !matches!(node, ALit(_)) && self.regions[at as usize].is_empty() {
                return Err(format!("array {id} has no memory at node {at}"));
            }
            let used: Vec<u32> = match *node {
                AGet(a, _) if matches!(made, MLoad(_)) => vec![a],
                HashArr(a, ..) => vec![a],
                // Its output is taken to lie past every array, in scratch.
                Pre(_, _, CallInput::Memory | CallInput::BytePrefix, xs, _) => vec![xs.words()[0]],
                ASet(a, ..) | ACopy(a, _) if self.to[a as usize] != at => vec![a],
                // The choice that takes it makes the store.
                ASet(a, ..) => {
                    lost[id] = lost[a as usize];
                    Vec::new()
                }
                AIte(_, x, y) => match made {
                    JoinCopy(..) => vec![x, y],
                    MemCopy(..) => vec![x],
                    _ => {
                        // Nothing is read yet, on the side kept as it was
                        // either: a later read of the result is refused.
                        let own = self.updates(at, x, y);
                        lost[id] = [x, y].iter().find_map(|&a| lost[a as usize].or_else(|| self.hit(a, at, &own)));
                        Vec::new()
                    }
                },
                Loop(l, _) | WLoop(l, _) | ALoop(l, _) => {
                    let spec = &self.source.loops[l as usize];
                    let effect = &below[spec.body as usize];
                    let Some(run) = &self.runs[l as usize] else { continue };
                    let touched = |k: usize| effect.reads.contains(&(k as u32)) || effect.writes.contains(&(k as u32));
                    let shared = |k: usize| effect.writes.iter().map(|&w| w as usize).find(|&w| w != k && !run.taken[w].is_disjoint(&run.taken[k]));
                    if let ALoop(_, j) = *node {
                        lost[id] = run.from.get(j as usize).into_iter().flatten().find_map(|&k| {
                            let a = spec.ainit[k];
                            lost[a as usize].or_else(|| self.hit(a, run.at, &[])).or_else(|| shared(k).map(|_| run.at))
                        });
                    }
                    if !std::mem::replace(&mut ran[l as usize], true) {
                        for (k, &a) in spec.ainit.iter().enumerate().filter(|&(k, _)| touched(k)) {
                            if let Some(w) = shared(k) {
                                return Err(format!("node {}: body {} writes array {w}, which shares memory with array {k} that it uses", run.at, spec.body));
                            }
                            self.outlives(a, run.at, &lost)?;
                            if effect.reads.contains(&(k as u32)) {
                                seen.extend(&run.taken[k]);
                            }
                        }
                    }
                    Vec::new()
                }
                _ => Vec::new(),
            };
            for a in used {
                self.outlives(a, at, &lost)?;
                if !matches!(node, ASet(..) | ACopy(..)) {
                    seen.extend(&self.regions[self.to[a as usize] as usize]);
                }
            }
        }
        for &a in ends {
            self.outlives(a, u32::MAX, &lost)?;
        }
        Ok(seen)
    }

    fn outlives(&self, a: u32, until: u32, lost: &[Option<u32>]) -> Check {
        match lost[a as usize].or_else(|| self.hit(a, until, &[])) {
            Some(w) => Err(format!("array {a} is read at node {until} after node {w} wrote its memory")),
            None => Ok(()),
        }
    }

    /// What a body that takes `arrays` arrays after `words` words does.
    fn effect(&self, body: &Body, next: &[u32], words: u32, arrays: u32, below: &[Effect]) -> Result<Effect, String> {
        let own = |r: &Region| match *r {
            Region::Param(p) => p.checked_sub(words).filter(|&k| k < arrays),
            _ => None,
        };
        let seen = self.reads(&body.anext, below)?;
        let kept = body.next.len();
        Ok(Effect {
            words: kept as u32,
            reads: seen.iter().filter_map(own).collect(),
            writes: self.writes.iter().flat_map(|w| &w.1).filter_map(own).collect(),
            leaves: next[kept..].iter().take(body.anext.len()).map(|&p| {
                let mine = &self.regions[p as usize];
                (mine.iter().filter_map(own).collect(), mine.iter().any(|r| own(r).is_none()))
            }).collect(),
        })
    }
}

/// The arrays a loop takes that its array `k` may be in some turn: `k`, and
/// what the turn before leaves there. A call has one turn.
fn turns(effect: &Effect, spec: &LoopSpec, k: u32) -> BTreeSet<usize> {
    let mut all = BTreeSet::from([k as usize]);
    let mut todo = vec![k as usize];
    while let Some(k) = todo.pop().filter(|_| spec.count.is_some()) {
        for &p in effect.leaves.get(k).into_iter().flat_map(|l| &l.0) {
            if all.insert(p as usize) {
                todo.push(p as usize);
            }
        }
    }
    all
}

impl Run {
    fn of(number: u32, at: u32, spec: &LoopSpec, flat: &LoopSpec, effect: &Effect, source: &FGraph, regions: &[Regions]) -> Run {
        let taken = (0..spec.ainit.len()).map(|k| regions[flat.init[spec.init.len() + k] as usize].clone()).collect();
        // A loop that may have no turn leaves what it took.
        let idle = spec.count.is_some_and(|c| !matches!(source.nodes[c as usize], Num(n) if !n.is_zero()));
        let (from, fresh) = effect.leaves.iter().enumerate().map(|(j, (own, new))| {
            let mut from: BTreeSet<usize> = own.iter().flat_map(|&k| turns(effect, spec, k)).collect();
            if idle {
                from.insert(j);
            }
            (from.clone(), *new || spec.count.is_some() && from.iter().any(|&k| effect.leaves[k].1))
        }).unzip();
        Run { flat: number, at, taken, from, fresh }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arrays::flatten;
    use crate::graph::parse;

    /// `text` flattened, with a read of entry 1 of array `a` added last.
    fn read_last(text: &str, a: usize) -> Check {
        let mut p = parse(text);
        let mut flat = flatten(&p.graph, &p.bodies, &p.requires).unwrap();
        replay(&p.graph, &p.bodies, &flat).unwrap();
        let one = p.graph.node(Num(ruint::aliases::U256::ONE));
        flat.to.resize(p.graph.nodes.len(), 0);
        p.graph.nodes.push(AGet(a as u32, one));
        let at = flat.graph.nodes.len() as u32;
        flat.graph.nodes.extend([WAdd(flat.to[a], 0), MLoad(at)]);
        flat.to.push(at + 1);
        replay(&p.graph, &p.bodies, &flat)
    }

    #[test]
    fn a_read_after_a_write_to_the_same_array_is_refused() {
        let text = "W 0\nU 0\nU 4\nanew 2 1\naget 3 0\naset 3 0 0\naget 5 0\nO 4 6\n";
        assert!(read_last(text, 3).unwrap_err().contains("array 3 is read"));
        read_last(text, 5).unwrap();
    }

    #[test]
    fn a_result_shares_memory_with_what_a_call_returns() {
        let text = "B\nAV 0\nU 0\naget 0 1\nAN 0\nN 2\nW 0\nU 0\nU 4\nanew 2 1\nxcall 0 a 0 | 3\nxcall 0 w 0 | 3\naget 3 0\naset 4 0 0\naget 7 0\nO 5 6 8\n";
        assert!(read_last(text, 3).unwrap_err().contains("array 3 is read"));
        read_last(text, 7).unwrap();
    }

    #[test]
    fn a_loop_with_no_turn_leaves_the_array_it_took() {
        let text = "B\nAV 0\nAV 1\nAN 1 0\nN\nW 0\nU 0\nU 4\nanew 2 1\naset 3 1 0\nanew 2 1\nU 3\nD 0 6\nXL 0 7 a 0 | 4 5\naget 4 1\naset 8 0 0\naget 10 0\nO 9 11\n";
        assert!(read_last(text, 4).unwrap_err().contains("array 4 is read"));
        read_last(text, 10).unwrap();
    }

    /// A choice between an array and its update, with a word sum before it.
    fn choice() -> (crate::graph::Parsed, Flat) {
        let p = parse("W 0\nW 1\nU 0\nU 4\nanew 3 2\naset 4 2 0\nwadd 0 1\naite 6 5 4\naget 7 2\nO 8\n");
        let flat = flatten(&p.graph, &p.bodies, &p.requires).unwrap();
        replay(&p.graph, &p.bodies, &flat).unwrap();
        (p, flat)
    }

    #[test]
    fn a_choice_does_not_hide_a_write_to_the_side_it_keeps() {
        // Arrange: the sum becomes a write to the array.
        let (p, mut flat) = choice();
        let sum = flat.to[6] as usize;
        let base = flat.to[4];
        assert!((base as usize) < sum && sum < flat.to[7] as usize);
        flat.graph.nodes[sum] = MStore(base, base, base);

        // Act
        let found = replay(&p.graph, &p.bodies, &flat);

        // Assert
        assert!(found.unwrap_err().contains(&format!("after node {sum} wrote")));
    }

    #[test]
    fn an_array_with_no_memory_is_refused() {
        let (p, mut flat) = choice();
        flat.to[4] = flat.to[0];
        assert!(replay(&p.graph, &p.bodies, &flat).unwrap_err().contains("array 4 has no memory"));
    }
}
