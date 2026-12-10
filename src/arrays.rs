//! Arrays out of a kernel: each array is a stretch of memory, and what
//! reads and writes one becomes words and the four nodes that touch memory
//! (`FNode::MLoad`, `MStore`, `Base`, `HashMem`). The rest of the optimizer
//! sees words alone.
//!
//! An array is its base, a word: the address of its entry 0. Each array of
//! the kernel lies after the one made before it, the first where the
//! code's own memory ends (`Base`). A store gives the base again under a
//! new name, so whatever reads the array after it comes after it. A body
//! takes the base of each of its arrays as a word of its state or an
//! argument more, after its own words, and its length as one more after
//! those; where the source already keeps that length as a word no turn
//! changes, that word is the length.
//!
//! Every access tests its index (`guard`): past the end a read is of the
//! word at address 0 and a write puts 0 there, so that word stays 0, which
//! the layout holds to (`codegen::structured`). No access is made without
//! its test yet.
//!
//! An array is written in place, so the source may not read one again
//! once it has set an entry of it or given it to a loop or a function
//! that writes it: such a kernel is refused, and so is all else named in
//! the messages below. Nothing here is trusted.

use crate::graph::{Body, FGraph, FNode, LoopSpec};
use ruint::aliases::U256;
use std::collections::HashMap;

/// A kernel with its arrays as memory, and where each node went: an array
/// to its base.
pub struct Flat {
    pub graph: FGraph,
    pub to: Vec<u32>,
    pub bodies: Vec<Body>,
    pub body_to: Vec<Vec<u32>>,
    /// Of the kernel, then of each body: the nodes made here, by number.
    pub why: Vec<HashMap<u32, Why>>,
}

/// What a node made here is to the checker, which reads the kernel with
/// its arrays: the witness of its instruction is of the source's nodes.
/// `Inside(i, a)` tests index `i` against the length of array `a`,
/// `Off(i)` is 32 times an index and `Size(a)` 32 times a length, `Mask(v)`
/// a word times a test, `Read`, `Store` and `Hash` the source's node the
/// instruction computes, and `Plain` an instruction that names none.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Why {
    Inside(u32, u32),
    Off(u32),
    Size(u32),
    Plain,
    Mask(u32),
    Read(u32),
    Store(u32),
    Hash(u32),
}

impl Why {
    /// The same, its nodes under other names.
    pub fn over(&self, name: &impl Fn(u32) -> u32) -> Why {
        match *self {
            Why::Inside(i, a) => Why::Inside(name(i), name(a)),
            Why::Off(i) => Why::Off(name(i)),
            Why::Size(a) => Why::Size(name(a)),
            Why::Plain => Why::Plain,
            Why::Mask(v) => Why::Mask(name(v)),
            Why::Read(r) => Why::Read(name(r)),
            Why::Store(r) => Why::Store(name(r)),
            Why::Hash(r) => Why::Hash(name(r)),
        }
    }
}

/// A loop or a call as its unit was flattened: the unit (0 the kernel,
/// `b + 1` body `b`), its place among that unit's loops, whether it is a
/// call, how many words it starts from and the length of each array it
/// starts from.
struct Site {
    unit: usize,
    at: usize,
    call: bool,
    words: usize,
    lens: Vec<u32>,
}

/// What a body does with its arrays: which it may write, and for each
/// array it leaves the parameter whose place it has.
#[derive(Clone, Default)]
struct Use {
    writes: Vec<bool>,
    roots: Vec<Option<u32>>,
}

/// How many arrays a body takes.
fn taken(body: &Body) -> usize {
    let named = body.graph.nodes.iter().filter_map(|node| match node {
        FNode::AVar(j) => Some(*j as usize + 1),
        _ => None,
    });
    named.max().unwrap_or(0).max(body.anext.len())
}

/// The parameter whose place each array node of a body has, where it has
/// one's; and which parameters the body may write. `below` is the same of
/// the bodies before it, which it may name.
fn used(body: &Body, below: &[Use]) -> Use {
    let g = &body.graph;
    let mut root: Vec<Option<u32>> = vec![None; g.nodes.len()];
    let mut writes = vec![false; taken(body)];
    for (id, node) in g.nodes.iter().enumerate() {
        match *node {
            FNode::AVar(j) => root[id] = Some(j),
            FNode::ASet(a, ..) => {
                root[id] = root[a as usize];
                if let Some(j) = root[id] {
                    writes[j as usize] = true;
                }
            }
            FNode::AIte(_, x, _) => root[id] = root[x as usize],
            FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) => {
                let spec = &g.loops[l as usize];
                let inner = &below[spec.body as usize];
                for (k, &a) in spec.ainit.iter().enumerate() {
                    if let (Some(j), Some(true)) = (root[a as usize], inner.writes.get(k)) {
                        writes[j as usize] = true;
                    }
                }
                if let FNode::ALoop(_, j) = *node {
                    let from = inner.roots.get(j as usize).copied().flatten();
                    root[id] = from.and_then(|k| spec.ainit.get(k as usize)).and_then(|&a| root[a as usize]);
                }
            }
            _ => {}
        }
    }
    Use { writes, roots: body.anext.iter().map(|&a| root[a as usize]).collect() }
}

/// One unit as it is flattened.
struct Unit<'a> {
    g: &'a FGraph,
    flat: FGraph,
    to: Vec<u32>,
    /// Of each array node: the node its length is, the array of the kernel
    /// or the parameter whose place it has, and whether the source may no
    /// longer read it.
    len: Vec<u32>,
    root: Vec<Option<u32>>,
    gone: Vec<bool>,
    /// The loops of the source, as they are in `flat`.
    loops: HashMap<u32, u32>,
    why: HashMap<u32, Why>,
}

impl Unit<'_> {
    fn word(&mut self, node: FNode) -> u32 {
        self.flat.node(node)
    }

    /// A node made here, with what it is to the checker.
    fn made(&mut self, node: FNode, why: Why) -> u32 {
        let id = self.word(node);
        self.why.entry(id).or_insert(why);
        id
    }

    /// 32 times a node: an entry's offset, a stretch's bytes.
    fn times32(&mut self, x: u32, why: Why) -> u32 {
        let five = self.word(FNode::Num(U256::from(5)));
        self.made(FNode::ShlBy(five, x), why)
    }

    /// An array the source may still read.
    fn live(&self, a: u32, by: &str) -> Result<(), String> {
        match self.gone[a as usize] {
            true => Err(format!("{by} reads an array after an entry of it was set or a loop or a function wrote it: an array is written in place")),
            false => Ok(()),
        }
    }

    /// 1 where entry `i` of array `a` is one of its entries, and the
    /// address of that entry.
    fn entry(&mut self, a: u32, i: u32) -> (u32, u32) {
        let (base, len, at) = (self.to[a as usize], self.len[a as usize], self.to[i as usize]);
        let inside = self.made(FNode::Lt(at, len), Why::Inside(i, a));
        let offset = self.times32(at, Why::Off(i));
        (inside, self.made(FNode::WAdd(base, offset), Why::Plain))
    }

    /// `v` stored at entry `i` of array `a` where `test` is not zero and
    /// the entry is one of the array's; else 0 stored at address 0. `is`
    /// is the source's node the array then is.
    fn store(&mut self, a: u32, i: u32, v: u32, test: Option<u32>, is: u32) -> u32 {
        let (inside, address) = self.entry(a, i);
        let guard = match test {
            Some(test) => self.made(FNode::And(test, inside), Why::Plain),
            None => inside,
        };
        let at = self.made(FNode::WMul(guard, address), Why::Plain);
        let value = self.made(FNode::WMul(guard, self.to[v as usize]), Why::Mask(v));
        self.made(FNode::MStore(at, value, self.to[a as usize]), Why::Store(is))
    }

    /// A node that is 0 or 1 and not zero where `c` is not.
    fn bit(&mut self, c: u32) -> u32 {
        fn is_bit(g: &FGraph, c: u32) -> bool {
            match g.nodes[c as usize] {
                FNode::Lt(..) | FNode::Eq(..) | FNode::IsZero(_) | FNode::SLt(..) => true,
                FNode::And(a, b) | FNode::Or(a, b) => is_bit(g, a) && is_bit(g, b),
                _ => false,
            }
        }
        let at = self.to[c as usize];
        if is_bit(self.g, c) {
            return at;
        }
        let zero = self.word(FNode::IsZero(at));
        self.word(FNode::IsZero(zero))
    }
}

/// The kernel with every array as memory. `requires` are the nodes the
/// kernel requires: an array's length must be one a requirement holds
/// below 2^32, so that no address of an entry wraps.
pub fn flatten(graph: &FGraph, bodies: &[Body], requires: &[(u32, Vec<u8>)]) -> Result<Flat, String> {
    let mut uses: Vec<Use> = Vec::new();
    for body in bodies {
        uses.push(used(body, &uses));
    }
    let mut sites: Vec<Vec<Site>> = bodies.iter().map(|_| Vec::new()).collect();
    let mut flats: Vec<Option<(FGraph, Vec<u32>, Vec<u32>, Vec<u32>, Option<u32>, HashMap<u32, Why>)>> = (0..=bodies.len()).map(|_| None).collect();
    // The kernel, then each body after every unit that may name it.
    for unit in std::iter::once(0).chain((1..=bodies.len()).rev()) {
        let body = unit.checked_sub(1).map(|b| &bodies[b]);
        let g = body.map_or(graph, |body| &body.graph);
        // A body's words and its arrays. The length of each array is a
        // word more after the bases, also where a word of the body's own
        // is that length: the checker knows a length by its place.
        let (mut words, mut arrays, mut call) = (0usize, 0u32, false);
        if let Some(body) = body {
            let mine = &sites[unit - 1];
            arrays = taken(body) as u32;
            call = mine.iter().any(|site| site.call);
            words = mine.first().map_or(body.next.len(), |site| site.words);
            if mine.iter().any(|site| site.words != words || site.lens.len() != arrays as usize) {
                return Err(format!("body {} is given other numbers of words or of arrays in different places", unit - 1));
            }
            // Each place that names it gives the lengths.
            for site in mine {
                flats[site.unit].as_mut().expect("a unit that names it is flattened before it").0.loops[site.at].init.extend(&site.lens);
            }
        }
        let extras = arrays;
        let n = g.nodes.len();
        let mut flat = FGraph::over(g.modulus);
        flat.tables = g.tables.clone();
        let mut u = Unit { g, flat, to: vec![u32::MAX; n], len: vec![u32::MAX; n], root: vec![None; n], gone: vec![false; n], loops: HashMap::new(), why: HashMap::new() };
        // An entry set only for a choice of arrays to take or leave is
        // stored by the choice, under its test.
        let mut readers: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (id, node) in g.nodes.iter().enumerate() {
            let reads = match *node {
                FNode::Loop(l, _) | FNode::WLoop(l, _) | FNode::ALoop(l, _) => g.loops[l as usize].ainit.clone(),
                node => node.reads(),
            };
            reads.into_iter().for_each(|x| readers[x as usize].push(id));
        }
        let left = |id: usize| body.is_some_and(|body| body.anext.contains(&(id as u32)));
        let chosen = |id: usize| match g.nodes[id] {
            FNode::ASet(a, ..) => !left(id) && !readers[id].is_empty() && readers[id].iter().all(|&r| matches!(g.nodes[r], FNode::AIte(_, x, y) if (x, y) == (id as u32, a) || (x, y) == (a, id as u32))),
            _ => false,
        };
        let mut stored = vec![false; n];
        // The array made last, and the node each array of the kernel is now.
        let (mut last, mut now): (Option<u32>, HashMap<u32, u32>) = (None, HashMap::new());
        for (id, node) in g.nodes.iter().enumerate() {
            let at = match *node {
                FNode::ANew(count, value) => {
                    if body.is_some() {
                        return Err("an array made in a turn of a loop or in a function is not laid out".into());
                    }
                    if g.nodes[value as usize] != FNode::Num(U256::ZERO) {
                        return Err("a new array of entries that are not the number 0 is not laid out".into());
                    }
                    let bounded = requires.iter().any(|&(r, _)| matches!(g.nodes[r as usize], FNode::Lt(x, most) if x == count && matches!(g.nodes[most as usize], FNode::Num(most) if most <= U256::from(1u64 << 32))));
                    if !bounded && !matches!(g.nodes[count as usize], FNode::Num(most) if most < U256::from(1u64 << 32)) {
                        return Err("an array is as long as a node says that no requirement of the kernel holds below 2^32".into());
                    }
                    let end = match last {
                        None => None,
                        Some(before) => {
                            let held = now[&before];
                            u.live(held, "a new array, which lies after the one before it,")?;
                            let size = u.times32(u.len[held as usize], Why::Size(held));
                            Some(u.made(FNode::WAdd(u.to[held as usize], size), Why::Plain))
                        }
                    };
                    (u.len[id], u.root[id], last) = (u.to[count as usize], Some(id as u32), Some(id as u32));
                    u.word(FNode::Base(end))
                }
                FNode::AVar(j) => {
                    if j >= arrays {
                        return Err("an array parameter outside a body".into());
                    }
                    u.len[id] = u.word(FNode::WVar(words as u32 + arrays + j));
                    u.root[id] = Some(j);
                    u.word(FNode::WVar(words as u32 + j))
                }
                FNode::ASet(a, i, v) => {
                    u.live(a, "a store")?;
                    (u.len[id], u.root[id]) = (u.len[a as usize], u.root[a as usize]);
                    if chosen(id) {
                        // Stored here under the choice's test, where that
                        // is computed by now: what a turn leaves is then
                        // there before its first branch. Else by the choice.
                        match readers[id][..] {
                            [choice] if matches!(g.nodes[choice], FNode::AIte(c, ..) if (c as usize) < id) => {
                                let FNode::AIte(c, x, _) = g.nodes[choice] else { unreachable!() };
                                let test = if x as usize == id { u.bit(c) } else { u.word(FNode::IsZero(u.to[c as usize])) };
                                u.gone[a as usize] = true;
                                stored[id] = true;
                                u.store(a, i, v, Some(test), choice as u32)
                            }
                            _ => u.to[a as usize],
                        }
                    } else {
                        u.gone[a as usize] = true;
                        u.store(a, i, v, None, id as u32)
                    }
                }
                FNode::AIte(c, x, y) => {
                    (u.len[id], u.root[id]) = (u.len[x as usize], u.root[x as usize]);
                    let set = |side: u32, other: u32| match g.nodes[side as usize] {
                        FNode::ASet(a, i, v) if a == other && chosen(side as usize) => Some((a, i, v)),
                        _ => None,
                    };
                    if x == y {
                        u.to[x as usize]
                    } else if let Some(&side) = [x, y].iter().find(|&&side| stored[side as usize]) {
                        u.to[side as usize]
                    } else if let Some((a, i, v)) = set(x, y) {
                        u.live(a, "a store")?;
                        let test = u.bit(c);
                        u.gone[a as usize] = true;
                        u.store(a, i, v, Some(test), id as u32)
                    } else if let Some((a, i, v)) = set(y, x) {
                        u.live(a, "a store")?;
                        let test = u.word(FNode::IsZero(u.to[c as usize]));
                        u.gone[a as usize] = true;
                        u.store(a, i, v, Some(test), id as u32)
                    } else {
                        return Err("a choice of arrays that is not an array with an entry set or as it was is not laid out".into());
                    }
                }
                FNode::AGet(a, i) => {
                    u.live(a, "a read")?;
                    let (inside, address) = u.entry(a, i);
                    let at = u.made(FNode::WMul(inside, address), Why::Plain);
                    u.made(FNode::MLoad(at), Why::Read(id as u32))
                }
                FNode::ALen(a) => u.len[a as usize],
                FNode::HashArr(a, start, count, width) => {
                    u.live(a, "a hash")?;
                    let whole = g.nodes[start as usize] == FNode::Num(U256::ZERO) && u.to[count as usize] == u.len[a as usize];
                    if !whole || width != 32 {
                        return Err("a hash of entries of an array that are not all of it, each a whole word, is not laid out".into());
                    }
                    let bytes = u.times32(u.len[a as usize], Why::Size(a));
                    u.made(FNode::HashMem(u.to[a as usize], bytes), Why::Hash(id as u32))
                }
                FNode::Loop(l, j) | FNode::WLoop(l, j) | FNode::ALoop(l, j) => {
                    let spec = &g.loops[l as usize];
                    let inner = &uses[spec.body as usize];
                    if !u.loops.contains_key(&l) {
                        let mut init: Vec<u32> = spec.init.iter().map(|&x| u.to[x as usize]).collect();
                        let mut lens = Vec::new();
                        for (k, &a) in spec.ainit.iter().enumerate() {
                            u.live(a, "a loop or a call")?;
                            lens.push(u.len[a as usize]);
                            u.gone[a as usize] = inner.writes.get(k) == Some(&true);
                        }
                        init.extend(spec.ainit.iter().map(|&a| u.to[a as usize]));
                        u.flat.loops.push(LoopSpec { body: spec.body, count: spec.count.map(|c| u.to[c as usize]), init, ainit: Vec::new() });
                        u.loops.insert(l, u.flat.loops.len() as u32 - 1);
                        sites[spec.body as usize].push(Site { unit, at: u.flat.loops.len() - 1, call: spec.count.is_none(), words: spec.init.len(), lens });
                    }
                    let at = u.loops[&l];
                    match *node {
                        FNode::Loop(..) => u.word(FNode::Loop(at, j)),
                        FNode::WLoop(..) => u.word(FNode::WLoop(at, j)),
                        _ => {
                            // The array it leaves has the place of one it took.
                            let from = inner.roots.get(j as usize).copied().flatten().and_then(|k| spec.ainit.get(k as usize).copied());
                            let Some(from) = from else { return Err("a loop or a function leaves an array that is none it was given".into()) };
                            if spec.count.is_some() && inner.roots[j as usize] != Some(j) {
                                return Err("a loop leaves an array in the place of another of its state".into());
                            }
                            // Its length is the word the loop or the
                            // function leaves for it, after the bases.
                            let inside = &bodies[spec.body as usize];
                            let place = inner.roots[j as usize].expect("an array it was given");
                            u.root[id] = u.root[from as usize];
                            u.len[id] = u.word(FNode::WLoop(at, (inside.next.len() + inside.anext.len()) as u32 + place));
                            u.word(FNode::WLoop(at, inside.next.len() as u32 + j))
                        }
                    }
                }
                // The turns left come after the state, which is now longer.
                FNode::WVar(j) if body.is_some() && !call && j as usize >= words => u.word(FNode::WVar(j + arrays + extras)),
                FNode::Pick(table, mask, j) if body.is_some() && j as usize >= words => u.word(FNode::Pick(table, mask, j + arrays + extras)),
                node => {
                    let to = &u.to;
                    let copy = node.reading(|x| to[x as usize]);
                    u.word(copy)
                }
            };
            u.to[id] = at;
            if let Some(root) = u.root[id].filter(|_| body.is_none()) {
                now.insert(root, id as u32);
            }
        }
        // A body: its bases and the lengths it is given are words of its
        // state or arguments, whether or not it reads them.
        let (mut next, mut asked, mut stop) = (Vec::new(), Vec::new(), None);
        if let Some(body) = body {
            next = body.next.iter().map(|&x| u.to[x as usize]).collect();
            for &a in &body.anext {
                u.live(a, "what a turn or a function leaves")?;
                next.push(u.to[a as usize]);
            }
            let given: Vec<u32> = (0..arrays + extras).map(|k| u.word(FNode::WVar(words as u32 + k))).collect();
            if !call {
                if body.anext.len() != arrays as usize || (0..arrays).any(|j| u.root[body.anext[j as usize] as usize] != Some(j)) {
                    return Err("a turn leaves an array in the place of another of its state".into());
                }
            }
            // A length it leaves is the length of the array it leaves in
            // that place: the checker reads it of that array.
            next.extend((0..arrays).map(|k| {
                let left = body.anext.iter().find(|&&a| u.root[a as usize] == Some(k));
                left.map_or(given[(arrays + k) as usize], |&a| u.len[a as usize])
            }));
            asked = body.requires.iter().map(|(r, _)| u.to[*r as usize]).collect();
            stop = body.stop.map(|s| u.to[s as usize]);
        }
        flats[unit] = Some((u.flat, u.to, next, asked, stop, u.why));
    }
    let mut flats = flats.into_iter().map(|flat| flat.expect("every unit is flattened"));
    let (graph, to, _, _, _, first) = flats.next().expect("the kernel");
    let (mut out, mut body_to, mut why) = (Vec::new(), Vec::new(), vec![first]);
    for (body, (graph, to, next, asked, stop, made)) in bodies.iter().zip(flats) {
        let requires = asked.into_iter().zip(&body.requires).map(|(r, (_, data))| (r, data.clone())).collect();
        out.push(Body { graph, next, anext: Vec::new(), requires, stop });
        body_to.push(to);
        why.push(made);
    }
    Ok(Flat { graph, to, bodies: out, body_to, why })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::parse;

    /// A kernel's text flattened, or why it is not.
    fn flat(text: &str) -> Result<Flat, String> {
        let parsed = parse(text);
        flatten(&parsed.graph, &parsed.bodies, &parsed.requires)
    }

    /// n words of the call into an array, and its entry 1 returned.
    const FILL: &str = "B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU 20\nwmul 4 3\nread 5\naset 2 3 6\nAN 7\nN 0\nW 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nXL 0 0 a 0 0 | 4\nU 1\naget 5 6\nO 7\nQ 2\n";

    #[test]
    fn a_read_tests_its_index_and_loads_the_word_at_the_address_times_the_test() {
        // Arrange, Act
        let flat = flat(FILL).expect("a kernel that is laid out");

        // Assert: MLOAD of (i < n) * (base + 32 i), the base the loop's.
        let g = &flat.graph;
        let FNode::MLoad(at) = g.nodes[*flat.to.last().expect("a node") as usize] else { panic!("no load") };
        let FNode::WMul(inside, address) = g.nodes[at as usize] else { panic!("no test") };
        let (FNode::Lt(i, n), FNode::WAdd(base, offset)) = (g.nodes[inside as usize], g.nodes[address as usize]) else { panic!("no address") };
        assert_eq!(g.nodes[i as usize], FNode::Num(U256::from(1)));
        // The length is the word the loop leaves for it, after the base.
        assert!(matches!(g.nodes[n as usize], FNode::WLoop(0, 2)));
        assert!(matches!(g.nodes[offset as usize], FNode::ShlBy(five, of) if of == i && g.nodes[five as usize] == FNode::Num(U256::from(5))));
        assert!(matches!(g.nodes[base as usize], FNode::WLoop(0, 1)));
        assert!(!g.has_arrays());
    }

    #[test]
    fn a_body_takes_an_array_s_base_after_its_words_and_its_length_after_that() {
        // Arrange, Act
        let flat = flat(FILL).expect("a kernel that is laid out");

        // Assert: the state is n, the base and the length, a word of its
        // own though n is that length; the turns left come after it, the
        // store gives the next base and the length is left as it was.
        let body = &flat.bodies[0];
        assert_eq!(flat.graph.loops[0].init.len(), 3);
        assert_eq!(body.next.len(), 3);
        assert_eq!(body.graph.nodes[body.next[2] as usize], FNode::WVar(2));
        let FNode::MStore(at, value, base) = body.graph.nodes[body.next[1] as usize] else { panic!("no store") };
        assert_eq!(body.graph.nodes[base as usize], FNode::WVar(1));
        let (FNode::WMul(inside, _), FNode::WMul(same, _)) = (body.graph.nodes[at as usize], body.graph.nodes[value as usize]) else { panic!("no test") };
        assert_eq!(inside, same);
        let FNode::Lt(_, n) = body.graph.nodes[inside as usize] else { panic!("no test") };
        assert_eq!(body.graph.nodes[n as usize], FNode::WVar(2));
        assert!(body.graph.nodes.contains(&FNode::WVar(3)));
        assert!(!body.graph.nodes.contains(&FNode::WVar(4)));
    }

    #[test]
    fn an_entry_set_under_a_choice_is_one_store_under_the_test_too() {
        // Arrange: a[0] set to 7 where the call's second word is below 5.
        let text = "W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\nU 5\nS 5 6\nU 7\naset 4 3 8\naite 7 9 4\naget 10 3\nO 11\nQ 2\n";

        // Act
        let flat = flat(text).expect("a kernel that is laid out");

        // Assert: one store, at (test and 0 < n) times the address.
        let g = &flat.graph;
        let stores: Vec<&FNode> = g.nodes.iter().filter(|node| matches!(node, FNode::MStore(..))).collect();
        let [FNode::MStore(at, ..)] = stores[..] else { panic!("not one store") };
        let FNode::WMul(guard, _) = g.nodes[*at as usize] else { panic!("no test") };
        let FNode::And(test, inside) = g.nodes[guard as usize] else { panic!("no choice") };
        assert!(matches!(g.nodes[test as usize], FNode::Lt(..)));
        assert!(matches!(g.nodes[inside as usize], FNode::Lt(..)));
    }

    #[test]
    fn a_second_array_lies_where_the_first_ends() {
        // Arrange: two arrays of n and of m entries.
        let text = "W 0\nW 20\nU 100000000\nS 0 2\nS 1 2\nU 0\nanew 0 5\nanew 1 5\naget 7 5\naget 6 5\nwadd 8 9\nO 10\nQ 3 4\n";

        // Act
        let flat = flat(text).expect("a kernel that is laid out");

        // Assert: the second base is the first plus 32 n.
        let g = &flat.graph;
        let bases: Vec<FNode> = g.nodes.iter().copied().filter(|node| matches!(node, FNode::Base(_))).collect();
        let [FNode::Base(None), FNode::Base(Some(end))] = bases[..] else { panic!("not two bases") };
        let FNode::WAdd(first, size) = g.nodes[end as usize] else { panic!("no end") };
        assert_eq!(g.nodes[first as usize], FNode::Base(None));
        let FNode::ShlBy(_, n) = g.nodes[size as usize] else { panic!("no size") };
        assert_eq!(g.nodes[n as usize], FNode::Word(0));
    }

    #[test]
    fn an_array_read_after_an_entry_of_it_is_set_is_refused() {
        // Arrange: a[0] set, then the array as it was read.
        let text = "W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nU 7\naset 4 3 5\naget 4 3\naget 6 3\nwadd 7 8\nO 9\nQ 2\n";

        // Act
        let refused = flat(text).err().expect("a kernel that is refused");

        // Assert
        assert!(refused.contains("written in place"), "{refused}");
    }

    #[test]
    fn an_array_of_a_length_no_requirement_bounds_is_refused() {
        // Arrange: the same array, and no requirement.
        let text = "W 0\nU 0\nanew 0 1\naget 2 1\nO 3\n";

        // Act
        let refused = flat(text).err().expect("a kernel that is refused");

        // Assert
        assert!(refused.contains("below 2^32"), "{refused}");
    }
}
