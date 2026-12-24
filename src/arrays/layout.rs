use super::analysis::{is_bit, Store, Stores};
use super::Why;
use crate::bounds::{Cut, Test};
use crate::graph::{Body, FGraph, FNode};
use ruint::aliases::U256;
use std::collections::HashMap;

/// One unit as it is flattened.
pub(super) struct Unit<'a> {
    pub(super) g: &'a FGraph,
    pub(super) flat: FGraph,
    pub(super) to: Vec<u32>,
    /// Of each array node: the node its length is, and the array of the
    /// kernel or the parameter whose place it has.
    pub(super) len: Vec<u32>,
    pub(super) root: Vec<Option<u32>>,
    /// Byte displacement and capacity by array root. A parameter has a
    /// fixed location only when all callers agree.
    pub(super) fixed: HashMap<u32, (usize, usize)>,
    /// Entry addresses by region and offset. A write has an independent
    /// ordering edge, so only writes may consume a previous version's hit.
    pub(super) entries: HashMap<(u32, u32), u32>,
    /// The stores each array may be in, how many writes came before it, and
    /// whether it was overwritten already where a loop took it and left it.
    pub(super) stores: Vec<Stores>,
    pub(super) born: Vec<usize>,
    pub(super) stale: Vec<bool>,
    /// The writes so far, and the last one to each store.
    pub(super) clock: usize,
    pub(super) written: HashMap<Store, usize>,
    /// When each loop ran, and which of the arrays it took were overwritten.
    pub(super) ran: HashMap<u32, (usize, Vec<bool>)>,
    /// The loops of the source, as they are in `flat`.
    pub(super) loops: HashMap<u32, u32>,
    pub(super) why: HashMap<u32, Why>,
    /// The reads and stores to hold to tests of the source (`hold`).
    pub(super) holds: Vec<(u32, bool, Vec<Test>)>,
}

impl Unit<'_> {
    pub(super) fn word(&mut self, node: FNode) -> u32 {
        self.flat.node(node)
    }

    /// Stable slots stay below the frame. Fresh results in increasing
    /// allocation order can slide directly. Otherwise stage all changed
    /// payloads above the high water mark before reusing the old frame.
    pub(super) fn pack(
        &mut self,
        body: &Body,
        words: usize,
        arrays: u32,
        floor: u32,
        high: u32,
        next: &mut [u32],
    ) -> Result<u32, String> {
        let changed: Vec<_> = body
            .anext
            .iter()
            .enumerate()
            .filter(|&(j, &a)| self.root[a as usize] != Some(j as u32))
            .map(|(j, &a)| (j, a))
            .collect();
        if changed.is_empty() {
            return Ok(floor);
        }
        let roots: Vec<_> = changed
            .iter()
            .map(|&(_, a)| self.root[a as usize])
            .collect();
        // A zero-trip nested loop can still point below this frame.
        // Only local allocations are ordered by their node numbers.
        let slide = roots.iter().all(|r| {
            r.is_some_and(|k| {
                k >= arrays
                    && matches!(
                        self.g.nodes[(k - arrays) as usize],
                        FNode::ANew(..) | FNode::ALit(..) | FNode::AIte(..)
                    )
            })
        }) && roots.windows(2).all(|pair| pair[0] < pair[1]);
        let stride = self.word(FNode::Num(U256::from(32)));
        let mut cursor = if slide { floor } else { high };
        // No destructive transfer before the final observations of this turn.
        for &value in next.iter().chain(&[high]) {
            cursor = self.word(FNode::After(cursor, value));
        }
        if !slide {
            for &(j, a) in &changed {
                let target = self.word(FNode::Reserve(cursor, self.len[a as usize]));
                let bytes = self.sized(a);
                let dst = self.word(FNode::MemCopy(next[words + j], bytes, target));
                next[words + j] = dst;
                cursor = self.word(FNode::WAdd(dst, bytes));
            }
            cursor = self.word(FNode::After(floor, cursor));
        }
        for &(j, a) in &changed {
            let src = self.word(FNode::WSub(next[words + j], stride));
            let payload = self.sized(a);
            let bytes = self.word(FNode::WAdd(payload, stride));
            let header = self.word(FNode::MemCopy(src, bytes, cursor));
            let base = self.word(FNode::WAdd(header, stride));
            next[words + j] = base;
            cursor = self.word(FNode::WAdd(base, payload));
        }
        Ok(cursor)
    }

    /// Scratch begins after *all* allocations, including future ones
    /// which must still read as zero. Counts are separately checked at
    /// ANew. Never use a not-yet-available value to form this address.
    pub(super) fn scratch(&mut self, saved: &mut Option<u32>) -> Result<u32, String> {
        if let Some(base) = *saved {
            return Ok(base);
        }
        let mut base = self.word(FNode::Base(None));
        for (a, node) in self.g.nodes.iter().enumerate() {
            if let FNode::ANew(n, _) = *node {
                let count = match self.g.nodes[n as usize] {
                    FNode::Num(x) => self.word(FNode::Num(x)),
                    _ if self.to[n as usize] != u32::MAX => self.to[n as usize],
                    _ => {
                        return Err(
                            "a scratch operation precedes a dynamic array length it needs".into(),
                        )
                    }
                };
                let bytes = self.times32(count, Why::Size(a as u32));
                // A previous bulk copy may already have used this shift as an offset.
                self.why.insert(bytes, Why::Size(a as u32));
                base = self.word(FNode::WAdd(base, bytes));
            }
        }
        *saved = Some(base);
        Ok(base)
    }

    /// A node made here, with what it is to the checker.
    pub(super) fn made(&mut self, node: FNode, why: Why) -> u32 {
        let id = self.word(node);
        self.why.entry(id).or_insert(why);
        id
    }

    /// 32 times a node: an entry's offset, a stretch's bytes.
    pub(super) fn times32(&mut self, x: u32, why: Why) -> u32 {
        let five = self.word(FNode::Num(U256::from(5)));
        self.made(FNode::ShlBy(five, x), why)
    }

    /// The bytes array `a` takes, 32 times its length. Where the same
    /// shift was made as an offset, for a copy over the array, it is
    /// the size from here on: the checker adds a size to a start as
    /// where the next array starts, and takes one as a copy's length.
    pub(super) fn sized(&mut self, a: u32) -> u32 {
        let size = self.times32(self.len[a as usize], Why::Size(a));
        self.why.insert(size, Why::Size(a));
        size
    }

    /// Whether a write may have reached array `a` since it was made, by its
    /// own name or by that of another in the same store.
    pub(super) fn gone(&self, a: u32) -> bool {
        let a = a as usize;
        self.stale[a] || self.stores[a].iter().any(|s| self.written.get(s).is_some_and(|&at| at > self.born[a]))
    }

    /// A write to array `a`: each other array that may be in its store is
    /// not to be read again. What the write leaves is made after it.
    pub(super) fn write(&mut self, a: u32) {
        self.clock += 1;
        for s in &self.stores[a as usize] {
            self.written.insert(*s, self.clock);
        }
    }

    /// Array `id` is `a` under another name.
    pub(super) fn same(&mut self, id: usize, a: u32) {
        (self.born[id], self.stale[id]) = (self.born[a as usize], self.stale[a as usize]);
    }

    /// An array the source may still read.
    pub(super) fn live(&self, a: u32, by: &str) -> Result<(), String> {
        match self.gone(a) {
            true => Err(format!("{by} reads array node {a} after an entry of it was set or a loop or a function wrote it: an array is written in place")),
            false => Ok(()),
        }
    }

    /// 1 where entry `i` of array `a` is one of its entries, and the
    /// address of that entry.
    pub(super) fn entry(&mut self, a: u32, i: u32) -> (u32, u32) {
        let (base, len, at) = (
            self.to[a as usize],
            self.len[a as usize],
            self.to[i as usize],
        );
        let inside = self.made(FNode::Lt(at, len), Why::Inside(i, a));
        let offset = self.times32(at, Why::Off(i));
        (inside, self.made(FNode::WAdd(base, offset), Why::Plain))
    }

    pub(super) fn location(&self, a: u32) -> Option<(usize, usize)> {
        self.fixed.get(&self.root[a as usize]?).copied()
    }

    /// The address of a proven in-bounds entry. Record a displacement
    /// only for a literal that fits the fixed payload.
    pub(super) fn address(&mut self, a: u32, i: u32, store: bool) -> u32 {
        let (base, at) = (self.to[a as usize], self.to[i as usize]);
        let offset = self.times32(at, Why::Off(i));
        let mut root = base;
        while let FNode::MStore(_, _, prev) = self.flat.nodes[root as usize] {
            root = prev;
        }
        if store {
            if let Some(&addr) = self.entries.get(&(root, offset)) {
                return addr;
            }
        }
        let direct = self.location(a).and_then(|(start, len)| {
            let FNode::Num(k) = self.g.nodes[i as usize] else {
                return None;
            };
            let k = usize::try_from(k).ok()?;
            (k < len).then(|| Why::Direct(start + 32 * k))
        });
        // A distinct literal store can use the current base. Keeping the
        // root live for it would force a redundant copy after unrolling.
        let from = if store && direct.is_none() {
            root
        } else {
            base
        };
        let addr = self.made(FNode::WAdd(from, offset), direct.unwrap_or(Why::Plain));
        self.entries.entry((root, offset)).or_insert(addr);
        addr
    }

    /// `v` stored at entry `i` of array `a` where `test` is not zero and
    /// the entry is one of the array's; else 0 stored at address 0. `is`
    /// is the source's node the array then is.
    pub(super) fn store(&mut self, a: u32, i: u32, v: u32, test: Option<u32>, is: u32) -> u32 {
        let (inside, address) = self.entry(a, i);
        let guard = match test {
            Some(test) => self.made(FNode::And(test, inside), Why::Plain),
            None => inside,
        };
        let at = self.made(FNode::WMul(guard, address), Why::Plain);
        let value = self.made(FNode::WMul(guard, self.to[v as usize]), Why::Mask(v));
        self.made(
            FNode::MStore(at, value, self.to[a as usize]),
            Why::Store(is),
        )
    }

    /// The word `set` where the test `c` is not zero and `clear` where
    /// it is: one choice, or two where the test is taken a side at a
    /// time (`bounds::Cut`), the second side tested only where the first
    /// leaves the test open, so that the layout computes it there.
    pub(super) fn choice(&mut self, cuts: &HashMap<u32, Cut>, c: u32, set: u32, clear: u32) -> u32 {
        let (o, flip) = crate::bounds::base(self.g, c);
        let Some(cut) = cuts.get(&o) else {
            // On the test a choice between words is on, where one is on
            // the same node: the layout makes one branch of the two.
            let other = self.g.nodes.iter().find_map(|node| match *node {
                FNode::Ite(d, ..) if crate::bounds::base(self.g, d).0 == o => {
                    Some((d, crate::bounds::base(self.g, d).1))
                }
                _ => None,
            });
            return match other {
                Some((d, turned)) if turned != flip => {
                    self.word(FNode::Ite(self.to[d as usize], clear, set))
                }
                Some((d, _)) => self.word(FNode::Ite(self.to[d as usize], set, clear)),
                None => self.word(FNode::Ite(self.to[c as usize], set, clear)),
            };
        };
        let (set, clear) = if flip { (clear, set) } else { (set, clear) };
        let (first, second) = (self.to[cut.first as usize], self.to[cut.second as usize]);
        // Either way the word the two tests share is on the side taken
        // of both, where the layout makes one block of it
        // (`structured::shared_pairs`): where both must hold, each is
        // tested for not holding.
        let (first, second, shared, rest) = match cut.and {
            true => (self.not(first), self.not(second), clear, set),
            false => (first, second, set, clear),
        };
        let inner = self.word(FNode::Ite(second, shared, rest));
        self.word(FNode::Ite(first, shared, inner))
    }

    /// A test that holds where `test` does not: what it is the ISZERO
    /// of, or its ISZERO.
    fn not(&mut self, test: u32) -> u32 {
        match self.flat.nodes[test as usize] {
            FNode::IsZero(of) => of,
            _ => self.word(FNode::IsZero(test)),
        }
    }

    /// The read or store `node`, of an entry with no test of its index,
    /// may run only where `tests` came out so. One that is also made
    /// where nothing is asked may run anywhere.
    pub(super) fn hold(&mut self, node: u32, fresh: bool, tests: &[Test]) {
        self.holds.push((node, fresh, tests.to_vec()));
    }

    /// What `hold` was told, once every node has its place: a test may
    /// be a node that comes after the read it is on the way to.
    pub(super) fn held(&mut self) {
        let mut free: Vec<u32> = Vec::new();
        for (node, fresh, tests) in std::mem::take(&mut self.holds) {
            let tests: Vec<Test> = tests
                .iter()
                .map(|&(t, nz)| (self.to[t as usize], nz))
                .collect();
            match self.flat.held.get(&node) {
                _ if tests.is_empty() || free.contains(&node) => {
                    self.flat.held.remove(&node);
                    free.push(node);
                }
                None if !fresh => {}
                Some(known) if known.iter().all(|t| tests.contains(t)) => {}
                _ => {
                    self.flat.held.insert(node, tests);
                }
            }
        }
    }

    /// A node that is 0 or 1 and not zero where `c` is not.
    pub(super) fn bit(&mut self, c: u32) -> u32 {
        let at = self.to[c as usize];
        if is_bit(self.g, c) {
            return at;
        }
        let zero = self.word(FNode::IsZero(at));
        self.word(FNode::IsZero(zero))
    }
}
