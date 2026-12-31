//! Breadth-first stack search. Nodes own ranges in one append-only buffer.
//! The table indexes those ranges, never determines traversal order.
use rustc_hash::FxBuildHasher;
use std::hash::BuildHasher;

use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

#[derive(Default)]
struct Census {
    visits: u64,
    duplicates: u64,
    relaxations: u64,
    lengths: u64,
    inverse: u64,
}

static TOTAL: [AtomicU64; 7] = [const { AtomicU64::new(0) }; 7];

pub fn census() -> [u64; 7] {
    TOTAL.each_ref().map(|n| n.load(Relaxed))
}

struct Node {
    start: u32,
    len: u32,
    parent: u32,
    cost: u32,
    step: u32,
    hash: u32,
    stale: bool,
}

impl Node {
    fn stack<'a>(&self, words: &'a [u32]) -> &'a [u32] {
        &words[self.start as usize..][..self.len as usize]
    }
}

/// The parent of the stack a search starts from.
const NONE: u32 = u32::MAX;

/// Open addressing with a generation per search. Reset keeps the allocation
/// but touches only the first few slots until the next search grows.
#[derive(Default)]
struct Seen {
    slots: Vec<Slot>,
    /// How many slots this round uses, a power of two, less one.
    mask: usize,
    round: u32,
}

#[derive(Clone, Copy, Default)]
struct Slot {
    round: u32,
    hash: u32,
    node: u32,
}

/// The slots a search starts with.
const FEW: usize = 1024;

impl Seen {
    /// Empties the table for a round of `size` slots, a power of two.
    fn start(&mut self, size: usize) {
        if self.slots.len() < size {
            self.slots.resize(size, Slot::default());
        }
        self.mask = size - 1;
        self.round = self.round.checked_add(1).unwrap_or_else(|| {
            self.slots.fill(Slot::default());
            1
        });
    }

    /// Probe until an empty slot or an exact stack match.
    fn find(&self, hash: u32, is: impl Fn(u32) -> bool) -> (usize, Option<u32>) {
        let mut at = hash as usize & self.mask;
        loop {
            let slot = self.slots[at];
            if slot.round != self.round {
                return (at, None);
            }
            if slot.hash == hash && is(slot.node) {
                return (at, Some(slot.node));
            }
            at = (at + 1) & self.mask;
        }
    }

    fn set(&mut self, at: usize, hash: u32, node: u32) {
        self.slots[at] = Slot {
            round: self.round,
            hash,
            node,
        };
    }

    /// Reinsert only the cheapest path to each stack.
    fn grow(&mut self, nodes: &[Node]) {
        self.start(4 * (self.mask + 1));
        for (k, node) in nodes.iter().enumerate().filter(|(_, node)| !node.stale) {
            let (at, _) = self.find(node.hash, |_| false);
            self.set(at, node.hash, k as u32);
        }
    }
}

#[derive(Default)]
pub(super) struct Search {
    words: Vec<u32>,
    nodes: Vec<Node>,
    seen: Seen,
    /// Visits since the last batch, including duplicates.
    reached: u64,
    stats: Option<Census>,
}

impl Search {
    /// Keep all three buffers across searches to avoid allocator churn.
    pub(super) fn reset(&mut self, start: &[u32]) {
        self.stats = super::counting().then(Census::default);
        self.words.clear();
        self.nodes.clear();
        self.seen.start(FEW);
        self.visit(start, NONE as usize, 0, 0, false);
        self.count();
    }

    /// Charge one expansion at a time, before testing another goal.
    pub(super) fn count(&mut self) {
        crate::effort::layouts(std::mem::take(&mut self.reached));
    }

    pub(super) fn measured(&self) {
        if let Some(c) = &self.stats {
            for (n, v) in TOTAL.iter().zip([
                1,
                c.visits,
                c.duplicates,
                c.relaxations,
                c.lengths,
                c.inverse,
                (self.seen.mask + 1) as u64,
            ]) {
                n.fetch_add(v, Relaxed);
            }
        }
    }

    pub(super) fn len(&self) -> usize {
        self.nodes.len()
    }

    pub(super) fn get(&self, at: usize) -> Option<(&[u32], u32)> {
        let node = &self.nodes[at];
        (!node.stale).then(|| (node.stack(&self.words), node.cost))
    }

    // A cheaper path supersedes a pending node, but any already recorded
    // goals and descendants still refer to the original path and cost.
    pub(super) fn visit(
        &mut self,
        stack: &[u32],
        parent: usize,
        cost: u32,
        step: usize,
        relax: bool,
    ) {
        self.reached += 1;
        if let Some(c) = &mut self.stats {
            c.visits += 1;
            c.lengths += stack.len() as u64;
            if let Some(last) = self.nodes.get(parent).map(|n| n.step as usize) {
                c.inverse += u64::from(
                    (0x90..=0x9f).contains(&step) && step == last
                        || step == 0x50 && ((0x80..=0x8f).contains(&last) || last >= 256),
                );
            }
        }
        let Self {
            words, nodes, seen, ..
        } = self;
        let whole = FxBuildHasher.hash_one(stack);
        let hash = (whole ^ whole >> 32) as u32;
        let next = u32::try_from(nodes.len()).expect("search exceeds the node index range");
        let (at, old) = seen.find(hash, |k| nodes[k as usize].stack(words) == stack);
        if let Some(old) = old {
            if let Some(c) = &mut self.stats {
                c.duplicates += 1;
            }
            let old = &mut nodes[old as usize];
            if !relax || old.cost <= cost {
                return;
            }
            if let Some(c) = &mut self.stats {
                c.relaxations += 1;
            }
            old.stale = true;
        }
        seen.set(at, hash, next);
        nodes.push(Node {
            start: u32::try_from(words.len()).expect("a search of fewer than 2^32 words"),
            len: stack.len() as u32,
            parent: parent as u32,
            cost,
            step: step as u32,
            hash,
            stale: false,
        });
        words.extend_from_slice(stack);
        // Stale nodes make this a conservative upper bound on occupancy.
        if 2 * nodes.len() > seen.mask {
            seen.grow(nodes);
        }
    }

    // Steps below 256 are single opcodes. Longer steps index a shared
    // list of immediate pushes and memory loads for this operation.
    pub(super) fn result(
        &self,
        mut at: usize,
        loads: &[(u32, usize, u32, Vec<u8>)],
    ) -> (Vec<u32>, u32, Vec<u8>) {
        let goal = &self.nodes[at];
        let mut bytes = Vec::new();
        while self.nodes[at].parent != NONE {
            let node = &self.nodes[at];
            if node.step < 256 {
                bytes.push(node.step as u8);
            } else {
                bytes.extend(loads[node.step as usize - 256].3.iter().rev());
            }
            at = node.parent as usize;
        }
        bytes.reverse();
        (goal.stack(&self.words).to_vec(), goal.cost, bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn growth_and_reset_preserve_first_visits() {
        // Arrange a cheaper replacement before growing the table.
        let mut search = Search::default();
        search.reset(&[]);
        search.visit(&[0], 0, 6, 0x80, true);
        search.visit(&[0], 0, 3, 0x81, true);
        for word in 1..FEW as u32 {
            search.visit(&[word], 0, 3, 0x80, true);
        }

        // Act
        let capacity = search.seen.slots.len();
        for word in 0..FEW as u32 {
            search.visit(&[word], 0, 4, 0x82, true);
        }
        search.count();

        // Assert
        assert!(capacity > FEW);
        assert_eq!(search.len(), FEW + 2);
        assert!(search.get(1).is_none());
        assert_eq!(search.result(2, &[]).2, [0x81]);
        search.seen.round = u32::MAX;
        search.reset(&[0]);
        assert_eq!(search.len(), 1);
        assert_eq!(search.seen.slots.len(), capacity);
        assert_eq!(search.get(0), Some((&[0][..], 0)));
    }

    #[test]
    fn colliding_hashes_probe_past_the_end() {
        // Arrange
        let mut seen = Seen::default();
        seen.start(4);
        seen.set(3, 7, 0);

        // Act
        let slot = seen.find(7, |node| node == 1);
        seen.set(slot.0, 7, 1);

        // Assert
        assert_eq!(slot, (0, None));
        assert_eq!(seen.find(7, |node| node == 0), (3, Some(0)));
        assert_eq!(seen.find(7, |node| node == 1), (0, Some(1)));
    }

    #[test]
    fn first_tie_wins_and_relaxation_keeps_old_paths() {
        let mut search = Search::default();
        search.reset(&[4]);
        let loads = [(7, 1, 6, vec![0x60, 0x20, 0x51])];
        search.visit(&[4, 7], 0, 6, 256, true);
        search.visit(&[4, 7], 0, 6, 0x80, true);
        assert_eq!(search.len(), 2);
        search.visit(&[7, 4], 1, 9, 0x90, true);
        search.visit(&[4, 7], 0, 3, 0x81, true);
        assert!(search.get(1).is_none());
        assert_eq!(
            search.result(2, &loads),
            (vec![7, 4], 9, vec![0x60, 0x20, 0x51, 0x90])
        );
        assert_eq!(search.result(3, &loads), (vec![4, 7], 3, vec![0x81]));
        search.reset(&[]);
        search.visit(&[4, 7], 0, 6, 256, false);
        search.visit(&[4, 7], 0, 3, 0x81, false);
        assert_eq!(search.len(), 2);
        assert_eq!(search.result(1, &loads).1, 6);
    }
}
