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

// The slot points directly at a header. Parent links and breadth-first
// frontiers still use insertion indices, including superseded nodes.
const PARENT: usize = 0;
const COST: usize = 1;
const STEP: usize = 2;
const LEN: usize = 3;
const HASH: usize = 4;
const HEADER: usize = 5;
const STALE: u32 = 1 << 31;

fn stack_at(words: &[u32], offset: u32) -> &[u32] {
    let node = &words[offset as usize..];
    &node[HEADER..][..(node[LEN] & !STALE) as usize]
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
    fn grow(&mut self, starts: &[u32], words: &[u32]) {
        self.start(4 * (self.mask + 1));
        for &start in starts {
            let node = &words[start as usize..];
            if node[LEN] & STALE != 0 {
                continue;
            }
            let (at, _) = self.find(node[HASH], |_| false);
            self.set(at, node[HASH], start);
        }
    }
}

#[derive(Default)]
pub(super) struct Search {
    words: Vec<u32>,
    starts: Vec<u32>,
    seen: Seen,
    /// Visits since the last batch, including duplicates.
    reached: u64,
    stats: Option<Census>,
}

impl Search {
    pub(super) fn release_large(&mut self) {
        if self.words.capacity() > 256 * 1024 {
            *self = Self::default();
        }
    }

    /// Keep all three buffers across searches to avoid allocator churn.
    pub(super) fn reset(&mut self, start: &[u32]) {
        self.stats = super::counting().then(Census::default);
        self.words.clear();
        self.starts.clear();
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
        self.starts.len()
    }

    pub(super) fn get(&self, at: usize) -> Option<(&[u32], u32)> {
        let offset = self.starts[at];
        let node = &self.words[offset as usize..];
        (node[LEN] & STALE == 0).then(|| (stack_at(&self.words, offset), node[COST]))
    }

    /// A second identical SWAP or undoing a push reaches the parent
    /// at a strictly greater cost. Charge the visit without probing.
    pub(super) fn inverse(&mut self, words: usize) {
        self.reached += 1;
        if let Some(c) = &mut self.stats {
            c.visits += 1;
            c.duplicates += 1;
            c.lengths += words as u64;
            c.inverse += 1;
        }
    }

    pub(super) fn previous(&self, at: usize) -> (usize, bool) {
        let node = &self.words[self.starts[at] as usize..];
        let pushed = node[PARENT] != NONE
            && self.words[self.starts[node[PARENT] as usize] as usize + LEN] & !STALE
                < node[LEN] & !STALE;
        (node[STEP] as usize, pushed)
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
        }
        let Self {
            words,
            starts,
            seen,
            ..
        } = self;
        let whole = FxBuildHasher.hash_one(stack);
        let hash = (whole ^ whole >> 32) as u32;
        let next = u32::try_from(words.len()).expect("search exceeds the word index range");
        let (at, old) = seen.find(hash, |k| stack_at(words, k) == stack);
        if let Some(old) = old {
            if let Some(c) = &mut self.stats {
                c.duplicates += 1;
            }
            let old = &mut words[old as usize..];
            if !relax || old[COST] <= cost {
                return;
            }
            if let Some(c) = &mut self.stats {
                c.relaxations += 1;
            }
            old[LEN] |= STALE;
        }
        seen.set(at, hash, next);
        starts.push(next);
        words.extend_from_slice(&[parent as u32, cost, step as u32, stack.len() as u32, hash]);
        words.extend_from_slice(stack);
        // Stale nodes make this a conservative upper bound on occupancy.
        if 2 * starts.len() > seen.mask {
            seen.grow(starts, words);
        }
    }

    // Steps below 256 are single opcodes. Longer steps index a shared
    // list of immediate pushes and memory loads for this operation.
    pub(super) fn result(
        &self,
        mut at: usize,
        loads: &[(u32, usize, u32, Vec<u8>)],
    ) -> (Vec<u32>, u32, Vec<u8>) {
        let goal = self.starts[at];
        let mut bytes = Vec::new();
        loop {
            let node = &self.words[self.starts[at] as usize..];
            if node[PARENT] == NONE {
                break;
            }
            if node[STEP] < 256 {
                bytes.push(node[STEP] as u8);
            } else {
                bytes.extend(loads[node[STEP] as usize - 256].3.iter().rev());
            }
            at = node[PARENT] as usize;
        }
        bytes.reverse();
        (
            stack_at(&self.words, goal).to_vec(),
            self.words[goal as usize + COST],
            bytes,
        )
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

#[cfg(test)]
#[test]
fn arena_matches_reference_paths_including_relaxations_and_limits() {
    // The reference stores complete stacks and paths. Equality and the
    // cheapest cost alone decide whether a visit appends a node.
    let mut random = 31u32;
    let mut next = || {
        random = random.wrapping_mul(1664525).wrapping_add(1013904223);
        random >> 8
    };
    let mut search = Search::default();
    for limit in [10, 2048, 100_000] {
        let mut seen = std::collections::HashMap::new();
        let mut nodes = vec![(vec![1], 0u32, vec![])];
        search.reset(&[1]);
        seen.insert(vec![1], 0);
        let mut visits = 0;
        while nodes.len() < limit {
            let parent = next() as usize % nodes.len();
            let mut stack = (0..(next() % 11)).map(|_| next() % 11).collect::<Vec<_>>();
            if next() % 3 == 0 {
                stack = nodes[parent].0.clone();
            }
            let relax = next() % 2 == 0;
            let cost = next() % 49;
            let step = (0x80 + next() % 32) as u8;
            visits += 1;
            search.visit(&stack, parent, cost, step as usize, relax);
            if seen
                .get(&stack)
                .is_some_and(|&at| !relax || nodes[at].1 <= cost)
            {
                continue;
            }
            seen.insert(stack.clone(), nodes.len());
            let mut path = nodes[parent].2.clone();
            path.push(step);
            nodes.push((stack, cost, path));
        }
        assert_eq!(search.reached, visits);
        assert_eq!(search.len(), nodes.len());
        for (i, node) in nodes.iter().enumerate() {
            assert_eq!(search.get(i).is_some(), seen[&node.0] == i);
            assert_eq!(&search.result(i, &[]), node);
        }
    }
}
