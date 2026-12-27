//! Breadth-first stack search. Nodes own ranges in one append-only buffer.
//! The table indexes those ranges, never determines traversal order.
use hashbrown::{hash_table::Entry, HashTable};
use rustc_hash::FxBuildHasher;
use std::hash::BuildHasher;

struct Node {
    start: usize,
    len: usize,
    parent: usize,
    cost: u32,
    step: usize,
    stale: bool,
}

impl Node {
    fn stack<'a>(&self, words: &'a [u32]) -> &'a [u32] {
        &words[self.start..self.start + self.len]
    }
}

#[derive(Default)]
pub(super) struct Search {
    words: Vec<u32>,
    nodes: Vec<Node>,
    seen: HashTable<usize>,
}

impl Search {
    pub(super) fn reset(&mut self, start: &[u32]) {
        // Do not repeatedly clear a rare deep search's oversized table. The
        // buffers stay: to clear them costs nothing, and each one that is
        // given back and grown again can stay in the allocator of macOS, some
        // gigabytes in a build of many deep searches.
        if self.seen.capacity() > 16384 {
            self.seen = HashTable::default();
        }
        self.words.clear();
        self.nodes.clear();
        self.seen.clear();
        self.visit(start, usize::MAX, 0, 0, false);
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
        crate::effort::layout();
        let Self { words, nodes, seen } = self;
        let hash = |s: &[u32]| FxBuildHasher.hash_one(s);
        let next = nodes.len();
        match seen.entry(
            hash(stack),
            |&i| nodes[i].stack(words) == stack,
            |&i| hash(nodes[i].stack(words)),
        ) {
            Entry::Occupied(mut entry) => {
                let old = &mut nodes[*entry.get()];
                if !relax || old.cost <= cost {
                    return;
                }
                old.stale = true;
                *entry.get_mut() = next;
            }
            Entry::Vacant(entry) => {
                entry.insert(next);
            }
        }
        nodes.push(Node {
            start: words.len(),
            len: stack.len(),
            parent,
            cost,
            step,
            stale: false,
        });
        words.extend_from_slice(stack);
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
        while self.nodes[at].parent != usize::MAX {
            let node = &self.nodes[at];
            if node.step < 256 {
                bytes.push(node.step as u8);
            } else {
                bytes.extend(loads[node.step - 256].3.iter().rev());
            }
            at = node.parent;
        }
        bytes.reverse();
        (goal.stack(&self.words).to_vec(), goal.cost, bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
