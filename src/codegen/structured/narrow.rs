//! The last step of an ordered frame. A jump to a place below 256 pushes one
//! byte for it and not two, at the same gas. No code falls into a block that
//! follows a RETURN, REVERT, JUMP or STOP, so such blocks may stand in any
//! order, and the ones most jumps lead to go first: the shared reverts, most
//! often. The dispatcher stays where the code starts. No instruction is
//! added, left out or replaced by one of another cost: every path keeps its
//! gas.
use super::*;
use std::sync::{Arc, Mutex};

/// The code cut after each instruction that nothing falls past, and the
/// places in it that hold a jump's target.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Blocks {
    /// Where each block starts, and the end of the code.
    at: Vec<usize>,
    /// Each jump, by the place of its two bytes: the block it lies in, the
    /// block it leads to and where in that the target is.
    jumps: Vec<(usize, usize, usize, usize)>,
}

/// Where each block starts in an order of them, and which jumps are wide.
struct Placed {
    starts: Vec<usize>,
    wide: Vec<bool>,
    size: usize,
}

impl Blocks {
    fn of(code: &[u8], sites: &[usize], relocs: &[RelocSite]) -> Option<Self> {
        let mut at = vec![0];
        let mut pc = 0;
        while pc < code.len() {
            // The bytes of a routine stay together.
            if let Some(whole) = relocs.iter().find(|r| r.at == pc) {
                pc += whole.len.max(1);
                continue;
            }
            let op = code[pc];
            pc += 1 + if (0x60..=0x7f).contains(&op) { usize::from(op - 0x5f) } else { 0 };
            if matches!(op, 0x00 | 0x56 | 0xf3 | 0xfd | 0xff) && code.get(pc) == Some(&0x5b) { at.push(pc); }
        }
        if pc != code.len() { return None; }
        at.push(pc);
        let block = |pc: usize| at.partition_point(|&start| start <= pc) - 1;
        let mut jumps = Vec::new();
        for &site in sites {
            let target = usize::from(u16::from_be_bytes([code[site], code[site + 1]]));
            if code[site - 1] != 0x61 || code.get(target) != Some(&0x5b) { return None; }
            jumps.push((site, block(site), block(target), target - at[block(target)]));
        }
        jumps.sort_unstable();
        Some(Blocks { at, jumps })
    }

    fn len(&self) -> usize { self.at.len() - 1 }

    /// The least code of this order: each jump narrow until its target is
    /// found past the 255th byte, which only ever moves the others back.
    fn place(&self, order: &[usize]) -> Placed {
        let mut wide = vec![false; self.jumps.len()];
        loop {
            // The bytes narrow jumps save in each block.
            let mut saved = vec![0; self.len()];
            for (jump, _) in self.jumps.iter().zip(&wide).filter(|(_, wide)| !**wide) { saved[jump.1] += 1; }
            let (mut starts, mut size) = (vec![0; self.len()], 0);
            for &b in order {
                starts[b] = size;
                size += self.at[b + 1] - self.at[b] - saved[b];
            }
            let mut settled = true;
            for k in 0..wide.len() {
                let (_, _, to, within) = self.jumps[k];
                let target = starts[to] + within - self.before(&wide, to, self.at[to] + within);
                if !wide[k] && target > 255 { (wide[k], settled) = (true, false); }
            }
            if settled { return Placed { starts, wide, size }; }
        }
    }

    /// How many narrow jumps lie in `block` before `pc`.
    fn before(&self, wide: &[bool], block: usize, pc: usize) -> usize {
        let from = self.jumps.partition_point(|jump| jump.0 < self.at[block]);
        self.jumps[from..].iter().zip(&wide[from..]).take_while(|(jump, _)| jump.0 < pc).filter(|(_, wide)| !**wide).count()
    }

    /// Where the byte at `pc` goes. The end of the code is in no block, and
    /// it stays the end.
    fn moved(&self, placed: &Placed, pc: usize) -> usize {
        if self.at.last() == Some(&pc) { return placed.size; }
        let b = self.at.partition_point(|&start| start <= pc) - 1;
        placed.starts[b] + pc - self.at[b] - self.before(&placed.wide, b, pc)
    }

    /// The order found by taking, while it helps, the block that saves the
    /// most by standing further ahead. The first stays the first.
    fn order(&self) -> Vec<usize> {
        let mut order: Vec<usize> = (0..self.len()).collect();
        let mut front = Front::of(self);
        let (mut best, mut near) = front.narrow(&order, 0, 0);
        loop {
            let mut found = None;
            for from in 2..order.len() {
                for to in 1..from.min(near + 1) {
                    let (narrow, _) = front.narrow(&order, from, to);
                    if narrow > best { (best, found) = (narrow, Some((from, to))); }
                }
            }
            let Some((from, to)) = found else { return order };
            order[to..=from].rotate_right(1);
            (best, near) = front.narrow(&order, 0, 0);
        }
    }
}

/// Score candidate orders by counting the jumps that save one byte.
/// Only blocks starting below 256 can contain a narrow target. The final
/// order still goes through `Blocks::place` for exact offsets.
struct Front {
    blocks: Vec<Block>,
    /// How many jumps lead to each target.
    reads: Vec<usize>,
    /// The last round that found each target narrow.
    narrow: Vec<u64>,
    round: u64,
}

#[derive(Default)]
struct Block {
    len: usize,
    /// The target of each jump in it, in the order of the code.
    jumps: Vec<usize>,
    /// Target index, offset in this block, and number of preceding jumps.
    targets: Vec<(usize, usize, usize)>,
}

impl Front {
    fn of(blocks: &Blocks) -> Self {
        let mut all: Vec<Block> = blocks.at.windows(2).map(|at| Block { len: at[1] - at[0], ..Block::default() }).collect();
        let mut reads = Vec::new();
        for &(_, from, to, within) in &blocks.jumps {
            let known = all[to].targets.iter().find(|target| target.1 == within).map(|target| target.0);
            let target = known.unwrap_or_else(|| {
                let pc = blocks.at[to] + within;
                let ahead = blocks.jumps.partition_point(|jump| jump.0 < pc)
                    - blocks.jumps.partition_point(|jump| jump.0 < blocks.at[to]);
                all[to].targets.push((reads.len(), within, ahead));
                reads.push(0);
                reads.len() - 1
            });
            reads[target] += 1;
            all[from].jumps.push(target);
        }
        Front { blocks: all, narrow: vec![0; reads.len()], reads, round: 0 }
    }

    /// Score a move from `from` to `to` without copying the order. Return
    /// the number of narrow jumps and of blocks starting below 256.
    /// Widening can only move targets later, so an unchanged count means
    /// that the set of narrow targets is stable.
    fn narrow(&mut self, order: &[usize], from: usize, to: usize) -> (usize, usize) {
        let Self { blocks, reads, narrow, round } = self;
        let mut last = None;
        loop {
            *round += 1;
            // Start optimistically. A stamp from this round also implies
            // membership in the previous round, even for a backward jump.
            let was = |narrow: &[u64], target: usize| last.is_none() || narrow[target] + 1 >= *round;
            let (mut start, mut count, mut near) = (0, 0, 0);
            for at in 0..order.len() {
                if start > 255 { break; }
                near += 1;
                let index = if at == to { from } else if at > to && at <= from { at - 1 } else { at };
                let block = &blocks[order[index]];
                let saved = |narrow: &[u64], jumps: &[usize]| jumps.iter().filter(|&&target| was(narrow, target)).count();
                for &(target, within, ahead) in &block.targets {
                    if was(narrow, target) && start + within - saved(narrow, &block.jumps[..ahead]) <= 255 {
                        narrow[target] = *round;
                        count += reads[target];
                    }
                }
                start += block.len - saved(narrow, &block.jumps);
            }
            if last == Some(count) { return (count, near); }
            last = Some(count);
        }
    }
}

/// How many bytes `narrow` leaves of `code`.
pub(super) fn narrowed(code: &[u8], jumps: &[usize], relocs: &[RelocSite]) -> usize {
    Blocks::of(code, jumps, relocs).map_or(code.len(), |blocks| blocks.place(&blocks.order()).size)
}

/// The same graph can emit different block lengths and jump targets.
/// Only an exact match of both allows reusing the placement.
#[derive(Default)]
pub(super) struct Placements(Mutex<HashMap<Blocks, Arc<(Vec<usize>, Placed)>>>);

impl Blocks {
    fn placement(&self, cache: Option<&Placements>) -> Arc<(Vec<usize>, Placed)> {
        if let Some(hit) = cache.and_then(|c| c.0.lock().unwrap().get(self).cloned()) {
            return hit;
        }
        let order = self.order();
        let placed = self.place(&order);
        let result = Arc::new((order, placed));
        if let Some(cache) = cache {
            let mut kept = cache.0.lock().unwrap();
            if kept.len() < 64 { kept.insert(self.clone(), result.clone()); }
        }
        result
    }
}

/// Reorder the blocks of `built`, an ordered frame that starts at offset 0,
/// and push each jump's target in as few bytes as it takes. `sites` are
/// other places in the code, and move with it.
pub(super) fn narrow(built: &mut Structured, sites: &mut [(usize, usize)]) {
    apply(built, sites, None)
}

pub(super) fn apply(built: &mut Structured, sites: &mut [(usize, usize)], cache: Option<&Placements>) {
    let Some(blocks) = Blocks::of(&built.code, &built.jumps, &built.relocs) else { return };
    let placement = blocks.placement(cache);
    let (order, placed) = &*placement;
    let moved = |pc: usize| blocks.moved(placed, pc);
    let mut code = Vec::with_capacity(placed.size);
    let (mut jumps, mut thin) = (Vec::new(), Vec::new());
    for &b in order {
        let mut from = blocks.at[b];
        let first = blocks.jumps.partition_point(|jump| jump.1 < b);
        for (&(site, _, to, within), &wide) in blocks.jumps[first..].iter().zip(&placed.wide[first..]).take_while(|(jump, _)| jump.1 == b) {
            let target = moved(blocks.at[to] + within);
            code.extend(&built.code[from..site - 1]);
            if wide {
                code.push(0x61);
                jumps.push(code.len());
                code.extend((target as u16).to_be_bytes());
            } else {
                thin.push(code.len() + 1);
                code.extend([0x60, target as u8]);
            }
            from = site + 2;
        }
        code.extend(&built.code[from..blocks.at[b + 1]]);
    }
    built.refs.iter_mut().for_each(|r| r.0 = moved(r.0));
    built.rom.iter_mut().flat_map(|(_, at)| at).for_each(|at| *at = moved(*at));
    sites.iter_mut().for_each(|s| s.0 = moved(s.0));
    built.calls.iter_mut().for_each(|c| c.0 = moved(c.0));
    built.relocs.iter_mut().for_each(|r| r.at = moved(r.at));
    built.heat.relocate(moved);
    built.loops_at.iter_mut().for_each(|l| l.0 = moved(l.0));
    built.loops_at.sort_unstable();
    built.marks.iter_mut().for_each(|m| m.0 = moved(m.0));
    built.methods.iter_mut().filter_map(|m| m.entry.as_mut()).for_each(|at| *at = moved(*at));
    (built.code, built.jumps, built.thin) = (code, jumps, thin);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn placement_requires_the_same_boundaries_and_jump_targets() {
        let cache = Placements::default();
        let mut blocks = Blocks { at: vec![0, 256, 320], jumps: vec![(1, 0, 1, 0)] };
        let first = blocks.placement(Some(&cache));
        assert!(Arc::ptr_eq(&first, &blocks.placement(Some(&cache))));
        assert_eq!(first.1.wide, [false]);

        blocks.jumps[0].3 = 1;
        assert_eq!(blocks.placement(Some(&cache)).1.wide, [true]);
        blocks.at[1] -= 1;
        assert_eq!(blocks.placement(Some(&cache)).1.wide, [false]);
    }

    /// Generate sorted, distinct jump sites with targets inside blocks.
    fn blocks(lens: &[usize], jumps: usize, mut next: impl FnMut(usize) -> usize) -> Blocks {
        let at: Vec<usize> = std::iter::once(0).chain(lens.iter().scan(0, |at, len| { *at += len; Some(*at) })).collect();
        let mut made = std::collections::BTreeMap::new();
        for _ in 0..jumps {
            let (from, to) = (next(lens.len()), next(lens.len()));
            // Three bytes for a jump, and half of the targets start a block.
            let (site, within) = (at[from] + 3 * next(lens[from] / 3) + 1, next(2) * 3 * next(lens[to] / 3));
            made.insert(site, (site, from, to, within));
        }
        Blocks { at, jumps: made.into_values().collect() }
    }

    #[test]
    fn prefix_scores_match_full_placement() {
        // Arrange: a generator of 48 bits, the same in every run.
        let mut seed = 7u64;
        let mut next = |below: usize| {
            seed = seed.wrapping_mul(0x5_deec_e66d).wrapping_add(11) & ((1 << 48) - 1);
            (seed >> 20) as usize % below
        };

        for round in 0..200 {
            let lens: Vec<usize> = (0..3 + next(30)).map(|_| 6 + next(60)).collect();
            let blocks = blocks(&lens, 1 + next(80), &mut next);
            let mut front = Front::of(&blocks);
            let order: Vec<usize> = (0..blocks.len()).collect();
            for _ in 0..20 {
                let from = 2 + next(blocks.len() - 2);
                let to = 1 + next(from - 1);
                let mut moved = order.clone();
                moved[to..=from].rotate_right(1);

                // Act
                let (narrow, near) = front.narrow(&order, from, to);

                // Assert
                let placed = blocks.place(&moved);
                assert_eq!(narrow, placed.wide.iter().filter(|&&wide| !wide).count(), "round {round}, {from} to {to}");
                assert_eq!(placed.size, blocks.at[blocks.len()] - narrow);
                assert_eq!(near, placed.starts.iter().filter(|&&start| start < 256).count());
            }
        }
    }
}
