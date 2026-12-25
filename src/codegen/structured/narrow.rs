//! The last step of an ordered frame. A jump to a place below 256 pushes one
//! byte for it and not two, at the same gas. No code falls into a block that
//! follows a RETURN, REVERT, JUMP or STOP, so such blocks may stand in any
//! order, and the ones most jumps lead to go first: the shared reverts, most
//! often. The dispatcher stays where the code starts. No instruction is
//! added, left out or replaced by one of another cost: every path keeps its
//! gas.
use super::*;

/// The code cut after each instruction that nothing falls past, and the
/// places in it that hold a jump's target.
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
        let mut best = self.place(&order);
        loop {
            let near = order.iter().filter(|&&b| best.starts[b] < 256).count();
            let mut found = None;
            for from in 2..order.len() {
                for to in 1..from.min(near + 1) {
                    let mut trial = order.clone();
                    let block = trial.remove(from);
                    trial.insert(to, block);
                    let placed = self.place(&trial);
                    if placed.size < best.size { (best, found) = (placed, Some(trial)); }
                }
            }
            match found {
                Some(trial) => order = trial,
                None => return order,
            }
        }
    }
}

/// How many bytes `narrow` leaves of `code`.
pub(super) fn narrowed(code: &[u8], jumps: &[usize], relocs: &[RelocSite]) -> usize {
    Blocks::of(code, jumps, relocs).map_or(code.len(), |blocks| blocks.place(&blocks.order()).size)
}

/// Reorder the blocks of `built`, an ordered frame that starts at offset 0,
/// and push each jump's target in as few bytes as it takes. `sites` are
/// other places in the code, and move with it.
pub(super) fn narrow(built: &mut Structured, sites: &mut [(usize, usize)]) {
    let Some(blocks) = Blocks::of(&built.code, &built.jumps, &built.relocs) else { return };
    let order = blocks.order();
    let placed = blocks.place(&order);
    let moved = |pc: usize| blocks.moved(&placed, pc);
    let mut code = Vec::with_capacity(placed.size);
    let (mut jumps, mut thin) = (Vec::new(), Vec::new());
    for &b in &order {
        let mut from = blocks.at[b];
        for (&(site, _, to, within), &wide) in blocks.jumps.iter().zip(&placed.wide).filter(|(jump, _)| jump.1 == b) {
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
    built.loops_at.iter_mut().for_each(|l| l.0 = moved(l.0));
    built.loops_at.sort_unstable();
    built.marks.iter_mut().for_each(|m| m.0 = moved(m.0));
    built.methods.iter_mut().filter_map(|m| m.entry.as_mut()).for_each(|at| *at = moved(*at));
    (built.code, built.jumps, built.thin) = (code, jumps, thin);
}
