//! Byte addresses for one frame. Scratch is reused at terminal returns
//! and between siblings. Only simultaneously live intervals are disjoint.
use super::*;
use std::ops::Range;

pub(in crate::codegen) struct MemoryMap {
    outputs: usize,
    hash: Range<usize>,
    rom: Range<usize>,
    /// What effects store or read from offset 0 (`Lowered::windows`).
    windows: usize,
    spills: Range<usize>,
    feeds: Range<usize>,
    pool: Range<usize>,
    parking: Range<usize>,
}

impl MemoryMap {
    pub(in crate::codegen) fn slot(base: usize, index: usize) -> usize {
        base.checked_add(index.checked_mul(32).expect("memory size overflow"))
            .expect("memory offset overflow")
    }

    pub(in crate::codegen) fn words(n: usize) -> usize {
        Self::slot(0, n)
    }
    pub(in crate::codegen) fn aligned(end: usize) -> usize {
        Self::words(end.div_ceil(32))
    }
    pub(in crate::codegen) fn hash_start(lo: usize) -> usize {
        Self::words(usize::from(lo != 0))
    }

    pub(super) fn rom_start(low: &Lowered) -> usize {
        Self::slot(32, low.scratch())
    }

    pub(super) fn array_base(built: &Structured, opt: &Options) -> usize {
        Self::aligned(
            built
                .top
                .max(built.memory_end)
                .max(Self::slot(opt.rom_scratch, 1)),
        )
    }

    pub(super) fn check_array(built: &Structured, opt: &Options, lo: usize) -> Result<(), LayoutError> {
        if !lo.is_multiple_of(32) || Self::array_base(built, opt) > lo {
            return Err(LayoutError::ScratchOverlap { needed: Self::array_base(built, opt) });
        }
        Ok(())
    }

    pub(super) fn new(low: &Lowered, opt: &Options, fed: &[usize]) -> Self {
        let outputs = Self::words(low.outputs.len());
        let start = Self::hash_start(opt.array_base);
        let hash = start..Self::slot(start, low.scratch_without(fed));
        let rom = opt.rom_scratch..Self::slot(opt.rom_scratch, usize::from(opt.rom_scratch != 0));
        // Where a buffer leaves room for the words that are kept they lie below it.
        // The checker knows none once a buffer opens below one of them.
        let under = Self::aligned(low.windows(opt.image, true));
        let end = outputs.max(hash.end).max(rom.end).max(under);
        let windows = if super::super::builder::has_room(low, opt, end) { under } else { Self::aligned(low.windows(opt.image, false)) };
        let base = outputs.max(hash.end).max(rom.end).max(windows);
        Self {
            outputs,
            hash,
            rom,
            windows,
            spills: base..base,
            feeds: base..base,
            pool: base..base,
            parking: base..base,
        }
    }

    pub(super) fn base(&self) -> usize {
        self.spills.start
    }

    pub(super) fn allocate(
        &mut self,
        b: &mut Builder,
        feeds: Vec<Fed>,
        memory: usize,
        spill: &[u32],
        inherited: usize,
        low: &Lowered,
    ) {
        // The enclosing layout has already emitted all called frames.
        // Their high-water mark is the floor of this frame, including
        // explicitly requested permanent spills.
        self.spills = memory.max(self.base())..memory.max(self.base());
        let start = Self::slot(self.base(), spill.len());
        self.feeds = start..start;
        for fed in feeds {
            let at = self.feeds.end;
            self.feeds.end = at.checked_add(fed.size).expect("feed offset overflow");
            b.feeds.push((fed, at));
        }
        for &id in spill {
            b.spilled.insert(id, self.spills.end);
            self.spills.end = Self::slot(self.spills.end, 1);
        }
        // Sibling loops reuse the table area. The pool and spills live
        // across turns and must be above the widest table set.
        let tables = low.loops.iter().filter(|lp| lp.count.is_some()).map(|lp| {
            (0..lp.body.tables.len()).map(|t| lp.body.ops.iter().find_map(|op| match op {
                LOp::Pick(of, mask) if *of as usize == t => Some(*mask as usize + 1),
                _ => None,
            }).unwrap_or(0)).sum()
        }).max().unwrap_or(0);
        let bottom = inherited.max(Self::slot(self.feeds.end, tables));
        self.pool = bottom..bottom;
    }

    /// Spill from the top, so even a bottom word beyond SWAP16 can
    /// participate. Slots are reusable immediately after reconstruction.
    pub(in crate::codegen) fn restack(base: usize, start: &[u32], wanted: &[u32],
        imms: &[U256], places: &[Option<usize>]) -> Option<(u32, Vec<u8>)> {
        if start.len() > u16::MAX as usize || start.iter().any(|v| v & IMM != 0) { return None; }
        let slot = |i: usize| push_bytes(U256::from(MemoryMap::slot(base, i)));

        // Leave the common prefix on the stack. Spill just the suffix,
        // plus prefix values too deep to duplicate after rebuilding.
        let mut keep = start.iter().zip(wanted).take_while(|(x,y)| x == y).count();
        for (j,&v) in wanted.iter().enumerate().skip(keep) {
            if v & IMM != 0 { continue; }
            let i = start.iter().rposition(|&x| x == v)?;
            if i < keep && j - i > 16 { keep = i; }
        }
        let mut bytes = Vec::new();
        let mut cost = 0;
        for i in (keep..start.len()).rev() {
            if wanted[keep..].contains(&start[i]) {
                bytes.extend(slot(i));
                bytes.push(0x52);
                cost += 6;
            } else {
                bytes.push(0x50);
                cost += 2;
            }
        }
        for (j,&v) in wanted.iter().enumerate().skip(keep) {
            if v & IMM != 0 {
                if let Some(Some(addr)) = places.get((v & !IMM) as usize) {
                    bytes.extend(push_bytes(U256::from(*addr)));
                    bytes.push(0x51);
                    cost += 6;
                    continue;
                }
                let n = *imms.get((v & !IMM) as usize)?;
                cost += if n.is_zero() { 2 } else { 3 };
                bytes.extend(push_bytes(n));
            } else if let Some(depth) = wanted[..j].iter().rev().take(16).position(|&x| x == v) {
                bytes.push(0x80 + depth as u8);
                cost += 3;
            } else {
                let i = start.iter().rposition(|&x| x == v)?;
                if i < keep { return None; }
                bytes.extend(slot(i));
                bytes.push(0x51);
                cost += 6;
            }
        }
        Some((cost, bytes))
    }

    pub(super) fn constant(&mut self) -> usize {
        let slot = self.pool.end;
        self.pool.end = Self::slot(slot, 1);
        slot
    }

    pub(super) fn reserve(&mut self, slots: usize) -> (usize, usize) {
        let start = self.pool.end;
        self.parking = start..Self::slot(start, slots);
        (if slots > 0 { start } else { 0 }, self.parking.end)
    }

    /// Exclusive bound across every live caller window. Parking uses
    /// only the prefix actually touched, tracked by the emitter in inner.
    pub(super) fn caller_end(&self, top: usize, inner: usize, tables: usize) -> usize {
        let transient = if top == 0 { 0 } else { Self::slot(self.parking.end, top) };
        self.pool.end.max(self.spills.end).max(self.feeds.end)
            .max(transient).max(inner).max(tables)
    }

    pub(super) fn fed_top(&self) -> usize {
        self.feeds.end
    }

    pub(super) fn verify(&self, top: usize, tables: usize) -> Result<(), String> {
        let regions = [
            ("zero", 0..self.hash.start),
            ("hash", self.hash.clone()),
            ("ROM", self.rom.clone()),
            ("spills", self.spills.clone()),
            ("feeds", self.feeds.clone()),
            ("tables", self.feeds.end..tables),
            ("pool", self.pool.clone()),
            ("parking", self.parking.clone()),
            (
                "transient",
                self.parking.end..Self::slot(self.parking.end, top),
            ),
        ];
        crate::verify_ir::memory_map(self.outputs.max(self.windows), &regions)
    }

    // Preserve the exact gas model: reserved but untouched bytes cost nothing.
    pub(super) fn high_water(
        &self,
        touched: usize,
        top: usize,
        inner: usize,
        tables: usize,
    ) -> usize {
        let kept = if top == 0 {
            if self.spills.is_empty() { 0 } else { self.spills.end }
        } else {
            Self::slot(self.parking.end, top)
        };
        let feeds = if self.feeds.is_empty() {
            0
        } else {
            self.feeds.end
        };
        self.outputs
            .max(touched)
            .max(kept)
            .max(inner)
            .max(feeds)
            .max(tables)
            .max(self.rom.end)
    }
}

/// Look back through at most fifteen pushes/copies to a store to
/// exactly this aligned scratch word. Any other instruction (including
/// any memory effect) ends the search. Array operations have witnesses
/// and are excluded by the caller.
pub(super) fn scratch_window(ops: &mut Vec<&[u8]>) -> u32 {
    const DUPS: [u8; 16] = [0x80,0x81,0x82,0x83,0x84,0x85,0x86,0x87,
        0x88,0x89,0x8a,0x8b,0x8c,0x8d,0x8e,0x8f];
    let n = ops.len();
    let addr = ops[n-2];
    if addr[0] != 0x5f && addr.last().unwrap() % 32 != 0 { return 0; }
    let mut store = n-2;
    while store > 0 && n-2-store < 16 && matches!(ops[store-1][0], 0x5f..=0x8f) {
        store -= 1;
    }
    if store < 2 || ops[store-1] != [0x52] || ops[store-2] != addr { return 0; }
    let gap = n-2-store;
    let cost = if addr[0] == 0x5f { 5 } else { 6 };
    if ops[n-1] == [0x52] {
        // Preserve the first store's consumption of its value.
        ops.splice(store-2..store, [&[0x50][..]]);
        return cost - 2;
    }
    if store >= 3 && matches!(ops[store-3][0], 0x80..=0x8f) {
        // The original copy survives the store, below the intervening pushes.
        let d = usize::from(ops[store-3][0] - 0x80) + gap;
        if d < 16 {
            ops.truncate(n-2);
            ops.push(&DUPS[d..=d]);
            return cost - 3;
        }
    }
    if gap == 0 {
        ops.truncate(n-2);
        ops.insert(store-2, &[0x80]);
        return cost - 3;
    }
    0
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn detects_overlapping_live_regions() {
        let mut map = MemoryMap {
            outputs: 64,
            hash: 32..96,
            rom: 96..128,
            windows: 128,
            spills: 128..160,
            feeds: 160..224,
            pool: 224..256,
            parking: 256..320,
        };
        map.verify(3, 224).unwrap();
        assert_eq!(map.caller_end(0, 0, 224), 256);
        assert_eq!(map.caller_end(0, 288, 224), 288);
        assert_eq!(map.caller_end(3, 288, 224), 416);
        map.rom = 64..96;
        assert!(map.verify(3, 224).unwrap_err().contains("hash"));
        map.rom = 96..128;
        assert!(map.verify(3, 256).unwrap_err().contains("pool"));
        map.windows = 160;
        assert!(map.verify(3, 224).unwrap_err().contains("spills"));
    }
}
