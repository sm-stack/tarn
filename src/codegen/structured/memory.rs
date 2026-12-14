//! Byte addresses for one frame. Scratch is reused at terminal returns
//! and between siblings. Only simultaneously live intervals are disjoint.
use super::*;
use std::ops::Range;

pub(in crate::codegen) struct MemoryMap {
    outputs: usize,
    hash: Range<usize>,
    rom: Range<usize>,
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

    pub(super) fn check_array(built: &Structured, opt: &Options, lo: usize) -> Result<(), String> {
        if !lo.is_multiple_of(32) || Self::array_base(built, opt) > lo {
            return Err("scratch memory overlaps the first array or base is unaligned".into());
        }
        Ok(())
    }

    pub(super) fn new(low: &Lowered, opt: &Options, fed: &[usize]) -> Self {
        let outputs = Self::words(low.outputs.len());
        let start = Self::hash_start(opt.array_base);
        let hash = start..Self::slot(start, low.scratch_without(fed));
        let rom = opt.rom_scratch..Self::slot(opt.rom_scratch, usize::from(opt.rom_scratch != 0));
        let base = outputs.max(hash.end).max(rom.end);
        Self {
            outputs,
            hash,
            rom,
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
        private: bool,
    ) {
        let start = memory.max(self.base());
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
        let bottom = self
            .spills
            .end
            .max(inherited)
            .max(if private { self.feeds.end } else { 0 });
        self.pool = bottom..bottom;
    }

    pub(super) fn constant(&mut self) -> usize {
        let slot = self.pool.end;
        self.pool.end = Self::slot(slot, 1);
        slot
    }

    pub(super) fn reserve(&mut self, park: bool) -> (usize, usize) {
        let start = self.pool.end;
        self.parking = start..Self::slot(start, if park { 128 } else { 0 });
        (if park { start } else { 0 }, self.parking.end)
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
        for (i, (name, a)) in regions.iter().enumerate() {
            if a.start > a.end || a.start % 32 != 0 || a.end % 32 != 0 {
                return Err(format!("invalid memory region {name} {a:?}"));
            }
            // Terminal outputs may overwrite hash/ROM scratch, but writing
            // them must never destroy a value still waiting to be returned.
            if !matches!(*name, "zero" | "hash" | "ROM") && !a.is_empty() && a.start < self.outputs
            {
                return Err(format!("memory overlap: outputs and {name} {a:?}"));
            }
            if a.is_empty() {
                continue;
            }
            for (other, b) in &regions[..i] {
                if !b.is_empty() && a.start < b.end && b.start < a.end {
                    return Err(format!("memory overlap: {other} {b:?} and {name} {a:?}"));
                }
            }
        }
        Ok(())
    }

    // Preserve the exact gas model: reserved but untouched bytes cost nothing.
    pub(super) fn high_water(
        &self,
        touched: usize,
        top: usize,
        inner: usize,
        tables: usize,
    ) -> usize {
        let kept = if self.spills.is_empty() && top == 0 {
            0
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

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn detects_overlapping_live_regions() {
        let mut map = MemoryMap {
            outputs: 64,
            hash: 32..96,
            rom: 96..128,
            spills: 128..160,
            feeds: 160..224,
            pool: 224..256,
            parking: 256..320,
        };
        map.verify(3, 224).unwrap();
        map.rom = 64..96;
        assert!(map.verify(3, 224).unwrap_err().contains("hash"));
        map.rom = 96..128;
        assert!(map.verify(3, 256).unwrap_err().contains("pool"));
    }
}
