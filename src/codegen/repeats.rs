//! What each search for the operands of one operation found, kept for when
//! the same is asked again. A frame is laid out many times, each time with
//! another schedule or another dispatch before its methods, and most of what
//! those builds ask is the same but for the numbers of the values. An answer
//! kept is the one the search gives, and counts as the work it took, so no
//! build changes by it.
use super::{Op, Options, IMM};
use rustc_hash::FxHashMap;
use std::cell::RefCell;

/// A stack, what the moves to it cost and their bytes.
pub(super) type Arranged = (Vec<u32>, u32, Vec<u8>);

/// Per-thread byte budget for each cache. Once full, search again.
const ROOM: usize = 128 << 20;
/// A slot is one byte: the place of its value in `names`, or this and the
/// number of an immediate.
const PUSHED: u8 = 0x80;

/// All that a search reads, with each value by its place in `names`.
pub(super) struct Repeat {
    key: Vec<u8>,
    names: Vec<u32>,
    small: bool,
}

/// The arrangements in one piece: for each the length of its stack and of
/// its bytes and its cost, then all stacks and all bytes.
struct Found {
    work: u64,
    each: Box<[(u16, u16, u32)]>,
    all: Box<[u8]>,
}

#[derive(Default)]
struct Kept {
    found: FxHashMap<Box<[u8]>, Found>,
    size: usize,
    // Keep misses separate so they never displace a cached answer. A miss
    // still counts against both the search budget and the trial limit.
    misses: FxHashMap<Box<[u8]>, (bool, u64, u64)>,
    miss_size: usize,
}

thread_local! {
    static KEPT: RefCell<Kept> = RefCell::default();
}

impl Repeat {
    /// None where there are too many values for a byte each.
    pub(super) fn new(start: &[u32], op: &Op, need: &[u32], dup_ok: &[bool], opt: &Options, mem: &[(u32, u16)]) -> Option<Self> {
        let mut names: Vec<u32> = Vec::with_capacity(start.len());
        let mut key = Vec::with_capacity(64 + 2 * (start.len() + op.req.len()) + 40 * op.imms.len());
        let runs = if opt.objects { u64::MAX } else { opt.runs };
        for number in [opt.max_moves, opt.slack, opt.max_swap, opt.reach, opt.kept_from, start.len(), op.req.len(), op.imms.len()] {
            key.extend(u32::try_from(number).ok()?.to_le_bytes());
        }
        key.extend(runs.to_le_bytes());
        // With an array a short search that finds nothing goes on another way.
        let array = opt.array_base > 0;
        key.push(u8::from(opt.places > 0) | u8::from(op.commutes) << 1 | u8::from(op.is_call()) << 2 | u8::from(array) << 3);
        for &slot in start.iter().chain(&op.req) {
            if slot & IMM == 0 && !names.contains(&slot) { names.push(slot); }
            key.push(name(&names, slot)?);
        }
        // Of the reads ahead a search asks only whether there are any, and
        // whether there are more than this operation's.
        for &v in &names {
            let used = op.req.iter().filter(|&&r| r == v).count() as u32;
            let left = need[v as usize];
            key.push(u8::from(left == 0) | u8::from(left == used) << 1 | u8::from(dup_ok[v as usize]) << 2);
        }
        for (k, imm) in op.imms.iter().enumerate() {
            key.extend(imm.to_le_bytes::<32>());
            key.extend(op.places.get(k).copied().flatten().map_or(u64::MAX, |at| at as u64).to_le_bytes());
        }
        for &(v, place) in mem.iter().filter(|(v, _)| op.req.contains(v)) {
            key.push(name(&names, v)?);
            key.extend(place.to_le_bytes());
        }
        Some(Self { key, names, small: opt.small })
    }

    /// What the search found and the work it took, where it was made before.
    /// A cached miss still needs direct placement with the current inputs.
    pub(super) fn known(&self) -> Option<(Option<Vec<Arranged>>, u64)> {
        KEPT.with_borrow(|kept| {
            let Some(found) = kept.found.get(&self.key[..]) else {
                // A retry for size may change the cost of a constant.
                let &(small, work, layouts) = kept.misses.get(&self.key[..])?;
                if small != self.small { return None; }
                crate::effort::layouts(layouts);
                return Some((None, work));
            };
            let mut all = &found.all[..];
            let mut next = |len: u16| { let (part, rest) = all.split_at(len.into()); all = rest; part };
            let each = found.each.iter().map(|&(slots, len, cost)| {
                let stack = next(slots).iter().map(|&s| match s.checked_sub(PUSHED) {
                    Some(k) => IMM | u32::from(k),
                    None => self.names[s as usize],
                });
                (stack.collect(), cost, next(len).to_vec())
            });
            Some((Some(each.collect()), found.work))
        })
    }

    pub(super) fn keep(self, found: Option<&[Arranged]>, work: u64, layouts: u64) {
        let Some(found) = found else {
            let size = self.key.len() + size_of::<(Box<[u8]>, (bool, u64, u64))>();
            KEPT.with_borrow_mut(|kept| {
                if kept.miss_size + size <= ROOM {
                    kept.miss_size += size;
                    kept.misses.insert(self.key.into(), (self.small, work, layouts));
                }
            });
            return;
        };
        let mut all = Vec::new();
        let mut each = Vec::with_capacity(found.len());
        for (stack, cost, bytes) in found {
            for &slot in stack {
                let Some(name) = name(&self.names, slot) else { return };
                all.push(name);
            }
            all.extend(bytes);
            each.push((stack.len() as u16, bytes.len() as u16, *cost));
        }
        let size = self.key.len() + all.len() + size_of_val(&each[..]) + size_of::<(Box<[u8]>, Found)>();
        KEPT.with_borrow_mut(|kept| {
            if kept.size + size <= ROOM {
                kept.size += size;
                kept.found.insert(self.key.into(), Found { work, each: each.into(), all: all.into() });
            }
        });
    }
}

fn name(names: &[u32], slot: u32) -> Option<u8> {
    let (at, flag) = match slot & IMM {
        0 => (names.iter().position(|&v| v == slot)?, 0),
        _ => ((slot & !IMM) as usize, PUSHED),
    };
    u8::try_from(at).ok().filter(|&at| at < PUSHED).map(|at| at | flag)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_cached_miss_replays_the_search_effort() {
        // Arrange
        let ask = |small| Repeat { key: vec![1], names: vec![], small };
        ask(false).keep(None, 10, 17);
        let before = crate::effort::done().layouts;

        // Act
        let retry = ask(true).known();
        let hit = ask(false).known();

        // Assert
        assert_eq!(retry, None);
        assert_eq!(hit, Some((None, 10)));
        assert_eq!(crate::effort::done().layouts - before, 17);
    }
}
