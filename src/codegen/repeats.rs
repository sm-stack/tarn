//! What each search for the operands of one operation found, kept for when
//! the same is asked again. A frame is laid out many times, each time with
//! another schedule or another dispatch before its methods, and most of what
//! those builds ask is the same but for the numbers of the values. An answer
//! kept is the one the search gives, and counts as the work it took, so no
//! build changes by it.
use super::{Op, Options, IMM};
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::RefCell;
use std::sync::Arc;

/// A stack, what the moves to it cost and their bytes.
pub(super) type Arranged = (Vec<u32>, u32, Vec<u8>);

/// Per-thread byte budget for each cache. Once full, search again.
const ROOM: usize = 128 << 20;
/// A searched operation reads at most sixteen operands. Reserve the last
/// sixteen slot numbers for its immediates, leaving room for long stacks.
const PUSHED: u8 = 240;

/// All that a search reads, with each value by its place in `names`.
pub(super) struct Repeat<'a> {
    start: &'a [u32],
    key: Vec<u8>,
    names: Vec<u32>,
    small: bool,
}

/// The arrangements in one piece: for each the length of its stack and of
/// its bytes and its cost, then all stacks and all bytes.
struct Found {
    work: u64,
    /// All the answers begin with these words of the caller's stack.
    prefix: usize,
    each: Box<[(u16, u16, u32)]>,
    all: Box<[u8]>,
}

#[derive(Default)]
pub(super) struct Kept {
    earlier: Option<Arc<Kept>>,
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

impl Kept {
    /// Workers read a frozen snapshot and only write to their own tables.
    /// This keeps both the set of hits and the work independent of timing.
    pub(super) fn snapshot() -> Arc<Self> {
        Arc::new(KEPT.take())
    }

    pub(super) fn inherit(earlier: &Arc<Self>) {
        KEPT.with_borrow_mut(|kept| kept.earlier = Some(earlier.clone()));
    }

    pub(super) fn additions() -> Self {
        let mut added = KEPT.take();
        added.earlier = None;
        added
    }

    pub(super) fn restore(snapshot: Arc<Self>, batches: Vec<Self>) {
        let mut kept = Arc::into_inner(snapshot).expect("all workers joined");
        for batch in batches {
            // Admit only complete tables. Capacity never selects a subset
            // of keys according to hash iteration order.
            if kept.size + batch.size <= ROOM {
                for (key, answer) in batch.found {
                    if !kept.found.contains_key(&key) {
                        kept.size += answer.size(key.len());
                        kept.found.insert(key, answer);
                    }
                }
            }
            if kept.miss_size + batch.miss_size <= ROOM {
                for (key, miss) in batch.misses {
                    if !kept.misses.contains_key(&key) {
                        kept.miss_size += key.len() + size_of::<(Box<[u8]>, (bool, u64, u64))>();
                        kept.misses.insert(key, miss);
                    }
                }
            }
        }
        KEPT.set(kept);
    }
}

impl Found {
    fn size(&self, key: usize) -> usize {
        key + self.all.len() + size_of_val(&self.each[..]) + size_of::<(Box<[u8]>, Self)>()
    }
}

/// Count calls that reached the search, after all memo lookups. Keep the
/// keys themselves so the union across workers is exact.
#[derive(Default)]
pub(super) struct Counts {
    calls: u64,
    distinct: FxHashSet<Box<[u8]>>,
}

thread_local! {
    static COUNTS: RefCell<Option<Counts>> = const { RefCell::new(None) };
}

pub fn start_counting() {
    COUNTS.set(Some(Counts::default()));
}

pub fn counting() -> bool {
    COUNTS.with_borrow(Option::is_some)
}

pub(super) fn take_counts() -> Option<Counts> {
    COUNTS.take()
}

pub fn search_counts() -> Option<(u64, usize)> {
    take_counts().map(|counts| (counts.calls, counts.distinct.len()))
}

impl Counts {
    pub(super) fn merge(self) {
        COUNTS.with_borrow_mut(|counts| {
            let total = counts.as_mut().unwrap();
            total.calls += self.calls;
            total.distinct.extend(self.distinct);
        });
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn record(asked: Option<&Repeat>, start: &[u32], op: &Op, need: &[u32], dup_ok: &[bool], opt: &Options, deep: bool, mem: &[(u32, u16)]) {
    COUNTS.with_borrow_mut(|counts| {
        let Some(counts) = counts else { return };
        counts.calls += 1;
        let compact = asked.map(|r| r.key.clone()).or_else(|| Repeat::new(start, op, need, dup_ok, opt, deep, mem).map(|r| r.key));
        let mut key = match compact {
            Some(mut key) => { key.push(0); key }
            None => {
                // A stack with more names than a one-byte slot can hold.
                let reads: Vec<_> = start.iter().chain(&op.req).copied().filter(|&v| v & IMM == 0)
                    .map(|v| (need[v as usize], dup_ok[v as usize])).collect();
                let limits = (opt.max_moves, opt.slack, opt.max_swap, opt.reach, opt.kept_from, opt.runs, opt.places > 0, opt.array_base > 0);
                let mut key = format!("{:?}", (start, &op.req, &op.imms, &op.places, op.commutes, op.is_call(), reads, mem, limits)).into_bytes();
                key.push(1);
                key
            }
        };
        key.push(u8::from(deep) | u8::from(opt.small) << 1 | u8::from(opt.objects) << 2);
        counts.distinct.insert(key.into());
    });
}

impl<'a> Repeat<'a> {
    /// None where there are too many values for a byte each.
    pub(super) fn new(start: &'a [u32], op: &Op, need: &[u32], dup_ok: &[bool], opt: &Options, deep: bool, mem: &[(u32, u16)]) -> Option<Self> {
        let mut names: Vec<u32> = Vec::with_capacity(start.len());
        let mut key = Vec::with_capacity(64 + 2 * (start.len() + op.req.len()) + 40 * op.imms.len());
        let runs = if opt.objects { u64::MAX } else { opt.runs };
        for number in [opt.max_moves, opt.slack, opt.max_swap, opt.reach, opt.kept_from, start.len(), op.req.len(), op.imms.len()] {
            key.extend(u32::try_from(number).ok()?.to_le_bytes());
        }
        key.extend(runs.to_le_bytes());
        // With an array a short search that finds nothing goes on another way.
        let array = opt.array_base > 0;
        key.push(u8::from(opt.places > 0) | u8::from(op.commutes) << 1 | u8::from(op.is_call()) << 2 | u8::from(array) << 3
            | u8::from(deep) << 4 | u8::from(opt.objects) << 5);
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
        Some(Self { start, key, names, small: opt.small })
    }

    /// What the search found and the work it took, where it was made before.
    /// A cached miss still needs direct placement with the current inputs.
    pub(super) fn known(&self) -> Option<(Option<Vec<Arranged>>, u64)> {
        KEPT.with_borrow(|kept| {
            let key = &self.key[..];
            let Some(found) = kept.found.get(key).or_else(|| kept.earlier.as_ref()?.found.get(key)) else {
                // A retry for size may change the cost of a constant.
                let &(small, work, layouts) = kept.misses.get(key).or_else(|| kept.earlier.as_ref()?.misses.get(key))?;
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
                (self.start[..found.prefix].iter().copied().chain(stack).collect(), cost, next(len).to_vec())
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
        let mut prefix = self.start.len();
        for (stack, _, _) in found {
            prefix = self.start[..prefix].iter().zip(stack).take_while(|(a, b)| a == b).count();
            if prefix == 0 { break; }
        }
        let mut all = Vec::new();
        let mut each = Vec::with_capacity(found.len());
        for (stack, cost, bytes) in found {
            for &slot in &stack[prefix..] {
                let Some(name) = name(&self.names, slot) else { return };
                all.push(name);
            }
            all.extend(bytes);
            let (Ok(slots), Ok(len)) = (u16::try_from(stack.len() - prefix), u16::try_from(bytes.len())) else { return };
            each.push((slots, len, *cost));
        }
        let answer = Found { work, prefix, each: each.into(), all: all.into() };
        let size = answer.size(self.key.len());
        KEPT.with_borrow_mut(|kept| {
            if kept.size + size <= ROOM {
                kept.size += size;
                kept.found.insert(self.key.into(), answer);
            }
        });
    }
}

fn name(names: &[u32], slot: u32) -> Option<u8> {
    if slot & IMM != 0 {
        PUSHED.checked_add(u8::try_from(slot & !IMM).ok()?)
    } else {
        u8::try_from(names.iter().position(|&v| v == slot)?).ok().filter(|&at| at < PUSHED)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_cached_miss_replays_the_search_effort() {
        // Arrange
        let ask = |small| Repeat { start: &[], key: vec![1], names: vec![], small };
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
