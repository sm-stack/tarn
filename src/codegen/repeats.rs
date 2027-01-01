//! What each search for the operands of one operation found, kept for when
//! the same is asked again. A frame is laid out many times, each time with
//! another schedule or another dispatch before its methods, and most of what
//! those builds ask is the same but for the numbers of the values. An answer
//! kept is the one the search gives, and counts as the work it took, so no
//! build changes by it.
use super::{Op, Options, IMM};
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::hash::BuildHasher;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{LazyLock, RwLock};
use std::time::{Duration, Instant};

/// A stack, what the moves to it cost and their bytes.
pub(super) type Arranged = (Vec<u32>, u32, Vec<u8>);

/// Budget per table for a limited, serial search.
const ROOM: usize = 128 << 20;
/// A searched operation reads at most sixteen operands. Reserve the last
/// sixteen slot numbers for its immediates, leaving room for long stacks.
const PUSHED: u8 = 240;

/// All that a search reads, with each value by its place in `names`.
pub(super) struct Repeat<'a> {
    start: &'a [u32],
    key: Vec<u8>,
    names: Vec<u32>,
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
struct Kept {
    found: FxHashMap<Box<[u8]>, Found>,
    size: usize,
    // Keep misses separate so they never displace a cached answer. A miss
    // still counts against both the search budget and the trial limit.
    misses: FxHashMap<Box<[u8]>, (u64, u64)>,
    miss_size: usize,
}

thread_local! {
    static SCRATCH: RefCell<(Vec<u8>, Vec<u32>)> = const { RefCell::new((Vec::new(),Vec::new())) };
    static KEPT: RefCell<Kept> = RefCell::default();
}

// A limited search must see exactly its own sequence of hits. All other
// trials, including short-lived variant workers, share one budget. Never
// hold a lock across a search: racing misses may compute the same answer.
const SHARDS: usize = 128;
static SHARED: LazyLock<Shared> = LazyLock::new(|| Shared::new(512 << 20));

struct Shared {
    shards: [RwLock<Kept>; SHARDS],
    remaining: AtomicUsize,
}

impl Shared {
    fn new(bytes: usize) -> Self {
        Self { shards: std::array::from_fn(|_| RwLock::default()), remaining: bytes.into() }
    }

    fn shard(&self, key: &[u8]) -> &RwLock<Kept> {
        // Leave the low bits for the buckets within a shard.
        let hash = rustc_hash::FxBuildHasher.hash_one(key);
        &self.shards[(hash >> 32) as usize % SHARDS]
    }

    fn reserve(&self, bytes: usize) -> bool {
        self.remaining.try_update(Relaxed, Relaxed, |n| n.checked_sub(bytes)).is_ok()
    }

    fn clear(&self) {
        for shard in &self.shards {
            let old = std::mem::take(&mut *shard.write().unwrap());
            self.remaining.fetch_add(old.size + old.miss_size, Relaxed);
        }
    }
}

impl Kept {
    fn insert(&mut self, key: &[u8], answer: Result<Found, (u64, u64)>, pool: Option<&Shared>) {
        // Only the first writer pays, even when two workers finish together.
        if self.found.contains_key(key) || self.misses.contains_key(key) { return; }
        match answer {
            Ok(found) => {
                let size = found.size(key.len());
                if pool.map_or_else(|| self.size + size <= ROOM, |p| p.reserve(size)) {
                    self.size += size;
                    self.found.insert(key.into(), found);
                }
            }
            Err(miss) => {
                let size = key.len() + size_of::<(Box<[u8]>, (u64, u64))>();
                if pool.map_or_else(|| self.miss_size + size <= ROOM, |p| p.reserve(size)) {
                    self.miss_size += size;
                    self.misses.insert(key.into(), miss);
                }
            }
        }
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
    /// How many times a whole frame was laid out.
    frames: u64,
    /// How long each arm of the dispatch took by each form, and how often it
    /// was laid out so. Workers add up: it is not the time that passed.
    arms: BTreeMap<(Option<u32>, u8), (Duration, u32)>,
}

thread_local! {
    static COUNTS: RefCell<Option<Counts>> = const { RefCell::new(None) };
}

pub fn start_counting() {
    COUNTS.set(Some(Counts::default()));
}

/// Drop every answer. A search for size asks nothing that one for gas has
/// asked, and what that one kept would leave it no room.
pub fn forget() {
    KEPT.take();
    if !crate::effort::limited() { SHARED.clear(); }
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

/// The frames and the searches so far.
pub fn counted() -> Option<(u64, u64)> {
    COUNTS.with_borrow(|counts| counts.as_ref().map(|counts| (counts.frames, counts.calls)))
}

pub(super) fn frame() {
    COUNTS.with_borrow_mut(|counts| if let Some(counts) = counts { counts.frames += 1; });
}

pub(super) fn clock() -> Option<Instant> {
    counting().then(Instant::now)
}

pub(super) fn arm(selector: Option<u32>, form: u8, since: Option<Instant>) {
    let Some(since) = since else { return };
    COUNTS.with_borrow_mut(|counts| if let Some(counts) = counts {
        let (time, n) = counts.arms.entry((selector, form)).or_default();
        *time += since.elapsed();
        *n += 1;
    });
}

/// A line for each of the `most` arms that took longest, with its three
/// slowest forms.
pub fn slowest_arms(most: usize) -> Vec<String> {
    COUNTS.with_borrow(|counts| {
        let Some(counts) = counts else { return Vec::new() };
        let mut arms: BTreeMap<_, Vec<_>> = BTreeMap::new();
        for (&(id, form), &(time, n)) in &counts.arms { arms.entry(id).or_default().push((time, form, n)); }
        let mut arms: Vec<_> = arms.into_iter().map(|(id, forms)| (forms.iter().map(|f| f.0).sum::<Duration>(), id, forms)).collect();
        arms.sort_by_key(|arm| std::cmp::Reverse(arm.0));
        let all = arms.iter().map(|arm| arm.0).sum::<Duration>().as_secs_f64().max(1e-9);
        arms.into_iter().take(most).map(|(time, id, mut forms)| {
            forms.sort_by_key(|form| std::cmp::Reverse(form.0));
            let slow: String = forms.iter().take(3).map(|(time, form, n)| format!(", form {form} {:.3} s in {n}", time.as_secs_f64())).collect();
            format!("arm {} {:.3} s of {all:.3} s{slow}", id.map_or("-".into(), |id| format!("0x{id:08x}")), time.as_secs_f64())
        }).collect()
    })
}

impl Counts {
    pub(super) fn merge(self) {
        COUNTS.with_borrow_mut(|counts| {
            let total = counts.as_mut().unwrap();
            total.calls += self.calls;
            total.distinct.extend(self.distinct);
            total.frames += self.frames;
            for (arm, (time, n)) in self.arms {
                let sum = total.arms.entry(arm).or_default();
                (sum.0, sum.1) = (sum.0 + time, sum.1 + n);
            }
        });
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn record(asked: Option<&Repeat>, start: &[u32], op: &Op, need: &[u32], dup_ok: &[bool], opt: &Options, deep: bool, mem: &[(u32, u16)]) {
    COUNTS.with_borrow_mut(|counts| {
        let Some(counts) = counts else { return };
        counts.calls += 1;
        let compact = asked.map(|r| r.key.clone()).or_else(|| Repeat::new(start, op, need, dup_ok, opt, deep, mem).map(|mut r| std::mem::take(&mut r.key)));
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

impl Drop for Repeat<'_> {
    fn drop(&mut self) {
        self.key.clear();
        self.names.clear();
        SCRATCH.set((std::mem::take(&mut self.key),std::mem::take(&mut self.names)));
    }
}

impl<'a> Repeat<'a> {
    /// None where there are too many values for a byte each.
    pub(super) fn new(start: &'a [u32], op: &Op, need: &[u32], dup_ok: &[bool], opt: &Options, deep: bool, mem: &[(u32, u16)]) -> Option<Self> {
        let (mut key, mut names) = SCRATCH.take();
        names.reserve(start.len());
        key.reserve(64 + 2 * (start.len() + op.req.len()) + 40 * op.imms.len());
        let runs = if opt.objects { u64::MAX } else { opt.runs };
        for number in [opt.max_moves, opt.slack, opt.max_swap, opt.reach, opt.kept_from, start.len(), op.req.len(), op.imms.len()] {
            key.extend(u32::try_from(number).ok()?.to_le_bytes());
        }
        key.extend(runs.to_le_bytes());
        // With an array a short search that finds nothing goes on another way.
        let array = opt.array_base > 0;
        key.push(u8::from(opt.places > 0) | u8::from(op.commutes) << 1 | u8::from(op.is_call()) << 2 | u8::from(array) << 3
            | u8::from(deep) << 4 | u8::from(opt.objects) << 5 | u8::from(opt.small) << 6);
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
        Some(Self { start, key, names })
    }

    /// What the search found and the work it took, where it was made before.
    /// A cached miss still needs direct placement with the current inputs.
    pub(super) fn known(&self) -> Option<(Option<Vec<Arranged>>, u64)> {
        let lookup = |kept: &Kept| {
            let key = &self.key[..];
            let Some(found) = kept.found.get(key) else {
                let &(work, layouts) = kept.misses.get(key)?;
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
                let mut words = Vec::with_capacity(found.prefix + slots as usize);
                words.extend_from_slice(&self.start[..found.prefix]);
                words.extend(stack);
                (words, cost, next(len).to_vec())
            });
            Some((Some(each.collect()), found.work))
        };
        if crate::effort::limited() {
            KEPT.with_borrow(lookup)
        } else {
            lookup(&SHARED.shard(&self.key).read().unwrap())
        }
    }

    fn save(&self, answer: Result<Found, (u64, u64)>) {
        if crate::effort::limited() {
            KEPT.with_borrow_mut(|k| k.insert(&self.key, answer, None));
        } else {
            SHARED.shard(&self.key).write().unwrap().insert(&self.key, answer, Some(&SHARED));
        }
    }

    pub(super) fn keep(self, found: Option<&[Arranged]>, work: u64, layouts: u64) {
        let Some(found) = found else {
            self.save(Err((work, layouts)));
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
        self.save(Ok(answer));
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
        let ask = |small| Repeat { start: &[], key: vec![u8::from(small)], names: vec![] };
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

    #[test]
    fn variant_answers_use_the_readers_names_and_stay_out_of_limited_searches() {
        let ask = |v| Repeat { start: &[], key: vec![251, 42], names: vec![v] };
        std::thread::spawn(move || {
            ask(1).keep(Some(&[(vec![1], 3, vec![0x80])]), 77, 23);
        }).join().unwrap();
        assert_eq!(ask(9).known(), Some((Some(vec![(vec![9], 3, vec![0x80])]), 77)));
        std::thread::spawn(move || {
            crate::effort::limit(crate::effort::Effort::NONE, |_| unreachable!());
            assert_eq!(ask(9).known(), None);
            ask(9).keep(None, 4, 5);
            assert_eq!(ask(9).known(), Some((None, 4)));
            assert_eq!(crate::effort::done().layouts, 5);
        }).join().unwrap();
        assert_eq!(ask(2).known().unwrap().1, 77);
    }

    #[test]
    fn racing_writers_pay_once_and_shards_share_one_budget() {
        let size = 1 + size_of::<(Box<[u8]>, (u64, u64))>();
        let pool = Shared::new(size * 2);
        let add = |key: u8| pool.shard(&[key]).write().unwrap().insert(&[key], Err((1, 2)), Some(&pool));
        std::thread::scope(|scope| {
            for _ in 0..4 { scope.spawn(|| add(1)); }
        });
        assert_eq!(pool.remaining.load(Relaxed), size);
        add(2);
        add(3);
        assert!(pool.shard(&[2]).read().unwrap().misses.contains_key(&[2][..]));
        assert!(!pool.shard(&[3]).read().unwrap().misses.contains_key(&[3][..]));
        pool.clear();
        assert_eq!(pool.remaining.load(Relaxed), size * 2);
    }
}
