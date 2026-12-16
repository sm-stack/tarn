use super::MemoryMap;
use crate::lower::{window, LOp, Lowered};

/// A hash of parts some of which are the results of calls, written by the
/// functions called where the hash takes them: such a function is given an
/// address and leaves nothing on the stack. Each result is stored as a
/// whole word at its part's place, the first lowest, so a result's bytes
/// past its part lie where the next result, the next call, a part stored
/// after the calls or nothing of the hash comes. The parts no call writes
/// are stored before the first of the calls, since a word stored later
/// would run over what a call wrote; but a part that a result's store
/// runs over is stored after the last call (`late`).
#[derive(Clone)]
pub(crate) struct Fed {
    pub hash: usize,
    /// Each call that writes into it, in the order they are made: the
    /// function, of `Lowered::loops`, and the first of the parts it writes.
    pub calls: Vec<(u32, usize)>,
    /// The operation the first of those calls is made at.
    pub first: usize,
    /// The other parts, in the order they are stored: each with whether it
    /// is one byte, stored with MSTORE8.
    pub stores: Vec<(usize, bool)>,
    /// And those of them that are stored after the last call, since a
    /// result's store runs over their bytes: a part that follows the
    /// results and is shorter than a word.
    pub late: Vec<(usize, bool)>,
    /// Where the bytes hashed begin and where each part's lie, from the
    /// start of the memory the hash is given; and how much of that memory
    /// the stores reach.
    pub start: usize,
    pub at: Vec<usize>,
    pub size: usize,
}

/// The hashes of `low` that calls write into, where `into` says which
/// functions do, each with the lengths of the parts its results are. None
/// where a call of such a function is not of that shape: its results are
/// not each read once, by one hash of parts, as consecutive parts from
/// their first byte; or the bytes would not come to lie as the hash takes
/// them, whatever is stored first.
pub(crate) fn fed_hashes(low: &Lowered, into: &dyn Fn(u32) -> Option<Vec<u8>>) -> Option<Vec<Fed>> {
    let n = low.ops.len();
    let mut uses = vec![0u32; n];
    for (id, op) in low.ops.iter().enumerate() {
        op.reads(low.word[id])
            .into_iter()
            .for_each(|(a, _)| uses[a as usize] += 1);
    }
    let roots = low.outputs.iter().chain(
        low.requires
            .iter()
            .flat_map(|q| std::iter::once(&q.0).chain(&q.2)),
    );
    for &x in roots.chain(low.loops.iter().flat_map(|l| l.init.iter().chain(&l.count))) {
        uses[x as usize] += 1;
    }
    let mut feds: Vec<Fed> = Vec::new();
    for (l, lp) in low.loops.iter().enumerate() {
        let Some(lens) = into(l as u32).filter(|_| lp.count.is_none()) else {
            continue;
        };
        let results: Vec<u32> = (0..lens.len() as u32)
            .map(|j| {
                low.ops
                    .iter()
                    .position(|op| *op == LOp::LoopOut(l as u32, j))
                    .map(|i| i as u32)
            })
            .collect::<Option<_>>()?;
        if results.is_empty()
            || lens.len() != lp.body.outputs.len()
            || results.iter().any(|&r| uses[r as usize] != 1)
        {
            return None;
        }
        let hash = (0..n).find(
            |&h| matches!(low.ops[h], LOp::HashOf(parts) if parts.words().contains(&results[0])),
        )?;
        let LOp::HashOf(parts) = low.ops[hash] else {
            unreachable!()
        };
        let (words, cuts) = (parts.words(), parts.cuts());
        let part = words.iter().position(|&w| w == results[0])?;
        if (0..lens.len()).any(|j| {
            words.get(part + j) != Some(&results[j])
                || cuts[part + j] != (0, lens[j])
                || lens[j] == 0
        }) {
            return None;
        }
        let made = *results.iter().min().expect("a call has a result") as usize;
        match feds.iter_mut().find(|fed| fed.hash == hash) {
            Some(fed) => {
                fed.calls.push((l as u32, part));
                fed.first = fed.first.min(made);
            }
            None => feds.push(Fed {
                hash,
                calls: vec![(l as u32, part)],
                first: made,
                stores: vec![],
                late: vec![],
                start: 0,
                at: vec![],
                size: 0,
            }),
        }
    }
    // A direct output hash forces every call feeding it, even when
    // other parts are computed by branches inlined into the caller.
    if feds
        .iter()
        .any(|fed| !low.outputs.contains(&(fed.hash as u32)))
        && low.ops.iter().any(|op| matches!(op, LOp::Ite(..)))
    {
        return None;
    }
    for fed in &mut feds {
        let LOp::HashOf(parts) = low.ops[fed.hash] else {
            unreachable!()
        };
        let (words, cuts) = (parts.words(), parts.cuts());
        let (start, at) = window(&cuts);
        let total: usize = cuts.iter().map(|&(_, len)| len as usize).sum();
        let made = |l: u32| {
            (0..n)
                .find(|&i| matches!(low.ops[i], LOp::LoopOut(of, _) if of == l))
                .unwrap_or(n)
        };
        fed.calls.sort_by_key(|&(l, _)| made(l));
        let count = |l: u32| low.loops[l as usize].body.outputs.len();
        let by_call = |i: usize| {
            fed.calls
                .iter()
                .any(|&(l, part)| part <= i && i < part + count(l))
        };
        // (the bytes a store runs over, the bytes it is to hold)
        let span = |i: usize| match cuts[i] {
            (31, 1) => (at[i], at[i] + 1, at[i], at[i] + 1),
            (from, len) => (
                at[i] - from as usize,
                at[i] - from as usize + 32,
                at[i],
                at[i] + len as usize,
            ),
        };
        let meet = |a: (usize, usize), b: (usize, usize)| a.0 < b.1 && b.0 < a.1;
        // Calls can overwrite the next part with the tail of a word.
        // Repair those bytes after the last call and defer any branch
        // results that are not available before the first call.
        let written = |i: usize| {
            (0..cuts.len())
                .filter(|&r| by_call(r))
                .any(|r| meet((at[r], at[r] + 32), (span(i).2, span(i).3)))
        };
        let (late, own): (Vec<usize>, Vec<usize>) = (0..cuts.len())
            .filter(|&i| cuts[i].1 > 0 && !by_call(i))
            .partition(|&i| {
                written(i)
                    || words[i] as usize >= fed.first
                        && matches!(low.ops[words[i] as usize], LOp::Ite(..))
            });
        let leaf = |w: u32| {
            matches!(
                low.ops[w as usize],
                LOp::Const(_) | LOp::Num(_) | LOp::Input(_) | LOp::Word(_)
            )
        };
        if own
            .iter()
            .any(|&i| !leaf(words[i]) && words[i] as usize >= fed.first)
        {
            return None;
        }
        // Each after every other of its time that runs over what it holds.
        let ordered = |parts: &[usize]| -> Option<Vec<usize>> {
            let mut order: Vec<usize> = Vec::new();
            while order.len() < parts.len() {
                let next = parts
                    .iter()
                    .copied()
                    .filter(|i| !order.contains(i))
                    .find(|&i| {
                        parts.iter().all(|&d| {
                            d == i
                                || order.contains(&d)
                                || !meet((span(d).0, span(d).1), (span(i).2, span(i).3))
                        })
                    })?;
                order.push(next);
            }
            Some(order)
        };
        let (order, after) = (ordered(&own)?, ordered(&late)?);
        // Then the calls in their order, each result a whole word, and
        // then the parts stored late.
        let mut held: Vec<Option<(u32, u8)>> = vec![None; start + total + 64];
        let store = |i: usize, held: &mut Vec<Option<(u32, u8)>>| match cuts[i] {
            (31, 1) => held[at[i]] = Some((words[i], 31)),
            (from, _) => {
                (0..32).for_each(|j| held[at[i] - from as usize + j] = Some((words[i], j as u8)))
            }
        };
        order.iter().for_each(|&i| store(i, &mut held));
        for &(l, part) in &fed.calls {
            for i in part..part + count(l) {
                (0..32).for_each(|j| held[at[i] + j] = Some((words[i], j as u8)));
            }
        }
        after.iter().for_each(|&i| store(i, &mut held));
        if (0..cuts.len()).any(|i| {
            (0..cuts[i].1 as usize)
                .any(|j| held[at[i] + j] != Some((words[i], cuts[i].0 + j as u8)))
        }) {
            return None;
        }
        fed.stores = order.iter().map(|&i| (i, cuts[i] == (31, 1))).collect();
        fed.late = after.iter().map(|&i| (i, cuts[i] == (31, 1))).collect();
        // As far as the last store runs, in whole words: memory is paid
        // for by that.
        let reach = (0..held.len())
            .rev()
            .find(|&k| held[k].is_some())
            .map_or(0, |k| k + 1);
        fed.size = MemoryMap::aligned(reach.max(start + total));
        (fed.start, fed.at) = (start, at);
    }
    feds.sort_by_key(|fed| fed.hash);
    Some(feds)
}

/// The hashes of parts that take the ends of two loops or more laid out
/// in this code, but for `taken`: each is given memory of its own, as a
/// hash calls write into is, and its parts are stored there as they are
/// made (`stores_early`), so the end of one loop does not lie on the stack
/// over the loops that follow. Cascade also streams wide hashes fed by
/// branches or other hashes in a call-free, loop-free frame. In either
/// case check that ordered stores leave all slices intact.
pub(crate) fn apart_hashes(low: &Lowered, taken: &[usize], cascade: bool) -> Vec<Fed> {
    let stream =
        cascade && low.loops.is_empty() && low.requires.is_empty() && low.stop_at.is_none();
    if !stream && low.ops.iter().any(|op| matches!(op, LOp::Ite(..))) {
        return Vec::new();
    }
    let ends = |w: u32| match low.ops[w as usize] {
        LOp::Ite(..) | LOp::HashOf(_) => stream,
        LOp::LoopOut(l, _) => low.loops[l as usize].count.is_some(),
        _ => false,
    };
    let minimum = if stream { 3 } else { 2 };
    let mut feds = Vec::new();
    for (hash, op) in low.ops.iter().enumerate() {
        let LOp::HashOf(parts) = *op else { continue };
        let (words, cuts) = (parts.words(), parts.cuts());
        if taken.contains(&hash)
            || (0..cuts.len())
                .filter(|&i| cuts[i].1 > 0 && ends(words[i]))
                .count()
                < minimum
        {
            continue;
        }
        let (start, at) = window(&cuts);
        let total: usize = cuts.iter().map(|&(_, len)| len as usize).sum();
        let order: Vec<usize> = (0..cuts.len()).filter(|&i| cuts[i].1 > 0).collect();
        let mut held: Vec<Option<(u32, u8)>> = vec![None; start + total + 64];
        for &i in &order {
            match cuts[i] {
                (31, 1) => held[at[i]] = Some((words[i], 31)),
                (from, _) => (0..32)
                    .for_each(|j| held[at[i] - from as usize + j] = Some((words[i], j as u8))),
            }
        }
        if (0..cuts.len()).any(|i| {
            (0..cuts[i].1 as usize)
                .any(|j| held[at[i] + j] != Some((words[i], cuts[i].0 + j as u8)))
        }) {
            continue;
        }
        let reach = (0..held.len())
            .rev()
            .find(|&k| held[k].is_some())
            .map_or(0, |k| k + 1);
        let size = MemoryMap::aligned(reach.max(start + total));
        let stores = order.iter().map(|&i| (i, cuts[i] == (31, 1))).collect();
        feds.push(Fed {
            hash,
            calls: vec![],
            first: hash,
            stores,
            late: vec![],
            start,
            at,
            size,
        });
    }
    feds
}
