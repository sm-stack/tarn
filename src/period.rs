//! Finds a run of consecutive, identically shaped node segments: a loop the
//! source wrote but the flat recording no longer shows.

use std::collections::HashMap;

/// A node reduced to what must repeat: its kind and what it reads.
pub struct Shape {
    pub kind: u64,
    pub args: Vec<u32>,
}

#[derive(Clone, Debug)]
pub struct Period {
    pub start: usize,
    pub len: usize,
    pub reps: usize,
    /// (value entering the first iteration, segment offset of the node replacing it).
    pub carried: Vec<(u32, usize)>,
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
enum Role {
    Same(usize),
    Prev(usize),
    Outside(u32),
}

fn roles(shape: &Shape, seg: usize, len: usize, first: bool) -> Vec<Role> {
    let mut out: Vec<Role> = shape
        .args
        .iter()
        .map(|&a| {
            let a = a as usize;
            if a >= seg {
                Role::Same(a - seg)
            } else if !first && a + len >= seg {
                Role::Prev(a + len - seg)
            } else {
                Role::Outside(a as u32)
            }
        })
        .collect();
    out.sort();
    out
}

/// Verify that `reps` segments of `len` nodes from `start` repeat, and return
/// how values are carried from one iteration to the next.
pub fn check(shapes: &[Shape], start: usize, len: usize, reps: usize) -> Option<Vec<(u32, usize)>> {
    let end = start + len * reps;
    if reps < 2 || end > shapes.len() {
        return None;
    }
    let mut carried: HashMap<u32, usize> = HashMap::new();
    let mut undecided: Vec<(Vec<u32>, Vec<usize>)> = Vec::new();
    for k in 1..reps {
        let seg = start + k * len;
        for j in 0..len {
            let (here, before) = (&shapes[seg + j], &shapes[seg - len + j]);
            if here.kind != before.kind || here.args.len() != before.args.len() {
                return None;
            }
            let a = roles(here, seg, len, false);
            let b = roles(before, seg - len, len, k == 1);
            if a.iter().any(|r| matches!(r, Role::Outside(x) if *x as usize >= start)) {
                return None;
            }
            if k > 1 {
                if a != b {
                    return None;
                }
                continue;
            }
            // First pair: what the second iteration reads from the first, the first reads from outside.
            let mut rest_a: Vec<Role> = a.clone();
            let mut rest_b: Vec<Role> = Vec::new();
            for r in b {
                match rest_a.iter().position(|x| *x == r) {
                    Some(at) => {
                        rest_a.remove(at);
                    }
                    None => rest_b.push(r),
                }
            }
            let offs: Option<Vec<usize>> = rest_a.iter().map(|r| if let Role::Prev(o) = r { Some(*o) } else { None }).collect();
            let ids: Option<Vec<u32>> = rest_b.iter().map(|r| if let Role::Outside(x) = r { Some(*x) } else { None }).collect();
            let (Some(offs), Some(ids)) = (offs, ids) else { return None };
            match ids.len() {
                0 => {}
                1 => {
                    if *carried.entry(ids[0]).or_insert(offs[0]) != offs[0] {
                        return None;
                    }
                }
                _ => undecided.push((ids, offs)),
            }
        }
    }
    for (ids, offs) in undecided {
        if ids.len() != 2 {
            return None;
        }
        let straight = carried.get(&ids[0]).map_or(true, |&o| o == offs[0]) && carried.get(&ids[1]).map_or(true, |&o| o == offs[1]);
        let crossed = carried.get(&ids[0]).map_or(true, |&o| o == offs[1]) && carried.get(&ids[1]).map_or(true, |&o| o == offs[0]);
        let (x, y) = match (straight, crossed) {
            (true, _) => (offs[0], offs[1]),
            (false, true) => (offs[1], offs[0]),
            _ => return None,
        };
        carried.insert(ids[0], x);
        carried.insert(ids[1], y);
    }
    // One slot per carried value, and nothing later may read inside the loop
    // except what the last iteration carries out.
    let mut offsets: Vec<usize> = carried.values().copied().collect();
    offsets.sort();
    if offsets.windows(2).any(|w| w[0] == w[1]) {
        return None;
    }
    let last = end - len;
    for (id, shape) in shapes.iter().enumerate() {
        for &a in &shape.args {
            let a = a as usize;
            let reads_inside = (start..end).contains(&a);
            let reader_inside = (start..end).contains(&id);
            if reads_inside && !reader_inside && !(a >= last && offsets.contains(&(a - last))) {
                return None;
            }
            if !reader_inside && carried.contains_key(&(a as u32)) && id >= end {
                return None;
            }
            if reader_inside && id >= start + len && carried.contains_key(&(a as u32)) {
                return None;
            }
        }
    }
    let mut list: Vec<(u32, usize)> = carried.into_iter().collect();
    list.sort();
    Some(list)
}

/// The repetition that removes the most nodes, if any.
pub fn find(shapes: &[Shape]) -> Option<Period> {
    let n = shapes.len();
    let mut best: Option<Period> = None;
    for len in 2..=(n / 2).min(256) {
        let mut start = 0;
        while start + 2 * len <= n {
            let mut reps = 1;
            while start + (reps + 1) * len <= n
                && (0..len).all(|j| shapes[start + reps * len + j].kind == shapes[start + j].kind)
            {
                reps += 1;
            }
            let saved = (reps - 1) * len;
            if reps >= 3 && best.as_ref().map_or(true, |b| saved > (b.reps - 1) * b.len) {
                if let Some(carried) = check(shapes, start, len, reps) {
                    best = Some(Period { start, len, reps, carried });
                }
            }
            start += 1;
        }
    }
    best
}
