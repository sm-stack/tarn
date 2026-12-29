use super::linear::{lin_add, Lin, Search, Terms};
use super::*;
use crate::graph::parse;

/// What is found of a kernel's text.
fn found(text: &str) -> Found {
    let parsed = parse(text);
    find(&parsed.graph, &parsed.bodies, &parsed.requires)
}

fn optimized(p: &crate::graph::Parsed) -> crate::arrays::Flat {
    crate::arrays::flatten_with(
        &p.graph,
        &p.bodies,
        &p.requires,
        crate::arrays::Options {
            specialize: false,
            stops: true,
            simplify: true,
            satellites: false,
            split_reads: true,
            word_bounds: true,
            stride_bounds: true,
            hot: true,
            forward: false,
        },
    )
    .unwrap()
}

fn inside(f: &crate::arrays::Flat, unit: usize) -> usize {
    f.why[unit]
        .values()
        .filter(|w| matches!(w, crate::arrays::Why::Inside(..)))
        .count()
}

/// The search as it is meant, on whole sums and with no regard for time. It
/// gives the bounds used, and has in `tried` each sum with how many bounds
/// could still be added to it. A sum that comes back with more is gone on from
/// where `again` says so.
struct Plain<'c, 'g> {
    ctx: &'c Ctx<'g>,
    hyps: bool,
    late: bool,
    left: u32,
    tried: Vec<(Lin, u32)>,
    again: bool,
    hidden: bool,
}

impl Plain<'_, '_> {
    fn delta(&self, at: usize) -> Lin {
        let Bound::Le(l, r) = &self.ctx.known[at] else { return Lin::new() };
        let mut d = Lin::new();
        lin_add(&mut d, r, 1).and_then(|_| lin_add(&mut d, l, -1)).unwrap();
        d.retain(|_, v| *v != 0);
        d
    }

    fn lowering(&self, key: Key) -> Vec<usize> {
        (0..self.ctx.known.len()).filter(|&at| self.delta(at).get(&key).is_some_and(|v| *v < 0)).collect()
    }

    fn search(&mut self, net: &Lin, depth: u32) -> Option<Vec<usize>> {
        let hot = self.ctx.hot;
        let mut above = net.iter().filter(|(_, v)| **v > 0).map(|(k, _)| *k);
        let Some(key) = (if hot { above.next_back() } else { above.next() }) else { return Some(vec![]) };
        if hot && net.keys().eq([&Key::ONE]) || depth == 0 || self.left == 0 {
            return None;
        }
        if let Some(most) = self.tried.iter().filter(|(sum, _)| sum == net).map(|t| t.1).max() {
            self.hidden |= most < depth;
            if most >= depth || !self.again {
                return None;
            }
        }
        self.left -= 1;
        self.tried.push((net.clone(), depth));
        let of_sum = |at: usize| matches!(self.ctx.from[at], Some((Why::AddDown(..), _)));
        let meets = |at: usize| self.delta(at).iter().any(|(k, v)| *v > 0 && net.get(k).is_some_and(|x| *x < 0));
        let mut next = self.lowering(key);
        if hot {
            next.sort_by_cached_key(|&at| {
                let d = self.delta(at);
                let near = || d.keys().any(|k| *k != key && *k != Key::ONE && self.lowering(*k).into_iter().any(meets));
                let rank = match (&self.ctx.from[at], &self.ctx.known[at]) {
                    (Some((Why::Num(..) | Why::Pick(_, _, true) | Why::Strict(..) | Why::Below(..), _)), _) => 0,
                    _ if meets(at) => 1,
                    _ if near() => 2,
                    (_, Bound::Le(_, r)) if matches!(r.ts.first(), Some((Qty::Node(_), _))) => 3,
                    _ => 4,
                };
                (rank, d.values().filter(|v| **v > 0).count())
            });
            let back = net.iter().rev().filter(|(_, v)| **v < 0).filter_map(|(k, _)| self.ctx.expand.get(k).copied());
            next.splice(0..0, back.filter(|&at| self.late || !of_sum(at)).take(1).collect::<Vec<_>>());
        }
        next.retain(|&at| (self.hyps || self.ctx.from[at].is_some()) && (self.late || !of_sum(at)));
        for at in next {
            if self.left == 0 && self.ctx.budget < 20_000 {
                break;
            }
            let mut sum = net.clone();
            if self.delta(at).into_iter().all(|(k, v)| {
                let e = sum.entry(k).or_default();
                e.checked_add(v).map(|x| *e = x).is_some()
            }) {
                sum.retain(|_, v| *v != 0);
                if let Some(mut used) = self.search(&sum, depth - 1) {
                    used.insert(0, at);
                    return Some(used);
                }
            }
        }
        None
    }
}

#[test]
fn the_search_finds_and_counts_what_a_plain_one_does() {
    // Arrange: bounds between a few quantities, some near the largest number.
    let g = parse("U 0\nO 0\n").graph;
    let mut seed = 7u64;
    let mut roll = |n: u64| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) % n
    };
    let (mut found, mut spent, mut again) = (0, 0, 0);
    for round in 0..4500 {
        // Every third has single quantities alone, so that more than one way
        // leads to a sum.
        let single = round % 3 == 0;
        let side = |roll: &mut dyn FnMut(u64) -> u64| {
            let qty = |kind, x| [Qty::Node(x), Qty::Len(x), Qty::Ghost(x)][kind as usize];
            if single {
                return Side { k: 0, ts: vec![(Qty::Node(roll(9) as u32), 1)] };
            }
            let mut side = Side::num(match roll(40) { 0 => i128::MAX as u128, k => k as u128 % 5 });
            for _ in 0..roll(3) {
                side.ts.push((qty(roll(3), roll(3) as u32), 1 + roll(2)));
            }
            side
        };
        let mut ctx = Ctx::new(&g, None, &[]);
        ctx.hot = round % 2 == 0;
        ctx.budget = [8, 48, 256, 20_000][roll(4) as usize];
        for x in 0..4 + roll(12) as u32 + if single { 8 } else { 0 } {
            let b = Bound::Le(side(&mut roll), side(&mut roll));
            let why = match roll(8) {
                0 => { ctx.hyp(b); continue }
                1 => Why::AddDown(x % 3, vec![]),
                2 => Why::Num(x % 3, roll(2) == 0),
                3 => Why::Made(x % 3, roll(2) == 0),
                4 => Why::Below(0),
                _ => Why::AddUp(x % 3),
            };
            ctx.add(b, why, vec![]);
        }
        let mut goal = Lin::new();
        lin_add(&mut goal, &side(&mut roll), 1).and_then(|_| lin_add(&mut goal, &side(&mut roll), -1)).unwrap();
        goal.retain(|_, v| *v != 0);
        let (hyps, late, depth) = (roll(4) > 0, roll(2) == 0, 2 + roll(5) as u32);

        // Act
        let mut plain = Plain { ctx: &ctx, hyps, late, left: ctx.budget, tried: vec![], again: false, hidden: false };
        let first = plain.search(&goal, depth);
        let mut sums = plain.tried.len();
        let second = (first.is_none() && plain.hidden).then(|| {
            plain.again = true;
            plain.tried.clear();
            let used = plain.search(&goal, depth);
            sums += plain.tried.len();
            used
        }).flatten();
        again += usize::from(second.is_some());
        let expected = first.or(second);
        let before = crate::effort::done().sums;
        let mut search = Search::new(&ctx, hyps, late);
        let goal: Terms = goal.into_iter().collect();
        let got = (search.run(&goal, depth) || search.rerun(&goal, depth)).then_some(search.used);

        // Assert
        assert_eq!(got, expected, "round {round}");
        assert_eq!(crate::effort::done().sums - before, sums as u64, "round {round}");
        found += usize::from(got.is_some_and(|used| used.len() > 1));
        spent += usize::from(plain.left == 0);
    }
    // The rounds reach a proof of several bounds, the end of the budget and a
    // proof that the first search hid.
    assert!(found > 100 && spent > 100 && again > 0, "{found} {spent} {again}");
}

#[test]
fn a_long_way_to_a_sum_does_not_hide_what_a_short_one_reaches() {
    // Arrange: 0 is below 10 at once and through 1 to 7, and 10 below 12
    // through 11. After the long way one more bound may be added, not two.
    let g = parse("U 0\nO 0\n").graph;
    let node = |x: u32| Side { k: 0, ts: vec![(Qty::Node(x), 1)] };
    let long = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 10)];
    let short = [(0, 10)];
    let rest = [(10, 11), (11, 12)];
    for order in [[&long[..], &short, &rest], [&short, &long, &rest]] {
        let mut ctx = Ctx::new(&g, None, &[]);
        ctx.hot = false;
        for &(l, r) in order.into_iter().flatten() {
            ctx.add(Bound::Le(node(l), node(r)), Why::AddUp(0), vec![]);
        }

        // Act
        let uses = ctx.prove(&node(0), &node(12));

        // Assert: the three bounds of the short way, each once.
        let used = uses.map(|uses| uses.iter().map(|&(at, n)| (ctx.known[at].clone(), n)).collect::<Vec<_>>());
        let way = [(0, 10), (10, 11), (11, 12)].map(|(l, r)| (Bound::Le(node(l), node(r)), 1));
        assert_eq!(used, Some(way.to_vec()), "{order:?}");
    }
}

#[test]
fn a_chain_of_any_length_is_followed_no_deeper_than_the_search_goes() {
    // Arrange: each of 20,000 quantities is below the next.
    let g = parse("U 0\nO 0\n").graph;
    let node = |x: u32| Side { k: 0, ts: vec![(Qty::Node(x), 1)] };
    for (hot, most) in [(false, 9), (true, 14)] {
        let mut ctx = Ctx::new(&g, None, &[]);
        ctx.hot = hot;
        for x in 0..20_000 {
            ctx.add(Bound::Le(node(x), node(x + 1)), Why::AddUp(0), vec![]);
        }

        // Act: `guided` is no part of it without what is given.
        let reached = |to: u32| ctx.prove_using(&node(0), &node(to), false).map(|uses| uses.len() as u32);

        // Assert
        assert_eq!([reached(most), reached(most + 1), reached(20_000)], [Some(most), None, None]);
    }
}

#[test]
fn an_answer_that_another_trial_left_has_the_same_work() {
    // Arrange: each thread is a trial, with no answer of its own.
    let dir = tempfile::tempdir().unwrap();
    let trial = |dir: Option<&std::path::Path>| {
        let dir = dir.map(Into::into);
        std::thread::spawn(move || {
            let p = parse(SHIFT);
            let found = || memo::shared(dir.clone(), || find(&p.graph, &p.bodies, &p.requires)).lines;
            let once = (found(), crate::effort::done().sums);
            let twice = (found(), crate::effort::done().sums - once.1);
            assert_eq!(once, twice);
            once
        }).join().unwrap()
    };
    let files = || std::fs::read_dir(dir.path()).unwrap().count();

    // Act
    let alone = trial(None);
    let first = trial(Some(dir.path()));
    let left = files();
    let next = trial(Some(dir.path()));
    std::fs::write(dir.path().join("broken"), "[").unwrap();
    let beside = trial(Some(dir.path()));

    // Assert: the second trial had nothing left to add.
    assert!(alone.1 > 1000, "{}", alone.1);
    assert_eq!((&first, &next, &beside), (&alone, &alone, &alone));
    assert_eq!((left, files()), (1, 2));
}

#[test]
fn satellite_entry_cannot_import_a_callers_length() {
    let free = |call: &str| {
        let p = parse(&format!(
            "B\nAV 0\nU 1\naset 0 1 1\nAN 2\nN\nU 4\nU 0\nanew 0 1\n{call}\naget 3 1\nO 4\n"
        ));
        find_options(
            &p.graph,
            &p.bodies,
            &[],
            crate::arrays::Options {
                specialize: false,
                stops: true,
                simplify: true,
                satellites: true,
                split_reads: true,
                word_bounds: true,
                stride_bounds: true,
                forward: false,
                hot: true,
            },
        )
        .free[1]
            .contains(&2)
    };
    assert!(free("XL 0 0 a 0 | 2"));
    assert!(!free("xcall 0 a 0 | 2"));
}

#[test]
fn remote_array_bounds_do_not_rely_on_private_loop_facts() {
    let p = parse("B\nAV 0\nAN 0\nN\nB\nAV 0\nU 1\nXL 0 1 a 0 | 0\nAN 2\nN\nU 4\nU 0\nanew 0 1\nxcall 1 a 0 | 2\nalen 3\nO 4\n");
    let back = |satellites| {
        let f = find_options(
            &p.graph,
            &p.bodies,
            &p.requires,
            crate::arrays::Options {
                specialize: false,
                stops: true,
                simplify: false,
                satellites,
                split_reads: true,
                word_bounds: false,
                stride_bounds: false,
                forward: false,
                hot: true,
            },
        );
        f.lines
            .into_iter()
            .find(|l| l.starts_with("BK 0 1 "))
            .unwrap()
    };
    assert!(back(false).contains("0,1:l2/0,1:l3"));
    assert!(back(true).split(';').skip(1).all(|s| s.trim().is_empty()));
}

#[test]
fn shared_body_widens_literals_and_keeps_the_common_array_base() {
    // Each site passes the array returned by the last, with a new
    // word argument. The literal read should still use address zero,
    // even with the old (now uncalled) parent left in the body table.
    let lower = |last| {
        optimized(&parse(&format!(
            "B\nWV 0\nAV 0\nU 0\naget 1 2\naset 1 0 3\nAN 4\nN 0\n\
             B\nWV 0\nAV 0\nU 1\nXL 0 2 a 0 0 | 1\nAN 3\nN 0\n\
             U 4\nU 0\nU 1\nU 2\nU {last}\nanew 0 1\n\
             XL 0 2 a 0 1 | 5\nXL 0 2 a 0 2 | 6\nXL 0 2 a 0 3 | 7\nXL 0 2 a 0 4 | 8\n\
             aget 9 1\nO 10\n"
        )))
    };
    let f = lower(3);
    assert_eq!((inside(&f, 0), inside(&f, 1)), (0, 0));
    assert!(f.why[1]
        .values()
        .any(|w| matches!(w, crate::arrays::Why::Direct(0))));
    assert!(f
        .bounds
        .iter()
        .any(|s| s.starts_with("BI 0 ") && s.contains("0,1:n0/3 ")));
    assert_eq!(
        f.bounds.iter().filter(|s| s.starts_with("BE 0 0 ")).count(),
        4
    );
    let bad = lower(4);
    assert_eq!((inside(&bad, 0), inside(&bad, 1)), (0, 1));
    assert!(bad.bounds.iter().any(|s| s.starts_with("BG 0 ")));
    assert!(bad
        .bounds
        .iter()
        .all(|s| !s.starts_with("BI 0 ") || !s.contains("1,1:n0/0,1:l1")));
}

#[test]
fn blocked_turns_cover_forward_and_reverse_loads_and_stores() {
    for k in [2, 4] {
        for len in [7, 8] {
            let mut p = parse(&format!(
                "B\nWV 0\nWV 1\nAV 0\nU 1\nwsub 0 1\nwsub 1 3\n\
                     aget 2 4\naget 2 5\naset 2 4 7\naset 8 5 6\nAN 9\nN 0\n\
                     U 8\nU {len}\nU 0\nanew 1 2\nXL 0 0 a 0 0 | 3\naget 4 2\nO 5\n"
            ));
            crate::simplify::expand(&mut p, k, &[0], 4096).unwrap();
            crate::simplify::rewrite_inner(
                &mut p,
                false,
                false,
                crate::simplify::Algebra {
                    reduce: true,
                    ..Default::default()
                },
            );
            let f = optimized(&p);
            assert_eq!(inside(&f, 0), 0);
            if len == 8 {
                assert_eq!(inside(&f, 1), 0, "group of {k}");
                assert!(f.bounds.iter().any(|s| s.contains("mulDown:")));
                assert_eq!(
                    f.bounds.iter().filter(|s| s.starts_with("BG 1 ")).count(),
                    4 * k as usize
                );
            } else {
                assert!(inside(&f, 1) >= 2, "both ends can reach entry 7");
            }
        }
    }
}

#[test]
fn blocked_last_lane_requires_a_strictly_positive_countdown() {
    // At r = 1, d = k would index 2 * 8 + 1 in a 16-word array.
    for k in [2, 4] {
        let lower = |d| {
            optimized(&parse(&format!(
                "B\nWV 0\nWV 1\nAV 0\nU {k}\nwmul 3 1\nU {d}\nwsub 4 5\nwsub 0 6\n\
                 U 2\nwmul 8 7\nU 1\nwadd 9 10\naget 2 11\naset 2 11 12\nAN 13\nN 0\n\
                 U 8\nU 10\nU 0\nU {}\nanew 1 2\nXL 0 3 a 0 0 | 4\naget 5 2\nO 6\n",
                8 / k
            )))
        };
        assert_eq!(inside(&lower(k - 1), 1), 0);
        let bad = lower(k);
        assert!(inside(&bad, 1) > 0);
        assert!(!bad.bounds.iter().any(|s| s.starts_with("BG 1 ")));
    }
}

#[test]
fn variable_masks_and_division_preserve_a_strict_index_bound() {
    for op in ["D 1 2", "D 2 1", "wdiv 1 2"] {
        let check = |limit| {
            let text = format!("alit 0 0 0 0 0 0 0\nW 4\nW 24\nU {limit}\nS 1 3\n{op}\nwadd 1 5\naget 0 6\nO 7\nQ 4\n");
            let p = parse(&text);
            find_options(
                &p.graph,
                &p.bodies,
                &p.requires,
                crate::arrays::Options {
                    specialize: false,
                    stops: true,
                    simplify: true,
                    satellites: false,
                    split_reads: true,
                    hot: true,
                    forward: false,
                    stride_bounds: true,
                    word_bounds: true,
                },
            )
        };
        let got = check(4);
        assert!(got.free[0].contains(&7), "{op}");
        let why = if op.starts_with('D') {
            "maskVar:5:1"
        } else {
            "divUp:5"
        };
        assert!(got.lines.iter().any(|line| line.contains(why)));
        assert!(!check(5).free[0].contains(&7));
    }
}

#[test]
fn a_mask_proves_an_index_only_below_the_literal_length() {
    for args in ["1 2", "2 1"] {
        let text = format!("alit 4 3 2 1\nW 4\nU 3\nD {args}\naget 0 3\nO 4\n");
        assert!(found(&text).free[0].contains(&4));
        assert!(!found(&text.replace("U 3", "U 4")).free[0].contains(&4));
    }
}

/// n words of the call into an array of n entries, entry n less the
/// turns left at each turn, and its entry 1 returned.
const FILL: &str = "B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU 20\nwmul 4 3\nread 5\naset 2 3 6\nAN 7\nN 0\nW 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nXL 0 0 a 0 0 | 4\nU 1\naget 5 6\nO 7\nQ 2\n";

/// A turn that moves entry j - 1 to entry j and stops where j is 0 or
/// the entry is not above a key: an array of n entries, n above 0,
/// and n turns from j = n - 1.
const SHIFT: &str = "B\nWV 0\nWV 1\nU 0\nU 1\nAV 0\nwsub 0 3\naget 4 5\nS 2 0\nZ 7\nS 1 6\nZ 9\nor 8 10\naset 4 0 6\nZ 11\naite 13 12 4\nT 11 3 2\nT 11 0 5\nstop 15\nAN 14\nN 16 1\nW 0\nU 100000000\nS 0 1\nU 0\nU 1\nS 3 0\nwsub 0 4\nanew 0 3\nW 20\nXL 0 0 a 0 6 8 | 7\naget 9 3\nO 10\nQ 2 5\n";

#[test]
fn right_literal_product_needs_room_for_the_last_lane() {
    let check = |n| {
        let p = parse(&format!(
            "U {n}\nU 0\nanew 0 1\nW 4\nU 3\nD 3 4\nU 4\nwmul 5 6\naget 2 7\nO 8\n"
        ));
        find_options(
            &p.graph,
            &[],
            &[],
            crate::arrays::Options {
                specialize: false,
                stops: true,
                simplify: true,
                satellites: true,
                split_reads: true,
                word_bounds: true,
                stride_bounds: true,
                hot: true,
                forward: false,
            },
        )
    };
    let ok = check("d");
    assert!(ok.free[0].contains(&8));
    assert!(ok.lines.iter().any(|s| s.contains("mulRight:7")));
    assert!(!check("c").free[0].contains(&8));
}

#[test]
fn shifted_indices_need_a_bounded_literal_shift() {
    let p = parse("B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU 2\nshlby 4 3\naget 2 5\nAN 2\nN 0\nU 4\nU d\nU 0\nanew 1 2\nXL 0 0 w 0 0 | 3\nO 4\n");
    let got = find_options(
        &p.graph,
        &p.bodies,
        &[],
        crate::arrays::Options {
            specialize: false,
            stops: true,
            simplify: true,
            satellites: true,
            split_reads: true,
            word_bounds: true,
            stride_bounds: true,
            hot: true,
            forward: false,
        },
    );
    assert!(got.free[1].contains(&6));
    assert!(got.lines.iter().any(|l| l.contains("shlUp:5")));
}

#[test]
fn aligned_butterfly_charges_each_stride_once() {
    // j < 128, s <= 7. At (127, 7) the fourth lane is exactly 511.
    for (len, shift, free) in [("200", "7", true), ("1ff", "7", false), ("200", "8", false)] {
        let p = parse(&format!(
                "B\nWV 0\nWV 1\nWV 2\nAV 0\nU 1\nshlby 1 4\nwsub 0 2\nshrby 1 6\nshlby 1 7\n\
                 U 3\nwmul 9 8\nwadd 6 10\nwadd 11 5\nwadd 12 5\nwadd 13 5\naget 3 14\nAN 3\nN 0 1\n\
                 U 80\nU {shift}\nU {len}\nU 0\nanew 2 3\nXL 0 0 w 0 0 1 | 4\nO 5\n"
            ));
        let got = optimized(&p);
        assert_eq!(inside(&got, 1) == 0, free);
        assert_eq!(
            got.bounds
                .iter()
                .any(|line| line.contains("alignedStepUp:")),
            free
        );
    }
}

#[test]
fn variable_shift_requires_a_checked_ceiling() {
    for (mask, free) in [(2, true), (3, false)] {
        let p = parse(&format!("B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU {mask}\nW 0\nD 4 5\nshlby 6 3\nU 3\nwmul 7 8\nU 7\nwadd 10 9\naget 2 11\nAN 2\nN 0\nU 2b\nU 200\nU 0\nanew 1 2\nXL 0 0 w 0 0 | 3\nO 4\n"));
        let got = optimized(&p);
        assert_eq!(inside(&got, 1) == 0, free);
        assert_eq!(
            got.bounds.iter().any(|line| line.contains("shlBound:7:2:")),
            free
        );
    }
}

#[test]
fn affine_shift_with_offset_on_either_side_checks_the_last_lane() {
    for add in ["8 7", "7 8"] {
        for (len, free) in [("200", true), ("1ff", false)] {
            // j + 3 * (g << 2), g <= 42, j = 7.
            let p = parse(&format!("B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU 2\nshlby 4 3\nU 3\nwmul 5 6\nU 7\nwadd {add}\naget 2 9\nAN 2\nN 0\nU 2b\nU {len}\nU 0\nanew 1 2\nXL 0 0 w 0 0 | 3\nO 4\n"));
            let got = optimized(&p);
            assert_eq!(inside(&got, 1) == 0, free);
        }
    }
}

#[test]
fn a_scaled_index_must_fit_even_on_the_last_turn() {
    // Arrange: 5 + 13*i for i = 0..3, ending at entry 44.
    let text = "B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU d\nwmul 4 3\nU 5\nwadd 6 5\naget 2 7\nAN 2\nN 0\nU 4\nU 2d\nU 0\nanew 1 2\nXL 0 0 w 0 0 | 3\nO 4\n";
    let bounds = |s: &str| {
        let p = parse(s);
        find_options(
            &p.graph,
            &p.bodies,
            &p.requires,
            crate::arrays::Options {
                specialize: false,
                stops: true,
                simplify: true,
                satellites: false,
                split_reads: true,
                word_bounds: false,
                stride_bounds: false,
                forward: false,
                hot: false,
            },
        )
    };

    // Act
    let ok = bounds(text);
    let past = bounds(&text.replace("U 2d", "U 2c"));
    let changing = bounds(&text.replace("N 0\n", "N 8\n"));

    // Assert: use a scaled proof, and drop a bound the turn does not keep.
    assert!(ok.free[1].contains(&8));
    let line = ok.lines.iter().find(|l| l.starts_with("BG 1 ")).unwrap();
    for why in ["num:", "turns:", "subUp:", "mulUp:", "addUp:", "*13"] {
        assert!(line.contains(why), "{line}");
    }
    assert!(!past.free[1].contains(&8));
    assert!(!changing.free[1].contains(&8));
}

#[test]
fn a_literal_length_survives_stores_and_a_second_loop() {
    // Arrange: each loop writes four entries. The next starts at offset four.
    let turn = "B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU $\nwadd 4 3\naset 2 5 1\nAN 6\nN 0\n";
    let text = turn.replace('$', "0")
        + &turn.replace('$', "4")
        + "U 4\nU 8\nU 0\nanew 1 2\nXL 0 0 a 0 0 | 3\nXL 1 0 a 0 0 | 4\naget 5 2\nO 6\n";
    let p = parse(&text);

    // Act
    let got = find_options(
        &p.graph,
        &p.bodies,
        &[],
        crate::arrays::Options {
            specialize: false,
            stops: false,
            simplify: true,
            satellites: false,
            split_reads: true,
            word_bounds: false,
            stride_bounds: false,
            forward: false,
            hot: false,
        },
    );

    // Assert
    for unit in [1, 2] {
        assert!(got.free[unit].contains(&6));
        assert!(got.lines.iter().any(
            |line| line.starts_with(&format!("BR {} go ", unit - 1)) && line.contains("long:")
        ));
    }
}

#[test]
fn a_store_at_the_count_less_the_turns_left_is_free_and_a_read_past_the_loop_is_not() {
    // Arrange, Act
    let found = found(FILL);

    // Assert: the body's store, node 7, and not the kernel's read of
    // entry 1, node 7 there, of which n is not known to be above 1.
    assert!(found.free[1].contains(&7));
    assert!(!found.free[0].contains(&7));
    assert!(found.lines.iter().any(|line| line.starts_with("BI 0 ")));
}

#[test]
fn a_bound_written_for_the_checker_names_what_it_comes_from() {
    // Arrange, Act
    let found = found(FILL);

    // Assert: the access's line gives the unit, the access and its
    // array, then what is known, the reasons and the sum.
    let line = found
        .lines
        .iter()
        .find(|line| line.starts_with("BG 1 "))
        .expect("a line for the store");
    let parts: Vec<&str> = line.split(" ; ").collect();
    assert_eq!(parts.len(), 4);
    assert!(parts[2].split(' ').all(|why| why.contains(':')));
}

#[test]
fn a_stop_that_is_an_or_is_tested_a_side_at_a_time_where_the_first_pays_for_a_read() {
    // Arrange, Act
    let found = found(SHIFT);

    // Assert: the stop's sides, the read only past the first, and
    // the store of the turn that goes on.
    assert_eq!(
        found.cuts[1].get(&11),
        Some(&Cut {
            first: 8,
            second: 10,
            and: false
        })
    );
    assert_eq!(
        found.stores[1].get(&14),
        Some(&(12, vec![(8, false), (10, false)]))
    );
    assert_eq!(found.held[1].get(&6), Some(&vec![(8, false)]));
    assert!(!found.free[1].contains(&6));
}

/// An array of n entries, n below 2^32, and `$`: what is done with
/// word 0x20 of the call as an index, node 5, and the test that it
/// is below n, node 6.
const SIDE: &str = "W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\nS 5 0\n$Q 2\n";

/// A turn over an array that reads entry i, stops where i is not
/// below the length, writes what it read at `out` and moves i by one
/// or by two as the entry's low bit says: `out` is at most i only
/// because either step is at least one.
const PACK: &str = "B\nWV 0\nWV 1\nWV 2\nAV 0\nU 1\nS 1 2\nZ 5\naget 3 1\nwadd 1 4\nU 2\nwadd 1 9\nD 7 4\nT 11 10 8\naset 3 0 7\nZ 6\naite 14 13 3\nwadd 0 4\nU 0\nT 6 4 17\nT 6 0 16\nT 6 1 12\nstop 18\nAN 15\nN 19 20 2\nW 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nXL 0 0 w 0 3 3 0 | 4\nO 5\nQ 2\n";

#[test]
fn a_read_on_one_side_of_a_choice_is_held_to_the_test_of_that_side() {
    // Arrange, Act: the entry where the index is below n, else 0.
    let found = found(&SIDE.replace('$', "aget 4 5\nT 6 7 3\nO 8\n"));

    // Assert: no test of the index, on the side where node 6 is not
    // zero and nowhere else.
    assert_eq!(found.held[0].get(&7), Some(&vec![(6, true)]));
    assert!(!found.free[0].contains(&7));
    assert!(found.cuts[0].is_empty());
    assert!(found
        .lines
        .iter()
        .any(|line| line.starts_with("BG 0 5 4 ") && line.contains("known:6")));
}

#[test]
fn a_read_both_sides_of_a_choice_need_is_not_held() {
    // Arrange, Act: the entry on one side, the entry and one on the other.
    let found = found(&SIDE.replace('$', "aget 4 5\nU 1\nwadd 7 8\nT 6 7 9\nO 10\n"));

    // Assert
    assert!(found.held[0].is_empty() && found.free[0].is_empty());
}

#[test]
fn an_and_whose_first_side_shows_the_index_its_second_reads_is_taken_a_side_at_a_time() {
    // Arrange, Act: a choice on the index being below n and the
    // entry being word 0x40 of the call.
    let found = found(&SIDE.replace('$', "aget 4 5\nW 40\nE 7 8\nD 6 9\nT 10 8 3\nO 11\n"));

    // Assert: the AND is cut, and the read lies past its first side.
    assert_eq!(
        found.cuts[0].get(&10),
        Some(&Cut {
            first: 6,
            second: 9,
            and: true
        })
    );
    assert_eq!(found.held[0].get(&7), Some(&vec![(6, true)]));
}

#[test]
fn independent_bounds_still_allow_short_circuiting_a_private_load() {
    let g = "U 4\nU 0\nanew 0 1\nW 0\nZ 3\naget 2 1\nZ 5\nD 4 6\nT 7 0 1\nO 8\n";
    for test in ["D 4 6", "or 4 6"] {
        let r = found(&g.replace("D 4 6", test));
        assert!(r.free[0].contains(&5) && r.cuts[0].contains_key(&7));
    }
    assert!(found(&g.replace("D 4 6", "D 3 6")).cuts[0].is_empty());
    assert!(found(&g.replace("O 8", "wadd 8 5\nO 9")).cuts[0].is_empty());
}

#[test]
fn an_or_none_of_whose_sides_shows_anything_is_not_cut() {
    // Arrange, Act: a choice on the index being below n or word
    // 0x40 being zero, between two words of the call.
    let found = found(&SIDE.replace('$', "W 40\nZ 7\nor 6 8\nT 9 7 5\nO 10\n"));

    // Assert
    assert!(found.cuts[0].is_empty() && found.held[0].is_empty());
}

#[test]
fn a_store_on_the_side_whose_test_shows_its_index_is_made_by_the_choice() {
    // Arrange, Act: word 0x40 stored at the index where it is below
    // n, and entry 0 of what that leaves.
    let found = found(&SIDE.replace('$', "W 40\naset 4 5 7\naite 6 8 4\naget 9 3\nO 10\n"));

    // Assert: the choice, node 9, makes the store, node 8, on the
    // side where node 6 is not zero.
    assert_eq!(found.stores[0].get(&9), Some(&(8, vec![(6, true)])));
}

#[test]
fn a_turn_s_stop_that_is_one_test_holds_what_only_a_turn_that_goes_on_needs() {
    // Arrange, Act
    let found = found(PACK);

    // Assert: the read of entry i, node 7, past the stop's test,
    // node 5; and the store at `out`, node 13, made by its choice,
    // node 15, there too.
    assert_eq!(found.held[1].get(&7), Some(&vec![(5, true)]));
    assert_eq!(found.stores[1].get(&15), Some(&(13, vec![(5, true)])));
    assert!(found.free[1].is_empty());
}

#[test]
fn a_stop_covers_zero_turns_only_with_entry_and_progress_on_every_side() {
    // Arrange, Act: i starts at zero and advances one or two. The
    // other loop counts j down, with a second way out after j > 0.
    let pack = found(PACK);
    let shift = found(SHIFT);

    // Assert
    assert_eq!(pack.guards.get(&0), Some(&5));
    assert_eq!(shift.guards.get(&0), Some(&7));
    for prefix in ["BZ 0 5 ;", "BP 0 11:1 ;", "BP 0 11:0 ;"] {
        assert!(pack.lines.iter().any(|line| line.starts_with(prefix)));
    }
    assert!(shift
        .lines
        .iter()
        .any(|line| line.starts_with("BP 0 ;") && line.contains("subUp:")));
    let parsed = parse(PACK);
    assert!(
        find_with_stops(&parsed.graph, &parsed.bodies, &parsed.requires, false)
            .guards
            .is_empty()
    );
}

#[test]
fn equality_stops_only_when_the_index_cannot_skip_the_end() {
    // The loop stops at i == n. A step of two may pass an odd n.
    let text = "B\nWV 0\nWV 1\nAV 0\nE 0 1\nZ 3\nU 1\nwadd 0 5\naget 2 0\naset 2 0 7\naite 4 8 2\nU 0\nT 3 5 10\nT 3 0 6\nstop 11\nAN 9\nN 12 1\nW 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nXL 0 0 w 0 3 0 | 4\nO 5\nQ 2\n";
    let unit = found(text);
    assert_eq!(unit.guards.get(&0), Some(&3));
    assert!(unit.lines.iter().any(|line| line.contains("strict:")));
    assert!(found(&text.replace("U 1\n", "U 2\n")).guards.is_empty());
}

#[test]
fn keep_the_counter_if_it_can_run_out_first_or_the_turn_reads_it() {
    // Arrange: zero turns for a possibly positive length, no progress
    // on one side, a possible wrap, a read of r, or a second site.
    for text in [
        PACK.replace("XL 0 0 w", "XL 0 3 w"),
        PACK.replace("T 11 10 8", "T 11 1 8"),
        PACK.replace("U 2\n", &format!("U {:x}\n", U256::MAX)),
        PACK.replace("D 7 4", "WV 3"),
        PACK.replace("O 5", "XL 0 3 w 0 3 3 0 | 4\nO 5 6"),
        SHIFT.replace("T 11 0 5", "T 11 0 0"),
    ] {
        // Act, Assert
        assert!(found(&text).guards.is_empty(), "{text}");
    }
}

#[test]
fn a_bound_a_turn_keeps_on_each_side_of_one_of_its_tests_is_kept() {
    // Arrange, Act
    let found = found(PACK);

    // Assert: `out` at most i, node 0 at most node 1, at the head;
    // shown for a turn that goes on a side at a time of the test of
    // the low bit, node 11, with the sum's lower bound each time.
    let head = found
        .lines
        .iter()
        .find(|line| line.starts_with("BI 0 "))
        .expect("the body's bounds");
    assert!(head.split(' ').any(|bound| bound == "0,1:n0/0,1:n1"));
    for side in ["BR 0 go 11:1 ; ", "BR 0 go 11:0 ; "] {
        let line = found
            .lines
            .iter()
            .find(|line| line.starts_with(side))
            .expect("a side of the turn");
        assert!(line.contains("addDown:"));
    }
    assert!(found
        .lines
        .iter()
        .any(|line| line.starts_with("BR 0 stop ; ")));
}

#[test]
fn stride_guard_checks_last_lane_and_zero_trip() {
    let find = |off, shrink| {
        let text = format!("B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU 2\nwmul 4 3\nU {off}\nwadd 5 6\naget 2 7\naset 2 3 8\nAN 9\nN 0\nW 0\nU 0\nanew 0 1\nU {shrink}\nshrby 3 0\nXL 0 4 a 0 4 | 2\naget 5 1\nO 6\n");
        let p = parse(&text);
        find_options(
            &p.graph,
            &p.bodies,
            &[],
            crate::arrays::Options {
                specialize: false,
                stops: true,
                simplify: true,
                satellites: false,
                split_reads: true,
                hot: true,
                forward: false,
                word_bounds: true,
                stride_bounds: true,
            },
        )
    };
    let ok = find(1, 1);
    assert!(ok.free[1].contains(&8));
    assert!(ok.lines.iter().any(|s| s.contains("shrUp:")));
    assert!(!find(2, 1).free[1].contains(&8));
    assert!(!find(1, 0).free[1].contains(&8));
}

#[test]
fn hot_reverse_index_needs_a_positive_size() {
    let find = |n: &str| {
        let text = format!("U {n}\nU 0\nanew 0 1\nalen 2\nU 1\nwsub 3 4\naget 2 5\nO 6\n");
        let p = parse(&text);
        find_options(
            &p.graph,
            &[],
            &[],
            crate::arrays::Options {
                specialize: false,
                stops: true,
                simplify: false,
                satellites: false,
                split_reads: false,
                word_bounds: false,
                stride_bounds: false,
                hot: true,
                forward: false,
            },
        )
    };
    let ok = find("8");
    assert!(ok.free[0].contains(&6));
    assert!(ok.lines.iter().any(|l| l.contains("sizeDown:")));
    assert!(!find("0").free[0].contains(&6));
}

#[test]
fn a_read_at_an_index_nothing_bounds_is_not_free() {
    // Arrange, Act: entry of a word of the call.
    let found = found("W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\naget 4 5\nO 6\nQ 2\n");

    // Assert
    assert!(found.free[0].is_empty() && found.held[0].is_empty());
}

// The frame returns its local buffer, so it has no word back edge.
// Its turn stores at n - remaining, with 1 <= remaining <= n.
fn frame_fill_sites(caller: &str, check: &str, len: usize) -> crate::arrays::Flat {
    optimized(&parse(&format!(
        "B\nWV 0\nWV 1\nAV 0\nwsub 0 1\naset 2 3 1\nAN 4\nN 0\n\
         B\nWV 0\nU 7\nS 1 0\nZ 2\nU {len}\nU 0\nanew 4 5\nXL 0 0 a 0 0 | 6\n{check}AN 7\nN\n\
         {caller}\n"
    )))
}

fn frame_fill(arg: &str, check: &str, len: usize) -> crate::arrays::Flat {
    frame_fill_sites(&format!("{arg}\nxcall 1 a 0 0 |\nalen 1\nO 2"), check, len)
}

#[test]
fn shared_frame_parameters_must_cover_every_call() {
    let fill = |second| {
        frame_fill_sites(
            &format!("U 2\n{second}\nxcall 1 a 0 0 |\nxcall 1 a 0 1 |\nalen 2\nalen 3\nO 4 5"),
            "",
            4,
        )
    };
    let f = fill("U 4");
    assert_eq!(inside(&f, 1), 0);
    assert!(f
        .bounds
        .iter()
        .any(|s| s.starts_with("BI 1 ") && s.contains("0,1:n0/4")));
    assert_eq!(inside(&fill("W 4"), 1), 1);
}

#[test]
fn a_caller_requirement_bounds_the_frame_parameter() {
    let f = frame_fill_sites(
        "W 4\nU 4\nS 1 0\nZ 2\nxcall 1 a 0 0 |\nQ 3\nalen 4\nO 5",
        "",
        4,
    );
    assert_eq!(inside(&f, 1), 0);
    assert!(f
        .bounds
        .iter()
        .any(|s| s.starts_with("BE 0 1 ") && s.contains("known:3")));
}

#[test]
fn a_literal_frame_parameter_bounds_the_nested_store() {
    let f = frame_fill("U 4", "", 4);
    assert_eq!(inside(&f, 1), 0);
    assert!(f
        .bounds
        .iter()
        .any(|s| s.starts_with("BI 1 ") && s.contains("0,1:n0/4")));
    assert!(f.bounds.iter().any(|s| s.starts_with("BG 1 3 2 ")));
    assert_eq!(inside(&frame_fill("U 5", "", 4), 1), 1);
}

#[test]
fn a_frame_requirement_bounds_the_nested_store() {
    let f = frame_fill("W 4", "Q 3\n", 7);
    assert_eq!(inside(&f, 1), 0);
    assert!(f
        .bounds
        .iter()
        .any(|s| s.starts_with("BE 2 0 ") && s.contains("known:3")));
    assert!(f.bounds.iter().any(|s| s.starts_with("BG 1 3 2 ")));
    assert_eq!(inside(&frame_fill("W 4", "", 7), 1), 1);
}

/// What the default project build looks for.
const DEFAULT: crate::arrays::Options = crate::arrays::Options {
    specialize: false,
    stops: true,
    simplify: true,
    satellites: false,
    split_reads: true,
    hot: false,
    forward: false,
    word_bounds: false,
    stride_bounds: false,
};

/// How many accesses of body `b` need no test.
fn untested(text: &str, b: usize) -> usize {
    let p = parse(&text.replace(';', "\n"));
    find_options(&p.graph, &p.bodies, &p.requires, DEFAULT).free[b + 1].len()
}

#[test]
fn a_test_of_the_length_reaches_a_helper_in_a_loop() {
    // The size is a word of the call, and the kernel fails unless it is 40.
    let text = "B;WV 0;WV 1;AV 0;WV 2;wsub 1 3;WV 2;wsub 1 5;aget 2 4;wadd 7 0;aset 2 4 8;U 0;AN 9;N 0 1;B;WV 0;AV 0;WV 1;wsub 0 2;U 24;U 20;wmul 5 3;wadd 4 6;read 7;U 28;U 28;XL 0 9 a 0 8 10 | 1;U 0;AN 11;N 0;W 4;U 3f;D 0 1;U 0;anew 2 3;alen 4;U 28;E 5 6;U 4;U 4;XL 1 8 a 0 9 | 4;U 3;aget 10 11;U 27;aget 10 13;O 12 14;Q 7;";
    assert_eq!(untested(text, 0), 2);
    let short = text.replace("U 28;E 5 6", "U 27;E 5 6");
    assert_ne!(short, text);
    assert_eq!(untested(&short, 0), 0);
}

#[test]
fn a_window_does_not_stand_in_for_an_access_left_with_a_test() {
    // The helper has as many windows shown inside as accesses to look for.
    let text = "B;WV 0;WV 1;AV 0;WV 2;wsub 1 3;WV 2;wsub 1 5;aget 2 4;wadd 7 0;aset 2 4 8;U 0;U 8;anew 11 10;U 2;U 3;harr 12 13 14 32;harr 12 14 13 32;AN 9;N 0 1;B;WV 0;AV 0;WV 1;wsub 0 2;U 24;U 20;wmul 5 3;wadd 4 6;read 7;U 28;U 28;XL 0 9 a 0 8 10 | 1;U 0;AN 11;N 0;W 4;U 3f;D 0 1;U 0;anew 2 3;alen 4;U 28;E 5 6;U 4;U 4;XL 1 8 a 0 9 | 4;U 3;aget 10 11;U 27;aget 10 13;O 12 14;Q 7;";
    let p = parse(&text.replace(';', "\n"));

    let found = find_options(&p.graph, &p.bodies, &p.requires, DEFAULT);

    assert_eq!((found.windows[1].len(), found.untested(1)), (2, 2));
}

#[test]
fn a_length_passes_through_the_array_a_helper_returns() {
    // The size is at least 40, and the last helper takes what others leave.
    let text = "B;WV 0;AV 0;WV 1;wsub 0 2;WV 1;wsub 0 4;aget 1 3;U 1;wadd 6 7;aset 1 3 8;U 0;AN 9;N 0;B;WV 0;WV 1;AV 0;WV 2;wsub 1 3;WV 2;wsub 1 5;aget 2 4;wadd 7 0;aset 2 4 8;U 0;AN 9;N 0 1;B;WV 0;AV 0;WV 1;wsub 0 2;U 24;U 20;wmul 5 3;wadd 4 6;read 7;U 28;U 28;XL 1 9 a 0 8 10 | 1;U 0;AN 11;N 0;W 4;U 3f;D 0 1;U 0;anew 2 3;alen 4;U 28;S 5 6;Z 7;W 36;U 7;D 9 10;XL 0 11 a 0 11 | 4;U 3;D 0 13;XL 2 14 a 0 14 | 12;U 3;aget 15 16;U 27;aget 15 18;O 17 19;Q 8;";
    assert_eq!(untested(text, 1), 2);
    let short = text.replace("U 28;S 5 6", "U 27;S 5 6");
    assert_ne!(short, text);
    assert_eq!(untested(&short, 1), 0);
}

#[test]
fn a_helper_s_own_array_has_its_length_where_it_returns() {
    // The helper makes four entries, however many of them it is asked to fill.
    let read = |i: usize| inside(&frame_fill_sites(&format!("W 4\nxcall 1 a 0 0 |\nU {i}\naget 1 2\nO 3"), "", 4), 0);

    assert_eq!((read(3), read(4)), (0, 1));
}

#[test]
fn a_shared_helper_has_the_least_length_of_its_callers() {
    // It is given 48 entries first, then 40, and reads 40.
    let text = "B;WV 0;WV 1;AV 0;AV 1;WV 2;wsub 1 4;E 0 5;Z 6;aget 2 5;wadd 8 0;aset 2 5 9;U 0;Q 7;AN 10 3;N 0 1;B;WV 0;AV 0;AV 1;U 28;U 28;XL 0 3 a 0 0 4 | 1 2;Q ran:5;AN 5 2;N ;W 4;U 30;anew 1 0;U 28;anew 3 0;W 36;xcall 1 a 0 5 | 2 4;xcall 1 a 1 5 | 2 4;W 68;xcall 1 a 0 8 | 7 6;xcall 1 a 1 8 | 7 6;U 3;aget 10 11;U 2f;aget 10 13;U 27;aget 9 15;O 12 14 16;Q ran:6 ran:9;";
    assert_eq!(untested(text, 0), 2);
    let short = text.replace("anew 1 0;U 28;", "anew 1 0;U 27;");
    assert_ne!(short, text);
    assert_eq!(untested(&short, 0), 0);
}

#[test]
fn a_choice_of_two_arrays_does_not_ask_for_the_wide_pass() {
    // No reason of the checker says the length of the choice, so what its
    // sides have is a guess of the wide pass and no cause to run it.
    let p = parse("W 4\nU 0\nU 28\nanew 2 1\nU 30\nanew 4 1\naite 0 3 5\n");
    let mut ctx = Ctx::new(&p.graph, None, &[]);

    let before = ctx.wide_floors(6, 4);
    ctx.wide = true;
    let wide = ctx.wide_floors(6, 4);

    assert_eq!((before, wide), (vec![], vec![40]));
}
