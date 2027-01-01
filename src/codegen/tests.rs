use super::beam::{next_move, run_anew};
use super::stack::{arrangements_new, matches, swapped_up};
use super::*;

/// An operation that reads `req`, the deepest first, and leaves nothing.
fn reads(req: Vec<u32>, imms: Vec<U256>) -> Op {
    Op {
        req,
        imms,
        commutes: false,
        result: None,
        tail: Vec::new(),
        gas: 0,
        wit: None,
        places: Vec::new(),
        more: Vec::new(),
        traits: None,
        call: None,
    }
}

#[test]
fn search_counts_exclude_hits_across_workers() {
    // Arrange
    let ask = |v, small| {
        // Keep this key distinct from other tests using the process memo.
        let opt = Options { small, runs: 123_457, max_moves: 3, ..Options::default() };
        arrangements_new(&[v], &reads(vec![v], vec![]), &[1, 1], &[true, true], &opt, false, &[])
    };
    assert!(!counting());
    start_counting();

    // Act
    let first = ask(0, false);
    let hit = ask(0, false);
    for small in [false, true] {
        std::thread::spawn(move || {
            start_counting();
            ask(1, small);
            repeats::take_counts().unwrap()
        }).join().unwrap().merge();
    }

    // Assert
    assert_eq!(first, hit);
    assert_eq!(search_counts(), Some((2, 2)));
    assert!(!counting());
}

#[test]
fn a_size_retry_prices_a_mask_again() {
    // Arrange
    let op = reads(vec![IMM], vec![U256::from(u128::MAX)]);
    let ask = |small| {
        let opt = Options { max_moves: 3, small, ..Options::default() };
        arrangements_new(&[], &op, &[], &[], &opt, false, &[])[0].2.clone()
    };

    // Act
    let gas = ask(false);
    let size = ask(true);

    // Assert
    assert_eq!(gas.len(), 17);
    assert_eq!(size, [0x5f, 0x19, 0x60, 128, 0x1b, 0x19]);
    assert_eq!(ask(false), gas);
}

#[test]
fn deep_and_shallow_searches_remap_long_stacks_independently() {
    // Arrange
    let opt = Options { max_moves: 1, slack: 0, ..Options::default() };
    let ask = |offset, deep| {
        let start: Vec<_> = (offset..offset + 160).collect();
        let op = reads(vec![offset + 159], vec![]);
        arrangements_new(&start, &op, &[1; 170], &[true; 170], &opt, deep, &[])
    };
    start_counting();

    // Act
    for deep in [true, false] {
        assert_eq!(ask(0, deep)[0].0, (0..160).collect::<Vec<_>>());
        assert_eq!(ask(5, deep)[0].0, (5..165).collect::<Vec<_>>());
    }

    // Assert
    assert_eq!(search_counts(), Some((2, 2)));
}

#[test]
fn hot_priority_keeps_the_modulus_and_prices_a_needed_copy() {
    let mut op = reads(vec![0, 1, 2], vec![]);
    op.commutes = true;
    assert_eq!(next_move(&[0, 2, 1], &op, &[1, 1, 1], &[]), 0);
    assert_eq!(next_move(&[2, 0, 1], &op, &[1, 1, 1], &[]), 3);
    assert_eq!(next_move(&[0, 2, 1], &op, &[1, 2, 1], &[]), 3);
    assert_eq!(next_move(&[1, 0, 2, 1], &op, &[1, 2, 1], &[]), 0);
    assert_eq!(next_move(&[0, 2, 1, 3], &op, &[1, 1, 1, 0], &[]), 0);
}

#[test]
fn a_run_scheduled_again_has_the_same_states_and_counts_the_same_work() {
    // Arrange: two operations on four words, the last of which is read later
    // or not. `asks` is what a schedule of them gives, spends and leaves.
    let ops = [reads(vec![0, 2], vec![]), reads(vec![1, 3], vec![])];
    let asks = |later: u32, form: u8| {
        let opt = Options { arm_forms: [form; ARMS], ..Options::default() };
        let mut need = vec![1, 1, 1, 1 + later];
        let start = State { stack: vec![3, 2, 1, 0], cost: 0, code: None, mem: Vec::new(), top: 0, below: 0 };
        let before = work_done();
        let states = run_with(&ops, vec![start], &mut need, 9, &opt, false).unwrap();
        let found: Vec<_> = states.iter().map(|s| (s.stack.clone(), s.cost, s.bytes())).collect();
        (found, need, work_done() - before)
    };

    // Act
    let (first, again, other_arms, later) = (asks(0, 0), asks(0, 0), asks(0, 3), asks(1, 0));

    // Assert: a word that is read later is another question.
    assert!(first.2 > 0 && first == again && first == other_arms);
    assert_eq!(later.1, [0, 0, 0, 1]);
    assert!(first.0 != later.0 && later.0.iter().all(|state| state.0.contains(&3)));
}

#[test]
fn a_word_made_in_a_run_and_read_after_it_is_another_question() {
    // Arrange: the first of two operations leaves word 4, and with `more` word 5
    // above it. Neither operation reads them, so only `need` says who does.
    let asks = |more: bool, later: [u32; 2]| {
        let mut made = reads(vec![0, 2], vec![]);
        (made.result, made.tail, made.more) = (Some(4), vec![0x01], if more { vec![5] } else { vec![] });
        let ops = [made, reads(vec![1, 3], vec![])];
        let mut need = vec![1, 1, 1, 1, later[0], later[1]];
        let start = State { stack: vec![3, 2, 1, 0], cost: 0, code: None, mem: Vec::new(), top: 0, below: 0 };
        let states = run_with(&ops, vec![start.clone()], &mut need, 9, &Options::default(), false).unwrap();
        let anew = run_anew(&ops, vec![start], &mut vec![1, 1, 1, 1, later[0], later[1]], 9, &Options::default(), false).unwrap();
        [states, anew].map(|states| states.iter().map(|s| (s.stack.clone(), s.cost, s.bytes())).collect::<Vec<_>>())
    };

    // Act: the same operations and states each time, in one process.
    let asked = [(false, [0, 0]), (false, [1, 0]), (true, [1, 0]), (true, [1, 1])].map(|(more, later)| asks(more, later));

    // Assert: what is found is what a search of its own finds.
    for [found, anew] in &asked { assert_eq!(found, anew); }
    assert!(asked[0][0] != asked[1][0] && asked[2][0] != asked[3][0]);
}

#[test]
fn a_search_asked_again_under_other_names_gives_the_same_for_the_same_work() {
    // Arrange: the values of each case by number, the reads left of each, and
    // whether two operands may change places.
    let word = U256::from(0x1234);
    let ask = |rename: fn(u32) -> u32, need: [u32; 5], commutes, mem: &[(u32, u16)], opt: &Options| {
        let mut op = reads(vec![rename(1), IMM, rename(3)], vec![word]);
        op.commutes = commutes;
        let (mut reads, mut copy) = (vec![7; 40], vec![true; 40]);
        for (v, left) in need.into_iter().enumerate() { reads[rename(v as u32) as usize] = left; }
        copy[rename(1) as usize] = need[1] > 1;
        let start = [0, 1, 2, 3, 0].map(rename);
        let mem: Vec<_> = mem.iter().map(|&(v, place)| (rename(v), place)).collect();
        worked(|| arrangements_new(&start, &op, &reads, &copy, opt, false, &mem))
    };
    let back = |(found, work): (Vec<(Vec<u32>, u32, Vec<u8>)>, u64)| {
        let named = |v: u32| if v & IMM == 0 { v - 30 } else { v };
        (found.into_iter().map(|(stack, cost, bytes)| (stack.into_iter().map(named).collect(), cost, bytes)).collect::<Vec<_>>(), work)
    };
    let opt = Options { max_moves: 4, max_swap: 16, slack: 2, places: 14, ..Options::default() };
    let mut seen = Vec::new();
    for need in [[1, 1, 1, 1, 0], [2, 2, 0, 1, 0], [0, 1, 1, 3, 0]] {
        for commutes in [false, true] {
            for mem in [&[][..], &[(1, 0)], &[(3, 2)]] {
                // Act
                let first = ask(|v| v, need, commutes, mem, &opt);
                let again = back(ask(|v| v + 30, need, commutes, mem, &opt));

                // Assert
                assert!(first.1 > 1);
                assert_eq!(first, again);
                seen.push(first);
            }
        }
    }
    // What differs in one thing alone is not taken for the same.
    let narrow = Options { max_moves: 3, ..opt };
    assert_ne!(ask(|v| v, [1, 1, 1, 1, 0], false, &[], &narrow).1, seen[0].1);
    assert!((1..seen.len()).any(|k| seen[k].0 != seen[0].0));
}

#[test]
fn a_search_of_an_array_kernel_is_not_taken_for_one_without() {
    // Arrange: operands further down than three moves reach, where a kernel
    // with an array alone brings them up another way.
    let op = reads(vec![0, 1, 2, 3], vec![]);
    let ask = |array_base| {
        let opt = Options { max_moves: 3, max_swap: 16, array_base, ..Options::default() };
        worked(|| arrangements_new(&[0, 1, 2, 3, 4, 5, 6, 7], &op, &[1; 8], &[false; 8], &opt, false, &[]))
    };

    // Act
    let plain = ask(0);
    let array = ask(32);

    // Assert: each its own, in whichever order they are asked.
    assert!(plain.0.is_empty());
    assert_eq!(array.0.len(), 1);
    assert_eq!((ask(0), ask(32)), (plain, array));
}

#[test]
fn deep_swap_exposes_a_last_use_below_the_default_window() {
    let mut op = reads(vec![10, 0], vec![]);
    op.commutes = true;
    let stack: Vec<_> = (0..12).collect();
    let opt = Options {
        max_moves: 1,
        max_swap: 12,
        ..Options::default()
    };
    let routes = arrangements_new(&stack, &op, &[1; 12], &[true; 12], &opt, true, &[]);
    assert!(routes
        .iter()
        .any(|(s, gas, bytes)| matches(s, &op) && *gas == 3 && bytes == &[0x9a]));
}

#[test]
fn commutative_tails_absorb_only_instruction_aligned_swaps() {
    for op in [1, 2, 8, 9, 0x14, 0x16, 0x17, 0x18] {
        let mut bytes = vec![0x60, 0x90, 0x90, op];
        assert_eq!(Op::orient(&mut bytes, false), 0);
        assert_eq!(Op::orient(&mut bytes, true), 3);
        assert_eq!(bytes, [0x60, 0x90, op]);
        assert_eq!(Op::orient(&mut bytes, true), 0);
    }
    assert_eq!(Op::orient(&mut vec![0x90, 3], true), 0);
}

#[test]
fn deep_search_can_push_the_live_operand_last() {
    let mut op = reads(vec![0, 1], vec![]);
    op.commutes = true;
    let opts = Options::default();
    let start = [1, 0, 2];
    let need = [2, 1, 1];
    let (_, gas, moves) = swapped_up(&start, &op, &need, &opts, &[]).unwrap();
    assert_eq!((gas, moves), (6, vec![0x91, 0x81]));
}

#[test]
fn comparisons_absorb_a_swap_but_never_push_data() {
    for (lt, gt) in [(0x10, 0x11), (0x12, 0x13)] {
        let mut op = reads(vec![1, 0], vec![]);
        op.tail = vec![lt];
        op.gas = 3;
        let start = State {
            stack: vec![0, 1],
            cost: 0,
            code: None,
            mem: vec![],
            top: 0,
            below: 0,
        };
        let states = run_with(
            &[op.clone()],
            vec![start],
            &mut vec![1, 1],
            2,
            &Options::default(),
            true,
        )
        .unwrap();
        assert_eq!(states[0].bytes(), [gt]);
        assert_eq!(states[0].cost, 3);
        let mut data = vec![0x61, 0x80, 0x90, lt];
        assert_eq!(Op::orient(&mut data, false), 0);
        assert_eq!(data, [0x61, 0x80, 0x90, lt]);
    }
}

#[test]
fn wide_entry_can_evict_non_operands_when_copies_bury_a_live_value() {
    let mut args: Vec<_> = (0..9).map(|i| IMM | i).collect();
    args.push(0);
    let op = reads(args, (1..=9).map(U256::from).collect());
    let start = State {
        stack: (0..13).collect(),
        cost: 0,
        code: None,
        mem: vec![],
        top: 0,
        below: 0,
    };
    let mut need = vec![1; 13];
    need[0] += 1;
    let opt = Options {
        places: 32,
        deep_operands: true,
        max_moves: 1,
        max_swap: 1,
        ..Options::default()
    };
    let states = run_with(&[op], vec![start.clone()], &mut need, 13, &opt, false).unwrap();
    for state in states {
        assert_eq!(state.top, 6);
        let mut live = state.stack;
        live.extend(state.mem.iter().map(|&(v, _)| v));
        live.sort_unstable();
        assert_eq!(live, start.stack);
    }
}

#[test]
fn place_last_use_before_push_and_copy() {
    for (arg, tail) in [(IMM, vec![0x60, 7]), (1, vec![0x81])] {
        let op = reads(vec![0, arg], vec![U256::from(7)]);
        let (_, cost, code) =
            swapped_up(&[0, 1, 2], &op, &[1, 2, 1], &Options::default(), &[]).unwrap();
        assert_eq!(code, [vec![0x91], tail].concat());
        assert_eq!(cost, 6);
    }
    let mut op = reads((0..6).collect(), vec![]);
    op.call = Some(TailSite::Call(0));
    let plans = arrangements_new(
        &op.req,
        &op,
        &[1; 6],
        &[true; 6],
        &Options::default(),
        false,
        &[],
    );
    assert_eq!(plans, vec![(op.req, 0, vec![])]);
}

#[test]
fn a_last_argument_at_dup16_can_survive_two_pushes() {
    let op = reads(vec![IMM, IMM | 1, 0], vec![U256::from(7), U256::from(8)]);
    let start = State {
        stack: (0..16).collect(),
        cost: 0,
        code: None,
        mem: vec![],
        top: 0,
        below: 0,
    };
    let mut need = vec![1; 16];
    need[0] += 1;
    let opt = Options {
        places: 16,
        max_moves: 3,
        max_swap: 2,
        ..Options::default()
    };
    let try_layout = |options: &Options| {
        run_with(
            std::slice::from_ref(&op),
            vec![start.clone()],
            &mut need.clone(),
            16,
            options,
            false,
        )
    };
    assert!(try_layout(&opt).is_err());
    let states = try_layout(&Options {
        deep_operands: true,
        ..opt
    })
    .unwrap();
    for state in states {
        assert_eq!(state.top, 2);
        let mut live = state.stack.clone();
        live.extend(state.mem.iter().map(|&(v, _)| v));
        live.sort_unstable();
        assert_eq!(live, start.stack);
    }
}

#[test]
fn operands_past_the_search_are_swapped_up_two_swaps_each() {
    // Arrange: eight values in the stack's order turned round, each
    // read once and not after.
    let op = reads((0..8).collect(), Vec::new());
    let start: Vec<u32> = (0..8).rev().collect();
    let need = vec![1; 8];

    // Act
    let (stack, cost, bytes) =
        swapped_up(&start, &op, &need, &Options::default(), &[]).expect("an arrangement");

    // Assert: the operands in their order, by swaps alone.
    assert_eq!(stack, op.req);
    assert!(bytes.iter().all(|b| (0x90..=0x9f).contains(b)));
    assert_eq!(cost as usize, 3 * bytes.len());
}

#[test]
fn an_operand_read_twice_and_one_needed_later_are_copied_first() {
    // Arrange: value 0 read twice, value 1 read once here and once
    // more later, and an immediate not yet on the stack.
    let op = reads(vec![0, 1, 0, IMM], vec![U256::from(7)]);
    let need = vec![2, 2];

    // Act
    let (stack, _, bytes) =
        swapped_up(&[1, 0], &op, &need, &Options::default(), &[]).expect("an arrangement");

    // Assert: a copy of 1 is left under the operands, and the code
    // has two DUPs and the PUSH.
    assert_eq!(stack, vec![1, 0, 1, 0, IMM]);
    assert_eq!(
        bytes.iter().filter(|b| (0x80..=0x8f).contains(*b)).count(),
        2
    );
    assert!(bytes.windows(2).any(|w| w == [0x60, 7]));
}

#[test]
fn a_value_on_top_takes_the_place_of_the_dead_copy_that_holds_its_own() {
    // Arrange: where two sides of a branch meet, words 3 and 5 as
    // one side left them and 7 computed; the other side computed
    // all three anew (6, 7, 8 on top), so that the old 0 and 2
    // and a value 4 only the first side read are dead.
    let layout = [7, 1, 8, 9, 6];
    let start = [0, 1, 2, 9, 4, 6, 7, 8];
    let mut need = vec![1; 10];
    [0, 2, 4].iter().for_each(|&dead: &usize| need[dead] = 0);

    // Act
    let aimed = cleared_toward(&start, &need, &layout);
    let plain = cleared(&start, &need);

    // Assert: each dead copy goes for one swap and one pop, and the
    // stack is then the layout; dropped the shallowest first, the
    // same swaps leave three words out of place.
    assert_eq!(aimed.0, layout);
    assert_eq!(aimed.1, 15);
    assert_eq!(aimed.2, vec![0x94, 0x50, 0x95, 0x50, 0x90, 0x50]);
    assert_eq!(plain.1, 15);
    assert_ne!(plain.0, layout);
}

#[test]
fn a_dead_copy_no_value_above_is_wanted_at_is_dropped_as_before() {
    // Arrange: nothing of the layout lies above the dead copies.
    let start = [0, 1, 2, 3];
    let need = vec![0, 1, 0, 1];

    // Act
    let aimed = cleared_toward(&start, &need, &[1, 3]);

    // Assert
    assert_eq!(aimed, cleared(&start, &need));
}

#[test]
fn swaps_only_need_the_accessible_suffix() {
    let start: Vec<u32> = (0..23).collect();
    let need = vec![1; 23];
    let plan = |v| {
        swapped_up(
            &start,
            &reads(vec![v], vec![]),
            &need,
            &Options::default(),
            &[],
        )
    };
    let (end, _, bytes) = plan(6).unwrap();
    assert_eq!(bytes, [0x9f]);
    assert_eq!(end[..6], start[..6]);
    assert!(plan(5).is_none());
}

#[test]
fn a_last_use_can_move_from_swap16_before_duplication() {
    // Arrange: value 0 read twice, its one copy seventeen deep.
    let op = reads(vec![0, 0], Vec::new());
    let start: Vec<u32> = (0..17).collect();
    let need = vec![2; 17];

    // Act
    let found = swapped_up(&start, &op, &need, &Options::default(), &[]);

    // Assert
    assert_eq!(found.unwrap().2, [0x9f, 0x80]);
    assert!(swapped_up(
        &(0..18).collect::<Vec<_>>(),
        &op,
        &[2; 18],
        &Options::default(),
        &[]
    )
    .is_none());
}

#[test]
fn flat_spills_live_dag_beyond_dup16() {
    let mut graph = crate::graph::FGraph::over(U256::from(65537));
    let inputs: Vec<_> = (0..24).map(|i| graph.input(32 * i)).collect();
    let squares: Vec<_> = inputs.iter().map(|&x| graph.mul(x, x)).collect();
    let outputs: Vec<_> = inputs.iter().zip(squares).map(|(&x, y)| graph.add(x, y)).collect();
    let low = crate::lower::lower(&graph, &outputs, None, false);
    let opt = Options { beam: 1, max_moves: 4, max_swap: 6, ..Options::default() };
    let built = emit(&low, None, &opt).unwrap();
    let lifted = crate::lift::lift(&built.code, graph.modulus).unwrap();
    crate::lift::check(&lifted, &graph, &outputs).unwrap();
    crate::lift::witness(&lifted, &graph).unwrap();
    let mut data = vec![0u8; inputs.len() * 32];
    for (i, x) in data.chunks_mut(32).enumerate() { x[31] = i as u8; }
    let result = evmrun::World::new(&built.code).call(&data);
    assert_eq!(result.error, None);
    assert_eq!(result.gas, built.gas);
    assert_eq!(result.output.len(), inputs.len() * 32);
    for (i, word) in result.output.chunks(32).enumerate() {
        assert_eq!(U256::from_be_slice(word), U256::from(i * i + i));
    }
}

#[test]
fn a_word_read_after_memory_is_forgotten_is_not_spilled_before() {
    // Arrange: a read of the lowest of 18 words, and then an instruction
    // that forgets memory or none. The other 17 are read after both.
    let run = |forgets: bool| {
        let mut last = reads(vec![], vec![]);
        if forgets {
            let mut traits = crate::lower::LOp::Size.traits();
            traits.writes = MemDomain::UNKNOWN;
            last.traits = Some(traits);
        }
        let start = State { stack: (0..18).collect(), cost: 0, code: None, mem: Vec::new(), top: 0, below: 0 };
        let opt = Options { places: 16, ..Options::default() };
        run_with(&[reads(vec![0], vec![]), last], vec![start], &mut vec![1; 18], u32::MAX, &opt, false)
    };

    // Act
    let (kept, lost) = (run(false), run(true));

    // Assert
    assert!(kept.is_ok_and(|states| states.iter().all(|state| !state.mem.is_empty())));
    let why = String::from(lost.err().expect("no layout"));
    assert!(why.contains("17 of them are read again after a call or a copy"), "{why}");
}

#[test]
fn a_word_that_is_too_deep_has_the_place_of_one_that_is_read_later() {
    // Arrange: two loads that stay on the stack, and then a word past DUP16. It
    // lies under words that are read later, or over a dead one.
    let load = |id: u32, from: u64| Op { result: Some(id), tail: vec![0x35], ..reads(vec![IMM], vec![U256::from(from)]) };
    let store = |v: u32, at: u64| Op { tail: vec![0x52], ..reads(vec![v, IMM], vec![U256::from(at)]) };
    let plan = [load(20, 4), store(20, 0), load(21, 36), store(21, 32), store(1, 64)];
    let run = |stack: Vec<u32>, dead: Option<u32>, sweep: bool| {
        let mut need = vec![1; 22];
        plan.iter().flat_map(Op::values).for_each(|v| need[v as usize] += 1);
        if let Some(v) = dead { need[v as usize] = 0; }
        let start = State { stack, cost: 0, code: None, mem: Vec::new(), top: 0, below: 0 };
        run_with(&plan, vec![start], &mut need, u32::MAX, &Options { sweep, ..Options::default() }, false)
    };
    let deep: Vec<u32> = (1..17).collect();
    let over: Vec<u32> = (0..17).collect();

    // Act
    let (given, raised) = (run(deep.clone(), None, false), run(deep, None, true));
    let (kept, swept) = (run(over.clone(), Some(0), false), run(over, Some(0), true));

    // Assert: every word that is read later is still there, once, and no other.
    assert!(given.is_err() && kept.is_err());
    let all: Vec<u32> = (1..17).chain([20, 21]).collect();
    for state in raised.unwrap().into_iter().chain(swept.unwrap()) {
        let mut held = state.stack.clone();
        held.sort_unstable();
        assert_eq!((held, state.mem.len()), (all.clone(), 0));
    }
}

#[test]
fn words_are_moved_below_the_bytes_of_a_buffer_or_not_at_all() {
    // Arrange: 20 words, all read again, and an operation that reads the
    // lowest. It writes to a buffer, as the first or after others.
    let run = |filled: bool, places: u16| {
        let mut op = reads(vec![0], vec![]);
        let mut traits = crate::lower::LOp::Size.traits();
        traits.buffer = Some(crate::lower::Beneath { start: 0, places, filled });
        op.traits = Some(traits);
        let start = State { stack: (0..20).collect(), cost: 0, code: None, mem: Vec::new(), top: 0, below: 0 };
        let opt = Options { places: 16, deep_operands: true, kept_from: 64, ..Options::default() };
        run_with(&[op], vec![start], &mut vec![2; 20], u32::MAX, &opt, false)
    };

    // Act
    let (first, later, room, tight) = (run(false, 0), run(true, 0), run(true, 20), run(true, 1));

    // Assert: above the buffer only while it is empty, and below it only with
    // room for all that waits there.
    assert!(first.is_ok_and(|states| states.iter().all(|state| state.below == 0 && state.bytes().contains(&0x52))));
    assert!(matches!(later, Err(LayoutError::StackDepth(_))));
    assert!(room.is_ok_and(|states| states.iter().all(|state| (1..=20).contains(&state.below) && state.top == state.below)));
    assert!(tight.is_err());
}

#[test]
fn a_word_that_is_read_once_a_buffer_opens_has_a_place_below_it() {
    // Arrange: 20 words that are read later, and an operation that reads the
    // fourth from the bottom. A buffer opens right after it.
    let run = |places: Option<u16>| {
        let mut op = reads(vec![3], vec![]);
        let mut traits = crate::lower::LOp::Size.traits();
        traits.opens = places.map(|places| crate::lower::Beneath { start: 0, places, filled: false });
        op.traits = Some(traits);
        let start = State { stack: (0..20).collect(), cost: 0, code: None, mem: Vec::new(), top: 0, below: 0 };
        let opt = Options { places: 16, ..Options::default() };
        run_with(&[op], vec![start], &mut vec![2; 20], u32::MAX, &opt, false)
    };

    // Act
    let (none, tight, room) = (run(None), run(Some(0)), run(Some(8)));

    // Assert: without room all are back on the stack before it opens.
    assert!(none.is_ok_and(|states| states.iter().all(|state| state.top > 0 && state.below == 0)));
    assert!(tight.is_ok_and(|states| states.iter().all(|state| state.mem.is_empty() && state.below == 0)));
    assert!(room.is_ok_and(|states| states.iter().all(|state| (1..=8).contains(&state.below))));
}
