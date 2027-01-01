use super::*;
use super::{variants::focus_loops, peephole::pad_step};
use crate::codegen::{ARMS, DROPS, EITHER, IDLE};

#[test]
fn direct_turns_require_boolean_counts() {
    use LOp::*;
    let ops = [Word(4), Num(U256::ONE), Eq(0,1), Lt(0,1), SLt(0,1), IsZero(2),
        And(0,1), Or(2,3), And(2,4), Or(0,1), WAdd(2,3), And(0,3)];
    for id in 0..ops.len() {
        assert_eq!(direct::boolean(&ops, id as u32), (2..=8).contains(&id));
    }
}

#[test]
fn wide_results_consume_the_pointer_once() {
    use crate::graph::CallInput;
    for (lanes, tail, gas) in [
        (vec![(7, 0)], vec![0x90, 0x51, 0x90], 149),
        (vec![(8, 1)], vec![0x81, 0x60, 32, 1, 0x51, 0x91, 0x50], 160),
        (vec![(7, 0), (8, 1), (9, 3)], vec![
            0x81, 0x60, 96, 1, 0x51, 0x91, 0x90, 0x81, 0x60, 32, 1, 0x51, 0x91, 0x51, 0x90,
        ], 188),
    ] {
        let last = lanes.last().unwrap().1;
        let (code, cost) = Builder::wide_call(5, CallInput::BytePrefix, last, &lanes);
        assert!(code.starts_with(&super::super::CLAMP_BYTES));
        let call = code.iter().position(|&b| b == 0xfa).unwrap();
        assert_eq!(&code[call + 1..], tail);
        assert_eq!(cost, gas + 44);
    }
}

#[test]
fn deep_swaps_preserve_operand_order_and_store_bases() {
    use super::moves::hoist_swaps;
    for n in 0x91..=0x9e {
        for op in [0x01, 0x03, 0x10, 0x1b] {
            let mut code = vec![0x91, op, 0x90, n, 0x90];
            assert_eq!(hoist_swaps(&mut code, 0), 6);
            assert_eq!(code, [n + 1, 0x91, op]);
        }
    }
    for push in [vec![0x5f], vec![0x60, 32]] {
        let mut code = [vec![0x81], push.clone(), vec![1, 0x90, 0x9e, 0x90, 0x52]].concat();
        assert_eq!(hoist_swaps(&mut code, 0), 6);
        assert_eq!(code, [vec![0x9d, 0x81], push, vec![1, 0x52]].concat());
    }
    for mut code in [
        vec![0x91, 1, 0x90, 0x9f, 0x90], // SWAP17
        vec![0x91, 8, 0x90, 0x95, 0x90], // ternary
        vec![0x64, 0x91, 1, 0x90, 0x95, 0x90], // immediate
        vec![0x81, 0x5f, 1, 0x90, 0x91, 0x90, 0x52], // moves the base
    ] {
        let old = code.clone();
        assert_eq!(hoist_swaps(&mut code, 0), 0);
        assert_eq!(code, old);
    }
}

#[test]
fn early_pops_rebase_external_copies_only() {
    // Nine dead inputs beneath a computed address, as in the ML-DSA loop.
    let mut code: Vec<_> = (1..=15).flat_map(|x| [0x60, x]).collect();
    let start = code.len();
    code.extend([0x8e, 0x60, 5, 0x1b, 0x8d, 1, 0x80, 1]);
    code.extend([0x90, 0x50].repeat(9));
    code.extend([0x5f, 0x52, 0x60, 32, 0x52, 0x60, 64, 0x5f, 0xf3]);
    let before = evmrun::World::new(&code).call(&[]);
    assert_eq!(early_literals(&mut code, start), 27);
    assert_eq!(code[start..start + 9], [0x50; 9]);
    assert_eq!(code[start + 9..start + 17], [0x85, 0x60, 5, 0x1b, 0x84, 1, 0x80, 1]);
    let after = evmrun::World::new(&code).call(&[]);
    assert_eq!(after.error, None);
    assert_eq!(before.output, after.output);
    assert_eq!(before.gas, after.gas + 27);

    for mut bytes in [vec![0x81], vec![0x83, 0x82, 1], vec![0x80, 0x84, 1], vec![0x5f, 0x51], vec![0xfa]] {
        bytes.extend([0x90, 0x50].repeat(2));
        let original = bytes.clone();
        assert_eq!(early_literals(&mut bytes, 0), 0);
        assert_eq!(bytes, original);
    }
}

#[test]
fn a_mask_is_made_of_ones_for_size_alone() {
    let mask = |bits: usize| (U256::ONE << bits) - U256::ONE;
    let made = |bits: usize| (vec![0x5f, 0x19, 0x60, bits as u8, 0x1b, 0x19], 14);
    let least = [U256::from(255), mask(40), mask(128) - U256::ONE, mask(128) << 8, U256::MAX];

    for bits in (48..256).step_by(8).chain([49, 127, 129, 255]) {
        assert_eq!(push_const(mask(bits), Some(200), true), made(bits), "{bits}");
        // At the price of Osaka and 200 runs the mask of an address would be made for gas too.
        assert_ne!(push_const(mask(bits), Some(200), false), made(bits), "{bits}");
        assert_eq!(push_const(mask(bits), None, true), (push_bytes(mask(bits)), 3), "{bits}");
    }
    // Another word, or one that a PUSH has in 6 bytes, is pushed as for gas.
    for value in least {
        assert_eq!(push_const(value, Some(200), true), push_const(value, Some(200), false), "{value:x}");
    }
}

#[test]
fn compact_decrement_pays_for_not_with_saved_swaps() {
    assert_eq!(push_const(U256::MAX, Some(500), false), (vec![0x5f, 0x19], 5));
    assert_eq!(push_const(U256::MAX, Some(10_000), false), (push_bytes(U256::MAX), 3));
    let mut other = push_bytes(U256::MAX - U256::ONE);
    other.extend([1, 0x90, 0x50, 0x90, 0x50]);
    assert_eq!(early_literals(&mut other, 0), 0);
    for n in [1, 2, 3, 16, 17] {
        let mut code: Vec<_> = (1..=n).flat_map(|x| [0x60, x as u8]).collect();
        code.push(0x5f);
        let start = code.len();
        code.extend(push_bytes(U256::MAX));
        code.push(1);
        code.extend([0x90, 0x50].repeat(n));
        code.extend([0x5f, 0x52, 0x60, 32, 0x5f, 0xf3]);
        let before = evmrun::World::new(&code).call(&[]);
        let saved = early_literals(&mut code, start);
        if (2..=16).contains(&n) {
            assert_eq!(code[start], 0x8f + n as u8);
            assert_eq!(code[start + 1 + n..start + 4 + n], [0x5f, 0x19, 1]);
            assert_eq!(saved, 3 * (n as u32 - 1) - 2);
        } else {
            assert_eq!(saved, 0);
        }
        let after = evmrun::World::new(&code).call(&[]);
        assert_eq!(after.error, None);
        assert_eq!(after.output, [0xff; 32]);
        assert_eq!(before.gas, after.gas + u64::from(saved));
    }
}

#[test]
fn early_literal_keeps_operand_order_and_dup_sources() {
    for op in [0x03, 0x04, 0x05, 0x06, 0x07, 0x10, 0x11, 0x12, 0x13, 0x1a, 0x1b, 0x1c, 0x1d] {
        // PUSH 7, DUP1, PUSH 2, ADD, PUSH 0x9003, SWAP1, op.
        let mut code = vec![
            0x60, 7, 0x80, 0x60, 2, 1, 0x61, 0x90, 3, 0x90, op, 0x5f, 0x52, 0x60, 32, 0x5f,
            0xf3,
        ];
        let before = evmrun::World::new(&code).call(&[]);
        assert_eq!(early_literals(&mut code, 2), 3);
        let after = evmrun::World::new(&code).call(&[]);
        assert_eq!(after.error, None);
        assert_eq!(before.output, after.output);
        assert_eq!(before.gas, after.gas + 3);
    }
    for prefix in [0x8f, 0x5b, 0x91] {
        let mut code = vec![prefix, 0x60, 2, 0x90, 0x06];
        assert_eq!(early_literals(&mut code, 0), 0);
    }
}

#[test]
fn early_modulus_preserves_the_rom_reload() {
    for copy in [0x39, 0x3c] {
        let mut code = vec![copy, 0x61, 0, 32, 0x51, 0x60, 240, 0x1c, 0x60, 36, 0x35, 0x61, 48, 1, 0x91, 9];
        let before = code.clone();
        assert_eq!(early_literals(&mut code, 0), 0);
        assert_eq!(code, before);
    }
    // Bytes inside PUSH data must not create a false boundary.
    let mut code = vec![0x60, 0x39, 0x60, 32, 0x51, 0x60, 7, 0x90, 3];
    assert_eq!(early_literals(&mut code, 0), 3);
}

#[test]
fn early_copies_cross_only_self_contained_expressions() {
    for (mut code, gas) in [
        (vec![0x60, 7, 0x60, 2, 0x81, 0x90, 3, 0x81, 0x90, 4], 6),
        (vec![0x60, 7, 0x60, 2, 0x80, 0x82, 0x91, 8], 3),
        (vec![0x60, 7, 0x60, 2, 0x81, 0x90, 0x60, 9, 0x91, 9], 3),
    ] {
        code.extend([0x5f, 0x52, 0x60, 32, 0x5f, 0xf3]);
        let before = evmrun::World::new(&code).call(&[]);
        assert_eq!(early_literals(&mut code, 2), gas);
        let after = evmrun::World::new(&code).call(&[]);
        assert_eq!(after.error, None);
        assert_eq!(before.output, after.output);
        assert_eq!(before.gas, after.gas + u64::from(gas));
    }
    for mut code in [vec![0x5f, 0x80, 0x90, 3], vec![0x5f, 0x5f, 0x81, 0x91, 8]] {
        assert_eq!(early_literals(&mut code, 0), 0);
    }
}

#[test]
fn stride_requires_a_full_ordered_domain() {
    let graph = crate::graph::FGraph::over(U256::from(17));
    let mut low = crate::lower::lower(&graph, &[], None, false);
    low.ops = vec![LOp::Var(0), LOp::Num(U256::from(8)), LOp::ShrBy(1, 0),
        LOp::Num(U256::from(3)), LOp::And(2, 3)];
    let mut sw = Switch { sel: 4, links: vec![(0,0,0), (0,1,0), (0,2,0)],
        default: 0, table: 0, before: vec![] };
    assert!(sw.ordered(&low));
    sw.links.swap(0, 1);
    assert!(!sw.ordered(&low));
    sw.links.swap(0, 1);
    sw.links.pop();
    assert!(!sw.ordered(&low));
}

#[test]
fn stride_padding_changes_only_the_width_of_a_push() {
    assert_eq!(pad_step(&[0x5f,0x60,7,0x52], 6), Some(vec![0x5f,0x62,0,0,7,0x52]));
    assert_eq!(pad_step(&[0x5f], 2), None);
    assert_eq!(pad_step(&[0x60,7], 1), None);
    assert_eq!(pad_step(&[0x60,7], 34), None);
    assert_eq!(pad_step(&[0x61,0x60], 4), None);
}

#[test]
fn cascading_preserves_each_witness_and_counts_fallthrough_destinations() {
    // Three paths that compute x, x + 2, and (x * 3) + 2.
    let code = [0x5b,0x61,0,0,0x56, 0x5b,0x60,2,1,0x61,0,0,0x56, 0x5b,0x60,3,2,0x60,2,1];
    let mut plan = [PlanLine::Case(0), PlanLine::empty(3), PlanLine::Case(1), PlanLine::Seg { steps: 5, witness: "1".into() }, PlanLine::Case(2), PlanLine::Seg { steps: 5, witness: "2 3".into() }];
    let arms = cascade_arms(&code, &[0,5,13], &[(2,7),(10,7)], 7, &mut plan).unwrap();
    assert_eq!(arms, [vec![], vec![0x60,2,1], vec![0x60,3,2]]);
    assert_eq!(plan[1].wire(), "SEG 1 : ");
    assert_eq!(plan[3].wire(), "SEG 4 : 1");
    assert_eq!(plan[5].wire(), "SEG 7 : 2 3");
}

#[test]
fn cascade_rejects_push_data_control_flow_and_other_exits_atomically() {
    let original = [PlanLine::Case(0), PlanLine::Seg { steps: 4, witness: "1".into() }, PlanLine::Case(1), PlanLine::Seg { steps: 3, witness: "2".into() }];
    let mut plan = original.clone();
    for prefix in [0x60, 0x56, 0x58, 0x5b] {
        let code = [0x5b,1,0x61,0,0,0x56,0x5b,prefix,1];
        assert!(cascade_arms(&code, &[0,6], &[(3,7)], 7, &mut plan).is_none());
        assert_eq!(plan, original);
    }
    let code = [0x5b,1,0x61,0,0,0x56,0x5b,2,1];
    assert!(cascade_arms(&code, &[0,6], &[(3,6)], 7, &mut plan).is_none());
    assert_eq!(plan, original);
}

#[test]
fn cascade_swaps_two_live_words_without_a_second_jump() {
    let (low, words, _) = laid("W 0\nW 32\nW 64\nT 0 1 2\nT 0 2 1\nO 3 4\n");
    let opt = Options { cascade: true, ..Options::default() };
    let built = emit_structured(&low, &words.places, &opt, 0).unwrap();
    assert_eq!(count_of(&built.code, 0x57), 1);
    assert_eq!(count_of(&built.code, 0x56), 0);
    assert!(built.plan.iter().any(|line| line == "SEG 0 : "));
}

#[test]
fn cascade_stages_only_registers_and_respects_dependencies() {
    let call = Op { req: vec![IMM, 0, 1, 3, 2], imms: vec![U256::from(32u32)],
        commutes: false, result: None, tail: vec![0x56], gas: 8, wit: None,
        places: vec![], more: vec![], traits: None, call: Some(TailSite::Call(0)) };
    let read = |v, result| Op { req: vec![v], imms: vec![], tail: vec![0x35],
        result: Some(result), call: None, ..call.clone() };
    let mut ops = [call.clone(), read(0, 2), read(1, 3), call.clone(), call.clone()];
    let stage = |ops: &[Op]| stage_calls(ops, &mut vec![2; 4]);
    let trial = stage(&ops).unwrap();
    assert_eq!(trial[6].req, [4, 5, 6, 3, 2]);
    assert_eq!((trial[4].result, trial[5].result), (Some(3), Some(2)));
    ops[2].req = vec![2];
    assert_eq!(stage(&ops).unwrap()[4].result, Some(2));
    ops[3].places = vec![Some(64)];
    assert!(stage(&ops).is_none());
}

#[test]
fn pin_reuses_only_immediate_operands_and_preserves_witnesses() {
    let wide = U256::from(u64::MAX);
    let op = Op {
        req: vec![IMM, 0, IMM | 1], imms: vec![wide, wide], commutes: false,
        result: Some(1), tail: vec![0x08], gas: 8, wit: Some(5),
        places: vec![None, Some(32)], more: vec![], traits: None, call: None,
    };
    assert!(pinned(std::slice::from_ref(&op), 3).is_none());
    let (trial, count) = pinned(&[op.clone(), op], 3).unwrap();
    assert_eq!(count, 2);
    assert_eq!(trial.len(), 3);
    assert_eq!(trial[0].tail, push_bytes(wide));
    assert_eq!(trial[0].result, Some(3));
    assert_eq!(trial[0].wit, None);
    for use_op in &trial[1..] {
        assert_eq!(use_op.req, [3, 0, IMM | 1]);
        assert_eq!(use_op.wit, Some(5));
    }
}

#[test]
fn hot_prices_extra_nested_trips_and_respects_the_runtime_limit() {
    let (_, _, mut code) = laid(summing(false));
    let opt = Options { hot: true, turns: 4, runs: 10, ..Options::default() };
    code.plan = vec![PlanLine::Numbered { head: "LOOP", id: 1, rest: String::new() },
        PlanLine::Numbered { head: "LOOP", id: 2, rest: String::new() },
        PlanLine::Body("3".into()), PlanLine::Body("4".into())].into();
    code.loops_at = vec![(2, 10), (8, 50)];
    let bytes = code.linked().len();
    assert_eq!(code.hot_cost(&opt), (false, 200 * bytes as u128 + 10 * (code.gas as u128 + 270), bytes));
    code.code.resize(crate::pack::CODE_LIMIT + 1, 1);
    assert!(code.hot_cost(&opt).0);
}

#[test]
fn a_larger_spill_peak_must_pay_for_itself_on_each_return() {
    let (_, _, mut old) = laid(summing(false));
    old.whole.returns = vec![80, 120];
    old.whole.reverts.clear();
    old.top = 32;
    old.memory_end = 32;
    old.memory = memory_gas(1);
    old.gas = 123;
    let mut new = old.clone();
    new.code.pop();
    new.top = 64;
    new.memory_end = 64;
    new.memory = memory_gas(2);
    new.gas = 116;
    new.whole.returns = vec![78, 110];
    assert!(!new.fits_memory(&old));
    new.whole.returns[0] = 77;
    assert!(new.fits_memory(&old));
    new.grows = true;
    assert!(!new.fits_memory(&old));
}

#[test]
fn only_dominating_spills_stay_parked_below_the_transient_area() {
    let mut state = State { stack: vec![], mem: vec![(2, 0), (3, 1), (4, 2)], top: 3, below: 0, cost: 0, code: None };
    let mut bytes = vec![];
    let mut stack = vec![];
    // Slot 1 holds p, and slot 2 overflows into the transient area.
    finish_spills(&mut state, &mut stack, &mut bytes, 1, 32, 96, 3).unwrap();
    assert_eq!(state.mem, [(2, 0)]);
    assert_eq!(stack, [3, 4]);
    assert_eq!(bytes, [0x60, 64, 0x51, 0x90, 0x60, 96, 0x51, 0x90]);
    assert_eq!(state.cost, 18);
    // No reservation on an arm. Slot zero must return to the stack.
    bytes.clear();
    finish_spills(&mut state, &mut stack, &mut bytes, 0, 96, 96, 3).unwrap();
    assert_eq!(bytes, [0x60, 96, 0x51]);
    assert!(state.mem.is_empty());
}

/// The next number below `below` of a fixed sequence.
fn next(seed: &mut u64, below: u64) -> u32 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    (*seed % below) as u32
}

/// A few steps over six tests and three requirements: branches, some
/// with steps inside them down to `depth`, and requirements.
fn steps(seed: &mut u64, depth: usize) -> Vec<Step> {
    let mut steps = Vec::new();
    for _ in 0..next(seed, 5) {
        let inside = |seed: &mut u64| if depth > 0 && next(seed, 3) == 0 { self::steps(seed, depth - 1) } else { Vec::new() };
        steps.push(match next(seed, 4) {
            0 => Step::Revert { asked: next(seed, 3) as usize, upto: next(seed, 200), tail: next(seed, 50) },
            _ => Step::Fork { test: next(seed, 6), less: (next(seed, 20), next(seed, 20)), taken: inside(seed), other: inside(seed) },
        });
    }
    steps
}

#[test]
fn only_failures_can_spend_the_revert_allowance() {
    let trace = |upto| [Step::Revert { asked: 0, upto, tail: 4 }];
    let old = trace(20);
    let compare = |gas, upto, allowance| {
        none_dearer((gas, &trace(upto)), (100, &old), &HashSet::new(), allowance)
    };
    assert!(compare(99, 36, 16));
    assert!(!compare(99, 37, 16));
    assert!(!compare(100, 21, 0));
    assert!(!compare(101, 19, 16));
}

#[test]
fn tests_counted_apart_give_the_answer_of_the_walk() {
    // Arrange: pairs of traces, the second's costlier path dearer by
    // up to 60, so that some pairs have a way that is dearer and some
    // have none.
    let mut seed = 0x2545f4914f6cdd1d;
    let pairs: Vec<(Vec<Step>, Vec<Step>, i64)> = (0..4000).map(|_| (steps(&mut seed, 2), steps(&mut seed, 2), next(&mut seed, 60) as i64)).collect();

    // Act: each pair compared with its bare tests counted apart, and
    // with every test walked both ways.
    let answers: Vec<(bool, bool, usize)> = pairs
        .iter()
        .map(|(new, old, more)| {
            let mut tests = HashMap::new();
            bare(new, &mut tests);
            bare(old, &mut tests);
            let alone: HashSet<u32> = tests.into_iter().filter(|&(_, bare)| bare).map(|(test, _)| test).collect();
            (none_dearer((1000, new), (1000 + more, old), &alone, 16), none_dearer((1000, new), (1000 + more, old), &HashSet::new(), 16), alone.len())
        })
        .collect();

    // Assert: the same answer for every pair, with both answers and
    // tests counted apart among them.
    assert!(answers.iter().all(|(apart, walked, _)| apart == walked));
    assert!(answers.iter().filter(|(_, walked, alone)| *walked && *alone > 0).count() > 100);
    assert!(answers.iter().filter(|(_, walked, alone)| !*walked && *alone > 0).count() > 100);
}

/// A kernel's text lowered and laid out as `tarn lean` does its shared
/// copy: what was lowered, the kernel of words and the code.
fn laid(text: &str) -> (Lowered, crate::words::Words, Structured) {
    laid_with_stops(text, true)
}

fn laid_with_stops(text: &str, stops: bool) -> (Lowered, crate::words::Words, Structured) {
    let (low, words) = lowered_with_stops(text, stops);
    let built = emit_structured(&low, &words.places, &Options::default(), 0).unwrap();
    (low, words, built)
}

fn lowered_with_stops(text: &str, stops: bool) -> (Lowered, crate::words::Words) {
    use crate::words::{words, AtOnce, Shared};
    let source = crate::graph::parse(text);
    let shared = Shared::with_stops(&source.graph, &source.outputs, &source.bodies, &source.requires, true, AtOnce::Nowhere, stops).expect("a copy that is laid out");
    let low = crate::lower::lower_structured(&shared.graph, &shared.outputs, &shared.bodies, &shared.requires);
    let words = words(&source.graph, &source.outputs, &source.bodies, &source.requires, &source.ran, &shared, &low).unwrap();
    (low, words)
}

#[test]
fn a_buffer_redraw_can_reach_beyond_the_first_sixty_four_spills() {
    let (low, _) = lowered_with_stops("W 0\nU 20\neffect Open(32) -\neffect Put 2 1 0\neffect Peek 3 1\neffect Return 4 4\nO 5\n", true);
    let options = Options { under: true, ..Options::default() };
    let mut builder = Builder::new(&low, &options);
    let ids: Vec<_> = low.ops.iter().enumerate().filter_map(|(id, op)|
        matches!(op, LOp::Effect(crate::graph::Effect::Put | crate::graph::Effect::Peek, ..)).then_some(id)).collect();
    let start = builder.open[&ids[0]].start;
    builder.under.insert(start, [0, 2, 73].into_iter().collect());
    let free = builder.asides(std::iter::empty());
    let window = &free[&ids[0]];
    assert!(std::rc::Rc::ptr_eq(window, &free[&ids[1]]));
    assert_eq!((window[0], window[1], window[71]), (32, 96, 74 * 32));
    let stack: Vec<u32> = (0..126).collect();
    let mut target = stack.clone();
    target.swap(0, 1);
    let (_, moves, used) = dug_out(&stack, &target, |i| window.get(i).copied()).unwrap();
    assert!(used > 64);
    let mut code = Vec::new();
    for &v in &stack { code.extend(push_bytes(U256::from(v))); }
    code.extend(moves);
    for _ in 2..stack.len() { code.push(0x50); }
    code.extend([0x5f, 0x52, 0x60, 32, 0x52, 0x60, 64, 0x5f, 0xf3]);
    let answer = evmrun::World::new(&code).call(&[]);
    assert!(!answer.reverted);
    assert_eq!(answer.output, [U256::ZERO, U256::ONE].map(|n| n.to_be_bytes::<32>()).concat());
}

#[test]
fn borrowing_a_suffix_keeps_the_table_reserved_between_and_after_hashes() {
    use crate::graph::Effect::{Over, Peek, Put, Return};
    let (low, _) = lowered_with_stops(
        "W 0\nU 20\nU 40\neffect Open(32) -\neffect Put 3 1 0\neffect Peek 4 1\n\
         effect HashOver 5 2 1\neffect Put 6 1 6\neffect HashOver 7 2 1\n\
         effect Put 8 1 8\neffect Peek 9 1\neffect Return 10 10\nO 11\n", true);
    let mut builder = Builder::new(&low, &Options::default());
    builder.keep_from(32);
    let free = builder.asides(std::iter::empty());
    let mut seen = 0;
    for (id, op) in low.ops.iter().enumerate() {
        if matches!(op, LOp::Effect(Put | Peek | Over(_), ..)) {
            let buffer = builder.open[&id];
            assert!(matches!(low.ops[buffer.end], LOp::Effect(Return, ..)));
            assert_eq!(buffer.places, 0);
            assert_eq!(&*free[&id], &[0]);
            seen += 1;
        }
    }
    assert_eq!(seen, 7);
}

#[test]
fn a_final_back_edge_keeps_its_table_when_the_exit_opens_another_buffer() {
    use crate::graph::Effect::Next;
    let (low, _) = lowered_with_stops(
        "U 0\nU 1\nU 20\neffect Open(32) -\neffect Put 3 2 1\neffect Carry 4 0\neffect Head 5 5\n\
         S 5 1\neffect Peek 6 2\nwadd 5 8\neffect Carry 8 9\neffect Next 10 10\n\
         effect Open(0) 6\neffect ReturnBytes(0,0,0) 12 0\neffect Select 6 7 11 13\nO 14\n", true);
    let builder = Builder::new(&low, &Options::default());
    let edge = low.ops.iter().position(|op| matches!(op, LOp::Effect(Next(_), ..))).unwrap();
    assert_eq!(builder.open[&edge].end, edge);
    assert_eq!(&*builder.asides(std::iter::empty())[&edge], &[0]);
}

fn reversing_loop(base: usize) -> String {
    // Put initializes the table without ZeroWords. The loop reads it
    // twice, reversing 19 carried words between reads, beyond SWAP16.
    let mut text = vec!["U 0".into(), "U 1".into(), "U 2".into(), "U 63".into(), format!("U {base:x}")];
    let mut line = |s: String| { text.push(s); text.len() - 1 };
    let open = line(format!("effect Open({base}) -"));
    let put = line(format!("effect Put {open} 4 3"));
    let index = line(format!("effect Carry {put} 0"));
    let mut state = vec![index];
    for k in 5..24 {
        let word = line(format!("U {k:x}"));
        state.push(line(format!("effect Carry {} {word}", state.last().unwrap())));
    }
    let result = line(format!("effect Carry {} 0", state.last().unwrap()));
    state.push(result);
    let names = |xs: &[usize]| xs.iter().map(usize::to_string).collect::<Vec<_>>().join(" ");
    let head = line(format!("effect Head {result} {}", names(&state)));
    let test = line(format!("S {index} 2"));
    let read = line(format!("effect Peek {head} 4"));
    let inc = line(format!("wadd {index} 1"));
    let next = line(format!("effect Carry {read} {inc}"));
    let last = line(format!("effect Carry {next} {read}"));
    state.pop();
    state[0] = next;
    state[1..].reverse();
    state.push(last);
    let turn = line(format!("effect Next {last} {}", names(&state)));
    let done = line(format!("effect Return {head} {result}"));
    let fork = line(format!("effect Select {head} {test} {turn} {done}"));
    line(format!("O {fork}"));
    text.join("\n") + "\n"
}

#[test]
fn a_first_peek_in_a_turn_reserves_the_table_through_deep_back_edge_spills() {
    use crate::graph::Effect::{Next, Return};
    let lay = |base: usize, under: bool| {
        let (low, words) = lowered_with_stops(&reversing_loop(base), true);
        let opt = Options { places: 32, mends: true, under, beam: 1, ..Options::default() };
        let builder = Builder::new(&low, &opt);
        let edge = low.ops.iter().position(|op| matches!(op, LOp::Effect(Next(_), ..))).unwrap();
        assert!(matches!(low.ops[builder.open[&edge].end], LOp::Effect(Return, ..)));
        emit_structured(&low, &words.places, &opt, 0).unwrap()
    };

    // Four words suffice on entry. The back edge needs more, and used
    // to write the fifth directly over the table at byte 128.
    let trial = lay(128, true);
    let [Raise { buffer: 0, base, .. }] = trial.under[..] else { panic!("{:?}", trial.under) };
    assert!(base > 128);
    let built = lay(base, false);
    assert!(built.under.is_empty());
    let (out, trace) = evmrun::World::new(&built.linked()).profile(&[]);
    assert_eq!(out.output, U256::from(99).to_be_bytes::<32>());
    let edge = trace.steps.windows(2).position(|w| w[1].0 < w[0].0).unwrap();
    let body = trace.steps[edge + 1].0;
    assert!(trace.steps[..edge].iter().any(|s| s.0 >= body && s.1 == 0x52));
}

#[test]
fn unavailable_heat_unlocks_workers_without_changing_the_layout() {
    use crate::words::{AtOnce, Shared};
    use std::{env, fs, process::Command};
    // Isolate process-wide permits and environment from concurrent tests.
    const OUTPUT: &str = "TARN_TEST_HEAT_OUTPUT";
    let Some(output) = env::var_os(OUTPUT) else {
        let dir = tempfile::tempdir().unwrap();
        let mut expected = None;
        for jobs in ["default", "1", "2", "4"] {
            let path = dir.path().join(jobs);
            let mut cmd = Command::new(env::current_exe().unwrap());
            cmd.arg("unavailable_heat_unlocks_workers_without_changing_the_layout")
                .env(OUTPUT, &path).env("RAYON_NUM_THREADS", "1").env_remove("TARN_SLOTS").env_remove("TARN_JOBS");
            if jobs != "default" { cmd.env("TARN_JOBS", jobs); }
            assert!(cmd.status().unwrap().success(), "{jobs}");
            let bytes = fs::read(path).unwrap();
            assert!(expected.get_or_insert_with(|| bytes.clone()) == &bytes, "{jobs}");
        }
        return;
    };
    let workers = Analysis::workers();
    assert_eq!(workers, env::var("TARN_JOBS").map_or_else(|_| crate::codegen::slots::default_workers(), |s| s.parse().unwrap()));
    let graph = reversing_loop(128);
    let (low, words) = lowered_with_stops(&graph, true);
    let source = crate::graph::parse(&graph);
    let copy = Shared::with_stops(&source.graph, &source.outputs, &source.bodies, &source.requires, true, AtOnce::Nowhere, true).unwrap();
    let profile = HeatProfile::default();
    let analysis = Analysis::new(low).with_profile(&profile, &source.graph, &copy);
    let probe = Options { places: 32, mends: true, under: true, beam: 1, ..Options::default() };
    assert!(!profile.ready());
    let first = analysis.emit(&words.places, &probe, 0).unwrap();
    assert!(!first.under.is_empty() && !first.heat.heads.is_empty());
    assert!(profile.ready());
    assert_eq!(analysis.uniform_jobs(workers), workers);
    let trials = [probe, Options { pressure: true, ..probe }, Options { remat: true, ..probe }, Options { bare: true, ..probe }];
    // Hold the first task on every lane until all of them have entered.
    // A serial scheduler fails on the deadline instead of hanging the test.
    use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
    use std::time::{Duration, Instant};
    let entered = AtomicUsize::new(0);
    let deadline = Instant::now() + Duration::from_secs(5);
    analysis.ordered_trials(&trials, workers, |_| {
        entered.fetch_add(1, SeqCst);
        while entered.load(SeqCst) < workers.min(trials.len()) {
            assert!(Instant::now() < deadline, "only {} lanes entered", entered.load(SeqCst));
            std::thread::sleep(Duration::from_millis(1));
        }
    });
    let results = analysis.uniform(&words.places, &trials, 0).into_iter().map(|layout| {
        let built = layout.unwrap();
        (built.linked(), built.plan.join("\n"), built.model(), built.under, built.notes)
    }).collect::<Vec<_>>();
    fs::write(output, format!("{results:?}")).unwrap();
}

#[test]
fn fixed_tables_reserve_their_words_until_a_scalar_return() {
    let (low, _) = lowered_with_stops("W 0\nU 20\neffect Open(32) -\neffect Put 2 1 0\neffect Peek 3 1\neffect Return 4 4\nO 5\n", true);
    let mut builder = Builder::new(&low, &Options::default());
    builder.keep_from(32);
    let free = builder.asides(std::iter::empty());
    let mut seen = 0;
    for (id, op) in low.ops.iter().enumerate() {
        if matches!(op, LOp::Effect(crate::graph::Effect::Put | crate::graph::Effect::Peek, ..)) {
            assert_eq!(&*free[&id], &[0]);
            assert_eq!(builder.open[&id].places, 0);
            seen += 1;
        }
    }
    assert_eq!(seen, 2);
}

#[test]
fn ordered_peek_survives_an_immediately_preceding_put() {
    // Returning the value via DUP would compute the same result, but the
    // ordered buffer checker must consume the read after the write.
    let (_, _, built) = laid("U 2b5\nU 3a60\neffect Open(14944) -\neffect Put 2 1 0\neffect Peek 3 1\neffect Return 4 4\nO 5\n");
    let code = built.linked();
    assert!(code.windows(5).any(|w| w == [0x52, 0x61, 0x3a, 0x60, 0x51]), "{code:x?}");
}

#[test]
fn ordered_scalar_choice_reuses_a_sequenced_read() {
    let (low, _, built) = laid("W 0\nW 32\nU 20\nU 7\neffect Open(32) -\neffect Put 4 2 1\neffect Peek 5 2\nT 0 3 6\neffect Return 6 7\nO 8\n");
    assert!(!low.ops.iter().any(|op| matches!(op, LOp::Ite(..))));
    let world = evmrun::World::new(&built.linked());
    for (test, expected) in [(0, 99), (1, 7), (37, 7)] {
        let input = [test, 99].map(|n| U256::from(n).to_be_bytes::<32>()).concat();
        let (out, _) = world.profile(&input);
        assert_eq!(out.output, U256::from(expected).to_be_bytes::<32>());
    }
}

#[test]
fn ordered_guard_cannot_cross_a_write() {
    let (_, _, built) = laid("W 0\nU 1\neffect SStore - 1 0\neffect Check 2 0\neffect SStore 3 0 1\neffect Finish 4 0\nO 5\n");
    let world = evmrun::World::new(&built.linked());
    for (input, expected) in [([0; 32], vec![0x55, 0x57, 0xfd]), ([1; 32], vec![0x55, 0x57, 0x55])] {
        let (_, trace) = world.profile(&input);
        let actual: Vec<_> = trace.steps.iter().map(|s| s.1)
            .filter(|op| matches!(op, 0x55 | 0x57 | 0xfd)).collect();
        assert_eq!(actual, expected);
    }
}

/// `x + 7` and then `y + 7` stored, where a carry is Panic(0x11).
const CARRIES: &str = "W 0\nW 32\nU 7\nwadd 0 2\nS 3 0\nZ 4\neffect Panic - 5\n\
    effect SStore 6 2 3\nwadd 1 2\nS 8 1\nZ 9\neffect Panic 7 10\neffect SStore 11 0 8\n";

#[test]
fn checks_that_fail_alike_jump_to_one_stub() {
    // Arrange
    let (_, _, built) = laid(&format!("{CARRIES}effect Return 12 0\nO 13\n"));
    let code = built.linked();
    let max = U256::MAX;
    let mut panic = vec![0; 36];
    panic[..4].copy_from_slice(&[0x4e, 0x48, 0x7b, 0x71]);
    panic[35] = 0x11;

    // The Panic is in the code once, and no test is negated.
    assert_eq!(code.windows(5).filter(|w| *w == [0x63, 0x4e, 0x48, 0x7b, 0x71]).count(), 1);
    assert!(!code.contains(&0x15));
    for (x, y, holds) in [(U256::from(1), U256::from(2), true), (max, U256::ZERO, false), (U256::ZERO, max, false)] {
        // Act
        let input = [x, y].map(|w| w.to_be_bytes::<32>()).concat();
        let mut world = evmrun::World::new(&code);
        let (out, trace) = world.transact(Default::default(), U256::ZERO, &input);

        // Assert
        assert_eq!(out.is_success(), holds);
        assert_eq!(out.output().unwrap().as_ref(), if holds { &input[..32] } else { &panic[..] });
        assert_eq!(world.storage(evmrun::TARGET).len(), if holds { 2 } else { 0 });
        // Only the path that fails pays for a JUMPDEST.
        assert_eq!(trace.ops.get("JUMPDEST").map_or(0, |n| n.1), !holds as u64);
    }
}

#[test]
fn a_test_that_something_else_reads_keeps_its_iszero() {
    // Arrange: the negated carry is returned as well.
    let (_, _, built) = laid(&format!("{CARRIES}effect Return 12 5\nO 13\n"));

    // Act
    let input = [U256::from(1), U256::MAX].map(|w| w.to_be_bytes::<32>()).concat();
    let (out, _) = evmrun::World::new(&built.linked()).transact(Default::default(), U256::ZERO, &input);
    let ok = [U256::from(1), U256::from(2)].map(|w| w.to_be_bytes::<32>()).concat();
    let (done, _) = evmrun::World::new(&built.linked()).transact(Default::default(), U256::ZERO, &ok);

    // Assert
    assert_eq!(built.linked().iter().filter(|&&op| op == 0x15).count(), 1);
    assert!(!out.is_success());
    assert_eq!(done.output().unwrap().as_ref(), U256::from(1).to_be_bytes::<32>());
}

#[test]
fn arms_that_revert_alike_are_one_whatever_lies_under_them() {
    // Arrange: `error(5)` where the first word is 5 or more, or the second.
    // More words wait on the stack at the first test than at the second.
    let (_, _, built) = laid("W 0\nW 32\nU 5\nS 0 2\nZ 3\nZ 4\nS 1 2\nZ 6\nZ 7\nU 0a0b0c0d\n\
        effect Revert - 9 2\neffect Return - 0 1\neffect Select - 8 11 10\neffect Select - 5 12 10\nO 13\n");
    let code = built.linked();

    // Assert: the selector is pushed once.
    assert_eq!(code.windows(5).filter(|w| *w == [0x63, 0x0a, 0x0b, 0x0c, 0x0d]).count(), 1);
    for (x, y) in [(4u64, 4u64), (5, 4), (4, 5), (9, 9)] {
        // Act
        let input = [x, y].map(|w| U256::from(w).to_be_bytes::<32>()).concat();
        let (out, _) = evmrun::World::new(&code).transact(Default::default(), U256::ZERO, &input);

        // Assert
        let data = [&[0x0a, 0x0b, 0x0c, 0x0d][..], &U256::from(5).to_be_bytes::<32>()].concat();
        assert_eq!(out.is_success(), x < 5 && y < 5);
        assert_eq!(out.output().unwrap().as_ref(), if out.is_success() { &input[..] } else { &data[..] });
    }
}

#[test]
fn indexed_table_without_a_byte_consumer_reserves_its_memory() {
    let (low, _) = lowered_with_stops("U 10\nU 40\neffect Open(64) -\neffect ZeroWords 2 0 1\neffect Peek 3 1\neffect Return 4 4\nO 5\n", true);
    let mut b = Builder::new(&low, &Options::default());
    b.keep_from(32);
    let at = low.ops.iter().position(|op| matches!(op, LOp::Effect(crate::graph::Effect::Peek, ..))).unwrap();
    let table = &b.open[&at];
    assert_eq!((table.base, table.places), (64, 1));
    assert!(table.first < at && at < table.end);
}

#[test]
fn zero_fill_is_only_available_in_unmarked_runtime_code() {
    let (low, words) = lowered_with_stops("W 0\nU 40\neffect ZeroWords - 0 1\neffect Return 2 2\nO 3\n", true);
    let (creation, places) = lowered_with_stops("W 0\nU 40\neffect ZeroWords - 0 1\neffect Deploy 2 2\nO 3\n", true);
    assert!(emit_structured(&low, &words.places, &Options::default(), 0).is_err());
    for (offset, push) in [(0xffff, "61ffff"), (0xffffff, "62ffffff")] {
        let opt = Options { zero_offset: Some(offset), ..Options::default() };
        let code = emit_structured(&low, &words.places, &opt, 0).unwrap().linked();
        let fill = evmrun::from_hex(&format!("8160051b90{push}9039"));
        assert!(code.windows(fill.len()).any(|b| b == fill));
        for count in [0, 1, 31, 1024] {
            let input = U256::from(count).to_be_bytes::<32>();
            let out = evmrun::World::new(&code).call(&input);
            assert_eq!(out.output, input);
        }
        assert!(emit_structured(&creation, &places.places, &opt, 0).is_err());
        assert!(emit_structured(&low, &words.places, &Options { marked: true, ..opt }, 0).is_err());
    }
}

#[test]
fn a_constructor_reads_its_arguments_and_returns_the_image() {
    // Arrange: 35 bytes of image, so that neither suffix is aligned.
    let (low, words) = lowered_with_stops("effect CodeArg(1) -\neffect CodeArg(0) 0\n\
        effect SStore 1 1 0\neffect Deploy 2 0 1\nO 3\n", true);
    let image: Vec<u8> = (1..=35).collect();
    let options = Options { image: image.len(), ..Options::default() };
    let built = emit_structured(&low, &words.places, &options, 0).unwrap();
    let [a, b] = [U256::from(7), U256::MAX - U256::from(5)].map(|w| w.to_be_bytes::<32>());
    let code = [&built.linked()[..], &image, &a, &b, &[0xff; 3]].concat();

    // Act
    let mut world = evmrun::World::new(&code);
    let (out, _) = world.transact(Default::default(), U256::ZERO, &[]);

    // Assert
    assert_eq!(out.output().unwrap().as_ref(), [&image[..], &b, &a].concat());
    assert_eq!(world.storage(evmrun::TARGET), [(U256::from(7), U256::from_be_bytes(b))].into());
}

#[test]
fn an_arm_without_words_ends_in_stop() {
    // Arrange: one arm stores a word and returns nothing, the other returns it.
    let (_, _, built) = laid("W 0\nW 32\neffect SStore - 1 0\neffect Return 2\neffect Return - 1\neffect Select - 0 3 4\nO 5\n");
    let code = built.linked();

    for (flag, word, last) in [(1u64, 9u64, 0x00), (0, 9, 0xf3)] {
        // Act
        let input = [flag, word].map(|w| U256::from(w).to_be_bytes::<32>()).concat();
        let (_, trace) = evmrun::World::new(&code).profile(&input);
        let (out, _) = evmrun::World::new(&code).transact(Default::default(), U256::ZERO, &input);

        // Assert
        assert_eq!(trace.steps.last().unwrap().1, last);
        assert_eq!(out.output().unwrap().len(), if flag == 1 { 0 } else { 32 });
    }
}

#[test]
fn sides_that_meet_share_what_follows() {
    // Arrange: one side stores y and leaves (y, z), the other leaves (z, y).
    // Then both words are stored and returned.
    let (_, _, built) = laid("W 0\nW 32\nW 64\nU 1\neffect SStore - 3 1\neffect Pass 4 1 2\neffect Pass - 2 1\n\
        effect Join - 0 5 6\neffect Joined 7\neffect Joined 8\nU 0\neffect SStore 9 10 8\nU 2\neffect SStore 11 12 9\n\
        effect Return 13 8 9\nO 14\n");
    let code = built.linked();
    let mut last = Vec::new();

    for (flag, stored) in [(1u64, vec![(0u64, 8u64), (1, 8), (2, 9)]), (0, vec![(0, 9), (2, 8)])] {
        // Act
        let input = [flag, 8, 9].map(|w| U256::from(w).to_be_bytes::<32>()).concat();
        let (_, trace) = evmrun::World::new(&code).profile(&input);
        let mut world = evmrun::World::new(&code);
        let (out, _) = world.transact(Default::default(), U256::ZERO, &input);

        // Assert
        let answer = [stored[0].1, stored[stored.len() - 1].1].map(|w| U256::from(w).to_be_bytes::<32>()).concat();
        assert_eq!(out.output().unwrap().as_ref(), answer);
        assert_eq!(world.storage(evmrun::TARGET), stored.iter().map(|&(k, v)| (U256::from(k), U256::from(v))).collect());
        last.push(trace.steps.iter().rfind(|s| s.1 == 0x55).unwrap().0);
    }
    assert_eq!(last[0], last[1], "the rest is there once");
}

#[test]
fn a_method_has_a_schedule_of_its_own() {
    // Arrange: a dispatch on the first word to two methods and what is left,
    // which has no test of its own.
    // Each stores something else and returns it.
    let (low, words) = lowered_with_stops("W 0\nW 32\nwmul 1 1\nwadd 2 0\neffect SStore - 1 3\neffect Return 4 3\n\
        wadd 1 1\nwmul 6 1\neffect SStore - 0 7\neffect Return 8 7\neffect Return - 1\nU 2\nS 0 11\nU 1\nS 0 13\n\
        effect Select - 12 9 10\neffect Select - 14 5 15\nO 16\n", true);
    let lay = |arm_forms| {
        let options = Options { pressure: true, arm_forms, ..Options::default() };
        emit_structured(&low, &words.places, &options, 0).unwrap()
    };
    let given = lay([0; ARMS]);
    let mut second = [0; ARMS];
    second[1] = 1;

    // Act
    let mixed = lay(second);

    // Assert: the other arm is as it was.
    assert_eq!((given.methods.len(), mixed.methods.len()), (3, 3));
    assert_eq!((given.methods[0].size, &given.methods[0].returns), (mixed.methods[0].size, &mixed.methods[0].returns));
    for built in [&given, &mixed] {
        for (kind, x, value) in [(0u64, 5u64, 25u64), (1, 5, 50), (3, 5, 5)] {
            let input = [kind, x].map(|w| U256::from(w).to_be_bytes::<32>()).concat();
            let (out, _) = evmrun::World::new(&built.linked()).transact(Default::default(), U256::ZERO, &input);
            assert_eq!(out.output().unwrap().as_ref(), U256::from(value).to_be_bytes::<32>());
        }
    }
}

fn dispatch_with_dead_selector(methods: usize) -> (Lowered, crate::words::Words) {
    let mut text = vec!["W 0".to_string(), "W 32".into(), "wadd 0 0".into(), "effect Return - 1".into()];
    let mut line = |new: String| { text.push(new); text.len() - 1 };
    let mut rest = 3;
    for k in (1..=methods).rev() {
        let number = line(format!("U {k}"));
        let value = line(format!("wadd 1 {number}"));
        let store = line(format!("effect SStore - {number} {value}"));
        let end = line(format!("effect Return {store} {value}"));
        let asked = line(format!("S 2 {number}"));
        rest = line(format!("effect Select - {asked} {end} {rest}"));
    }
    line(format!("O {rest}"));
    lowered_with_stops(&(text.join("\n") + "\n"), true)
}

#[test]
fn a_method_past_the_thirty_second_has_a_schedule_of_its_own() {
    // Arrange: 40 methods that each store and return a word of their own,
    // asked for one after another, and a return after the last. None reads
    // the number it was asked by, which a form with `DROPS` pops first.
    let (low, words) = dispatch_with_dead_selector(40);
    let lay = |arm_forms| {
        let options = Options { pressure: true, arm_forms, ..Options::default() };
        emit_structured(&low, &words.places, &options, 0).unwrap()
    };
    let given = lay([0; ARMS]);

    assert_eq!(given.methods.len(), 41);
    for k in [0, 31, 32, 38] {
        // Act
        let mut forms = [0; ARMS];
        forms[k] = DROPS;
        let mixed = lay(forms);

        // Assert: that arm alone is another.
        let differ = given.methods.iter().zip(&mixed.methods).enumerate().filter(|(_, (a, b))| a.returns != b.returns || a.size != b.size);
        assert_eq!(differ.map(|(k, _)| k).collect::<Vec<_>>(), [k]);
    }
}

/// The blocks of a frame: a jump to each of two, the first of which ends in
/// `first` bytes of JUMPDEST, and a third that both jump to.
fn blocks(first: usize) -> Structured {
    let (_, _, built) = laid("W 0\nW 32\neffect SStore - 1 0\neffect Return 2\nO 3\n");
    let mut code = vec![0x5f, 0x35, 0x61, 0, 0, 0x57, 0x60, 1, 0x61, 0, 0, 0x56];
    let mut jumps = vec![(3, 0), (9, 0)];
    let taken = code.len();
    code.extend(std::iter::repeat_n(0x5b, first));
    code.extend([0x60, 2, 0x61, 0, 0, 0x56]);
    jumps.push((code.len() - 3, 0));
    let shared = code.len();
    code.extend([0x5b, 0x5f, 0x52, 0x60, 32, 0x5f, 0xf3]);
    for (jump, to) in jumps.iter_mut().zip([taken, shared, shared]) { jump.1 = to; }
    for &(at, to) in &jumps { code[at..at + 2].copy_from_slice(&(to as u16).to_be_bytes()); }
    let marks = vec![(5, Mark::Side(0, 0))];
    Structured { code, marks, jumps: jumps.iter().map(|jump| jump.0).collect(), relocs: vec![], loops_at: vec![], refs: vec![], ..built }
}

#[test]
fn blocks_that_many_jumps_lead_to_go_first_and_paths_keep_their_gas() {
    for first in [1, 200, 246, 247, 248, 300] {
        // Arrange
        let old = blocks(first);
        let mut new = blocks(first);

        // Act
        narrow(&mut new, &mut []);

        // Assert: the shared block now stands right after the first jumps.
        // Three jumps had two bytes and have one.
        assert_eq!(new.code.len(), old.code.len() - 3, "{first}");
        assert!(new.jumps.is_empty());
        assert_eq!(new.code[new.marks[0].0], 0x57);
        for flag in [0u64, 1] {
            let ran = |built: &Structured| {
                let (out, trace) = evmrun::World::new(&built.linked()).profile(&U256::from(flag).to_be_bytes::<32>());
                (out.gas, out.output, trace.steps.len())
            };
            assert_eq!(ran(&new), ran(&old), "{first} {flag}");
        }
    }
}

#[test]
fn a_place_at_the_end_of_the_code_stays_at_its_end() {
    // Arrange: the last block moves ahead, and what is noted of the end of
    // the code does not go with it.
    let mut built = blocks(200);
    let end = built.code.len();
    built.marks.push((end, Mark::Side(0, 0)));
    built.refs.push((end, 0));
    built.loops_at.push((end, 0));

    // Act
    narrow(&mut built, &mut []);

    // Assert
    let end = built.code.len();
    assert_eq!(built.code[built.marks[0].0], 0x57);
    assert_eq!((built.marks[1].0, built.refs[0].0, built.loops_at[0].0), (end, end, end));
}

#[test]
fn a_jump_past_the_first_256_bytes_keeps_its_two() {
    // Arrange: the first block alone passes them, and it stays where it is.
    let (old, mut new) = (blocks(1), blocks(1));
    let ahead = 256;
    new.code.splice(0..0, std::iter::repeat_n(0x5b, ahead));
    for at in &mut new.jumps {
        *at += ahead;
        let to = u16::from_be_bytes([new.code[*at], new.code[*at + 1]]) + ahead as u16;
        new.code[*at..*at + 2].copy_from_slice(&to.to_be_bytes());
    }
    new.marks[0].0 += ahead;

    // Act
    narrow(&mut new, &mut []);

    // Assert
    assert_eq!((new.code.len(), new.jumps.len()), (old.code.len() + ahead, 3));
}

#[test]
fn a_sum_takes_its_operands_in_either_order_only_where_asked() {
    // Arrange: a word of the store and one of the call, read in this order.
    let (low, words) = lowered_with_stops("U 7\neffect SLoad - 0\nW 0\nwadd 1 2\nU 0\nwsub 3 4\neffect SStore 1 0 5\neffect Return 6 5\nO 7\n", true);
    let lay = |either, trim| emit_structured(&low, &words.places, &Options { either, trim, ..Options::default() }, 0).unwrap();
    let given = lay(false, false);
    assert!(given.code.windows(2).any(|pair| pair == [0x90, 0x01]));

    for built in [lay(true, false), lay(false, true)] {
        // Act
        let run = |built: &Structured| evmrun::World::new(&built.linked()).profile(&U256::from(9).to_be_bytes::<32>()).0;

        // Assert: the same word without the SWAP1.
        assert_eq!((run(&built).output, run(&built).gas + 3), (run(&given).output, run(&given).gas));
        assert_eq!((built.gas + 3, built.code.len() + 1), (given.gas, given.code.len()));
    }
}

#[test]
fn a_receive_is_no_method_of_the_dispatch() {
    // Arrange: the dispatch of two methods, alone and where there is calldata.
    let two = "W 0\nW 32\nwmul 1 1\nwadd 2 0\neffect SStore - 1 3\neffect Return 4 3\n\
        wadd 1 1\nwmul 6 1\neffect SStore - 0 7\neffect Return 8 7\neffect Return - 1\nU 2\nS 0 11\nU 1\nS 0 13\n\
        effect Select - 12 9 10\neffect Select - 14 5 15\n";
    let lay = |source: String| {
        let (low, words) = lowered_with_stops(&source, true);
        emit_structured(&low, &words.places, &Options { pressure: true, ..Options::default() }, 0).unwrap()
    };

    // Act
    let alone = lay(format!("{two}O 16\n"));
    let received = lay(format!("{two}size\neffect Return - 0\neffect Select - 17 16 18\nO 19\n"));

    // Assert: the same methods, and one way more.
    assert_eq!(received.methods.len(), alone.methods.len());
    assert!(alone.methods.len() >= 2);
    assert_eq!(received.whole.returns.len(), alone.whole.returns.len() + 1);
}

#[test]
fn a_mix_of_schedules_makes_no_way_dearer() {
    // Arrange
    let by = |runs| Objective::gas(&Options { runs, ..Options::default() });
    let with = |returns: &[u32], turns: &[u32]| {
        let (_, _, built) = laid("W 0\nW 32\neffect SStore - 1 0\neffect Return 2\neffect Return - 1\neffect Select - 0 3 4\nO 5\n");
        let whole = Method { size: 0, returns: returns.to_vec(), reverts: vec![1], turns: turns.to_vec(), ..Method::default() };
        Structured { methods: vec![whole.clone()], whole, ..built }
    };

    // Assert: a way that returns is cheaper and none dearer, however much
    // the others gain. One that reverts may cost a little more.
    let base = with(&[100, 100, 100], &[50]);
    assert!(with(&[99, 100, 100], &[50]).improves_ways(&base, &base.whole, &by(200)));
    assert!(!with(&[10, 100, 101], &[50]).improves_ways(&base, &base.whole, &by(200)));
    assert!(with(&[80, 116, 100], &[50]).improves_ways(&base, &base.whole, &by(200)));
    assert!(!with(&[80, 117, 100], &[50]).improves_ways(&base, &base.whole, &by(200)));
    assert!(!with(&[100, 90, 100], &[50]).improves_ways(&base, &base.whole, &by(200)));
    assert!(!with(&[100, 100, 100], &[50]).improves_ways(&base, &base.whole, &by(200)));
    // The same gas in fewer bytes is a gain. However dear a byte is, none
    // is bought with the gas of a way that returns.
    let mut shorter = with(&[100, 100, 100], &[50]);
    shorter.code.pop();
    assert!(shorter.improves_ways(&base, &base.whole, &by(200)));
    shorter.whole.returns[2] += 1;
    assert!(!shorter.improves_ways(&base, &base.whole, &by(1).at(1_000_000)));
    // What is saved ahead of a loop does not pay for its turns.
    assert!(!with(&[90, 90, 90], &[51]).improves_ways(&base, &base.whole, &by(200)));
    // Other ways, a deeper stack, and code that is not worth it.
    assert!(!with(&[90, 90], &[50]).improves_ways(&base, &base.whole, &by(200)));
    let mut deeper = with(&[90, 90, 90], &[50]);
    deeper.top += 1;
    assert!(!deeper.improves_ways(&base, &base.whole, &by(200)));
    let mut longer = with(&[99, 100, 100], &[50]);
    longer.code.push(0);
    assert!(!longer.improves_ways(&base, &base.whole, &by(200)) && longer.improves_ways(&base, &base.whole, &by(1000)));
}

#[test]
fn a_word_with_a_place_after_an_answer_is_not_held_through_it() {
    // Arrange: both sides read x * x, one of them after an answer. The witness
    // has the product before that answer, and in `late` after it.
    let (low, words) = lowered_with_stops("W 0\nW 32\nU 1\neffect SLoad - 2\nwmul 1 1\neffect Return 3 4 3\neffect Return - 4\neffect Select - 0 5 6\nO 7\n", true);
    let find = |wanted: fn(&LOp) -> bool| low.ops.iter().position(wanted).unwrap();
    let product = find(|op| matches!(op, LOp::WMul(..)));
    let answer = find(|op| matches!(op, LOp::Effect(crate::graph::Effect::SLoad, ..)));
    let lay = |places: &crate::words::Places| emit_structured(&low, places, &Options::default(), 0);
    let mut late = words.places.clone();
    late.node.swap(product, answer);

    // Act
    let (built, refused) = (lay(&words.places), lay(&late));

    // Assert
    assert!(words.places.node[product] < words.places.node[answer]);
    let input = [1u64, 9].map(|w| U256::from(w).to_be_bytes::<32>()).concat();
    let ran = evmrun::World::new(&built.unwrap().linked()).call(&input);
    assert_eq!(ran.output, [U256::from(81), U256::ZERO].map(|w| w.to_be_bytes::<32>()).concat());
    assert!(refused.err().unwrap().to_string().contains("lies on the stack while effect"));
}

#[test]
fn for_size_a_few_gas_buy_bytes_once() {
    // Arrange
    let with = |returns: &[u32], turns: &[u32], bytes: usize| {
        let (_, _, mut built) = laid("W 0\nW 32\neffect SStore - 1 0\neffect Return 2\neffect Return - 1\neffect Select - 0 3 4\nO 5\n");
        built.code.extend(std::iter::repeat_n(0, bytes));
        let whole = Method { size: 0, returns: returns.to_vec(), reverts: vec![1], turns: turns.to_vec(), ..Method::default() };
        Structured { methods: vec![whole.clone()], whole, ..built }
    };
    let first = with(&[100, 100, 100], &[50], 9);
    let old = with(&[120, 100, 100], &[50], 5);
    let shrinks = |new: Structured| new.improves_ways(&old, &first.whole, &Objective::size(&Options::default()));

    // Assert: fewer bytes for 35 gas over the first layout, not over the last.
    assert!(shrinks(with(&[135, 500, 135], &[85], 4)));
    assert!(!shrinks(with(&[136, 100, 100], &[50], 4)));
    assert!(!shrinks(with(&[100, 100, 100], &[86], 4)));
    // As many bytes for less gas, and never more bytes.
    assert!(shrinks(with(&[119, 100, 100], &[50], 5)));
    assert!(!shrinks(with(&[120, 100, 100], &[50], 5)));
    assert!(!shrinks(with(&[10, 10, 10], &[10], 6)));
}

#[test]
fn an_ordered_exit_needs_no_pops_for_dead_words() {
    // Arrange: one of the ways out reads none of the words that are there.
    let (low, words) = lowered_with_stops("W 0\nW 32\nwadd 0 1\nwmul 2 0\neffect SStore - 1 3\neffect Return 4 3\nU 7\neffect Return - 6\neffect Select - 2 5 7\nO 8\n", true);
    let lay = |small| emit_structured(&low, &words.places, &Options { small, places: 16, ..Options::default() }, 0).unwrap();

    // Act
    let (gas, size) = (lay(false), lay(true));

    // Assert
    let pops = |built: &Structured| built.code.iter().filter(|&&b| b == 0x50).count();
    assert_eq!((pops(&gas), pops(&size)), (0, 0));
    for (x, y) in [(0u64, 0u64), (3, 4), (0, 9)] {
        let input = [U256::from(x).to_be_bytes::<32>(), U256::from(y).to_be_bytes::<32>()].concat();
        let ran = |built: &Structured| evmrun::World::new(&built.linked()).call(&input).output;
        let expected = U256::from(if x + y == 0 { 7 } else { (x + y) * x }).to_be_bytes::<32>();
        assert_eq!(ran(&gas), expected, "{x} {y}");
        assert_eq!(ran(&size), expected, "{x} {y}");
    }
}

#[test]
fn a_search_spends_the_allowance_of_a_revert_once() {
    // Arrange: each layout is cheaper than the last on the way that returns.
    let with = |returns: u32, reverts: u32| {
        let (_, _, built) = laid("W 0\nW 32\neffect SStore - 1 0\neffect Return 2\neffect Return - 1\neffect Select - 0 3 4\nO 5\n");
        let whole = Method { size: 0, returns: vec![returns, reverts], reverts: vec![1], turns: vec![], ..Method::default() };
        Structured { methods: vec![whole.clone()], whole, ..built }
    };
    let opt = Objective::gas(&Options { runs: 200, ..Options::default() });
    let (first, kept) = (with(100, 100), with(99, 110));
    let improves = |new: &Structured| new.improves_ways(&kept, &first.whole, &opt);

    // Act and assert: 16 more than at first is the most, in however many steps.
    assert!(kept.improves_ways(&first, &first.whole, &opt));
    assert!(improves(&with(98, 116)));
    assert!(with(98, 117).improves_ways(&kept, &kept.whole, &opt));
    assert!(!improves(&with(98, 117)));
    assert!(!improves(&with(10, 126)));
    // What an earlier layout saved is not there to be spent later either.
    let saved = with(99, 80);
    assert!(!with(98, 97).improves_ways(&saved, &first.whole, &opt));
}

#[test]
fn a_break_and_an_exhausted_turn_share_one_exit() {
    // Arrange: a sum with an early exit after the supplied number of
    // terms. Only the build with enough calls pays for the second test.
    let (low, mut words) = lowered_with_stops("W 0\nU 0\neffect Carry - 1\neffect Carry 2 1\neffect Head 3 2 3\n\
        U 10\nS 2 5\nU 1\nwadd 2 7\nwadd 3 0\neffect Carry 4 8\neffect Carry 10 9\neffect Next 11 10 11\n\
        effect Quit 4 3\nS 2 0\neffect Select 4 14 12 13\neffect Return 4 3\neffect Select 4 6 15 16\nO 17\n", true);
    let build = |runs, small| emit_structured(&low, &words.places, &Options {
        runs, small, byte_gas: crate::codegen::GLAMSTERDAM_BYTE, ..Options::default()
    }, 0).unwrap();

    // Act
    let cold = build(1, false);
    let hot = build(1000, false);
    let before = cold.linked();
    let after = hot.linked();

    // Assert: a break jumps to the exit. Exhaustion falls straight
    // into it. The two conditional tests keep their polarity.
    assert_eq!(build(1000, true).linked(), build(1, true).linked());
    assert!(!cold.foot_tests && hot.foot_tests);
    let original = words.graph.lines().count();
    words.omit_foot_tests();
    assert_eq!(words.graph.lines().count() + 1, original);
    assert!(after.len() > before.len());
    for count in [0u64, 1, 7, 16, 17] {
        let input = U256::from(count).to_be_bytes::<32>();
        let (old, a) = evmrun::World::new(&before).profile(&input);
        let (new, b) = evmrun::World::new(&after).profile(&input);
        assert_eq!(new.error, None);
        assert_eq!(new.output, old.output);
        let turns = count.min(16);
        assert_eq!(old.gas - new.gas, 12 * turns);
        assert_eq!(a.ops["JUMP"].1, turns + u64::from(count < 16));
        assert_eq!(b.ops.get("JUMP").map_or(0, |x| x.1), u64::from(count < 16));
        assert_eq!(a.ops["JUMPI"].1, b.ops["JUMPI"].1);
        assert!(!b.ops.contains_key("ISZERO"));
    }
}

#[test]
fn testing_a_dynamic_bound_at_the_foot_preserves_zero_turns() {
    // Arrange: stop at the lower of two inputs. The first test may
    // fail before the body is reached, even when deployment is cheap.
    let (low, words) = lowered_with_stops("W 0\nU 0\neffect Carry - 1\neffect Carry 2 1\neffect Head 3 2 3\n\
        W 32\nS 2 5\nU 1\nwadd 2 7\nwadd 3 0\neffect Carry 4 8\neffect Carry 10 9\neffect Next 11 10 11\n\
        effect Quit 4 3\nS 2 0\neffect Select 4 14 12 13\neffect Return 4 3\neffect Select 4 6 15 16\nO 17\n", true);
    let build = |price| emit_structured(&low, &words.places, &Options {
        runs: 200, deployment_byte_gas: Some(price), ..Options::default()
    }, 0).unwrap().linked();

    // Act
    let before = build(crate::codegen::GLAMSTERDAM_BYTE);
    let after = build(crate::codegen::OSAKA_BYTE);

    // Assert
    for (stop, bound) in [(9u64, 0u64), (9, 1), (9, 4), (2, 9)] {
        let input = [stop, bound].map(|v| U256::from(v).to_be_bytes::<32>()).concat();
        let (old, _) = evmrun::World::new(&before).profile(&input);
        let (new, _) = evmrun::World::new(&after).profile(&input);
        let n = stop.min(bound);
        assert_eq!(new.error, None);
        assert_eq!(new.output, U256::from(stop * n).to_be_bytes::<32>());
        assert_eq!(old.gas - new.gas, 12 * n - 11 * u64::from(n > 0 && n == bound));
    }
}

#[test]
fn a_turn_carries_its_words_and_keeps_what_was_there() {
    // Arrange: sum i * x * x for i < n, with every sum stored at slot i.
    // The square comes before the loop and every turn reads it.
    let (low, words, built) = laid("W 0\nW 32\nwmul 1 1\nU 0\neffect Carry - 3\neffect Carry 4 3\neffect Head 5 4 5\n\
        S 4 0\nwmul 4 2\nwadd 5 8\neffect SStore 6 4 9\nU 1\nwadd 4 11\neffect Carry 10 12\neffect Carry 13 9\n\
        effect Next 14 13 14\nU ff\neffect SStore 6 16 5\neffect Return 17 5\neffect Select 6 7 15 18\nO 19\n");
    // The index and the sum both start at zero. Name each exactly
    // once in the hint even though the two seed literals are equal.
    let carried = low.ops.iter().find_map(|op| match op {
        LOp::Effect(crate::graph::Effect::Head, first, _) => Some(first.words()),
        _ => None,
    }).unwrap();
    let [hint] = built.head_stacks.as_slice() else { panic!("expected one loop") };
    assert_eq!(hint[0], words.places.node[carried[0] as usize]);
    for v in carried {
        assert_eq!(hint[1..].iter().filter(|&&x| x == words.places.node[v as usize]).count(), 1);
    }
    let code = built.linked();
    let mut spent = Vec::new();

    for n in [0u64, 1, 2, 7] {
        // Act
        let mut world = evmrun::World::new(&code);
        let input = [U256::from(n), U256::from(5)].map(|w| w.to_be_bytes::<32>()).concat();
        let (out, trace) = world.transact(Default::default(), U256::ZERO, &input);

        // Assert
        let sums: Vec<u64> = (0..n).map(|i| (0..=i).map(|k| 25 * k).sum()).collect();
        let total = sums.last().copied().unwrap_or(0);
        assert_eq!(out.output().unwrap().as_ref(), U256::from(total).to_be_bytes::<32>());
        let mut slots: std::collections::BTreeMap<_, _> = sums.iter().enumerate()
            .map(|(i, &s)| (U256::from(i), U256::from(s))).collect();
        slots.insert(U256::from(0xff), U256::from(total));
        slots.retain(|_, v| !v.is_zero());
        assert_eq!(world.storage(evmrun::TARGET), slots);
        // The square is computed once.
        assert_eq!(trace.ops["MUL"].1, n + 1);
        spent.push(out.gas().total_gas_spent());
    }
    // A turn's own cost, whatever comes before the loop. The model has a
    // store as a warm one, and every slot here is new.
    assert_eq!(built.whole.turns.iter().map(|&g| u64::from(g)).collect::<Vec<_>>(), [(spent[3] - spent[2]) / 5 - 22000]);
    assert_eq!(built.whole.returns.len(), 2);
}

#[test]
fn a_long_stack_is_turned_into_the_layout_of_a_join_without_a_search() {
    // Arrange: 12 words in another order, too many for the search, and a dead one.
    let start = [6, 1, 3, 4, 12, 5, 7, 8, 9, 2, 10, 11, 0];
    let target = [4, 2, 3, 1, 5, 7, 8, 0, 6, 10, 11, 9];
    let need: Vec<u32> = (0..13).map(|v| u32::from(v != 12)).collect();

    // Act
    let (stack, cost, code) = turned(&start, &need, &target).unwrap();

    // Assert
    assert_eq!(stack, target);
    assert!(code.iter().all(|&op| op == 0x50 || (0x90..=0x9f).contains(&op)));
    assert_eq!(cost, code.iter().map(|&op| if op == 0x50 { 2 } else { 3 }).sum::<u32>());
    assert!(turned(&start[..11], &need, &target).is_none());
}

#[test]
fn a_crowded_loop_can_reload_calldata_without_a_spill_schedule() {
    let mut text = vec!["W 0".to_string(), "U 0".into(), "U 1".into()];
    let mut line = |new: String| { text.push(new); text.len() - 1 };
    let inputs: Vec<_> = (1..=24).map(|i| line(format!("W {}", i * 32))).collect();
    let index = line("effect Carry - 1".into());
    let sum = line(format!("effect Carry {index} 1"));
    let head = line(format!("effect Head {sum} {index} {sum}"));
    let test = line(format!("S {index} 0"));
    let next = line(format!("wadd {index} 2"));
    let total = inputs.iter().fold(sum, |acc, v| line(format!("wadd {acc} {v}")));
    let given = line(format!("effect Carry {head} {next}"));
    let last = line(format!("effect Carry {given} {total}"));
    let turn = line(format!("effect Next {last} {given} {last}"));
    let result = line(format!("wadd {sum} {}", inputs[0]));
    let done = line(format!("effect Return {head} {result}"));
    let fork = line(format!("effect Select {head} {test} {turn} {done}"));
    line(format!("O {fork}"));

    let (low, words) = lowered_with_stops(&(text.join("\n") + "\n"), true);
    let opt = Options { pressure: true, under: true, ..Default::default() };
    let built = emit_structured(&low, &words.places, &opt, 0).unwrap();
    assert_eq!(built.head_stacks.len(), 1);
    assert!(built.head_stacks[0].len() <= 4);
    for n in [0u64, 1, 3] {
        let input = std::iter::once(n).chain(1..=24).collect::<Vec<_>>();
        let (out, ops) = traced(&built, &input);
        assert_eq!(out.output, U256::from(300 * n + 1).to_be_bytes::<32>());
        assert_eq!(ops["MSTORE"], 1);
    }
}

#[test]
fn parking_counts_the_pending_literal_table_including_its_last_zero() {
    let (low, _, mut old) = laid("W 0\neffect Data(65,66,67,0) - 0\neffect Return 1 1\nO 2\n");
    let limit = old.linked().len();
    assert_eq!(limit, old.code.len() + 4);
    // Rewind to the point before append_data and link_rom.
    old.data.clear();
    old.refs.clear();
    old.exact = false;
    old.relocs[0].kind = RelocKind::RomTable(0);
    let mut trial = old.clone();
    trial.code.push(0);
    old.gas += 100;
    let mut opt = Options { witness_limit: limit, byte_gas: 0, ..Default::default() };
    assert!(trial.inline_size(&opt).unwrap().1);
    assert!(!layout::prefer_parking(&mut trial, &mut old, &opt, &low));
    opt.witness_limit += 1;
    assert!(layout::prefer_parking(&mut trial, &mut old, &opt, &low));
    assert!(trial.data.is_empty() && old.data.is_empty());
}

#[test]
fn cheaper_parking_must_fit_after_linking_and_marking() {
    let (low, _, mut old) = laid("W 0\neffect Return - 0\nO 1\n");
    old.whole.turns.clear();
    old.code = vec![0x5f, 0x5f, 0xf3];
    let mut trial = old.clone();
    old.gas += 100;
    trial.code.push(0);
    let opt = Options { image: 2, byte_gas: 0, ..Options::default() };
    let wins = |trial: &mut Structured, limit, marked| {
        layout::prefer_parking(trial, &mut old.clone(), &Options { witness_limit: limit, marked, ..opt }, &low)
    };
    assert!(wins(&mut trial, 6, false));
    assert!(!wins(&mut trial, 5, false));
    trial.code = vec![0x5f, 0x5f, 0xfd];
    let bytes = 6 + crate::pack::FACET_STUB + opt.image;
    assert!(wins(&mut trial, bytes, true));
    assert!(!wins(&mut trial, bytes - 1, true));
}

#[test]
fn back_edge_feedback_parks_invariants_of_a_shallow_head() {
    // Twelve slots fit at the head. The ordered reads within the turn
    // still force outer calldata words out of DUP's reach.
    let mut lines = vec!["W 0".to_owned(), "U 0".into(), "U 1".into()];
    let mut line = |op: String| { lines.push(op); lines.len() - 1 };
    let index = line("effect Carry - 1".into());
    let sum = line(format!("effect Carry {index} 1"));
    let head = line(format!("effect Head {sum} {index} {sum}"));
    let test = line(format!("S {index} 0"));
    let mut last = head;
    let reads: Vec<_> = (0..12).map(|i| {
        let slot = line(format!("U {:x}", i + 10));
        last = line(format!("effect SLoad {last} {slot}"));
        last
    }).collect();
    let inc = line(format!("wadd {index} 2"));
    let add = line(format!("wadd {sum} 2"));
    let total = reads.iter().rev().fold(add, |s, v| line(format!("wadd {s} {v}")));
    let i = line(format!("effect Carry {last} {inc}"));
    let x = line(format!("effect Carry {i} {total}"));
    let turn = line(format!("effect Next {x} {i} {x}"));
    let result = (1..=9).fold(sum, |s, k| {
        let v = line(format!("W {}", 32 * k));
        line(format!("wadd {s} {v}"))
    });
    let end = line(format!("effect Return {head} {result}"));
    let fork = line(format!("effect Select {head} {test} {turn} {end}"));
    line(format!("O {fork}"));
    let (low, words) = lowered_with_stops(&(lines.join("\n") + "\n"), true);
    let opt = Options { places: 16, shapes: false, ..Options::default() };
    let built = emit_structured(&low, &words.places, &opt, 0).unwrap();
    let mut counts = Vec::new();
    for n in [0, 1, 7] {
        let (out, ops) = traced(&built, &[n, 1, 2, 3, 4, 5, 6, 7, 8, 9]);
        assert_eq!(out.output, U256::from(45 + n).to_be_bytes::<32>());
        counts.push((ops["MSTORE"], ops["MLOAD"]));
    }
    assert!(counts[0].0 > 1 && counts[0].1 > 0, "{counts:?}");
    assert_eq!(counts, vec![counts[0]; 3]);
}

#[test]
fn a_turn_reads_words_that_lay_under_those_of_what_follows() {
    // Arrange: 14 products before a loop. A turn adds the first two, which lie
    // deepest, to a sum, and what follows the loop stores all of them.
    let mut text = vec!["W 0".to_string(), "W 32".into(), "U 0".into()];
    let mut line = |new: String| { text.push(new); text.len() - 1 };
    let made: Vec<usize> = (0..14).map(|k| { let by = line(format!("U {:x}", k + 2)); line(format!("wmul 1 {by}")) }).collect();
    let index = line("effect Carry - 2".into());
    let sum = line(format!("effect Carry {index} 2"));
    let head = line(format!("effect Head {sum} {index} {sum}"));
    let test = line(format!("S {index} 0"));
    let more = made[..2].iter().fold(sum, |sum, v| line(format!("wadd {sum} {v}")));
    let one = line("U 1".into());
    let next = line(format!("wadd {index} {one}"));
    let index = line(format!("effect Carry {head} {next}"));
    let more = line(format!("effect Carry {index} {more}"));
    let turn = line(format!("effect Next {more} {index} {more}"));
    let mut last = head;
    for (k, v) in made.iter().enumerate() {
        let slot = line(format!("U {:x}", k + 1));
        last = line(format!("effect SStore {last} {slot} {v}"));
    }
    let end = line(format!("effect Return {last} {sum}"));
    let all = line(format!("effect Select {head} {test} {turn} {end}"));
    line(format!("O {all}"));

    // Act
    let (_, _, built) = laid(&(text.join("\n") + "\n"));
    let mut world = evmrun::World::new(&built.linked());
    let input = [3u64, 7].map(|w| U256::from(w).to_be_bytes::<32>()).concat();
    let (out, trace) = world.transact(Default::default(), U256::ZERO, &input);

    // Assert: the one store in memory is that of the answer.
    assert_eq!(out.output().unwrap().as_ref(), U256::from(3 * 7 * 5).to_be_bytes::<32>());
    assert_eq!(world.storage(evmrun::TARGET), (0..14u64).map(|k| (U256::from(k + 1), U256::from(7 * (k + 2)))).collect());
    assert_eq!(trace.ops["MSTORE"].1, 1);
    assert!(built.notes.iter().any(|note| note.starts_with("dead words dropped early")), "{:?}", built.notes);
}

#[test]
fn a_turn_that_reads_more_words_than_a_swap_reaches_goes_through_memory_there_alone() {
    // Arrange: 14 products before a loop that carries six words. A turn adds
    // two products, the carried word after it and a word of the call to each.
    let mut text = vec!["W 0".to_string(), "W 32".into(), "W 64".into(), "U 0".into()];
    let mut line = |new: String| { text.push(new); text.len() - 1 };
    let made: Vec<usize> = (0..14).map(|k| { let by = line(format!("U {:x}", k + 2)); line(format!("wmul 1 {by}")) }).collect();
    let index = line("effect Carry - 3".into());
    let mut carried = vec![index];
    for k in 0..6 { carried.push(line(format!("effect Carry {} {}", carried[k], made[k]))); }
    let names = |of: &[usize]| of.iter().map(usize::to_string).collect::<Vec<_>>().join(" ");
    let head = line(format!("effect Head {} {}", carried[6], names(&carried)));
    let test = line(format!("S {index} 0"));
    let one = line("U 1".into());
    let mut given = vec![line(format!("wadd {index} {one}"))];
    for k in 0..6 {
        let with = [made[k], made[k + 8], carried[(k + 1) % 6 + 1], 2];
        given.push(with.iter().fold(carried[k + 1], |sum, v| line(format!("wadd {sum} {v}"))));
    }
    let mut next: Vec<usize> = Vec::new();
    for v in given { next.push(line(format!("effect Carry {} {v}", next.last().unwrap_or(&head)))); }
    let turn = line(format!("effect Next {} {}", next[6], names(&next)));
    let mut last = head;
    for (k, v) in carried[1..].iter().chain(&made).enumerate() {
        let slot = line(format!("U {:x}", k + 1));
        last = line(format!("effect SStore {last} {slot} {v}"));
    }
    let end = line(format!("effect Return {last} {}", carried[1]));
    let all = line(format!("effect Select {head} {test} {turn} {end}"));
    line(format!("O {all}"));
    let (low, words) = lowered_with_stops(&(text.join("\n") + "\n"), true);
    let lay = |places| emit_structured(&low, &words.places, &Options { places, ..Options::default() }, 0).unwrap();

    // Compare local repair with a frame that can park loop invariants.
    let (built, parked) = (lay(0), lay(16));
    let mut world = evmrun::World::new(&built.linked());
    let input = [3u64, 7, 11].map(|w| U256::from(w).to_be_bytes::<32>()).concat();
    let (out, trace) = world.transact(Default::default(), U256::ZERO, &input);

    // Assert
    let p: Vec<u64> = (0..14).map(|k| 7 * (k + 2)).collect();
    let mut x = p[..6].to_vec();
    for _ in 0..3 { x = (0..6).map(|k| x[k] + p[k] + p[k + 8] + x[(k + 1) % 6] + 11).collect(); }
    assert_eq!(out.output().unwrap().as_ref(), U256::from(x[0]).to_be_bytes::<32>());
    assert_eq!(world.storage(evmrun::TARGET), (1..).map(U256::from).zip(x.iter().chain(&p).map(|&v| U256::from(v))).collect());
    assert!(built.notes.iter().any(|note| note.contains("through memory")), "{:?}", built.notes);
    // A word of the call is loaded again where a turn reads it.
    assert!(trace.ops["CALLDATALOAD"].1 > 3 * 6, "{:?}", trace.ops);
    // Both layouts now spill just a subset of the stack. Check the
    // explicit memory layout on the same state, including the exit.
    let mut other = evmrun::World::new(&parked.linked());
    let (result, _) = other.transact(Default::default(), U256::ZERO, &input);
    assert_eq!(result.output(), out.output());
    assert_eq!(other.storage(evmrun::TARGET), world.storage(evmrun::TARGET));
    assert!(built.code.len() < parked.code.len() && built.gas < parked.gas,
        "{} B and {} gas, {} B and {}", built.code.len(), built.gas, parked.code.len(), parked.gas);
}

#[test]
fn no_word_goes_over_a_buffer_before_the_loop_that_writes_it() {
    // Arrange: 18 words of storage and, from byte `base` on, a list that a loop
    // writes: each word of the call plus the third of them. In front of the list
    // go so many words as fit below it. The 18 words are stored after the log.
    let code = |base: usize| {
        let mut text = vec!["W 0".to_string(), "U 0".into(), "U 1".into(), "U 20".into(), format!("U {base:x}")];
        let mut line = |new: String| { text.push(new); text.len() - 1 };
        let mut last = "-".to_string();
        let kept: Vec<usize> = (0..18).map(|k| {
            let slot = line(format!("U {:x}", k + 1));
            let word = line(format!("effect SLoad {last} {slot}"));
            last = word.to_string();
            word
        }).collect();
        let noted = line("U 63".into());
        let store = line(format!("effect SStore {last} {noted} 2"));
        let open = line(format!("effect Open({base}) {store}"));
        let index = line(format!("effect Carry {open} 1"));
        let stop = line(format!("effect Carry {index} 4"));
        let head = line(format!("effect Head {stop} {index} {stop}"));
        let test = line(format!("S {index} 0"));
        let next = line(format!("wadd {index} 2"));
        let (at, over) = (line(format!("wmul 3 {index}")), line(format!("wadd {stop} 3")));
        let place = line(format!("wadd {at} 3"));
        let read = line(format!("read {place}"));
        let word = line(format!("wadd {read} {}", kept[2]));
        let put = line(format!("effect Put {head} {stop} {word}"));
        let given = line(format!("effect Carry {put} {next}"));
        let end = line(format!("effect Carry {given} {over}"));
        let turn = line(format!("effect Next {end} {given} {end}"));
        let lead: String = kept[..base / 32].iter().map(|v| format!(" {v}")).collect();
        let mut last = line(format!("effect LogBytes({base},{},0) {head} {stop}{lead}", base / 32));
        for (k, v) in kept.iter().enumerate() {
            let slot = line(format!("U {:x}", k + 0x20));
            last = line(format!("effect SStore {last} {slot} {v}"));
        }
        let end = line(format!("effect Return {last} {}", kept[0]));
        let all = line(format!("effect Select {head} {test} {turn} {end}"));
        line(format!("O {all}"));
        let (_, _, built) = laid(&(text.join("\n") + "\n"));
        assert!(built.notes.iter().any(|note| note.contains("through memory")), "{:?}", built.notes);
        built.linked()
    };
    let stored = |k: u64| U256::from(1000 + 7 * k);

    for base in [0usize, 0x20, 0xc0] {
        // Act: the places in memory of the code from the store before the
        // buffer to the loop, and the log for lists of several lengths.
        let code = code(base);
        let (mut at, mut store, mut head, mut offset, mut places) = (0, None, None, None, Vec::new());
        while head.is_none() {
            match code[at] {
                0x55 => store = Some(at),
                0x5b if store.is_some() => head = Some(at),
                0x52 if store.is_some() => places.push(offset.unwrap()),
                _ => {}
            }
            let width = usize::from(code[at].saturating_sub(0x5f)) * usize::from(code[at] <= 0x7f);
            offset = (0x5f..=0x7f).contains(&code[at]).then(|| U256::from_be_slice(&code[at + 1..=at + width]).to::<usize>());
            at += 1 + width;
        }

        // Assert
        assert!(places.iter().all(|place| place + 32 <= base), "{places:?} below {base}");
        for count in [0u64, 1, 5] {
            let mut world = evmrun::World::new(&code);
            for k in 0..18 { world.set_storage(evmrun::TARGET, U256::from(k + 1), stored(k)); }
            let input: Vec<u8> = std::iter::once(count).chain((0..count).map(|i| i + 40)).flat_map(|w| U256::from(w).to_be_bytes::<32>()).collect();
            let (out, _) = world.transact(Default::default(), U256::ZERO, &input);
            let list = (0..count).map(|i| U256::from(i + 40) + stored(2));
            let expected: Vec<u8> = (0..base as u64 / 32).map(stored).chain(list).flat_map(|w| w.to_be_bytes::<32>()).collect();
            assert!(out.is_success(), "{out:?}");
            assert_eq!(out.logs()[0].data.data.as_ref(), expected, "{count} from {base}");
            assert!((0..18).all(|k| world.storage(evmrun::TARGET)[&U256::from(k + 0x20)] == stored(k)));
        }
    }
}

#[test]
fn a_word_that_a_loop_in_one_side_loads_again_is_there_after_the_join() {
    // Arrange: 18 products and a word of the call. One side of a branch adds
    // them all to a sum in a loop, the other passes 5. What follows the join
    // stores the products and returns the sum and the word added.
    let mut text = vec!["W 0".to_string(), "W 32".into(), "W 64".into(), "U 0".into(), "U 5".into()];
    let mut line = |new: String| { text.push(new); text.len() - 1 };
    let made: Vec<usize> = (0..18).map(|k| { let by = line(format!("U {:x}", k + 2)); line(format!("wmul 1 {by}")) }).collect();
    let index = line("effect Carry - 3".into());
    let sum = line(format!("effect Carry {index} 3"));
    let head = line(format!("effect Head {sum} {index} {sum}"));
    let test = line(format!("S {index} 0"));
    let one = line("U 1".into());
    let next = line(format!("wadd {index} {one}"));
    let more = made.iter().chain([&2]).fold(sum, |sum, v| line(format!("wadd {sum} {v}")));
    let given = line(format!("effect Carry {head} {next}"));
    let last = line(format!("effect Carry {given} {more}"));
    let turn = line(format!("effect Next {last} {given} {last}"));
    let left = line(format!("effect Pass {head} {sum}"));
    let side = line(format!("effect Select {head} {test} {turn} {left}"));
    let other = line("effect Pass - 4".into());
    let join = line(format!("effect Join - 0 {side} {other}"));
    let met = line(format!("effect Joined {join}"));
    let mut last = met;
    for (k, v) in made.iter().enumerate() {
        let slot = line(format!("U {:x}", k + 1));
        last = line(format!("effect SStore {last} {slot} {v}"));
    }
    let all = line(format!("wadd {met} 2"));
    let end = line(format!("effect Return {last} {all}"));
    line(format!("O {end}"));

    // Act
    let (_, _, built) = laid(&(text.join("\n") + "\n"));

    // Assert: through the loop, and past it.
    assert!(built.notes.iter().any(|note| note.contains("through memory")), "{:?}", built.notes);
    let products: Vec<u64> = (0..18).map(|k| 7 * (k + 2)).collect();
    for turns in [0u64, 1, 3] {
        let mut world = evmrun::World::new(&built.linked());
        let input = [turns, 7, 11].map(|w| U256::from(w).to_be_bytes::<32>()).concat();
        let (out, _) = world.transact(Default::default(), U256::ZERO, &input);
        let sum = if turns == 0 { 5 } else { turns * (products.iter().sum::<u64>() + 11) };
        assert_eq!(out.output().unwrap().as_ref(), U256::from(sum + 11).to_be_bytes::<32>(), "{turns}");
        assert_eq!(world.storage(evmrun::TARGET), (1..).map(U256::from).zip(products.iter().map(|&v| U256::from(v))).collect());
    }
}

#[test]
fn an_arm_with_a_layout_keeps_it_where_another_has_none() {
    // Arrange: two methods that are the loop above, with so many words of
    // storage each for the products.
    let arms = |products: [usize; 2]| {
        let mut text = vec!["W 0".to_string(), "W 32".into(), "U 0".into(), "effect Return - 1".into()];
        let mut line = |new: String| { text.push(new); text.len() - 1 };
        let mut rest = 3;
        for (k, n) in products.into_iter().enumerate().rev() {
            let mut made: Vec<usize> = Vec::new();
            for i in 0..n {
                let slot = line(format!("U {:x}", i + 20));
                made.push(line(format!("effect SLoad {} {slot}", made.last().map_or("-".into(), usize::to_string))));
            }
            let index = line(format!("effect Carry {} 2", made[n - 1]));
            let sum = line(format!("effect Carry {index} 2"));
            let head = line(format!("effect Head {sum} {index} {sum}"));
            let end = line("U 3".into());
            let test = line(format!("S {index} {end}"));
            let more = made[..2].iter().fold(sum, |sum, v| line(format!("wadd {sum} {v}")));
            let one = line("U 1".into());
            let next = line(format!("wadd {index} {one}"));
            let index = line(format!("effect Carry {head} {next}"));
            let more = line(format!("effect Carry {index} {more}"));
            let turn = line(format!("effect Next {more} {index} {more}"));
            let mut last = head;
            for (i, v) in made.iter().enumerate() {
                let slot = line(format!("U {:x}", i + 1));
                last = line(format!("effect SStore {last} {slot} {v}"));
            }
            let end = line(format!("effect Return {last} {sum}"));
            let all = line(format!("effect Select {head} {test} {turn} {end}"));
            let number = line(format!("U {:x}", k + 1));
            let asked = line(format!("S 0 {number}"));
            rest = line(format!("effect Select - {asked} {all} {rest}"));
        }
        line(format!("O {rest}"));
        lowered_with_stops(&(text.join("\n") + "\n"), true)
    };
    let lay = |(low, words): &(Lowered, crate::words::Words), sweep| {
        emit_structured(low, &words.places, &Options { sweep, ..Options::default() }, 0).unwrap()
    };
    let (shallow, deep) = (arms([10, 10]), arms([15, 10]));

    // Act
    let (alone, beside, whole) = (lay(&shallow, false), lay(&deep, false), lay(&shallow, true));

    // Assert
    let second = |built: &Structured| (built.methods[1].size, built.methods[1].returns.clone());
    assert!(alone.notes.is_empty(), "{:?}", alone.notes);
    assert!(beside.notes.iter().any(|note| note.starts_with("dead words dropped early in arm ")), "{:?}", beside.notes);
    assert_eq!(second(&alone), second(&beside));
    assert_ne!(second(&alone), second(&whole));
}

/// The words in, what comes back, and how often each opcode ran.
fn traced(built: &Structured, words: &[u64]) -> (evmrun::Outcome, HashMap<&'static str, usize>) {
    let input = words.iter().flat_map(|&w| U256::from(w).to_be_bytes::<32>()).collect::<Vec<_>>();
    let mut world = evmrun::World::new(&built.linked());
    world.deploy(evmrun::PROXY, &[0x00]);
    let (out, trace) = world.profile(&input);
    let mut ran = HashMap::new();
    for step in &trace.steps {
        for (name, op) in [
            ("MSTORE", 0x52),
            ("MLOAD", 0x51),
            ("XOR", 0x18),
            ("EQ", 0x14),
            ("PUSH32", 0x7f),
            ("LOG", 0xa0),
            ("CALLDATALOAD", 0x35),
        ] {
            *ran.entry(name).or_default() += usize::from(step.1 == op);
        }
    }
    (out, ran)
}

#[test]
fn a_word_in_memory_outlives_what_does_not_write_over_it() {
    // Arrange: log the first word, do something, and log it in either arm.
    let log = |between: &str, prev: u32, n: u32| {
        let (a, b, end) = (n, n + 1, n + 2);
        laid(&format!("W 0\nW 32\nU 0\nU {}\neffect Log - 0\n{between}\
            effect Log {prev} 0\neffect Return {a} 1\neffect Log {prev} 0\neffect Return {end} 0\n\
            effect Select {prev} 1 {b} {}\nO {}\n", evmrun::PROXY.to_string().trim_start_matches("0x").to_lowercase(), n + 3, n + 4)).2
    };
    let fork = log("", 4, 5);
    let store = log("effect SStore 4 2 1\n", 5, 6);
    let call = log("effect Call(Words) 4 3 2 2\n", 5, 6);
    let sends = log("effect Call(Words) 4 3 2 2 1\n", 5, 6);
    let copies = log("size\neffect Call(Whole) 4 3 2 2 5\n", 6, 7);

    for x in [0u64, 1] {
        // Act
        let stores = |built| { let (out, ran) = traced(built, &[7, x]); assert_eq!((out.error, ran["LOG"]), (None, 2)); ran["MSTORE"] };
        let kept = [&fork, &store, &call].map(stores);
        let gone = [&sends, &copies].map(stores);

        // Assert: the exit stores what it returns whatever is there. The
        // input of one call is a store too, and the other copies its own.
        assert_eq!((kept, gone), ([2, 2, 2], [4, 3]));
    }
}

/// Log a word in every one of `n` turns, and what `after` says at the end.
fn logging(word: u32, body: &str, after: &str) -> Structured {
    laid(&format!("W 0\nW 32\nU 0\neffect Carry - 2\neffect Head 3 3 3\nS 3 0\nU 1\nwadd 3 6\n{body}\
        effect Log 4 {word}\neffect Carry 9 7\neffect Next 10 10 10\n{after}")).2
}

#[test]
fn a_word_that_every_turn_and_the_end_store_is_stored_once() {
    // Arrange: the second word, the index, and no log after the loop.
    let after = "effect Log 4 1\neffect Return 12 6\neffect Select 4 5 11 13\nO 14\n";
    let once = logging(1, "wadd 1 1\n", after);
    let index = logging(3, "wadd 1 1\n", after);
    let none = logging(1, "wadd 1 1\n", "effect Return 4 6\neffect Select 4 5 11 12\nO 13\n");

    for n in [0usize, 1, 4] {
        // Act
        let stores = |built| { let (out, ran) = traced(built, &[n as u64, 9]); assert_eq!(out.error, None); ran["MSTORE"] };

        // Assert: one more is the word returned. No call without a turn pays
        // for a word that only the turns store.
        assert_eq!(stores(&once), 2);
        assert_eq!(stores(&index), n + 2);
        assert_eq!(stores(&none), n + 1);
    }
}

#[test]
fn a_wide_constant_stays_on_the_stack_from_turn_to_turn() {
    // Arrange: each turn logs the word under a mask that two operations read.
    let mask = "737c69225d647e5994eab1a6c301bf6d9232beb2759ae1e27a8966b4732bc489";
    let (_, _, built) = laid(&format!("W 0\nW 32\nU 0\neffect Carry - 2\neffect Head 3 3 3\nS 3 0\nU 1\nwadd 3 6\nU {mask}\n\
        D 3 8\nxor 9 8\neffect Log 4 10\neffect Carry 11 7\neffect Next 12 12 12\neffect Return 4 1\n\
        effect Select 4 5 13 14\nO 15\n"));

    for n in [0u64, 1, 5] {
        // Act
        let (out, ran) = traced(&built, &[n, 9]);

        // Assert
        assert_eq!((out.error, ran["LOG"]), (None, n as usize));
        assert_eq!(ran["PUSH32"], 1);
    }
}

#[test]
fn a_word_of_the_call_that_only_a_turn_reads_is_loaded_once() {
    // Arrange: the second word stands after the head in the graph.
    let (_, _, built) = laid("W 0\nU 0\neffect Carry - 1\neffect Head 2 2 2\nS 2 0\nU 1\nwadd 2 5\nW 32\n\
        effect Log 3 7\neffect Carry 8 6\neffect Next 9 9 9\neffect Return 3 5\neffect Select 3 4 10 11\nO 12\n");

    for n in [0u64, 1, 5] {
        // Act
        let (out, ran) = traced(&built, &[n, 9]);

        // Assert
        assert_eq!((out.error, ran["LOG"]), (None, n as usize));
        assert_eq!(ran["CALLDATALOAD"], 2);
    }
}

#[test]
fn a_dearer_turn_is_told_apart_from_a_dearer_way() {
    // Arrange
    let with = |ret: u32, turns: &[u32]| {
        let (_, _, built) = laid("W 0\nW 32\neffect SStore - 1 0\neffect Return 2\nO 3\n");
        Structured { whole: Method { size: 0, returns: vec![ret], reverts: vec![], turns: turns.to_vec(), ..Method::default() }, ..built }
    };
    let kept = with(100, &[50, 60]);

    // Assert: what a call saves before its loops does not count.
    assert!(with(10, &[51, 60]).turns_dearer(&kept));
    assert!(with(10, &[40, 61]).turns_dearer(&kept));
    assert!(!with(200, &[50, 59]).turns_dearer(&kept));
    // Layouts with other turns are not compared by those they share.
    assert!(with(10, &[50]).turns_dearer(&kept) && kept.turns_dearer(&with(10, &[50])));
}

#[test]
fn all_turns_together_decide_where_each_layout_has_a_dearer_one() {
    // Arrange
    let with = |turns: &[u32]| {
        let (_, _, built) = laid("W 0\nW 32\neffect SStore - 1 0\neffect Return 2\nO 3\n");
        Structured { whole: Method { size: 0, returns: vec![100], reverts: vec![], turns: turns.to_vec(), ..Method::default() }, ..built }
    };
    let (kept, new) = (with(&[50, 60]), with(&[53, 40]));

    // Assert
    assert!(new.turns_dearer(&kept) && kept.turns_dearer(&new));
    assert!(new.turns_less_together(&kept) && !kept.turns_less_together(&new));
    assert!(!with(&[60, 50]).turns_less_together(&kept));
    assert!(!with(&[53]).turns_less_together(&kept));
}

#[test]
fn a_test_that_two_words_are_equal_jumps_on_their_xor_where_it_fails() {
    // Arrange: a check alone, and one whose word is returned as well.
    let alone = laid("W 0\nW 32\nE 0 1\neffect Check - 2\neffect Return 3 0\nO 4\n").2;
    let read = laid("W 0\nW 32\nE 0 1\neffect Check - 2\neffect Return 3 2\nO 4\n").2;

    for (x, y) in [(4, 4), (4, 5), (0, 1)] {
        // Act
        let ((one, a), (two, b)) = (traced(&alone, &[x, y]), traced(&read, &[x, y]));

        // Assert
        assert_eq!((one.reverted, two.reverted), (x != y, x != y));
        assert_eq!((a["XOR"], a["EQ"], b["XOR"], b["EQ"]), (1, 0, 0, 1));
    }
}

#[test]
fn closed_calls_relocate_short_and_wide_arguments() {
    for (address, inputs) in [(2, 1), (4, 8), (256, 5)] {
        let args = " 0".repeat(inputs);
        let graph = format!("W 0\neffect Caller -\neffect Closed({address}) 1{args}\neffect Return 2 2\nO 3\n");
        let (_, _, mut built) = laid(&graph);
        for marked in [false, true] {
            if marked { built.leave_room("").unwrap(); }
            let code = built.linked();
            let world = evmrun::World::new(&code);
            let result = world.call(&[0; 32]);
            assert_eq!(result.error, None);
            let expected = if address == 2 {
                evmrun::from_hex("66687aadf862bd776c8fc18b8e9f8e20089714856ee233b3902a591d0d5f2925")
            } else { vec![0; 32] };
            assert_eq!(result.output, expected);
        }
    }
}

const RECOVERS: &str = "W 0\nW 32\nW 64\nW 96\neffect Caller -\neffect Recover 4 0 1 2 3\neffect Return 5 5\nO 6\n";

/// A digest, `v` and a signature of it, which is that of `SIGNER` for 28.
fn signature(v: u8) -> Vec<u8> {
    [
        evmrun::from_hex("456e9aea5e197a1f1af7a3e85a3212fa4049a3ba34c2289b4c860fc0b0c64ef3"),
        U256::from(v).to_be_bytes::<32>().to_vec(),
        evmrun::from_hex("9242685bf161793cc25603c231bc2f568eb630ea16aa137d2664ac8038825608"),
        evmrun::from_hex("4f8ae3bd7535248d0bd448298cc2e2071e56992d0774dc340c368ae950852ada"),
    ].concat()
}

const SIGNER: &str = "0000000000000000000000007156526fbd7a3c72969b54f64e42c10fbb768c8a";

#[test]
fn ecrecover_answers_with_a_word_and_a_failed_call_reverts() {
    // Arrange
    let (_, _, built) = laid(RECOVERS);
    let code = built.linked();
    let world = evmrun::World::new(&code);

    // Act
    let (good, trace) = world.profile(&signature(28));
    let bad = world.call(&signature(29));

    // Assert: the status is tested right after the call, and the side of
    // status zero is REVERT with nothing.
    assert_eq!((good.output, good.error), (evmrun::from_hex(SIGNER), None));
    assert_eq!((bad.output, bad.error), (vec![0; 32], None));
    let call = trace.steps.iter().position(|s| s.1 == 0xfa).unwrap();
    assert_eq!((trace.steps[call + 1].1, trace.steps[call + 2].1), (0x61, 0x57));
    let branch = trace.steps[call + 2].0;
    assert_eq!(code[branch + 1..branch + 5], [0x5f, 0x5f, 0xfd, 0x5b]);
}

#[test]
fn a_call_of_unknown_code_sends_its_input_and_relays_the_reply() {
    // Arrange: the callee's address in word 0, a value in word 32. It
    // returns what it is sent, or reverts with it.
    let input = [&[0; 12][..], evmrun::PROXY.as_slice(), &U256::from(3).to_be_bytes::<32>()].concat();
    let run = |call: &str, args: &str, end: u8| {
        // Node 4 is the size, 5 a selector, 6 the address as the checker takes it.
        let text = format!("W 0\nW 32\nU ffff\nU ffffffffffffffffffffffffffffffffffffffff\nsize\nU 12345678\nD 0 3\n\
            effect {call} - 6 {args}\neffect Relay 7\neffect Bubble 7\neffect Select - 7 8 9\nO 10\n");
        let mut world = evmrun::World::new(&laid(&text).2.linked());
        world.deploy(evmrun::PROXY, &[0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, end]);
        world.fund(evmrun::TARGET, U256::from(9));
        let (out, trace) = world.profile(&input);
        let op = trace.steps.iter().map(|s| s.1).find(|op| matches!(op, 0xf1 | 0xf2 | 0xf4 | 0xfa));
        (op, out.reverted, out.output)
    };
    let typed = [&[0x12, 0x34, 0x56, 0x78][..], &input[32..]].concat();

    // Act and Assert: each opcode with each form of input.
    for (call, op, value) in [("Call", 0xf1, "1 "), ("CallCode", 0xf2, "1 "), ("Delegate", 0xf4, ""), ("Static", 0xfa, "")] {
        for (form, data, sent) in [("Words", "0 1", &input), ("Typed", "5 1", &typed), ("Whole", "4", &input)] {
            let (call, args) = (format!("{call}({form})"), format!("{value}2 {data}"));
            assert_eq!(run(&call, &args, 0xf3), (Some(op), false, sent.clone()), "{call}");
            assert_eq!(run(&call, &args, 0xfd), (Some(op), true, sent.clone()), "{call}");
        }
    }
}

#[test]
fn a_call_sends_bytes_of_the_calldata_and_zeros_after_its_words() {
    // Arrange: the callee's address in word 0, a length in word 32 and the
    // bytes from 64 on, with others after them. The callee returns what it
    // is sent. Node 9 is where the bytes end, node 11 how long all is.
    let run = |call: &str, value: &str, len: usize| {
        let text = format!("W 0\nW 32\nU 40\nU 1f\nU {}e0\nU 12345678\nwadd 1 3\nD 6 4\nU 60\nwadd 8 1\nU 44\nwadd 10 7\n\
            U ffffffffffffffffffffffffffffffffffffffff\nD 0 12\nU ffff\nU 3\n\
            effect {call}(Tail) - 13 {value}14 5 2 1 9 11 2 1\neffect Relay 16\neffect Bubble 16\n\
            effect Select - 16 17 18\nO 19\n", "f".repeat(62));
        let mut world = evmrun::World::new(&laid(&text).2.linked());
        world.deploy(evmrun::PROXY, &[0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, 0xf3]);
        world.fund(evmrun::TARGET, U256::from(9));
        let word = |x: usize| U256::from(x).to_be_bytes::<32>();
        let bytes: Vec<u8> = (1..=100).collect();
        let (out, trace) = world.profile(&[&[0; 12][..], evmrun::PROXY.as_slice(), &word(len), &bytes].concat());
        let op = trace.steps.iter().map(|s| s.1).find(|op| matches!(op, 0xf1 | 0xf2 | 0xf4 | 0xfa));
        let mut sent = [&[0x12, 0x34, 0x56, 0x78][..], &word(64), &word(len), &bytes[..len]].concat();
        sent.resize(68 + len.div_ceil(32) * 32, 0);
        (op, out.reverted, out.output, sent)
    };

    // Act and Assert: each opcode, with lengths around a word.
    for (call, op, value) in [("Call", 0xf1, "15 "), ("CallCode", 0xf2, "15 "), ("Delegate", 0xf4, ""), ("Static", 0xfa, "")] {
        for len in [0, 1, 31, 32, 33, 64, 95] {
            let (ran, reverted, output, sent) = run(call, value, len);
            assert_eq!((ran, reverted, output), (Some(op), false, sent), "{call} of {len} bytes");
        }
    }
}

#[test]
fn a_turn_leaves_its_loop_with_the_words_that_what_follows_reads() {
    // Arrange: from the slot in word 0 on each slot has the number of the
    // next in its low byte, for at most as many turns as word 32 says. The
    // sum of the slots read, and the last byte: a turn and what follows the
    // loop both make it of the carried word.
    let text = "W 0\nW 32\nU 0\nU ff\neffect Carry - 2\nU 1\nwadd 4 5\neffect Carry 4 2\neffect Carry 7 0\neffect Head 8 4 7 8\nS 4 1\n\
        D 8 3\neffect SLoad 9 11\nwadd 7 12\nS 12 5\neffect Carry 12 13\neffect Carry 15 12\neffect Quit 16 15 16\n\
        effect Carry 12 6\neffect Carry 18 13\neffect Carry 19 12\neffect Next 20 18 19 20\neffect Select 12 14 17 21\n\
        D 8 3\neffect Return 9 7 23\neffect Select 9 10 22 24\nO 25\n";
    // The same with one node for that byte, which both sides read.
    let source = crate::graph::parse(&text.replace("Return 9 7 23", "Return 9 7 11"));
    let lay = |shared: &crate::words::Shared| {
        let mut low = crate::lower::lower_structured_with(&shared.graph, &shared.outputs, &shared.bodies, &shared.requires, crate::lower::Choices::default());
        shared.gather(&mut low);
        let words = crate::words::words(&source.graph, &source.outputs, &source.bodies, &source.requires, &source.ran, shared, &low).unwrap();
        emit_structured(&low, &words.places, &Options::default(), 0)
    };
    let shared = |share| crate::words::Shared::first_use(&source.graph, &source.outputs, &source.requires, share, true).unwrap();
    let once = crate::words::Shared::of(&source.graph, &source.outputs, &source.bodies, &source.requires, false, crate::words::AtOnce::Nowhere).unwrap();

    // Act and Assert: made once, a way out cannot have another there.
    assert!(lay(&once).err().unwrap().to_string().contains("made once for a turn that leaves"));
    for share in [false, true] {
        let code = lay(&shared(share)).unwrap().linked();
        // 3 leads to 0x105, that to 0x207, and slot 7 is empty.
        for (start, most, sum, last) in [(3u64, 0u64, 0u64, 3u64), (3, 1, 0x105, 5), (3, 2, 0x30c, 7), (3, 3, 0x30c, 0), (3, 9, 0x30c, 0), (9, 5, 0, 0)] {
            let mut world = evmrun::World::new(&code);
            for (slot, word) in [(3u64, 0x105u64), (5, 0x207)] { world.set_storage(evmrun::TARGET, U256::from(slot), U256::from(word)); }
            let word = |x: u64| U256::from(x).to_be_bytes::<32>();
            let (out, _) = world.profile(&[word(start), word(most)].concat());
            assert_eq!((out.reverted, out.output), (false, [word(sum), word(last)].concat()), "{start} for {most} turns");
        }
    }
}

#[test]
fn a_loop_in_a_turn_is_left_for_what_follows_it_there() {
    // Arrange: for each i below word 0 the sum of the j below word 32 up to
    // word 64, and i. The inner loop has a word that says whether a turn left,
    // which nothing reads, and its rest stands once.
    let text = "W 0\nW 32\nW 64\nU 0\nU 1\neffect Carry - 3\nwadd 5 4\neffect Carry 5 3\neffect Head 7 5 7\nS 5 0\n\
        effect Carry 8 3\nwadd 10 4\neffect Carry 10 3\neffect Carry 12 7\neffect Head 13 10 13\nS 10 1\nE 10 2\n\
        effect Carry 14 4\neffect Carry 17 4\neffect Carry 18 13\neffect Quit 19 19\n\
        wadd 13 10\neffect Carry 14 11\neffect Carry 22 3\neffect Carry 23 21\neffect Next 24 22 24\neffect Select 14 16 20 25\n\
        wadd 13 5\neffect Carry 14 6\neffect Carry 28 27\neffect Next 29 28 29\neffect Select 14 15 26 30\n\
        effect Return 8 7\neffect Select 8 9 31 32\nO 33\n";
    let expected = |n: u64, m: u64, x: u64| (0..n).map(|i| (0..m).take_while(|&j| j != x).sum::<u64>() + i).sum::<u64>();

    // Act
    let (low, _, built) = laid(text);
    let code = built.linked();

    // Assert: the named words that say it are in the graph, and the code has
    // no byte for them.
    assert_eq!(turns::unread(&low).len(), 4);
    assert!(!code.windows(2).any(|w| w == [0x5f, 0x50]), "a zero is pushed to be dropped");
    let world = evmrun::World::new(&code);
    let word = |x: u64| U256::from(x).to_be_bytes::<32>();
    for (n, m, x) in [(0, 5, 2), (1, 0, 0), (1, 5, 9), (3, 5, 2), (3, 5, 0), (4, 6, 5), (4, 6, 6)] {
        let (out, _) = world.profile(&[word(n), word(m), word(x)].concat());
        assert_eq!((out.reverted, out.output), (false, word(expected(n, m, x)).to_vec()), "{n} by {m} up to {x}");
    }
}

#[test]
fn what_takes_a_buffer_gets_its_words_and_bytes() {
    // Arrange: a callee in word 0, a length in word 32 and bytes from 64 on,
    // with others after them. In front of the bytes go two words, and a
    // selector for a call. The callee returns what it is sent.
    let run = |effect: &str, len: usize| {
        let base = if effect.contains("(96") { 96 } else { 64 };
        let text = format!("W 0\nW 32\nU 40\nU 1f\nU {}e0\nU {base:x}\nwadd 1 3\nD 6 4\nwadd 5 1\nU {:x}\nwadd 9 7\nU ffff\nU 12345678\nU 3\n\
            effect Open({base}) -\neffect PutBytes 14 8 5 2 1\neffect {effect}\n", "f".repeat(62), if base == 96 { 0x44 } else { 0x40 });
        let mut world = evmrun::World::new(&laid(&text).2.linked());
        world.deploy(evmrun::PROXY, &[0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, 0xf3]);
        world.fund(evmrun::TARGET, U256::from(9));
        let word = |x: usize| U256::from(x).to_be_bytes::<32>();
        let bytes: Vec<u8> = (1..=100).collect();
        let (out, trace) = world.profile(&[&[0; 12][..], evmrun::PROXY.as_slice(), &word(len), &bytes].concat());
        let mut taken = [&word(64)[..], &word(len), &bytes[..len]].concat();
        taken.resize(64 + len.div_ceil(32) * 32, 0);
        let op = trace.steps.iter().map(|s| s.1).find(|op| matches!(op, 0xf1..=0xf4 | 0xfa));
        (op, out.reverted, out.output, taken)
    };
    let sent = |by: &str| format!("{by} 10 12 2 1\neffect Relay 16\neffect Bubble 16\neffect Select - 16 17 18\nO 19");

    // Act and Assert: with lengths around a word.
    for (effect, op) in [
        ("ReturnBytes(64,2,0) 15 10 2 1\nO 16".into(), 0xf3),
        (sent("CallBytes(96,2,1) 15 0 13 11"), 0xf1),
        (sent("CallCodeBytes(96,2,1) 15 0 13 11"), 0xf2),
        (sent("DelegateBytes(96,2,1) 15 0 11"), 0xf4),
        (sent("StaticBytes(96,2,1) 15 0 11"), 0xfa),
    ] {
        for len in [0, 1, 31, 32, 33, 64, 95] {
            let (ran, reverted, output, mut taken) = run(&effect, len);
            if op != 0xf3 { taken.splice(0..0, [0x12, 0x34, 0x56, 0x78]); }
            assert_eq!((ran, reverted, output), (Some(op), false, taken), "{effect} of {len} bytes");
        }
    }
}

/// `live` words of storage that no slot gives a second time, bytes of three
/// words that start at `base` with one in front of them, and then a sum of
/// their hash and every word twice.
fn across_a_buffer(live: usize, base: usize) -> (Lowered, crate::words::Words) {
    let mut text = (0..live).map(|i| format!("W {}\n", 32 * i)).collect::<String>();
    text += &format!("U {base:x}\nU {:x}\nU 60\nU 3\n", base + 32);
    for i in 0..live {
        text += &format!("effect SLoad {} {i}\n", if i == 0 { "-".into() } else { (live + 3 + i).to_string() });
    }
    let word = |i: usize| live + 4 + i;
    let next = word(live);
    text += &format!("effect SStore {} 0 1\neffect Open({base}) {next}\neffect Put {} {live} {}\neffect Put {} {} {}\n",
        next - 1, next + 1, word(0), next + 2, live + 1, word(1));
    text += &format!("effect HashBytes({base},1,0) {} {} {}\n", next + 3, live + 2, word(2));
    let mut sum = next + 4;
    for i in 0..2 * live {
        text += &format!("wmul {sum} {}\nwadd {} {}\n", live + 3, next + 5 + 2 * i, word(i % live));
        sum = next + 6 + 2 * i;
    }
    text += &format!("effect Return {} {sum}\nO {}\n", next + 4, sum + 1);
    lowered_with_stops(&text, true)
}

#[test]
fn words_are_kept_below_a_buffer_that_leaves_room_for_them() {
    // Arrange: 24 words outlive the buffer, more than the stack has.
    let live = 24;
    let lay = |base: usize, under: bool| {
        let (low, words) = across_a_buffer(live, base);
        emit_structured(&low, &words.places, &Options { under, ..Options::default() }, 0)
    };
    let slots: Vec<U256> = (0..live).map(|i| U256::from(1000 + i)).collect();
    let input: Vec<u8> = slots.iter().flat_map(|w| w.to_be_bytes::<32>()).collect();
    let value = |i: usize| U256::from_be_bytes(evmrun::keccak(&[i as u8]));

    // Act: where the buffer leaves none there is no layout, and one asks for it.
    let (none, asked) = (lay(64, false).err().unwrap(), lay(64, true).unwrap().under);

    // Assert: the layout is there once the buffer starts where that one asks.
    assert!(none.contains("no stack arrangement"), "{none}");
    let &[Raise { buffer: 0, base: needed, .. }] = &asked[..] else { panic!("{asked:?}") };
    assert!(needed.is_multiple_of(32) && needed > 64, "{needed}");
    for base in [needed, needed + 320] {
        let built = lay(base, false).unwrap();
        assert!(built.under.is_empty());
        let mut world = evmrun::World::new(&built.linked());
        for (i, &slot) in slots.iter().enumerate() { world.set_storage(evmrun::TARGET, slot, value(i)); }
        let (out, trace) = world.profile(&input);
        let bytes: Vec<u8> = [2, 0, 1].into_iter().flat_map(|i| value(i).to_be_bytes::<32>()).collect();
        let sum = (0..2 * live).fold(U256::from_be_bytes(evmrun::keccak(&bytes)), |sum, i| sum.wrapping_mul(U256::from(3)).wrapping_add(value(i % live)));
        assert_eq!((out.reverted, out.output), (false, sum.to_be_bytes::<32>().to_vec()), "{base}");
        assert!(trace.steps.iter().filter(|s| s.1 == 0x51).count() > 0, "{base}: words come back from memory");
    }
}

#[test]
fn a_frame_that_keeps_no_word_below_a_buffer_asks_for_no_room() {
    for live in [3, 8] {
        let (low, words) = across_a_buffer(live, 64);
        let lay = |under| emit_structured(&low, &words.places, &Options { under, ..Options::default() }, 0).unwrap();
        let (given, free) = (lay(false), lay(true));

        assert_eq!((free.linked(), free.under), (given.linked(), vec![]), "{live} words");
    }
}

#[test]
fn bytes_past_those_of_a_buffer_are_taken_from_where_they_start() {
    // Arrange: a callee in word 0, a length in word 32 and that many bytes in a
    // buffer. Two words go past them and are taken alone. The callee returns
    // what it is sent.
    let run = |effect: &str, len: usize| {
        let text = format!("W 0\nW 32\nU 40\nU 1f\nU {}e0\nU 20\nwadd 1 3\nD 6 4\nwadd 2 1\nwadd 2 7\nwadd 9 5\nU ffff\nU 12345678\nU 3\n\
            effect Open(64) -\neffect PutBytes 14 8 2 2 1\neffect Put 15 9 13\neffect Put 16 10 12\neffect {effect}\n", "f".repeat(62));
        let mut world = evmrun::World::new(&laid(&text).2.linked());
        world.deploy(evmrun::PROXY, &[0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, 0xf3]);
        world.fund(evmrun::TARGET, U256::from(9));
        let bytes: Vec<u8> = (1..=100).collect();
        let (out, trace) = world.profile(&[&[0; 12][..], evmrun::PROXY.as_slice(), &U256::from(len).to_be_bytes::<32>(), &bytes].concat());
        let op = trace.steps.iter().map(|s| s.1).find(|op| matches!(op, 0x20 | 0xa0..=0xa4 | 0xf1..=0xf4 | 0xfa | 0xfd));
        (op, out.reverted, out.output)
    };
    let taken = [U256::from(3), U256::from(0x12345678)].map(|x| x.to_be_bytes::<32>()).concat();
    let sent = |by: &str| format!("{by} 9 2\neffect Relay 18\neffect Bubble 18\neffect Select - 18 19 20\nO 21");

    // Act and Assert: with lengths around a word.
    for (effect, op, output) in [
        ("ReturnOver 17 9 2\nO 18".into(), 0xf3, taken.clone()),
        ("RevertOver 17 9 2\nO 18".into(), 0xfd, taken.clone()),
        ("HashOver 17 9 2\neffect Return 18 18\nO 19".into(), 0x20, evmrun::keccak(&taken).to_vec()),
        ("LogOver 17 9 2 13 12\neffect Return 18 13\nO 19".into(), 0xa2, taken[..32].to_vec()),
        (sent("CallOver 17 0 13 11"), 0xf1, taken.clone()),
        (sent("CallCodeOver 17 0 13 11"), 0xf2, taken.clone()),
        (sent("DelegateOver 17 0 11"), 0xf4, taken.clone()),
        (sent("StaticOver 17 0 11"), 0xfa, taken.clone()),
    ] {
        for len in [0, 1, 31, 32, 33, 64, 95] {
            assert_eq!(run(&effect, len), (Some(op), op == 0xfd, output.clone()), "{effect} past {len} bytes");
        }
    }
}

#[test]
fn a_word_of_a_buffer_is_read_and_another_one_takes_its_place() {
    // Arrange: the words 32 and 9 from byte 64 on. The one that word 0 of the
    // call names goes over the second one.
    let text = "W 0\nU 40\nU 60\nU 80\nU 5\nshlby 4 0\nwadd 5 1\nU 20\nU 9\neffect Open(64) -\neffect Put 9 1 7\neffect Put 10 2 8\n\
        effect Peek 11 6\neffect Put 12 2 12\neffect ReturnBytes(64,0,0) 13 1\nO 14\n";
    let code = laid(text).2.linked();

    // Act and Assert
    for (index, word) in [(0, 32), (1, 9)] {
        let (out, _) = evmrun::World::new(&code).profile(&U256::from(index).to_be_bytes::<32>());
        assert_eq!((out.reverted, out.output), (false, [32, word].map(|x| U256::from(x).to_be_bytes::<32>()).concat()), "word {index}");
    }
}

#[test]
fn a_buffer_takes_the_bytes_of_a_reply_and_a_revert_takes_a_buffer() {
    // Arrange: a callee in word 0 that returns the rest of its calldata. All
    // of what it returns goes behind two words, with zeros up to a whole
    // word or alone.
    let run = |put: &str, stop: usize, effect: &str, len: usize| {
        let text = format!("W 0\nU 40\nU 1f\nU {}e0\nU 60\nsize\nU ffff\n\
            effect Static(Whole) - 0 6 5\neffect ReturnDataSize 7\nwadd 8 4\nwadd 8 2\nD 10 3\nwadd 11 4\n\
            effect Open(96) 8\neffect {put}\nwsub {stop} 4\nwadd 15 1\neffect {effect}(96,2,0) 14 16 8 1\nO 17\n", "f".repeat(62));
        let mut world = evmrun::World::new(&laid(&text).2.linked());
        world.deploy(evmrun::PROXY, &[0x60, 32, 0x36, 0x03, 0x60, 32, 0x5f, 0x37, 0x60, 32, 0x36, 0x03, 0x5f, 0xf3]);
        let bytes: Vec<u8> = (1..=100).collect();
        let (out, _) = world.profile(&[&[0; 12][..], evmrun::PROXY.as_slice(), &bytes[..len]].concat());
        (out.reverted, out.output, [&U256::from(len).to_be_bytes::<32>()[..], &U256::from(64).to_be_bytes::<32>(), &bytes[..len]].concat())
    };

    // Act and Assert: with lengths around a word.
    for (effect, reverts) in [("ReturnBytes", false), ("RevertBytes", true)] {
        for len in [0, 1, 31, 32, 33, 64, 95] {
            let (reverted, output, taken) = run("PutReplyRaw 13 4 8", 9, effect, len);
            assert_eq!((reverted, output), (reverts, taken), "{effect} of {len} bytes");
            let (reverted, output, mut taken) = run("PutReply 13 9 4 8", 12, effect, len);
            taken.resize(64 + len.next_multiple_of(32), 0);
            assert_eq!((reverted, output), (reverts, taken), "{effect} of {len} bytes and zeros");
        }
    }
}

#[test]
fn reads_of_an_account_keep_their_order_and_the_contract_can_end() {
    // Arrange: word 0 names an account with 7 wei and code. The balance is
    // read twice, around a store of the gas left.
    let input = [&[0; 12][..], evmrun::PROXY.as_slice()].concat();
    let (_, _, built) = laid("W 0\nU ffffffffffffffffffffffffffffffffffffffff\nD 0 1\nU 0\n\
        effect Balance - 2\neffect Gas 4\neffect SStore 5 3 5\neffect Balance 6 2\neffect CodeHash 7 2\n\
        effect BlobHash 8 3\neffect CodeCopy(1) 9 2 3\neffect CodeWord(0) 10\neffect Log 11 4 7 8 9 11\n\
        effect SelfDestruct 12 2\nO 13\n");
    let mut world = evmrun::World::new(&built.linked());
    let callee = [0x60, 1, 0x5f, 0x55];
    world.deploy(evmrun::PROXY, &callee);
    world.fund(evmrun::PROXY, U256::from(7));
    world.fund(evmrun::TARGET, U256::from(5));

    // Act
    let (out, trace) = world.profile(&input);

    // Assert
    assert_eq!((out.error, out.output), (None, vec![]));
    let effects: Vec<_> = trace.steps.iter().map(|s| s.1)
        .filter(|op| matches!(op, 0x31 | 0x3c | 0x3f | 0x49 | 0x55 | 0x5a | 0xa0..=0xa4 | 0xff))
        .collect();
    assert_eq!(effects, [0x31, 0x5a, 0x55, 0x31, 0x3f, 0x49, 0x3c, 0xa4, 0xff]);
}

#[test]
fn a_creation_runs_its_initcode_and_answers_with_the_address() {
    // Arrange: initcode that returns itself, so that the new code is what
    // was sent: in words, after a selector, as the calldata or as the image.
    let copies = [0x38, 0x5f, 0x5f, 0x39, 0x38, 0x5f, 0xf3];
    let padded = |bytes: &[u8]| [bytes, &vec![0; 32 - bytes.len()]].concat();
    let input = [padded(&copies), padded(&copies[4..]), U256::from(3).to_be_bytes_vec()].concat();
    let run = |op: &str, args: &str| {
        // Node 3 is a selector, 4 the size of the calldata and 5 a salt.
        let (low, words) = lowered_with_stops(&format!("W 0\nW 32\nW 64\nU 385f5f39\nsize\nU 7\n\
            effect {op} - 2 {args}\neffect Return 6 6\nO 7\n"), true);
        let options = Options { image: copies.len(), ..Options::default() };
        let built = emit_structured(&low, &words.places, &options, 0).unwrap();
        let mut world = evmrun::World::new(&[&built.linked()[..], &copies].concat());
        world.fund(evmrun::TARGET, U256::from(9));
        let out = world.transact(Default::default(), U256::ZERO, &input).0;
        let mut at = evmrun::TARGET;
        at.copy_from_slice(&out.output().unwrap()[12..]);
        (at, world.code_at(at), world.balance(at))
    };
    let salt = U256::from(7).to_be_bytes::<32>();

    // Act and Assert: both opcodes with each form of initcode.
    for (form, args, sent) in [
        ("Words", "0 2", [&input[..32], &input[64..]].concat()),
        ("Typed", "3 1", [&copies[..4], &input[32..64]].concat()),
        ("Whole", "4", input.clone()),
        ("Image", "2 1", [&copies[..], &input[64..], &input[32..64]].concat()),
        ("Image", "", copies.to_vec()),
    ] {
        let (at, code, value) = run(&format!("Create({form})"), args);
        assert_eq!((&code, value), (&sent, U256::from(3)), "CREATE of {form}");
        let salted = run(&format!("Create2({form})"), &format!("5 {args}"));
        assert_eq!(salted, (evmrun::create2_address(evmrun::TARGET, &salt, &sent), sent, value), "CREATE2 of {form}");
        assert_ne!(at, salted.0);
    }
}

/// `live` words of storage, a call with a selector and 11 words of the
/// calldata, and then a return of those of storage.
fn across_a_call(live: usize) -> Structured {
    let mut text = (0..12).map(|i| format!("W {}\n", 32 * i)).collect::<String>();
    text += "U 0a0b0c0d\nU 0\n";
    for i in 0..live {
        text += &format!("effect SLoad {} {}\n", if i == 0 { "-".into() } else { (13 + i).to_string() }, i % 12);
    }
    let words = |from: usize, n: usize| (from..from + n).map(|i| format!(" {i}")).collect::<String>();
    text += &format!("effect Call(Typed) {} 0 13 0 12{}\neffect Check {} {}\n", 13 + live, words(1, 11), 14 + live, 14 + live);
    text += &format!("effect Return {}{}\nO {}\n", 15 + live, words(14, live), 16 + live);
    let (low, words) = lowered_with_stops(&text, true);
    emit_structured(&low, &words.places, &Options::default(), 0).unwrap()
}

#[test]
fn a_word_spilled_before_a_call_lies_outside_its_input() {
    // Arrange: a callee that stores the hash of what it was sent. The
    // address is the first word, and word i is the slot that holds i + 100.
    let callee = [0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, 0x20, 0x5f, 0x55, 0x00];
    let mut at = evmrun::TARGET;
    at.copy_from_slice(&[7; 20]);
    let args: Vec<U256> = std::iter::once(U256::from_be_slice(&at[..])).chain((1..12).map(|i| U256::from(i * i))).collect();
    let input: Vec<u8> = args.iter().flat_map(|w| w.to_be_bytes::<32>()).collect();
    for (live, spills) in [(4, false), (12, false), (20, true), (30, true)] {
        let code = across_a_call(live).linked();
        let mut world = evmrun::World::new(&code);
        world.deploy(at, &callee);
        for (i, &slot) in args.iter().enumerate() { world.set_storage(evmrun::TARGET, slot, U256::from(100 + i)); }

        // Act
        let (out, _) = world.transact(Default::default(), U256::ZERO, &input);

        // Assert
        let kept: Vec<u8> = (0..live).flat_map(|i| U256::from(100 + i % 12).to_be_bytes::<32>()).collect();
        assert_eq!(out.output().unwrap().as_ref(), kept, "{live} words");
        let sent = [&[0x0a, 0x0b, 0x0c, 0x0d][..], &input[32..]].concat();
        assert_eq!(world.storage(at)[&U256::ZERO], U256::from_be_bytes(evmrun::keccak(&sent)));
        // Only what the stack has no room for comes back from memory.
        let after = code.iter().rposition(|&op| op == 0xf1).unwrap();
        assert_eq!(code[after..].contains(&0x51), spills, "{live} words");
    }
}

#[test]
fn effect_dependencies_survive_dead_results_and_repeated_operands() {
    let (_, _, built) = laid("effect Caller -\neffect Address 0\neffect SLoad 1 0\n\
        effect SLoad 2 0\neffect SStore 3 1 3\neffect SStore 4 1 3\n\
        effect TStore 5 0 3\neffect TLoad 6 0\neffect Log 7 7\neffect Log 8 7 0\n\
        effect Log 9 7 0 1\neffect Log 10 7 0 1 3\neffect Log 11 7 0 1 3 7\n\
        effect Finish 12 7\nO 13\n");
    let world = evmrun::World::new(&built.linked());
    let (result, trace) = world.profile(&[]);
    assert!(result.error.is_none(), "{:?}", result.error);
    let effects: Vec<_> = trace.steps.iter().map(|s| s.1)
        .filter(|op| matches!(op, 0x30 | 0x33 | 0x54 | 0x55 | 0x5c | 0x5d | 0xa0..=0xa4))
        .collect();
    assert_eq!(effects, [0x33, 0x30, 0x54, 0x54, 0x55, 0x55, 0x5d, 0x5c,
        0xa0, 0xa1, 0xa2, 0xa3, 0xa4]);
}

/// A turn adds n to a sum and takes one from n. With `ends` it stops
/// at n = 0 and requires the sum not to wrap.
fn summing(ends: bool) -> &'static str {
    if ends {
        "B\nWV 0\nWV 1\nZ 1\nwadd 0 1\nS 3 0\nZ 4\nU 1\nT 2 6 5\nU 1\nwsub 1 8\nT 2 0 3\nT 2 1 9\nQ 7:01\nstop 2\nN 10 11\nW 4\nW 36\nU 20\nWL 0 2 0 0 1\nO 3\nQ ran:3\n"
    } else {
        "B\nWV 0\nWV 1\nwadd 0 1\nU 1\nwsub 1 3\nN 2 4\nW 4\nW 36\nU 20\nWL 0 2 0 0 1\nO 3\n"
    }
}

#[test]
fn break_and_revert_do_not_read_the_remaining_words() {
    // Scan up to n words, stopping on zero and rejecting x >= 128.
    // An unreachable suffix must cost no loop iterations.
    let (_, _, built) = laid("B\nWV 0\nWV 1\nWV 2\nwsub 1 2\nU 1\nwadd 3 4\nU 4\nU 20\nwmul 7 5\nwadd 6 8\nread 9\nZ 10\nwadd 0 10\nU 1\nU 0\nT 11 13 14\nT 11 0 12\nU 1\nU 80\nS 10 18\nZ 19\nZ 20\nT 11 17 21\nQ 22:42\nstop 15\nN 16 1\nW 4\nU 101\nS 0 1\nW 4\nW 4\nU 0\nWL 0 3 0 5 4\nWL 0 3 1 5 4\nO 6\nQ 2 ran:6\n");
    let world = evmrun::World::new(&built.linked());
    let run = |n: usize, at: usize, value: u8| {
        let mut data = vec![0; 36 + 32 * n];
        data[35] = n as u8;
        for i in 0..n {
            data[67 + 32*i] = if i == at { value } else { 1 };
        }
        world.profile(&data)
    };
    let (_, empty) = run(0, 0, 0);
    let header = empty.ops["CALLDATALOAD"].1;
    for at in [0, 7, 15, 16] {
        for value in [0, 128] {
            let (out, trace) = run(16, at, value);
            assert_eq!(trace.ops["CALLDATALOAD"].1, header + (at+1).min(16) as u64);
            if at < 16 && value == 128 {
                assert!(out.reverted);
                assert_eq!(out.output, [0x42]);
            } else {
                assert!(out.error.is_none());
                assert_eq!(out.output, U256::from(at).to_be_bytes::<32>());
            }
            if at < 16 {
                assert_eq!(out.gas, run(64, at, value).0.gas);
            }
        }
    }
}

#[test]
fn single_contract_schedules_a_literal_before_the_expression() {
    let (_, _, built) = laid("W 4\nU 7\nwsub 0 1\nO 2\n");
    assert_eq!(count_of(&built.code, 0x90), 0);
    let mut data = [0; 36];
    data[35] = 10;
    assert_eq!(evmrun::World::new(&built.linked()).call(&data).output[31], 3);
}

#[test]
fn bounded_turn_prices_counter_decrements_by_literal_trips() {
    let source = summing(true).replace("U 1\nwsub 1 8", &format!("U {:x}\nwadd 1 8", U256::MAX));
    let pushes = |count: &str, project, turns| {
        let (low, words, _) = laid(&source.replace("U 20", count));
        let opt = Options { runs: 200, turns, project, max_moves: 3, places: 14, array_base: 4096, ..Options::default() };
        let built = emit_with((&low).into(), &words.places, &opt, 0, &[], &[Shape::plain(2)], None,
            &BTreeMap::new(), 128, Variant::default(), None).unwrap();
        count_of(&built.code, 0x7f)
    };
    assert_eq!(pushes("U 1", false, 1), 0);
    assert!(pushes("U 20", false, 1) > 0);
    // Project and standalone layout use the same literal, even with a
    // break. Changing the fallback cannot change either price.
    assert_eq!(pushes("U 20", true, 1), pushes("U 20", false, 1));
    assert_eq!(pushes("U 1", true, 32), 0);
    assert!(pushes("U 20", true, 32) > 0);
}

#[test]
fn nested_focus_prefers_inner_loops_and_skips_function_frames() {
    let (mut low, _, _) = laid(summing(false));
    let mut outer = low.loops[0].clone();
    outer.number = 3;
    outer.body = low.clone();
    low.loops = vec![outer.clone(), outer];
    low.loops[1].count = None;
    low.loops[1].number = 4;
    let mut slots = [usize::MAX; 3];
    focus_loops(&low, &mut slots);
    assert_eq!(slots, [0, 3, usize::MAX]);
}

#[test]
fn strict_search_spends_work_only_in_selected_bodies() {
    use crate::codegen::{worked, HOT_LEFT, HOT_WORK};
    let (low, words, _) = laid(summing(false));
    let remaining = |id| {
        let opt = Options { shapes: false, beam: 3, max_moves: 3, again: 0,
            hot_bodies: [id, usize::MAX, usize::MAX], ..Options::default() };
        worked(|| {
            emit_structured(&low, &words.places, &opt, 0).unwrap();
            HOT_LEFT.with(|left| left.get())
        }).0
    };
    assert_eq!(remaining(1), HOT_WORK);
    assert!(remaining(0) < HOT_WORK);
}

#[test]
fn a_reverse_scan_reuses_only_the_unit_decrement() {
    let text = "B\nWV 0\nWV 1\nU 1\nwsub 1 2\nwadd 0 3\nN 4\nW 4\nW 36\nWL 0 1 0 0\nO 2\n";
    for (source, expected) in [(text.to_string(), 0), (text.replace("U 1", "U 2"), 1)] {
        let (low, words, _) = laid(&source);
        let opt = Options { shapes: false, align_turns: true, fuse_count: true, ..Options::default() };
        let built = emit_structured(&low, &words.places, &opt, 0).unwrap();
        assert_eq!(count_of(&built.code, 0x03), expected);
        assert_eq!(count_of(&built.code, 0x57), 1);
    }
}

#[test]
fn a_turn_is_priced_in_a_layout_at_what_the_kernel_built_in_it_gives() {
    for ends in [false, true] {
        // Arrange: a loop whose turn is a straight line, and one whose
        // turn branches; every layout of its state.
        let (low, words, _) = laid(summing(ends));
        let (opt, none) = (Options::default(), BTreeMap::new());
        let memory = 32 * low.outputs.len().max(low.scratch_without(&[]));
        let all = Shape::all(low.loops[0].init.len());
        let build = |shape: &Shape, scout| emit_with((&low).into(), &words.places, &opt, 0, &[], std::slice::from_ref(shape), None, &none, memory, Variant::default(), scout);

        // Act: a turn priced in each, where the loop lies in the
        // plain build.
        let priced = build(&Shape::plain(low.loops[0].init.len()), Some((0, &all[..]))).ok().expect("the plain build").scores;

        // Assert: the price is the turn of the kernel built so, and
        // some layout has one.
        assert_eq!(priced.len(), all.len());
        assert!(priced.iter().any(|turn| turn.is_some()));
        for (shape, turn) in all.iter().zip(&priced) {
            if let (Some(turn), Ok(built)) = (turn, build(shape, None)) {
                assert_eq!(built.turns[0], *turn);
            }
        }
    }
}

/// A word that is `v * v` where word 0 of the call is not zero, and
/// else where word 0x20 is not; `v + 1` where both are zero: two
/// tests whose taken sides are one value. With `asks`, the kernel
/// requires `v` to be below word 0x60 where either test is taken.
fn two_tests(asks: bool) -> String {
    let value = "W 0\nW 32\nW 64\nU 1\nwmul 2 2\nwadd 2 3\nT 1 4 5\nT 0 4 6\n";
    if asks { format!("{value}W 96\nS 2 8\nT 1 9 3\nT 0 9 10\nO 7\nQ 11\n") } else { format!("{value}O 7\n") }
}

#[test]
fn two_tests_with_one_value_on_their_taken_sides_lead_to_one_block() {
    // Arrange, Act
    let (_, _, built) = laid(&two_tests(false));

    // Assert: the product is computed once, past the first test and
    // not before it, and the second test's taken side goes on into
    // the first's.
    assert_eq!(count_of(&built.code, 0x02), 1);
    assert_eq!(count_of(&built.code, 0x57), 2);
    assert!(first_of(&built.code, 0x57) < first_of(&built.code, 0x02));
    assert_eq!(built.plan.iter().filter(|line| *line == "INTO").count(), 1);
}

#[test]
fn a_requirement_in_a_block_two_tests_lead_to_is_tested_once_at_one_price() {
    // Arrange: the choices of one test laid out as one branch, so
    // that the sides test the requirement.
    let (low, words, _) = laid(&two_tests(true));
    let memory = 32 * low.outputs.len().max(low.scratch_without(&[]));

    // Act
    let built = emit_with((&low).into(), &words.places, &Options::default(), 0, &[], &[], None, &BTreeMap::new(), memory, Variant { together: true, shared: true, settled: true, ..Variant::default() }, None);
    let built = built.map_err(|why| panic!("{why}")).ok().expect("a build");

    // Assert: the comparison and its REVERT lie once in the code,
    // past the first test; the call that fails it has one mark, and
    // the steps say the same gas up to it by either test.
    assert!(built.plan.iter().any(|line| line == "INTO"));
    assert_eq!(built.plan.iter().filter(|line| *line == "INTO").count(), built.plan.iter().filter(|line| *line == "BLOCK").count());
    assert_eq!(count_of(&built.code, 0x11), 1);
    assert_eq!(count_of(&built.code, 0xfd), 1);
    assert!(first_of(&built.code, 0x57) < first_of(&built.code, 0x11));
    assert_eq!(built.marks.iter().filter(|(_, mark)| matches!(mark, Mark::Revert(..))).count(), 1);
    let upto = |steps: &[Step]| steps.iter().find_map(|step| if let Step::Revert { upto, .. } = step { Some(*upto) } else { None });
    let first = built.trace.iter().find_map(|step| match step {
        Step::Fork { taken, other, .. } if upto(taken).is_some() => Some((taken, other)),
        _ => None,
    });
    let Some((taken, other)) = first else { panic!("no branch whose taken side requires") };
    let Some(Step::Fork { taken: block, .. }) = other.last() else { panic!("no second test") };
    assert_eq!(upto(taken), upto(block));
}

#[test]
fn a_test_of_two_that_must_both_hold_leads_to_one_block_where_either_fails() {
    // Arrange: an array of n entries; where word 0x20 is below n
    // and the entry there is word 0x40, that word, and else the
    // square of word 0x60 more than it.
    let text = "W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 32\nS 5 0\naget 4 5\nW 64\nE 7 8\nD 6 9\nW 96\nwmul 11 11\nwadd 12 8\nT 10 8 13\nO 14\nQ 2\n";

    // Act
    let (_, _, built) = laid(text);

    // Assert: the square is computed at one place, which the first
    // test jumps to and the second's taken side goes on into.
    assert_eq!(count_of(&built.code, 0x02), 1);
    assert_eq!(built.plan.iter().filter(|line| *line == "INTO").count(), 1);
    assert_eq!(built.plan.iter().filter(|line| *line == "BLOCK").count(), 1);
}

/// How many of the code's bytes are the opcode, outside what a PUSH
/// carries.
fn count_of(code: &[u8], opcode: u8) -> usize {
    let (mut at, mut count) = (0, 0);
    while at < code.len() {
        count += (code[at] == opcode) as usize;
        at += if (0x60..=0x7f).contains(&code[at]) { code[at] as usize - 0x5e } else { 1 };
    }
    count
}

#[test]
fn consecutive_indices_share_one_scaled_word() {
    let text = "U 20\nU 0\nanew 0 1\nW 4\nU f\nD 3 4\naget 2 5\nU 1\nwadd 5 7\naget 2 8\nwadd 6 9\nO 10\n";
    let (_, _, built) = laid(text);
    assert_eq!(count_of(&built.code, 0x1b), 1);
    assert_eq!(count_of(&built.code, 0x51), 2);
    assert!(built.code.windows(3).any(|w| w == [0x60, 32, 0x01]));
}

#[test]
fn reversed_words_share_the_stores_and_the_hash() {
    let text = "U 4\nU 0\nanew 0 1\naget 2 1\nW 4\nW 36\nkeccak 3 4\nkeccak 4 3\nT 5 6 7\nO 8\n";
    let (_, _, built) = laid(text);
    assert_eq!(count_of(&built.code, 0x20), 1);
    assert_eq!(count_of(&built.code, 0x56), 0);
    assert!(built.code.windows(3).any(|w| w == [0x57, 0x90, 0x5b]));
}

#[test]
fn sibling_tables_are_initialized_separately_in_one_range() {
    let text = "B\nV 0\nK 3 1 0 1 2 3\nA 0 1\nN 2\nB\nV 0\nK 1 1 4 5\nM 0 1\nN 2\nI 4\nW 36\nL 0 1 0 0\nL 1 1 0 2\nO 3\n";
    let (_, _, built) = laid(text);
    assert_eq!(count_of(&built.code, 0x39), 2);
    assert_eq!(built.table_end, 32 * (1 + 4));
}

#[test]
fn a_pass_through_is_live_only_if_observed() {
    let text = "B\nWV 0\nWV 1\nU 1\nwadd 0 2\nN 3 1\nW 4\nW 36\nU 20\nWL 0 2 0 0 1\nWL 0 2 1 0 1\nO 3\n";
    let (mut low, _, _) = laid(text);
    assert!(strip_frames(&mut low));
    assert_eq!(low.loops[0].omitted, [1]);
    let (mut both, _, _) = laid(&text.replace("O 3", "O 3 4"));
    assert!(!strip_frames(&mut both));
}

#[test]
fn literal_reads_copy_one_big_endian_entry_at_each_width() {
    for width in [1usize, 2, 4, 8, 16, 32] {
        // One byte more than the preceding width forces rounding up.
        let last = (U256::ONE << (4 * width)) | U256::ONE;
        let (_, _, built) = laid(&format!("W 4\nalit 1 {last:x}\naget 1 0\nO 2\n"));
        let code = built.linked();
        let data = &code[built.code.len()..];
        assert_eq!(data.len(), 2 * width);
        assert_eq!(&data[..width], &U256::ONE.to_be_bytes::<32>()[32 - width..]);
        assert_eq!(&data[width..], &last.to_be_bytes::<32>()[32 - width..]);
        assert_eq!(count_of(&built.code, 0x39), 1);
        assert_eq!(count_of(&built.code, 0x10), 1);
        assert_eq!(count_of(&built.code, 0x1c), usize::from(width != 32));
    }
}

#[test]
fn external_tables_share_one_pinned_image_and_preserve_zero_suffixes() {
    let (low, words, _) = laid("W 4\nW 36\nalit 1 2\nalit 102 300\naget 2 0\naget 3 1\naget 2 1\nO 4 5 6\n");
    let opt = Options { external_rom: true, ..Options::default() };
    let built = emit_structured(&low, &words.places, &opt, 0).unwrap();
    let code = built.linked();
    assert_eq!(count_of(&code, 0x3c), 3);
    assert_eq!(count_of(&code, 0x39), 0);
    assert_eq!(built.external_rom, [0, 1, 2, 1, 2, 3, 0]);
    let mut world = evmrun::World::new(&code);
    let init = crate::pack::init_code(&built.external_rom).unwrap();
    assert_eq!(world.create(&[0; 32], &init).unwrap().code, built.external_rom);
    for (i, j, expected) in [(0, 1, [1, 0x300, 2]), (2, 0, [0, 0x102, 1]), (255, 2, [0; 3])] {
        let mut input = [0; 68];
        input[35] = i;
        input[67] = j;
        let out = world.call(&input);
        assert_eq!(out.output, expected.map(|x| U256::from(x).to_be_bytes::<32>()).concat());
    }
}

#[test]
fn selector_entries_share_a_literal_and_both_read_from_after_the_code() {
    let (_, _, part) = laid("W 4\nalit 1 2\nU 1\nD 2 0\naget 1 3\nO 4\n");
    assert_eq!(count_of(&part.code, 0x10), 0);
    let n = part.code.len();
    let both = link(part.code.repeat(2), &[(0, &part), (n, &part)]);
    assert_eq!(&both[2*n..], &[1, 2]);
    let at = part.rom[0].1[0];
    for i in [at, n + at] {
        assert_eq!(u16::from_be_bytes([both[i], both[i+1]]) as usize, 2*n);
    }
}

#[test]
fn an_empty_table_needs_no_codecopy_even_with_a_variable_index() {
    let (_, _, built) = laid("W 4\nalit\naget 1 0\nO 2\n");
    assert_eq!(count_of(&built.code, 0x39), 0);
    assert_eq!(built.code, built.linked());
}

#[test]
fn reloaded_turn_words_can_be_reordered_only_with_reachable_swaps() {
    let start: Vec<_> = (0..17).collect();
    let goal: Vec<_> = start.iter().rev().copied().collect();
    let (stack, gas, moves) = restore_order(&start, &goal).unwrap();
    assert_eq!(stack, goal);
    assert_eq!(gas, moves.len() as u32 * 3);
    let mut copy = start;
    for op in moves { copy.swap(16, 16 - (op - 0x8f) as usize); }
    assert_eq!(copy, goal);
    copy.push(17);
    assert!(restore_order(&copy, &(0..18).collect::<Vec<_>>()).is_none());
}

#[test]
fn a_deep_word_comes_up_past_a_few_words_in_memory() {
    // Arrange: 24 words whose deepest two change places, and one that nothing asks for.
    let start: Vec<u32> = (0..25).collect();
    let mut target: Vec<u32> = (0..24).collect();
    target.swap(2, 3);

    // Act
    let (cost, bytes, slots) = dug_out(&start, &target, |i| Some(0x80 + 32 * i)).unwrap();

    // Assert: what the moves do, and only the words above a SWAP's reach in memory.
    let (mut stack, mut memory, mut at, mut gas) = (start.clone(), HashMap::new(), 0, 0);
    let mut pushed = None;
    while at < bytes.len() {
        gas += 3;
        match bytes[at] {
            0x50 => { stack.pop(); gas -= 1; }
            0x60 => { at += 1; pushed = Some(bytes[at]); }
            0x61 => { at += 2; pushed = Some(u8::try_from(u16::from_be_bytes([bytes[at - 1], bytes[at]]) / 32).unwrap()); }
            0x52 => { memory.insert(pushed.take().unwrap(), stack.pop().unwrap()); }
            0x51 => stack.push(memory[&pushed.take().unwrap()]),
            op @ 0x90..=0x9f => { let top = stack.len() - 1; stack.swap(top, top - (op - 0x8f) as usize); }
            op => panic!("{op:#x}"),
        }
        at += 1;
    }
    assert_eq!((&stack, gas), (&target, cost));
    assert_eq!((memory.len(), slots), (5, 5));
    // A word twice, or one that is not there.
    assert!(dug_out(&start, &[1, 1], |i| Some(32 * i)).is_none());
    assert!(dug_out(&start, &[25], |i| Some(32 * i)).is_none());
}

#[test]
fn cycles_place_reachable_words_and_refuse_invalid_targets() {
    let mut start: Vec<_> = (0..6).collect();
    let mut goals = vec![];
    permutations(&mut start, 0, &mut goals);
    for goal in goals {
        let goal: Vec<u32> = goal.into_iter().map(|v| v as u32).collect();
        let (stack, gas, moves) = cycle_order(&[0,1,2,3,4,5], &goal).unwrap();
        assert_eq!(gas, moves.len() as u32 * 3);
        let mut replay = [0,1,2,3,4,5];
        for op in moves { replay.swap(5, 5 - (op - 0x8f) as usize); }
        assert_eq!(stack, goal);
        assert_eq!(replay.as_slice(), goal);
    }
    let mut wide: Vec<_> = (0..18).collect();
    let goal = wide.clone();
    wide[1..].rotate_right(1);
    let (_, gas, _) = cycle_order(&wide, &goal).unwrap();
    assert_eq!(gas, 16 * 3);
    assert!(gas < restore_order(&wide, &goal).unwrap().1);
    wide.swap(0, 1);
    assert!(cycle_order(&wide, &goal).is_none());
    assert!(cycle_order(&[1,1], &[2,1]).is_none());
    assert!(cycle_order(&[1,2], &[1]).is_none());
    assert!(cycle_order(&[0,1,0], &[1,0,0]).is_some());
}

/// n words of the call into an array, and its entry 1 returned.
const FILL: &str = "B\nWV 0\nWV 1\nAV 0\nwsub 0 1\nU 20\nwmul 4 3\nread 5\naset 2 3 6\nAN 7\nN 0\nW 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nXL 0 0 a 0 0 | 4\nU 1\naget 5 6\n";

#[test]
fn literal_entries_fold_the_prefix_and_index_into_the_memory_instruction() {
    let text = "U 9\nU 0\nanew 0 1\nU a\nanew 3 1\nU 3\nW 4\naset 4 5 6\naget 7 5\naget 2 5\nwadd 8 9\nO 10\n";
    let (low, words, _) = laid(text);
    let opt = Options { static_entries: true, places: 16, ..Options::default() };
    let built = emit_structured(&low, &words.places, &opt, 0).unwrap();
    let code = built.linked();
    let base: usize = built.plan[0].strip_prefix("REGIONS ").unwrap().parse().unwrap();
    // Only the second allocation and the sum of the two loads add.
    assert_eq!(count_of(&code, 0x01), 2);
    for (index, opcode) in [(3, 0x51), (12, 0x51), (12, 0x52)] {
        let mut bytes = push_bytes(U256::from(base + 32 * index));
        bytes.push(opcode);
        assert!(code.windows(bytes.len()).any(|w| w == bytes), "{code:02x?}");
    }
}

#[test]
fn zero_offset_store_uses_a_checked_fixed_entry() {
    let (low, words, _) = laid("U 2\nU 0\nanew 0 1\nW 4\naset 2 1 3\nU 1\naget 4 5\nO 6\n");
    let opt = Options { immediate_offsets: true, places: 16, ..Options::default() };
    let built = emit_structured(&low, &words.places, &opt, 0).unwrap();
    let base: usize = built.plan[0].strip_prefix("REGIONS ").unwrap().parse().unwrap();
    let mut store = push_bytes(U256::from(base));
    store.push(0x52);
    let code = built.linked();
    assert!(code.windows(store.len()).any(|w| w == store));
    assert!(!code.windows(2).any(|w| w == [0x5f, 1]));
}

#[test]
fn each_array_base_gets_an_adjacent_literal_without_spill_traffic() {
    for (index, push_add) in [("0", &[0x5f, 1][..]), ("3", &[0x60, 0x60, 1]), ("8", &[0x61, 1, 0, 1])] {
        let text = format!("U 9\nU 0\nanew 0 1\nU a\nanew 3 1\nU {index}\naget 2 5\naget 4 5\nwadd 6 7\nO 8\n");
        let (low, words, _) = laid(&text);
        let opt = Options { immediate_offsets: true, places: 16, ..Options::default() };
        let built = emit_structured(&low, &words.places, &opt, 0).unwrap();
        let code = built.linked();
        assert_eq!(code.windows(push_add.len()).filter(|w| *w == push_add).count(), 2, "{code:02x?}");
        // Only the array loads and the return store remain.
        assert_eq!((count_of(&code, 0x51), count_of(&code, 0x52)), (2, 1));
    }
}

#[test]
fn an_array_lies_past_the_code_s_own_memory_and_word_0_is_kept() {
    // Arrange
    let text = format!("{FILL}O 7\nQ 2\n");

    // Act
    let (_, _, built) = laid(&text);

    // Assert: a store a turn and the read, then the result stored
    // for the return; the array past word 0, its base pushed; and a
    // model that says memory is as long as the call says.
    let code = built.linked();
    assert_eq!((count_of(&code, 0x52), count_of(&code, 0x51)), (2, 1));
    assert!(built.grows && built.memory_end >= 32);
    let base = [0x60, built.memory_end.div_ceil(32) as u8 * 32];
    assert!(code.windows(2).any(|pair| pair == base));
    assert!(built.model().lines().any(|line| line == "grows"));
}

#[test]
fn a_kernel_that_keeps_an_array_hashes_words_past_word_0() {
    // Arrange: the entry and the hash of the count, added.
    let text = format!("{FILL}keccak 0\nwadd 7 8\nO 9\nQ 2\n");
    let source = crate::graph::parse(&text);
    let shared = crate::words::Shared::of(&source.graph, &source.outputs, &source.bodies, &source.requires, true, crate::words::AtOnce::Nowhere).expect("a copy that is laid out");
    let low = crate::lower::lower_structured(&shared.graph, &shared.outputs, &shared.bodies, &shared.requires);
    let words = crate::words::words(&source.graph, &source.outputs, &source.bodies, &source.requires, &source.ran, &shared, &low).unwrap();

    // Act
    let built = emit_structured(&low, &words.places, &Options::default(), 0);

    // Assert: the word hashed is stored at 32 and hashed from there,
    // so that word 0 stays the 0 a read past an array's end finds.
    let built = built.expect("a kernel that is laid out");
    assert!(built.code.windows(5).any(|at| at == [0x60, 0x20, 0x60, 0x20, 0x20]));
}

#[test]
fn a_turn_reloads_parked_state_on_early_exit() {
    // Fourteen words and the counter trigger park() at turn entry.
    // The inner loop adds one until the second word reaches zero.
    let mut text = String::from("B\nWV 0\nU 1\nwadd 0 1\nN 2\nB\n");
    for i in 0..14 { text += &format!("WV {i}\n"); }
    text += "U 1\nWL 0 14 0 0\nZ 1\nT 16 0 15\nwsub 1 14\nT 16 1 18\nstop 16\nN 17 19 2 3 4 5 6 7 8 9 10 11 12 13\n";
    for i in 0..14 { text += &format!("W {}\n", 32*i); }
    text += "U 4\n";
    for i in 0..14 { text += &format!("WL 1 14 {i} 0 1 2 3 4 5 6 7 8 9 10 11 12 13\n"); }
    text += "O 15 16 17 18 19 20 21 22 23 24 25 26 27 28\n";
    let (low, words) = lowered_with_stops(&text, false);
    let opt = Options { keep_spills: true, places: 15, deep_operands: true, bounded_joins: true,
        beam: 1, max_moves: 1, shapes: false, ..Options::default() };
    let built = emit_with((&low).into(), &words.places, &opt, 0, &[], &initial_shapes(&low, &words.places),
        None, &BTreeMap::new(), 0, Variant::default(), None).unwrap();
    let code = built.linked();
    assert!(built.plan.iter().any(|line| line.starts_with("OUT ")));
    // The peeled zero test jumps to the continuing arm. Between JUMPI
    // and its target, OUT reloads all fourteen words and zeros the count.
    let jump = built.marks.iter().find(|(_, m)| matches!(m, Mark::Side(..))).unwrap().0;
    let stays = u16::from_be_bytes([code[jump-2], code[jump-1]]) as usize;
    assert_eq!(count_of(&code[..jump], 0x52), 15);
    assert_eq!(count_of(&code[jump+1..stays], 0x51), 14);
    let world = evmrun::World::new(&code);
    for n in [0, 2] {
        let mut data: Vec<_> = (1..=14).flat_map(|i| U256::from(i).to_be_bytes::<32>()).collect();
        data[63] = n;
        let result = world.call(&data);
        data[31] += n;
        data[63] = 0;
        assert_eq!(result.output, data);
    }
}

fn at_split<T>(low: &Lowered, opt: Options, cache: Option<&arm_cache::Cache>, run: impl FnOnce(Emitter<'_>) -> T) -> T {
    let e = Emitter {
        arm_cache: cache.map(|c| (c, &opt)),
        caches: HashMap::new(),
        here: usize::MAX, asides: HashMap::new(), eves: HashMap::new(), buffers: HashMap::new(), least: BTreeMap::new(), crossed: BTreeSet::new(),
        mended: &[], reloaded: Default::default(), heads: Default::default(), quits: Default::default(), sweeps: false, reads_in: Default::default(), read_at: Default::default(), exits: Default::default(), joins: Default::default(), met: vec![], strays: vec![], adrift: vec![],
        low, opt: &opt, body_opt: opt, functions: &BTreeMap::new(), inner: &[], numbers: &[],
        memory: 0, nested: vec![], keeps_p: false, sites: vec![], rets: vec![], calls: vec![],
        heat: Heat::default(), orient_turns: false, in_body: false, turn: true, focused: false, arrays: false, compact: false, ordered: false, direct_returns: false, return_slot: None,
        failure: None, stubs: Vec::new(), reverts: Vec::new(), minus: None, delayed: HashMap::new(), position: (0..4).collect(), feet: &HashMap::new(), inverse: &HashMap::new(),
        shifts: HashMap::new(), p: 7, ops: vec![vec![]; 4], tables: vec![], shapes: vec![],
        turns: vec![], data: vec![], refs: vec![], region: &[0; 4], within: vec![vec![0, 1, 2, 3]], laid: vec![vec![(0, 3)]], arms: &HashMap::from([(3, (1, 2))]),
        pins: HashSet::new(), offsets: HashMap::new(), pairs: HashMap::new(), paths: vec![], methods: vec![], settling: HashSet::new(), settles: false, whole: Method::default(), forms: &crate::codegen::options::arm_options(&opt), spine: (vec![0], 0),
        required: vec![], asks: HashMap::new(), asked: HashMap::new(), members: &HashMap::from([(3, vec![3])]),
        led: &HashSet::new(), loose: HashSet::new(), together: false, trace: vec![vec![]], loops: vec![],
        first: HashMap::new(), code: vec![], relocs: vec![], fixups: vec![], labels: vec![usize::MAX],
        base: 0, plan: vec![], steps: 0, wit: vec![], order: vec![3], switches: HashMap::new(),
        chained: HashSet::new(), placed: vec![], apart: vec![], aside: vec![], ways: vec![],
        loops_at: vec![], marks: vec![], lead: vec![], sunk: HashMap::new(), left: vec![], shared: HashMap::new(),
        scout: None, scores: vec![], pool: BTreeMap::new(), local: false, under: 0,
        exit: Some(Exit { label: 0, layout: vec![4, 5, 6], names: vec![4, 5, 6], zero: None }),
        leaves: HashMap::from([(3, (true, vec![1, 1, 2]))]),
        mem_top: 1,
        head_slots: 0..0, requested: &[], feedback: vec![], park_from: 64, park_under: 0, park_slots: 1, inner_end: 96,
    };
    run(e)
}

#[test]
fn each_method_rebases_labels_costs_and_reverting_ways_across_dispatches() {
    // Arrange: the same guarded revert after two different prefixes.
    let (mut low, _) = lowered_with_stops("W 0\nW 32\nW 64\nT 0 1 2\nO 3 1 2\n", false);
    let empty = crate::graph::Parts::new(&[], &[]);
    low.ops[1] = LOp::Effect(crate::graph::Effect::Check, empty, None);
    low.ops[2] = LOp::Effect(crate::graph::Effect::Revert, empty, Some(1));
    let cache = arm_cache::Cache::default();
    let run = |prefix: usize, cached: bool, top| {
        let opt = Options { pressure: prefix > 1, bare: prefix > 1, sink: prefix == 1, ..Options::default() };
        at_split(&low, opt, cached.then_some(&cache), |mut e| {
            e.opt = &e.forms[1];
            e.ordered = true;
            e.direct_returns = true;
            e.laid = vec![vec![], vec![(0, 1), (1, 2)]];
            e.within = vec![vec![], vec![1, 2]];
            e.labels = vec![usize::MAX; prefix];
            e.code = vec![0x5b; prefix];
            e.inner_end = prefix * 32;
            e.mem_top = top;
            e.asked.insert(9, prefix);
            e.least.insert(8, prefix);
            let mut join = Join { label: 0, meet: None, after: vec![], costs: vec![7; prefix], into: None };
            let start = LiveState { cost: prefix as u32, ..Default::default() };
            e.method_side(Some(0), 1, start, &mut vec![0; 8], vec![], &mut join, false).unwrap();
            assert_eq!(e.inner_end, prefix * 32);
            assert_eq!(e.least[&8], prefix);
            assert_eq!(e.asked[&9], prefix);
            assert_eq!(e.fixups, [(prefix + 1, prefix)]);
            assert_eq!(e.whole.reverts, [prefix]);
            (e.labels, e.placed, e.paths, join.costs, e.plan, e.code)
        })
    };

    // Act
    run(1, true, 0);
    let second = run(5, true, 0);

    // Assert: a different incoming memory height still requires a layout.
    assert_eq!(cache.counts(), (1, 1));
    assert_eq!(second, run(5, false, 0));
    run(5, true, 2);
    assert_eq!(cache.counts(), (1, 2));
}

#[test]
fn leaving_preserves_both_spill_maps_for_the_continuing_arm() {
    // Seed the state at the split directly. Local scheduling normally
    // drains transient spills before JUMPI, so keep them across segments.
    let (mut low, _) = lowered_with_stops("W 0\nW 32\nW 64\nT 0 1 2\nO 3 1 2\n", false);
    low.ops = vec![LOp::Var(0), LOp::Var(1), LOp::Var(2), LOp::Ite(0, 1, 2)];
    let opt = Options { keep_spills: true, kept_from: 96, places: 15, ..Options::default() };
    at_split(&low, opt, None, check_spill_maps);
}

fn check_spill_maps(mut e: Emitter<'_>) {
    // Both arms return the two inputs alongside the choice. The final
    // read of 2 on the exit frees its slot only on that path.
    let mut need = vec![1, 4, 3, 1, 0, 0, 0, 0];
    let initial = LiveState {
        stack: vec![0], mem: vec![(2, 0)], parked: HashMap::from([(1, 64)]),
        ..Default::default()
    };
    let (at, mut pending) = e.leave(3, vec![], initial, &mut need).unwrap();
    assert_eq!(at.known.get(&0), Some(&false));
    assert_eq!(at.mem, [(2, 0)]);
    assert_eq!(at.parked, HashMap::from([(1, 64)]));
    assert_eq!(need[..4], [0, 1, 2, 1]);
    assert!(e.apart[0].code.windows(3).any(|w| w == [0x60, 96, 0x51]));
    pending.extend(e.arm_end(5, 1));
    pending.extend(e.arm_end(6, 2));
    let _ = e.run(&pending, at, &mut need).unwrap();
    for slot in [64, 96] {
        assert!(e.code.windows(3).any(|w| w == [0x60, slot, 0x51]));
    }

    // An earlier predicate (0) is used at a branch inside a live
    // buffer (2). The jump cannot evict a word into the buffer.
    e.here = 2;
    e.buffers.insert(2, super::super::builder::Buffer {
        start: 1, first: 2, end: 3, base: 128, lead: 0, places: 1,
    });
    let test = e.branch_ops(0, &mut [1]);
    assert_eq!(test[0].buffer(), Some(crate::lower::Beneath { start: 1, places: 1, filled: true }));
    e.here = 3;
    assert_eq!(e.branch_ops(0, &mut [1])[0].buffer(), None);
}

#[test]
fn a_turn_that_stops_and_requires_leaves_and_reverts_inside_the_loop() {
    // Arrange
    let text = summing(true);

    // Act
    let (low, words, built) = laid(text);

    // Assert: the stop and the requirement are tests of the turn, one
    // JUMPI each beside the loop's own, and the model has the revert.
    let body = &low.loops[0].body;
    assert!(body.stop_at.is_some());
    assert_eq!(body.requires.len(), 1);
    let line = |head: &str| built.plan.iter().filter(|line| line.starts_with(head)).count();
    assert_eq!((line("LEAVES stop"), line("REQUIRE"), line("REVERT")), (1, 1, 1));
    assert_eq!(count_of(&built.linked(), 0x57), 3);
    assert_eq!(built.model().lines().filter(|line| line.starts_with("revert")).count(), 1);
    // The kernel of words says the same of its body, and asks the loop.
    let has = |head: &str| words.graph.lines().any(|line| line.starts_with(head));
    assert!(has("stop ") && has("Q ran:"));
    assert!(words.graph.lines().any(|line| line.starts_with("Q ") && line.ends_with(":01")));
    assert!(words.facts.lines().any(|line| line.starts_with("S ")));
}

#[test]
fn straight_turn_keeps_a_reverting_call() {
    let text = "B\nWV 0\nU 1\nwadd 0 1\nQ 0:42\nN 2\n\
                B\nWV 0\nwcall 0 0 0\nQ ran:1\nN 1\n\
                W 4\nW 36\nWL 1 0 0 1\nO 2\nQ ran:2\n";
    let (low, words, built) = laid(text);
    let body = &low.loops[0].body;
    assert!(body.requires.is_empty() && !body.ran.is_empty());
    assert!(layout::needs_turn_layout(body));
    let mut infallible = body.clone();
    infallible.ran.clear();
    assert!(!layout::needs_turn_layout(&infallible));
    assert_eq!(words.graph.lines().filter(|l| l.starts_with("Q ran:")).count(), 2);
    assert!(built.plan.iter().any(|line| line.starts_with("FN ")));
    assert!(built.plan.iter().any(|line| line.starts_with("REVERT")));
    assert_eq!(built.loops_at.len(), 1);
}

#[test]
fn nested_turns_relocate_both_tests_and_the_inner_revert() {
    // The outer turn keeps its own count while the inner adds one
    // per turn, failing at zero. Both Q lines name a loop result.
    let text = "B\nWV 0\nU 1\nwadd 0 1\nQ 0:42\nN 2\n\
                B\nWV 0\nWV 1\nWL 0 1 0 0\nQ ran:2\nN 2 1\n\
                W 4\nW 36\nW 68\nWL 1 0 0 1 2\nO 3\nQ ran:3\n";
    let (_, words, built) = laid(text);
    let code = built.linked();
    assert_eq!(words.graph.lines().filter(|l| l.starts_with("Q ran:")).count(), 2);
    assert_eq!(built.loops_at.len(), 2);
    assert!(built.loops_at.iter().all(|&(pc, gas)| code[pc] == 0x57 && gas > 0));
    let tests: Vec<_> = built.marks.iter().filter(|(_, m)| matches!(m, Mark::Revert(..))).collect();
    assert_eq!(tests.len(), 1);
    assert_eq!(code[tests[0].0], 0x57);
    assert!(tests[0].0 < built.loops_at[0].0 && built.loops_at[0].0 < built.loops_at[1].0);
}

#[test]
fn a_nested_failure_cannot_silently_pass_another_check() {
    use crate::words::{AtOnce, Shared};
    let p = crate::graph::parse("B\nWV 0\nQ 0:42\nN 0\n\
        B\nWV 0\nWL 0 0 0 0\nQ 0:41 ran:1\nN 1\n\
        W 4\nWL 1 0 0 0\nO 1\nQ ran:1\n");
    let copy = Shared::with_stops(&p.graph, &p.outputs, &p.bodies, &p.requires, true, AtOnce::Nowhere, true);
    let copy = copy.unwrap();
    assert_eq!(copy.bodies[1].ran, [(1, 1)]);
}

const SHIFT: &str = "B\nWV 0\nWV 1\nU 0\nU 1\nAV 0\nwsub 0 3\naget 4 5\nS 2 0\nZ 7\nS 1 6\nZ 9\nor 8 10\naset 4 0 6\nZ 11\naite 13 12 4\nT 11 3 2\nT 11 0 5\nstop 15\nAN 14\nN 16 1\nW 0\nU 100000000\nS 0 1\nU 0\nU 1\nS 3 0\nwsub 0 4\nanew 0 3\nW 20\nXL 0 0 a 0 6 8 | 7\naget 9 3\nO 10\nQ 2 5\n";

#[test]
fn a_stop_that_is_an_or_leaves_at_each_side_and_reads_past_the_first() {
    // Arrange: a turn that moves entry j - 1 to entry j and stops
    // where j is 0 or the entry is not above a key; n entries, n
    // above 0, from j = n - 1.
    let text = SHIFT;

    // Act
    let (_, _, built) = laid_with_stops(text, false);

    // Assert: two ways out; before the first only the test of j is
    // made, a single comparison, and the read comes after it.
    let leaves: Vec<&String> = built.plan.iter().filter(|line| line.starts_with("LEAVE ")).collect();
    assert_eq!(leaves.len(), 2);
    let made = |line: &str| line.split(" : ").nth(1).map_or(0, |nodes| nodes.split_whitespace().count());
    assert_eq!(made(leaves[0]), 1);
    assert!(made(leaves[1]) > 2);
    assert_eq!(built.plan.iter().filter(|line| line.starts_with("OUT")).count(), 2);
}

#[test]
fn the_first_stop_replaces_the_counter_and_the_other_still_leaves() {
    // Arrange, Act
    let (_, _, counted) = laid_with_stops(SHIFT, false);
    let (_, words, guarded) = laid(SHIFT);

    // Assert: one fewer conditional jump, an LT at the head instead
    // of the DUP, the other exit still inside the turn.
    assert!(words.facts.lines().any(|line| line.starts_with("BZ ")));
    assert!(guarded.plan.iter().any(|line| line.starts_with("GUARD ")));
    assert_eq!(guarded.plan.iter().filter(|line| line.starts_with("LEAVE ")).count(), 1);
    assert_eq!(count_of(&guarded.linked(), 0x57) + 1, count_of(&counted.linked(), 0x57));
    assert!(guarded.turns[0] < counted.turns[0]);
}

#[test]
fn a_short_count_or_a_stop_that_updates_the_state_keeps_the_counter() {
    // Arrange: the count can be too small, or the first exit
    // changes the key even when j is zero.
    for text in [SHIFT.replace("XL 0 0 a", "XL 0 3 a"), SHIFT.replace("N 16 1", "N 16 3")] {
        // Act
        let (_, _, guarded) = laid(&text);

        // Assert
        assert!(!guarded.plan.iter().any(|line| line.starts_with("GUARD ")));
        assert_eq!(guarded.linked(), laid_with_stops(&text, false).2.linked());
    }
}

#[test]
fn the_stop_replaces_only_a_test_before_which_nothing_can_fail() {
    // Arrange: advance i from zero to n, requiring entry i to be
    // nonzero. A second body requires i itself at the stop.
    let text = "B\nWV 0\nWV 1\nAV 0\nU 1\nS 0 1\nZ 4\naget 2 0\nwadd 0 3\nT 5 0 7\nT 5 3 6\nU 0\nT 5 3 10\nQ 9:01\nstop 11\nAN 2\nN 8 1\nW 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nXL 0 0 w 0 3 0 | 4\nO 5\nQ 2 ran:5\n";

    // Act
    let (_, _, guarded) = laid(text);
    let (_, _, counted) = laid(&text.replace("T 5 3 6", "T 5 0 6"));

    // Assert
    assert!(guarded.plan.iter().any(|line| line.starts_with("GUARD ")));
    assert!(!guarded.plan.iter().any(|line| line.starts_with("LEAVE")));
    assert_eq!(guarded.model().lines().filter(|line| line.starts_with("revert")).count(), 2);
    assert!(!counted.plan.iter().any(|line| line.starts_with("GUARD ")));
}

/// The first place of an opcode in a code, past the data of pushes.
fn first_of(code: &[u8], opcode: u8) -> Option<usize> {
    let mut at = 0;
    while at < code.len() {
        if code[at] == opcode {
            return Some(at);
        }
        at += if (0x60..=0x7f).contains(&code[at]) { code[at] as usize - 0x5e } else { 1 };
    }
    None
}

#[test]
fn a_read_only_its_side_s_test_shows_is_laid_inside_that_side_with_no_test() {
    // Arrange: an array of n entries; a choice on word 0x20 of the
    // call being below n and the entry there being word 0x40.
    let text = "W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\nS 5 0\naget 4 5\nW 40\nE 7 8\nD 6 9\nT 10 8 3\nO 11\nQ 2\n";

    // Act
    let (low, _, built) = laid(text);

    // Assert: the read is held to the test of the index, no product
    // masks its address, and its MLOAD comes after a JUMPI: the
    // branch on the first side of the AND.
    assert_eq!(low.held.len(), 1);
    assert_eq!(count_of(&built.code, 0x02), 0);
    assert_eq!(count_of(&built.code, 0x51), 1);
    assert!(first_of(&built.code, 0x57) < first_of(&built.code, 0x51));
}

#[test]
fn empty_arm_jumps_to_the_join_on_the_unmodified_word() {
    // The bit mask can produce 2. Only the branch choice is reversed.
    let (_, _, built) = laid("W 4\nW 36\nU 2\nD 1 2\nZ 3\nU 3\nwmul 0 5\nT 4 6 0\nO 7\n");
    assert_eq!(count_of(&built.code, 0x15), 0);
    assert_eq!(count_of(&built.code, 0x56), 0);
    assert_eq!(count_of(&built.code, 0x57), 1);
    assert!(built.plan.iter().any(|line| line.trim_end() == "SEG 0 :"));
}

#[test]
fn countdown_reuses_the_word_under_the_loop_state() {
    // A Merkle fold with a root read only after the last turn.
    let body = "B\nWV 0\nWV 1\nread 1\nS 2 0\nT 3 2 0\nT 3 0 2\nkeccak 4 5\nU 20\nwadd 1 7\nN 6 8\n";
    let main = "W 4\nW 36\nW 68\nU 4\nwadd 0 3\nU 20\nwadd 4 5\nread 4\nWL 0 7 0 2 6\nWL 0 7 1 2 6\nE 8 1\nO 10\n";
    let (_, _, built) = laid(&format!("{body}{main}"));
    assert!(built.hoisted());
    assert!(built.code.starts_with(&[0x5f, 0x19]));
    assert_eq!(count_of(&built.code, 0x7f), 0);
}

#[test]
fn an_exclusive_hash_can_pass_a_read_but_not_a_write() {
    use crate::graph::{FGraph, FNode};
    let mut graph = FGraph::default();
    let base = graph.node(FNode::Word(0));
    let len = graph.node(FNode::Word(32));
    let hash = graph.node(FNode::HashMem(base, len));
    let read = graph.node(FNode::MLoad(base));
    let choice = graph.node(FNode::Ite(len, hash, read));
    let mut low = crate::lower::lower_structured(&graph, &[choice, read], &[], &[]);
    let side = |low: &Lowered| {
        let all = reach(low, &[]);
        let (regions, arms) = sides(low, &all, &[vec![low.outputs[0] as usize]], &[]);
        let placed = settled(low, &all, regions, &arms);
        assert_eq!(placed[low.at(hash).unwrap() as usize], 1);
        regions::check_order(low, &all, &placed, &arms)
    };
    side(&low).unwrap();
    low.ops[low.outputs[1] as usize] = LOp::MStore(base, len, base);
    assert!(side(&low).is_err());
}

#[test]
fn arm_load_crosses_only_frames_that_preserve_arrays() {
    use crate::graph::{Body, FGraph, FNode, LoopSpec};
    use MemDomain as M;

    let array = M::ARRAYS | M::ZERO;
    for (leaf, nested, reads, writes) in [
        (FNode::WAdd(0, 0), false, M::NONE, M::NONE),
        (FNode::MLoad(0), false, array, M::NONE),
        (FNode::MStore(0, 0, 0), false, M::NONE, array),
        (FNode::MStore(0, 0, 0), true, M::NONE, array),
        (FNode::Read(0), true, M::CALLDATA, M::NONE),
    ] {
        let mut body = FGraph::default();
        body.node(FNode::WVar(0));
        let out = body.node(leaf);
        let mut bodies = vec![Body::plain(body, vec![out])];
        if nested {
            let mut wrapper = FGraph::default();
            let start = wrapper.node(FNode::WVar(0));
            let inner = LoopSpec { body: 0, count: Some(start), init: vec![start], ainit: vec![] };
            let end = wrapper.loop_out(inner, 0, true);
            bodies.push(Body::plain(wrapper, vec![end]));
        }

        let mut graph = FGraph::default();
        let base = graph.node(FNode::Word(0));
        let cond = graph.node(FNode::Word(32));
        let load = graph.node(FNode::MLoad(base));
        let spec = LoopSpec { body: nested as u32, count: None, init: vec![base], ainit: vec![] };
        let call = graph.loop_out(spec, 0, true);
        let choice = graph.node(FNode::Ite(cond, load, call));
        let low = crate::lower::lower_structured(&graph, &[choice, call], &bodies, &[]);
        let id = low.at(load).unwrap() as usize;
        let [branch, y] = [low.outputs[0] as usize, low.outputs[1] as usize];
        let all = reach(&low, &[]);
        let (regions, arms) = sides(&low, &all, &[vec![branch]], &[]);
        let placed = settled(&low, &all, regions, &arms);
        assert!(id < y && y < branch);
        assert_eq!((placed[id], placed[y]), (1, 0));
        let t = low.op_traits(y);
        assert_eq!(t.cost, CostClass::Call);
        assert!(t.may_trap && !t.speculatable && !t.pure);
        assert_eq!(t.reads, reads | M::PRECOMPILE_SCRATCH);
        assert_eq!(t.writes, writes | M::PRECOMPILE_SCRATCH);
        let order = regions::check_order(&low, &all, &placed, &arms);
        if writes == M::NONE {
            order.unwrap();
        } else {
            assert_eq!(order.unwrap_err(), format!("arm would reorder memory operations {id} and {y}"));
        }
    }
}

#[test]
fn precompile_lanes_move_together_and_stop_at_memory_barriers() {
    use crate::graph::{CallInput, FGraph, FNode, Parts};
    let mut graph = FGraph::default();
    let base = graph.node(FNode::Base(None));
    let len = graph.node(FNode::Word(32));
    let scratch = graph.node(FNode::WAdd(base, len));
    let input = Parts::new(&[base, len], &[(0, 32); 2]);
    let call = |lane| FNode::Pre(2, lane, CallInput::Memory, input, Some((scratch, false)));
    let ok = graph.node(call(1));
    let result = graph.node(call(0));
    let read = graph.node(FNode::MLoad(base));
    let guard = graph.node(FNode::Ite(len, ok, read));
    let value = graph.node(FNode::Ite(len, result, read));
    let mut low = crate::lower::lower_structured(&graph, &[guard, value, read], &[], &[]);
    let sides_of_call = |low: &Lowered, grouped: bool| {
        let all = reach(low, &[]);
        let (a, b) = (low.outputs[0] as usize, low.outputs[1] as usize);
        let groups = if grouped { vec![vec![a, b]] } else { vec![vec![a], vec![b]] };
        let (regions, arms) = sides(low, &all, &groups, &[]);
        let placed = settled(low, &all, regions.clone(), &arms);
        crate::verify_ir::guarded(low, &all, &regions, &placed)?;
        regions::check_order(low, &all, &placed, &arms)?;
        Ok::<_, String>([ok, result].map(|v| placed[low.at(v).unwrap() as usize]))
    };
    assert_eq!(sides_of_call(&low, true).unwrap(), [1, 1]);
    assert!(sides_of_call(&low, false).is_err());
    let (base, len) = (low.at(base).unwrap(), low.at(len).unwrap());
    for barrier in [LOp::MStore(base, len, base), LOp::CdCopy(base, len, base), LOp::Reserve(base, len)] {
        low.ops[low.outputs[2] as usize] = barrier;
        assert!(sides_of_call(&low, true).is_err(), "{barrier:?}");
    }
}

#[test]
fn adjacent_zero_requirements_share_only_empty_failures() {
    let checks = "value\nZ 0\nsize\nU 24\nS 2 3\nZ 4\nW 4\nZ 6\nU 1\nO 8\nQ 1 5 7\n";
    let (_, _, built) = laid(checks);
    assert!(built.plan.iter().any(|line| line.starts_with("BOTH ")));
    assert_eq!(count_of(&built.code, 0xfd), 1);
    assert_eq!(count_of(&built.code, 0x57), 2);
    let (_, _, payload) = laid(&checks.replace("Q 1 ", "Q 1:ab "));
    assert!(!payload.plan.iter().any(|line| line.starts_with("BOTH ")));
    assert_eq!(count_of(&payload.code, 0xfd), 2);
}

#[test]
fn a_held_read_stays_on_its_side_past_a_read_but_not_a_store() {
    // Arrange: only the taken side reads the first entry. The second
    // read, also an output, occurs between that read and the branch.
    use crate::graph::{FGraph, FNode};
    let mut graph = FGraph::default();
    let a = graph.node(FNode::Word(0));
    let b = graph.node(FNode::Word(32));
    let first = graph.node(FNode::MLoad(a));
    let second = graph.node(FNode::MLoad(b));
    let choice = graph.node(FNode::Ite(b, first, second));
    graph.held.insert(first, vec![(b, true)]);
    let mut low = crate::lower::lower_structured(&graph, &[choice, second], &[], &[]);
    let side = |low: &Lowered| {
        let all = reach(low, &[]);
        let (regions, arms) = sides(low, &all, &[vec![low.outputs[0] as usize]], &[]);
        let placed = settled(low, &all, regions, &arms);
        assert_eq!(placed[low.at(first).unwrap() as usize], 1);
        regions::check_order(low, &all, &placed, &arms)
    };

    // Act
    let across_read = side(&low);
    low.ops[low.outputs[1] as usize] = LOp::MStore(b, a, a);
    let across_store = side(&low);

    // Assert
    across_read.unwrap();
    assert!(across_store.is_err());
}

#[test]
fn a_held_read_is_not_laid_where_its_test_is_not_known() {
    // Arrange: the same kernel, lowered, and its one held read said
    // to wait on a test no branch of the code is on.
    use crate::words::{words, AtOnce, Shared};
    let source = crate::graph::parse("W 0\nU 100000000\nS 0 1\nU 0\nanew 0 3\nW 20\nS 5 0\naget 4 5\nW 40\nE 7 8\nD 6 9\nT 10 8 3\nO 11\nQ 2\n");
    let shared = Shared::of(&source.graph, &source.outputs, &source.bodies, &source.requires, true, AtOnce::Nowhere).expect("a copy that is laid out");
    let mut low = crate::lower::lower_structured(&shared.graph, &shared.outputs, &shared.bodies, &shared.requires);
    let words = words(&source.graph, &source.outputs, &source.bodies, &source.requires, &source.ran, &shared, &low).unwrap();
    let other = low.ops.iter().position(|op| matches!(op, LOp::Eq(..))).expect("the second side's test") as u32;
    low.held.values_mut().for_each(|tests| *tests = vec![(other, true)]);

    // Act
    let built = emit_structured(&low, &words.places, &Options::default(), 0);

    // Assert
    assert!(built.is_err_and(|why| why.contains("no test of its index")));
}

#[test]
fn where_a_turn_s_requirement_is_written_does_not_change_its_code() {
    // Arrange: the same turn, what it requires written after what it
    // leaves, as a reader of a function writes it.
    let late = "B\nWV 0\nWV 1\nZ 1\nwadd 0 1\nU 1\nwsub 1 4\nT 2 0 3\nT 2 1 5\nS 3 0\nZ 8\nU 1\nT 2 10 9\nQ 11:01\nstop 2\nN 6 7\nW 4\nW 36\nU 20\nWL 0 2 0 0 1\nO 3\nQ ran:3\n";

    // Act
    let ((_, _, first), (_, _, second)) = (laid(summing(true)), laid(late));

    // Assert
    assert_eq!(first.linked(), second.linked());
}

#[test]
fn a_stop_that_is_a_choice_of_numbers_is_the_test_it_chooses_on() {
    // Arrange: the same turn, its stop 1 where n is 0 and 0 elsewhere.
    let chosen = "B\nWV 0\nWV 1\nZ 1\nwadd 0 1\nS 3 0\nZ 4\nU 1\nT 2 6 5\nU 1\nwsub 1 8\nT 2 0 3\nT 2 1 9\nU 1\nU 0\nT 2 12 13\nQ 7:01\nstop 14\nN 10 11\nW 4\nW 36\nU 20\nWL 0 2 0 0 1\nO 3\nQ ran:3\n";

    // Act
    let ((_, _, first), (_, _, second)) = (laid(summing(true)), laid(chosen));

    // Assert: the choice is never made.
    assert_eq!(first.linked(), second.linked());
}

#[test]
fn a_turn_whose_stop_is_zero_requires_and_has_no_way_out() {
    // Arrange: the turn requires the sum not to wrap and never stops,
    // its stop the number 0, as a `for` with a `throw` alone is read.
    let text = "B\nWV 0\nWV 1\nwadd 0 1\nS 2 0\nZ 3\nU 1\nwsub 1 5\nU 0\nQ 4:01\nstop 7\nN 2 6\nW 4\nW 36\nU 20\nWL 0 2 0 0 1\nO 3\nQ ran:3\n";

    // Act
    let (low, _, built) = laid(text);

    // Assert: the requirement's JUMPI and the loop's, and no exit.
    assert!(low.loops[0].body.stop_at.is_some());
    let line = |head: &str| built.plan.iter().filter(|line| line.starts_with(head)).count();
    assert_eq!((line("LEAVES"), line("REQUIRE"), line("REVERT")), (0, 1, 1));
    assert_eq!(count_of(&built.linked(), 0x57), 2);
}

#[test]
fn a_turn_that_neither_stops_nor_requires_is_laid_out_as_before() {
    // Arrange
    let text = summing(false);

    // Act
    let (low, words, built) = laid(text);

    // Assert: one JUMPI, the loop's, and nothing of a stop anywhere.
    assert!(low.loops[0].body.stop_at.is_none());
    assert!(!built.plan.iter().any(|line| line.starts_with("LEAVES") || line.starts_with("REVERT")));
    assert_eq!(count_of(&built.linked(), 0x57), 1);
    assert!(!words.graph.lines().any(|line| line.starts_with("stop ") || line.starts_with("Q ")));
    assert!(!words.facts.lines().any(|line| line.starts_with("S ") || line.starts_with("Q ")));
}

#[test]
fn a_loop_that_may_fail_and_that_nothing_reads_is_refused() {
    // Arrange: the loop's result is asked to have run and not returned.
    use crate::words::{words, AtOnce, Shared};
    let text = summing(true).replace("O 3\n", "O 0\n");
    let source = crate::graph::parse(&text);
    let shared = Shared::of(&source.graph, &source.outputs, &source.bodies, &source.requires, true, AtOnce::Nowhere).expect("a copy that is laid out");
    let low = crate::lower::lower_structured(&shared.graph, &shared.outputs, &shared.bodies, &shared.requires);

    // Act
    let refused = words(&source.graph, &source.outputs, &source.bodies, &source.requires, &source.ran, &shared, &low);

    // Assert
    assert!(refused.is_err_and(|why| why.contains("nothing reads")));
}

#[test]
fn custom_error_keeps_eight_operands_in_abi_order() {
    // Only the failure path reads the second word, the sum and the constant.
    let (_, _, built) = laid("W 4\nW 36\nU 7\nwadd 1 2\nO 0\nQ 0:00112233:1:3:2:1:3:0:2:1\n");
    let world = evmrun::World::new(&built.linked());
    let mut input = [0u8; 68];
    input[67] = 42;
    let failure = world.call(&input);
    let mut expected = vec![0, 0x11, 0x22, 0x33];
    for word in [42u64, 49, 7, 42, 49, 0, 7, 42] {
        expected.extend(U256::from(word).to_be_bytes::<32>());
    }
    assert!(failure.reverted);
    assert_eq!(failure.output, expected);
    input[35] = 1;
    assert_eq!(world.call(&input).output, input[4..36]);
}

#[test]
fn arbitrary_permutations_use_top_down_memory_beyond_dup16() {
    for n in [21, 32, 64, 255, 1000] {
        let start: Vec<_> = (0..n).collect();
        let mut target = start.clone();
        target.reverse();
        let (_, bytes) = MemoryMap::restack(32, &start, &target, &[], &[]).unwrap();
        let mut code = vec![];
        for &v in &start { code.extend(push_bytes(U256::from(v))); }
        code.extend(bytes);
        // Store from the top, reversing the permutation for inspection.
        for i in 0..n {
            code.extend(push_bytes(U256::from(32 * i)));
            code.push(0x52);
        }
        code.extend(push_bytes(U256::from(32 * n)));
        code.extend([0x5f, 0xf3]);
        let out = evmrun::World::new(&code).call(&[]);
        assert!(out.error.is_none(), "{:?}", out.error);
        let expected: Vec<_> = start.iter().flat_map(|v| U256::from(*v).to_be_bytes::<32>()).collect();
        assert_eq!(out.output, expected);
    }
}

#[test]
fn shared_frames_accept_twenty_four_live_arguments() {
    let n = 24;
    let mut text = String::from("B\n");
    for i in 0..n { text += &format!("WV {i}\n"); }
    let mut sum = 0;
    for i in 1..n {
        text += &format!("wadd {sum} {i}\n");
        sum = n + i - 1;
    }
    text += &format!("N {sum}\n");
    for i in 0..n { text += &format!("W {}\n", i*32); }
    for order in [(0..n).collect::<Vec<_>>(), (0..n).rev().collect()] {
        text += "wcall 0 0";
        for i in order { text += &format!(" {i}"); }
        text += "\n";
    }
    text += &format!("O {n} {}\n", n+1);
    let (_, _, built) = laid(&text);
    let data: Vec<_> = (1..=n).flat_map(|i| U256::from(i).to_be_bytes::<32>()).collect();
    let out = evmrun::World::new(&built.linked()).call(&data);
    assert!(out.error.is_none(), "{:?}", out.error);
    assert_eq!(out.output, U256::from(300).to_be_bytes::<32>().repeat(2));
}

#[test]
fn compact_moves_respects_immediates_and_dup_reach() {
    let mut code = vec![0x62, 0x5f, 0x90, 0x50, 0x60, 7, 0x90, 0x50, 0x90, 0x50];
    assert_eq!(compact_moves(&mut code, 0, true), 6);
    assert_eq!(code, [0x62, 0x5f, 0x90, 0x50, 0x50, 0x50, 0x60, 7]);
    let mut code = vec![0x8d, 0x60, 32, 0x51, 0x90, 0x5f, 0x51, 0x90, 0x5f, 0x51, 0x90];
    assert_eq!(compact_moves(&mut code, 0, true), 6);
    assert_eq!(code, [0x60, 32, 0x51, 0x5f, 0x51, 0x8f, 0x5f, 0x51, 0x90]);
}

#[test]
fn shuffle_preserves_byte_prefix_call_boundary() {
    let mut code = vec![0x8d, 0x91];
    code.extend(super::super::CLAMP_BYTES);
    compact_moves(&mut code, 0, true);
    assert!(code.ends_with(&super::super::CLAMP_BYTES));
}

#[test]
fn mixed_shuffle_preserves_every_slot() {
    let mut code = vec![0x80, 0x5f, 0x5f, 0x5f, 0x5f, 0x60, 0x41,
        0x94, 0x99, 0x95, 0x98, 0x95, 0x97, 0x96, 0x93, 0x95, 0x92, 0x94, 0x91, 0x93, 0x92, 0x90, 0x91];
    let run = |bytes: &[u8]| {
        let mut program: Vec<u8> = (1..=5).flat_map(|v| [0x60, v]).collect();
        program.extend(bytes);
        for i in 0..11 {
            program.extend(push_bytes(U256::from(i * 32)));
            program.push(0x52);
        }
        program.extend([0x61, 1, 96, 0x5f, 0xf3]);
        evmrun::World::new(&program).call(&[])
    };
    let before = run(&code);
    let saved = compact_moves(&mut code, 0, true);
    let after = run(&code);
    assert!(saved > 0);
    assert_eq!(after.error, None);
    assert_eq!(after.output.len(), 352);
    assert_eq!(before.output, after.output);
    assert_eq!(before.gas, after.gas + u64::from(saved));
}

#[test]
fn local_product_and_flag_reuse_ends_at_a_choice() {
    let p = crate::graph::parse("W 4\nU 3e5\nwmul 0 1\nE 0 2\nW 4\nU 3e5\nwmul 4 5\nE 4 6\nT 3 2 7\nW 4\nU 3e5\nwmul 9 10\nO 8 11\n");
    let (_, map) = p.graph.local_words();
    assert_eq!(map[2], map[6]);
    assert_eq!(map[3], map[7]);
    assert_ne!(map[2], map[11]);
}

#[test]
fn repeated_guarded_requirements_share_one_dispatch_and_keep_failure_order() {
    // More guards than reachable stack slots, all distinct products.
    let mut text = String::from("W 0\nZ 0\nU 1\nU 0\nW 32\n");
    let mut asks = String::from("Q");
    for i in 0..24 {
        let n = 5 + 4 * i;
        text += &format!("U {:x}\nwmul 4 {n}\nS 3 {}\nT 1 2 {}\n", i + 2, n + 1, n + 2);
        asks += &format!(" {}:{:02x}", n + 3, i + 1);
    }
    text += &format!("T 1 2 98\nO 101\n{asks}\n");
    let (_, _, built) = laid(&text);
    let world = evmrun::World::new(&built.linked());
    let (out, trace) = world.profile(&[]);
    assert_eq!(out.output, U256::ONE.to_be_bytes::<32>());
    assert_eq!(trace.ops["JUMPI"].1, 1);
    assert!(!trace.ops.contains_key("MUL"));
    let mut data = [0; 64];
    data[31] = 1;
    let fail = world.call(&data);
    assert!(fail.reverted);
    assert_eq!(fail.output, [1]);
    data[32] = 0x40; // The first zero product is 4 * 2^254.
    assert_eq!(world.call(&data).output, [3]);
    data[32] = 0;
    data[63] = 1;
    assert_eq!(world.call(&data).output, U256::from(25).to_be_bytes::<32>());
}

#[test]
fn grouping_cannot_delay_a_requirement_past_the_next_array_base() {
    // Keep the two allocations live across choices on the same test.
    // The real dynamic-length case is covered by c10/tails.
    let text = "W 0\nW 4\nU 9\nS 1 2\nU 1\nT 0 3 4\nU 0\nanew 2 6\nU a\nanew 8 6\naget 9 6\naget 7 6\nwadd 10 11\nT 0 12 6\nO 13\nQ 5\n";
    let (low, _, _) = laid(text);
    let all = reach(&low, &[]);
    let choices: Vec<_> = low.ops.iter().enumerate()
        .filter_map(|(i, op)| matches!(op, LOp::Ite(..)).then_some(vec![i])).collect();
    assert_eq!(choices.len(), 2);
    assert!(low.ops[choices[0][0]..choices[1][0]].iter().any(|op| matches!(op, LOp::Base(Some(_)))));
    assert_eq!(grouped(&low, &all, choices.clone()), Some(choices));
}

#[test]
fn discard_dead_slots_before_pushing_a_literal() {
    for n in 1..=16 {
        for push in [vec![0x5f], vec![0x61, 0x92, 0x50]] {
            let mut code = push.clone();
            code.push(0x8f + n as u8);
            code.extend(vec![0x50; n]);
            assert_eq!(compact_moves(&mut code, 0, true), 3);
            assert_eq!(code, [vec![0x50; n], push].concat());
        }
    }
    for mut code in [vec![0x5f, 0x92, 0x50, 0x50], vec![0x60, 0x92, 0x50, 0x50, 0x50]] {
        let original = code.clone();
        assert_eq!(compact_moves(&mut code, 0, true), 0);
        assert_eq!(code, original);
    }
}

#[test]
fn calldata_size_tracks_the_original_slot_across_moves() {
    let mut code = [0x60, 0xa4, 0x81, 0x10];
    assert_eq!(super::moves::repeat_size(&mut code, 1), (1, Some(2)));
    assert_eq!(code, [0x60, 0xa4, 0x36, 0x10]);
    assert_eq!(moves::repeat_size(&mut [0x15], 1), (0, None));
    assert_eq!(moves::repeat_size(&mut [0x15], 2), (0, Some(2)));
    let mut quotient = vec![0x60, 4, 0x36, 0x03, 0x60, 32, 0x90, 0x04];
    assert_eq!(early_literals(&mut quotient, 0), 3);
    assert_eq!(quotient, [0x60, 32, 0x60, 4, 0x36, 0x03, 0x04]);
    let mut sub = [0x81, 0x03];
    assert_eq!(moves::repeat_size(&mut sub, 2), (1, None));
    assert_eq!(sub, [0x36, 0x03]);
    let mut code = [0x60, 0x80, 0x90, 0x80, 0x81, 0x5b, 0x82];
    assert_eq!(super::moves::repeat_size(&mut code, 1), (2, None));
    assert_eq!(code, [0x60, 0x80, 0x90, 0x36, 0x36, 0x5b, 0x82]);
}

#[test]
fn stack_conventions_preserve_argument_and_result_order_at_each_call() {
    let text = "B\nWV 0\nWV 1\nWV 2\nwsub 0 1\nwadd 1 2\nN 3 4\nW 0\nU 3\nU 2\nwcall 0 0 0 1 2\nwcall 0 1 0 1 2\nwcall 0 0 3 2 4\nwcall 0 1 3 2 4\nO 3 4 5 6\n";
    let (low, words, _) = laid(text);
    for frame_order in [1, 2, 3, 4] {
        let opt = Options { frame_order, ..Options::default() };
        let built = emit_structured(&low, &words.places, &opt, 0).unwrap();
        assert!(built.plan.iter().any(|l| l.ends_with(&format!(" ORDER {frame_order}"))));
        let out = evmrun::World::new(&built.linked()).call(&U256::from(12).to_be_bytes::<32>());
        assert_eq!(out.error, None);
        let expected = [9, 5, 7, 7].map(|x| U256::from(x).to_be_bytes::<32>()).concat();
        assert_eq!(out.output, expected);
    }
}

#[test]
fn resident_word_needs_just_one_byte_store_at_any_offset() {
    let (low, _, _) = laid("U 0\nU ab\nhash 0:0:32\nhash 1:0:32\nO 2 3\n");
    let parts = |words: &[u32], cuts: &[(u8,u8)]| crate::graph::Parts::new(words, cuts);
    for i in 0..32 {
        let mut b = Builder::new(&low, &Options::default());
        let mut ops = vec![];
        b.hash_of(2, parts(&[0], &[(0, 32)]), None, &mut ops).unwrap();
        ops.clear();
        let changed = parts(&[0,1,0], &[(0,i), (31,1), (i+1,31-i)]);
        b.hash_of(3, changed, None, &mut ops).unwrap();
        assert_eq!(ops.len(), 2, "byte {i}");
        assert_eq!(ops[0].tail, [0x53]);
        assert_eq!(ops[0].imms.last(), Some(&U256::from(i)));
        ops.clear();
        b.hash_of(3, changed, None, &mut ops).unwrap();
        assert_eq!(ops.len(), 1);
        assert_eq!(ops[0].tail.last(), Some(&0x20));
    }
}

#[test]
fn scratch_residency_ends_at_aliasing_writes() {
    use crate::graph::{CallInput, Parts};
    let (mut low, _, _) = laid("W 0\nW 32\nhash 0:0:32\nhash 1:0:32\nO 2 3\n");
    let parts = Parts::new(&[0], &[(0, 32)]);
    for write in [
        LOp::MStore(0, 1, 0),
        LOp::CdCopy(0, 1, 0),
        LOp::MemCopy(0, 1, 0),
        LOp::Pre(2, 1, CallInput::Words, parts, (0, false)),
    ] {
        low.ops[3] = write;
        let mut b = Builder::new(&low, &Options::default());
        let mut ops = vec![];
        b.hash_of(2, parts, None, &mut ops).unwrap();
        b.node(3, &mut ops).unwrap();
        ops.clear();
        b.hash_of(2, parts, None, &mut ops).unwrap();
        assert_eq!(ops[0].tail, [0x52], "{write:?}");
    }
}

#[test]
fn wide_turn_competes_with_lazy_spills() {
    // Hold all products until the first is out of DUP reach.
    let n = 26;
    let mut text = String::from("B\nWV 0\n");
    for i in 0..n {
        text += &format!("U {:x}\nwmul 0 {}\n", i + 2, 2*i + 1);
    }
    let mut sum = 2;
    for i in (2..=n).rev() {
        text += &format!("wadd {sum} {}\n", 2*i);
        sum = 3*n - i + 1;
    }
    text += &format!("N {sum}\nW 0\nU 2\nWL 0 1 0 0\nO 2\n");
    let (low, words) = lowered_with_stops(&text, true);
    let opt = Options { hot: true, turns: 2, beam: 3, max_moves: 3, shapes: false, ..Options::default() };
    let build = |places| {
        let trial = Options { places, deep_operands: places > 0, bounded_joins: places > 0, ..opt };
        emit_structured(&low, &words.places, &trial, 0).unwrap()
    };
    let auto = build(0);
    let lazy = build(32);
    assert!(auto.notes.iter().any(|note| note.contains("local memory after")));
    assert!(lazy.prefer(&build(15), &opt) && lazy.prefer(&build(16), &opt));
    assert_eq!(auto.linked(), lazy.linked());
    let out = evmrun::World::new(&auto.linked()).call(&U256::ONE.to_be_bytes::<32>());
    assert_eq!(out.output, U256::from(377 * 377).to_be_bytes::<32>());
}

#[test]
fn guarded_counted_loops_refuse_outside_layout() {
    for (count, require) in [("W 32", ""), ("U 1", "Q 0:ab\n")] {
        let text = format!("B\nWV 0\nU 1\nwadd 0 1\n{require}N 2\nW 0\n{count}\nU 0\nWL 0 1 0 2\nT 0 3 2\nO 4\n");
        let (low, words) = lowered_with_stops(&text, true);
        let build = |outside| emit_with((&low).into(), &words.places, &Options::default(), 0, &[],
            &[Shape::plain(1)], None, &BTreeMap::new(), 128, Variant { outside, ..Variant::default() }, None);
        assert!(build(true).err().unwrap().to_string().contains("speculate guarded loop"));
        let world = evmrun::World::new(&build(false).unwrap().linked());
        let mut data = [0; 64];
        data[62] = 255;
        let out = world.call(&data);
        assert!(out.error.is_none() && !out.reverted && out.gas < 3000);
        assert_eq!(out.output, [0; 32]);
        data[31] = 1;
        data[62] = 0;
        data[63] = 3;
        let out = world.call(&data);
        if require.is_empty() {
            assert_eq!(out.output, U256::from(3).to_be_bytes::<32>());
        } else {
            assert!(out.reverted);
            assert_eq!(out.output, [0xab]);
        }
    }
}

#[test]
fn switches_only_duplicate_constant_cost_computations() {
    let (mut low, _) = lowered_with_stops("W 0\nO 0\n", true);
    low.ops = vec![LOp::Word(0), LOp::Num(U256::ZERO), LOp::Num(U256::ONE),
        LOp::Eq(0, 1), LOp::WAdd(0, 2), LOp::Eq(0, 2), LOp::Ite(5, 4, 1), LOp::Ite(3, 2, 6)];
    let arms = HashMap::from([(7, (1, 2)), (6, (3, 4))]);
    let switches = |low: &Lowered| find_switches(low, &[0, 0, 0, 0, 2, 2, 2, 0], &arms, &[1; 8]).0;
    assert_eq!(switches(&low)[&7].before, [(4, 0)]);
    for op in [LOp::WExp(0, 2), LOp::MLoad(0), LOp::Reserve(0, 2),
        LOp::Slice(0, 2, 0, None), LOp::HashMem(0, 2), LOp::Rom(0, 2, false, 0)] {
        low.ops[4] = op;
        assert!(switches(&low).is_empty(), "{op:?}");
    }
}

#[test]
fn guarded_effects_ignore_barriers_in_their_own_or_sibling_arms() {
    use crate::graph::{CallInput, Parts};
    let (mut low, _) = lowered_with_stops("W 0\nO 0\n", true);
    let parts = Parts::new(&[0], &[(0, 32)]);
    let arms = HashMap::from([(4, (1, 2)), (5, (3, 4))]);
    for first in [LOp::HashMem(0, 0), LOp::Pre(2, 0, CallInput::Words, parts, (0, false))] {
        for second in [LOp::Hash(1, [0; 4]), LOp::Reserve(0, 0), LOp::Slice(0, 0, 0, None), LOp::LoopOut(0, 0)] {
            low.ops = vec![LOp::Word(0), first, second, LOp::Num(U256::ZERO), LOp::Ite(0, 1, 3), LOp::Ite(0, 4, 3)];
            for side in [1, 2, 4] {
                let origin = [0, 1, side, 0, 3, 0];
                regions::check_order(&low, &[true; 6], &origin, &arms).unwrap();
                let mut bad = origin;
                bad[1] = 0;
                assert!(crate::verify_ir::guarded(&low, &[true; 6], &origin, &bad).is_err());
            }
        }
    }
}

#[test]
fn an_ordered_return_can_select_between_word_digests() {
    let (_, _, built) = laid("W 0\nW 32\nhash 0:0:32 1:0:32\nhash 1:0:32 0:0:32\nZ 0\nT 4 2 3\neffect Return - 5\nO 6\n");
    let world = evmrun::World::new(&built.linked());
    for flag in [0, 1] {
        let mut data = [0; 64];
        data[31] = flag;
        data[63] = 7;
        let answer = world.call(&data);
        if flag != 0 { data.rotate_left(32); }
        assert_eq!(answer.output, evmrun::keccak(&data));
    }
}

#[test]
fn hash_exchange_does_not_eagerly_evaluate_a_dynamic_arm() {
    let (_, _, built) = laid("W 0\nW 32\nZ 0\nwexp 1 1\nU 0\nT 2 3 1\nT 2 1 4\nkeccak 5 6\nO 7\n");
    let world = evmrun::World::new(&built.linked());
    for flag in [0, 1] {
        let mut data = [0; 64];
        data[31] = flag;
        data[63] = 3;
        let (out, trace) = world.profile(&data);
        assert_eq!(trace.ops.get("EXP").map_or(0, |v| v.1), u64::from(flag == 0));
        let mut bytes = [0; 64];
        (bytes[31], bytes[63]) = if flag == 0 { (27, 3) } else { (3, 0) };
        assert_eq!(out.output, evmrun::keccak(&bytes));
    }
}

#[test]
fn removed_edges_match_full_reachability() {
    // Arrange: 200 kernels of choices and products of what comes before, by a
    // generator of 48 bits.
    let (mut low, _) = lowered_with_stops("W 0\nW 32\nW 64\nT 0 1 2\nO 3 1 2\n", false);
    let mut seed = 7u64;
    let mut next = |below: usize| {
        seed = seed.wrapping_mul(0x5_deec_e66d).wrapping_add(11) & ((1 << 48) - 1);
        (seed >> 20) as usize % below
    };
    let mut lost = 0;
    for round in 0..200 {
        let n = 8 + next(40);
        low.ops = (0..3).map(LOp::Var).collect();
        while low.ops.len() < n {
            let [a, b, c] = [0; 3].map(|_| (low.ops.len() - 1 - next(low.ops.len().min(9))) as u32);
            low.ops.push(if next(3) == 0 { LOp::WMul(a, b) } else { LOp::Ite(a, b, c) });
        }
        low.outputs = vec![n as u32 - 1, next(n) as u32];
        let all = reach(&low, &[]);
        let choices: Vec<usize> = (0..n).filter(|&id| matches!(low.ops[id], LOp::Ite(..))).collect();
        let mut reads = regions::Reads::of(&low, &all);
        for _ in 0..20 {
            let taken = next(2) == 0;
            let mut skip: Vec<(usize, bool)> = (0..1 + next(3)).filter(|_| !choices.is_empty()).map(|_| (choices[next(choices.len())], taken)).collect();
            skip.sort_unstable();
            skip.dedup();

            // Act
            let found = reads.lost(&all, &skip);

            // Assert
            let without = reach(&low, &skip);
            assert_eq!(found, (0..n).filter(|&id| all[id] && !without[id]).collect::<Vec<_>>(), "round {round}, without {skip:?}");
            lost += found.len();
        }
    }
    assert!(lost > 1000, "{lost}");
}

#[test]
fn repeated_choices_cannot_hide_a_common_guard() {
    let (low, _) = lowered_with_stops("W 0\nW 32\nwexp 1 1\nU 0\nU 1\nT 0 2 3\nT 0 2 4\nO 5 6\n", true);
    let all = reach(&low, &[]);
    let ids: Vec<_> = low.outputs.iter().map(|&id| id as usize).collect();
    let check = |groups: Vec<Vec<usize>>| {
        let (region, arms) = sides(&low, &all, &groups, &[]);
        regions::check_shared_guards(&low, &all, &groups, &region, &arms)
    };
    assert!(check(vec![vec![ids[0]], vec![ids[1]]]).is_err());
    check(vec![ids]).unwrap();
    let (_, _, built) = laid("W 0\nW 32\nwexp 1 1\nU 0\nU 1\nT 0 2 3\nT 0 2 4\nO 5 6\n");
    let (out, trace) = evmrun::World::new(&built.linked()).profile(&[]);
    assert_eq!(out.output, [U256::ZERO.to_be_bytes::<32>(), U256::ONE.to_be_bytes::<32>()].concat());
    assert!(!trace.ops.contains_key("EXP"));
}

#[test]
fn array_join_operand_shuffle_is_part_of_the_proof() {
    let mut code = vec![0x60, 3, 0x81, 0x60, 2];
    code.extend(super::super::ARRAY_SELECT);
    let original = code.clone();
    assert_eq!(early_literals(&mut code, 0), 0);
    assert_eq!(code, original);
}

#[test]
fn hash_prologue_requires_all_arms_to_use_the_store() {
    use crate::graph::Parts;
    let (mut low, _) = lowered_with_stops("W 0\nO 0\n", true);
    let hash = LOp::HashOf(Parts::new(&[0], &[(0, 32)]));
    low.ops = vec![LOp::Word(0), hash, hash, hash, LOp::Ite(0, 1, 2), LOp::Ite(0, 4, 3)];
    let arms = HashMap::from([(4, (1, 2)), (5, (3, 4))]);
    let staged = |low: &Lowered| parts_ahead(low, &[0, 1, 2, 4, 3, 0], &arms, &[], false);
    assert_eq!(staged(&low), [(0, 0)]);
    low.ops[3] = LOp::WAdd(0, 0);
    assert!(staged(&low).is_empty());
}

#[test]
fn a_physical_invocation_has_one_site_even_with_an_unused_first_lane() {
    let (mut low, _) = lowered_with_stops("W 0\nO 0\n", true);
    low.ops = vec![LOp::Word(0), LOp::LoopOut(0, 0), LOp::LoopOut(0, 1), LOp::Ite(0, 2, 0)];
    let origin = [0, 0, 1, 0];
    let live = [true, false, true, true];
    let check = |placed: &[usize]| crate::verify_ir::guarded(&low, &live, &origin, placed);
    assert!(check(&origin).is_err());
    assert!(check(&[0; 4]).is_err());
    check(&[0, 1, 1, 0]).unwrap();
    // With both lanes live, two individually valid guards still cannot
    // split the invocation into two different execution sites.
    assert!(crate::verify_ir::guarded(&low, &[true; 4], &origin, &origin).is_err());
}

#[test]
fn deep_custom_error_stages_spills_before_overwriting_abi_slots() {
    let mut text = (0..24).map(|i| format!("W {}\n", 32*i)).collect::<String>();
    for i in 1..24 { text.push_str(&format!("wadd {} {i}\n", if i == 1 { 0 } else { 22+i })); }
    text.push_str("U 114\nE 46 47\nO");
    for i in 0..24 { text.push_str(&format!(" {i}")); }
    text.push_str("\nQ 48:11223344");
    let args = [1, 22, 5, 2, 17, 0, 1, 9];
    for i in &args { text.push_str(&format!(":{i}")); }
    let (low, words) = lowered_with_stops(&text, false);
    for places in [0, 14, 32] {
        let opt = Options { places, beam: 2, max_moves: 2, ..Options::default() };
        let built = emit_structured(&low, &words.places, &opt, 0).unwrap();
        let world = evmrun::World::new(&built.linked());
        let input = (0..24).flat_map(|i| U256::from(i).to_be_bytes::<32>()).collect::<Vec<_>>();
        let mut input = input;
        input[31] = 1;
        let out = world.call(&input);
        assert!(out.reverted);
        let mut expected = vec![0x11, 0x22, 0x33, 0x44];
        for &i in &args { expected.extend(&input[32*i..32*i+32]); }
        assert_eq!(out.output, expected);
        input[31] = 0;
        assert_eq!(world.call(&input).output, input);
    }
}

#[test]
fn switch_preserves_a_user_push32_even_when_it_matches_the_old_marker() {
    let mut graph = String::from("W 0\n");
    for i in 0..7 {
        graph += &format!("U {i}\nE 0 {}\nU {:x}\n", 3*i + 1, i + 10);
    }
    graph += "U 63\n";
    for i in (0..7).rev() {
        graph += &format!("T {} {} {}\n", 3*i + 2, 3*i + 3, 28-i);
    }
    graph += &format!("U {}\nO 30 29\n", "a5".repeat(32));
    let (_, _, built) = laid(&graph);
    assert!(built.relocs.iter().any(|r| r.kind == RelocKind::SwitchTable));
    assert!(built.plan.iter().any(|s| s.starts_with("WAYS ")));
    let world = evmrun::World::new(&built.linked());
    for i in [0, 3, 6, 35] {
        let out = world.call(&U256::from(i).to_be_bytes::<32>());
        assert_eq!(&out.output[..32], &[0xa5; 32]);
        assert_eq!(out.output[63], if i < 7 { i + 10 } else { 99 });
    }
}

#[test]
fn relocations_link_copy_pack_and_table_without_scanning_literals() {
    let text = "U 3\nU 7\nanew 0 1\nW 0\nharr 2 3 0 1\nalit 1 2\naget 5 3\nO 4 6\n";
    let (_, _, built) = laid(text);
    let code = built.linked();
    for kind in [RelocKind::CallCopy, RelocKind::CopyWords, RelocKind::PackLow, RelocKind::RomTable(0)] {
        let r = built.relocs.iter().find(|r| r.kind == kind).unwrap_or_else(|| panic!("missing {kind:?}"));
        for (site, target) in rom::jumps(kind) {
            let at = r.at + site;
            assert_eq!(u16::from_be_bytes([code[at], code[at+1]]) as usize, r.at + target);
            assert_eq!(code[r.at + target], 0x5b);
        }
    }
    let world = evmrun::World::new(&code);
    for i in 0..=3 {
        let out = world.call(&U256::from(i).to_be_bytes::<32>());
        assert!(out.error.is_none(), "{:?}", out.error);
        assert_eq!(&out.output[..32], evmrun::keccak(&vec![7; 3-i]).as_slice());
        assert_eq!(out.output[63] as usize, if i < 2 { i + 1 } else { 0 });
    }
    assert!(try_link(vec![0; 65536], &[(0, &built)]).is_err());
}

#[test]
fn overflowing_copy_entry_and_hash_cycles_are_errors() {
    let (low, _, mut part) = laid("W 0\nW 32\nO 0 1\n");
    part.code = CALL_COPY.to_vec();
    part.relocs = vec![RelocSite { at: 0, len: CALL_COPY.len(), frame: 0, kind: RelocKind::CallCopy }];
    assert!(link_rom(&mut part, vec![], 65528, false).unwrap_err().contains("entry"));
    assert_eq!(part.code, CALL_COPY);
    assert!(push2(65536).is_err());
    let opt = Options::default();
    let mut b = Builder::new(&low, &opt);
    let cuts = Parts::new(&[0,1], &[(0,16), (16,16)]);
    assert!(b.hash_of(2, cuts, None, &mut vec![]).unwrap_err().contains("run over"));
}

#[test]
fn transient_spills_follow_the_live_parking_prefix() {
    // The input words survive the loop. Reload them to compute the
    // return vector, leaving transient storage immediately above them.
    let mut text = String::from("B\nWV 0\nU 1\nwadd 0 1\nN 2\n");
    for i in 0..24 { text += &format!("W {}\n", 32*i); }
    text += "U 2\nWL 0 24 0 0\nO 25";
    for i in 0..24 { text += &format!(" {i}"); }
    let (low, words) = lowered_with_stops(&text, true);
    let opt = Options { keep_spills: true, places: 15, deep_operands: true, bounded_joins: true,
        beam: 1, max_moves: 1, shapes: false, ..Options::default() };
    let shapes = initial_shapes(&low, &words.places);
    let build = |slots| {
        let built = layout::emit_laid_as((&low).into(), &words.places, &opt, 0, &[], &shapes, None,
            &BTreeMap::new(), 0, Variant::default(), None, None, slots).unwrap();
        let Laid::Whole(built) = built else { unreachable!() };
        built
    };
    let fixed = build(Some(128));
    let sized = build(None);
    let data: Vec<_> = (1..=24).flat_map(|i| U256::from(i).to_be_bytes::<32>()).collect();
    let run = |b: &Structured| evmrun::World::new(&b.linked()).call(&data);
    let (before, after) = (run(&fixed), run(&sized));
    assert_eq!(before.output, after.output);
    assert_eq!(after.output, [U256::from(3).to_be_bytes::<32>().to_vec(), data].concat());
    eprintln!("parking top {} -> {}, memory gas {} -> {}, revm {} -> {}", fixed.top, sized.top, fixed.memory, sized.memory, before.gas, after.gas);
    assert!(sized.memory < fixed.memory && after.gas < before.gas);
    assert_eq!(before.gas - after.gas, fixed.memory - sized.memory);
    assert_eq!(sized.linked(), build(Some(24)).linked());
}

#[test]
fn malformed_layout_inputs_return_errors() {
    let (mut low, words) = lowered_with_stops("W 0\nW 32\nO 0 1\n", false);
    let opt = Options::default();
    let extreme = Options { turns: u64::MAX, ..opt };
    assert!(emit_structured(&low, &words.places, &extreme, 0).is_err());
    let bad = Period { start: 0, len: 1, reps: 2, carried: vec![(0, usize::MAX)] };
    assert!(emit(&low, Some(&bad), &opt).is_err());
    low.outputs.push(u32::MAX);
    assert!(emit(&low, None, &opt).is_err());
    assert!(emit_fragment(&low, &[], &opt).is_err());
    assert!(emit_structured(&low, &words.places, &opt, 0).is_err());
    let mut state = State { stack: vec![], mem: vec![(1, 0)], top: 1, below: 0, cost: 0, code: None };
    assert!(finish_spills(&mut state, &mut vec![], &mut vec![], usize::MAX, 32, 32, 0).is_err());
}

#[test]
fn switch_prefix_skips_only_scalar_arms_and_needs_two_hashes() {
    let hash = |last| LOp::HashOf(Parts::new(&[0, last], &[(0, 20), (0, 20)]));
    let staged = |extra, other| {
        let graph = crate::graph::FGraph::over(U256::from(17));
        let mut low = crate::lower::lower(&graph, &[], None, false);
        low.ops = vec![LOp::Var(0), LOp::Var(1), extra, hash(1), other, LOp::Ite(0, 2, 3)];
        low.word = vec![true; 6];
        let sw = Switch { sel: 0, links: vec![(5, 0, 1), (5, 1, 2)],
            default: 3, table: 0, before: vec![] };
        let mut b = Builder::new(&low, &Options::default());
        let mut made = Vec::new();
        regions::switch_prefix(&mut b, &sw, &[0,1,2,3,4,5], &[0,0,1,2,3,0], &mut made);
        made.into_iter().map(|op| op.tail).collect::<Vec<_>>()
    };
    assert_eq!(staged(LOp::WAdd(0, 1), hash(0)), [vec![0x52]]);
    assert!(staged(LOp::MLoad(0), hash(0)).is_empty());
    assert!(staged(LOp::MStore(0, 1, 0), hash(0)).is_empty());
    assert!(staged(LOp::Ite(0, 0, 1), hash(0)).is_empty());
    let different_word = LOp::HashOf(Parts::new(&[1, 0], &[(0, 20), (0, 20)]));
    let different_cut = LOp::HashOf(Parts::new(&[0, 1], &[(0, 20), (0, 21)]));
    assert!(staged(LOp::WAdd(0, 1), different_word).is_empty());
    assert!(staged(LOp::WAdd(0, 1), different_cut).is_empty());
    assert!(staged(LOp::WAdd(0, 1), LOp::Var(2)).is_empty());
}

#[test]
fn empty_cases_join_paired_full_stride_hash_cascades() {
    // Both selectors precede the first switch. Each shift also witnesses
    // the preceding stride, with the last witness kept live as an output.
    let mut lines: Vec<String> = ["W 0", "W 32", "W 64", "W 96", "U fc", "shrby 4 0",
        "U f", "D 5 6", "U f8", "shrby 8 0", "D 9 6", "U f4", "shrby 11 0", "W 128"]
        .map(String::from).into();
    let mut cascade = |sel, start| {
        let mut tests = Vec::new();
        let mut values = Vec::new();
        for steps in 0..=15 {
            if steps < 15 {
                let id = lines.len();
                lines.push(format!("U {steps:x}"));
                lines.push(format!("E {sel} {id}"));
                tests.push(id + 1);
            }
            let mut value = start;
            for j in 15-steps..15 {
                let id = lines.len();
                lines.push(format!("U {j:x}"));
                lines.push(format!("hash 1:0:20 2:0:21 {id}:31:1 {value}:0:20"));
                value = id + 1;
            }
            values.push(value);
        }
        let mut out = values[15];
        for i in (0..15).rev() {
            lines.push(format!("T {} {} {out}", tests[i], values[i]));
            out = lines.len() - 1;
        }
        out
    };
    let first = cascade(7, 3);
    let second = cascade(10, 13);
    lines.push(format!("O {first} {second} 12"));
    let (low, words) = lowered_with_stops(&lines.join("\n"), true);
    let opt = Options { cascade: true, ..Options::default() };
    let built = emit_structured(&low, &words.places, &opt, 0).unwrap();
    let code = built.linked();
    assert_eq!(count_of(&code, 0x20), 30);
    assert_eq!(count_of(&code, 0x52), 2 + 30 + 3);
    for op in [0x1a, 0x57, 0x7f] { assert_eq!(count_of(&code, op), 0); }
    assert_eq!(code.windows(3).filter(|w| *w == [0x60, 0xf0, 0x16]).count(), 2);
    let world = evmrun::World::new(&code);
    let mut data: Vec<u8> = (0..160).collect();
    for byte in 0..=255 {
        data[0] = byte;
        let result = world.call(&data);
        assert_eq!(result.error, None);
        for (i, steps) in [byte >> 4, byte & 15].into_iter().enumerate() {
            let mut value = data[96+32*i..128+32*i].to_vec();
            for j in 15-steps..15 {
                value = evmrun::keccak(&[&data[32..52], &data[64..85], &[j], &value[..20]].concat()).to_vec();
            }
            assert_eq!(&result.output[32*i..32*(i+1)], value);
        }
    }
}

#[test]
fn last_use_stride_witness_and_both_directions() {
    // No matching shift by 248 in the input. The only consumer of
    // the selector input is the shift by 252.
    for descending in [false, true] {
        let mut lines: Vec<String> = ["W 0", "W 32", "W 64", "W 96", "U fc", "shrby 4 0",
            "U f", "D 5 6"].map(String::from).into();
        let mut values = Vec::new();
        let mut tests = Vec::new();
        for i in 0..=15 {
            if i < 15 {
                let id = lines.len();
                lines.push(format!("U {i:x}"));
                lines.push(format!("E 7 {id}"));
                tests.push(id + 1);
            }
            let mut value = 3;
            for j in (if descending { i } else { 15-i })..15 {
                let id = lines.len();
                lines.push(format!("U {j:x}"));
                lines.push(format!("hash 1:0:20 2:0:21 {id}:31:1 {value}:0:20"));
                value = id + 1;
            }
            values.push(value);
        }
        let mut out = values[15];
        for i in (0..15).rev() {
            lines.push(format!("T {} {} {out}", tests[i], values[i]));
            out = lines.len() - 1;
        }
        lines.push(format!("O {out}"));
        let (low, words) = lowered_with_stops(&lines.join("\n"), true);
        assert_eq!(words.places.shifts.len(), 1);
        assert_eq!(words.places.shifts[0].1, 248);
        let opt = Options { hot: true, cascade: true, ..Options::default() };
        let built = emit_structured(&low, &words.places, &opt, 0).unwrap();
        let code = built.linked();
        assert_eq!(count_of(&code, 0x20), 15);
        assert_eq!(count_of(&code, 0x1a), 0);
        assert!(code.windows(8).any(|w| w[..4] == [0x60,0xf0,0x16,0x61]
            && w[6..] == [if descending { 1 } else { 3 },0x56]));
        let world = evmrun::World::new(&code);
        let mut data: Vec<u8> = (0..128).collect();
        for i in 0..16 {
            data[0] = i * 16 + 13;
            let result = world.call(&data);
            assert_eq!(result.error, None);
            let mut value = data[96..].to_vec();
            for j in (if descending { i } else { 15-i })..15 {
                value = evmrun::keccak(&[&data[32..52], &data[64..85], &[j], &value[..20]].concat()).to_vec();
            }
            assert_eq!(result.output, value);
        }
    }
}

#[test]
fn setup_rewrites_preserve_stack_memory_and_exact_gas() {
    for (mut setup, gas) in [
        (vec![0x80, 0x90, 0x90, 0x90], 9),
        (vec![0x81, 0x50, 0x5f, 0x50, 0x60, 0x90, 0x50], 14),
        (vec![0x61, 0x90, 0x50, 0x5f, 0x90], 3),
        (vec![0x5f, 0x52, 0x5f, 0x51], 2),
        (vec![0x81, 0x60, 32, 0x52, 0x60, 7, 0x60, 32, 0x51], 3),
        (vec![0x60, 32, 0x52, 0x60, 7, 0x60, 32, 0x52], 4),
        (vec![0x5f, 0x52, 0x5f, 0x52], 3),
    ] {
        let execute = |moves: &[u8]| {
            let mut code = vec![0x60, 13, 0x60, 19, 0x60, 21];
            code.extend(moves);
            code.extend([0x60, 64, 0x52, 0x60, 96, 0x5f, 0xf3]);
            evmrun::World::new(&code).call(&[])
        };
        let before = execute(&setup);
        assert_eq!(moves::simplify_setup(&mut setup), gas);
        let after = execute(&setup);
        assert_eq!(after.error, None);
        assert_eq!(before.output, after.output);
        assert_eq!(before.gas, after.gas + u64::from(gas));
    }
    for mut bytes in [
        vec![0x60, 1, 0x52, 0x60, 1, 0x51],
        vec![0x5f, 0x52, 0x60, 1, 0x53, 0x5f, 0x51],
        vec![0x5f, 0x52, 0x20, 0x5f, 0x52],
        vec![0x5f, 0x52, 0xfa, 0x5f, 0x51],
        vec![0x5f, 0x52, 0x60, 32, 0x51],
        vec![0x64, 0x90, 0x90, 0x80, 0x50, 0x52],
    ] {
        let old = bytes.clone();
        assert_eq!(moves::simplify_setup(&mut bytes), 0);
        assert_eq!(bytes, old);
    }
}

#[test]
fn map_scales_both_operand_orders_and_keeps_variable_products() {
    use crate::graph::{parse, FNode::*};
    let mut p = parse("W 0\nU 20\nwmul 1 0\nwmul 0 1\nwmul 0 0\nU 21\nwmul 0 5\nO 2 3 4 6\n");
    let old = p.clone();
    let proof = crate::simplify::rewrite(&mut p);
    assert!(proof.contains("MAP 0 "));
    assert_eq!(p.outputs[0], p.outputs[1]);
    let ShlBy(k, _) = p.graph.nodes[p.outputs[0] as usize] else { panic!("expected a shift") };
    assert_eq!(p.graph.nodes[k as usize], Num(U256::from(5)));
    assert!(p.outputs[2..].iter().all(|&v| matches!(p.graph.nodes[v as usize], WMul(..))));
    for word in [U256::ZERO, U256::ONE, U256::MAX, U256::ONE << 251] {
        let data = word.to_be_bytes::<32>();
        let output = |p: &crate::graph::Parsed| {
            let values = p.graph.eval(&data);
            p.outputs.iter().map(|&x| values[x as usize]).collect::<Vec<_>>()
        };
        assert_eq!(output(&old), output(&p));
    }
}

#[test]
fn adjacent_store_forwards_only_a_proven_read() {
    use crate::words::{words, AtOnce, Shared};
    for (index, in_bounds) in [(2, true), (4, false)] {
        let source = crate::graph::parse(&format!("U 4\nU 0\nanew 0 1\nU {index}\nW 4\naset 2 3 4\naget 5 3\nO 6\n"));
        let opts = crate::arrays::Options { specialize: false, stops: true, simplify: true,
            satellites: false, split_reads: true, word_bounds: false, stride_bounds: false, forward: false, hot: false };
        let shared = Shared::with_options(&source.graph, &source.outputs, &[], &[], true, AtOnce::Nowhere, opts).unwrap();
        let low = crate::lower::lower_structured(&shared.graph, &shared.outputs, &shared.bodies, &shared.requires);
        let words = words(&source.graph, &source.outputs, &[], &[], &[], &shared, &low).unwrap();
        assert_eq!(low.ops.iter().any(|op| matches!(op, LOp::Forward(..))), in_bounds);
        let built = emit_structured(&low, &words.places, &Options::default(), 0).unwrap();
        if in_bounds {
            assert_eq!(count_of(&built.code, 0x51), 0);
            assert!(built.plan.iter().any(|line| line.starts_with("SEG ")));
            assert!(built.plan.last().unwrap().starts_with("END 3 :"));
        }
        let mut data = [0; 36];
        data[35] = 42;
        let result = evmrun::World::new(&built.linked()).call(&data);
        assert_eq!(result.error, None);
        assert_eq!(result.output[31], if in_bounds { 42 } else { 0 });
    }
}

#[test]
fn immediate_loop_reuses_scaled_counter_for_the_next_read() {
    let text = "B\nWV 0\nWV 1\nAV 0\naget 2 1\nU 1\nwadd 1 4\naget 2 5\nwadd 3 6\nwadd 0 7\nAN 2\nN 8\nU 8\nU 0\nanew 0 1\nU 3\nU 2\nW 4\naset 2 4 5\nXL 0 3 w 0 1 | 6\nO 7\n";
    let (low, words) = lowered_with_stops(text, true);
    let opts = Options { immediate_offsets: true, beam: 2, max_moves: 3, again: 0, ..Options::default() };
    let built = emit_structured(&low, &words.places, &opts, 0).unwrap();
    assert_eq!(count_of(&built.code, 0x1b), 1, "{:x?}", built.code);
    assert!(built.code.windows(3).any(|w| w == [0x60, 32, 1]));
    let mut data = [0; 36];
    data[35] = 17;
    let result = evmrun::World::new(&built.linked()).call(&data);
    assert_eq!(result.error, None);
    // Slot two contributes to both (2, 3) and (1, 2).
    assert_eq!(result.output, U256::from(34).to_be_bytes::<32>());
}

#[test]
fn scalar_use_keeps_the_shift_for_the_next_read() {
    let text = "B\nWV 0\nWV 1\nAV 0\naget 2 1\nU 1\nwadd 1 4\naget 2 5\nwadd 3 6\nwadd 5 7\nAN 2\nN 8\nU 8\nU 0\nanew 0 1\nU 3\nU 2\nW 4\naset 2 4 5\nXL 0 3 w 0 1 | 6\nO 7\n";
    let (low, words) = lowered_with_stops(text, true);
    let opts = Options { immediate_offsets: true, beam: 2, max_moves: 3, again: 0, ..Options::default() };
    let built = emit_structured(&low, &words.places, &opts, 0).unwrap();
    assert_eq!(count_of(&built.code, 0x1b), 2);
}

#[test]
fn scalar_products_do_not_take_array_offset_tags() {
    let mut p = crate::graph::parse("U 4\nU 0\nanew 0 1\nW 4\nU 20\nwmul 3 4\naget 2 3\nO 5 6\n");
    crate::simplify::rewrite(&mut p);
    assert!(matches!(p.graph.nodes[p.outputs[0] as usize], crate::graph::FNode::WMul(..)));
}

#[test]
fn streamed_branches_repair_the_last_call_word() {
    let text = "B\nWV 0\nWV 1\nN 0 1\nW 0\nW 32\nW 64\nwcall 0 0 0 1\nwcall 0 1 0 1\nT 2 0 1\nT 2 1 0\nhash 3:0:20 4:0:20 5:0:20 6:0:20\nO 7\n";
    let (low, words) = lowered_with_stops(text, true);
    let feeds = fed_hashes(&low, &|_| Some(vec![20, 20])).unwrap();
    assert_eq!(feeds[0].late.len(), 2);
    for cascade in [false, true] {
        let opts = Options { land: true, cascade, ..Options::default() };
        let built = emit_structured(&low, &words.places, &opts, 0).unwrap();
        for flag in [0u8, 1] {
            let data = [[11; 32], [22; 32], [flag; 32]].concat();
            let suffix = if flag == 0 { [22, 11] } else { [11, 22] };
            let bytes = [11, 22, suffix[0], suffix[1]].map(|b| [b; 20]).concat();
            let result = evmrun::World::new(&built.linked()).call(&data);
            assert_eq!(result.error, None);
            assert_eq!(result.output, evmrun::keccak(&bytes));
        }
    }
    let (conditional, _) = lowered_with_stops(&text.replace("O 7", "T 2 7 0\nO 8"), true);
    assert!(fed_hashes(&conditional, &|_| Some(vec![20, 20])).is_none());
}

#[test]
fn switch_setup_spills_a_wide_selector() {
    // Keep the first pass live until the final reduction. The second
    // pass consumes the same values before the switch takes the sum.
    let mut lines: Vec<_> = (0..24).map(|i| format!("W {}", 32*i)).collect();
    for i in 0..24 { lines.push(format!("wmul {i} {i}")); }
    let mut sum = 0;
    for i in 1..48 {
        lines.push(format!("wadd {sum} {i}"));
        sum = lines.len()-1;
    }
    let k = lines.len();
    lines.push(format!("U 3\nD {sum} {k}"));
    for i in 0..3 {
        lines.push(format!("U {i:x}\nE {} {}", k+1, k+2+i*2));
    }
    lines.push(format!("T {} {} {}\nT {} {} {}\nT {} {} {}\nO {}",
        k+7, k+6, k, k+5, k+4, k+8, k+3, k+2, k+9, k+10));
    let (low, words) = lowered_with_stops(&lines.join("\n"), true);
    let layout = |places| {
        let opt = Options { beam: 1, places, deep_operands: true, shapes: false, ..Options::default() };
        emit_with((&low).into(), &words.places, &opt, 0, &[], &[], None, &BTreeMap::new(), 0,
            Variant { ways: true, ..Variant::default() }, None)
    };
    assert!(matches!(layout(0), Err(LayoutError::StackDepth(_))));
    let built = layout(15).unwrap();
    assert!(built.plan.iter().any(|s| s.starts_with("WAYS ")));
    let code = built.linked();
    assert!(count_of(&code, 0x51) > 0);
    let world = evmrun::World::new(&code);
    for x in 0..4u8 {
        let mut data = vec![0u8; 24*32];
        data[31] = x;
        let result = world.call(&data);
        assert_eq!(result.error, None);
        assert_eq!(U256::from_be_slice(&result.output), U256::from((x+x*x)&3));
    }
}

#[test]
fn frame_reads_have_osaka_stack_effects() {
    for (name, opcode) in [
        ("Origin", 0x32), ("GasPrice", 0x3a), ("ReturnDataSize", 0x3d),
        ("BlockHash", 0x40), ("Coinbase", 0x41), ("Timestamp", 0x42),
        ("Number", 0x43), ("PrevRandao", 0x44), ("GasLimit", 0x45),
        ("ChainId", 0x46), ("SelfBalance", 0x47), ("BaseFee", 0x48), ("BlobBaseFee", 0x4a),
    ] {
        let arg = if opcode == 0x40 { " 0" } else { "" };
        let (_, _, built) = laid(&format!("W 0\neffect {name} -{arg}\neffect Finish 1 1\nO 2\n"));
        let (_, trace) = evmrun::World::new(&built.linked()).profile(&[0; 32]);
        assert!(trace.steps.iter().any(|s| s.1 == opcode), "{name}");
    }
}

/// A dispatch of `methods` by the words 1, 2, .. to code that is the same but
/// for a number of its own, `steps` sums and products long, and that stores
/// what it computes and returns it with the word it began from.
pub(super) fn alike(methods: usize, steps: usize) -> (Lowered, crate::words::Words) {
    lowered_with_stops(&alike_text(methods, steps, ""), true)
}

/// `then` is a line between what a method stores and its return.
fn alike_text(methods: usize, steps: usize, then: &str) -> String {
    let mut text = vec!["W 0".to_string(), "W 32".into(), "effect Return - 1".into()];
    let mut line = |new: String| { text.push(new); text.len() - 1 };
    let constants: Vec<usize> = (0..steps).map(|j| line(format!("U {:x}", 0x9b1d4c01 + 0x10101 * j))).collect();
    let mut rest = 2;
    for k in (1..=methods).rev() {
        let number = line(format!("U {k:x}"));
        let mut value = line(format!("wadd 1 {number}"));
        for constant in &constants {
            let sum = line(format!("wadd {value} {constant}"));
            value = line(format!("wmul {sum} 1"));
        }
        let mut store = line(format!("effect SStore - {number} {value}"));
        if !then.is_empty() { store = line(format!("effect {then} {store} {number} {value}")); }
        let end = line(format!("effect Return {store} {value} 1"));
        let asked = line(format!("E 0 {number}"));
        rest = line(format!("effect Select - {asked} {end} {rest}"));
    }
    line(format!("O {rest}"));
    text.join("\n") + "\n"
}

/// What a call of method `k` costs, and its output.
fn called(built: &Structured, k: usize) -> (u64, Vec<u8>) {
    let input = [k as u64, 7].map(|w| U256::from(w).to_be_bytes::<32>()).concat();
    let out = evmrun::World::new(&built.linked()).call(&input);
    assert!(out.error.is_none(), "{k}");
    (out.gas, out.output)
}

#[test]
fn a_frame_over_the_limit_shares_the_code_of_cold_methods_alone() {
    // Arrange: 60 methods of which the third and the last are hot.
    const LIMIT: usize = crate::pack::CODE_LIMIT;
    let (low, words) = alike(60, 50);
    let objective = Objective::gas(&Options { weights: &[(3, 1000), (60, 1000)], ..Options::default() });
    for (pressure, others) in [(true, Unify::Never), (false, Unify::Never), (false, Unify::Cheaper), (false, Unify::Last)] {
        let given = emit_structured(&low, &words.places, &Options { pressure, ..Options::default() }, 0).unwrap();
        assert!(given.linked().len() > LIMIT, "{}", given.linked().len());

        // Act
        let mut fitted = given.clone();
        let Fitted::Shared(done) = fitted.fit(&objective, LIMIT, others, None).unwrap() else { panic!("nothing is shared") };

        // Assert: it fits, a hot method costs what it did and a cold one what
        // the report says at most. A copy laid out badly can win by a call.
        // Where one body for copies laid out in different ways is taken, the
        // code fits without such bodies as well.
        assert!(fitted.linked().len() <= LIMIT && (done.unified > 0) == (others != Unify::Never), "{} {}", fitted.linked().len(), done.unified);
        let mut paying = 0;
        for k in 1..=60 {
            let ((before, answer), (after, same)) = (called(&given, k), called(&fitted, k));
            let arm = given.methods.iter().position(|m| m.selector == Some(k as u32)).unwrap();
            assert_eq!(answer, same, "{k}");
            assert!(after <= before + u64::from(done.paid[arm].gas), "{k}: {after} for {before}, {:?}", done.paid[arm]);
            if [3, 60].contains(&k) {
                assert!((done.paid[arm].gas, done.paid[arm].turn) == (0, 0) && after <= before, "{k}: {after} for {before}");
                if others == Unify::Never { assert_eq!((after, done.paid[arm]), (before, Paid::default()), "{k}"); }
            }
            paying += usize::from(after > before);
        }
        assert!(paying > 0 || done.unified > 0 && done.paid.iter().any(|paid| paid.gas > 0));
    }
}

#[test]
fn for_size_the_smaller_of_two_orders_stays_where_each_has_a_dearer_way() {
    // Arrange: one method of the smaller one costs a little more than a way
    // may, and in `dear` so much that all of its calls together do too.
    let laid = |steps| {
        let (low, words) = alike(6, steps);
        emit_structured(&low, &words.places, &Options { pressure: true, ..Options::default() }, 0).unwrap()
    };
    let (small, large) = (laid(6), laid(12));
    let way = (0..small.whole.returns.len()).find(|k| !small.whole.reverts.contains(k)).unwrap();
    let with = |more: u32| {
        let mut built = small.clone();
        built.whole.returns[way] = large.whole.returns[way] + more;
        built
    };
    let (some, dear) = (with(SIZE_GAS + 1), with(100_000));
    let gas = Options::default();
    let size = Options { small: true, ..gas };
    let fit = Options { fit: 100, ..size };

    // Act
    let stays = [size, fit, gas].map(|opt| [some.stays(&large, &opt), dear.stays(&large, &opt), large.stays(&some, &opt)]);

    // Assert: a build for gas, or one that shares only to fit, takes neither
    // in place of the other.
    assert_eq!(stays, [[true, false, false], [false; 3], [false; 3]]);
}

#[test]
fn two_copies_are_compared_without_what_the_last_schedules_gain() {
    // Arrange: the copy by first use has a cheaper way than the one in the
    // graph's order, until a late schedule makes that way cheaper still.
    let (low, words) = alike(6, 6);
    let opt = Options { pressure: true, ..Options::default() };
    let given = emit_structured(&low, &words.places, &opt, 0).unwrap();
    let way = (0..given.whole.returns.len()).find(|k| !given.whole.reverts.contains(k)).unwrap();
    let with = |less: u32, early: Option<&Structured>| {
        let mut built = Structured { early: early.cloned().map(Box::new), ..given.clone() };
        built.whole.returns[way] -= less;
        built
    };
    let first_use = with(2, None);
    let (alone, late) = (with(3, None), with(3, Some(&given)));

    // Act
    let stays = [&given, &alone, &late].map(|kept| kept.stays(&first_use, &opt));

    // Assert
    assert_eq!(stays, [false, true, false]);
}

#[test]
fn a_layout_too_long_to_link_is_none_and_ends_no_search() {
    // Arrange: the code is short enough, and the word that it reads lies 255
    // words after its end.
    let text = alike_text(60, 105, "").replacen("W 32", "effect CodeArg(255) -", 1);
    let (low, words) = lowered_with_stops(&text, true);
    let opt = Options { pressure: true, ..Options::default() };
    let long = emit_unlinked((&low).into(), &words.places, &opt, 0).unwrap();
    let end = long.code.len();
    assert!(end <= usize::from(u16::MAX) && end + 32 * 255 > usize::from(u16::MAX), "{end}");

    // Act
    let built = emit_structured(&low, &words.places, &opt, 0);

    // Assert: before, the first use of its bytes ended the process.
    assert_eq!(built.err().as_deref(), Some("table offset exceeds PUSH2"));
}

#[test]
#[should_panic(expected = "invalid layout, a bug of the compiler: link: invalid data relocation")]
fn a_layout_with_a_place_outside_its_code_ends_the_search() {
    // Arrange
    let (low, words) = alike(6, 6);
    let mut built = emit_structured(&low, &words.places, &Options { pressure: true, ..Options::default() }, 0).unwrap();
    built.refs.push((built.code.len(), 0));

    // Act: not one layout less.
    let _ = reachable(&built);
}

#[test]
fn a_frame_within_the_limit_is_as_it_was() {
    let (low, words) = alike(6, 6);
    let given = emit_structured(&low, &words.places, &Options { pressure: true, ..Options::default() }, 0).unwrap();
    let size = given.linked().len();
    let plain = Objective::gas(&Options { runs: 1, byte_gas: 1530, ..Options::default() });

    // No limit, and one that is just met. Bytes are dear, and none is saved.
    for limit in [0, size] {
        let mut built = given.clone();
        assert!(matches!(built.fit(&plain, limit, Unify::Cheaper, None), Ok(Fitted::AsItIs)));
        assert_eq!((built.linked(), built.model()), (given.linked(), given.model()));
    }

    // One byte less, and a limit that nothing meets.
    let mut built = given.clone();
    assert!(matches!(built.fit(&plain, size - 1, Unify::Cheaper, None), Ok(Fitted::Shared(_))));
    assert!(built.linked().len() < size);
    let mut built = given.clone();
    let Ok(Fitted::TooLarge(least)) = built.fit(&plain, 50, Unify::Cheaper, None) else { panic!("50 bytes") };
    assert!((51..size).contains(&least.bytes) && least.bodies > 0 && least.calls > least.bodies);
    assert_eq!(built.linked(), given.linked());
}

#[test]
fn a_method_pays_no_more_than_max_regress_for_bytes() {
    // Arrange: a byte is worth far more than the gas of the one call expected.
    let (low, words) = alike(6, 12);
    let given = emit_structured(&low, &words.places, &Options { pressure: true, ..Options::default() }, 0).unwrap();
    let mut last = given.linked().len();

    for (max_regress, shares) in [(0, false), (5, false), (33, true), (200, true)] {
        // Act
        let mut built = given.clone();
        let done = built.fit(&Objective::gas(&Options { runs: 1, byte_gas: 1530, max_regress, ..Options::default() }), 0, Unify::Cheaper, None).unwrap();

        // Assert
        assert_eq!(matches!(done, Fitted::Shared(_)), shares, "{max_regress}");
        assert!(built.linked().len() <= last);
        last = built.linked().len();
        for k in 1..=6 {
            let ((before, answer), (after, same)) = (called(&given, k), called(&built, k));
            assert_eq!(answer, same);
            assert!(after <= before + u64::from(max_regress), "{k}: {after} for {before}");
        }
    }

    // What the layout has taken of it is not there to share with.
    let mut spent = given.clone();
    spent.methods.iter_mut().for_each(|m| m.paid = 30);
    let dear = Objective::gas(&Options { runs: 1, byte_gas: 1530, max_regress: 33, ..Options::default() });
    assert!(matches!(spent.fit(&dear, 0, Unify::Cheaper, None), Ok(Fitted::AsItIs)));
}

#[test]
fn uniform_schedules_preserve_order_failures_and_witnesses() {
    let (low, words) = alike(5, 2);
    let analysis = Analysis::new(low);
    let plain = Options { shapes: false, ..Options::default() };
    analysis.emit(&words.places, &plain, 0).unwrap();
    let trials = [
        plain,
        Options { beam: 0, ..plain },
        Options { pressure: true, arm_forms: [DROPS; ARMS], ..plain },
        Options { bare: true, arm_forms: [2; ARMS], ..plain },
    ];
    let wire = |built: Structured| (built.linked(), built.plan.join("\n"), built.gas, built.notes);
    let expected: Vec<_> = trials.iter().map(|trial| {
        crate::codegen::worked(|| emit_structured(analysis.low(), &words.places, trial, 0)).0.ok().map(wire)
    }).collect();

    let results = analysis.uniform(&words.places, &trials, 0);
    assert!(analysis.regions.iter().any(|slot| slot.get().is_some_and(Result::is_ok)));
    assert!(results[0].is_some() && results[1].is_none() && results[2].is_some());
    assert_eq!(results.into_iter().map(|built| built.map(wire)).collect::<Vec<_>>(), expected);
}

#[test]
fn project_uniform_schedules_match_across_worker_counts() {
    let (low, words) = alike(5, 2);
    // TxExport passes --fit, --witness-limit and --zero-offset to lean.
    // The CLI leaves project false, even with --objects. Also test library
    // callers that enable project and thus can emit relocatable frames.
    let run = |project, objects, workers| {
        let plain = Options {
            project, objects, runs: 200, byte_gas: crate::codegen::GLAMSTERDAM_BYTE,
            fit: 24_576, witness_limit: 24_576, zero_offset: Some(65535), shapes: false,
            ..Options::default()
        };
        let trials = [
            plain,
            Options { beam: 0, ..plain },
            Options { pressure: true, arm_forms: [DROPS; ARMS], ..plain },
            Options { bare: true, arm_forms: [2; ARMS], ..plain },
        ];
        let analysis = Analysis::new(low.clone());
        analysis.emit(&words.places, &plain, 0).unwrap();
        assert_eq!(analysis.uniform_jobs(workers), workers);
        let results = analysis.uniform_with(&words.places, &trials, 0, workers, None);
        assert!(results[0].is_some() && results[1].is_none() && results[2].is_some());
        assert_eq!(results[3].as_ref().unwrap().objects, project && objects);
        results.into_iter().map(|layout| layout.map(|built| (
            built.linked(), built.plan.join("\n"), built.model(), built.caller_end, built.notes,
        ))).collect::<Vec<_>>()
    };
    for (project, objects) in [(false, false), (false, true), (true, false), (true, true)] {
        assert_eq!(run(project, objects, 1), run(project, objects, 2), "project={project} objects={objects}");
    }
}

#[test]
fn each_method_reuses_only_the_unchanged_arms_and_charges_their_work() {
    // Arrange: ordinary, partly mixed, and differently priced schedules.
    let (low, words) = dispatch_with_dead_selector(3);
    let analysis = Analysis::new(low);
    let plain = Options { pressure: true, shapes: false, ..Options::default() };
    analysis.emit(&words.places, &plain, 0).unwrap();
    let search = analysis.methods(&words.places, 0);
    let mut mixed = plain;
    // Arm 1 precedes arm 0 in the byte stream. Dropping its dead selector
    // moves the cached arm 0 without changing that arm's entry stack.
    mixed.arm_forms[1] = DROPS;
    let emit = |opt| crate::codegen::worked(|| search.emit(opt).unwrap());

    // Act
    let (first, work) = emit(&plain);
    let n = first.methods.len();
    assert_eq!(search.counts(), (0, n));
    let (again, replayed) = emit(&plain);
    assert_eq!(search.counts(), (n, n));
    let (changed, _) = emit(&mixed);
    assert_eq!(search.counts(), (2 * n - 1, n + 1));
    let mut wide = mixed;
    wide.arm_forms[1] += 3;
    emit(&wide);
    assert_eq!(search.counts(), (3 * n - 2, n + 2));
    emit(&Options { weights: &[(1, 17)], ..wide });

    // Assert
    assert_eq!(search.counts(), (3 * n - 2, 2 * n + 2));
    assert_eq!(first.linked(), again.linked());
    assert_eq!(first.plan.join("\n"), again.plan.join("\n"));
    assert_eq!(work, replayed);
    assert_ne!(first.methods[0].entry, changed.methods[0].entry);
    let fresh = analysis.emit(&words.places, &mixed, 0).unwrap();
    assert_eq!(changed.linked(), fresh.linked());
    assert_eq!(changed.plan.join("\n"), fresh.plan.join("\n"));
    assert_eq!(changed.model(), fresh.model());
    assert_eq!(analysis.methods(&words.places, 0).counts(), (0, 0));
}

#[test]
fn each_method_cache_matches_uncached_witnesses_with_one_and_two_workers() {
    // Arrange: a turn with an early exit, callers of a shared region, and
    // a dispatch wide enough to cross PUSH1/PUSH2 boundaries.
    let loop_arm = "W 0\nU 0\neffect Carry - 1\neffect Carry 2 1\neffect Head 3 2 3\n\
        U 10\nS 2 5\nU 1\nwadd 2 7\nwadd 3 0\neffect Carry 4 8\neffect Carry 10 9\neffect Next 11 10 11\n\
        effect Quit 4 3\nS 2 0\neffect Select 4 14 12 13\neffect Return 4 3\neffect Select 4 6 15 16\n\
        W 32\nE 18 7\neffect Revert - 7\neffect Select - 19 17 20\nO 21\n";
    let callee = laid(REGION).2.callee(2).unwrap();
    for ((low, words), region) in [
        (lowered_with_stops(loop_arm, true), None),
        (lowered_with_stops(ENTERS, true), Some(callee)),
        (alike(6, 5), None),
    ] {
        let analysis = Analysis::new(low);
        let plain = Options { region, shapes: false, runs: 1000, weights: &[(1, 7)], ..Options::default() };
        let first = analysis.emit(&words.places, &plain, 0).unwrap();
        assert!(first.methods.len() >= 2);
        let mut mixed = plain;
        mixed.arm_forms[1] = EITHER + 2;
        let trials = [
            plain, plain, mixed, Options { pressure: true, arm_forms: [DROPS; ARMS], ..plain },
            Options { trim: true, arm_forms: [EITHER; ARMS], ..plain }, mixed, plain,
            Options { arm_forms: [EITHER + IDLE; ARMS], ..plain },
            Options { arm_forms: [4; ARMS], ..plain },
            Options { arm_forms: [5; ARMS], ..plain },
            Options { arm_forms: [3; ARMS], ..plain },
            Options { max_swap: 1, ..plain },
            Options { beam: 0, ..plain },
        ];
        let run = |jobs, cache: Option<&arm_cache::Cache>| {
            assert_eq!(analysis.uniform_jobs(jobs), jobs);
            analysis.uniform_with(&words.places, &trials, 0, jobs, cache).into_iter().map(|built| {
                built.map(|b| (b.linked(), b.plan.join("\n"), b.model(), b.calls, b.head_stacks,
                    format!("{:?} {:?} {:?}", b.methods, b.whole, b.heat), b.notes))
            }).collect::<Vec<_>>()
        };

        // Act and assert: identical trials can be claimed concurrently.
        let expected = run(1, None);
        for workers in [1, 2] {
            let cache = arm_cache::Cache::default();
            assert_eq!(run(workers, Some(&cache)), expected);
            assert!(cache.counts().0 >= first.methods.len() * 2);
        }
    }
}

#[test]
fn each_arm_of_a_dispatch_knows_its_selector_and_its_code() {
    let (low, words) = alike(5, 2);
    let built = emit_structured(&low, &words.places, &Options { pressure: true, ..Options::default() }, 0).unwrap();

    // What follows the last test is an arm too, and asks for none.
    let selectors: Vec<_> = built.methods.iter().map(|m| m.selector).collect();
    assert_eq!(selectors, [Some(1), Some(2), Some(3), Some(4), Some(5), None]);
    for (k, m) in built.methods.iter().enumerate().take(5) {
        // The arm starts at a JUMPDEST that a call of the method alone passes.
        let entry = m.entry.unwrap();
        assert_eq!(built.code[entry], 0x5b);
        for asked in 1..=5 {
            let input = [asked as u64, 7].map(|w| U256::from(w).to_be_bytes::<32>()).concat();
            let (_, trace) = evmrun::World::new(&built.linked()).profile(&input);
            assert_eq!(trace.steps.iter().any(|step| step.0 == entry), asked == k + 1, "{asked} at {entry}");
        }
    }
}

#[test]
fn a_method_before_a_fallback_has_a_schedule_of_its_own() {
    // Arrange: a fork, two methods below it and one above. The second goes on
    // to the fallback where its argument is zero, as any other selector does.
    let (low, words) = lowered_with_stops("W 0\nU e0\nshrby 1 0\nW 4\nwadd 3 3\n\
        U a\nE 2 5\neffect SStore - 5 3\neffect Return 7 4\n\
        U b\nE 2 9\nwmul 4 3\neffect SStore - 9 11\neffect Return 12 11\neffect Pass -\neffect Select - 3 13 14\n\
        U d\nE 2 16\neffect SStore - 16 4\neffect Return 18 3\neffect Pass -\neffect Pass -\n\
        effect Select - 10 15 20\neffect Select - 6 8 22\neffect Select - 17 19 21\nU c\nS 2 25\neffect Join - 26 23 24\n\
        U f\neffect SStore 27 28 3\neffect Return 29 28\nO 30\n", true);
    let lay = |arm_forms| {
        let options = Options { pressure: true, arm_forms, ..Options::default() };
        emit_structured(&low, &words.places, &options, 0).unwrap()
    };
    let given = lay([0; ARMS]);
    let place = given.methods.iter().position(|m| m.selector == Some(0xb)).unwrap();
    let mut forms = [0; ARMS];
    forms[place] = DROPS;

    // Act
    let mixed = lay(forms);

    // Assert: what goes on to the fallback is no arm and no way of one.
    let mut selectors: Vec<_> = given.methods.iter().map(|m| m.selector).collect();
    selectors.sort_unstable();
    assert_eq!(selectors, [Some(0xa), Some(0xb), Some(0xd)]);
    for built in [&given, &mixed] {
        assert_eq!(built.whole.returns.len(), 4);
        for m in &built.methods {
            assert_eq!(m.returns, [built.whole.returns[m.from.0]]);
            let id = m.selector.unwrap();
            let input = [&id.to_be_bytes()[..], &U256::from(7).to_be_bytes::<32>()].concat();
            let (out, trace) = evmrun::World::new(&built.linked()).profile(&input);
            let answer = match id { 0xa => 14, 0xb => 98, _ => 7u64 };
            assert_eq!(out.output, U256::from(answer).to_be_bytes::<32>());
            assert!(trace.steps.iter().any(|step| step.0 == m.entry.unwrap()));
        }
        for (id, x) in [(0xbu32, 0u64), (0xe, 7), (0x1, 7)] {
            let input = [&id.to_be_bytes()[..], &U256::from(x).to_be_bytes::<32>()].concat();
            let (out, _) = evmrun::World::new(&built.linked()).profile(&input);
            assert_eq!(out.output, U256::from(0xf).to_be_bytes::<32>());
        }
    }
    for (k, (a, b)) in given.methods.iter().zip(&mixed.methods).enumerate() {
        assert!(k == place || (a.size, &a.returns) == (b.size, &b.returns));
    }
}

#[test]
fn a_weight_counts_the_calls_of_its_method() {
    // Arrange: two methods of one way each. The second layout is cheaper for
    // the first method and dearer for the second.
    let (low, words) = alike(2, 1);
    let built = emit_structured(&low, &words.places, &Options { pressure: true, ..Options::default() }, 0).unwrap();
    let with = |gas: [u32; 2]| {
        let mut new = built.clone();
        for (k, gas) in gas.into_iter().enumerate() {
            let way = new.methods[k].from.0;
            new.methods[k].returns[0] = gas;
            new.whole.returns[way] = gas;
        }
        new
    };
    let (old, new) = (with([100, 100]), with([90, 120]));
    let by = |weights| Objective::gas(&Options { runs: 200, max_regress: 20, weights, ..Options::default() });

    // Act and assert
    assert!(!new.improves_ways(&old, &old.whole, &by(&[])));
    assert!(new.improves_ways(&old, &old.whole, &by(&[(1, 3)])));
    assert!(!new.improves_ways(&old, &old.whole, &by(&[(1, 3), (2, 2)])));
    // Whatever the weight, no way pays more than the regress that is allowed.
    assert!(!with([1, 121]).improves_ways(&old, &old.whole, &by(&[(1, 1000)])));
    assert!(!new.improves_ways(&old, &old.whole, &Objective { max_regress: 0, ..by(&[(1, 1000)]) }));
}

/// A region with two arguments: `x` is a slot and `y` goes to slot 3 if the
/// slot has a word. The time and `y` are added to that word.
const REGION: &str = "effect Param(0) -\neffect Param(1) 0\neffect Timestamp 1\neffect SLoad 2 0\nZ 3\nwadd 1 2\nwadd 3 5\n\
    effect SStore 3 0 6\nU 3\neffect SStore 7 8 1\neffect Pass 9\neffect Pass 3\neffect Join 3 3 10 11\neffect Back 12\nO 13\n";
/// Three ways that enter it: with nothing, with a word and with two words
/// below the arguments. The last one has the same word as both arguments.
const ENTERS: &str = "W 0\nU 1\nE 0 1\nW 32\nW 64\neffect Enter - 3 4\nU 5\neffect SLoad 5 6\neffect Return 7 7\n\
    U 2\nE 0 9\nU 7\neffect SLoad - 11\nwadd 3 12\neffect Enter 12 3 13\nU 8\neffect SStore 14 15 12\neffect Return 16 12\n\
    U 3\nE 0 18\neffect Caller -\neffect SLoad 20 3\neffect Enter 21 3 3\nwadd 20 21\neffect Return 22 21 23\n\
    effect Revert - 1\neffect Select - 19 24 25\neffect Select - 10 17 26\neffect Select - 2 8 27\nO 28\n";

/// The region, what its callers know of it, and the callers.
fn entered(callers: &str, region: &str, args: usize) -> (Structured, Callee, Structured) {
    let (_, _, region) = laid(region);
    let callee = region.callee(args).unwrap();
    let (low, words) = lowered_with_stops(callers, true);
    let opt = Options { region: Some(callee), ..Options::default() };
    (region, callee, emit_structured(&low, &words.places, &opt, 0).unwrap())
}

#[test]
fn a_procedure_can_end_after_its_loop() {
    let body = "U 0\nU 4\neffect Carry - 0\nU 1\nwadd 2 3\neffect Head 2 2\nS 2 1\n\
        effect SStore 5 2 4\neffect Carry 7 4\neffect Next 8 8\neffect Back 5\neffect Select 5 6 9 10\nO 11\n";
    let (region, callee, mut built) = entered("effect Enter -\neffect Enter 0\neffect Return 1\nO 2\n", body, 0);
    built.outline(&Objective::size(&Options::default()), Some((&region, callee))).unwrap().unwrap();
    let mut world = evmrun::World::new(&built.linked());
    let (out, _) = world.transact(Default::default(), U256::ZERO, &[]);
    assert!(out.is_success());
    let slots = world.storage(evmrun::TARGET);
    for i in 0..4u64 {
        assert_eq!(slots.get(&U256::from(i)), Some(&U256::from(i + 1)));
    }
    assert_eq!(slots.len(), 4);
}

#[test]
fn a_region_is_entered_from_each_depth_and_goes_back() {
    // Arrange
    let (region, callee, mut built) = entered(ENTERS, REGION, 2);
    let alone = built.code.len();

    // Act
    let done = built.outline(&Objective::size(&Options::default()), Some((&region, callee))).unwrap().unwrap();

    // Assert: the region is there once, and no site is in it.
    let code = built.linked();
    assert!(code.len() <= alone + region.code.len());
    assert_eq!(count_of(&code, 0x42), 1);
    assert!(done.sites.is_empty() || done.bodies > 0);
    let (x, y, time) = (U256::from(9), U256::from(40), 1000u64);
    for (way, there) in [(1u64, 0u64), (1, 6), (2, 0), (2, 6), (3, 0), (3, 6)] {
        let mut world = evmrun::World::new(&code);
        world.warp(time);
        world.set_storage(evmrun::TARGET, x, U256::from(there));
        world.set_storage(evmrun::TARGET, U256::from(5), U256::from(77));
        world.set_storage(evmrun::TARGET, U256::from(7), U256::from(5));
        let input = [U256::from(way), x, y].map(|w| w.to_be_bytes::<32>()).concat();
        let (out, _) = world.transact(Default::default(), U256::ZERO, &input);
        assert!(out.is_success(), "{way} {there}");
        let second = match way { 1 => y, 2 => x + U256::from(5), _ => x };
        let returned = match way { 1 => vec![77], 2 => vec![5], _ => vec![there, there] };
        assert_eq!(out.output().unwrap().as_ref(), returned.iter().flat_map(|&w| U256::from(w).to_be_bytes::<32>()).collect::<Vec<u8>>());
        let after = world.storage(evmrun::TARGET);
        let slot = |k: U256| after.get(&k).copied().unwrap_or_default();
        assert_eq!(slot(x), if there == 0 { U256::ZERO } else { second + U256::from(time + there) });
        assert_eq!(slot(U256::from(3)), if there == 0 { U256::ZERO } else { second });
        assert_eq!(slot(U256::from(8)), if way == 2 { U256::from(5) } else { U256::ZERO });
    }
}

#[test]
fn regional_scout_sizes_match_both_full_sharing_probes() {
    let (region, callee, given) = entered(&alike_text(6, 8, "Enter"), REGION, 2);
    let objective = Objective::gas(&Options { weights: &[(3, 1000)], ..Options::default() });
    let entry = Some((&region, callee));
    let least = |unify| {
        let mut full = given.clone();
        let Fitted::TooLarge(least) = full.fit(&objective, 1, unify, entry).unwrap() else { panic!("fits in one byte") };
        least.bytes
    };
    let shared = least(Unify::Cheaper);
    assert_eq!(given.scout_sizes(&objective, 1, false, entry).unwrap(), (shared, shared));
    assert_eq!(given.scout_sizes(&objective, 1, true, entry).unwrap(), (shared, least(Unify::Last)));
}

#[test]
fn what_enters_a_region_shares_the_rest_until_it_fits() {
    // Arrange: a region that all methods enter and nothing else shared.
    let (region, callee, given) = entered(&alike_text(12, 8, "Enter"), REGION, 2);
    let objective = Objective::gas(&Options { weights: &[(3, 100_000), (12, 100_000)], ..Options::default() });
    let mut plain = given.clone();
    let Ok(Fitted::Shared(none)) = plain.fit(&objective, 0, Unify::Cheaper, Some((&region, callee))) else { panic!("no region") };
    assert_eq!((none.bodies, count_of(&plain.linked(), 0x42)), (0, 1));

    // Act
    let limit = plain.linked().len() * 3 / 4;
    let mut fitted = given.clone();
    let Ok(Fitted::Shared(done)) = fitted.fit(&objective, limit, Unify::Cheaper, Some((&region, callee))) else { panic!("nothing is shared") };
    let mut never = given.clone();
    let Ok(Fitted::TooLarge(least)) = never.fit(&objective, 100, Unify::Cheaper, Some((&region, callee))) else { panic!("100 bytes") };

    // Assert: a hot method pays nothing for it, a cold one what is said.
    assert!(fitted.linked().len() <= limit && least.bytes > 100 && done.bodies > 0);
    assert_eq!((count_of(&fitted.linked(), 0x42), &never.code), (1, &given.code));
    for k in 1..=12 {
        let ((before, answer), (after, same)) = (called(&plain, k), called(&fitted, k));
        let arm = given.methods.iter().position(|m| m.selector == Some(k as u32)).unwrap();
        assert_eq!(answer, same, "{k}");
        assert!(after <= before + u64::from(done.paid[arm].gas), "{k}: {after} for {before}");
        if [3, 12].contains(&k) { assert_eq!((after, done.paid[arm]), (before, Paid::default()), "{k}"); }
    }
}

#[test]
fn what_is_no_region_is_refused() {
    // Arrange
    let refused = |text: &str| {
        let (low, words) = lowered_with_stops(text, true);
        emit_structured(&low, &words.places, &Options::default(), 0).err().map(String::from)
    };
    let (region, callee, mut built) = entered(ENTERS, REGION, 2);
    let (before, size) = (built.code.clone(), Objective::size(&Options::default()));

    // Act and assert: a parameter outside of one, and an end that is not `Back`.
    assert!(refused("effect Param(0) -\neffect Return 0 0\nO 1\n").unwrap().contains("only a region has parameters"));
    // One that is entered from nowhere, or a caller without one.
    let (_, _, mut plain) = laid(CARRIES_AND_RETURNS);
    assert!(plain.outline(&size, Some((&region, callee))).unwrap().is_none());
    assert!(built.outline(&size, None).unwrap().is_none());
    // A frame of another code where the region should stand.
    assert!(matches!(plain.callee(2), Err(Unshared::Region("a region that never goes back"))));
    assert!(matches!(built.outline(&size, Some((&plain, callee))), Err(Unshared::Region(_))));
    assert_eq!(built.code, before);
    // Code that does not read back is no region of another form, but a bug.
    built.code.pop();
    let end = built.code.len();
    built.jumps.push(end);
    assert!(matches!(built.outline(&size, Some((&region, callee))), Err(Unshared::Broken(_))));
}

const CARRIES_AND_RETURNS: &str = "W 0\nU 7\nwadd 0 1\neffect SStore - 1 2\neffect Return 3 0\nO 4\n";

#[test]
fn a_facet_has_room_after_each_revert_and_costs_what_it_did() {
    // Arrange: where word 0 is 7 an error with word 1. Else the call returns
    // word 1 if that is 0, and reverts with no data.
    let (_, _, built) = laid("W 0\nW 32\nU 7\nE 0 2\nZ 1\nU 11223344\neffect Return - 1\neffect Revert - 5 1\neffect Revert -\n\
        effect Select - 4 6 8\neffect Select - 3 7 9\nO 10\n");
    let mut marked = built.clone();

    // Act
    let sites = marked.leave_room("").unwrap();

    // Assert: three zeros after each, and nothing else.
    assert_eq!(sites, "");
    let (before, after) = (built.linked(), marked.linked());
    let reverts = |code: &[u8]| instructions(code).into_iter().filter(|&(_, op)| op == 0xfd).map(|(at, _)| at).collect::<Vec<_>>();
    assert!(reverts(&before).len() >= 2, "{before:02x?}");
    assert_eq!(after.len(), before.len() + 3 * reverts(&before).len());
    assert!(reverts(&after).iter().all(|&at| after[at + 1..at + 4] == [0; 3]), "{after:02x?}");
    let error = [&[0x11, 0x22, 0x33, 0x44][..], &U256::from(5).to_be_bytes::<32>()].concat();
    for (words, expected) in [([7, 5], (true, error)), ([1, 0], (false, vec![0; 32])), ([1, 9], (true, vec![]))] {
        let input: Vec<u8> = words.iter().flat_map(|&w| U256::from(w).to_be_bytes::<32>()).collect();
        let [old, new] = [&before, &after].map(|code| evmrun::World::new(code).call(&input));
        assert_eq!((old.reverted, &old.output, old.gas), (new.reverted, &new.output, new.gas), "{words:?}");
        assert_eq!((new.reverted, new.output), expected, "{words:?}");
    }
}

#[test]
fn a_facet_has_room_after_the_revert_of_ecrecover_too() {
    // Arrange
    let (_, _, built) = laid(RECOVERS);
    let mut marked = built.clone();

    // Act
    marked.leave_room("").unwrap();

    // Assert: each REVERT has its zeros, that between the call and the word it
    // answers with too, and the jump over that one goes past them.
    let (before, after) = (built.linked(), marked.linked());
    let reverts = |code: &[u8]| instructions(code).into_iter().filter(|&(_, op)| op == 0xfd).map(|(at, _)| at).collect::<Vec<_>>();
    assert_eq!(after.len(), before.len() + 3 * reverts(&before).len());
    assert!(reverts(&after).iter().all(|&at| after[at + 1..at + 4] == [0; 3]), "{after:02x?}");
    let call = after.windows(2).position(|w| w == [0xfa, 0x61]).expect("a call of ecrecover");
    assert_eq!(after[call + 4..call + 12], [0x57, 0x5f, 0x5f, 0xfd, 0, 0, 0, 0x5b]);
    assert_eq!(usize::from(after[call + 2]) << 8 | usize::from(after[call + 3]), call + 11);
    for (v, signer) in [(28, evmrun::from_hex(SIGNER)), (29, vec![0; 32])] {
        let [old, new] = [&before, &after].map(|code| evmrun::World::new(code).call(&signature(v)));
        assert_eq!((old.error, old.gas, &old.output), (None, new.gas, &new.output), "{v}");
        assert_eq!((new.error, new.output), (None, signer), "{v}");
    }
    // With less and less gas it is ecrecover that has too little at some limit,
    // and both codes stop at its REVERT there.
    let mut starved = 0;
    for gas in (25_300..27_000).step_by(7) {
        let [old, new] = [&before, &after].map(|code| {
            let (out, trace) = evmrun::World::new(code).limiting(gas).profile(&signature(28));
            (out.reverted, out.gas, out.output, trace.steps.last().map(|step| step.1))
        });
        assert_eq!(old, new, "{gas}");
        starved += usize::from(new.0 && new.3 == Some(0xfd));
    }
    assert!(starved > 0);
}

/// Where each instruction of a code is.
fn instructions(code: &[u8]) -> Vec<(usize, u8)> {
    let (mut at, mut ops) = (0, Vec::new());
    while at < code.len() {
        ops.push((at, code[at]));
        at += if (0x60..=0x7f).contains(&code[at]) { code[at] as usize - 0x5e } else { 1 };
    }
    ops
}

#[test]
fn tables_lie_whole_between_the_code_and_what_follows_it() {
    // Arrange: a word after the image is read as well as a table that ends in
    // zeros and one of bytes, which two reads share.
    let (low, words) = lowered_with_stops("W 0\nW 32\neffect CodeArg(0) -\neffect Data(500,0,3000,0,0) 2 0\n\
        effect Data(65,66,67,0) 3 1\neffect Data(65,66,67,0) 4 0\neffect Return 5 2 3 4 5\nO 6\n", true);
    let image: Vec<u8> = (1..=35).collect();
    let options = Options { image: image.len(), ..Options::default() };
    let arg = U256::MAX - U256::from(5);

    // Act
    let code = emit_structured(&low, &words.places, &options, 0).unwrap().linked();
    let whole = [&code[..], &image, &arg.to_be_bytes::<32>()].concat();

    // Assert
    let tables = [&[1, 0xf4, 0, 0, 0x0b, 0xb8, 0, 0, 0, 0][..], &[65, 66, 67, 0]].concat();
    assert!(code.ends_with(&tables), "{code:?}");
    for (i, j, want) in [(0u64, 3u64, [500u64, 0, 65]), (2, 1, [3000, 66, 67]), (3, 0, [0, 65, 0])] {
        let input = [i, j].map(|w| U256::from(w).to_be_bytes::<32>()).concat();
        let out = evmrun::World::new(&whole).transact(Default::default(), U256::ZERO, &input).0;
        let [a, b, c] = want.map(|w| U256::from(w).to_be_bytes::<32>());
        assert_eq!(out.output().unwrap().as_ref(), [arg.to_be_bytes::<32>(), a, b, c].concat());
    }
}

#[test]
fn a_log_without_data_pushes_two_zeros() {
    // Arrange: a log of two topics and no data, and one of a word.
    let (_, _, built) = laid("W 0\neffect LogWords(0) - 0 0\neffect LogWords(1) 1 0\neffect Finish 2 0\nO 3\n");
    let code = built.linked();
    let input = U256::from(7).to_be_bytes::<32>();

    // Act
    let (_, trace) = evmrun::World::new(&code).profile(&input);
    let (out, _) = evmrun::World::new(&code).transact(Default::default(), U256::ZERO, &input);

    // Assert
    let ran: Vec<u8> = trace.steps.iter().map(|step| step.1).collect();
    let at = ran.iter().position(|&op| op == 0xa2).unwrap();
    assert_eq!(ran[at - 2..at], [0x5f, 0x5f]);
    let logs: Vec<_> = out.logs().iter().map(|log| (log.data.topics().len(), log.data.data.to_vec())).collect();
    assert_eq!(logs, [(2, vec![]), (0, input.to_vec())]);
}

/// Methods 1 to 4 behind a test for those below 3. What each reads of three
/// wide constants, twice: 1 and 2 the first, 3 the second, and 2 and 4 the third.
fn wide_constants() -> (Lowered, crate::words::Words) {
    let mut text = vec!["W 0".to_string(), "W 32".into()];
    let mut line = |new: String| { text.push(new); text.len() - 1 };
    let wide: Vec<usize> = [0xa1u8, 0xb2, 0xc3].iter().map(|byte| line(format!("U {}", format!("{byte:02x}").repeat(32)))).collect();
    let mut asked = |number: u32, reads: &[usize]| {
        let id = line(format!("U {number}"));
        let mut value = 1;
        for &constant in reads {
            value = line(format!("wadd {value} {}", wide[constant]));
            value = line(format!("wmul {value} 1"));
            value = line(format!("wadd {value} {}", wide[constant]));
        }
        let store = line(format!("effect SStore - {id} {value}"));
        let end = line(format!("effect Return {store} {value}"));
        (line(format!("E 0 {id}")), end)
    };
    let [one, two, three, four] = [(1, &[0][..]), (2, &[0, 2]), (3, &[1]), (4, &[2])].map(|(number, reads)| asked(number, reads));
    let [none, neither] = [(); 2].map(|_| line("effect Return - 1".into()));
    let two = line(format!("effect Select - {} {} {none}", two.0, two.1));
    let low = line(format!("effect Select - {} {} {two}", one.0, one.1));
    let four = line(format!("effect Select - {} {} {neither}", four.0, four.1));
    let high = line(format!("effect Select - {} {} {four}", three.0, three.1));
    let split = line("U 3".into());
    let below = line(format!("S 0 {split}"));
    let all = line(format!("effect Select - {below} {low} {high}"));
    line(format!("O {all}"));
    lowered_with_stops(&(text.join("\n") + "\n"), true)
}

#[test]
fn constant_pool_keeps_the_largest_byte_savings() {
    let first = U256::from_be_bytes([0xb3; 32]);
    let uses = (0..=turns::MAX_PARKED).map(|i| (first + U256::from(i), i + 2)).collect();
    let picked = layout::page_constants(uses);
    assert_eq!(picked.len(), turns::MAX_PARKED);
    assert!(!picked.contains(&first));
    assert!(picked.contains(&(first + U256::from(turns::MAX_PARKED))));
}

#[test]
fn packed_constant_slots_survive_branches_and_spills() {
    let (low, words) = wide_constants();
    let options = Options {
        page_pool: true, pressure: true, remat: true, pin_wide: false, under: true,
        places: 16, ..Options::default()
    };
    let pooled = emit_structured(&low, &words.places, &options, 0).unwrap();
    let direct = emit_structured(&low, &words.places, &Options {
        page_pool: false, ..options
    }, 0).unwrap();
    assert!(pooled.linked().len() < direct.linked().len());
    for k in 1..=5 {
        let (a, ops) = traced(&pooled, &[k, 7]);
        let (b, _) = traced(&direct, &[k, 7]);
        assert!(a.error.is_none() && b.error.is_none());
        assert_eq!(a.output, b.output);
        if k < 5 { assert!(ops["MLOAD"] > 0); }
    }

    // Reverse the bottom pair under a live buffer. Reaching them requires
    // writing past both permanent slots, then reloading the original words.
    let (low, _) = lowered_with_stops("W 0\nU 400\neffect Open(1024) -\neffect Put 2 1 0\neffect Peek 3 1\neffect Return 4 4\nO 5\n", true);
    let builder = Builder::new(&low, &options);
    let constants = [(32usize, U256::from_be_bytes([0xb3; 32])), (96, U256::from_be_bytes([0xc4; 32]))];
    let free = builder.asides(constants.iter().map(|&(addr, _)| addr));
    let id = low.ops.iter().position(|op| matches!(op, LOp::Effect(crate::graph::Effect::Put, ..))).unwrap();
    let stack: Vec<u32> = (0..40).collect();
    let mut target = stack.clone();
    target.swap(0, 1);
    let (_, moves, used) = dug_out(&stack, &target, |i| free[&id].get(i).copied()).unwrap();
    assert!(used > 4 && free[&id][used-1] < 1024);
    let mut code = Vec::new();
    for (addr, value) in constants {
        code.extend(push_bytes(value));
        code.extend(push_bytes(U256::from(addr)));
        code.push(0x52);
    }
    for v in stack { code.extend(push_bytes(U256::from(v))); }
    code.extend(moves);
    for (addr, _) in constants {
        code.extend(push_bytes(U256::from(addr)));
        code.push(0x51);
    }
    code.extend([0x60, 32, 0x52, 0x5f, 0x52, 0x60, 64, 0x5f, 0xf3]);
    let answer = evmrun::World::new(&code).call(&[]);
    assert_eq!(answer.error, None);
    assert_eq!(answer.output, constants.map(|(_, v)| v.to_be_bytes::<32>()).concat());
}

#[test]
fn a_wide_constant_is_pushed_below_the_forks_that_lead_to_its_readers() {
    // Arrange
    let (low, words) = wide_constants();
    let lay = |sink, runs, byte_gas| {
        let options = Options { pressure: true, sink, runs, byte_gas, ..Options::default() };
        emit_structured(&low, &words.places, &options, 0).unwrap()
    };
    let pushes = |built: &Structured, k: u64| {
        let input = [k, 7].map(|w| U256::from(w).to_be_bytes::<32>()).concat();
        let (out, trace) = evmrun::World::new(&built.linked()).profile(&input);
        assert!(out.error.is_none());
        (trace.steps.iter().filter(|step| step.1 == 0x7f).count(), out.output)
    };
    let given = lay(false, 200, 1530);

    // Act: where a byte is dear, and where only the gas of a call counts.
    let (sunk, free) = (lay(true, 200, 1530), lay(true, 1_000_000, 200));

    // Assert: the third constant has readers on both sides of the first fork.
    // It stays at the entry unless a second copy of it is worth its bytes.
    let counts = |built: &Structured| [1, 2, 3, 4].map(|k| pushes(built, k).0);
    assert_eq!((counts(&given), counts(&sunk), counts(&free)), ([3; 4], [2, 2, 2, 1], [1, 2, 1, 1]));
    assert!(sunk.linked().len() <= given.linked().len() && free.linked().len() > given.linked().len());
    for k in 1..=4 {
        assert_eq!(pushes(&given, k).1, pushes(&sunk, k).1);
        assert_eq!(pushes(&given, k).1, pushes(&free, k).1);
        assert!(called(&sunk, k as usize).0 < called(&given, k as usize).0);
    }
}

#[test]
fn a_method_leaves_the_number_it_was_asked_by_where_it_lies() {
    // Arrange: two methods that do not read the number, after a dispatch that
    // keeps it for the next test.
    let mut text = vec!["W 0".to_string(), "effect Return - 0".into()];
    let mut line = |new: String| { text.push(new); text.len() - 1 };
    let mut rest = 1;
    for k in [2, 1] {
        let word = line(format!("W {}", 32 * k));
        let mut value = line(format!("wmul {word} {word}"));
        for _ in 0..3 {
            let sum = line(format!("wadd {value} {word}"));
            value = line(format!("wmul {sum} {value}"));
        }
        let store = line(format!("effect SStore - {word} {value}"));
        let end = line(format!("effect Return {store} {value}"));
        let id = line(format!("U {k}"));
        let asked = line(format!("E 0 {id}"));
        rest = line(format!("effect Select - {asked} {end} {rest}"));
    }
    line(format!("O {rest}"));
    let (low, words) = lowered_with_stops(&(text.join("\n") + "\n"), true);
    let lay = |form| {
        // One stack is kept, as if a long method had crowded out the others.
        let options = Options { beam: 1, arm_forms: [form; ARMS], ..Options::default() };
        emit_structured(&low, &words.places, &options, 0).unwrap()
    };

    // Act
    let (given, idle) = (lay(EITHER), lay(EITHER + IDLE));

    // Assert
    let popped = |built: &Structured| built.methods[0].entry.map(|at| built.code[at + 1] == 0x50);
    assert_eq!((popped(&given), popped(&idle)), (Some(true), Some(false)));
    let run = |built: &Structured| {
        let input = [1u64, 7, 9].map(|w| U256::from(w).to_be_bytes::<32>()).concat();
        evmrun::World::new(&built.linked()).call(&input)
    };
    let (before, after) = (run(&given), run(&idle));
    assert_eq!((before.output, before.gas), (after.output, after.gas + 2));
}

#[test]
fn a_value_to_store_is_made_before_the_hash_that_is_its_slot() {
    // Arrange: a word stored in a mapping, which a log reads again or not.
    for (then, saved) in [("effect Finish 4 0\nO 5\n", 3), ("effect LogWords(1) 4 3\neffect Finish 5 0\nO 6\n", 3)] {
        let (low, words) = lowered_with_stops(&format!("W 0\nU 2\nhash 0:0:32 1:0:32\nW 32\neffect SStore - 2 3\n{then}"), true);
        let lay = |form| {
            let options = Options { shapes: false, ..crate::codegen::form(&Options::default(), form) };
            emit_structured(&low, &words.places, &options, 0).unwrap()
        };

        // Act
        let run = |built: &Structured| {
            let mut world = evmrun::World::new(&built.linked());
            let input = [5u64, 9].map(|w| U256::from(w).to_be_bytes::<32>()).concat();
            let gas = world.call(&input).gas;
            world.transact(Default::default(), U256::ZERO, &input);
            (world.storage(evmrun::TARGET), gas)
        };
        let ((stored, gas), (same, less)) = (run(&lay(0)), run(&lay(EITHER)));

        // Assert
        let slot = evmrun::keccak(&[5u64, 2].map(|w| U256::from(w).to_be_bytes::<32>()).concat());
        assert_eq!(stored, [(U256::from_be_bytes(slot), U256::from(9))].into());
        assert_eq!((same, less), (stored, gas - saved), "{then}");
    }
}

#[test]
fn ordered_program_relocates_tables_past_push2_before_packing() {
    // A full 64 KiB table puts the second table beyond PUSH2. Neither
    // payload can be mistaken for control flow by the address pass.
    let table = vec![U256::MAX.to_string(); 2048].join(",");
    let text = format!("W 0\neffect Check - 0\neffect Data({table}) 1 0\neffect Data(42,73) 2 0\neffect Return 3 2 3\nO 4\n");
    let (low, words) = lowered_with_stops(&text, true);
    let built = emit_structured(&low, &words.places, &Options::default(), 0).unwrap();
    let code = built.linked();
    let operand = |at: usize| {
        assert_eq!(code[at - 1], 0x62);
        code[at..at + 3].iter().fold(0usize, |n, &b| 256 * n + b as usize)
    };
    assert!(built.wide_offsets);
    assert!(!built.jumps.is_empty());
    for &at in &built.jumps { assert_eq!(code[operand(at)], 0x5b); }
    assert_eq!(built.refs.len(), 2);
    for &(at, delta) in &built.refs { assert_eq!(operand(at), built.code.len() + delta); }
    assert_eq!(&code[built.code.len() + 65536..], &[42, 73]);
}

#[test]
fn wide_procedure_layout_resolves_loop_labels_once() {
    let layout = |n| {
        let table = vec!["1"; n].join(",");
        let graph = format!("W 0\nU 0\neffect Data({table}) - 1\neffect Carry 2 1\neffect Carry 3 1\neffect Head 4 3 4\n\
            W 32\nS 3 6\nU 1\nwadd 3 8\nwadd 4 0\neffect Carry 5 9\neffect Carry 11 10\neffect Next 12 11 12\n\
            effect Quit 5 4\nS 3 0\neffect Select 5 15 13 14\neffect Return 5 4 2\neffect Select 5 7 16 17\nO 18\n");
        let (low, words) = lowered_with_stops(&graph, true);
        emit_structured(&low, &words.places, &Options::default(), 0).unwrap()
    };
    let small = layout(2);
    let large = layout(65536);
    assert!(large.wide_offsets);
    let head = |b: &Structured| {
        let lp = b.heat.heads.values().next().unwrap();
        (lp.header, lp.body.unwrap())
    };
    let (header, body) = head(&large);
    assert!(header > head(&small).0);
    assert_eq!(large.code[header], 0x5b);
    assert_eq!(large.code[body], small.code[head(&small).1]);
    let input = [6, 4].map(|n| U256::from(n).to_be_bytes::<32>()).concat();
    let expected = evmrun::World::new(&small.linked()).call(&input).output;
    assert_eq!(expected.len(), 64);
    assert_eq!(evmrun::World::new(&large.linked()).call(&input).output, expected);
}

#[test]
fn heat_uses_literal_then_bound_then_successful_profile_then_default() {
    use crate::words::{AtOnce, Shared};
    let trial = |bound: &str, input: &[(u64, u64)], runs| {
        let graph = format!("W 0\nU 0\neffect Carry - 1\neffect Carry 2 1\neffect Head 3 2 3\n\
            {bound}\nS 2 5\nU 1\nwadd 2 7\nwadd 3 0\neffect Carry 4 8\neffect Carry 10 9\neffect Next 11 10 11\n\
            effect Quit 4 3\nS 2 0\neffect Select 4 14 12 13\neffect Return 4 3\neffect Select 4 6 15 16\nO 17\n");
        let (low, words) = lowered_with_stops(&graph, true);
        let mut analysis = Analysis::new(low);
        let file = tempfile::NamedTempFile::new().unwrap();
        if !input.is_empty() {
            let cases = input.iter().map(|&(weight, n)| {
                let data = [n, 50].map(|v| U256::from(v).to_be_bytes::<32>()).concat();
                (weight, "0", evmrun::to_hex(&data))
            }).collect::<Vec<_>>();
            serde_json::to_writer(file.as_file(), &cases).unwrap();
            let source = crate::graph::parse(&graph);
            let copy = Shared::with_stops(&source.graph, &source.outputs, &source.bodies, &source.requires, true, AtOnce::Nowhere, true).unwrap();
            if bound == "W 32" {
                // The next layout could measure six trips. After a failed
                // serial probe it must leave the shared sample unavailable.
                let profile = HeatProfile::new(file.path().into());
                let failed = Analysis::new(analysis.low().clone()).with_profile(&profile, &source.graph, &copy);
                assert!(failed.emit(&words.places, &Options { beam: 0, ..Default::default() }, 0).is_err());
                assert!(profile.ready());
                let later = failed.emit(&words.places, &Options::default(), 0).unwrap();
                let head = *later.heat.heads.keys().next().unwrap();
                assert_eq!(failed.measured(head), None);
                assert_eq!(later.heat.trips(head), TURNS);
            }
            analysis = analysis.with_profile(&HeatProfile::new(file.path().into()), &source.graph, &copy);
        }
        let opt = Options { runs, fast: true, ..Default::default() };
        let built = analysis.emit(&words.places, &opt, 0).unwrap();
        let head = *built.heat.heads.keys().next().unwrap();
        let n = built.heat.trips(head);
        assert_eq!(built.whole.visits, [n, n]);
        assert_eq!(analysis.emit(&words.places, &opt, 0).unwrap().heat.trips(head), n);
        let projected = analysis.emit(&words.places, &Options { array_base: 32, ..opt }, 0).unwrap();
        assert_eq!(projected.heat.trips(head), n);
        // Model a factored prefix by shifting the old head one slot.
        // The shared graph node still identifies the measured loop.
        let low = analysis.low().clone();
        let mut shifted = analysis.relowered(low.clone());
        shifted.low.origin.swap(head, head + 1);
        let sample = analysis.measured(head);
        if bound == "W 32" && !input.is_empty() { assert_eq!(sample, Some(6)); }
        let rebased = shifted.relowered(low);
        assert_eq!(rebased.measured(head), None);
        assert_eq!(rebased.measured(head + 1), sample);
        n
    };
    // The turn that breaks also enters the body. Both head and foot
    // testing must see the same weighted mean: (3 + 3 * 7) / 4.
    let cases = [(1, 2), (3, 6), (0, 21)];
    for runs in [1, 10000] {
        assert_eq!(trial("U 10", &cases, runs), 16);
        assert_eq!(trial("W 32", &cases, runs), 6);
        assert_eq!(trial("W 32", &[], runs), TURNS);
    }
    let (low, _) = lowered_with_stops("W 0\nU 1f\nD 0 1\nO 2\n", true);
    assert_eq!(Heat::known(&low, low.outputs[0]), Some(31));
    let (low, _) = lowered_with_stops("W 0\nU 20\nS 0 1\neffect Check - 2\neffect Return 3 0\nO 4\n", true);
    let [LOp::Effect(_, args, prev)] = &low.ops[low.outputs[0] as usize..] else { panic!() };
    assert_eq!(Heat::bounded(&low, args.words()[0], *prev), Some(31));
    assert_eq!(Heat::known(&low, args.words()[0]), None);

    // The ABI guard and the pair count are both too wide to price.
    // Keep the bound through propagation for smaller derived counts.
    let (low, _) = lowered_with_stops("W 0\nU 10000000000000000\nS 0 1\neffect Check - 2\nU 2\nwdiv 0 4\nU 100000000\nwdiv 0 6\neffect Return 3 0 5 7\nO 8\n", true);
    let [LOp::Effect(_, args, prev)] = &low.ops[low.outputs[0] as usize..] else { panic!() };
    assert_eq!(Heat::bounded(&low, args.words()[0], *prev), None);
    assert_eq!(Heat::bounded(&low, args.words()[1], *prev), None);
    assert_eq!(Heat::bounded(&low, args.words()[2], *prev), Some(u32::MAX.into()));
}

#[test]
fn heat_prices_counted_bodies_by_their_own_trip_counts() {
    let (_, _, mut code) = laid(summing(false));
    let opt = Options { hot: true, turns: 4, runs: 1, byte_gas: 0, ..Default::default() };
    code.plan = vec![PlanLine::Numbered { head: "LOOP", id: 1, rest: String::new() },
        PlanLine::Numbered { head: "LOOP", id: 2, rest: String::new() },
        PlanLine::Body("3".into()), PlanLine::Body("4".into())].into();
    code.loops_at = vec![(2, 10), (8, 50)];
    code.heat.counted = BTreeMap::from([(1, 3), (2, 7)]);
    assert_eq!(code.hot_cost(&opt).1, u128::from(code.gas) + 3 * 6 * 10 + 2 * 50);
    code.heat.counted.insert(1, 0);
    assert_eq!(code.hot_cost(&opt).1, u128::from(code.gas) - 50);
}

#[test]
fn ordered_procedure_results_use_the_callers_word_numbers() {
    use crate::words::{AtOnce, Shared};
    let mut text = String::from("W 0\nW 32\nW 64\nW 96\n");
    for (x,y,start) in [(0,1,4), (2,3,12)] {
        let mut prev = x;
        for j in start..start+8 {
            let op = if j%2 == 0 { "wmul" } else { "wadd" };
            text += &format!("{op} {prev} {y}\n");
            prev = j;
        }
    }
    text += "effect Return - 10 11 18 19\nO 20\nPROC 3 2 0 1 10 11\nPROC 3 2 2 3 18 19\n";
    let source = crate::graph::parse(&text);
    let shared = Shared::of(&source.graph, &source.outputs, &[], &[], true, AtOnce::Nowhere).unwrap();
    let sites: Vec<_> = text.lines().filter_map(WordSite::parse).collect();
    let (low, words, inline) = laid(&text);
    let analysis = Analysis::new(low);
    let (built, proof) = analysis.emit_procedures(&shared, &sites, &words.places, &Options::default(), ProcedureTrial::All).unwrap();
    assert_eq!((proof.bodies, proof.calls), (1,2));
    assert_eq!(proof.sites.lines().count(), 4);
    let input = [11,13,17,19].map(|n| U256::from(n).to_be_bytes::<32>()).concat();
    let result = |code: &Structured| evmrun::World::new(&code.linked()).profile(&input).0.output;
    assert_eq!(result(&inline).len(),128);
    assert_eq!(result(&built), result(&inline));
    let trials = [
        (ProcedureTrial::Substantial, Options::default()),
        (ProcedureTrial::All, Options { project: true, ..Default::default() }),
        (ProcedureTrial::Declared, Options::default()),
        (ProcedureTrial::All, Options { read_schedule: true, project: true, ..Default::default() }),
    ];
    let layouts = |workers| {
        let frame = Analysis::new(analysis.low().clone());
        frame.procedure_trials_with(&shared, &sites, &words.places, &trials, workers)
            .into_iter().map(|r| r.unwrap().map(|(b, p)| (b.linked(), b.gas, p.sites))).collect::<Vec<_>>()
    };
    let single = layouts(1);
    assert_eq!(single.iter().map(Option::is_some).collect::<Vec<_>>(), [false, true, false, true]);
    assert_eq!(layouts(2), single);
    let broken = WordSite::parse("PROC 3 1 2 18 19").unwrap();
    assert!(analysis.procedures(&shared, &[sites[0].clone(),broken], &words.places, &Options::default(), ProcedureTrial::All).is_none());
}

#[test]
fn a_loop_keeps_an_invariant_used_only_by_procedure_arguments() {
    use crate::words::{AtOnce, Shared};
    let mut text = String::from("W 0\nW 32\nwmul 1 1\nU 0\neffect Carry - 3\neffect Carry 4 3\neffect Head 5 4 5\nS 4 0\n");
    let mut prior = 5;
    for id in 8..24 {
        text += &format!("wadd {prior} 2\n");
        prior = id;
    }
    text += "U 1\nwadd 4 24\neffect Carry 6 25\neffect Carry 26 23\neffect Next 27 26 27\n\
        effect Return 6 5\neffect Select 6 7 28 29\nO 30\nPROC 0 2 5 2 15\nPROC 0 2 15 2 23\n";
    let source = crate::graph::parse(&text);
    let shared = Shared::of(&source.graph, &source.outputs, &[], &[], true, AtOnce::Nowhere).unwrap();
    let sites: Vec<_> = text.lines().filter_map(WordSite::parse).collect();
    let (low, words) = lowered_with_stops(&text, true);
    let (built, proof) = Analysis::new(low).emit_procedures(&shared, &sites, &words.places, &Options::default(), ProcedureTrial::All).unwrap();
    assert_eq!((proof.bodies,proof.calls),(1,2));
    for n in [0,1,7] {
        let (out, _) = traced(&built, &[n,3]);
        assert_eq!(out.error,None);
        assert_eq!(out.output,U256::from(n*16*9).to_be_bytes::<32>());
    }
}

fn nested_procedure_calls() -> (String, Vec<WordSite>) {
    let mut text = String::from("W 0\nW 32\nW 64\nW 96\n");
    let mut sites = Vec::new();
    for (x, y, start) in [(0, 1, 4), (2, 3, 84)] {
        let mut prev = x;
        for i in start..start + 80 {
            let op = if i % 2 == 0 { "wmul" } else { "wadd" };
            text += &format!("{op} {prev} {y}\n");
            prev = i;
        }
        for (proc, result) in [(1, start + 79), (0, start + 39)] {
            sites.push(WordSite::parse(&format!("PROC {proc} 2 {x} {y} {result}")).unwrap());
        }
    }
    (text, sites)
}

#[test]
fn a_nested_return_beyond_push2_uses_the_relocated_continuation() {
    let (_, _, mut frame) = laid("W 0\neffect Return - 0\nO 1\n");
    // This frame calls a leaf at PC 5. The return label belongs to
    // this frame and the second PUSH2 denotes a different frame.
    frame.code = vec![0x5b, 0x61, 0, 8, 0x61, 0, 0, 0x56, 0x5b, 0x5f, 0x52, 0x60, 32, 0x5f, 0xf3];
    frame.jumps = vec![2];
    frame.calls = vec![(5, 0)];
    let base = 1 << 16;
    wide::widen_frame(&mut frame, base).unwrap();
    assert_eq!(frame.calls, [(6, 0)]);
    let (back, _) = wide::target(&frame.code, frame.jumps[0]).unwrap();
    assert_eq!(back, 10);
    wide::patch(&mut frame.code, frame.jumps[0], base + back).unwrap();
    wide::patch(&mut frame.code, frame.calls[0].0, 5).unwrap();
    let mut code = vec![0x62, 1, 0, 0, 0x56, 0x5b, 0x60, 7, 0x90, 0x56];
    code.resize(base, 0);
    code.extend(frame.code);
    assert_eq!(evmrun::World::new(&code).call(&[]).output, U256::from(7).to_be_bytes::<32>());
}

#[test]
fn large_ordered_tables_keep_procedure_entries_and_return_addresses() {
    use crate::words::{AtOnce, Shared};
    let (mut text, sites) = nested_procedure_calls();
    let table = vec![U256::MAX.to_string(); 2048].join(",");
    text += &format!("effect Data({table}) - 0\neffect Data(42,73) 164 0\neffect Return 165 83 163 164 165\nO 166\n");
    let src = crate::graph::parse(&text);
    let shared = Shared::of(&src.graph, &src.outputs, &[], &[], true, AtOnce::Nowhere).unwrap();
    let (low, words, inline) = laid(&text);
    let (built, proof) = Analysis::new(low)
        .emit_procedures(&shared, &sites, &words.places, &Options::default(), ProcedureTrial::All).unwrap();
    assert!(built.wide_offsets);
    assert_eq!((proof.bodies, proof.calls), (2, 3));
    let code = built.linked();
    assert!(built.calls.iter().any(|&(at, _)| code[at - 1] == 0x62));
    assert!(built.calls.iter().any(|&(at, _)| code[at - 1] == 0x61));
    let input = [1, 13, 17, 19].map(|n| U256::from(n).to_be_bytes::<32>()).concat();
    let expected = evmrun::World::new(&inline.linked()).call(&input).output;
    assert_eq!(expected.len(), 128);
    assert_eq!(expected[127], 73);
    assert_eq!(evmrun::World::new(&code).call(&input).output, expected);
}

#[test]
fn nested_word_procedures_share_the_child_and_keep_the_parent_return() {
    use crate::words::{AtOnce, Shared};
    let (mut text, sites) = nested_procedure_calls();
    text += "effect Return - 83 163\nO 164\n";
    let source = crate::graph::parse(&text);
    let shared = Shared::of(&source.graph, &source.outputs, &[], &[], true, AtOnce::Nowhere).unwrap();
    let (low, words, inline) = laid(&text);
    let analysis = Analysis::new(low);
    let (built, proof) = analysis
        .emit_procedures(&shared, &sites, &words.places, &Options::default(), ProcedureTrial::All).unwrap();
    assert_eq!((proof.bodies, proof.calls), (2, 3));
    let input = [11, 13, 17, 19].map(|n| U256::from(n).to_be_bytes::<32>()).concat();
    let result = |code: &Structured| evmrun::World::new(&code.linked()).profile(&input).0.output;
    assert_eq!(result(&inline).len(), 64);
    assert_eq!(result(&built), result(&inline));
    let (leaves, proof) = analysis
        .emit_procedures(&shared, &sites, &words.places, &Options::default(), ProcedureTrial::Leaves).unwrap();
    assert_eq!((proof.bodies, proof.calls), (1, 2));
    assert_eq!(result(&leaves), result(&inline));
}

#[test]
fn a_complete_procedure_can_move_without_its_callers() {
    use crate::words::{AtOnce, Shared};
    let mut text = String::from("W 0\nW 32\nW 64\nW 96\n");
    let mut sites = Vec::new();
    let mut outputs = Vec::new();
    let mut next = 4;
    for (x, y) in [(0, 1), (2, 3), (1, 2), (3, 0)] {
        let mut prev = x;
        for _ in 0..54 {
            let op = if next % 2 == 0 { "wmul" } else { "wadd" };
            text += &format!("{op} {prev} {y}\n");
            prev = next;
            next += 1;
        }
        sites.push(WordSite::parse(&format!("PROC 0 2 {x} {y} {prev}")).unwrap());
        outputs.push(prev.to_string());
    }
    text += &format!("effect Return - {}\nO {next}\n", outputs.join(" "));
    let src = crate::graph::parse(&text);
    let shared = Shared::of(&src.graph, &src.outputs, &[], &[], true, AtOnce::Nowhere).unwrap();
    let (low, words, inline) = laid(&text);
    let (built, _) = Analysis::new(low)
        .emit_procedures(&shared, &sites, &words.places, &Options::default(), ProcedureTrial::All).unwrap();
    let ceiling = built.linked().len() - 1;
    let plan = built.place_procedures(128, ceiling).unwrap();
    assert_eq!(plan.procedures.len(), 1);
    assert!(plan.root.len() <= ceiling);
    let mut world = evmrun::World::new(&plan.root);
    for p in plan.procedures.values() {
        assert!(p.code.len() <= ceiling);
        assert!(!p.calldata);
        world.deploy(p.address().unwrap(), &p.code);
    }
    for values in [[11, 13, 17, 19], [0, 1, 2, 3]] {
        let input = values.map(|x| U256::from(x).to_be_bytes::<32>()).concat();
        let expected = evmrun::World::new(&inline.linked()).call(&input).output;
        assert_eq!(expected.len(), 128);
        assert_eq!(world.call(&input).output, expected);
    }
    assert!(built.place_procedures(128, 16).is_err());
}

#[test]
fn procedure_sites_follow_a_counted_back_edge_and_nested_calls() {
    let text = "B\nWV 0\nU 1\nwadd 0 1\nN 2\n\
                B\nWV 0\nWV 1\nwcall 0 0 0\nN 2 1\n\
                B\nWV 0\nWV 1\nWL 1 1 0 0 1\nN 2\n\
                W 0\nW 32\nwcall 2 0 0 1\nwcall 2 0 2 1\nO 2 3\n";
    let (low, words, built) = laid(text);
    let outline = built.procedure_sites(&low, &words.places).unwrap();
    assert_eq!((outline.bodies, outline.calls), (2, 3));
    for n in [0u64, 1, 7] {
        let (out, _) = traced(&built, &[11,n]);
        assert_eq!(out.error, None);
        let expected = [11+n,11+2*n].map(|x| U256::from(x).to_be_bytes::<32>()).concat();
        assert_eq!(out.output, expected);
    }
}

#[test]
fn factoring_keeps_an_existing_loop_and_its_requirement() {
    use crate::words::{AtOnce, Shared};
    let mut text = String::from("B\nWV 0\nU 1\nwadd 0 1\nN 2\nW 0\nW 32\nWL 0 1 0 0\n");
    let mut last = 2;
    for i in 3..19 {
        text += &format!("wadd {last} 0\n");
        last = i;
    }
    text += "O 10 18\nQ 0:42\nPROC 1 2 2 0 10\nPROC 1 2 10 0 18\n";
    let src = crate::graph::parse(&text);
    let shared = Shared::of(&src.graph, &src.outputs, &src.bodies, &src.requires, true, AtOnce::Nowhere).unwrap();
    let (low, words, flat) = laid(&text);
    let (built, proof) = Analysis::new(low)
        .emit_procedures(&shared, &WordSite::read(&text), &words.places, &Options::default(), ProcedureTrial::All).unwrap();
    assert_eq!((proof.bodies, proof.calls), (1, 2));
    for input in [[0,1],[11,0],[11,7]] {
        let run = |code: &Structured| traced(code, &input).0;
        let (a,b) = (run(&built), run(&flat));
        assert_eq!((a.error, a.output), (b.error, b.output));
    }
}

#[test]
fn a_shared_input_read_copies_only_when_the_procedure_needs_it() {
    use crate::words::{AtOnce, Shared};
    let mut text = String::from("W 0\nW 32\nW 64\n");
    for start in [3, 57] {
        let mut prev = usize::from(start == 57);
        for i in start..start + 54 {
            let op = if i % 2 == 0 { "wmul" } else { "wadd" };
            text += &format!("{op} {prev} 2\n");
            prev = i;
        }
    }
    text += "effect Return - 56 110\nO 111\nPROC 0 1 0 56\nPROC 0 1 1 110\n";
    let src = crate::graph::parse(&text);
    let shared = Shared::of(&src.graph, &src.outputs, &[], &[], true, AtOnce::Nowhere).unwrap();
    let (low, words, inline) = laid(&text);
    let (built, proof) = Analysis::new(low)
        .emit_procedures(&shared, &WordSite::read(&text), &words.places, &Options::default(), ProcedureTrial::All).unwrap();
    let plan = built.place_procedures(128, built.linked().len() - 1).unwrap();
    let (text, _) = plan.witness(&built, &proof.sites).unwrap();
    assert!(text.lines().nth(1).unwrap().contains(" true "));
    let child = plan.procedures.values().next().unwrap();
    assert_eq!(child.prefix(), 32);
    let mut world = evmrun::World::new(&plan.root);
    world.deploy(child.address().unwrap(), &child.code);
    for size in [0, 32, 64, 96] {
        let data = [13, 17, 19].map(|x| U256::from(x).to_be_bytes::<32>()).concat();
        let input = &data[..size];
        let expected = evmrun::World::new(&inline.linked()).call(input);
        assert_eq!(expected.output.len(), 64);
        let out = world.call(input);
        assert_eq!(out.error, None);
        assert_eq!(out.output, expected.output);
    }
}

#[test]
fn a_constant_run_is_linked_before_the_closed_call() {
    let a = "12".repeat(32);
    let b = "34".repeat(32);
    let c = "56".repeat(32);
    let d = "78".repeat(32);
    let graph = format!("U {a}\nU {b}\nU {c}\nU {d}\nW 0\neffect Caller -\neffect Closed(4) 5 0 1 2 3 4\neffect Return 6 6\nO 7\n");
    let code = laid(&graph).2.linked();
    assert!(code.ends_with(&[[0x12; 32], [0x34; 32], [0x56; 32], [0x78; 32]].concat()), "{code:x?}");
    let (out, trace) = evmrun::World::new(&code).profile(&[0; 32]);
    assert_eq!(out.output, [0x12; 32]);
    assert_eq!(trace.steps.iter().filter(|s| s.1 == 0x39).count(), 1);
}

#[test]
fn a_table_read_in_every_turn_copies_only_once() {
    let graph = "U 10\nU 0\neffect Carry - 1\neffect Carry 2 1\neffect Head 3 2 3\n\
        S 2 0\nU 1\nwadd 2 6\neffect Data(1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16) 4 2\n\
        wadd 3 8\neffect Carry 8 7\neffect Carry 10 9\neffect Next 11 10 11\n\
        effect Return 4 3\neffect Select 4 5 12 13\nO 14\n";
    let code = laid(graph).2.linked();
    let (out, trace) = evmrun::World::new(&code).profile(&[]);
    assert_eq!(out.output, U256::from(136).to_be_bytes::<32>());
    assert_eq!(trace.steps.iter().filter(|s| s.1 == 0x39).count(), 1);
    assert_eq!(trace.steps.iter().filter(|s| s.1 == 0x51).count(), 16);
}

#[test]
fn a_hot_turn_stores_its_stable_hash_prefix_at_entry() {
    let graph = "W 0\nU 0\neffect Carry - 1\neffect Carry 2 1\neffect Head 3 2 3\n\
        U 10\nS 2 5\nU 1\nwadd 2 7\nkeccak 0 3\neffect Carry 4 8\neffect Carry 10 9\n\
        effect Next 11 10 11\neffect Return 4 3\neffect Select 4 6 12 13\nO 14\n";
    let (low, _, built) = laid(graph);
    let code = built.linked();
    let (out, trace) = evmrun::World::new(&code).profile(&[7; 32]);
    assert_eq!(out.error, None);
    assert_eq!(trace.steps.iter().filter(|s| s.1 == 0x20).count(), 16);
    // One prefix store, a varying suffix on each turn, and the return.
    assert_eq!(trace.steps.iter().filter(|s| s.1 == 0x52).count(), 18, "{:?} {code:x?}", low.ops);
}

#[test]
fn placement_moves_a_procedure_from_beyond_the_two_byte_address_space() {
    let (_, _, mut built) = laid("W 0\neffect Return - 0\nO 1\n");
    built.code = vec![0x5f];
    built.plan = Plan::default();
    built.wide_offsets = true;
    built.jumps.clear();
    built.calls.clear();
    let mut sites = String::new();
    for id in 0..4 {
        let pc = built.code.len();
        built.code.extend([0x62, 0, 0, 0, 0x62, 0, 0, 0, 0x56, 0x5b]);
        wide::patch(&mut built.code, pc + 1, pc + 9).unwrap();
        built.jumps.push(pc + 1);
        built.calls.push((pc + 5, id));
        sites += &format!("{} 0\n", pc + 8);
    }
    built.code.extend([0x5f, 0x52, 0x60, 32, 0x5f, 0xf3]);
    for &(at, id) in &built.calls {
        let start = built.code.len();
        wide::patch(&mut built.code, at, start).unwrap();
        built.plan.lines_mut().push(PlanLine::Numbered {
            head: "FN", id, rest: format!("{start} 1 1"),
        });
        built.code.extend([0x5b, 0x90, 0x60, id as u8 + 1, 0x01]);
        for _ in 0..650 {
            built.code.push(0x7f);
            built.code.extend([0x5b; 32]);
            built.code.push(0x50);
        }
        built.code.extend([0x90, 0x56]);
    }
    // Each child fits independently. A child and the other three
    // stubs together still exceed this account budget.
    let plan = built.place_procedures(128, 22_160).unwrap();
    assert_eq!(plan.procedures.len(), 4);
    assert!(*plan.procedures.keys().last().unwrap() > 65535);
    let (witness, _) = plan.witness(&built, &sites).unwrap();
    assert_eq!(witness.lines().next().unwrap(), "10 20 30 40");
    let mut world = evmrun::World::new(&plan.root);
    for child in plan.procedures.values() {
        world.deploy(child.address().unwrap(), &child.code);
    }
    assert_eq!(world.call(&[]).output, U256::from(10).to_be_bytes::<32>());
}
