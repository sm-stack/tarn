//! The runtime of tests/join against the same methods in Rust: each way to a
//! join, what storage holds after it and what is returned. Run by
//! `make -C tests/join check`.
use evmrun::{keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};
use std::collections::BTreeMap;

const USER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const THEM: Address = address!("00000000000000000000000000000000000000aa");

type Slots = BTreeMap<U256, U256>;
/// What a call returns, or none where it reverts.
type Answer = Option<Vec<U256>>;

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn world() -> World {
    World::new(&load_code("../tests/join/formal/Witness.hex"))
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    let words = args.iter().flat_map(|w| w.to_be_bytes::<32>());
    keccak(signature.as_bytes())[..4].iter().copied().chain(words).collect()
}

fn send(world: &mut World, signature: &str, args: &[U256]) -> Answer {
    match world.transact(USER, U256::ZERO, &encode(signature, args)).0 {
        ExecutionResult::Success { output, .. } => Some(output.data().chunks(32).map(U256::from_be_slice).collect()),
        ExecutionResult::Revert { .. } => None,
        ExecutionResult::Halt { reason, .. } => panic!("{signature} {args:?}: {reason:?}"),
    }
}

/// The methods as the source has them. `None` is a revert.
fn mark(x: U256, y: U256, s: &mut Slots) -> Answer {
    if x < y { s.insert(n(0), x) } else { s.insert(n(1), y) };
    let first = s.get(&n(0)).copied().unwrap_or_default();
    s.insert(n(2), first);
    Some(vec![x])
}

fn most(x: U256, y: U256, s: &mut Slots) -> Answer {
    if x < y {
        s.insert(n(3), y);
    }
    s.insert(n(0), x.max(y));
    Some(vec![x.max(y)])
}

fn pair(x: U256, y: U256, s: &mut Slots) -> Answer {
    let (a, b) = if x < y { (x.checked_add(y)?, x) } else { (x, y.checked_add(n(1))?) };
    s.extend([(n(0), a), (n(1), b)]);
    Some(vec![a, b])
}

fn deep(x: U256, y: U256, s: &mut Slots) -> Answer {
    let (mut a, mut b, mut flag) = (x, y, 1);
    if x != n(0) {
        s.insert(n(if x < n(9) { 2 } else { 3 }), x);
        if y == n(7) {
            return None;
        }
        if y == n(8) {
            return Some(vec![y, n(0)]);
        }
        s.insert(n(5), n(6));
        a = y;
    }
    if a < y {
        (a, b, flag) = (a.checked_add(b)?, x, 0);
    }
    s.extend([(n(0), a), (n(1), b), (n(2), n(flag))]);
    Some(vec![a, b])
}

fn around(x: U256, y: U256, s: &mut Slots) -> Answer {
    let mut a = x;
    for i in 0..4 {
        if x < y {
            a = y;
        }
        s.extend([(n(i), if x < y { n(7) } else { a }), (n(9), n(1)), (n(10), a)]);
    }
    if a < n(5) { s.insert(n(11), n(1)) } else { s.insert(n(12), x) };
    s.insert(n(13), a);
    Some(vec![a])
}

fn side(x: U256, y: U256, s: &mut Slots) -> Answer {
    let mut a = x;
    if x < y {
        for i in 0..3 {
            a = a.checked_add(y)?;
            s.insert(n(i), a);
        }
    }
    s.extend([(n(13), a), (n(14), y)]);
    Some(vec![a])
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/join check"]
fn each_way_to_a_join_does_what_the_source_says() {
    let methods: [(&str, fn(U256, U256, &mut Slots) -> Answer); 6] =
        [("mark", mark), ("most", most), ("pair", pair), ("deep", deep), ("around", around), ("side", side)];
    let half = U256::from(1) << 255;
    let words = [n(0), n(1), n(4), n(5), n(6), n(7), n(8), n(9), n(10), half, U256::MAX - n(1), U256::MAX];
    for (name, model) in methods {
        for (x, y) in words.iter().flat_map(|x| words.map(|y| (*x, y))) {
            let before = Slots::from([(n(0), n(77)), (n(2), n(78)), (n(11), n(79))]);
            let mut world = world();
            before.iter().for_each(|(k, v)| world.set_storage(TARGET, *k, *v));
            let mut slots = before.clone();
            let expected = model(x, y, &mut slots);
            if expected.is_none() {
                slots = before;
            }
            slots.retain(|_, v| !v.is_zero());

            let answer = send(&mut world, &format!("{name}(uint256,uint256)"), &[x, y]);

            assert_eq!(answer, expected, "{name} {x} {y}");
            assert_eq!(world.storage(TARGET), slots, "{name} {x} {y}");
        }
    }
}

/// Calls `mark(3, 5)` back, whoever pays it, and ends as that call does.
fn caller_back() -> Vec<u8> {
    let data = encode("mark(uint256,uint256)", &[n(3), n(5)]);
    let mut code: Vec<u8> = data.chunks(32).enumerate().flat_map(|(i, c)| {
        let mut word = [0; 32];
        word[..c.len()].copy_from_slice(c);
        [&[0x7f], &word[..], &[0x60, 32 * i as u8, 0x52]].concat()
    }).collect();
    code.extend([0x5f, 0x5f, 0x60, data.len() as u8, 0x5f, 0x5f, 0x33, 0x5a, 0xf1, 0x15, 0x5f, 0x57, 0x00]);
    code
}

/// What is read after the join is what the callee left, and not what was
/// there before the call.
#[test]
#[ignore = "requires the generated witness, run make -C tests/join check"]
fn storage_is_read_again_after_a_call_in_one_side() {
    let to = U256::from_be_slice(THEM.as_slice());
    let ready = |code: &[u8]| {
        let mut world = world();
        world.deploy(THEM, code);
        world.fund(TARGET, n(100));
        world.set_storage(TARGET, n(0), n(4));
        world.set_storage(TARGET, n(1), n(5));
        world
    };
    let (mut none, mut paid, mut fails) = (ready(&caller_back()), ready(&caller_back()), ready(&[0x5f, 0x5f, 0xfd]));

    let quiet = send(&mut none, "pay(address,uint256)", &[to, n(0)]);
    let answer = send(&mut paid, "pay(address,uint256)", &[to, n(40)]);
    let refused = send(&mut fails, "pay(address,uint256)", &[to, n(40)]);

    assert_eq!((quiet, none.balance(THEM)), (Some(vec![n(4), n(5)]), n(0)));
    assert_eq!(none.storage(TARGET), Slots::from([(n(0), n(1)), (n(1), n(5))]));
    // The callee wrote slots 0 and 2, and the rest goes over slot 0.
    assert_eq!((answer, paid.balance(THEM)), (Some(vec![n(4), n(5)]), n(40)));
    assert_eq!(paid.storage(TARGET), Slots::from([(n(0), n(2)), (n(1), n(5)), (n(2), n(3))]));
    assert_eq!((refused, fails.balance(THEM)), (None, n(0)));
}

/// A reply from before the test is used on both sides and after them.
#[test]
#[ignore = "requires the generated witness, run make -C tests/join check"]
fn a_reply_is_used_on_both_sides() {
    let to = U256::from_be_slice(THEM.as_slice());
    // Returns 33 to whoever asks.
    let code = [0x60, 33, 0x5f, 0x52, 0x60, 32, 0x5f, 0xf3];
    for (x, slot, result) in [(3, 4, 33), (9, 2, 9)] {
        let mut world = world();
        world.deploy(THEM, &code);

        let answer = send(&mut world, "ask(address,uint256)", &[to, n(x)]);

        assert_eq!(answer, Some(vec![n(result), n(33)]));
        assert_eq!(world.storage(TARGET), Slots::from([(n(slot), n(33)), (n(3), n(result))]));
    }
}

/// The word that both sides leave carries its sign, and the least number of
/// 128 bits has no opposite.
#[test]
#[ignore = "requires the generated witness, run make -C tests/join check"]
fn a_signed_word_leaves_both_sides() {
    let least = U256::from(1) << 127;
    let minus = |x: U256| U256::ZERO.wrapping_sub(x);
    // What slot 0 holds, its low 128 bits as a number, and the opposite.
    let cases = [
        (n(0), n(0), Some(n(0))),
        (n(5), n(5), Some(minus(n(5)))),
        (minus(n(5)), minus(n(5)), Some(n(5))),
        ((n(1) << 200) + n(9), n(9), Some(minus(n(9)))),
        (least - n(1), least - n(1), Some(minus(least - n(1)))),
        (least, minus(least), None),
    ];
    for (slot, plain, opposite) in cases {
        for (back, expected) in [(0, Some(plain)), (1, opposite)] {
            let mut world = world();
            world.set_storage(TARGET, n(0), slot);

            let answer = send(&mut world, "minus(bool)", &[n(back)]);

            assert_eq!(answer, expected.map(|x| vec![x]), "{slot} {back}");
            assert_eq!(world.storage(TARGET).get(&n(1)).copied(), expected.filter(|x| !x.is_zero()), "{slot} {back}");
        }
    }
}

/// `walk` of tests/join/turns as its source has it, with the eight words that
/// its turns carry in `x`. `None` is a revert.
fn walk(a: U256, b: U256, p: &[U256; 14], x: &mut [U256; 8], s: &mut Slots) -> Answer {
    for i in 0..3 {
        if x[0] < p[0] { x[0] = x[0].checked_add(p[1])? } else { x[1] = x[1].checked_add(p[2])? }
        if x[1] < a { x[2] = x[2].checked_add(p[3])? } else { x[3] = x[3].checked_add(p[4])? }
        if x[2] < p[5] { x[4] = x[4].checked_add(b)? } else { x[5] = x[5].checked_add(p[6])? }
        if x[3] < p[7] { x[6] = x[6].checked_add(p[8])? } else { x[7] = x[7].checked_add(p[9])? }
        if x[4] < p[10] { x[1] = x[1].checked_add(x[5])? } else { x[0] = x[0].checked_add(a)? }
        if x[5] < p[11] { x[2] = x[2].checked_add(p[12])? } else { x[3] = x[3].checked_add(x[6])? }
        if x[6] < p[13] { x[7] = x[7].checked_add(p[1])? } else { x[4] = x[4].checked_add(p[3])? }
        if x[7] < b { x[5] = x[5].checked_add(p[0])? } else { x[6] = x[6].checked_add(x[1])? }
        s.insert(n(i), x[5]);
    }
    s.extend((14..).map(n).zip(*x));
    Some(vec![x[0], x[7]])
}

/// A loop with more words than a SWAP reaches: each of its sides runs, and what
/// went through memory comes back as it was.
#[test]
#[ignore = "requires the generated witness, run make -C tests/join check"]
fn a_turn_reads_more_words_than_a_swap_reaches() {
    let code = load_code("../tests/join/turns/out/Witness.hex");
    // Words that differ, from a seed: small ones take every side, and a large
    // one in some cases overflows a sum.
    let mut seed = 7u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        seed >> 33
    };
    let (mut returned, mut reverted) = (0, 0);
    for case in 0..400 {
        let mut words: [U256; 24] = std::array::from_fn(|_| n(next() % 60));
        if case % 8 == 0 { words[2 + next() as usize % 22] = U256::MAX - n(next() % 40); }
        let slots: Slots = (0..).map(n).zip(words[2..].iter().copied()).collect();
        let mut world = World::new(&code);
        slots.iter().for_each(|(&slot, &word)| world.set_storage(TARGET, slot, word));

        let answer = send(&mut world, "walk(uint256,uint256)", &words[..2]);

        let mut after = slots.clone();
        let (p, mut x) = (words[2..16].try_into().unwrap(), words[16..].try_into().unwrap());
        let expected = walk(words[0], words[1], p, &mut x, &mut after);
        if expected.is_none() { after = slots; }
        after.retain(|_, word| !word.is_zero());
        assert_eq!((answer, world.storage(TARGET)), (expected.clone(), after), "{case} {words:?}");
        *if expected.is_some() { &mut returned } else { &mut reverted } += 1;
    }
    assert!(returned > 300 && reverted > 20, "{returned} {reverted}");
}
