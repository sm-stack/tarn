//! The runtime of tests/hybrid: every method of the table once, those asked
//! for first and those found by halves, `receive`, and selectors beside those
//! of the table, which go to the fallback. Then what the build's model of a table
//! says of each method, beside the run. Run by `make -C tests/hybrid check`.
use evmrun::{frames::instructions, init_code, keccak, load_code, World, TARGET};
use revm::context::result::{ExecutionResult, Output};
use revm::primitives::{address, Address, TxKind, U256};

const ANN: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const BOB: Address = address!("70997970c51812dc3a010c7d01b50e0d17dc79c8");
const METHODS: [&str; 18] = [
    "transfer(address,uint256)", "balanceOf(address)", "approve(address,uint256)", "transferFrom(address,address,uint256)",
    "allowance(address,address)", "owner()", "total()", "cap()", "fee()", "setOwner(address)", "setCap(uint256)", "setFee(uint256)",
    "mint(address,uint256)", "burn(uint256)", "deposit()", "cash(uint256)", "sum(uint256[])", "twice(uint256)",
];

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn word(a: Address) -> U256 {
    U256::from_be_bytes(a.into_word().0)
}

fn selector(signature: &str) -> u32 {
    u32::from_be_bytes(keccak(signature.as_bytes())[..4].try_into().unwrap())
}

fn encode(selector: u32, args: &[U256]) -> Vec<u8> {
    selector.to_be_bytes().into_iter().chain(args.iter().flat_map(|w| w.to_be_bytes::<32>())).collect()
}

/// Ann owns the desk, whose cap is 1000.
fn world() -> World {
    let mut world = World::new(&load_code("../tests/hybrid/formal/Witness.hex"));
    world.set_storage(TARGET, n(0), word(ANN));
    world.set_storage(TARGET, n(2), n(1000));
    for who in [ANN, BOB] {
        world.fund(who, n(1000));
    }
    world
}

fn send(world: &mut World, from: Address, value: u64, data: &[u8]) -> Result<Vec<u8>, Vec<u8>> {
    match world.transact(from, n(value), data).0 {
        ExecutionResult::Success { output, .. } => Ok(output.data().to_vec()),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{data:02x?}: {reason:?}"),
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/hybrid check"]
fn every_method_is_found_and_does_its_own() {
    let (ann, bob) = (word(ANN), word(BOB));
    let mut world = world();
    let mut met = vec![];
    for (from, value, signature, args, answer) in [
        (ANN, 0, "owner()", vec![], ann),
        (ANN, 0, "cap()", vec![], n(1000)),
        (ANN, 0, "setCap(uint256)", vec![n(900)], n(1000)),
        (ANN, 0, "cap()", vec![], n(900)),
        (ANN, 0, "setFee(uint256)", vec![n(7)], n(0)),
        (BOB, 0, "fee()", vec![], n(7)),
        (ANN, 0, "mint(address,uint256)", vec![bob, n(500)], n(500)),
        (BOB, 0, "total()", vec![], n(500)),
        (BOB, 0, "balanceOf(address)", vec![bob], n(500)),
        (BOB, 0, "transfer(address,uint256)", vec![ann, n(200)], n(1)),
        (BOB, 0, "approve(address,uint256)", vec![ann, n(90)], n(1)),
        (ANN, 0, "transferFrom(address,address,uint256)", vec![bob, ann, n(50)], n(1)),
        (ANN, 0, "allowance(address,address)", vec![bob, ann], n(40)),
        (BOB, 0, "burn(uint256)", vec![n(100)], n(400)),
        (BOB, 0, "balanceOf(address)", vec![bob], n(150)),
        (BOB, 30, "deposit()", vec![], n(30)),
        (BOB, 0, "cash(uint256)", vec![n(20)], n(20)),
        (BOB, 0, "balanceOf(address)", vec![bob], n(160)),
        (BOB, 0, "sum(uint256[])", vec![n(32), n(3), n(4), n(5), n(6)], n(15)),
        (BOB, 0, "twice(uint256)", vec![n(21)], n(42)),
        (ANN, 0, "setOwner(address)", vec![bob], n(1)),
        (ANN, 0, "owner()", vec![], bob),
    ] {
        // Act
        let got = send(&mut world, from, value, &encode(selector(signature), &args));

        // Assert
        assert_eq!(got, Ok(answer.to_be_bytes::<32>().to_vec()), "{signature}");
        met.push(signature);
    }
    assert!(METHODS.iter().all(|method| met.contains(method)));

    // Empty calldata is `receive`, and only that.
    assert_eq!(send(&mut world, BOB, 5, &[]), Ok(vec![]));
    assert_eq!(send(&mut world, BOB, 0, &encode(selector("balanceOf(address)"), &[bob])), Ok(n(165).to_be_bytes::<32>().to_vec()));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/hybrid check"]
fn a_selector_of_no_method_is_the_fallback() {
    // Arrange: the handler gives back what it is sent.
    let mut world = world();
    let handler = address!("00000000000000000000000000000000000000aa");
    world.deploy(handler, &[0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, 0xf3]);
    let known = METHODS.map(selector);
    // Every place where a comparison could take the wrong side is next to a
    // selector of the table: a pivot is one past such a selector.
    let near = known.iter().flat_map(|&s| [s.wrapping_sub(1), s.wrapping_add(1), s ^ 1 << 31, s ^ 1 << 8]);
    let mut unknown: Vec<Vec<u8>> = near.chain([0, 1, u32::MAX]).filter(|s| !known.contains(s))
        .map(|selector| encode(selector, &[n(1); 3])).collect();
    // Calldata too short for a selector is no method's, and not `receive`.
    unknown.extend([vec![0], vec![0xa9, 0x05, 0x9c]]);
    for (to, answers) in [(Address::ZERO, false), (handler, true)] {
        world.set_storage(TARGET, n(6), word(to));
        for data in &unknown {
            // Act, Assert
            let answer = if answers { data.clone() } else { vec![] };
            assert_eq!(send(&mut world, ANN, 0, data), Ok(answer), "{data:02x?}");
            assert_eq!(send(&mut world, ANN, 1, data), Err(vec![]), "{data:02x?} with value");
        }
        // The selector of a method is that method's, also where it reverts:
        // without its arguments, and paid where it is not payable.
        assert_eq!(send(&mut world, ANN, 0, &encode(known[17], &[])), Err(vec![]));
        assert_eq!(send(&mut world, ANN, 1, &encode(known[17], &[n(1)])), Err(vec![]));
    }
}

/// The tests before method `place` and its own, by the `asks` of the witness:
/// of each whether it is a fork, and the pivot or the selector it asks for.
fn way(asks: &str, place: usize) -> Vec<(bool, u32)> {
    fn go(words: &mut dyn Iterator<Item = &str>, place: usize) -> Option<Vec<(bool, u32)>> {
        let selectors = METHODS.map(selector);
        match words.next().expect("an order") {
            "miss" => None,
            "first" => {
                let m: usize = words.next().unwrap().parse().unwrap();
                let rest = go(words, place);
                let rest = if m == place { Some(vec![]) } else { rest };
                rest.map(|way| [vec![(false, selectors[m])], way].concat())
            }
            "fork" => {
                let pivot: u32 = words.next().unwrap().parse().unwrap();
                let (low, high) = (go(words, place), go(words, place));
                low.or(high).map(|way| [vec![(true, pivot)], way].concat())
            }
            word => panic!("{word} in the order"),
        }
    }
    let plain = asks.replace(['(', ')', '.'], " ");
    go(&mut plain.split_whitespace(), place).expect("every method is asked for")
}

/// `TEST` of src/project/ask.rs: DUP, PUSH4, EQ or LT, PUSH2 and JUMPI.
const TEST: u64 = 22;

#[test]
#[ignore = "requires the generated witness, run make -C tests/hybrid check"]
fn the_model_of_the_table_is_what_a_call_pays() {
    // Arrange
    let code = load_code("../tests/hybrid/formal/Witness.hex");
    let witness = std::fs::read_to_string("../tests/hybrid/formal/Witness.lean").unwrap();
    let asks = witness.lines().find_map(|line| line.strip_prefix("def asks : Asking.Asks := ")).expect("the build chose an order");
    let all = instructions(&code);
    for (place, signature) in METHODS.iter().enumerate() {
        // Act
        let (_, profile) = world().transact(ANN, n(0), &encode(selector(signature), &[n(1); 3]));

        // Assert: a test has its number in a PUSH4 and ends in a JUMPI.
        let ran = profile.by_offset();
        let mut met: Vec<((bool, u32), u64)> = vec![];
        for (i, &(pc, _, data)) in all.iter().enumerate().filter(|(_, (_, op, _))| *op == 0x63) {
            let Some(end) = (i + 1..i + 5).find(|&j| all.get(j).is_some_and(|x| x.1 == 0x57)) else { continue };
            let Some(kind) = all[i + 1..end].iter().map(|x| x.1).find(|op| [0x10, 0x14, 0x18].contains(op)) else { continue };
            if !ran.contains_key(&(TARGET, pc)) {
                continue;
            }
            // The selector is copied before the number or after it.
            let start = if all[i - 1].1 == 0x80 && !all[i + 1..end].iter().any(|x| x.1 == 0x81) { i - 1 } else { i };
            let gas = all[start..=end].iter().map(|x| ran[&(TARGET, x.0)].exclusive).sum();
            met.push(((kind == 0x10, u32::from_be_bytes(data.try_into().unwrap())), gas));
        }
        let mut told = way(asks, place);
        let gas: u64 = met.iter().map(|x| x.1).sum();
        // The last test of a leaf has the selector to itself: no DUP.
        let last = met.iter().filter(|x| x.1 == TEST - 3).count() as u64;
        assert!(last <= 1, "{signature}: {met:?}");
        assert_eq!(gas + 3 * last, TEST * told.len() as u64, "{signature}: {met:?}");
        // The code may lay a half out in either place.
        let mut asked: Vec<_> = met.iter().map(|x| x.0).collect();
        told.sort_unstable();
        asked.sort_unstable();
        assert_eq!(asked, told, "{signature}");
    }
}

const ENDS: [&str; 9] = [
    "setHandler(address)", "put(uint256,uint256)", "clear(uint256)", "note(uint256)", "sum()",
    "tell(uint256,bytes)", "echo(bytes)", "ask(address,bytes)", "refuse(bytes)",
];

/// A length, the bytes and zeros up to a whole word.
fn tail(bytes: &[u8]) -> Vec<u8> {
    let mut out = [&words(&[n(bytes.len() as u64)]), bytes].concat();
    out.resize(32 + bytes.len().next_multiple_of(32), 0);
    out
}

fn words(xs: &[U256]) -> Vec<u8> {
    xs.iter().flat_map(|x| x.to_be_bytes::<32>()).collect()
}

/// The runtime of tests/hybrid/ends, with a handler that returns what it is sent
/// and one that reverts with it.
fn ends() -> (World, Address, Address) {
    let mut world = World::new(&load_code("../tests/hybrid/ends/formal/Witness.hex"));
    world.fund(ANN, n(1000));
    let (echoes, refuses) = (Address::repeat_byte(0xaa), Address::repeat_byte(0xbb));
    world.deploy(echoes, &[0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, 0xf3]);
    world.deploy(refuses, &[0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, 0xfd]);
    (world, echoes, refuses)
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/hybrid check"]
fn no_end_of_a_method_goes_on_to_the_fallback() {
    // Arrange: a handler that would answer if the fallback ran after a method.
    let (mut world, echoes, refuses) = ends();
    let method = |signature: &str, args: &[u8]| [&selector(signature).to_be_bytes()[..], args].concat();
    let mut send = |value, data: &[u8]| send(&mut world, ANN, value, data);
    assert_eq!(send(0, &method(ENDS[0], &words(&[word(echoes)]))), Ok(vec![]));

    // Act and assert: no result, and a word.
    for (signature, args, answer) in [
        (ENDS[1], vec![n(3), n(7)], vec![]),
        (ENDS[3], vec![n(3)], words(&[n(7)])),
        (ENDS[2], vec![n(3)], vec![]),
        (ENDS[2], vec![n(3)], vec![]),
        (ENDS[3], vec![n(3)], words(&[n(0)])),
        (ENDS[4], vec![], words(&[n(0)])),
    ] {
        assert_eq!(send(0, &method(signature, &words(&args))), Ok(answer), "{signature}");
        assert_eq!(send(1, &method(signature, &words(&args))), Err(vec![]), "{signature} with value");
    }

    // Bytes in a log, returned and in a revert.
    for len in [0, 1, 31, 32, 33, 200] {
        let bytes: Vec<u8> = (0..len).map(|i| i as u8 ^ 0xa5).collect();
        let one = [words(&[n(32)]), tail(&bytes)].concat();
        let two = |first| [words(&[first, n(64)]), tail(&bytes)].concat();
        assert_eq!(send(0, &method(ENDS[5], &two(n(9)))), Ok(vec![]), "{len}");
        assert_eq!(send(0, &method(ENDS[6], &one)), Ok(one.clone()), "{len}");
        assert_eq!(send(0, &method(ENDS[7], &two(word(echoes)))), Ok(one.clone()), "{len}");
        assert_eq!(send(0, &method(ENDS[7], &two(word(refuses)))), Err([words(&[n(len)]), bytes.clone()].concat()), "{len}");
        assert_eq!(send(0, &method(ENDS[8], &one)), Err([words(&[n(0x7e)]), bytes].concat()), "{len}");
    }

    // `receive`, and only for empty calldata.
    assert_eq!(send(5, &[]), Ok(vec![]));
    assert_eq!(send(0, &method(ENDS[4], &[])), Ok(words(&[n(1)])));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/hybrid check"]
fn what_no_method_with_bytes_takes_goes_to_the_handler() {
    // Arrange
    let (mut world, echoes, refuses) = ends();
    let known = ENDS.map(selector);
    let near = known.iter().flat_map(|&s| [s.wrapping_sub(1), s.wrapping_add(1), s ^ 1 << 31, s ^ 1 << 8]);
    let mut unknown: Vec<Vec<u8>> = near.chain([0, 1, u32::MAX]).filter(|s| !known.contains(s))
        .map(|selector| encode(selector, &[n(1); 3])).collect();
    unknown.extend([vec![0], vec![0xa9, 0x05, 0x9c]]);
    for (handler, fails) in [(echoes, false), (refuses, true)] {
        world.set_storage(TARGET, n(0), word(handler));
        for data in &unknown {
            // Act
            let got = send(&mut world, ANN, 0, data);

            // Assert
            let answer = [&data[..], &[0xff]].concat();
            assert_eq!(got, if fails { Err(answer) } else { Ok(answer) }, "{data:02x?}");
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/hybrid check"]
fn a_last_method_of_several_ways_is_found_by_halves() {
    // Arrange
    let mut world = World::new(&load_code("../tests/hybrid/last/formal/Witness.hex"));
    let known = ["base()", "setBase(uint256)", "note(uint256)", "put(uint256,uint256)", "either(uint256)", "twice(uint256)", "power(uint256,uint256)"].map(selector);
    let power = |x: U256, k: U256| (known[6], vec![x, k], Ok(words(&[x.wrapping_pow(k)])));
    let one = |x: U256| Ok(words(&[x]));

    // Every way of the last method, and every other method.
    let mut calls = vec![
        (known[1], vec![n(70)], Ok(vec![])),
        (known[0], vec![], one(n(70))),
        (known[3], vec![n(3), n(8)], Ok(vec![])),
        (known[2], vec![n(3)], one(n(8))),
        (known[4], vec![n(3)], one(n(3))),
        (known[4], vec![n(4)], one(n(70))),
        (known[5], vec![n(21)], one(n(42))),
        (known[6], vec![n(2)], Err(vec![])),
    ];
    for x in [n(0), n(1), n(2), n(3), n(10), U256::MAX, U256::MAX - n(1), n(1) << 255] {
        calls.extend([n(0), n(1), n(2), n(5), n(255), n(256), U256::MAX].map(|k| power(x, k)));
    }
    // A selector of no method, next to each of the table.
    let near = known.iter().flat_map(|&s| [s.wrapping_sub(1), s.wrapping_add(1), s ^ 1 << 31]);
    calls.extend(near.chain([0, u32::MAX]).filter(|s| !known.contains(s)).map(|s| (s, vec![n(1); 3], Err(vec![]))));
    for (selector, args, answer) in calls {
        // Act
        let got = send(&mut world, ANN, 0, &encode(selector, &args));

        // Assert
        assert_eq!(got, answer, "{selector:08x} {args:?}");
    }
}

const ZERO: [&str; 11] = [
    "base()", "setBase(uint256)", "note(uint256)", "put(uint256,uint256)", "twice(uint256)", "wycpnbqcyf()", "paid()",
    "either(uint256)", "clear(uint256)", "less(uint256,uint256)", "same(uint256)",
];

#[test]
#[ignore = "requires the generated witness, run make -C tests/hybrid check"]
fn the_selector_0_is_a_method_like_any_other() {
    // Arrange
    let mut world = World::new(&load_code("../tests/hybrid/zero/formal/Witness.hex"));
    world.fund(ANN, n(1000));
    let known = ZERO.map(selector);
    assert_eq!(known[5], 0);
    let one = |x: u64| Ok(words(&[n(x)]));
    let empty = || Ok(vec![]);
    let no_base = || Err(keccak(b"NoBase()")[..4].to_vec());
    // With a base of 0 the fallback reverts, and with 70 it answers that.
    let mut calls = vec![
        (0, vec![1, 0, 0, 0], no_base()),
        (0, vec![0, 0, 0], no_base()),
        (0, encode(0, &[]), one(1)),
        (0, encode(known[1], &[n(70)]), empty()),
        (0, encode(known[0], &[]), one(70)),
        (0, encode(known[3], &[n(3), n(8)]), empty()),
        (0, encode(known[2], &[n(3)]), one(8)),
        (0, encode(known[7], &[n(3)]), one(3)),
        (0, encode(known[8], &[n(3)]), empty()),
        (0, encode(known[7], &[n(3)]), one(70)),
        (0, encode(known[4], &[n(21)]), one(42)),
        (0, encode(known[9], &[n(9), n(4)]), one(5)),
        (0, encode(known[10], &[n(6)]), one(6)),
        // Empty calldata is `receive`, though its first word is 0 as well.
        (5, vec![], empty()),
        (0, encode(known[6], &[]), one(5)),
        // Fewer than four bytes of 0 are no selector.
        (0, vec![0], one(70)),
        (0, vec![0, 0, 0], one(70)),
        (0, encode(0, &[n(1)]), one(71)),
        (1, encode(0, &[]), Err(vec![])),
        (0, encode(known[0], &[]), one(71)),
    ];
    let near = known.iter().flat_map(|&s| [s.wrapping_sub(1), s.wrapping_add(1), s ^ 1 << 31]);
    calls.extend(near.filter(|s| !known.contains(s)).map(|s| (0, encode(s, &[n(1); 3]), one(71))));
    for (value, data, answer) in calls {
        // Act
        let got = send(&mut world, ANN, value, &data);

        // Assert
        assert_eq!(got, answer, "{data:02x?} with {value}");
    }
}

/// The router of the split build in `dir` with 7 as its immutable word, and what
/// it answers to `data`. The facet comes first, since the constructor looks for it.
fn split(dir: &str) -> impl FnMut(u64, &[u8]) -> Result<Vec<u8>, Vec<u8>> {
    let out = |file: &str| load_code(&format!("../tests/hybrid/{dir}/out/{file}"));
    let mut world = World::new(&[]);
    world.fund(ANN, n(1000));
    world.create(&[0; 32], &init_code(&out("Facet0.hex"))).unwrap();
    let init = [out("Creation.hex"), words(&[n(7)])].concat();
    let ExecutionResult::Success { output: Output::Create(_, Some(at)), .. } =
        world.transact_to(TxKind::Create, ANN, U256::ZERO, &init).0 else { panic!("no router in {dir}") };
    move |value, data| match world.transact_to(TxKind::Call(at), ANN, n(value), data).0 {
        ExecutionResult::Success { output, .. } => Ok(output.data().to_vec()),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{data:02x?}: {reason:?}"),
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/hybrid check"]
fn a_router_and_its_facet_have_the_selector_0() {
    for dir in ["zero/split", "out/inside"] {
        // Arrange
        let mut call = split(dir);
        let known = ["wycpnbqcyf()", "mix(uint256,uint256)", "fold(uint256)"].map(selector);
        assert_eq!(known[0], 0);
        let folded = (0..4).fold(5, |out, i| out * 5 + i);
        for (value, data, answer) in [
            (0, encode(0, &[]), Ok(words(&[n((7 * 7 + 7) * 7 * 7)]))),
            (0, encode(0, &[n(1)]), Ok(words(&[n((7 * 7 + 7) * 7 * 7)]))),
            (0, encode(known[1], &[n(2), n(3)]), Ok(words(&[n((17 * 17 - 2) / 3)]))),
            (0, encode(known[2], &[n(5)]), Ok(words(&[n(folded)]))),
            // Too few bytes for a selector, value, and selectors of no method.
            (0, vec![], Err(vec![])),
            (0, vec![0; 3], Err(vec![])),
            (1, encode(0, &[]), Err(vec![])),
            (0, encode(1, &[n(1); 2]), Err(vec![])),
            (0, encode(1 << 31, &[n(1); 2]), Err(vec![])),
            (0, encode(known[1] + 1, &[n(1); 2]), Err(vec![])),
        ] {
            // Act
            let got = call(value, &data);

            // Assert
            assert_eq!(got, answer, "{dir}: {data:02x?} with {value}");
        }
    }
}
