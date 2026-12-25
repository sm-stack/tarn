//! The runtime of tests/names against the same methods in Rust: the words that
//! a `let` names, the slots that a method computes and each revert byte for
//! byte. Run by `make -C tests/names check`.
use evmrun::{keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const USER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const OVERFLOW: u64 = 0x11;
const JUMPI: u8 = 0x57;
const JUMPDEST: u8 = 0x5b;
const PUSH4: u8 = 0x63;

/// What a call returns, or the bytes that it reverts with.
type Answer = Result<Vec<U256>, Vec<u8>>;

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn world() -> World {
    World::new(&load_code("../tests/names/formal/Witness.hex"))
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    let words = args.iter().flat_map(|w| w.to_be_bytes::<32>());
    keccak(signature.as_bytes())[..4].iter().copied().chain(words).collect()
}

fn send(world: &mut World, signature: &str, args: &[U256]) -> Answer {
    answer(world.transact(USER, U256::ZERO, &encode(signature, args)).0)
}

fn answer(result: ExecutionResult) -> Answer {
    match result {
        ExecutionResult::Success { output, .. } => Ok(output.data().chunks(32).map(U256::from_be_slice).collect()),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{reason:?}"),
    }
}

fn low(x: U256, least: u64) -> Vec<u8> {
    encode("Low(uint256,uint256)", &[x, n(least)])
}

fn panic() -> Vec<u8> {
    encode("Panic(uint256)", &[n(OVERFLOW)])
}

fn step(x: U256) -> U256 {
    x.wrapping_mul(x.wrapping_add(n(3)))
}

/// `step` over and over, as a row of `let`s has it.
fn steps(x: U256, count: usize) -> U256 {
    (0..count).fold(x, |y, _| step(y))
}

/// Words of every size, with those next to a limit.
fn words() -> Vec<U256> {
    let edges = [0, 1, 4, 5, 6, 7, 9, 10, 100, 101].map(n);
    let powers = [127, 128, 255].map(|bits| U256::from(1) << bits);
    let spread = (1u64..=8).map(|i| U256::from_be_bytes(keccak(&i.to_be_bytes())) >> (i as usize * 30));
    edges.into_iter().chain(powers).chain([U256::MAX, U256::MAX - n(100)]).chain(spread).collect()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/names check"]
fn a_named_word_is_the_one_written_out() {
    for x in words() {
        let mut world = world();
        world.set_storage(TARGET, n(1), n(77));

        assert_eq!(send(&mut world, "chain(uint256)", &[x]), Ok(vec![steps(x, 16)]), "chain {x}");

        let returned = (0..12).try_fold(x, |y, _| if y == n(7) { Err(vec![]) } else { Ok(step(y)) });
        assert_eq!(send(&mut world, "returned(uint256)", &[x]), returned.map(|y| vec![y]), "returned {x}");

        let y = x.wrapping_add(n(1)).wrapping_mul(x.wrapping_add(n(3)));
        let y = (0..6).fold(y, |y, _| y.wrapping_add(y.wrapping_mul(y)));
        let masked = if y == n(7) { Err(vec![]) } else { Ok(vec![step(y).wrapping_mul(step(y)).wrapping_add(y)]) };
        assert_eq!(send(&mut world, "masked(uint256)", &[x]), masked, "masked {x}");

        let (y, z) = (steps(x, 8), steps(x, 8).wrapping_add(n(77)));
        let seen = if z < y { Ok(vec![z.wrapping_mul(y)]) } else { z.checked_add(n(1)).map(|z| vec![z]).ok_or_else(panic) };
        assert_eq!(send(&mut world, "seen(uint256)", &[x]), seen, "seen {x}");

        for least in words() {
            let y = step(x);
            let (u, below) = (steps(y, 8), y < least);
            let w = steps(if below { u.wrapping_add(u.wrapping_mul(y)) } else { y }, 8);
            world.set_storage(TARGET, n(0), n(9));
            assert_eq!(send(&mut world, "sides(uint256,uint256)", &[x, least]), Ok(vec![w.wrapping_add(y)]), "sides {x} {least}");
            let slots = world.storage(TARGET);
            let at = |slot| slots.get(&n(slot)).copied().unwrap_or_default();
            assert_eq!((at(0), at(1)), (if below { n(9) } else { y }, w), "sides {x} {least}");
            world.set_storage(TARGET, n(1), n(77));
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/names check"]
fn a_named_word_of_another_type_is_the_one_written_out() {
    let negative = |x: U256| x.bit(255);
    let below = |a: U256, b: U256| if negative(a) == negative(b) { a < b } else { negative(a) };
    for x in words() {
        for least in words() {
            let mut world = world();
            let (y, square) = (x.wrapping_add(x), x.wrapping_add(x).wrapping_mul(x.wrapping_add(x).wrapping_add(n(1))));
            let (signed, stored) = if below(square, y) { (y, n(0)) }
                else { (if square < least { square } else { square.wrapping_add(y) }, square) };
            assert_eq!(send(&mut world, "signed(int256,uint256)", &[x, least]), Ok(vec![signed]), "signed {x} {least}");
            assert_eq!(world.storage(TARGET).get(&n(5)).copied().unwrap_or_default(), stored, "signed {x} {least}");

            let mut world = self::world();
            let y = x.wrapping_add(n(1));
            let z = y.wrapping_mul(y);
            let (digest, stored) = if z < least { (z.wrapping_add(z), y) } else { (z.wrapping_add(y), n(0)) };
            assert_eq!(send(&mut world, "digest(bytes32,uint256)", &[x, least]), Ok(vec![digest]), "digest {x} {least}");
            assert_eq!(world.storage(TARGET).get(&n(5)).copied().unwrap_or_default(), stored, "digest {x} {least}");
        }
    }
}

/// The gas of a call from where its method starts: what is spent after the
/// jump on its selector, less the JUMPDEST that not every method has.
fn after_dispatch(code: &[u8], signature: &str, args: &[U256]) -> (Answer, u64) {
    let data = encode(signature, args);
    let mut world = world();
    world.set_storage(TARGET, n(6), n(1));
    let (result, profile) = world.transact(USER, U256::ZERO, &data);
    let asks = |&(at, op, _): &(usize, u8, u64)| op == PUSH4 && code[at + 1..at + 5] == data[..4];
    let asked = profile.steps.iter().position(asks).expect("the selector is compared");
    let jump = asked + profile.steps[asked..].iter().position(|step| step.1 == JUMPI).expect("a jump on it");
    let gas = profile.steps[jump + 1..].iter().filter(|step| step.1 != JUMPDEST).map(|step| step.2).sum();
    (answer(result), gas)
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/names check"]
fn a_name_costs_no_gas_on_any_path() {
    // Arrange: below `least`, neither, and refused.
    let code = load_code("../tests/names/formal/Witness.hex");
    let square = |x: u64| n(x * x);
    let paths = [
        (3, 9, Ok(vec![(square(3) + n(9)) * (square(3) + n(9))])),
        (9, 3, Ok(vec![square(9)])),
        (101, 3, Err(encode("Low(uint256,uint256)", &[n(202), n(202)]))),
    ];

    for (x, least, expected) in paths {
        // Act
        let named = after_dispatch(&code, "named(uint256,uint256)", &[n(x), n(least)]);
        let written = after_dispatch(&code, "written(uint256,uint256)", &[n(x), n(least)]);

        // Assert
        assert_eq!(named.0, expected, "{x} {least}");
        assert_eq!(named, written, "{x} {least}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/names check"]
fn a_named_word_in_a_loop_is_of_its_turn() {
    let mut world = world();
    for turns in [0, 1, 2, 7, 40] {
        let expected = (0..turns).fold(n(1), |s, i| {
            let t = steps(s, 8);
            step(t.wrapping_add(n(i))).wrapping_mul(t)
        });
        assert_eq!(send(&mut world, "turns(uint256)", &[n(turns)]), Ok(vec![expected]), "{turns}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/names check"]
fn a_computed_slot_is_the_one_asked_for() {
    for i in words() {
        let mut world = world();
        let slot = n(100).wrapping_add(i);
        let fits = n(100).checked_add(i).is_some();
        let or_panic = |answer: Vec<U256>| if fits { Ok(answer) } else { Err(panic()) };

        assert_eq!(send(&mut world, "put(uint256,uint256)", &[i, n(5)]), or_panic(vec![]), "put {i}");
        assert_eq!(world.storage(TARGET).get(&slot).copied(), fits.then_some(n(5)), "put {i}");
        world.set_storage(TARGET, slot, n(5));

        assert_eq!(send(&mut world, "item(uint256)", &[i]), or_panic(vec![n(5)]), "item {i}");
        assert_eq!(send(&mut world, "itemSeen(uint256)", &[i]), Ok(vec![n(5)]), "itemSeen {i}");
        assert_eq!(send(&mut world, "bump(uint256)", &[i]), Ok(vec![n(5)]), "bump {i}");
        assert_eq!(world.storage(TARGET).get(&slot), Some(&n(6)), "bump {i}");
        for _ in 0..2 {
            assert_eq!(send(&mut world, "brief(uint256,uint256)", &[i, n(8)]), Ok(vec![n(0), n(8)]), "brief {i}");
        }

        for key in words() {
            let bytes: Vec<u8> = [key, slot].iter().flat_map(|w| w.to_be_bytes::<32>()).collect();
            let at = U256::from_be_bytes(keccak(&bytes));
            world.set_storage(TARGET, at, n(4));
            assert_eq!(send(&mut world, "entry(uint256,uint256)", &[i, key]), Ok(vec![n(4)]), "entry {i} {key}");
            assert_eq!(world.storage(TARGET).get(&at), Some(&slot.wrapping_add(n(4))), "entry {i} {key}");
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/names check"]
fn a_throw_on_either_side_reverts_with_its_bytes() {
    for x in words() {
        let mut world = world();
        world.set_storage(TARGET, n(2), n(33));
        let small = x < n(5);
        let given = |holds: bool, data: Vec<u8>| if holds { Ok(vec![x]) } else { Err(data) };

        assert_eq!(send(&mut world, "noneThen(uint256)", &[x]), given(!small, vec![]), "noneThen {x}");
        assert_eq!(send(&mut world, "noneElse(uint256)", &[x]), given(small, vec![]), "noneElse {x}");
        assert_eq!(send(&mut world, "lowThen(uint256)", &[x]), given(!small, low(x, 5)), "lowThen {x}");
        assert_eq!(send(&mut world, "lowElse(uint256)", &[x]), given(small, low(x, 5)), "lowElse {x}");

        let seen = if small { Err(vec![]) } else if x > n(9) { Err(low(x, 9)) } else { Ok(vec![n(33)]) };
        assert_eq!(send(&mut world, "nestedSeen(uint256)", &[x]), seen, "nestedSeen {x}");

        let early = if x.is_zero() || x > n(100) { Err(vec![]) } else if small { Err(low(x, 5)) } else { Ok(vec![x * x]) };
        let returns = early.is_ok();
        assert_eq!(send(&mut world, "early(uint256)", &[x]), early, "early {x}");
        let slots = world.storage(TARGET);
        assert_eq!(slots.get(&n(2)), Some(&if returns { x } else { n(33) }), "early {x}");
        assert_eq!(slots.get(&n(3)).copied().unwrap_or_default(), n(0), "early {x}");

        for y in words() {
            let nested = match (small, y < n(5)) {
                (false, _) => Err(encode("Closed()", &[])),
                (true, true) => Err(vec![]),
                (true, false) => x.checked_mul(y).map(|z| vec![z]).ok_or_else(panic),
            };
            assert_eq!(send(&mut world, "nested(uint256,uint256)", &[x, y]), nested, "nested {x} {y}");
        }
    }
    let mut world = world();
    for turns in [0, 1, 7, 8, 300] {
        let expected = if turns < 8 { Ok(vec![n(1 << turns)]) } else { Err(vec![]) };
        assert_eq!(send(&mut world, "stop(uint256)", &[n(turns)]), expected, "stop {turns}");
    }
}
