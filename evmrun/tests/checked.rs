//! The runtime of tests/checked against the arithmetic of `U256` in Rust:
//! each result, and each panic byte for byte. Run by
//! `make -C tests/checked check`.
use evmrun::{keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const OWNER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const OVERFLOW: u64 = 0x11;
const ZERO: u64 = 0x12;

type Answer = Result<U256, Vec<u8>>;

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn word(a: Address) -> U256 {
    U256::from_be_bytes(a.into_word().0)
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    let words = args.iter().flat_map(|w| w.to_be_bytes::<32>());
    keccak(signature.as_bytes())[..4].iter().copied().chain(words).collect()
}

/// A value, or the panic with that code.
fn or(x: Option<U256>, code: u64) -> Answer {
    x.ok_or_else(|| encode("Panic(uint256)", &[n(code)]))
}

/// The owner's desk, where one costs 7 and 3 are sold.
fn world() -> World {
    let mut world = World::new(&load_code("../tests/checked/formal/Witness.hex"));
    for (slot, value) in [(0, word(OWNER)), (1, n(7)), (2, n(3))] {
        world.set_storage(TARGET, n(slot), value);
    }
    world
}

fn send(world: &mut World, signature: &str, args: &[U256]) -> Answer {
    match world.transact(OWNER, U256::ZERO, &encode(signature, args)).0 {
        ExecutionResult::Success { output, .. } => Ok(U256::from_be_slice(output.data())),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{signature} {args:?}: {reason:?}"),
    }
}

/// Words of every size, with those next to a limit.
fn words() -> Vec<U256> {
    let edges = [U256::ZERO, n(1), n(2), n(7), n(100), n(500), n(1000), n(1001), U256::MAX, U256::MAX - n(1), U256::MAX / n(3), U256::MAX / n(5)];
    let powers = [127, 128, 129, 255].map(|bits| U256::from(1) << bits);
    let spread = (1u64..=12).map(|i| U256::from_be_bytes(keccak(&i.to_be_bytes())) >> (i as usize * 20));
    edges.into_iter().chain(powers).chain(powers.map(|p| p - n(1))).chain(spread).collect()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/checked check"]
fn operators_and_comparisons_are_those_of_solidity() {
    let mut world = world();
    for a in words() {
        for b in words() {
            let bits = [a < b, a <= b, a > b, a >= b, a == b, a != b];
            let bits = (0..).zip(bits).map(|(i, holds)| (holds as u64) << i).sum::<u64>();
            for (signature, expected) in [
                ("mul(uint256,uint256)", or(a.checked_mul(b), OVERFLOW)),
                ("div(uint256,uint256)", or(a.checked_div(b), ZERO)),
                ("mod(uint256,uint256)", or(a.checked_rem(b), ZERO)),
                ("rank(uint256,uint256)", Ok(n(bits))),
            ] {
                assert_eq!(send(&mut world, signature, &[a, b]), expected, "{signature} {a} {b}");
            }
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/checked check"]
fn the_first_operation_that_fails_decides_the_panic() {
    let mut world = world();
    let mix = |a: U256, b: U256, c: U256| -> Answer {
        let all = or(or(a.checked_add(b), OVERFLOW)?.checked_mul(c), OVERFLOW)?;
        let (part, rest) = (or(all.checked_div(b), ZERO)?, or(all.checked_rem(a), ZERO)?);
        or(part.checked_sub(rest), OVERFLOW)
    };
    let literals = |x: U256| -> Answer {
        let (a, b) = (or(x.checked_mul(n(3)), OVERFLOW)?, or(x.checked_mul(n(5)), OVERFLOW)?);
        Ok(a / n(7) + b % n(100))
    };
    let mut panics = 0;
    for a in words() {
        assert_eq!(send(&mut world, "literals(uint256)", &[a]), literals(a), "{a}");
        for b in words() {
            for c in [U256::ZERO, n(1), n(9), U256::MAX] {
                let expected = mix(a, b, c);
                panics += expected.is_err() as usize;
                assert_eq!(send(&mut world, "mix(uint256,uint256,uint256)", &[a, b, c]), expected, "{a} {b} {c}");
            }
        }
    }
    assert!(panics > 1_000, "{panics}");
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/checked check"]
fn a_loop_carries_a_product() {
    let mut world = world();
    let product = |world: &mut World, xs: &[U256]| {
        let head = [n(32), U256::from(xs.len())];
        send(world, "product(uint256[])", &[&head, xs].concat())
    };
    assert_eq!(product(&mut world, &[]), Ok(n(1)));
    assert_eq!(product(&mut world, &[n(3), n(5), n(7)]), Ok(n(105)));
    assert_eq!(product(&mut world, &[U256::MAX, n(2), n(0)]), or(None, OVERFLOW));
    assert_eq!(product(&mut world, &[U256::MAX, n(0), n(2)]), Ok(n(0)));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/checked check"]
fn each_kind_of_method_uses_them_through_its_helpers() {
    let mut world = world();
    let too_many = |x, limit| Err(encode("TooMany(uint256,uint256)", &[x, n(limit)]));
    // A View and a Query.
    assert_eq!(send(&mut world, "average(uint256)", &[n(10)]), Ok(n(3)));
    assert_eq!(send(&mut world, "discount(uint256)", &[n(50)]), Ok(n(3)));
    assert_eq!(send(&mut world, "discount(uint256)", &[n(101)]), too_many(n(101), 100));
    let other = word(address!("70997970c51812dc3a010c7d01b50e0d17dc79c8"));
    for (x, who, holds) in [(11, other, 1), (10, other, 0), (1000, other, 1), (1001, other, 0), (500, other, 0),
        (11, word(OWNER), 0), (11, U256::ZERO, 0)] {
        assert_eq!(send(&mut world, "within(uint256,address)", &[n(x), who]), Ok(n(holds)), "{x} {who}");
    }
    // A Tx, with a guard, a product and a write.
    assert_eq!(send(&mut world, "sell(uint256)", &[n(1001)]), too_many(n(1001), 1000));
    assert_eq!(send(&mut world, "sell(uint256)", &[n(1000)]), Ok(n(7000)));
    assert_eq!(world.storage(TARGET).get(&n(2)), Some(&n(1003)));
    world.set_storage(TARGET, n(1), U256::MAX);
    assert_eq!(send(&mut world, "sell(uint256)", &[n(2)]), or(None, OVERFLOW));
    assert_eq!(send(&mut world, "discount(uint256)", &[n(2)]), or(None, OVERFLOW));
    world.set_storage(TARGET, n(2), U256::ZERO);
    assert_eq!(send(&mut world, "average(uint256)", &[n(10)]), or(None, ZERO));
    world.set_storage(TARGET, U256::ZERO, other);
    assert_eq!(send(&mut world, "sell(uint256)", &[n(1)]), Err(encode("NotOwner(address)", &[word(OWNER)])));
}
