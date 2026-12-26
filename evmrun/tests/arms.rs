//! The runtime of tests/arms: payments on one side of an `if`, words that both
//! sides compute and a loop. Run by `make -C tests/arms check`.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const TO: Address = address!("000000000000000000000000000000000000beef");
const ONE: Address = address!("000000000000000000000000000000000000030a");
const TWO: Address = address!("000000000000000000000000000000000000030b");

/// Adds what it is told to send to the slot of the receiver and answers true.
const TOKEN: &str = "600435805460243501905560015f5260205ff3";
/// The same with no answer.
const SILENT: &str = "600435805460243501905500";
/// Answers false, answers 2, and fails.
const FALSE: &str = "5f5f5260205ff3";
const OTHER: &str = "60025f5260205ff3";
const FAILS: &str = "5f5ffd";

type Answer = Result<Vec<U256>, Vec<u8>>;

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

/// A till that owes 50 of the first token and 70 of the second.
fn world(one: &str, two: &str) -> World {
    let mut world = World::new(&load_code("../tests/arms/formal/Witness.hex"));
    world.deploy(ONE, &from_hex(one));
    world.deploy(TWO, &from_hex(two));
    for (slot, value) in [(0, n(50) | n(70) << 128), (1, word(ONE)), (2, word(TWO)), (3, n(9) << 128 | n(5))] {
        world.set_storage(TARGET, n(slot), value);
    }
    world
}

fn send(world: &mut World, signature: &str, args: &[U256]) -> Answer {
    match world.transact(SENDER, U256::ZERO, &encode(signature, args)).0 {
        ExecutionResult::Success { output, .. } => Ok(output.data().chunks(32).map(U256::from_be_slice).collect()),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{reason:?}"),
    }
}

fn slot(world: &World, at: Address, key: U256) -> U256 {
    world.storage(at).get(&key).copied().unwrap_or_default()
}

fn refused() -> Vec<u8> {
    encode("Refused()", &[])
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/arms check"]
fn each_token_is_asked_for_its_own_amount() {
    for token in [TOKEN, SILENT] {
        for (x, y) in [(0, 0), (0, 7), (6, 0), (6, 7), (50, 70), (51, 71), (900, 900)] {
            // Arrange
            let mut world = world(token, token);

            // Act
            let answer = send(&mut world, "payBoth(address,uint256,uint256)", &[word(TO), n(x), n(y)]);

            // Assert
            assert_eq!(answer, Ok(vec![]), "{x} {y}");
            assert_eq!((slot(&world, ONE, word(TO)), slot(&world, TWO, word(TO))), (n(x.min(50)), n(y.min(70))), "{x} {y}");
            assert_eq!(slot(&world, TARGET, n(2)), word(TWO) | n(1) << 160);
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/arms check"]
fn a_token_that_refuses_takes_back_both() {
    for (bad, data) in [(FALSE, refused()), (OTHER, vec![]), (FAILS, refused())] {
        for (one, two) in [(bad, TOKEN), (TOKEN, bad)] {
            // Arrange
            let mut world = world(one, two);

            // Act
            let answer = send(&mut world, "payBoth(address,uint256,uint256)", &[word(TO), n(6), n(7)]);

            // Assert
            assert_eq!(answer, Err(data.clone()));
            assert_eq!((slot(&world, ONE, word(TO)), slot(&world, TWO, word(TO))), (n(0), n(0)));
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/arms check"]
fn both_sides_store_the_high_half() {
    for (x, token, answer) in [(0, FAILS, Ok(vec![])), (6, TOKEN, Ok(vec![])), (6, SILENT, Ok(vec![])), (6, FALSE, Err(refused()))] {
        // Arrange
        let mut world = world(token, TOKEN);

        // Act
        let got = send(&mut world, "payHigh(address,uint256)", &[word(TO), n(x)]);

        // Assert
        assert_eq!(got, answer);
        assert_eq!(slot(&world, TARGET, n(4)), if answer.is_ok() { n(9) } else { n(0) });
        assert_eq!(slot(&world, ONE, word(TO)), if answer.is_ok() { n(x) } else { n(0) });
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/arms check"]
fn the_loop_adds_each_square() {
    let mut world = world(TOKEN, TOKEN);
    for turns in [0u64, 1, 2, 9, 40] {
        let sum = (0..turns).map(|i| i * i).sum();
        assert_eq!(send(&mut world, "sum(uint256)", &[n(turns)]), Ok(vec![n(sum)]));
    }
}
