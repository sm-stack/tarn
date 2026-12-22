//! The runtime of tests/errors: the exact bytes of each custom error, and
//! what an error costs a call that succeeds. Run by
//! `make -C tests/errors check`.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
/// Where a contract stands that passes calldata and ether on to the target
/// and answers as it does, but takes no ether itself.
const DEAF: Address = address!("000000000000000000000000000000000000030a");
/// Each level of the dispatcher: DUP, PUSH4, EQ, PUSH2 and JUMPI.
const LEVEL: u64 = 22;

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn word(a: Address) -> U256 {
    U256::from_be_bytes(a.into_word().0)
}

/// What a caller sends to a method and what an error reverts with.
fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    let words = args.iter().flat_map(|w| w.to_be_bytes::<32>());
    keccak(signature.as_bytes())[..4].iter().copied().chain(words).collect()
}

/// The sender owns the contract and has 100 in it.
fn world() -> World {
    let mut world = World::new(&load_code("../tests/errors/formal/Witness.hex"));
    world.fund(SENDER, n(1_000));
    world.set_storage(TARGET, U256::ZERO, word(SENDER));
    assert_eq!(send(&mut world, 100, &encode("deposit()", &[])).0, Ok(vec![n(100)]));
    world
}

/// The answer and the gas of the transaction.
fn send(world: &mut World, value: u64, data: &[u8]) -> (Result<Vec<U256>, Vec<u8>>, u64) {
    let (result, _) = world.transact(SENDER, n(value), data);
    let gas = result.tx_gas_used();
    match result {
        ExecutionResult::Success { output, .. } => {
            (Ok(output.data().chunks(32).map(U256::from_be_slice).collect()), gas)
        }
        ExecutionResult::Revert { output, .. } => (Err(output.to_vec()), gas),
        ExecutionResult::Halt { reason, .. } => panic!("{reason:?}"),
    }
}

fn slot(world: &World, key: u64) -> U256 {
    world.storage(TARGET).get(&n(key)).copied().unwrap_or_default()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/errors check"]
fn each_error_has_the_bytes_solidity_gives_it() {
    let mut world = world();
    let withdraw = |x| encode("withdraw(uint256)", &[n(x)]);
    // Two words, from storage and from calldata.
    let short = encode("Short(uint256,uint256)", &[n(100), n(101)]);
    assert_eq!(send(&mut world, 0, &withdraw(101)).0, Err(short));
    assert_eq!(send(&mut world, 0, &withdraw(40)).0, Ok(vec![n(60)]));
    // No word: four bytes and nothing after them.
    assert_eq!(send(&mut world, 0, &encode("close(bool)", &[n(1)])).0, Ok(vec![n(1)]));
    assert_eq!(send(&mut world, 5, &encode("deposit()", &[])).0, Err(encode("Closed()", &[])));
    // Closed comes first, though the amount is wrong too.
    assert_eq!(send(&mut world, 0, &withdraw(101)).0, Err(encode("Closed()", &[])));
    // An address and a Bool, from the `else` of an `if`.
    world.set_storage(TARGET, U256::ZERO, n(7));
    for shut in [0, 1] {
        let error = encode("NotOwner(address,bool)", &[word(SENDER), n(shut)]);
        assert_eq!(send(&mut world, 0, &encode("close(bool)", &[n(shut)])).0, Err(error));
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/errors check"]
fn a_failed_call_ends_in_an_error_and_no_write() {
    // Arrange: past the guard on no calldata, copy the calldata, call the
    // target with the value, then return or revert with its reply.
    let mut world = world();
    let target = format!("{TARGET:x}");
    world.deploy(DEAF, &from_hex(&format!(
        "366007575f5ffd5b365f5f375f5f365f3473{target}5af13d5f5f3e5f3d91603357fd5bf3")));
    let via = |world: &mut World, value, data: &[u8]| {
        world.transact_to(revm::primitives::TxKind::Call(DEAF), SENDER, n(value), data).0
    };
    assert!(via(&mut world, 9, &encode("deposit()", &[])).is_success());
    // Act
    let result = via(&mut world, 0, &encode("withdraw(uint256)", &[n(4)]));
    // Assert
    let ExecutionResult::Revert { output, .. } = result else { panic!("{result:?}") };
    assert_eq!(output.to_vec(), encode("Refused(address,uint256)", &[word(DEAF), n(4)]));
    assert_eq!(world.balance(TARGET), n(109));
    assert!(via(&mut world, 0, &encode("withdraw(uint256)", &[n(10)])).output().unwrap()
        .starts_with(&keccak(b"Short(uint256,uint256)")[..4]));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/errors check"]
fn an_error_in_a_loop_has_the_word_of_its_turn() {
    let mut world = world();
    let sum = |xs: &[u64], limit| {
        let mut args = vec![n(64), n(limit), n(xs.len() as u64)];
        args.extend(xs.iter().map(|&x| n(x)));
        encode("sum(uint256[],uint256)", &args)
    };
    assert_eq!(send(&mut world, 0, &sum(&[3, 9, 5], 9)).0, Ok(vec![n(17)]));
    assert_eq!(slot(&world, 1), n(17));
    let over = |x| Err(encode("Over(uint256,uint256)", &[n(x), n(8)]));
    assert_eq!(send(&mut world, 0, &sum(&[3, 9, 11], 8)).0, over(9));
    assert_eq!(send(&mut world, 0, &sum(&[3, 8, 11], 8)).0, over(11));
    assert_eq!(slot(&world, 1), n(17));
}

/// Guards with equal data stand on both sides of one with other data. None
/// of them may move over it.
#[test]
#[ignore = "requires the generated witness, run make -C tests/errors check"]
fn the_first_guard_that_fails_decides_the_data() {
    let mut world = world();
    for low in 0..4 {
        for x in 0..4 {
            for high in 0..4 {
                let short = |a, b| Err(encode("Short(uint256,uint256)", &[n(a), n(b)]));
                let expected = match (low, x, high) {
                    (0, ..) | (_, 0, _) => Err(vec![]),
                    _ if low > x => short(x, low),
                    (.., 0) => Err(vec![]),
                    _ if x > high => short(high, x),
                    _ => Ok(vec![n(x)]),
                };
                let data = encode("range(uint256,uint256,uint256)", &[n(low), n(x), n(high)]);
                assert_eq!(send(&mut world, 0, &data).0, expected, "{low} {x} {high}");
            }
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/errors check"]
fn an_error_costs_a_call_that_succeeds_nothing() {
    let run = |method: &str, amount| {
        let mut world = world();
        send(&mut world, 0, &encode(method, &[n(amount)]))
    };
    // `withdrawPlain` is one level further down in the dispatcher.
    let (named, plain) = (run("withdraw(uint256)", 40), run("withdrawPlain(uint256)", 40));
    println!("success: errors {} gas, no data {} gas", named.1, plain.1);
    assert_eq!(named.0, plain.0);
    assert!(named.1 + LEVEL <= plain.1, "{} {}", named.1, plain.1);
    // What fails pays for its data, and for nothing else.
    let (named, plain) = (run("withdraw(uint256)", 101), run("withdrawPlain(uint256)", 101));
    println!("Short: errors {} gas, no data {} gas", named.1, plain.1);
    assert!(named.1 + LEVEL <= plain.1 + 40, "{} {}", named.1, plain.1);
}
