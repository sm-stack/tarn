//! The runtime of tests/std in revm: who may do what, a token that answers in
//! each way that a token can, and one that calls back. Run by
//! `make -C tests/std check`.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::{ExecutionResult, Output};
use revm::primitives::{address, Address, TxKind, U256};

const OWNER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const USER: Address = address!("70997970c51812dc3a010c7d01b50e0d17dc79c8");
const TOKEN: Address = address!("00000000000000000000000000000000000000aa");

/// Returns the word one.
const TRUE: &str = "60015f5260205ff3";
/// Returns the word zero.
const FALSE: &str = "60205ff3";
/// Returns the word two.
const TWO: &str = "60025f5260205ff3";
/// Returns nothing.
const NOTHING: &str = "00";
/// Returns 31 bytes.
const SHORT: &str = "601f5ff3";
/// Reverts with the three bytes of "abc".
const ABC: &str = "626162635f526003601dfd";

type Answer = Result<Vec<u8>, Vec<u8>>;

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn word(a: Address) -> U256 {
    U256::from_be_slice(a.as_slice())
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    let words = args.iter().flat_map(|w| w.to_be_bytes::<32>());
    keccak(signature.as_bytes())[..4].iter().copied().chain(words).collect()
}

fn credit_slot(who: Address) -> U256 {
    U256::from_be_bytes(keccak(&[word(who).to_be_bytes::<32>(), n(3).to_be_bytes::<32>()].concat()))
}

/// The locker with its owner and token, and a credit of 50 for `USER`.
fn locker(token: &[u8]) -> World {
    let mut world = World::new(&load_code("../tests/std/formal/Witness.hex"));
    world.deploy(TOKEN, token);
    world.set_storage(TARGET, n(0), word(OWNER));
    world.set_storage(TARGET, n(1), word(TOKEN));
    world.set_storage(TARGET, n(2), n(80));
    world.set_storage(TARGET, credit_slot(USER), n(50));
    world
}

fn send(world: &mut World, from: Address, data: &[u8]) -> Answer {
    match world.transact(from, U256::ZERO, data).0 {
        ExecutionResult::Success { output, .. } => Ok(output.data().to_vec()),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{reason:?}"),
    }
}

fn slot(world: &World, key: U256) -> U256 {
    world.storage(TARGET).get(&key).copied().unwrap_or_default()
}

/// The total and the user's credit.
fn books(world: &World) -> (U256, U256) {
    (slot(world, n(2)), slot(world, credit_slot(USER)))
}

/// Sends the locker `data`, returns what it answered as its own revert or, if
/// the locker returned, the word one.
fn calls_back(data: &[u8]) -> Vec<u8> {
    let len = u8::try_from(data.len()).unwrap();
    let tail = from_hex("3d5f5f3e6000573d5ffd5b60015f5260205ff3");
    let call = [&[0x5f, 0x5f, 0x60, len, 0x5f, 0x5f, 0x73], TARGET.as_slice(), &[0x5a, 0xf1]].concat();
    let start = 5 + 1 + call.len() + tail.len();
    let mut code = [&[0x60, len, 0x60, start as u8, 0x5f, 0x39], &call[..], &tail].concat();
    // The jump goes to the only JUMPDEST.
    let dest = code.len() - 9;
    assert_eq!((code.len(), code[dest]), (start, 0x5b));
    code[start - tail.len() + 5] = dest as u8;
    [code, data.to_vec()].concat()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/std check"]
fn the_constructor_names_an_owner_that_is_not_zero() {
    // Arrange
    let init = load_code("../tests/std/out/Creation.hex");
    let with = |owner: U256| [init.clone(), encode("", &[owner, word(TOKEN)])[4..].to_vec()].concat();
    let mut world = World::new(&[]);

    // Act
    let made = world.transact_to(TxKind::Create, USER, U256::ZERO, &with(word(OWNER))).0;
    let refused = world.transact_to(TxKind::Create, USER, U256::ZERO, &with(n(0))).0;

    // Assert
    let ExecutionResult::Success { output: Output::Create(_, Some(at)), logs, .. } = made else { panic!("{made:?}") };
    assert_eq!(world.code_at(at), load_code("../tests/std/formal/Witness.hex"));
    let storage = world.storage(at);
    assert_eq!((storage[&n(0)], storage[&n(1)], storage.len()), (word(OWNER), word(TOKEN), 2));
    assert_eq!(logs[0].topics()[0].0, keccak(b"OwnershipTransferred(address,address)"));
    let ExecutionResult::Revert { output, .. } = refused else { panic!("{refused:?}") };
    assert_eq!(output.to_vec(), encode("OwnableInvalidOwner(address)", &[n(0)]));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/std check"]
fn only_the_owner_pauses_and_names_the_next_owner() {
    let mut world = locker(&from_hex(TRUE));
    let refused = |who: Address| Err(encode("OwnableUnauthorizedAccount(address)", &[word(who)]));
    let next = |who: U256| encode("transferOwnership(address)", &[who]);
    let pause = |on: u64| encode("setPaused(bool)", &[n(on)]);

    // Another caller changes nothing.
    assert_eq!(send(&mut world, USER, &pause(1)), refused(USER));
    assert_eq!(send(&mut world, USER, &next(word(USER))), refused(USER));
    assert_eq!(slot(&world, n(0)), word(OWNER));

    // The flag lies in the owner's slot, and each keeps the other.
    assert_eq!(send(&mut world, OWNER, &pause(1)), Ok(vec![]));
    assert_eq!(slot(&world, n(0)), word(OWNER) | n(1) << 160);
    let zero = Err(encode("OwnableInvalidOwner(address)", &[n(0)]));
    assert_eq!(send(&mut world, OWNER, &next(n(0))), zero);
    assert_eq!(send(&mut world, OWNER, &next(word(USER))), Ok(vec![]));
    assert_eq!(slot(&world, n(0)), word(USER) | n(1) << 160);
    assert_eq!(send(&mut world, OWNER, &pause(0)), refused(OWNER));

    // Paused refuses a deposit and lets a withdrawal through.
    assert_eq!(send(&mut world, USER, &encode("deposit(uint256)", &[n(5)])), Err(encode("Paused()", &[])));
    assert_eq!(send(&mut world, USER, &encode("withdraw(uint256)", &[n(5)])), Ok(vec![]));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/std check"]
fn an_answer_counts_if_it_is_true_or_nothing_from_a_contract() {
    let failed = || Err(encode("SafeERC20FailedOperation(address)", &[word(TOKEN)]));
    let cases = [
        (TRUE, Ok(vec![])), (NOTHING, Ok(vec![])), (FALSE, failed()), (TWO, failed()), (SHORT, failed()),
        ("", failed()), (ABC, Err(b"abc".to_vec())),
    ];
    for (token, expected) in cases {
        for (method, after) in [("deposit(uint256)", (n(87), n(57))), ("withdraw(uint256)", (n(73), n(43)))] {
            // Arrange
            let mut world = locker(&from_hex(token));
            // Act
            let answer = send(&mut world, USER, &encode(method, &[n(7)]));
            // Assert
            assert_eq!(answer, expected, "{method} of a token {token:?}");
            assert_eq!(books(&world), if expected.is_ok() { after } else { (n(80), n(50)) }, "{method} {token:?}");
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/std check"]
fn the_token_is_sent_what_solidity_would_send() {
    // Arrange: the token logs its calldata and returns nothing.
    let mut world = locker(&from_hex("365f5f37365fa0"));
    let (user, me) = (word(USER), word(TARGET));
    let sent = [
        ("deposit(uint256)", encode("transferFrom(address,address,uint256)", &[user, me, n(9)])),
        ("withdraw(uint256)", encode("transfer(address,uint256)", &[user, n(9)])),
    ];
    for (method, expected) in sent {
        // Act
        let result = world.transact(USER, U256::ZERO, &encode(method, &[n(9)])).0;
        // Assert
        let ExecutionResult::Success { logs, .. } = result else { panic!("{result:?}") };
        assert_eq!(logs[0].data.data[..], expected);
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/std check"]
fn a_token_that_calls_back_finds_the_lock_taken() {
    let held = Err(encode("ReentrancyGuardReentrantCall()", &[]));
    let inner = [
        encode("deposit(uint256)", &[n(0)]), encode("withdraw(uint256)", &[n(0)]), encode("credit(address)", &[word(USER)]),
    ];
    for data in inner {
        for method in ["deposit(uint256)", "withdraw(uint256)"] {
            let mut world = locker(&calls_back(&data));
            assert_eq!(send(&mut world, USER, &encode(method, &[n(7)])), held);
            assert_eq!(books(&world), (n(80), n(50)));
        }
    }

    // A method without the lock answers, and the lock is free afterwards.
    let mut world = locker(&calls_back(&encode("owner()", &[])));
    for _ in 0..2 {
        assert_eq!(send(&mut world, USER, &encode("withdraw(uint256)", &[n(7)])), Ok(vec![]));
    }
    assert_eq!(books(&world), (n(66), n(36)));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/std check"]
fn sums_that_do_not_fit_and_credit_that_is_not_there_revert() {
    let panic = Err(encode("Panic(uint256)", &[n(0x11)]));
    let mut world = locker(&from_hex(TRUE));
    assert_eq!(send(&mut world, USER, &encode("withdraw(uint256)", &[n(51)])), panic);
    assert_eq!(send(&mut world, OWNER, &encode("withdraw(uint256)", &[n(1)])), panic);
    assert_eq!(send(&mut world, USER, &encode("deposit(uint256)", &[U256::MAX])), panic);
    assert_eq!(books(&world), (n(80), n(50)));
}
