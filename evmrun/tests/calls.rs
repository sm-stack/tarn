//! The runtime of tests/calls against callees that answer in each way a
//! callee can. Run by `make -C tests/calls check`.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const THEM: Address = address!("0000000000000000000000000000000000000309");
const NOBODY: Address = address!("1111111111111111111111111111111111111111");

/// Returns the sum of the two words it is sent.
const ADD: &str = "5f35602035015f5260205ff3";
/// Returns its calldata.
const ECHO: &str = "365f5f37365ff3";
/// Reverts with the three bytes of "abc".
const ABC: &str = "626162635f526003601dfd";
/// Returns 31 bytes.
const SHORT: &str = "601f5ff3";
/// Returns the words 7 and 8.
const PAIR: &str = "60075f52600860205260405ff3";
/// Slot 5 takes the call's value, slot 6 the caller. Returns five bytes.
const MARK: &str = "346005553360065560055ff3";

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn word(a: Address) -> U256 {
    U256::from_be_bytes(a.into_word().0)
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    let mut data = keccak(signature.as_bytes())[..4].to_vec();
    args.iter().for_each(|w| data.extend(w.to_be_bytes::<32>()));
    data
}

fn bytes(words: &[U256]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_be_bytes::<32>()).collect()
}

/// Calls the contract once with this calldata and returns nothing.
fn calls_back(data: &[u8]) -> Vec<u8> {
    let len = u8::try_from(data.len()).unwrap();
    let head = [&[0x60, len, 0x60, 36, 0x5f, 0x39, 0x5f, 0x5f, 0x60, len, 0x5f, 0x5f, 0x73], TARGET.as_slice(), &[0x5a, 0xf1, 0x00]].concat();
    assert_eq!(head.len(), 36);
    [&head, data].concat()
}

fn world(them: &[u8]) -> World {
    let mut world = World::new(&load_code("../tests/calls/formal/Witness.hex"));
    world.fund(SENDER, n(1_000_000));
    world.fund(TARGET, n(1_000));
    world.deploy(THEM, them);
    world
}

/// Returned bytes, or the bytes of a revert. An exceptional halt is `None`.
fn send(world: &mut World, value: u64, data: &[u8]) -> Option<Result<Vec<u8>, Vec<u8>>> {
    match world.transact(SENDER, n(value), data).0 {
        ExecutionResult::Success { output, .. } => Some(Ok(output.data().to_vec())),
        ExecutionResult::Revert { output, .. } => Some(Err(output.to_vec())),
        ExecutionResult::Halt { .. } => None,
    }
}

fn returns(words: &[U256]) -> Option<Result<Vec<u8>, Vec<u8>>> {
    Some(Ok(bytes(words)))
}

fn reverts(data: &[u8]) -> Option<Result<Vec<u8>, Vec<u8>>> {
    Some(Err(data.to_vec()))
}

fn slot(world: &World, key: u64) -> U256 {
    world.storage(TARGET).get(&n(key)).copied().unwrap_or_default()
}

const PAY: &str = "pay(address,uint256)";
const SEND: &str = "send(address,uint256,uint256)";
const BORROW: &str = "borrow(address,uint256,uint256)";
const SUM: &str = "sum(address,uint256)";
const AROUND: &str = "around(address)";

#[test]
#[ignore = "requires the generated witness, run make -C tests/calls check"]
fn call_sends_value_and_the_slot_is_read_after_it() {
    // An account without code, one that calls back, and a revert.
    let mut plain = world(&[]);
    assert_eq!(send(&mut plain, 0, &encode(PAY, &[word(NOBODY), n(40)])), returns(&[n(1)]));
    assert_eq!((plain.balance(NOBODY), plain.balance(TARGET)), (n(40), n(960)));

    let mut again = world(&calls_back(&encode(PAY, &[word(NOBODY), n(0)])));
    assert_eq!(send(&mut again, 0, &encode(PAY, &[word(THEM), n(3)])), returns(&[n(2)]));
    assert_eq!(slot(&again, 0), n(2));

    let mut fails = world(&from_hex(ABC));
    assert_eq!(send(&mut fails, 0, &encode(PAY, &[word(THEM), n(3)])), reverts(b"abc"));
    assert_eq!((slot(&fails, 0), fails.balance(THEM)), (n(0), n(0)));

    // More than the contract holds: the call fails without data.
    assert_eq!(send(&mut world(&[]), 0, &encode(PAY, &[word(NOBODY), n(1_001)])), reverts(&[]));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/calls check"]
fn words_go_out_and_the_first_of_the_reply_comes_back() {
    let data = encode(SEND, &[word(THEM), n(30), n(12)]);
    let mut adds = world(&from_hex(ADD));
    assert_eq!(send(&mut adds, 0, &data), returns(&[n(42)]));
    assert_eq!(slot(&adds, 1), n(42));
    assert_eq!(send(&mut world(&from_hex(ECHO)), 0, &data), returns(&[n(30)]));
    for them in [SHORT, ABC, ""] {
        assert_eq!(send(&mut world(&from_hex(them)), 0, &data), reverts(&[]), "{them}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/calls check"]
fn callcode_runs_here_with_its_own_value() {
    let data = encode(BORROW, &[word(THEM), n(7), n(9)]);
    let mut marks = world(&from_hex(MARK));
    assert_eq!(send(&mut marks, 0, &data), Some(Ok(vec![0; 5])));
    assert_eq!((slot(&marks, 5), slot(&marks, 6)), (n(7), word(TARGET)));
    assert_eq!((marks.balance(TARGET), marks.balance(THEM)), (n(1_000), n(0)));
    assert!(marks.storage(THEM).is_empty());
    // What the callee is sent: four bytes and two words.
    let typed = encode("add(uint256,uint256)", &[n(7), n(9)]);
    assert_eq!(send(&mut world(&from_hex(ECHO)), 0, &data), Some(Ok(typed)));
    assert_eq!(send(&mut world(&from_hex(ABC)), 0, &data), reverts(b"abc"));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/calls check"]
fn a_query_reads_another_account_and_halts_past_its_reply() {
    let at = |off: u64| encode(SUM, &[word(THEM), n(off)]);
    let mut pair = world(&from_hex(PAIR));
    assert_eq!(send(&mut pair, 0, &at(0)), returns(&[n(7)]));
    assert_eq!(send(&mut pair, 0, &at(32)), returns(&[n(8)]));
    assert_eq!(send(&mut pair, 0, &at(33)), None);
    assert_eq!(send(&mut pair, 0, &encode(SUM, &[word(THEM), U256::MAX])), None);
    assert_eq!(send(&mut pair, 0, &encode(SUM, &[word(NOBODY), n(0)])), reverts(&[]));
    // Under STATICCALL the callee cannot write.
    assert_eq!(send(&mut world(&from_hex(MARK)), 0, &at(0)), reverts(&[]));
    assert_eq!(send(&mut world(&from_hex(ABC)), 0, &at(0)), reverts(b"abc"));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/calls check"]
fn a_slot_is_read_again_after_a_call_and_not_after_a_static_one() {
    // Neither callee reads a slot, so each SLOAD is the contract's.
    let loads = |w: &mut World, data: &[u8]| {
        let (result, profile) = w.transact(SENDER, n(0), data);
        assert!(result.is_success());
        profile.ops["SLOAD"].1
    };
    let around = encode(AROUND, &[word(THEM)]);
    let mut pair = world(&from_hex(PAIR));
    pair.set_storage(TARGET, n(1), n(100));
    assert_eq!(send(&mut pair, 0, &around), returns(&[n(207)]));
    assert_eq!(loads(&mut pair, &around), 1);
    assert_eq!(loads(&mut pair, &encode(PAY, &[word(THEM), n(0)])), 2);
    assert_eq!(send(&mut world(&from_hex(SHORT)), 0, &around), reverts(&[]));
    assert_eq!(send(&mut world(&from_hex(ABC)), 0, &around), reverts(b"abc"));
    assert_eq!(send(&mut world(&from_hex(MARK)), 0, &around), reverts(&[]));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/calls check"]
fn receive_and_fallback_take_what_no_method_does() {
    let with = |them: &str| {
        let mut w = world(&from_hex(them));
        assert_eq!(send(&mut w, 0, &encode("setTarget(address)", &[word(THEM)])), Some(Ok(vec![])));
        w
    };
    let mut echo = with(ECHO);
    assert_eq!(send(&mut echo, 9, &[]), Some(Ok(vec![])));
    assert_eq!(slot(&echo, 1), n(9));
    // Shorter than a selector, one of nobody, and the first three bytes of
    // one whose last byte is not there.
    for data in [vec![0], vec![0xc4, 0x07, 0x68], encode("nobody()", &[]), encode("nobody()", &[n(1), n(2), n(3)])] {
        assert_eq!(send(&mut echo, 0, &data), Some(Ok(data)));
    }
    // The target's code writes our slots, sees our caller and our value.
    let mut marks = with(MARK);
    assert_eq!(send(&mut marks, 11, &[1]), Some(Ok(vec![0; 5])));
    assert_eq!((slot(&marks, 5), slot(&marks, 6)), (n(11), word(SENDER)));
    assert!(marks.storage(THEM).is_empty());
    assert_eq!(send(&mut with(ABC), 5, &[1]), reverts(b"abc"));
    // A method takes no value, whatever the fallback does.
    assert_eq!(send(&mut echo, 1, &encode(PAY, &[word(NOBODY), n(0)])), reverts(&[]));
}
