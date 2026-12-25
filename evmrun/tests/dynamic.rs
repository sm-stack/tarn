//! The runtime of tests/dynamic: arrays whose length the caller gives. Run by
//! `make -C tests/dynamic check`.
use evmrun::{keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");

fn n(x: u64) -> U256 {
    U256::from(x)
}

/// A call with one array, whose offset and length are as given, and the words
/// of the head after it.
fn encode(signature: &str, head: &[U256], offset: U256, length: U256, items: &[U256]) -> Vec<u8> {
    let mut data = keccak(signature.as_bytes())[..4].to_vec();
    let words = [&[offset], head, &[length], items].concat();
    words.iter().for_each(|w| data.extend(w.to_be_bytes::<32>()));
    data
}

fn total(items: &[U256]) -> Vec<u8> {
    encode("total(bytes32[])", &[], n(32), U256::from(items.len()), items)
}

fn world(slots: &[(U256, U256)]) -> World {
    let mut world = World::new(&load_code("../tests/dynamic/formal/Witness.hex"));
    slots.iter().for_each(|(k, v)| world.set_storage(TARGET, *k, *v));
    world
}

/// What is returned, or the data of a revert.
fn send(world: &mut World, data: &[u8]) -> Result<Vec<u8>, Vec<u8>> {
    match world.transact(SENDER, U256::ZERO, data).0 {
        ExecutionResult::Success { output, .. } => Ok(output.data().to_vec()),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{reason:?}"),
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/dynamic check"]
fn the_words_that_a_caller_names_are_added() {
    // Arrange: a slot that is a hash is as good as a small one.
    let far = U256::from_be_bytes(keccak(b"slot"));
    let mut world = world(&[(n(1), n(7)), (far, n(90)), (U256::MAX, n(900))]);

    // Act and Assert: no slot, one, an empty one and one twice.
    for (items, sum) in [(vec![], 0), (vec![n(1)], 7), (vec![n(1), n(2), far, U256::MAX], 997), (vec![far, far], 180)] {
        assert_eq!(send(&mut world, &total(&items)), Ok(n(sum).to_be_bytes::<32>().to_vec()), "{items:?}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/dynamic check"]
fn a_sum_that_does_not_fit_reverts() {
    let mut world = world(&[(n(1), U256::MAX), (n(2), n(1))]);
    let panic = [&[0x4e, 0x48, 0x7b, 0x71][..], &n(0x11).to_be_bytes::<32>()].concat();
    assert_eq!(send(&mut world, &total(&[n(1), n(2)])), Err(panic));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/dynamic check"]
fn an_array_outside_the_calldata_is_refused() {
    let mut world = world(&[]);
    let all = total(&[n(1), n(2)]);
    let bad = [
        all[..all.len() - 1].to_vec(),
        encode("total(bytes32[])", &[], n(32), U256::from(1u128 << 64), &[]),
        encode("total(bytes32[])", &[], n(32), U256::MAX, &[]),
        encode("total(bytes32[])", &[], U256::MAX, n(0), &[]),
    ];
    for data in bad {
        assert_eq!(send(&mut world, &data), Err(vec![]));
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/dynamic check"]
fn a_word_goes_to_each_slot_that_a_caller_names() {
    let mut world = world(&[(n(3), n(5)), (n(4), n(6))]);
    let data = encode("fill(bytes32[],uint256)", &[n(8)], n(64), n(2), &[n(3), U256::MAX]);
    assert_eq!(send(&mut world, &data), Ok(vec![]));
    let storage = world.storage(TARGET);
    assert_eq!([n(3), n(4), U256::MAX].map(|k| storage[&k]), [n(8), n(6), n(8)]);
}
