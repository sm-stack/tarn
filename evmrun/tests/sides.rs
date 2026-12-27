//! The runtime of tests/sides: bytes that one side of an `if` hashes, sends or
//! logs, and what both sides go on with. Run by `make -C tests/sides check`.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};
use std::collections::BTreeMap;

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const TO: Address = address!("000000000000000000000000000000000000beef");
/// Keeps the hash of its calldata at slot 0.
const KEEPS: &str = "365f5f37365f205f5500";
/// Reverts with the word 5.
const FAILS: &str = "60055f5260205ffd";

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn word(x: U256) -> [u8; 32] {
    x.to_be_bytes()
}

/// `x` and `data` as `abi.encode(x, data)`, or the call of `tell` with `to`.
fn encode(head: &[U256], data: &[u8], tail: &[U256]) -> Vec<u8> {
    let (at, len) = (n(32 * (head.len() + 1 + tail.len()) as u64), n(data.len() as u64));
    let words = head.iter().chain([&at]).chain(tail).chain([&len]).flat_map(|w| word(*w));
    let padding = vec![0; data.len().div_ceil(32) * 32 - data.len()];
    words.chain(data.iter().copied()).chain(padding).collect()
}

fn tell(world: &mut World, to: Address, data: &[u8], x: u64) -> ExecutionResult {
    let selector = &keccak(b"tell(address,bytes,uint256)")[..4];
    let input = [selector, &encode(&[U256::from_be_bytes(to.into_word().0)], data, &[n(x)])].concat();
    world.transact(SENDER, U256::ZERO, &input).0
}

fn world(callee: &str) -> World {
    let mut world = World::new(&load_code("../tests/sides/formal/Witness.hex"));
    world.deploy(TO, &from_hex(callee));
    world.set_storage(TARGET, n(2), n(77));
    world
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/sides check"]
fn each_side_uses_the_bytes_and_goes_on() {
    for len in [0, 1, 31, 32, 33, 64, 200] {
        let data: Vec<u8> = (0..len).map(|i| i as u8 ^ 0xa5).collect();
        let hash = |bytes: &[u8]| U256::from_be_slice(&keccak(bytes));
        for (to, x) in [(TO, 8), (TO, 9), (Address::ZERO, 9), (Address::ZERO, 0)] {
            let mut world = world(KEEPS);

            let result = tell(&mut world, to, &data, x);

            let ExecutionResult::Success { output, logs, .. } = result else { panic!("{len} {to} {x}: {result:?}") };
            let (low, sent) = (x < 9, x >= 9 && to == TO);
            let left = if low { n(77) } else { n(x) };
            let slots = BTreeMap::from([(n(0), left), (n(1), n(x)), (n(2), n(77)), (n(7), if low { hash(&data) } else { n(0) })]);
            assert_eq!(output.data().as_ref(), word(left), "{len} {to} {x}");
            assert_eq!(world.storage(TARGET), slots.into_iter().filter(|(_, v)| !v.is_zero()).collect(), "{len} {to} {x}");
            let kept = world.storage(TO).get(&n(0)).copied();
            assert_eq!(kept, sent.then(|| hash(&encode(&[n(x)], &data, &[]))), "{len} {to} {x}");
            let logged: Vec<_> = logs.iter().map(|l| (l.data.topics().to_vec(), l.data.data.to_vec())).collect();
            assert_eq!(logged, if sent { vec![(vec![n(x).into()], data.clone())] } else { vec![] }, "{len} {to} {x}");
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/sides check"]
fn a_call_that_fails_on_one_side_ends_the_method() {
    let mut world = world(FAILS);

    let result = tell(&mut world, TO, b"abc", 9);

    let ExecutionResult::Revert { output, .. } = result else { panic!("{result:?}") };
    assert_eq!(output.as_ref(), word(n(5)));
    assert_eq!(world.storage(TARGET), BTreeMap::from([(n(2), n(77))]));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/sides check"]
fn only_64_bytes_are_hashed() {
    for len in [0, 63, 64, 65, 96] {
        let data: Vec<u8> = (0..len).map(|i| i as u8 ^ 0xa5).collect();
        let mut world = world(KEEPS);
        let input = [&keccak(b"mark(bytes)")[..4], &encode(&[], &data, &[])].concat();

        let result = world.transact(SENDER, U256::ZERO, &input).0;

        assert!(matches!(&result, ExecutionResult::Success { output, .. } if output.data().is_empty()), "{len}: {result:?}");
        let hash = (len == 64).then(|| U256::from_be_slice(&keccak(&data)));
        assert_eq!(world.storage(TARGET).get(&n(0)).copied(), hash, "{len}");
    }
}
