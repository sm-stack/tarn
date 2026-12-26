//! The runtime of tests/refund: the hash of bytes in each turn of a loop, a
//! payment for gas, a word that leaves an `if` and the list that one side of an
//! `if` writes. Run by `make -C tests/refund check`.
use evmrun::{from_hex, keccak, load_code, Profile, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};
use std::collections::BTreeMap;

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const TO: Address = address!("000000000000000000000000000000000000beef");
const PANIC: &str = "4e487b710000000000000000000000000000000000000000000000000000000000000011";
/// Logs the gas that it starts with, less the 2 of GAS.
const COUNTS: &str = "5a5f5260205fa0";
/// Keeps the hash of its calldata at slot 0.
const KEEPS: &str = "365f5f37365f205f5500";
/// Reverts with the word 5.
const FAILS: &str = "60055f5260205ffd";

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn words(xs: &[U256]) -> Vec<u8> {
    xs.iter().flat_map(|x| x.to_be_bytes::<32>()).collect()
}

fn who(at: Address) -> U256 {
    U256::from_be_bytes(at.into_word().0)
}

fn hash(bytes: &[u8]) -> U256 {
    U256::from_be_slice(&keccak(bytes))
}

fn world(callee: &str) -> World {
    let mut world = World::new(&load_code("../tests/refund/formal/Witness.hex"));
    world.deploy(TO, &from_hex(callee));
    world.fund(SENDER, U256::MAX >> 1);
    world.fund(TARGET, U256::from(10).pow(n(24)));
    world
}

fn call(world: &mut World, signature: &str, args: &[u8]) -> (ExecutionResult, Profile) {
    world.transact(SENDER, U256::ZERO, &[&keccak(signature.as_bytes())[..4], args].concat())
}

fn output(result: &ExecutionResult) -> Vec<u8> {
    let ExecutionResult::Success { output, .. } = result else { panic!("{result:?}") };
    output.data().to_vec()
}

fn slots(xs: impl IntoIterator<Item = (u64, U256)>) -> BTreeMap<U256, U256> {
    xs.into_iter().filter(|(_, v)| !v.is_zero()).map(|(k, v)| (n(k), v)).collect()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/refund check"]
fn every_turn_hashes_the_same_bytes() {
    for (len, turns) in [(0, 2), (1, 0), (31, 1), (32, 3), (33, 2), (200, 5)] {
        let mut world = world(KEEPS);
        let data: Vec<u8> = (0..len).map(|i| i as u8 ^ 0xa5).collect();
        let mut args = words(&[n(64), n(turns), n(len)]);
        args.extend(&data);
        args.resize(96 + len.div_ceil(32) as usize * 32, 0);

        let (result, _) = call(&mut world, "stamp(bytes,uint256)", &args);

        assert!(output(&result).is_empty(), "{len} {turns}");
        assert_eq!(world.storage(TARGET), slots((0..=turns).map(|i| (i, hash(&data)))), "{len} {turns}");
    }
}

/// The gas from the first GAS of the contract to the second.
fn used(profile: &Profile) -> u64 {
    let at: Vec<usize> = (0..profile.steps.len()).filter(|&i| profile.steps[i].1 == 0x5a).collect();
    profile.steps[at[0] + 1..=at[1]].iter().map(|s| s.2).sum()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/refund check"]
fn the_gas_is_paid_back_at_the_lower_price() {
    for (price, most, base) in [(3, 7, 1000), (7, 3, 1000), (5, 5, 0), (3, 0, 9), (0, 3, 9)] {
        let mut world = world(COUNTS).pricing(price);

        let (result, profile) = call(&mut world, "refund(address,uint256,uint256)", &words(&[who(TO), n(base), n(most)]));

        let payment = n((used(&profile) + base) * most.min(price as u64));
        assert_eq!(output(&result), words(&[payment]), "{price} {most} {base}");
        assert_eq!(world.balance(TO), payment, "{price} {most} {base}");
        assert_eq!(world.storage(TARGET), slots([(0, n(base))]), "{price} {most} {base}");
        // With a value the EVM adds as much as the method gives without one.
        assert_eq!(result.logs()[0].data.data.as_ref(), words(&[n(2298)]), "{price} {most} {base}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/refund check"]
fn a_payment_that_overflows_or_fails_reverts() {
    let cases = [(KEEPS, U256::MAX, 1, PANIC), (KEEPS, U256::MAX >> 1, 7, PANIC), (FAILS, n(1), 1, "")];
    for (callee, base, most, why) in cases {
        let mut world = world(callee).pricing(9);

        let (result, _) = call(&mut world, "refund(address,uint256,uint256)", &words(&[who(TO), base, n(most)]));

        let ExecutionResult::Revert { output, .. } = result else { panic!("{base} {most}: {result:?}") };
        assert_eq!(output.as_ref(), from_hex(why), "{base} {most}");
        assert_eq!(world.storage(TARGET), slots([]), "{base} {most}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/refund check"]
fn a_word_leaves_either_side() {
    let mut world = world(KEEPS).limiting(1_000_000);
    let args = words(&[n(0), n(4)]);

    let (byte, _) = call(&mut world, "left(uint256,uint256)", &words(&[n(0x1234), n(4)]));
    let (gas, profile) = call(&mut world, "left(uint256,uint256)", &args);
    let (below, _) = call(&mut world, "left(uint256,uint256)", &words(&[n(0x1200), n(4)]));

    assert_eq!(output(&byte), words(&[n(0x30)]));
    // The contract starts with less by 21,000 and what the calldata costs.
    let selector = &keccak(b"left(uint256,uint256)")[..4];
    let calldata: u64 = selector.iter().chain(&args).map(|&b| if b == 0 { 4 } else { 16 }).sum();
    let at = profile.steps.iter().position(|s| s.1 == 0x5a).expect("GAS runs");
    let before: u64 = profile.steps[..=at].iter().map(|s| s.2).sum();
    assert_eq!(output(&gas), words(&[n(1_000_000 - 21_000 - calldata - before - 2500 - 4)]));
    let ExecutionResult::Revert { output, .. } = below else { panic!("{below:?}") };
    assert_eq!(output.as_ref(), from_hex(PANIC));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/refund check"]
fn a_list_is_hashed_on_one_side_and_sent_on_the_other() {
    for len in [0, 1, 2, 7] {
        let list: Vec<U256> = (0..len).map(|i| n(100 + i)).collect();
        let kept: Vec<U256> = (0..len).map(|i| n(i * i)).collect();
        for (to, x) in [(TO, 8), (TO, 9), (Address::ZERO, 9), (Address::ZERO, 0)] {
            let mut world = world(KEEPS);
            world.set_storage(TARGET, n(5), n(99));
            list.iter().zip(&kept).for_each(|(k, v)| world.set_storage(TARGET, *k, *v));
            let before = world.storage(TARGET);

            let args = [words(&[who(to), n(96), n(x), n(len)]), words(&list)].concat();
            let (result, _) = call(&mut world, "close(address,uint256[],uint256)", &args);

            let left = if x < 9 { hash(&[words(&[n(99)]), words(&list)].concat()) } else { n(x) };
            assert_eq!(output(&result), words(&[left]), "{len} {to} {x}");
            let after = before.into_iter().chain(slots([(0, left), (1, n(x))])).collect::<BTreeMap<_, _>>();
            assert_eq!(world.storage(TARGET), after, "{len} {to} {x}");
            let sent = x >= 9 && to == TO;
            let head = |x: u64, xs: &[U256]| [words(&[n(x), n(64), n(len)]), words(xs)].concat();
            assert_eq!(world.storage(TO).get(&n(0)).copied(), sent.then(|| hash(&head(x, &kept))), "{len} {to} {x}");
            let logged: Vec<_> = result.logs().iter().map(|l| (l.data.topics().to_vec(), l.data.data.to_vec())).collect();
            assert_eq!(logged, if sent { vec![(vec![n(x).into()], head(7, &list))] } else { vec![] }, "{len} {to} {x}");
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/refund check"]
fn a_guard_after_the_list_ends_the_method() {
    for (at_5, callee, x, why) in [(100, KEEPS, 8, vec![]), (100, FAILS, 9, words(&[n(5)]))] {
        let mut world = world(callee);
        world.set_storage(TARGET, n(5), n(at_5));

        let args = words(&[who(TO), n(96), n(x), n(1), n(3)]);
        let (result, _) = call(&mut world, "close(address,uint256[],uint256)", &args);

        let ExecutionResult::Revert { output, .. } = result else { panic!("{x}: {result:?}") };
        assert_eq!(output.as_ref(), why, "{x}");
        assert_eq!(world.storage(TARGET), slots([(5, n(at_5))]), "{x}");
    }
}
