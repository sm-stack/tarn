//! The runtime of tests/payouts: calls and creations inside loops and on one
//! side of a condition. Run by `make -C tests/payouts check`.
use evmrun::{create2_address, from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const A: Address = address!("000000000000000000000000000000000000030a");
const B: Address = address!("000000000000000000000000000000000000030b");
const C: Address = address!("000000000000000000000000000000000000030c");

/// Reverts with the three bytes of "abc".
const ABC: &str = "626162635f526003601dfd";
/// Counts its calls in slot 0 and keeps the last word it was told in slot 1.
const COUNT: &str = "5f546001015f556004356001555f5ff3";
/// Takes ether and reverts when it is told something.
const DEAF: &str = "36600557005b5f5ffd";
/// Answers each payment with 64 bytes, so that the return buffer changes.
const LOUD: &str = "60405ff3";

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn word(a: Address) -> U256 {
    U256::from_be_bytes(a.into_word().0)
}

fn bytes(words: &[U256]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_be_bytes::<32>()).collect()
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    [&keccak(signature.as_bytes())[..4], &bytes(args)].concat()
}

/// `payAll` of these pairs.
fn pay_all(pairs: &[(Address, u64)]) -> Vec<u8> {
    let len = pairs.len() as u64;
    let mut args = vec![n(64), n(96 + 32 * len), n(len)];
    args.extend(pairs.iter().map(|p| word(p.0)));
    args.push(n(len));
    args.extend(pairs.iter().map(|p| n(p.1)));
    encode("payAll(address[],uint256[])", &args)
}

fn pay_one(to: Address, amount: u64, tell: bool) -> Vec<u8> {
    encode("payOne(address,uint256,bool)", &[word(to), n(amount), n(tell.into())])
}

fn world(callees: &[(Address, &str)]) -> World {
    let mut world = World::new(&load_code("../tests/payouts/formal/Witness.hex"));
    world.fund(SENDER, n(1_000_000));
    world.fund(TARGET, n(1_000));
    callees.iter().for_each(|(at, code)| world.deploy(*at, &from_hex(code)));
    world
}

fn send(world: &mut World, data: &[u8]) -> (Result<Vec<U256>, Vec<u8>>, usize) {
    match world.transact(SENDER, U256::ZERO, data).0 {
        ExecutionResult::Success { output, logs, .. } => {
            (Ok(output.data().chunks(32).map(U256::from_be_slice).collect()), logs.len())
        }
        ExecutionResult::Revert { output, .. } => (Err(output.to_vec()), 0),
        ExecutionResult::Halt { reason, .. } => panic!("{reason:?}"),
    }
}

fn slot(world: &World, at: Address, key: u64) -> U256 {
    world.storage(at).get(&n(key)).copied().unwrap_or_default()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/payouts check"]
fn a_batch_pays_each_and_counts_once() {
    let mut world = world(&[(A, LOUD), (B, COUNT)]);
    let paid = send(&mut world, &pay_all(&[(A, 5), (B, 7), (C, 0), (A, 11)]));
    assert_eq!(paid, (Ok(vec![n(23)]), 4));
    assert_eq!([A, B, C].map(|a| world.balance(a)), [n(16), n(7), n(0)]);
    assert_eq!((world.balance(TARGET), slot(&world, TARGET, 0)), (n(977), n(23)));
    assert_eq!(slot(&world, B, 0), n(1));
    // No pair at all.
    assert_eq!(send(&mut world, &pay_all(&[])), (Ok(vec![n(0)]), 0));
    assert_eq!(slot(&world, TARGET, 0), n(23));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/payouts check"]
fn one_failed_payment_takes_back_the_batch() {
    let mut world = world(&[(A, LOUD), (B, ABC)]);
    assert_eq!(send(&mut world, &pay_all(&[(A, 5), (B, 7), (A, 1)])).0, Err(b"abc".to_vec()));
    // More than the contract has: the call never starts and has no data.
    assert_eq!(send(&mut world, &pay_all(&[(A, 5), (A, 996)])).0, Err(vec![]));
    assert_eq!((world.balance(A), world.balance(TARGET)), (n(0), n(1_000)));
    // Lists of two lengths.
    let args = [n(64), n(128), n(1), word(A), n(0)];
    assert_eq!(send(&mut world, &encode("payAll(address[],uint256[])", &args)).0, Err(vec![]));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/payouts check"]
fn a_payee_is_told_only_if_asked() {
    let mut world = world(&[(A, COUNT), (B, DEAF), (C, ABC)]);
    assert_eq!(send(&mut world, &pay_one(A, 5, false)), (Ok(vec![n(5)]), 0));
    assert_eq!((slot(&world, A, 0), slot(&world, A, 1)), (n(1), n(0)));
    assert_eq!(send(&mut world, &pay_one(A, 6, true)), (Ok(vec![n(11)]), 0));
    assert_eq!((slot(&world, A, 0), slot(&world, A, 1)), (n(3), n(6)));
    // One that does not listen keeps its payment and is counted.
    assert_eq!(send(&mut world, &pay_one(B, 7, true)), (Ok(vec![n(18)]), 0));
    assert_eq!((world.balance(B), slot(&world, TARGET, 1)), (n(7), n(1)));
    // One that does not take it is an error, with its own data.
    assert_eq!(send(&mut world, &pay_one(C, 7, true)).0, Err(b"abc".to_vec()));
    assert_eq!((slot(&world, TARGET, 0), slot(&world, TARGET, 1)), (n(18), n(1)));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/payouts check"]
fn a_batch_of_children_has_consecutive_salts() {
    let mut world = world(&[]);
    let hex = load_code("../tests/payouts/formal/Witness.hex");
    let init = [&hex[hex.len() - 26..], &bytes(&[n(77)])].concat();
    let child = |salt: u64| create2_address(TARGET, &n(salt).to_be_bytes(), &init);
    let make = |count: u64, salt: u64| encode("makeAll(uint256,uint256,uint256)", &[n(count), n(salt), n(77)]);
    assert_eq!(send(&mut world, &make(3, 9)), (Ok(vec![word(child(11))]), 0));
    for salt in 9..12 {
        assert_eq!((world.code_at(child(salt)).len(), slot(&world, child(salt), 0)), (8, n(77)));
    }
    // The second address is taken, so the first is not made either.
    assert_eq!(send(&mut world, &make(2, 8)).0, Err(vec![]));
    assert!(world.code_at(child(8)).is_empty());
    assert_eq!(slot(&world, TARGET, 2), word(child(11)));
}
