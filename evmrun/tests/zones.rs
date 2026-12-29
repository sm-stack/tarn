//! The runtime of tests/zones against the bytes that Solidity writes for
//! arguments with structs and lists in each other: what it sends, logs and
//! returns. Run by `make -C tests/zones check`.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const ONE: Address = address!("000000000000000000000000000000000000beef");
/// Logs its calldata and returns the selector in it, as a `bytes4`.
const ACCEPTS: &str = "365f5f37365fa05f3563ffffffff60e01b165f5260205ff3";
/// Reverts with its calldata.
const REFUSES: &str = "365f5f37365ffd";
/// Returns the hash of its calldata, and can run in a STATICCALL.
const HASHES: &str = "365f5f37365f205f5260205ff3";

const SPENT: &str = "(uint8,address,uint256,uint256)";
const RECEIVED: &str = "(uint8,address,uint256,uint256,address)";
const TRANSFER: &str = "(uint8,address,address,address,uint256,uint256)";
const NOTE: &str = "(bytes,int24)";
const BATCH: &str = "(address,address,address,uint256[],uint256[])";

fn zone_parameters() -> String {
    format!("(bytes32,address,address,{SPENT}[],{RECEIVED}[],bytes,bytes32[],uint256,uint256,bytes32)")
}

fn parcel_type() -> String {
    format!("(address,{NOTE},{SPENT},bool)")
}

fn n(x: u64) -> U256 {
    U256::from(x)
}

/// A value as the ABI has it: words of its own, or what stands behind an
/// offset.
#[derive(Clone)]
enum Value {
    Words(Vec<U256>),
    Behind(Vec<U256>),
}
use Value::{Behind, Words};

fn one(x: u64) -> Value {
    Words(vec![n(x)])
}

/// The words of a tuple or of the elements of an array.
fn tuple(parts: &[Value]) -> Vec<U256> {
    let head: usize = parts.iter().map(|p| match p { Words(w) => w.len(), Behind(_) => 1 }).sum();
    let (mut front, mut tail): (Vec<U256>, Vec<U256>) = (vec![], vec![]);
    for part in parts {
        match part {
            Words(words) => front.extend(words),
            Behind(words) => {
                front.push(n(32 * (head + tail.len()) as u64));
                tail.extend(words);
            }
        }
    }
    front.extend(tail);
    front
}

fn behind(parts: &[Value]) -> Value {
    Behind(tuple(parts))
}

fn array(parts: &[Value]) -> Value {
    Behind([vec![n(parts.len() as u64)], tuple(parts)].concat())
}

fn list(xs: &[U256]) -> Value {
    Behind([&[n(xs.len() as u64)], xs].concat())
}

/// `len` bytes, none of them zero.
fn bytes(seed: u8, len: usize) -> Value {
    let mut all = vec![0u8; len.div_ceil(32) * 32];
    for (i, b) in all[..len].iter_mut().enumerate() {
        *b = (i as u8).wrapping_add(seed) | 1;
    }
    Behind([vec![n(len as u64)], all.chunks(32).map(U256::from_be_slice).collect()].concat())
}

fn numbers(count: u64, seed: u64) -> Vec<U256> {
    (0..count).map(|i| (n(seed + i) << 200) | n(i + 1)).collect()
}

/// `count` structs of `each` words. The first is a `uint8` and each other an
/// address or a number.
fn structs(each: u64, count: u64, seed: u64) -> Value {
    array(&(0..count).map(|i| Words((0..each).map(|k| n(if k == 0 { i } else { seed + 100 * i + k })).collect())).collect::<Vec<_>>())
}

fn order(offer: u64, asked: u64, extra: usize, hashes: u64) -> Value {
    behind(&[
        Words(vec![U256::MAX - n(5), n(0xfeed), n(0xface)]), structs(4, offer, 1000), structs(5, asked, 5000), bytes(7, extra),
        list(&numbers(hashes, 9)), Words(vec![n(11), U256::MAX, n(13)]),
    ])
}

/// The tick is -2.
fn note(len: usize) -> Value {
    behind(&[bytes(3, len), Words(vec![U256::ZERO - n(2)])])
}

fn parcel(len: usize) -> Value {
    behind(&[one(0xa11ce), note(len), Words(vec![n(255), n(0x70c), n(8), U256::MAX]), one(1)])
}

fn batch(ids: u64, amounts: u64, seed: u64) -> Value {
    behind(&[Words(vec![n(seed), n(seed + 1), n(seed + 2)]), list(&numbers(ids, seed)), list(&numbers(amounts, seed + 50))])
}

fn call(name: &str, types: &str, words: &[U256]) -> Vec<u8> {
    keccak(format!("{name}({types})").as_bytes())[..4].iter().copied().chain(flat(words)).collect()
}

fn flat(words: &[U256]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_be_bytes::<32>()).collect()
}

fn callee() -> Value {
    Words(vec![U256::from_be_slice(ONE.as_slice())])
}

/// What each method is called with and the calldata that it sends: its own
/// arguments without the address.
fn authorize(order: Value) -> (Vec<u8>, Vec<u8>) {
    let types = zone_parameters();
    (call("authorize", &format!("address,{types}"), &tuple(&[callee(), order.clone()])), call("authorizeOrder", &types, &tuple(&[order])))
}

fn execute(transfers: Value) -> (Vec<u8>, Vec<u8>) {
    (call("execute", &format!("address,{TRANSFER}[]"), &tuple(&[callee(), transfers.clone()])),
     call("execute", &format!("{TRANSFER}[]"), &tuple(&[transfers])))
}

fn file(parcel: Value, more: Value) -> (Vec<u8>, Vec<u8>) {
    let types = format!("uint256,{},bytes", parcel_type());
    (call("file", &format!("address,{types}"), &tuple(&[callee(), one(77), parcel.clone(), more.clone()])),
     call("file", &types, &tuple(&[one(77), parcel, more])))
}

fn batches(all: &[Value]) -> (Vec<u8>, Vec<u8>) {
    (call("batch", &format!("address,{BATCH}[]"), &tuple(&[callee(), array(all)])),
     call("executeBatch1155", &format!("{BATCH}[]"), &tuple(&[array(all)])))
}

/// `xs` has the `kept` first ones before a zero, if one is in it.
fn screen(xs: &[U256], len: usize) -> (Vec<u8>, Vec<u8>) {
    let kept: Vec<U256> = xs.iter().copied().take_while(|x| !x.is_zero()).collect();
    (call("screen", "address,uint256,uint256[],bytes", &tuple(&[callee(), one(6), list(xs), bytes(5, len)])),
     call("take", "(uint256,uint256[],bytes),bytes", &tuple(&[behind(&[one(6), list(&kept), bytes(5, len)]), bytes(5, len)])))
}

fn world(code: &str) -> World {
    let mut world = World::new(&load_code("../tests/zones/formal/Witness.hex"));
    world.deploy(ONE, &from_hex(code));
    world.fund(SENDER, U256::MAX >> 1);
    world
}

fn send(world: &mut World, data: &[u8]) -> ExecutionResult {
    world.transact(SENDER, U256::ZERO, data).0
}

/// The call sends exactly `sent`, and reverts with what its callee did.
fn sends(case: &str, (data, sent): (Vec<u8>, Vec<u8>)) -> Vec<u8> {
    let taken = send(&mut world(ACCEPTS), &data);
    assert!(taken.is_success(), "{case}: {taken:?}");
    let logs = taken.logs();
    assert_eq!((logs.len(), logs[0].address), (1, ONE), "{case}");
    assert_eq!(logs[0].data.data.to_vec(), sent, "{case}");
    let refused = send(&mut world(REFUSES), &data);
    let ExecutionResult::Revert { output, .. } = refused else { panic!("{case}: {refused:?}") };
    assert_eq!(output.to_vec(), sent, "{case}");
    taken.output().unwrap().to_vec()
}

/// The call reverts with no data, and before it calls: the callee would log or
/// return.
fn stops(case: &str, data: &[u8]) {
    for code in [ACCEPTS, REFUSES] {
        match send(&mut world(code), data) {
            ExecutionResult::Revert { output, .. } => assert!(output.is_empty(), "{case}"),
            other => panic!("{case}: {other:?}"),
        }
    }
}

/// A `bytes4` as a word of its own.
fn selector(data: &[u8]) -> Vec<u8> {
    [&data[..4], &[0; 28]].concat()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/zones check"]
fn a_zone_gets_the_struct_as_solidity_encodes_it() {
    for (offer, asked, extra, hashes) in [(0, 0, 0, 0), (1, 1, 1, 1), (2, 3, 32, 4), (3, 0, 33, 0), (0, 4, 0, 7), (5, 6, 95, 2)] {
        let (data, sent) = authorize(order(offer, asked, extra, hashes));
        let answer = sends(&format!("{offer} {asked} {extra} {hashes}"), (data, sent.clone()));
        assert_eq!(answer, selector(&sent));
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/zones check"]
fn a_conduit_gets_the_list_of_transfers() {
    for count in [0, 1, 2, 17] {
        let (data, sent) = execute(structs(6, count, 300));
        assert_eq!(sends(&format!("{count}"), (data, sent.clone())), selector(&sent));
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/zones check"]
fn a_struct_in_a_struct_and_bytes_behind_it() {
    for (inner, more) in [(0, 0), (1, 31), (32, 32), (33, 1), (100, 0), (0, 64)] {
        assert!(sends(&format!("{inner} {more}"), file(parcel(inner), bytes(9, more))).is_empty());
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/zones check"]
fn a_view_method_sends_a_list_and_a_struct() {
    for (count, len) in [(0, 0), (1, 5), (4, 32), (9, 70)] {
        let types = format!("uint256[],{NOTE}");
        let xs = list(&numbers(count, 2));
        let data = call("count", &format!("address,{types}"), &tuple(&[callee(), xs.clone(), note(len)]));
        let sent = call("count", &types, &tuple(&[xs, note(len)]));
        let answer = send(&mut world(HASHES), &data);
        assert!(answer.is_success(), "{count} {len}: {answer:?}");
        assert_eq!(answer.output().unwrap().to_vec(), keccak(&sent), "{count} {len}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/zones check"]
fn an_event_has_a_struct_and_a_list_of_structs() {
    let types = format!("uint256,{},{SPENT}[]", parcel_type());
    for (len, items) in [(0, 0), (1, 1), (64, 3), (65, 0)] {
        let words = tuple(&[one(5), parcel(len), structs(4, items, 40)]);
        let result = send(&mut world(ACCEPTS), &call("note", &types, &words));
        assert!(result.is_success(), "{len} {items}: {result:?}");
        let logs = result.logs();
        assert_eq!((logs.len(), logs[0].address), (1, TARGET));
        assert_eq!(logs[0].topics(), &[keccak(format!("Filed({types})").as_bytes())]);
        assert_eq!(logs[0].data.data.to_vec(), flat(&words), "{len} {items}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/zones check"]
fn a_struct_that_the_method_makes_is_returned() {
    for (a, b) in [(0, 0), (1, 32), (33, 5), (64, 0), (31, 97)] {
        let data = call("wrap", "uint256,bytes,bytes", &tuple(&[one(4), bytes(1, a), bytes(2, b)]));
        let made = behind(&[one(4), behind(&[bytes(1, a), one(b as u64)]), array(&[bytes(2, b), bytes(1, a)])]);
        let result = send(&mut world(ACCEPTS), &data);
        assert!(result.is_success(), "{a} {b}: {result:?}");
        assert_eq!(result.output().unwrap().to_vec(), flat(&tuple(&[made, one(1)])), "{a} {b}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/zones check"]
fn bytes_lie_behind_the_list_of_a_loop() {
    for (count, len) in [(0, 0), (0, 40), (1, 0), (3, 32), (8, 33)] {
        let mut xs = numbers(count, 6);
        assert!(sends(&format!("{count} {len}"), screen(&xs, len)).is_empty());
        // The list ends at a zero, wherever that is.
        for at in 0..xs.len() {
            let was = std::mem::replace(&mut xs[at], n(0));
            sends(&format!("{count} {len}, zero at {at}"), screen(&xs, len));
            xs[at] = was;
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/zones check"]
fn batches_whose_lists_have_lengths_of_their_own() {
    for sizes in [&[][..], &[(0, 0)], &[(1, 1)], &[(2, 0), (0, 3)], &[(4, 4), (0, 0), (1, 5), (3, 2)]] {
        let all: Vec<_> = sizes.iter().enumerate().map(|(i, &(ids, amounts))| batch(ids, amounts, 1000 * (i as u64 + 1))).collect();
        assert!(sends(&format!("{sizes:?}"), batches(&all)).is_empty());
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/zones check"]
fn a_value_that_is_none_of_its_type_is_not_sent() {
    // The words of the calldata, and which of them is another then.
    let change = |data: &[u8], at: usize, value: U256| {
        let mut data = data.to_vec();
        data[4 + 32 * at..36 + 32 * at].copy_from_slice(&value.to_be_bytes::<32>());
        data
    };
    let (zone, _) = authorize(order(2, 1, 5, 1));
    // The head of the struct starts at word 2 and the offer ten words later,
    // the length first. Then the two items, and the length of the next list.
    let (head, offer) = (2, 12);
    let asked = offer + 1 + 2 * 4;
    for (what, at, value) in [
        ("the fulfiller", head + 1, n(1) << 160), ("a kind", offer + 5, n(256)), ("a token", offer + 2, U256::MAX),
        ("a recipient", asked + 1 + 4, n(1) << 160), ("the length of the offer", offer, n(1) << 64),
        ("where the offer lies", head + 3, n(1) << 40), ("where the bytes lie", head + 5, U256::MAX),
    ] {
        stops(what, &change(&zone, at, value));
    }
    let (transfers, _) = execute(structs(6, 2, 300));
    // The list starts at word 2.
    for (what, at, value) in [("a kind", 3 + 6, n(256)), ("a source", 3 + 2, n(1) << 200), ("the length", 2, n(3))] {
        stops(what, &change(&transfers, at, value));
    }
    let (filed, _) = file(parcel(3), bytes(1, 1));
    // The parcel starts at word 4: maker, note, the four words of the fee, open.
    let at = 4;
    for (what, at, value) in [
        ("the flag", at + 6, n(2)), ("the tick", at + 7 + 1, n(1) << 23), ("the length of its bytes", at + 7 + 2, n(1) << 20),
    ] {
        stops(what, &change(&filed, at, value));
    }
    for data in [&zone, &transfers, &filed] {
        stops("a word less", &data[..data.len() - 32]);
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/zones check"]
fn random_orders_and_batches_are_sent_as_they_are_encoded() {
    // A generator of its own, so that a failure comes again.
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = |below: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state % below
    };
    for i in 0..200 {
        sends(&format!("order {i}"), authorize(order(next(6), next(6), next(130) as usize, next(6))));
        let all: Vec<_> = (0..next(5)).map(|_| batch(next(5), next(5), next(1 << 30))).collect();
        sends(&format!("batches {i}"), batches(&all));
    }
}
