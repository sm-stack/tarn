//! The runtime of tests/places against the calldata that Solidity writes for
//! structs with lists in them, and calldata that it does not. Run by
//! `make -C tests/places check`.
use evmrun::{keccak, load_code, World};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const ITEM: &str = "(uint8,address,uint256,uint256,uint256)";
const NONE: Result<Vec<U256>, Vec<u8>> = Err(vec![]);

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn who() -> U256 {
    U256::from_be_slice(SENDER.as_slice())
}

fn components() -> String {
    format!("(address,address,{ITEM}[],uint256[],{ITEM},bool,int24,bytes32)")
}

/// A value as the ABI has it: words of its own, or what stands behind an
/// offset.
#[derive(Clone)]
enum Value {
    Words(Vec<U256>),
    Behind(Vec<U256>),
}
use Value::{Behind, Words};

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

fn array(parts: &[Value]) -> Value {
    Behind([vec![n(parts.len() as u64)], tuple(parts)].concat())
}

/// `len` bytes, the first of them `first`.
fn bytes(first: u8, len: usize) -> Value {
    let mut all = vec![0u8; len.div_ceil(32) * 32];
    all[..len].fill(0x5a);
    all[0] = first;
    Behind([vec![n(len as u64)], all.chunks(32).map(U256::from_be_slice).collect()].concat())
}

fn item(kind: u64, amount: u64) -> Value {
    Words(vec![n(kind), n(0x70c0 + kind), n(900 + kind), n(amount), n(amount + 1)])
}

/// The tick is -5.
fn order(offerer: U256, zone: U256, amounts: &[u64], salt: u64) -> Vec<Value> {
    let items: Vec<_> = amounts.iter().enumerate().map(|(i, &x)| item(i as u64, x)).collect();
    vec![
        Words(vec![offerer]), Words(vec![zone]), array(&items), array(&[Words(vec![n(70)]), Words(vec![n(71)])]),
        item(9, 40), Words(vec![n(1)]), Words(vec![U256::ZERO - n(5)]), Words(vec![n(salt)]),
    ]
}

fn behind(parts: &[Value]) -> Value {
    Behind(tuple(parts))
}

fn call(name: &str, types: &str, words: &[U256]) -> Vec<u8> {
    let words = words.iter().flat_map(|w| w.to_be_bytes::<32>());
    keccak(format!("{name}({types})").as_bytes())[..4].iter().copied().chain(words).collect()
}

fn world() -> World {
    World::new(&load_code("../tests/places/formal/Witness.hex"))
}

/// The words that a call returns, or the bytes that it reverts with.
fn send(world: &mut World, data: &[u8]) -> Result<Vec<U256>, Vec<u8>> {
    match world.transact(SENDER, U256::ZERO, data).0 {
        ExecutionResult::Success { output, .. } => Ok(output.data().chunks(32).map(U256::from_be_slice).collect()),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{reason:?}"),
    }
}

fn cancel(words: &[U256]) -> Vec<u8> {
    call("cancel", &format!("{}[]", components()), words)
}

fn offered(words: &[U256]) -> Vec<u8> {
    call("offered", &format!("{}[]", components()), words)
}

fn terms(words: &[U256]) -> Vec<u8> {
    call("terms", &format!("{},uint256", components()), words)
}

/// `itemAt` of an order with three items, for the indices `1 <= i < 9`.
fn item_at(words: &[U256]) -> Vec<u8> {
    call("itemAt", &format!("(uint256,uint256),({},bytes),uint256", components()), words)
}

fn item_words(i: u64) -> Vec<U256> {
    let parameters = behind(&order(n(1), n(2), &[10, 20, 30], 4));
    tuple(&[Words(vec![n(1), n(9)]), behind(&[parameters, bytes(1, 65)]), Words(vec![n(i)])])
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/places check"]
fn a_call_as_solidity_encodes_it_is_read() {
    for count in 0..4u64 {
        let mut world = world();
        let orders: Vec<_> = (0..count).map(|i| {
            let (offerer, zone) = if i % 2 == 0 { (who(), n(7)) } else { (n(8), who()) };
            behind(&order(offerer, zone, &(0..i).map(|j| 10 * i + j).collect::<Vec<_>>(), 100 + i))
        }).collect();
        let words = tuple(&[array(&orders)]);
        // Each item ends with one more than the amount that it starts with.
        let sum = (0..count).flat_map(|i| (0..i).map(move |j| 10 * i + j + 1)).sum();

        assert_eq!(send(&mut world, &offered(&words)), Ok(vec![n(sum)]));
        assert_eq!(send(&mut world, &cancel(&words)), Ok(vec![n(1)]));

        for i in 0..5 {
            let offerer = if i % 2 == 0 { who() } else { n(8) };
            let held = send(&mut world, &call("isCancelled", "address,bytes32", &[offerer, n(100 + i)]));
            assert_eq!(held, Ok(vec![n((i < count) as u64)]), "order {i} of {count}");
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/places check"]
fn each_order_keeps_the_hash_of_its_signature() {
    let mut world = world();
    let lengths = [65usize, 1, 64, 32];
    let orders: Vec<_> = lengths.iter().enumerate().map(|(i, &len)| {
        behind(&[behind(&order(n(1), n(2), &[3; 2], i as u64)), bytes(i as u8 + 1, len)])
    }).collect();

    let done = send(&mut world, &call("validate", &format!("({},bytes)[]", components()), &tuple(&[array(&orders)])));

    assert_eq!(done, Ok(vec![n(1)]));
    for (i, &len) in lengths.iter().enumerate() {
        let mut signature = vec![0x5a; len];
        signature[0] = i as u8 + 1;
        let hash = U256::from_be_bytes(keccak(&signature));
        assert_eq!(send(&mut world, &call("signatureOf", "bytes32", &[n(i as u64)])), Ok(vec![hash]));
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/places check"]
fn members_of_each_kind_are_read_and_an_index_past_the_end_is_not() {
    let mut world = world();
    let part = tuple(&[behind(&order(n(1), n(2), &[], 4)), Words(vec![n(1)])]);
    let past = tuple(&[behind(&order(n(1), n(2), &[], 4)), Words(vec![n(2)])]);

    assert_eq!(send(&mut world, &terms(&part)), Ok(vec![n(0x70c9), n(909), n(1), U256::ZERO - n(5), n(71)]));
    assert_eq!(send(&mut world, &terms(&past)), NONE);
    for i in 1..3 {
        assert_eq!(send(&mut world, &item_at(&item_words(i))), Ok(vec![n(i), n(0x70c0 + i), n(10 * (i + 1))]));
    }
    // The range of the first argument starts at one, and there are three items.
    for i in [0, 3, 9] {
        assert_eq!(send(&mut world, &item_at(&item_words(i))), NONE);
    }
    // The error of the method, for an order of nobody here.
    let words = tuple(&[array(&[behind(&order(n(1), n(2), &[5], 4))])]);
    assert_eq!(send(&mut world, &cancel(&words)), Err(call("NotYours", "address", &[n(1)])));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/places check"]
fn an_offset_or_a_length_that_leads_out_of_the_calldata_is_refused() {
    let good = item_words(2);
    // The head of itemAt has four words. The order has its offset in the third
    // and two words of head, the first the offset of the components.
    let (outer, inner) = (4, 4 + 2);
    let list = inner + (good[inner + 2] / n(32)).to::<usize>();
    assert_eq!((good[2], good[outer], good[list]), (n(128), n(64), n(3)));
    let mut world = world();
    let size = n(32 * good.len() as u64);
    for at in [2, outer, inner + 2] {
        for value in [good[at] + n(1), good[at] - n(1), size, size + n(32), n(0), n(32) << 64, good[at] | (n(1) << 255), U256::MAX - n(31), U256::MAX] {
            let mut words = good.clone();
            words[at] = value;
            assert_eq!(send(&mut world, &item_at(&words)), NONE, "word {at} is {value}");
        }
    }
    for value in [n(good.len() as u64), n(1) << 64, n(1) << 251, n(1) << 255, U256::MAX] {
        let mut words = good.clone();
        words[list] = value;
        assert_eq!(send(&mut world, &item_at(&words)), NONE, "the length is {value}");
    }
    assert!(send(&mut world, &item_at(&good)).is_ok());
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/places check"]
fn a_place_is_whole() {
    // Without its last word the order has no whole head, or its last item none.
    let mut world = world();
    let last = tuple(&[behind(&order(n(1), n(2), &[], 4)), Words(vec![n(0)])]);
    let head = 2 + 12;
    assert!(send(&mut world, &terms(&last)).is_ok());
    assert_eq!(send(&mut world, &terms(&last[..head - 1])), NONE);
    let mut one = vec![item(0, 5), item(1, 6)];
    let list = |items: &[Value]| {
        let mut parts = order(n(1), n(2), &[], 4);
        let Behind(words) = array(items) else { unreachable!() };
        parts[2] = Behind(vec![]);
        parts[3] = Behind(words);
        // Both lists are the last words of the call.
        tuple(&[array(&[behind(&parts)])])
    };
    let words = list(&one);
    assert_eq!(send(&mut world, &offered(&words)), Ok(vec![n(6 + 7)]));
    assert_eq!(send(&mut world, &offered(&words[..words.len() - 1])), NONE);
    one.pop();
    assert_eq!(send(&mut world, &offered(&list(&one))), Ok(vec![n(6)]));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/places check"]
fn a_word_is_tested_when_it_is_read() {
    let mut world = world();
    let words = tuple(&[behind(&order(n(1), n(2), &[], 4)), Words(vec![n(0)])]);
    let expected = send(&mut world, &terms(&words)).unwrap();
    // The members that `terms` reads: the token of the fee, the flag and the
    // tick. Then one that it does not read, the zone.
    let head = 2;
    for (at, value, refused) in [
        (head + 5, n(1) << 160, true), (head + 9, n(2), true), (head + 10, n(1) << 23, true),
        (head + 10, U256::MAX << 24, true), (head + 1, U256::MAX, false), (head + 4, n(256), false),
    ] {
        let mut words = words.clone();
        words[at] = value;
        let result = send(&mut world, &terms(&words));
        if refused {
            assert_eq!(result, NONE, "word {at} is {value}");
        } else {
            assert_eq!(result.as_ref(), Ok(&expected), "word {at} is {value}");
        }
    }
    let mut kinds = item_words(1);
    let first = 6 + 12 + 1;
    assert_eq!(kinds[first + 5], n(1));
    kinds[first + 5] = n(256);
    assert_eq!(send(&mut world, &item_at(&kinds)), NONE);
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/places check"]
fn random_orders_have_the_sum_of_their_items() {
    // A generator of its own, so that a failure comes again.
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = |below: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state % below
    };
    let mut world = world();
    for _ in 0..500 {
        let orders: Vec<Vec<u64>> = (0..next(5)).map(|_| (0..next(6)).map(|_| next(1 << 40)).collect()).collect();
        let sum: u64 = orders.iter().flatten().map(|x| x + 1).sum();
        let parts: Vec<_> = orders.iter().map(|o| behind(&order(n(1), n(2), o, 3))).collect();
        let mut words = tuple(&[array(&parts)]);
        assert_eq!(send(&mut world, &offered(&words)), Ok(vec![n(sum)]));
        // One word is another: the call ends, with words or with no data.
        let at = next(words.len() as u64) as usize;
        words[at] = n(next(1 << 12)) << (next(3) * 100) as usize;
        if let Err(data) = send(&mut world, &offered(&words)) {
            // A sum past 2^256 has the panic of Solidity.
            assert!(data.is_empty() || data[..4] == keccak(b"Panic(uint256)")[..4]);
        }
    }
}
