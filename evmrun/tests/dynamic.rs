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

/// What the ABI lays out for a method: a word of the head, or a tail with its
/// length and its bytes, filled up to whole words with `fill`.
enum Arg<'a> {
    Word(U256),
    Bytes(&'a [u8], u8),
    Words(&'a [U256]),
}

fn abi(args: &[Arg]) -> Vec<u8> {
    let (mut head, mut tails) = (Vec::new(), Vec::new());
    for arg in args {
        let place = n((32 * args.len() + tails.len()) as u64);
        let word = match arg {
            Arg::Word(w) => *w,
            Arg::Bytes(bytes, fill) => {
                tails.extend(U256::from(bytes.len()).to_be_bytes::<32>());
                tails.extend(*bytes);
                tails.resize(tails.len().next_multiple_of(32), *fill);
                place
            }
            Arg::Words(words) => {
                tails.extend(U256::from(words.len()).to_be_bytes::<32>());
                words.iter().for_each(|w| tails.extend(w.to_be_bytes::<32>()));
                place
            }
        };
        head.extend(word.to_be_bytes::<32>());
    }
    [head, tails].concat()
}

fn method(signature: &str, args: &[Arg]) -> Vec<u8> {
    [&keccak(signature.as_bytes())[..4], &abi(args)].concat()
}

/// Bytes none of which is zero, so that a wrong place or a zero too many shows.
fn text(len: usize) -> Vec<u8> {
    (0..len).map(|i| (i % 251) as u8 + 1).collect()
}

/// Around every multiple of a word.
const LENGTHS: [usize; 11] = [0, 1, 31, 32, 33, 63, 64, 65, 100, 320, 1024];

fn logs(world: &mut World, data: &[u8]) -> Vec<(Vec<U256>, Vec<u8>)> {
    let ExecutionResult::Success { logs, .. } = world.transact(SENDER, U256::ZERO, data).0 else { panic!("reverts") };
    logs.iter().map(|log| (log.data.topics().iter().map(|t| U256::from_be_bytes(t.0)).collect(), log.data.data.to_vec())).collect()
}

fn topic(event: &str) -> U256 {
    U256::from_be_bytes(keccak(event.as_bytes()))
}

fn panic(code: u64) -> Vec<u8> {
    [&[0x4e, 0x48, 0x7b, 0x71][..], &n(code).to_be_bytes::<32>()].concat()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/dynamic check"]
fn the_words_of_all_slots_are_returned() {
    for count in [0, 1, 2, 3, 10, 100] {
        // Arrange
        let slots: Vec<U256> = (0..count).map(|i| if i % 3 == 0 { U256::MAX - n(i) } else { n(i) }).collect();
        let words: Vec<U256> = (0..count).map(|i| if i % 5 == 4 { U256::ZERO } else { U256::MAX - n(7 * i) }).collect();
        let mut world = world(&slots.iter().copied().zip(words.iter().copied()).collect::<Vec<_>>());

        // Act and Assert
        let data = method("extSloads(bytes32[])", &[Arg::Words(&slots)]);
        assert_eq!(send(&mut world, &data), Ok(abi(&[Arg::Words(&words)])), "{count} slots");
        assert_eq!(send(&mut world, &data[..data.len() - usize::from(count > 0)]).is_ok(), count == 0);
    }
    let mut world = world(&[]);
    for length in [U256::from(1u128 << 64), U256::from((1u128 << 64) - 1), U256::MAX] {
        assert_eq!(send(&mut world, &encode("extSloads(bytes32[])", &[], n(32), length, &[])), Err(vec![]));
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/dynamic check"]
fn the_balance_of_each_account_is_returned() {
    // Arrange: every third account has nothing, and one is named twice.
    let mut world = world(&[]);
    let who: Vec<u64> = (100..110).chain([101]).collect();
    let wei = |a: u64| if a % 3 == 0 { U256::ZERO } else { n(a) << 80 };
    for &a in &who[..10] { world.fund(Address::from_word(n(a).into()), wei(a)); }

    // Act and Assert
    for count in [0, 1, 11] {
        let named: Vec<U256> = who[..count].iter().map(|&a| n(a)).collect();
        let held: Vec<U256> = who[..count].iter().map(|&a| wei(a)).collect();
        assert_eq!(send(&mut world, &method("balances(address[])", &[Arg::Words(&named)])), Ok(abi(&[Arg::Words(&held)])));
    }
    assert_eq!(send(&mut world, &method("balances(address[])", &[Arg::Words(&[U256::MAX])])), Err(vec![]));
}

/// Where the owner after this one is.
fn link(owner: u64) -> U256 {
    U256::from_be_bytes(keccak(&abi(&[Arg::Word(n(owner)), Arg::Word(U256::ZERO)])))
}

/// A Safe with these owners in this order, whose list says that it has `count`.
fn safe(owners: &[u64], count: u64) -> World {
    let list = [&[1], owners, &[1]].concat();
    let links: Vec<_> = list.windows(2).map(|two| (link(two[0]), n(two[1]))).chain([(n(1), n(count))]).collect();
    world(&links)
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/dynamic check"]
fn the_owners_come_in_the_order_of_their_list() {
    for owners in [&[][..], &[70], &[70, 80, 90], &[9, 8, 7, 6, 5, 4, 3, 2, 10, 11]] {
        let count = owners.len() as u64;
        let list = |more: usize| abi(&[Arg::Words(&owners.iter().map(|&o| n(o)).chain(vec![U256::ZERO; more]).collect::<Vec<_>>())]);
        let data = method("getOwners()", &[]);
        assert_eq!(send(&mut safe(owners, count), &data), Ok(list(0)));
        // A list with fewer owners than it says ends in zeros.
        assert_eq!(send(&mut safe(owners, count + 2), &data), Ok(list(2)));
        // One with more runs past the end of the array.
        if count > 0 { assert_eq!(send(&mut safe(owners, count - 1), &data), Err(panic(0x32))); }
    }
    // A list that never comes back to its start, and one that has none.
    let mut round = safe(&[70, 80], 5);
    round.set_storage(TARGET, link(80), n(70));
    assert_eq!(send(&mut round, &method("getOwners()", &[])), Err(panic(0x32)));
    assert_eq!(send(&mut world(&[(n(1), n(3))]), &method("getOwners()", &[])), Err(panic(0x32)));
    // Solidity panics with 0x41 here.
    assert_eq!(send(&mut world(&[(n(1), n(1) << 64)]), &method("getOwners()", &[])), Err(vec![]));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/dynamic check"]
fn bytes_are_hashed_logged_and_returned_as_they_are() {
    let mut world = world(&[]);
    for a in LENGTHS {
        let bytes = text(a);
        // What fills the last word of the calldata is not part of the bytes.
        let data = Arg::Bytes(&bytes, 0xee);
        assert_eq!(send(&mut world, &method("digest(bytes)", &[data])), Ok(keccak(&bytes).to_vec()), "{a}");
        let log = (vec![topic("Note(bytes)")], abi(&[Arg::Bytes(&bytes, 0)]));
        assert_eq!(logs(&mut world, &method("note(bytes)", &[Arg::Bytes(&bytes, 0xee)])), [log], "{a}");
        for b in LENGTHS {
            let other: Vec<u8> = text(b).iter().map(|x| !x).collect();
            let data = method("twice(bytes,bytes)", &[Arg::Bytes(&bytes, 0xee), Arg::Bytes(&other, 0xdd)]);
            assert_eq!(send(&mut world, &data), Ok(abi(&[Arg::Bytes(&bytes, 0), Arg::Bytes(&other, 0)])), "{a} and {b}");
        }
    }
    let who = [n(5), n(6), U256::MAX >> 96];
    let log = (vec![topic("Announced(address[])")], abi(&[Arg::Words(&who)]));
    assert_eq!(logs(&mut world, &method("announce(address[])", &[Arg::Words(&who)])), [log]);
    // A word that is no address.
    assert_eq!(send(&mut world, &method("announce(address[])", &[Arg::Words(&[n(5), n(1) << 160])])), Err(vec![]));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/dynamic check"]
fn a_part_ends_where_the_bytes_do() {
    let mut world = world(&[]);
    for len in LENGTHS {
        let bytes = text(len);
        let ends = [0, 1, 5, 31, 32, 33, len.saturating_sub(32), len.saturating_sub(31), len.saturating_sub(1), len, len + 1];
        for i in ends {
            let args = |signature: &str, more: &[U256]| {
                let words = more.iter().map(|w| Arg::Word(*w));
                method(signature, &[Arg::Bytes(&bytes, 0xee)].into_iter().chain(words).collect::<Vec<_>>())
            };
            for count in ends {
                let here = bytes.get(i..i + count);
                let more = [n(i as u64), n(count as u64)];
                assert_eq!(send(&mut world, &args("digestPart(bytes,uint256,uint256)", &more)), here.map(|b| keccak(b).to_vec()).ok_or(vec![]), "{len} {i} {count}");
                assert_eq!(send(&mut world, &args("part(bytes,uint256,uint256)", &more)), here.map(|b| abi(&[Arg::Bytes(b, 0)])).ok_or(vec![]), "{len} {i} {count}");
            }
            assert_eq!(send(&mut world, &args("wordOf(bytes,uint256)", &[n(i as u64)])), bytes.get(i..i + 32).map(<[u8]>::to_vec).ok_or(vec![]), "{len} {i}");
            // A sum that wraps around is no way in.
            for far in [U256::MAX, U256::MAX - n(31), U256::MAX - n(i as u64)] {
                assert_eq!(send(&mut world, &args("part(bytes,uint256,uint256)", &[n(i as u64), far])), Err(vec![]));
                assert_eq!(send(&mut world, &args("digestPart(bytes,uint256,uint256)", &[far, n(32)])), Err(vec![]));
                assert_eq!(send(&mut world, &args("wordOf(bytes,uint256)", &[far])), Err(vec![]));
            }
        }
    }
}

const GUARD: Address = address!("00000000000000000000000000000000000000aa");
/// Reverts with its calldata: CALLDATASIZE, PUSH0, PUSH0, CALLDATACOPY,
/// CALLDATASIZE, PUSH0, REVERT.
const ECHO: &str = "365f5f37365ffd";

#[test]
#[ignore = "requires the generated witness, run make -C tests/dynamic check"]
fn a_guard_gets_what_the_abi_says() {
    let mut world = world(&[]);
    world.deploy(GUARD, &evmrun::from_hex(ECHO));
    let word = |a: Address| U256::from_be_slice(a.as_slice());
    for a in LENGTHS {
        for b in LENGTHS {
            let (x, y) = (text(a), text(b));
            let data = method("ask(address,bytes,bytes)", &[Arg::Word(word(GUARD)), Arg::Bytes(&x, 0xee), Arg::Bytes(&y, 0xdd)]);
            let sent = method("check(address,bytes,bytes)", &[Arg::Word(word(TARGET)), Arg::Bytes(&x, 0), Arg::Bytes(&y, 0)]);
            assert_eq!(send(&mut world, &data), Err(sent), "{a} and {b}");
        }
    }
    world.deploy(GUARD, &[0]);
    assert_eq!(send(&mut world, &method("ask(address,bytes,bytes)", &[Arg::Word(word(GUARD)), Arg::Bytes(b"x", 0), Arg::Bytes(b"", 0)])), Ok(vec![]));
    // An account without code is no guard.
    assert_eq!(send(&mut world, &method("ask(address,bytes,bytes)", &[Arg::Word(word(SENDER)), Arg::Bytes(b"x", 0), Arg::Bytes(b"", 0)])), Err(vec![]));
}

/// Calls of each method that do not revert, by name.
fn calls() -> Vec<(String, Vec<u8>, World)> {
    let mut all = Vec::new();
    let none = || world(&[]);
    for count in [0u64, 1, 10, 100] {
        let slots: Vec<U256> = (1..=count).map(n).collect();
        let full = world(&slots.iter().map(|&s| (s, s)).collect::<Vec<_>>());
        all.push((format!("extSloads, {count} slots"), method("extSloads(bytes32[])", &[Arg::Words(&slots)]), full));
    }
    for count in [0, 1, 3, 10] {
        let owners: Vec<u64> = (70..70 + count).collect();
        all.push((format!("getOwners, {count} owners"), method("getOwners()", &[]), safe(&owners, count)));
    }
    all.push(("getOwners, 3 of 5 owners".into(), method("getOwners()", &[]), safe(&[70, 80, 90], 5)));
    for count in [0, 1, 10] {
        let who: Vec<U256> = (1..=count).map(n).collect();
        all.push((format!("announce, {count} addresses"), method("announce(address[])", &[Arg::Words(&who)]), none()));
        all.push((format!("balances, {count} addresses"), method("balances(address[])", &[Arg::Words(&who)]), none()));
    }
    for (a, b) in [(0, 0), (1, 1), (32, 32), (320, 320), (1024, 1024)] {
        let (x, y) = (text(a), text(b));
        let both = || [Arg::Bytes(&x, 0), Arg::Bytes(&y, 0)];
        let mut guarded = none();
        guarded.deploy(GUARD, &[0]);
        let guard = Arg::Word(U256::from_be_slice(GUARD.as_slice()));
        all.push((format!("ask, {a} and {b} bytes"), method("ask(address,bytes,bytes)", &[guard].into_iter().chain(both()).collect::<Vec<_>>()), guarded));
        all.push((format!("twice, {a} and {b} bytes"), method("twice(bytes,bytes)", &both()), none()));
    }
    for a in [0, 1, 32, 100, 1024] {
        let x = text(a);
        let (i, count) = (n(a as u64 / 4), n(a as u64 / 2));
        all.push((format!("digest, {a} bytes"), method("digest(bytes)", &[Arg::Bytes(&x, 0)]), none()));
        all.push((format!("note, {a} bytes"), method("note(bytes)", &[Arg::Bytes(&x, 0)]), none()));
        all.push((format!("part, half of {a} bytes"), method("part(bytes,uint256,uint256)", &[Arg::Bytes(&x, 0), Arg::Word(i), Arg::Word(count)]), none()));
        all.push((format!("digestPart, half of {a} bytes"), method("digestPart(bytes,uint256,uint256)", &[Arg::Bytes(&x, 0), Arg::Word(i), Arg::Word(count)]), none()));
    }
    all.push(("wordOf, 100 bytes".into(), method("wordOf(bytes,uint256)", &[Arg::Bytes(&text(100), 0), Arg::Word(n(60))]), none()));
    all
}

/// Prints the gas of both beside each other. The project is built for 2,000
/// calls, and so is the one that ours is held to. A turn that writes a list is
/// not simplified: that of `announce` tests its index twice and masks a word
/// that it has checked, for 10 gas more than solc's.
#[test]
#[ignore = "requires the generated witness and forge, run make -C tests/dynamic check"]
fn solidity_does_the_same_and_mostly_for_more_gas() {
    let solc: Vec<_> = ["2000", "999999"].map(|runs| load_code(&format!("../tests/dynamic/baseline/out-r{runs}/Dynamic.sol/Dynamic.json"))).into();
    println!("| Call | Tarn | solc, 2,000 runs | solc, 999,999 runs |\n| --- | ---: | ---: | ---: |");
    let mut dearer = Vec::new();
    for (name, data, mut world) in calls() {
        let ours = world.call(&data);
        assert!(ours.error.is_none(), "{name}");
        let emitted = logs(&mut world, &data);
        let theirs: Vec<u64> = solc.iter().map(|code| {
            world.deploy(TARGET, code);
            let out = world.call(&data);
            assert_eq!((&out.output, &out.error), (&ours.output, &ours.error), "{name}");
            assert_eq!(logs(&mut world, &data), emitted, "{name}");
            out.gas
        }).collect();
        println!("| {name} | {} | {} | {} |", ours.gas, theirs[0], theirs[1]);
        if theirs[0] <= ours.gas { dearer.push(name); }
    }
    assert_eq!(dearer, ["announce, 10 addresses"]);
}
