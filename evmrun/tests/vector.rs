//! The runtime of tests/vector: elements of fixed arrays in storage, at the
//! slots where solc puts them. Run by `make -C tests/vector check`.
use evmrun::{keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};
use serde_json::Value;
use std::collections::BTreeMap;

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const OBSERVE: &str = "observe(uint32,int56,uint160)";
const FILL: &str = "fill(uint256[])";
const SHIFT: &str = "shift(uint256,uint256,uint256)";
const APPOINT: &str = "appoint(uint256,address)";
const VOTE: &str = "vote(uint256,uint192)";
const RUNS: [&str; 2] = ["2000", "999999"];
/// Where the fields start, from the lock.
const SEEN: u64 = 1;
const WEIGHTS: u64 = 65536;
const GUARDIANS: u64 = 65544;
const CHECKPOINTS: u64 = 65549;
const LAST: u64 = 65557;

/// Whether it returned, the data, and each log as its topics and its data.
type Did = (bool, Vec<u8>, Vec<(Vec<U256>, Vec<u8>)>);
type Slots = BTreeMap<U256, U256>;

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn bytes(words: &[U256]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_be_bytes::<32>()).collect()
}

fn method(signature: &str, words: &[U256]) -> Vec<u8> {
    [&keccak(signature.as_bytes())[..4], &bytes(words)].concat()
}

fn fill(values: &[U256]) -> Vec<u8> {
    method(FILL, &[&[n(32), n(values.len() as u64)], values].concat())
}

fn panic(code: u64) -> Did {
    (false, method("Panic(uint256)", &[n(code)]), vec![])
}

fn returned(words: &[U256]) -> Did {
    (true, bytes(words), vec![])
}

fn ours() -> Vec<u8> {
    load_code("../tests/vector/formal/Witness.hex")
}

fn solc(runs: &str) -> String {
    format!("../tests/vector/baseline/out-r{runs}/Ring.sol/Ring.json")
}

fn send(world: &mut World, data: &[u8]) -> Did {
    match world.transact(SENDER, U256::ZERO, data).0 {
        ExecutionResult::Success { output, logs, .. } => (true, output.data().to_vec(), logs.iter()
            .map(|log| (log.data.topics().iter().map(|t| U256::from_be_bytes(t.0)).collect(), log.data.data.to_vec())).collect()),
        ExecutionResult::Revert { output, .. } => (false, output.to_vec(), vec![]),
        ExecutionResult::Halt { reason, .. } => panic!("{reason:?}"),
    }
}

/// The slots that are not zero.
fn slots(world: &World) -> Slots {
    world.storage(TARGET).into_iter().filter(|(_, w)| !w.is_zero()).collect()
}

fn put(code: &[u8], storage: &Slots) -> World {
    let mut world = World::new(code);
    storage.iter().for_each(|(q, w)| world.set_storage(TARGET, *q, *w));
    world
}

/// A storage whose every slot has a word of its own, in and around each vector.
fn full() -> Slots {
    let near = |x: u64| x.saturating_sub(2)..x + 12;
    [SEEN, WEIGHTS, GUARDIANS, CHECKPOINTS, LAST].into_iter().flat_map(near)
        .map(|q| (n(q), U256::from_be_bytes(keccak(&q.to_be_bytes())))).collect()
}

#[test]
#[ignore = "requires the generated witness and forge, run make -C tests/vector check"]
fn the_lock_has_the_places_of_solc() {
    let read = |path: &str| -> Value { serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap() };
    let (lock, theirs) = (read("../tests/vector/storage.lock.json"), read(&solc(RUNS[0])));
    let number = |x: &Value| x.as_u64().unwrap_or_else(|| x.as_str().unwrap().parse().unwrap());
    let types = &theirs["storageLayout"]["types"];

    let mut fields = vec![];
    for field in theirs["storageLayout"]["storage"].as_array().unwrap() {
        let ty = &types[field["type"].as_str().unwrap()];
        // An element of a fixed array starts a slot, and its type says how many it has.
        let element = ty["base"].as_str().map(|base| number(&types[base]["numberOfBytes"]).div_ceil(32));
        fields.push((number(&field["slot"]), number(&field["offset"]), number(&ty["numberOfBytes"]), element));
    }

    let own: Vec<_> = lock["fields"].as_array().unwrap().iter()
        .map(|f| (number(&f["slot"]), number(&f["offset"]), number(&f["bytes"]), f["stride"].as_u64())).collect();
    assert_eq!(own, fields);
    for f in lock["fields"].as_array().unwrap().iter().filter(|f| f["length"].is_u64()) {
        assert_eq!(number(&f["length"]) * number(&f["stride"]) * 32, number(&f["bytes"]));
        assert!(f["type"].as_str().unwrap().ends_with(&format!("[{}]", f["length"])));
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/vector check"]
fn an_element_is_written_at_its_slot_and_nowhere_else() {
    for i in 0..5 {
        let (mut world, who) = (put(&ours(), &full()), U256::MAX >> 96);
        assert_eq!(send(&mut world, &method(APPOINT, &[n(i), who])), returned(&[]));
        let mut after = full();
        after.insert(n(GUARDIANS + i), who);
        assert_eq!(slots(&world), after, "{i}");
        assert_eq!(send(&mut world, &method("guardians(uint256)", &[n(i)])), returned(&[who]));
    }
    for i in 0..4 {
        let (first, votes) = (n(CHECKPOINTS + 2 * i), (n(1) << 192) - n(1));
        let mut before = full();
        before.insert(first + n(1), n(7));
        let (old, mut world) = (before[&first], put(&ours(), &before));
        assert_eq!(send(&mut world, &method(VOTE, &[n(i), votes])), returned(&[]));
        let mut after = before;
        after.insert(first, old & U256::from(u64::MAX) | votes << 64);
        after.insert(first + n(1), votes + (old >> 64) + n(7));
        assert_eq!(slots(&world), after, "{i}");
        assert_eq!(send(&mut world, &method("checkpoints(uint256)", &[n(i)])),
            returned(&[old & U256::from(u64::MAX), votes, votes + (old >> 64) + n(7)]));
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/vector check"]
fn the_ring_goes_round_and_keeps_its_structs_packed() {
    // index 65533 of 65535 observations: the last one and then the first.
    let start = n(65533) | n(65535) << 16;
    let mut world = put(&ours(), &Slots::from([(U256::ZERO, start)]));
    let tick = U256::MAX - n(4); // -5
    let mut after = Slots::new();
    for (time, at) in [(100, 65534), (101, 0), (102, 1)] {
        let seconds = (n(1) << 160) - n(time);
        let log = (vec![U256::from_be_bytes(keccak(b"Observed(uint16,uint32)")), n(at)], bytes(&[n(time)]));
        assert_eq!(send(&mut world, &method(OBSERVE, &[n(time), tick, seconds])), (true, bytes(&[n(at)]), vec![log]));
        after.insert(n(SEEN + at), n(time) | ((n(1) << 56) - n(5)) << 32 | seconds << 88 | n(1) << 248);
        after.insert(U256::ZERO, n(at) | n(65535) << 16);
        assert_eq!(slots(&world), after);
        assert_eq!(send(&mut world, &method("observations(uint256)", &[n(at)])), returned(&[n(time), tick, seconds, n(1)]));
    }
    // No element yet.
    assert_eq!(send(&mut World::new(&ours()), &method(OBSERVE, &[n(1), n(1), n(1)])), panic(0x12));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/vector check"]
fn an_index_past_the_end_panics_and_writes_nothing() {
    for past in [n(0), n(1), n(1 << 20), (n(1) << 255), U256::MAX - n(65535), U256::MAX] {
        for (signature, len, more) in [("observations(uint256)", 65535, 0), ("weights(uint256)", 8, 0), ("guardians(uint256)", 5, 0),
            ("checkpoints(uint256)", 4, 0), (APPOINT, 5, 1), (VOTE, 4, 1)] {
            let i = past.max(n(len));
            let mut world = put(&ours(), &full());
            assert_eq!(send(&mut world, &method(signature, &[&[i], &vec![n(1); more][..]].concat())), panic(0x32), "{signature} {i}");
            assert_eq!(slots(&world), full());
        }
        let mut world = put(&ours(), &Slots::from([(n(WEIGHTS), n(9))]));
        for call in [[past.max(n(8)), n(0), n(0)], [n(0), past.max(n(8)), n(3)]] {
            assert_eq!(send(&mut world, &method(SHIFT, &call)), panic(0x32));
            assert_eq!(slots(&world), Slots::from([(n(WEIGHTS), n(9))]));
        }
    }
    let mut world = World::new(&ours());
    assert_eq!(send(&mut world, &fill(&[n(1); 9])), panic(0x32));
    assert!(slots(&world).is_empty());
}

/// Calls of each method, by name, each on a storage of its own.
fn calls() -> Vec<(&'static str, Vec<u8>, Slots)> {
    let ring = |index: u64, size: u64| Slots::from([(U256::ZERO, n(index) | n(size) << 16)]);
    // A Bool of a source is 1 or 0, and solc takes any other byte for true.
    let seen = Slots::from([(n(SEEN + 65534), n(1) << 248 | n(9) << 88 | n(8) << 32 | n(7))]);
    let (one, some) = (n(1), Slots::from([(n(WEIGHTS + 2), n(50)), (n(WEIGHTS + 7), n(5))]));
    vec![
        ("observe", method(OBSERVE, &[n(7), n(8), n(9)]), ring(1, 10)),
        ("grow, by 1", method("grow(uint16)", &[n(11)]), ring(1, 10)),
        ("grow, by 5", method("grow(uint16)", &[n(15)]), ring(1, 10)),
        ("grow, by none", method("grow(uint16)", &[n(10)]), ring(1, 10)),
        ("observations", method("observations(uint256)", &[n(65534)]), seen),
        ("observations, past the end", method("observations(uint256)", &[n(65535)]), full()),
        ("weights", method("weights(uint256)", &[n(7)]), full()),
        ("weights, past the end", method("weights(uint256)", &[n(8)]), full()),
        ("shift", method(SHIFT, &[n(2), n(7), n(20)]), some.clone()),
        ("shift, more than there is", method(SHIFT, &[n(2), n(7), n(51)]), some),
        ("fill, 1 word", fill(&[one]), Slots::new()),
        ("fill, 8 words", fill(&[one; 8]), Slots::new()),
        ("guardians", method("guardians(uint256)", &[n(3)]), Slots::from([(n(GUARDIANS + 3), U256::MAX >> 96)])),
        ("appoint", method(APPOINT, &[n(4), n(77)]), Slots::new()),
        ("vote", method(VOTE, &[n(3), n(77)]), Slots::from([(n(CHECKPOINTS + 6), n(5) << 64 | one)])),
        ("checkpoints", method("checkpoints(uint256)", &[n(3)]), full()),
        ("mark", method("mark(uint128)", &[n(3)]), Slots::new()),
    ]
}

/// Prints the gas of both beside each other. What each returns, logs, reverts
/// with and stores has to be the same.
#[test]
#[ignore = "requires the generated witness and forge, run make -C tests/vector check"]
fn solidity_does_the_same_for_more_gas() {
    let codes: Vec<Vec<u8>> = [ours()].into_iter().chain(RUNS.map(|runs| load_code(&solc(runs)))).collect();
    println!("| Call | Tarn | solc, 2,000 runs | solc, 999,999 runs |\n| --- | ---: | ---: | ---: |");
    let mut dearer = vec![];
    for (name, data, storage) in calls() {
        let [own, most, least] = [0, 1, 2].map(|i| {
            let mut world = put(&codes[i], &storage);
            let gas = world.call(&data).gas;
            (gas, send(&mut world, &data), slots(&world))
        });
        assert_eq!((&own.1, &own.2), (&most.1, &most.2), "{name}");
        assert_eq!((&own.1, &own.2), (&least.1, &least.2), "{name}");
        println!("| {name} | {} | {} | {} |", own.0, most.0, least.0);
        if own.0 >= most.0.min(least.0) { dearer.push(name); }
    }
    println!("Bytes: {}, {} and {}", codes[0].len(), codes[1].len(), codes[2].len());
    assert_eq!(dearer, [""; 0]);
}
