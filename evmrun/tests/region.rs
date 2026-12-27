//! The runtime of tests/region, built for size, beside the build for gas: the
//! same results, storage and logs, in fewer bytes. What every method begins or
//! goes on with is one stretch of code, which each enters with other words
//! below it on the stack. And builds for gas over a limit made up here, where
//! the region is one candidate. Run by `make -C tests/region check`.
mod build;

use evmrun::{keccak, load_code, Profile, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, hardfork::SpecId, Address, U256};
use std::collections::{BTreeMap, HashMap, HashSet};

const USER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const TIMESTAMP: u8 = 0x42;
const JUMP: u8 = 0x56;
/// What a call of the region and the layout for it may cost a way that
/// returns: the most of any below, which the README has one by one.
const MORE_GAS: i64 = 110;
/// The same for tests/region/loop.
const LOOP_MORE_GAS: i64 = 49;

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn codes() -> [Vec<u8>; 2] {
    ["out/Gas.hex", "formal/Witness.hex"].map(|file| load_code(&format!("../tests/region/{file}")))
}

/// The slot of `key` in the mapping at `slot`.
fn at(key: U256, slot: U256) -> U256 {
    U256::from_be_bytes(keccak(&[key.to_be_bytes::<32>(), slot.to_be_bytes::<32>()].concat()))
}

/// Pool 7 with a rate, a total, a cap and what the user holds.
fn world(code: &[u8], fork: SpecId, stamp: U256, total: U256) -> World {
    let mut world = World::new(code).under(fork);
    world.fund(USER, n(1) << 100);
    let user = U256::from_be_slice(USER.as_slice());
    for (slot, value) in [(n(0), n(10).pow(n(15))), (at(n(7), n(1)), stamp), (at(n(7), n(2)), total), (at(n(7), n(3)), n(5)), (at(user, at(n(7), n(5))), n(900))] {
        world.set_storage(TARGET, slot, value);
    }
    world
}

fn send(world: &mut World, name: &str, args: &[U256], value: u64) -> (ExecutionResult, Profile) {
    let words = args.iter().flat_map(|w| w.to_be_bytes::<32>());
    let data: Vec<u8> = keccak(name.as_bytes())[..4].iter().copied().chain(words).collect();
    world.transact(USER, n(value), &data)
}

type Call = (&'static str, Vec<U256>, u64);

fn calls() -> Vec<Call> {
    vec![
        ("sync(uint256)", vec![n(7)], 0),
        ("sync(uint256)", vec![n(8)], 0),
        ("save(uint256,uint256)", vec![n(7), n(50)], 0),
        ("save(uint256,uint256)", vec![n(7), U256::MAX], 0),
        ("take(uint256,uint256)", vec![n(7), n(100)], 0),
        ("take(uint256,uint256)", vec![n(7), n(901)], 0),
        ("setCap(uint256,uint256)", vec![n(7), n(9)], 0),
        ("sync(uint256)", vec![n(7)], 1),
        ("sync(uint256)", vec![], 0),
        ("none()", vec![], 0),
    ]
}

/// The two codes of tests/region, on its calls.
fn compare(codes: [&[u8]; 2]) -> i64 {
    beside(codes, world, &calls()).into_values().max().unwrap()
}

/// Both codes do the same on every call, on both forks. By method, the most
/// that a call which returns pays for `small`.
fn beside(codes: [&[u8]; 2], world: fn(&[u8], SpecId, U256, U256) -> World, calls: &[Call]) -> BTreeMap<&'static str, i64> {
    let mut most = BTreeMap::new();
    for fork in [SpecId::OSAKA, SpecId::AMSTERDAM] {
        // Before now, long before the sum fits, and after now.
        for (stamp, total) in [(n(0), n(1_000_000)), (n(0), U256::MAX), (U256::from(u64::MAX), n(1_000_000))] {
            for (name, args, value) in calls {
                // The second one of the same block finds the time as it is.
                let [plain, small] = codes.map(|code| {
                    let mut world = world(code, fork, stamp, total);
                    let first = send(&mut world, name, args, *value).0;
                    let again = send(&mut world, name, args, *value).0;
                    ([first, again], world.storage(TARGET))
                });

                for (old, new) in plain.0.iter().zip(&small.0) {
                    assert_eq!((new.is_success(), new.output(), new.logs()), (old.is_success(), old.output(), old.logs()), "{name} at {stamp}");
                    if new.is_success() {
                        let more = new.tx_gas_used() as i64 - old.tx_gas_used() as i64;
                        println!("{fork:?} {name} at {stamp}: {} gas, {more} more", new.tx_gas_used());
                        let known = most.entry(*name).or_insert(more);
                        *known = more.max(*known);
                    }
                }
                assert_eq!(small.1, plain.1, "{name} at {stamp}: the storage");
            }
        }
    }
    most
}

#[test]
#[ignore = "requires both builds, run make -C tests/region check"]
fn a_region_does_the_same_in_fewer_bytes() {
    let [plain, small] = codes();
    assert!(small.len() * 10 < plain.len() * 7, "{} B and {} B", small.len(), plain.len());

    assert!(compare([&plain, &small]) <= MORE_GAS);
}

#[test]
#[ignore = "requires both builds, run make -C tests/region check"]
fn a_build_for_gas_takes_the_region_where_nothing_else_fits() {
    let plain = &codes()[0];
    let flags = "--runs 200 --fit 700";
    let alone = build::lean("region", "over", flags);

    let (code, said) = build::region("region", "over", flags);

    let code = code.expect(&said);
    assert!(alone.code.len() > 700 && code.len() <= 700, "{}{said}", alone.said);
    assert!(compare([plain, &code]) <= MORE_GAS);
}

/// A call pays for the region, and here a million of them are expected.
#[test]
#[ignore = "requires both builds, run make -C tests/region check"]
fn a_region_that_costs_more_than_its_bytes_are_worth_is_not_kept() {
    let flags = "--runs 1000000 --fit 1100";
    let alone = build::lean("region", "hot", flags);

    let (code, said) = build::region("region", "hot", flags);

    assert!(alone.said.contains("[fit]") && alone.code.len() <= 1100, "{}", alone.said);
    assert!(code.is_none() && said.contains("[region] not kept"), "{said}");
}

/// The time is read at one place of the code, and one JUMP goes on from there to
/// a place for each method.
#[test]
#[ignore = "requires both builds, run make -C tests/region check"]
fn all_methods_enter_the_one_region() {
    let shared = codes().map(|code| {
        let (mut clocks, mut jumps) = (HashSet::new(), HashMap::<usize, HashSet<usize>>::new());
        for (name, args, value) in calls() {
            let (result, profile) = send(&mut world(&code, SpecId::OSAKA, n(0), n(1_000_000)), name, &args, value);
            if result.is_success() {
                clocks.extend(profile.steps.iter().filter(|step| step.1 == TIMESTAMP).map(|step| step.0));
                for pair in profile.steps.windows(2).filter(|pair| pair[0].1 == JUMP) {
                    jumps.entry(pair[0].0).or_default().insert(pair[1].0);
                }
            }
        }
        (clocks.len(), jumps.values().map(HashSet::len).max())
    });

    assert_eq!(shared, [(4, None), (1, Some(4))]);
}

/// Pool 7 of tests/region/loop, with 7, 8 and 9 to sum.
fn book(code: &[u8], fork: SpecId, stamp: U256, total: U256) -> World {
    let mut world = World::new(code).under(fork);
    world.fund(USER, n(1) << 100);
    for (slot, value) in [(at(n(7), n(0)), stamp), (at(n(7), n(2)), total), (at(n(8), n(2)), n(40)), (at(n(9), n(2)), n(2))] {
        world.set_storage(TARGET, slot, value);
    }
    world
}

/// The code that `make loop` proves, where one method enters the region after
/// its loop, beside the build for gas. A turn costs the same in both.
#[test]
#[ignore = "requires both builds, run make -C tests/region check"]
fn a_method_with_a_loop_enters_the_region_after_it() {
    let small = load_code("../tests/region/loop/out/Witness.hex");
    let plain = build::lean("region/loop", "plain", "--runs 200").code;
    let spread = |ids: &[u64]| [n(7), n(64), n(ids.len() as u64)].into_iter().chain(ids.iter().map(|id| n(*id))).collect::<Vec<_>>();
    let calls = |lists: &[&[u64]]| -> Vec<Call> { lists.iter().map(|ids| ("spread(uint256,uint256[])", spread(ids), 0)).collect() };
    let mut all = calls(&[&[], &[7], &[8, 9], &[7, 7], &[9, 8, 9, 8, 9, 8, 9]]);
    // More elements than there are bytes for, and no list at all.
    all.extend([("spread(uint256,uint256[])", vec![n(7), n(64), n(2), n(8)], 0), ("spread(uint256,uint256[])", vec![n(7)], 0)]);
    all.extend([
        ("sync(uint256)", vec![n(7)], 0),
        ("sync(uint256)", vec![n(7)], 1),
        ("save(uint256,uint256)", vec![n(7), n(50)], 0),
        ("save(uint256,uint256)", vec![n(7), U256::MAX], 0),
        ("take(uint256,uint256)", vec![n(7), n(100)], 0),
        ("take(uint256,uint256)", vec![n(8), n(41)], 0),
        ("none()", vec![], 0),
    ]);

    let pays = beside([&plain, &small], book, &all);
    let turns = [[].as_slice(), &[8, 9]].map(|ids| beside([&plain, &small], book, &calls(&[ids])).into_values().max());

    println!("{} B and {} B: {pays:?}", plain.len(), small.len());
    assert!(small.len() <= 500 && plain.len() > 500);
    assert_eq!(pays.len(), 4);
    assert!(pays.values().all(|more| *more <= LOOP_MORE_GAS), "{pays:?}");
    assert_eq!(turns[0], turns[1], "a turn costs more");
}
