//! The runtime of tests/outline, built for size, beside the build for gas:
//! the same results, storage and logs in fewer bytes, and what each way that
//! returns pays for it. The two of tests/outline/meet, tests/outline/depths and
//! tests/outline/turns beside each other as well. Run by `make -C tests/outline check`.
use evmrun::{keccak, load_code, Profile, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, hardfork::SpecId, Address, U256};
use std::collections::HashSet;

const USER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const THEM: Address = address!("00000000000000000000000000000000000000aa");

/// What a call of shared code may cost over the code in place, as in
/// `src/codegen/structured/outline.rs`.
const CALL_GAS: i64 = 33;
/// What the layout may cost a way that returns before anything is shared
/// (`SIZE_GAS`).
const SIZE_GAS: i64 = 35;
/// What a mask costs over its PUSH, as in `src/codegen/ops.rs`.
const MASK_GAS: i64 = 11;

/// A method, its words and the ether sent.
type Call<S = &'static str> = (S, Vec<U256>, u64);

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn codes() -> [Vec<u8>; 2] {
    ["out/Gas.hex", "formal/Witness.hex"].map(|file| load_code(&format!("../tests/outline/{file}")))
}

/// Ether for two, a total, a rate and what the user holds. THEM takes no ether
/// where `refuses` says so.
fn world(code: &[u8], stamp: u64, refuses: bool) -> World {
    let mut world = World::new(code).under(SpecId::OSAKA);
    world.fund(USER, n(1) << 100);
    world.fund(TARGET, n(1) << 90);
    if refuses {
        world.deploy(THEM, &[0x5f, 0x5f, 0xfd]);
    }
    let key = [&[0; 12][..], USER.as_slice(), &n(4).to_be_bytes::<32>()].concat();
    for (slot, value) in [(n(0), n(1_000_000)), (n(1), n(stamp)), (n(2), n(10).pow(n(15))), (U256::from_be_bytes(keccak(&key)), n(900))] {
        world.set_storage(TARGET, slot, value);
    }
    world
}

fn send<S: AsRef<str>>(world: &mut World, (name, args, value): &Call<S>) -> (ExecutionResult, Profile) {
    let words = args.iter().flat_map(|w| w.to_be_bytes::<32>());
    let data: Vec<u8> = keccak(name.as_ref().as_bytes())[..4].iter().copied().chain(words).collect();
    world.transact(USER, n(*value), &data)
}

/// The instructions of shared code and the jumps into it, which the build
/// wrote for the witness.
fn sites() -> HashSet<usize> {
    let text = std::fs::read_to_string("../tests/outline/out/Witness.sites").expect("the sites of a build for size");
    text.lines().map(|line| line.split(' ').next().expect("a place").parse().expect("a number")).collect()
}

/// How often a run enters shared code: a JUMP that is one of the sites, with
/// its target pushed outside of it.
fn entries(profile: &Profile, sites: &HashSet<usize>) -> i64 {
    profile.steps.windows(2).filter(|pair| pair[1].1 == 0x56 && sites.contains(&pair[1].0) && !sites.contains(&pair[0].0)).count() as i64
}

/// How often a run computes a mask: PUSH0, NOT, PUSH1, SHL and NOT in a row.
fn masks(profile: &Profile) -> i64 {
    let made = [(0, 0x5f), (1, 0x19), (2, 0x60), (4, 0x1b), (5, 0x19)];
    profile.steps.windows(5).filter(|run| run.iter().zip(made).all(|(step, (at, op))| step.0 == run[0].0 + at && step.1 == op)).count() as i64
}

/// The masks in a way that returns: the time in `accrue`, and in `split` the
/// address that it takes.
fn masks_in(name: &str) -> i64 {
    if name.starts_with("split") { 2 } else { 1 }
}

/// All but `split` call the body of `accrue`. It has those steps in another
/// order in place, and shares the ends of its reverts.
fn calls_a_body(name: &str) -> bool {
    !name.starts_with("split")
}

fn calls() -> Vec<Call> {
    let to = U256::from_be_slice(THEM.as_slice());
    vec![
        ("sync()", vec![], 0),
        ("setRate(uint256)", vec![n(7)], 0),
        ("save()", vec![], 50),
        ("take(uint256)", vec![n(100)], 0),
        ("take(uint256)", vec![n(901)], 0),
        ("split(address,uint256,uint256)", vec![to, n(30), n(40)], 0),
        ("split(address,uint256,uint256)", vec![to, n(30), U256::MAX], 0),
        ("split(address,uint256,uint256)", vec![n(1) << 200, n(1), n(1)], 0),
        ("sync()", vec![], 1),
        ("none()", vec![], 0),
    ]
}

#[test]
#[ignore = "requires both builds, run make -C tests/outline check"]
fn shared_code_does_the_same_within_the_gas_it_may_cost() {
    let (codes, sites) = (codes(), sites());
    for call in calls() {
        for (stamp, refuses) in [(0, false), (1, true), (u64::MAX, false)] {
            let [(plain, pushed, old), (small, profile, new)] = codes.each_ref().map(|code| {
                let mut world = world(code, stamp, refuses);
                let (result, profile) = send(&mut world, &call);
                (result, profile, world.storage(TARGET))
            });

            assert_eq!((small.output(), small.logs(), new), (plain.output(), plain.logs(), old), "{call:?}");
            assert_eq!(small.is_success(), plain.is_success(), "{call:?}");
            if small.is_success() {
                let more = small.tx_gas_used() as i64 - plain.tx_gas_used() as i64;
                let (entries, masks) = (entries(&profile, &sites), [masks(&pushed), masks(&profile)]);
                println!("{} at {stamp}: {} gas, {more} of it for {entries} calls of shared code and {} masks", call.0, small.tx_gas_used(), masks[1]);
                assert_eq!(masks, [0, masks_in(call.0)], "{call:?}: the masks computed");
                assert_eq!(entries > 0, calls_a_body(call.0), "{call:?}: {entries} calls of shared code");
                assert!(more <= SIZE_GAS + CALL_GAS * entries + MASK_GAS * masks[1], "{call:?}: {more} gas for {entries} and {}", masks[1]);
            }
        }
    }
}

/// The owner, a caller that the owner allowed and one that it did not, under
/// every method of meet: the two ways to each join and the revert after it.
#[test]
#[ignore = "requires both builds, run make -C tests/outline check"]
fn ways_that_meet_in_shared_code_do_the_same() {
    let codes = ["out/Gas.hex", "formal/Witness.hex"].map(|file| load_code(&format!("../tests/outline/meet/{file}")));
    let word = |a: Address| U256::from_be_slice(a.as_slice());
    let slot = |key: U256, base: U256| U256::from_be_bytes(keccak(&[key.to_be_bytes::<32>(), base.to_be_bytes::<32>()].concat()));
    let owner_first = ["keep", "more", "less", "move", "times", "parts"].map(|name| (name, true));
    let owner_last = ["scale", "split", "rest", "gain"].map(|name| (name, false));
    let mut returned = 0;
    for (name, first) in owner_first.into_iter().chain(owner_last) {
        for (owner, allowed) in [(USER, 0), (THEM, 1), (THEM, 0), (THEM, 2)] {
            for x in [n(0), n(7), n(1_000), U256::MAX] {
                let (args, types) = if first { (vec![word(owner), x], "address,uint256") } else { (vec![x, word(owner)], "uint256,address") };
                let call = (format!("{name}({types})"), args, 0);

                let [plain, small] = codes.each_ref().map(|code| {
                    let mut world = world(code, 0, false);
                    world.set_storage(TARGET, slot(word(owner), n(2)), n(900));
                    world.set_storage(TARGET, slot(word(USER), slot(word(owner), n(1))), n(allowed));
                    let (result, _) = send(&mut world, &call);
                    (result.is_success(), result.output().cloned(), world.storage(TARGET))
                });

                assert_eq!(small, plain, "{call:?} with {allowed}");
                assert!(owner == USER || allowed == 1 || !small.0, "{call:?} with {allowed}");
                returned += usize::from(small.0);
            }
        }
    }
    assert!(returned >= 36, "{returned} calls returned");
}

#[test]
#[ignore = "requires both builds, run make -C tests/outline check"]
fn a_build_for_size_is_a_quarter_smaller() {
    let [plain, small] = codes().map(|code| code.len());

    println!("{small} B for {plain} B");
    assert!(4 * small < 3 * plain, "{small} B for {plain} B");
}

/// Every method of depths, whose one body stands for copies that found their
/// words at other depths: each bit alone, none, all and some of them. Beside
/// the build for gas and the one that shares only what is alike.
#[test]
#[ignore = "requires both builds, run make -C tests/outline check"]
fn copies_at_other_depths_do_the_same_from_one_body() {
    // Arrange
    let codes = ["out/Gas.hex", "out/Alike.hex", "formal/Witness.hex"].map(|file| load_code(&format!("../tests/outline/depths/{file}")));
    let held = |id: u64| U256::from_be_bytes(keccak(&[n(id).to_be_bytes::<32>(), n(1).to_be_bytes::<32>()].concat()));
    let bits = (0..17).map(|k| n(1) << k).chain([n(0), n(0xffff), n(0xa5c3), n(0x5a3c)]);
    // The most that a call of each method pays with the one body over the
    // build for gas, and over what is alike alone.
    let mut most = [[i64::MIN; 3]; 2];
    for bits in bits {
        for x in [n(0), n(12_345), n(1) << 128, U256::MAX >> 1, U256::MAX] {
            let calls = [
                ("one(uint256,uint256)", vec![bits, x], 0),
                ("keep(uint256,uint256,uint256)", vec![n(3), bits, x], 0),
                ("move(uint256,uint256,uint256)", vec![n(5), n(3), bits], 0),
            ];
            for (k, call) in calls.iter().enumerate() {
                // Act
                let [plain, alike, one] = codes.each_ref().map(|code| {
                    let mut world = world(code, 0, false);
                    for (slot, value) in [(n(0), n(1) << 40), (held(3), n(77)), (held(5), x)] { world.set_storage(TARGET, slot, value); }
                    let (result, _) = send(&mut world, call);
                    (result.is_success(), result.output().cloned(), world.storage(TARGET), result.tx_gas_used() as i64)
                });

                // Assert
                for (old, most) in [&plain, &alike].into_iter().zip(&mut most) {
                    assert_eq!((one.0, &one.1, &one.2), (old.0, &old.1, &old.2), "{call:?}");
                    if one.0 { most[k] = most[k].max(one.3 - old.3); }
                }
            }
        }
    }
    let [plain, alike, one] = codes.each_ref().map(|code| code.len());
    println!("{one} B for {plain} B and {alike} B, {most:?} gas more at most");
    assert!(!most[0].contains(&i64::MIN), "a method never returned: {most:?}");
    assert!(5 * one < 3 * plain && 3 * one < 2 * alike, "{one} B for {plain} B and {alike} B");
    // No call is dearer than in the build for gas. Each has one copy, for which
    // `unify.rs` lets it pay 60 gas.
    assert!(most[0].iter().all(|&more| more <= 0) && most[1].iter().all(|&more| more <= 60), "{most:?}");
}

/// Every method of turns, whose loops start with a jump into shared code: no
/// turn, some that return, and one that reverts at each place.
#[test]
#[ignore = "requires both builds, run make -C tests/outline check"]
fn loops_that_start_in_shared_code_do_the_same() {
    // Arrange
    let codes = ["out/Gas.hex", "formal/Witness.hex"].map(|file| load_code(&format!("../tests/outline/turns/{file}")));
    let arrays = [vec![], vec![0], vec![0; 2], vec![0; 9], vec![0, 0, 5], vec![7, 0], vec![0, 99, 100], vec![100]];
    let mut returned = 0;
    for name in ["one", "two", "three"] {
        for words in &arrays {
            // The length is right, or says one more word than there is.
            for more in [0, 1] {
                let turns = words.len() as u64;
                let args = [n(32), n(turns + more)].into_iter().chain(words.iter().map(|&w| n(w))).collect();
                let call = (format!("{name}(uint256[])"), args, 0);

                // Act
                let [(plain, old), (small, new)] = codes.each_ref().map(|code| {
                    let (result, profile) = send(&mut world(code, 0, false), &call);
                    (result, profile.steps.iter().map(|step| step.2 as i64).sum::<i64>())
                });

                // Assert
                assert_eq!((small.is_success(), small.output(), small.logs()), (plain.is_success(), plain.output(), plain.logs()), "{call:?}");
                assert_eq!(small.is_success(), more == 0 && words.iter().all(|&w| w == 0), "{call:?}");
                if small.is_success() {
                    assert_eq!(small.logs().len() as u64, turns, "{call:?}");
                    // The test of the loop is in the body, and runs once more
                    // than its turns. That of `three` is in place.
                    let most = if name == "three" { 63 } else { 81 + 30 * turns as i64 };
                    assert!(new - old <= most, "{call:?}: {} gas more", new - old);
                    returned += 1;
                }
            }
        }
    }
    assert_eq!(returned, 12);
}
