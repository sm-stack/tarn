//! The runtime of tests/weights, whose Tarn.toml has `max_regress` and
//! `[weights]`, beside builds of the same graph without them and over a limit
//! made up here: the same results, storage and logs, and what each method
//! pays. Run by `make -C tests/weights check`.
mod build;

use build::{lean, Built};
use evmrun::{keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const USER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
/// `optimizer_runs` and the limit of EIP-170.
const PLAIN: &str = "--runs 5000 --fit 24576";
const REGRESS: i64 = 40;

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn selector(signature: &str) -> u32 {
    u32::from_be_bytes(keccak(signature.as_bytes())[..4].try_into().expect("four bytes"))
}

/// An index, a time, a rate, all that was given and what the user staked.
fn world(code: &[u8], stamp: u64) -> World {
    let mut world = World::new(code);
    let key = [&[0; 12][..], USER.as_slice(), &n(4).to_be_bytes::<32>()].concat();
    for (slot, value) in [(n(0), n(70)), (n(1), n(stamp)), (n(2), n(3)), (n(3), n(500)), (U256::from_be_bytes(keccak(&key)), n(900))] {
        world.set_storage(TARGET, slot, value);
    }
    world
}

/// Both codes do the same on every call, and none that returns pays more for
/// `other` than it may. What each method paid at most, as
/// [stake, leave, setRate].
fn compare(plain: &[u8], other: &[u8], may: impl Fn(u32) -> i64) -> [i64; 3] {
    ["stake(uint256)", "leave(uint256)", "setRate(uint256)"].map(|name| {
        let id = selector(name);
        let mut most = None;
        for (x, stamp) in [n(0), n(7), n(900), n(901), U256::MAX].into_iter().flat_map(|x| [0, 1, 2].map(|stamp| (x, stamp))) {
            let data = [&id.to_be_bytes()[..], &x.to_be_bytes::<32>()].concat();

            let [old, new] = [plain, other].map(|code| {
                let mut world = world(code, stamp);
                let result: ExecutionResult = world.transact(USER, U256::ZERO, &data).0;
                (result, world.storage(TARGET))
            });

            assert_eq!((new.0.is_success(), new.0.output(), new.0.logs(), &new.1), (old.0.is_success(), old.0.output(), old.0.logs(), &old.1), "{name} {x} at {stamp}");
            if new.0.is_success() {
                let more = new.0.tx_gas_used() as i64 - old.0.tx_gas_used() as i64;
                assert!(more <= may(id), "{name} {x} at {stamp}: {more} gas");
                most = most.max(Some(more));
            }
        }
        most.expect("a call that returns")
    })
}

fn paid(built: &Built) -> impl Fn(u32) -> i64 + '_ {
    |id| built.pays.get(&id).copied().unwrap_or(0)
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/weights check"]
fn the_method_with_the_weight_keeps_its_code() {
    let plain = lean("weights", "plain", PLAIN);
    let even = lean("weights", "even", &format!("{PLAIN} --max-regress {REGRESS}"));
    let proved = load_code("../tests/weights/formal/Witness.hex");
    let stake = selector("stake(uint256)");
    let both = lean("weights", "both", &format!("{PLAIN} --max-regress {REGRESS} --weight 0x{stake:08x}=20"));

    let more = compare(&plain.code, &proved, paid(&both));

    println!("{} B, {} B with max_regress, {} B with the weight too: {more:?} gas more", plain.code.len(), even.code.len(), proved.len());
    // What Tarn.toml says is what was proved, and each key does something.
    assert_eq!(both.code, proved);
    assert!(proved.len() < even.code.len() && even.code.len() < plain.code.len());
    assert!(more[0] <= 0 && more[1] > 0 && more[2] > 0, "{more:?}");
    assert!(both.pays.values().all(|&gas| gas <= REGRESS), "{}", both.said);
    // Without a weight no method pays: sharing is not worth it to an even mix.
    assert!(even.pays.is_empty(), "{}", even.said);
    compare(&plain.code, &even.code, |_| 0);
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/weights check"]
fn a_code_over_the_limit_shares_until_it_fits_or_stays_as_it_is() {
    let plain = lean("weights", "plain-again", PLAIN);
    let fits = lean("weights", "fits", "--runs 5000 --fit 500");
    let never = lean("weights", "never", "--runs 5000 --fit 400");

    let more = compare(&plain.code, &fits.code, paid(&fits));

    println!("{} B under a limit of 500 B: {more:?} gas more", fits.code.len());
    assert!(plain.code.len() > 500 && fits.code.len() <= 500, "{}", fits.said);
    // No layout fits, and what is left is the build for gas.
    assert!(never.said.contains("over the limit of 400 B: this is the build for gas"), "{}", never.said);
    assert_eq!(never.code, plain.code);
}
