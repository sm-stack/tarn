//! The runtime of tests/flags beside the same methods in Rust: tests of two
//! flags, of one that an `if` picks and of one that is decided, and a loop with
//! the first two in a turn. Run by `make -C tests/flags check`.
use evmrun::{keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, I256, U256};

const USER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const WORDS: [u64; 10] = [0, 3, 5, 6, 7, 8, 9, 10, 49, 100];

type Answer = Result<Vec<U256>, Vec<u8>>;

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn i(x: i64) -> U256 {
    I256::try_from(x).unwrap().into_raw()
}

fn b(x: bool) -> U256 {
    n(x.into())
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    let words = args.iter().flat_map(|w| w.to_be_bytes::<32>());
    keccak(signature.as_bytes())[..4].iter().copied().chain(words).collect()
}

fn world() -> World {
    World::new(&load_code("../tests/flags/formal/Witness.hex"))
}

fn send(world: &mut World, signature: &str, args: &[U256]) -> Answer {
    match world.transact(USER, U256::ZERO, &encode(signature, args)).0 {
        ExecutionResult::Success { output, .. } => Ok(output.data().chunks(32).map(U256::from_be_slice).collect()),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{signature} {args:?}: {reason:?}"),
    }
}

fn slot(world: &World, at: u64) -> U256 {
    world.storage(TARGET).get(&n(at)).copied().unwrap_or_default()
}

/// The sum of `2^k` for each test `k` that holds.
fn bits(tests: &[bool]) -> U256 {
    n(tests.iter().rev().fold(0, |sum, &t| 2 * sum + u64::from(t)))
}

/// Every pair of flags with every pair of `WORDS`.
fn calls() -> impl Iterator<Item = (bool, bool, u64, u64)> {
    let flags = [(false, false), (false, true), (true, false), (true, true)];
    flags.into_iter().flat_map(|(p, q)| WORDS.into_iter().flat_map(move |x| WORDS.map(|y| (p, q, x, y))))
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/flags check"]
fn two_flags_are_compared() {
    let mut world = world();
    for (p, q, x, y) in calls() {
        let answer = send(&mut world, "same(bool,bool,uint256,uint256)", &[b(p), b(q), n(x), n(y)]);

        let tests = [p == q, p == (x < y), p != (q && x != 0), p != q && x != y, p || !q];
        assert_eq!(answer, Ok(vec![b(p == q), bits(&tests)]), "{p} {q} {x} {y}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/flags check"]
fn a_flag_in_storage_is_compared_and_written() {
    // The tick below the flag stays.
    let tick = n(0xabcdef);
    for was in [false, true] {
        for p in [false, true] {
            for x in WORDS {
                let mut world = world();
                world.set_storage(TARGET, n(1), b(was) << 24 | tick);

                let answer = send(&mut world, "agree(bool,uint256)", &[b(p), n(x)]);

                let (expected, flag) = if was != p {
                    (Err(encode("Apart(bool,bool)", &[b(was), b(p)])), was)
                } else if p != (x > 9) {
                    (Err(vec![]), was)
                } else {
                    (Ok(vec![]), p != (x == 10))
                };
                assert_eq!(answer, expected, "{was} {p} {x}");
                assert_eq!(slot(&world, 1), b(flag) << 24 | tick, "{was} {p} {x}");
            }
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/flags check"]
fn an_if_picks_one_of_two_flags() {
    let (mut world, mut returned) = (world(), 0);
    for (z, p, x, y) in calls() {
        let answer = send(&mut world, "either(bool,bool,uint256,uint256)", &[b(z), b(p), n(x), n(y)]);

        let up = if p { x < 100 } else { y < 100 };
        let tests = [
            up && x != 7,
            !up || z,
            if z || p { if z { p } else { up } } else { true },
            (if z { x < 50 } else { p == up }) && y != 8,
            (if p { z } else { up }) == z,
        ];
        let holds = if z { x < y } else { y < x };
        returned += u32::from(holds);
        assert_eq!(answer, if holds { Ok(vec![bits(&tests)]) } else { Err(vec![]) }, "{z} {p} {x} {y}");
    }
    assert_eq!(returned, 180);
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/flags check"]
fn a_decided_flag_takes_one_side() {
    let mut world = world();
    for (x, d, down, up) in [(0, 1, 0, 0), (7, 2, 3, 4), (8, 2, 4, 4), (1, 9, 0, 1)] {
        assert_eq!(send(&mut world, "shares(uint256,uint256)", &[n(x), n(d)]), Ok(vec![n(down), n(up)]), "{x} {d}");
    }
    assert_eq!(send(&mut world, "shares(uint256,uint256)", &[n(7), n(0)]), Err(vec![]));
    for x in WORDS {
        let expected = if x > 5 { Err(encode("PriceLimit(uint256)", &[n(x)])) } else { Ok(vec![n(x)]) };
        assert_eq!(send(&mut world, "small(uint256)", &[n(x)]), expected, "{x}");
    }
}

/// The price, the tick and the liquidity.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Pool {
    price: i64,
    tick: i64,
    liquidity: i64,
}

/// What a tick adds to the liquidity.
fn net(tick: i64) -> i64 {
    [40, -7, 0, 300][tick.rem_euclid(4) as usize]
}

/// `swap` of Main.lean, or the bytes that it reverts with.
fn swap(pool: &mut Pool, down: bool, exact: bool, amount: i64, limit: i64) -> Result<[i64; 3], Vec<u8>> {
    if !(if down { limit < pool.price } else { limit > pool.price }) {
        return Err(encode("PriceLimit(uint256)", &[i(limit)]));
    }
    let (mut left, mut out) = (amount, 0);
    for _ in 0..8 {
        if left == 0 || pool.price == limit {
            break;
        }
        let next = if down { pool.price - 10 } else { pool.price + 10 };
        if next < 0 {
            return Err(encode("Panic(uint256)", &[n(0x11)]));
        }
        let past = if down { next < limit } else { next > limit };
        let target = if past { limit } else { next };
        let room = (pool.price - target).abs();
        let whole = left >= room;
        let used = left.min(room);
        out += if down == exact { used } else { pool.liquidity };
        left -= used;
        pool.price += if down { -used } else { used };
        if whole && !past {
            let net = net(pool.tick);
            if (if exact { net > 0 } else { down }) && pool.liquidity != 0 {
                if net < 0 {
                    return Err(vec![]);
                }
                pool.liquidity += net;
            }
            pool.tick += if down { -1 } else { 1 };
        }
    }
    Ok([left, out, pool.price])
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/flags check"]
fn a_turn_has_one_if_after_another() {
    let mut seen = [0; 6];
    for (down, exact) in [(false, false), (false, true), (true, false), (true, true)] {
        for price in [5, 40, 200] {
            for tick in [-2, 0, 1] {
                for liquidity in [0, 1000] {
                    for amount in [0, 1, 10, 35, 1000] {
                        for limit in [0, 33, 40, 70, 1000] {
                            let mut world = world();
                            world.set_storage(TARGET, n(0), n(price as u64));
                            world.set_storage(TARGET, n(1), i(tick) & n(0xffffff));
                            world.set_storage(TARGET, n(2), n(liquidity as u64));
                            for t in -12..12 {
                                let key = keccak(&[i(t).to_be_bytes::<32>(), n(3).to_be_bytes::<32>()].concat());
                                world.set_storage(TARGET, U256::from_be_bytes(key), i(net(t)));
                            }
                            let before = Pool { price, tick, liquidity };
                            let args = [b(down), b(exact), n(amount as u64), n(limit as u64)];

                            let answer = send(&mut world, "swap(bool,bool,uint256,uint256)", &args);

                            let mut after = before;
                            let expected = swap(&mut after, down, exact, amount, limit);
                            let at = format!("{before:?} {down} {exact} {amount} {limit}");
                            assert_eq!(answer, expected.clone().map(|xs| xs.map(i).to_vec()), "{at}");
                            let after = if expected.is_ok() { after } else { before };
                            let words = [i(after.price), i(after.tick) & n(0xffffff), i(after.liquidity)];
                            assert_eq!([0, 1, 2].map(|s| slot(&world, s)), words, "{at}");
                            // Left at the limit, for want of more, or after eight turns, and refused
                            // with no data, by the limit, or below a price of zero.
                            seen[match expected {
                                Ok([_, _, end]) if end == limit => 0,
                                Ok([0, ..]) => 1,
                                Ok(_) => 2,
                                Err(data) if data.is_empty() => 3,
                                Err(data) if data == encode("PriceLimit(uint256)", &[n(limit as u64)]) => 4,
                                Err(_) => 5,
                            }] += 1;
                        }
                    }
                }
            }
        }
    }
    assert!(seen.iter().all(|&calls| calls > 0), "{seen:?}");
}
