//! The runtime of tests/ticks: where the loop over ticks leaves, what it
//! carries out of it, and the bytes of the callback. That the same contract in
//! Solidity does the same is tested in tests/foundry. Run by
//! `make -C tests/ticks check`.
use evmrun::{keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, TxKind, I256, U256};

const USER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const PAYER: Address = address!("00000000000000000000000000000000000000aa");
const SWAP: &str = "swap(bool,int256)";
const UP: U256 = U256::ZERO;
const DOWN: U256 = U256::ONE;

type Answer = Result<Vec<U256>, Vec<u8>>;

fn n(x: u64) -> U256 {
    U256::from(x)
}

/// The word of a number with a sign.
fn i(x: i64) -> U256 {
    I256::try_from(x).unwrap().into_raw()
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    let words = args.iter().flat_map(|w| w.to_be_bytes::<32>());
    keccak(signature.as_bytes())[..4].iter().copied().chain(words).collect()
}

fn entry(key: U256, slot: u64) -> U256 {
    U256::from_be_bytes(keccak(&[key.to_be_bytes::<32>(), n(slot).to_be_bytes::<32>()].concat()))
}

fn send(world: &mut World, signature: &str, args: &[U256]) -> Answer {
    match world.transact(USER, U256::ZERO, &encode(signature, args)).0 {
        ExecutionResult::Success { output, .. } => Ok(output.data().chunks(32).map(U256::from_be_slice).collect()),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{signature} {args:?}: {reason:?}"),
    }
}

/// The tick and the liquidity.
fn state(world: &World) -> [U256; 2] {
    let words = world.storage(TARGET);
    let word = |slot| words.get(&n(slot)).copied().unwrap_or_default();
    [word(0) >> 160 & n(0xffffff), word(1)]
}

/// The price is at `tick`, with `amount` from -120 to 120 and 7000 from -600
/// to -60.
fn pool(tick: i64) -> World {
    let mut world = World::new(&load_code("../tests/ticks/formal/Witness.hex"));
    let calls: [(&str, &[U256]); 3] = [
        ("initialize(int24)", &[i(tick)]),
        ("mint(int24,int24,int128)", &[i(-120), i(120), n(1000)]),
        ("mint(int24,int24,int128)", &[i(-600), i(-60), n(7000)]),
    ];
    for (signature, args) in calls {
        assert_eq!(send(&mut world, signature, args), Ok(vec![]), "{signature}");
    }
    world
}

/// The first tick costs 1000. At -60 the liquidity is less by the 7000 that
/// end there, going up, and more by them going down.
#[test]
#[ignore = "requires the generated witness, run make -C tests/ticks check"]
fn a_swap_leaves_where_the_rest_does_not_pay() {
    for (amount, given, tick, liquidity) in
        [(1, 0, 0, 1000), (999, 0, 0, 1000), (1000, 1000, -60, 8000), (8999, 1000, -60, 8000), (9000, 9000, -120, 7000)]
    {
        let mut world = pool(0);

        let answer = send(&mut world, SWAP, &[DOWN, n(amount)]);

        assert_eq!(answer, Ok(vec![n(given), i(-(given as i64))]), "{amount}");
        assert_eq!(state(&world), [i(tick) & n(0xffffff), n(liquidity)], "{amount}");
        assert_eq!(world.storage(TARGET).get(&entry(U256::from_be_slice(USER.as_slice()), 3)).copied().unwrap_or_default(), n(given));
    }
}

/// Sixteen turns and no more, where the rest would pay for others.
#[test]
#[ignore = "requires the generated witness, run make -C tests/ticks check"]
fn a_swap_ends_after_sixteen_ticks() {
    let mut world = pool(0);

    let up = send(&mut world, SWAP, &[UP, U256::MAX >> 1]);
    let after = state(&world);
    let down = send(&mut world, SWAP, &[DOWN, U256::MAX >> 1]);

    // Two ticks at 1000 and then none that has any liquidity.
    assert_eq!((up, after), (Ok(vec![i(-2000), n(2000)]), [n(960), n(0)]));
    // Back at 0, the tick at 120 having added 1000 for the two below it.
    assert_eq!((down, state(&world)), (Ok(vec![n(2000), i(-2000)]), [n(0), n(1000)]));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/ticks check"]
fn a_swap_refuses() {
    let mut world = pool(0);
    for amount in [n(0), i(-1), U256::from(1) << 255] {
        assert_eq!(send(&mut world, SWAP, &[DOWN, amount]), Err(encode("AmountSpecified(int256)", &[amount])));
    }
    assert_eq!(send(&mut world, SWAP, &[n(2), n(1)]), Err(vec![]));

    let word = world.storage(TARGET)[&n(0)];
    world.set_storage(TARGET, n(0), word & ((U256::from(1) << 200) - n(1)));

    assert_eq!(send(&mut world, SWAP, &[DOWN, n(1)]), Err(encode("Locked()", &[])));
}

/// A contract that sends the pool what it is sent, and keeps the hash of what
/// the pool sends it.
fn payer() -> Vec<u8> {
    let target = TARGET.as_slice();
    [&[0x33, 0x73], target, &[0x14, 0x60, 72, 0x57, 0x36, 0x5f, 0x5f, 0x37, 0x5f, 0x5f, 0x36, 0x5f, 0x5f, 0x73], target,
        &[0x5a, 0xf1, 0x3d, 0x5f, 0x5f, 0x3e, 0x60, 68, 0x57, 0x3d, 0x5f, 0xfd, 0x5b, 0x3d, 0x5f, 0xf3],
        &[0x5b, 0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, 0x20, 0x5f, 0x55, 0x00]].concat()
}

/// The hash is that of the call which Solidity encodes.
#[test]
#[ignore = "requires the generated witness, run make -C tests/ticks check"]
fn the_callback_has_its_amounts_and_data() {
    let mut world = pool(0);
    let sender = U256::from_be_slice(PAYER.as_slice());
    world.set_storage(TARGET, entry(sender, 3), n(50));
    world.deploy(PAYER, &payer());
    let data = b"thirty-three bytes of a callback.";
    let bytes = |head: &[U256]| {
        let mut all = head.iter().flat_map(|w| w.to_be_bytes::<32>()).collect::<Vec<_>>();
        all.extend(data);
        all.resize(32 * head.len() + data.len().next_multiple_of(32), 0);
        all
    };
    let call = [encode("settle(int256,bytes)", &[]), bytes(&[n(20), n(64), n(data.len() as u64)])].concat();
    let expected = [encode("uniswapV3SwapCallback(int256,int256,bytes)", &[]), bytes(&[n(20), i(-20), n(96), n(data.len() as u64)])];

    let (result, _) = world.transact_to(TxKind::Call(PAYER), USER, U256::ZERO, &call);

    assert!(result.is_success(), "{result:?}");
    assert_eq!(world.storage(TARGET)[&entry(sender, 3)], n(30));
    assert_eq!(world.storage(PAYER)[&n(0)], U256::from_be_bytes(keccak(&expected.concat())));
}

/// The address and the flag that a loop carries.
#[test]
#[ignore = "requires the generated witness, run make -C tests/ticks check"]
fn the_richest_is_found() {
    let mut world = pool(0);
    for (who, owed) in [(1, -5), (2, 7), (3, 9), (4, 9)] {
        world.set_storage(TARGET, entry(n(who), 3), i(owed));
    }
    for (who, best) in [(vec![], [0, 0]), (vec![1], [0, 0]), (vec![1, 2, 1], [2, 1]), (vec![2, 3, 4], [3, 1]), (vec![4, 3], [4, 1])] {
        let args: Vec<U256> = [32, who.len() as u64].into_iter().chain(who.clone()).map(n).collect();

        assert_eq!(send(&mut world, "richest(address[])", &args), Ok(best.map(n).to_vec()), "{who:?}");
    }
    let dirty = [n(32), n(1), U256::from(1) << 160 | n(2)];
    assert_eq!(send(&mut world, "richest(address[])", &dirty), Err(vec![]));
}

/// What tests/ticks/carried returns, what it leaves for `key` and the turns
/// that it runs.
fn cross(words: &[(U256, U256)], [turns, amount, limit, fee, key]: [U256; 5]) -> ([U256; 8], U256, u64) {
    let get = |k: U256| words.iter().find(|w| w.0 == k).map_or(U256::ZERO, |w| w.1);
    let (price, tick) = (get(key), get(fee));
    let mut carried = [amount, U256::ZERO, price, tick, get(price), U256::ZERO, get(tick), limit];
    let stays = [amount, limit, fee, key];
    let mut ran = 0;
    while ran < turns.to::<u64>() && carried[0] != carried[1] {
        ran += 1;
        let step = get(carried[0]);
        for j in 0..8 {
            carried[j] = carried[j].wrapping_add(carried[(j + 1) % 8] & (step | stays[j % 4]));
        }
    }
    (carried, carried[1], ran)
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/ticks check"]
fn eight_words_are_carried() {
    let code = load_code("../tests/ticks/carried/formal/Witness.hex");
    let big = U256::MAX - n(41);
    let words = [(n(3), n(5)), (n(4), n(6)), (n(5), big), (n(6), n(0xf0f0)), (n(9), n(77)), (big, n(12))];
    let mut left = [0, 0, 0];
    for turns in [0, 1, 2, 7, 40] {
        for [amount, limit, fee, key] in [[9, 100, 4, 3], [0, 1, 4, 3], [1, 0, 0, 0], [0xffff, 0x1234, 3, 4], [5, 0xff, 4, 3]].map(|a| a.map(n)).into_iter().chain([[big, big, n(4), n(3)]]) {
            let args = [n(turns), amount, limit, fee, key];
            let mut world = World::new(&code);
            for (k, v) in words {
                world.set_storage(TARGET, entry(k, 0), v);
            }

            let answer = send(&mut world, "cross(uint256,uint256,uint256,uint256,uint256)", &args);

            let (carried, paid, ran) = cross(&words, args);
            assert_eq!(answer, Ok(carried.to_vec()), "{args:?}");
            assert_eq!(world.storage(TARGET).get(&entry(key, 0)).copied().unwrap_or_default(), paid, "{args:?}");
            left[if ran == turns { 0 } else if ran == 0 { 1 } else { 2 }] += 1;
        }
    }
    // By the count, by the break before any turn, and by the break after one.
    assert!(left.iter().all(|&calls| calls > 0), "{left:?}");
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/ticks check"]
fn a_packed_hash_stands_beside_the_loop() {
    let mut world = World::new(&load_code("../tests/ticks/carried/formal/Witness.hex"));
    let tick = i(-60);
    let packed = [&PAYER[..], &tick.to_be_bytes::<32>()[29..]].concat();
    world.set_storage(TARGET, entry(U256::from_be_bytes(keccak(&packed)), 0), n(7));

    let owner = PAYER.into_word().into();
    let answers = [tick, i(60)].map(|t| send(&mut world, "keyed(address,uint256)", &[owner, t]));

    assert_eq!(answers, [Ok(vec![n(7)]), Ok(vec![n(0)])]);
}

/// What tests/ticks/zeros returns and the turns that it runs.
fn sums(words: &[(U256, U256)], [turns, limit, fee, key]: [U256; 4]) -> ([U256; 10], u64) {
    let get = |k: U256| words.iter().find(|w| w.0 == k).map_or(U256::ZERO, |w| w.1);
    let mut carried = [U256::ZERO; 10];
    let stays = [limit, fee, key];
    let mut ran = 0;
    while ran < turns.to::<u64>() && get(carried[0]) != limit {
        ran += 1;
        let step = get(carried[0]);
        for j in 0..10 {
            carried[j] = carried[j].wrapping_add(carried[(j + 1) % 10] ^ (step & stays[j % 3]));
        }
    }
    (carried, ran)
}

/// Each of the ten words that start alike comes back in its own place.
#[test]
#[ignore = "requires the generated witness, run make -C tests/ticks check"]
fn ten_words_that_start_as_zero_are_carried() {
    let code = load_code("../tests/ticks/zeros/formal/Witness.hex");
    let words = [(n(0), U256::MAX - n(3)), (n(3), n(5)), (n(9), n(77))];
    let mut left = [0, 0, 0];
    for turns in [0, 1, 2, 7, 40] {
        for stays in [[100, 0xffff, 3], [1, 2, 4], [0, 0xf0f0, 9]].map(|a| a.map(n)).into_iter().chain([[U256::MAX - n(3), n(4), n(3)]]) {
            let args = [n(turns), stays[0], stays[1], stays[2]];
            let mut world = World::new(&code);
            for (k, v) in words {
                world.set_storage(TARGET, entry(k, 0), v);
            }

            let answer = send(&mut world, "sums(uint256,uint256,uint256,uint256)", &args);

            let (carried, ran) = sums(&words, args);
            assert_eq!(answer, Ok(carried.to_vec()), "{args:?}");
            assert_eq!(world.storage(TARGET).get(&entry(stays[2], 0)).copied().unwrap_or_default(), carried[1], "{args:?}");
            left[if ran == turns { 0 } else if ran == 0 { 1 } else { 2 }] += 1;
        }
    }
    // By the count, by the break before any turn, and by the break after one.
    assert!(left.iter().all(|&calls| calls > 0), "{left:?}");
}
