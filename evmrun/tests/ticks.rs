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
