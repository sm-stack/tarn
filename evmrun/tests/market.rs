//! The runtime of tests/market: a struct in the calldata, in a hash, in an
//! event and in an error, byte for byte as Solidity has it, what the decoder
//! refuses of it, and the slots of the structs that lie in storage. Run by
//! `make -C tests/market check`.
use evmrun::{from_hex, keccak, load_code, World, PROXY, TARGET};
use revm::bytecode::opcode;
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, TxKind, U256};

const USER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const CREATE: &str = "createMarket((address,address,address,address,uint256))";
const SUPPLY: &str = "supply((address,address,address,address,uint256),uint256,address,bytes)";

type Answer = Result<(Vec<u8>, Vec<revm::primitives::Log>), Vec<u8>>;

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    let words = args.iter().flat_map(|w| w.to_be_bytes::<32>());
    keccak(signature.as_bytes())[..4].iter().copied().chain(words).collect()
}

/// `args`, then `data` as Solidity encodes a last argument of type `bytes`.
fn with_bytes(signature: &str, args: &[U256], data: &[u8]) -> Vec<u8> {
    let head = [args, &[n(32 * (args.len() as u64 + 1)), n(data.len() as u64)]].concat();
    let mut all = [encode(signature, &head), data.to_vec()].concat();
    all.resize(4 + 32 * head.len() + data.len().next_multiple_of(32), 0);
    all
}

/// A contract that sends the market what it is sent. What the market sends
/// it goes to 0 of its memory, before it runs `then`.
fn supplier(then: &[u8]) -> Vec<u8> {
    let target = TARGET.as_slice();
    [&[0x33, 0x73], target, &[0x14, 0x60, 72, 0x57, 0x36, 0x5f, 0x5f, 0x37, 0x5f, 0x5f, 0x36, 0x5f, 0x5f, 0x73], target,
        &[0x5a, 0xf1, 0x3d, 0x5f, 0x5f, 0x3e, 0x60, 68, 0x57, 0x3d, 0x5f, 0xfd, 0x5b, 0x3d, 0x5f, 0xf3],
        &[0x5b, 0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f], then].concat()
}

/// Four addresses and a word, all different.
fn params() -> [U256; 5] {
    let account = |i: u64| U256::from_be_bytes(keccak(&i.to_be_bytes())) >> 96;
    [account(1), account(2), account(3), account(4), n(860_000_000_000_000_000)]
}

fn id(params: &[U256]) -> U256 {
    let words: Vec<u8> = params.iter().flat_map(|w| w.to_be_bytes::<32>()).collect();
    U256::from_be_bytes(keccak(&words))
}

/// The slot of `m[key]` where the mapping `m` lies at `slot`.
fn entry(key: U256, slot: U256) -> U256 {
    U256::from_be_bytes(keccak(&[key.to_be_bytes::<32>(), slot.to_be_bytes::<32>()].concat()))
}

/// Two members of 16 bytes in one slot, the first of them low.
fn packed(low: u128, high: u128) -> U256 {
    U256::from(low) | U256::from(high) << 128
}

fn bytes(words: &[U256]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_be_bytes::<32>()).collect()
}

fn words(bytes: &[u8]) -> Vec<U256> {
    bytes.chunks(32).map(U256::from_be_slice).collect()
}

fn market() -> World {
    World::new(&load_code("../tests/market/formal/Witness.hex"))
}

fn send(world: &mut World, data: &[u8]) -> Answer {
    send_to(world, TARGET, data)
}

fn send_to(world: &mut World, to: Address, data: &[u8]) -> Answer {
    match world.transact_to(TxKind::Call(to), USER, U256::ZERO, data).0 {
        ExecutionResult::Success { output, logs, .. } => Ok((output.data().to_vec(), logs)),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{reason:?}"),
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/market check"]
fn a_struct_is_hashed_logged_and_reverted_with_as_in_solidity() {
    let mut world = market();
    let params = params();
    let id = id(&params);
    let supply = [&params[..], &[n(70), n(9)]].concat();

    // No market yet, so the error names its id.
    assert_eq!(send(&mut world, &with_bytes(SUPPLY, &supply, &[])), Err(encode("NotCreated(bytes32)", &[id])));

    let (output, logs) = send(&mut world, &encode(CREATE, &params)).unwrap();
    assert!(output.is_empty());
    assert_eq!(logs.len(), 1);
    let topics: Vec<[u8; 32]> = logs[0].topics().iter().map(|t| t.0).collect();
    assert_eq!(topics, [keccak(b"CreateMarket(bytes32,(address,address,address,address,uint256))"), id.to_be_bytes()]);
    assert_eq!(logs[0].data.data[..], encode("", &params)[4..]);

    let again = Err(encode("AlreadyCreated((address,address,address,address,uint256))", &params));
    assert_eq!(send(&mut world, &encode(CREATE, &params)), again);
    for _ in 0..2 {
        // A million shares for each asset, as long as nothing accrues.
        let (output, logs) = send(&mut world, &with_bytes(SUPPLY, &supply, &[])).unwrap();
        assert_eq!(words(&output), [n(70_000_000)]);
        let topics: Vec<U256> = logs[0].topics().iter().map(|t| U256::from_be_bytes(t.0)).collect();
        let named = U256::from_be_bytes(keccak(b"Supply(bytes32,address,address,uint256,uint256)"));
        assert_eq!(topics, [named, id, U256::from_be_slice(USER.as_slice()), n(9)]);
        assert_eq!(words(&logs[0].data.data), [n(70), n(70_000_000)]);
    }
    let held = send(&mut world, &encode("position(bytes32,address)", &[id, n(9)])).unwrap().0;
    assert_eq!(words(&held), [n(140_000_000), n(0), n(0)]);
    let latest = send(&mut world, &encode("latest()", &[])).unwrap().0;
    assert_eq!(U256::from_be_slice(&latest), id);
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/market check"]
fn structs_in_storage_lie_as_solidity_packs_them() {
    // Arrange: every member of both structs has a value of its own.
    let mut world = market();
    let params = params();
    let id = id(&params);
    let (market, position) = (entry(id, n(3)), entry(n(9), entry(id, n(2))));
    let before = [
        (market, packed(500, 600)),
        (market + n(1), packed(7, 8)),
        (market + n(2), packed(9, 10)),
        (position, n(11)),
        (position + n(1), packed(12, 13)),
    ];
    before.iter().for_each(|&(slot, value)| world.set_storage(TARGET, slot, value));

    // Act and Assert: the getters read each member where Solidity has it.
    let all = send(&mut world, &encode("market(bytes32)", &[id])).unwrap().0;
    assert_eq!(words(&all), [500, 600, 7, 8, 9, 10].map(n));
    let held = send(&mut world, &encode("position(bytes32,address)", &[id, n(9)])).unwrap().0;
    assert_eq!(words(&held), [11, 12, 13].map(n));

    // Act: 70 * (600 + 10^6) / (500 + 1) shares, then 5 of collateral.
    let supply = [&params[..], &[n(70), n(9)]].concat();
    let shares = 70 * 1_000_600 / 501;
    let output = send(&mut world, &with_bytes(SUPPLY, &supply, &[])).unwrap().0;
    let collateral = "supplyCollateral((address,address,address,address,uint256),uint256,address)";
    send(&mut world, &encode(collateral, &[&params[..], &[n(5), n(9)]].concat())).unwrap();

    // Assert: what lies beside a member that is written stays.
    assert_eq!(words(&output), [n(shares)]);
    let after = [
        (market, packed(570, 600 + shares as u128)),
        before[1],
        before[2],
        (position, n(11 + shares)),
        (position + n(1), packed(12, 18)),
    ];
    assert_eq!(world.storage(TARGET), after.into_iter().collect());
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/market check"]
fn fields_of_one_struct_share_a_hash_and_a_slot_its_reads_and_writes() {
    let mut world = market();
    let supply = with_bytes(SUPPLY, &[&params()[..], &[n(70), n(9)]].concat(), &[]);
    send(&mut world, &encode(CREATE, &params())).unwrap();

    let (result, profile) = world.transact(USER, U256::ZERO, &supply);

    assert!(result.is_success());
    let count = |op: u8| profile.steps.iter().filter(|step| step.1 == op).count();
    // The id, the market, and the two keys of the position.
    assert_eq!(count(opcode::KECCAK256), 4);
    // The totals, `lastUpdate` and the shares. The first and the last change.
    assert_eq!((count(opcode::SLOAD), count(opcode::SSTORE)), (3, 2));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/market check"]
fn a_stub_sends_a_struct_and_checks_the_answer() {
    // Arrange: the oracle and the rate model are the third and fourth address.
    let params = params();
    let at = |word: U256| Address::from_word(word.into());
    let (oracle, irm) = (at(params[2]), at(params[3]));
    let price = encode("collateralPrice((address,address,address,address,uint256))", &params);
    let rate = encode("borrowRate((address,address,address,address,uint256))", &params);
    let mut world = market();
    world.set_storage(TARGET, entry(id(&params), n(3)) + n(1), packed(321, 0));
    // Return, or revert with, all of the calldata after `skip` bytes.
    let echo = |skip: u8, end: u8| vec![0x60, skip, 0x36, 0x03, 0x60, skip, 0x5f, 0x37, 0x60, skip, 0x36, 0x03, 0x5f, end];
    // One byte short of a word, a word, and what a static frame may not do.
    let (short, seven, writes) = (from_hex("601f5ff3"), from_hex("60075f5260205ff3"), from_hex("5f5f5560205ff3"));

    // Act and Assert: the answer's first word is what counts.
    world.deploy(oracle, &seven);
    assert_eq!(send(&mut world, &price).unwrap().0, bytes(&[n(7)]));
    for code in [vec![], short.clone(), writes] {
        world.deploy(oracle, &code);
        let halts = world.transact(USER, U256::ZERO, &price).0;
        assert!(matches!(&halts, ExecutionResult::Revert { output, .. } if output.is_empty()), "{halts:?}");
    }
    world.deploy(oracle, &echo(0, 0xfd));
    assert_eq!(send(&mut world, &price), Err(encode("price()", &[])));

    // The five members and then the word: skip up to each in turn.
    let sent = encode("borrowRate((address,address,address,address,uint256),uint256)", &[&params[..], &[n(321)]].concat());
    for word in 0..6 {
        let skip = 4 + 32 * word;
        world.deploy(irm, &echo(skip as u8, 0xf3));
        let first = U256::from_be_slice(&sent[skip..][..32]);
        assert_eq!(send(&mut world, &rate).unwrap().0, bytes(&[n(1), first]), "word {word}");
    }
    world.deploy(irm, &echo(0, 0xfd));
    assert_eq!(send(&mut world, &rate).unwrap().0, bytes(&[n(0), n(0)]));
    // As with `try` in Solidity, an answer that does not decode is no failure.
    world.deploy(irm, &short);
    assert_eq!(send(&mut world, &rate), Err(vec![]));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/market check"]
fn a_member_that_is_no_address_reverts_without_data() {
    let mut world = market();
    let clean = [&params()[..], &[n(70), n(9)]].concat();
    send(&mut world, &encode(CREATE, &clean[..5])).unwrap();

    // The four addresses of the struct and the one after it.
    let encoded = |args: &[U256]| match args.len() {
        5 => encode(CREATE, args),
        _ => with_bytes(SUPPLY, args, &[]),
    };
    for count in [5, 7] {
        for at in [0, 1, 2, 3, 6].into_iter().filter(|at| *at < count) {
            for bit in [160, 161, 255] {
                let mut dirty = clean[..count].to_vec();
                dirty[at] |= U256::from(1) << bit;
                assert_eq!(send(&mut world, &encoded(&dirty)), Err(vec![]), "word {at} of {count}, bit {bit}");
            }
        }
    }
    // The head may not end inside the struct, nor the call before the length.
    let whole = encoded(&clean);
    for size in [4, 4 + 5 * 32, 4 + 8 * 32 - 1, whole.len() - 1] {
        assert_eq!(send(&mut world, &whole[..size]), Err(vec![]), "{size} bytes");
    }
    assert!(send(&mut world, &whole).is_ok());
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/market check"]
fn a_supplier_that_sends_bytes_is_called_back_with_them() {
    // Arrange: a supplier that logs what the market sends it, and one that
    // reverts with it.
    let params = params();
    let supply = [&params[..], &[n(70), n(9)]].concat();
    let made = |then: &[u8]| {
        let mut world = market();
        world.deploy(PROXY, &supplier(then));
        send(&mut world, &encode(CREATE, &params)).unwrap();
        world
    };
    let (mut takes, mut fails) = (made(&[0xa0, 0x00]), made(&[0xfd]));

    for len in [0, 1, 32, 45] {
        let data = vec![0xab; len];
        let mut call = with_bytes(SUPPLY, &supply, &data);
        call[4 + 9 * 32 + len..].fill(0xff);
        let back = with_bytes("onMorphoSupply(uint256,bytes)", &[n(70)], &data);

        // Act
        let (output, logs) = send_to(&mut takes, PROXY, &call).unwrap();
        let failed = send_to(&mut fails, PROXY, &call);

        // Assert: without bytes there is no callback.
        assert_eq!(words(&output), [n(70_000_000)]);
        let sent: Vec<_> = logs.iter().filter(|log| log.address == PROXY).map(|log| log.data.data.to_vec()).collect();
        assert_eq!(sent, if len == 0 { vec![] } else { vec![back.clone()] }, "{len} bytes");
        assert_eq!(failed.err(), (len > 0).then_some(back), "{len} bytes");
    }
}
