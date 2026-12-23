//! The runtime of tests/market: a struct in the calldata, in a hash, in an
//! event and in an error, byte for byte as Solidity has it, and what the
//! decoder refuses of it. Run by `make -C tests/market check`.
use evmrun::{keccak, load_code, World};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const USER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const CREATE: &str = "createMarket((address,address,address,address,uint256))";
const SUPPLY: &str = "supply((address,address,address,address,uint256),uint256,address)";

type Answer = Result<(Vec<u8>, Vec<revm::primitives::Log>), Vec<u8>>;

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    let words = args.iter().flat_map(|w| w.to_be_bytes::<32>());
    keccak(signature.as_bytes())[..4].iter().copied().chain(words).collect()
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

fn market() -> World {
    World::new(&load_code("../tests/market/formal/Witness.hex"))
}

fn send(world: &mut World, data: &[u8]) -> Answer {
    match world.transact(USER, U256::ZERO, data).0 {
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
    assert_eq!(send(&mut world, &encode(SUPPLY, &supply)), Err(encode("NotCreated(bytes32)", &[id])));

    let (output, logs) = send(&mut world, &encode(CREATE, &params)).unwrap();
    assert!(output.is_empty());
    assert_eq!(logs.len(), 1);
    let topics: Vec<[u8; 32]> = logs[0].topics().iter().map(|t| t.0).collect();
    assert_eq!(topics, [keccak(b"CreateMarket(bytes32,(address,address,address,address,uint256))"), id.to_be_bytes()]);
    assert_eq!(logs[0].data.data[..], encode("", &params)[4..]);

    let again = Err(encode("AlreadyCreated((address,address,address,address,uint256))", &params));
    assert_eq!(send(&mut world, &encode(CREATE, &params)), again);
    for _ in 0..2 {
        send(&mut world, &encode(SUPPLY, &supply)).unwrap();
    }
    let held = send(&mut world, &encode("supplied(bytes32,address)", &[id, n(9)])).unwrap().0;
    assert_eq!(U256::from_be_slice(&held), n(140));
    let latest = send(&mut world, &encode("latest()", &[])).unwrap().0;
    assert_eq!(U256::from_be_slice(&latest), id);
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/market check"]
fn a_member_that_is_no_address_reverts_without_data() {
    let mut world = market();
    let clean = [&params()[..], &[n(70), n(9)]].concat();
    send(&mut world, &encode(CREATE, &clean[..5])).unwrap();

    // The four addresses of the struct and the one after it.
    for (signature, count) in [(CREATE, 5), (SUPPLY, 7)] {
        for at in [0, 1, 2, 3, 6].into_iter().filter(|at| *at < count) {
            for bit in [160, 161, 255] {
                let mut dirty = clean[..count].to_vec();
                dirty[at] |= U256::from(1) << bit;
                assert_eq!(send(&mut world, &encode(signature, &dirty)), Err(vec![]), "{signature} word {at} bit {bit}");
            }
        }
    }
    // The head may not end inside the struct or the last argument.
    let whole = encode(SUPPLY, &clean);
    for size in [4, 4 + 5 * 32, whole.len() - 1] {
        assert_eq!(send(&mut world, &whole[..size]), Err(vec![]), "{size} bytes");
    }
    assert!(send(&mut world, &whole).is_ok());
}
