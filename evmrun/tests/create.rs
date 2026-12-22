//! The runtime of tests/create: contracts made with CREATE and CREATE2 from
//! words, from the calldata and from initcode that follows the runtime. Run
//! by `make -C tests/create check`.
use evmrun::{create2_address, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
/// `Child.code` in tests/create/formal/Main.lean.
const CHILD: [u8; 26] = [
    0x60, 0x20, 0x60, 0x1a, 0x5f, 0x39, 0x5f, 0x51, 0x5f, 0x55, 0x67, 0x5f, 0x54, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3,
    0x5f, 0x52, 0x60, 0x08, 0x60, 0x18, 0xf3,
];

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn word(a: Address) -> U256 {
    U256::from_be_bytes(a.into_word().0)
}

fn address(w: U256) -> Address {
    Address::from_word(w.into())
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    let mut data = keccak(signature.as_bytes())[..4].to_vec();
    args.iter().for_each(|w| data.extend(w.to_be_bytes::<32>()));
    data
}

/// The initcode of the child with its argument.
fn init(x: U256) -> Vec<u8> {
    [&CHILD[..], &x.to_be_bytes::<32>()].concat()
}

/// Bytes at the start of a word.
fn left(bytes: &[u8]) -> U256 {
    let mut word = [0; 32];
    word[..bytes.len()].copy_from_slice(bytes);
    U256::from_be_bytes(word)
}

fn world() -> World {
    let mut world = World::new(&load_code("../tests/create/formal/Witness.hex"));
    world.fund(SENDER, n(1_000_000));
    world
}

fn send(world: &mut World, value: u64, data: &[u8]) -> Result<Vec<U256>, Vec<u8>> {
    match world.transact(SENDER, n(value), data).0 {
        ExecutionResult::Success { output, .. } => Ok(output.data().chunks(32).map(U256::from_be_slice).collect()),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{reason:?}"),
    }
}

fn salt(x: u64) -> [u8; 32] {
    n(x).to_be_bytes()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/create check"]
fn the_runtime_ends_in_the_initcode_of_the_child() {
    assert!(load_code("../tests/create/formal/Witness.hex").ends_with(&CHILD));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/create check"]
fn a_child_is_where_its_salt_and_initcode_say() {
    for (s, x) in [(0, n(5)), (7, U256::MAX), (7, n(0))] {
        // Arrange
        let mut world = world();
        let made = create2_address(TARGET, &salt(s), &init(x));
        let data = encode("child(uint256,uint256)", &[n(s), x]);

        // Act
        let got = send(&mut world, 0, &data);

        // Assert: the address, the code, the constructor's argument in
        // storage, and a second creation at the same address fails.
        assert_eq!(got, Ok(vec![word(made)]));
        assert_eq!(world.code_at(made), CHILD[11..19]);
        assert_eq!(world.storage(made).get(&n(0)).copied().unwrap_or_default(), x);
        assert_eq!(send(&mut world, 0, &data), Err(vec![]));
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/create check"]
fn create_takes_the_next_nonce_and_create2_does_not() {
    let mut world = world();
    let twins = |world: &mut World| send(world, 0, &encode("twins(uint256,uint256)", &[n(1), n(9)])).unwrap();
    let fixed = create2_address(TARGET, &salt(1), &init(n(9)));

    // The two are made in one call, and differ.
    let first = twins(&mut world);
    assert_eq!(first[1..], [word(fixed), n(0)]);
    assert_eq!(world.code_at(address(first[0])), world.code_at(fixed));

    // Again: CREATE finds a new address and CREATE2 answers zero, without
    // data and without ending the frame.
    let second = twins(&mut world);
    assert_ne!(second[0], first[0]);
    assert!(!second[0].is_zero());
    assert_eq!(second[1..], [n(0), n(0)]);
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/create check"]
fn initcode_of_words_brings_value_and_fails_with_its_data() {
    // PUSH1 1, PUSH1 31, RETURN: the runtime is one zero byte.
    let good = left(&[0x60, 1, 0x60, 31, 0xf3]);
    let mut w = world();
    let got = send(&mut w, 40, &encode("plain(uint256,uint256)", &[good, n(3)])).unwrap();
    let made = address(got[0]);
    assert_eq!((w.code_at(made), w.balance(made)), (vec![0], n(40)));
    assert_eq!(w.storage(TARGET).get(&n(1)), Some(&got[0]));

    // It reverts with 32 bytes, which are passed on. The value comes back.
    let bad = left(&[0x60, 5, 0x5f, 0x52, 0x60, 32, 0x5f, 0xfd]);
    let mut w = world();
    assert_eq!(send(&mut w, 40, &encode("plain(uint256,uint256)", &[bad, n(3)])), Err(n(5).to_be_bytes::<32>().to_vec()));
    assert_eq!((w.balance(SENDER), w.storage(TARGET).len()), (n(1_000_000), 0));

    // Code that starts with 0xef is not deposited (EIP-3541), and an
    // initcode that halts says nothing either.
    let prefix = left(&[0x60, 0xef, 0x5f, 0x53, 0x60, 1, 0x5f, 0xf3]);
    for init in [prefix, left(&[0xfe])] {
        assert_eq!(send(&mut world(), 0, &encode("plain(uint256,uint256)", &[init, n(0)])), Err(vec![]));
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/create check"]
fn initcode_that_calls_back_is_seen_in_storage() {
    // Calls the maker's salted(0, 0) and returns no code.
    let selector = &keccak(b"salted(uint256,uint256)")[..4];
    let mut code = vec![0x63];
    code.extend(selector);
    // The input is the selector at 28 and zeros.
    code.extend([0x5f, 0x52, 0x5f, 0x5f, 0x60, 68, 0x60, 28, 0x5f, 0x33, 0x5a, 0xf1, 0x00]);
    let mut world = world();
    let got = send(&mut world, 0, &encode("salted(uint256,uint256)", &[n(3), left(&code)])).unwrap();
    // The count is one from this frame and one from the call back.
    assert_eq!(got, [word(create2_address(TARGET, &salt(3), &left(&code).to_be_bytes::<32>())), n(2)]);
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/create check"]
fn the_calldata_can_be_the_initcode() {
    // Returns `len` zeros. EIP-170 stops at 24576 and EIP-3860 at 49152.
    let zeros = |len: u16| [&[0x61][..], &len.to_be_bytes(), &[0x5f, 0xf3]].concat();
    for (len, ok) in [(0, true), (1, true), (24576, true), (24577, false)] {
        let mut world = world();
        let got = send(&mut world, 7, &zeros(len));
        assert_eq!(got.is_ok(), ok, "{len}");
        match got {
            Ok(a) => assert_eq!((world.code_at(address(a[0])).len(), world.balance(address(a[0]))), (len.into(), n(7))),
            Err(data) => assert!(data.is_empty()),
        }
    }
    let padded = |size: usize| { let mut code = zeros(1); code.resize(size, 0); code };
    assert!(send(&mut world(), 0, &padded(49152)).is_ok());
    let (result, _) = world().transact(SENDER, U256::ZERO, &padded(49153));
    assert!(matches!(result, ExecutionResult::Halt { .. }), "{result:?}");
}
