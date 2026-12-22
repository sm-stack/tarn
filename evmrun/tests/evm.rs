//! The runtime of tests/evm: what it is told of accounts, code, gas and
//! blobs, and what is left of it when it ends. Run by `make -C tests/evm
//! check`.
use evmrun::{create2_address, from_hex, keccak, load_code, World, PROXY, PROXY_CODE, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, B256, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const THEM: Address = address!("0000000000000000000000000000000000000309");
const RICH: Address = address!("2222222222222222222222222222222222222222");
const NOBODY: Address = address!("1111111111111111111111111111111111111111");

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn word(a: Address) -> U256 {
    U256::from_be_bytes(a.into_word().0)
}

fn hash(bytes: &[u8]) -> U256 {
    U256::from_be_bytes(keccak(bytes))
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    let mut data = keccak(signature.as_bytes())[..4].to_vec();
    args.iter().for_each(|w| data.extend(w.to_be_bytes::<32>()));
    data
}

fn runtime() -> Vec<u8> {
    load_code("../tests/evm/formal/Witness.hex")
}

fn world() -> World {
    let mut world = World::new(&runtime());
    world.fund(SENDER, n(1_000_000));
    world.fund(TARGET, n(70));
    world.fund(RICH, n(5));
    world
}

/// The words returned, or `None` for a revert.
fn send(world: &mut World, data: &[u8]) -> Option<Vec<U256>> {
    match world.transact(SENDER, U256::ZERO, data).0 {
        ExecutionResult::Success { output, .. } => Some(output.data().chunks(32).map(U256::from_be_slice).collect()),
        ExecutionResult::Revert { output, .. } => { assert!(output.is_empty()); None }
        ExecutionResult::Halt { reason, .. } => panic!("{reason:?}"),
    }
}

/// `count` words of `code` from byte `off` on, zeros past the end.
fn words(code: &[u8], off: usize, count: usize) -> Vec<U256> {
    (0..count).map(|i| {
        let word: Vec<u8> = (0..32).map(|k| off.checked_add(32 * i + k).and_then(|at| code.get(at)).copied().unwrap_or(0)).collect();
        U256::from_be_slice(&word)
    }).collect()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/evm check"]
fn an_account_has_a_balance_a_size_and_a_hash() {
    // Arrange: EIP-7702 delegates one account's code to another.
    let designator = [&[0xef, 0x01, 0x00][..], TARGET.as_slice()].concat();
    let code = runtime();
    let mut world = world();
    world.deploy(THEM, &designator);
    let ask = |world: &mut World, a| send(world, &encode("account(address)", &[word(a)])).unwrap();

    // Act and Assert: an account that is not there, one with no code, a
    // delegated one, whose designator is what is measured, and the contract.
    assert_eq!(ask(&mut world, NOBODY), [n(0), n(0), n(0)]);
    assert_eq!(ask(&mut world, RICH), [n(5), n(0), hash(&[])]);
    assert_eq!(ask(&mut world, THEM), [n(0), n(23), hash(&designator)]);
    assert_eq!(ask(&mut world, TARGET), [n(70), U256::from(code.len()), hash(&code)]);
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/evm check"]
fn words_of_code_are_padded_with_zeros() {
    let theirs: Vec<u8> = (1..=70).collect();
    let mut world = world();
    world.deploy(THEM, &theirs);
    for (at, code) in [(THEM, &theirs), (TARGET, &runtime()), (NOBODY, &vec![])] {
        for off in [0, 1, 31, 38, 69, 70, 5000, usize::MAX - 200] {
            let got = send(&mut world, &encode("code(address,uint256)", &[word(at), U256::from(off)])).unwrap();
            let w = words(code, off, 3);
            let both = [w[0].to_be_bytes::<32>(), w[2].to_be_bytes::<32>()].concat();
            assert_eq!(got, [w[2], w[1], w[0], hash(&both)], "{at} {off}");
        }
        let first = words(code, 0, 1)[0];
        assert_eq!(send(&mut world, &encode("twice(address)", &[word(at)])), Some(vec![first, first]));
        assert_eq!(world.storage(TARGET).get(&n(1)).copied().unwrap_or_default(), first);
    }
    // An offset past every code.
    assert_eq!(send(&mut world, &encode("code(address,uint256)", &[word(THEM), U256::MAX])).unwrap()[..3], [n(0); 3]);
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/evm check"]
fn a_blob_hash_is_zero_past_the_last() {
    let blobs: Vec<B256> = [7, 9].iter().map(|&b| { let mut h = B256::repeat_byte(b); h[0] = 1; h }).collect();
    let mut with = world().carrying(blobs.clone());
    with.fund(SENDER, n(1_000_000_000));
    let ask = |world: &mut World, i| send(world, &encode("blob(uint256)", &[i])).unwrap()[0];
    assert_eq!(ask(&mut with, n(0)), U256::from_be_bytes(blobs[0].0));
    assert_eq!(ask(&mut with, n(1)), U256::from_be_bytes(blobs[1].0));
    for i in [n(2), n(1 << 40), U256::from(1) << 128, U256::MAX] {
        assert_eq!(ask(&mut with, i), n(0));
    }
    assert_eq!(ask(&mut world(), n(0)), n(0));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/evm check"]
fn the_store_lies_between_the_two_readings_of_gas() {
    let mut world = world();
    let got = send(&mut world, &encode("meter(uint256)", &[n(3)])).unwrap();
    // PUSH1 and CALLDATALOAD, PUSH0, a cold SSTORE from zero, and GAS.
    assert_eq!(got[0] - got[1], n(3 + 3 + 2 + 22_100 + 2));
    assert_eq!(world.storage(TARGET).get(&n(0)), Some(&n(3)));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/evm check"]
fn a_contract_of_an_earlier_transaction_outlives_its_end() {
    // Arrange and Act: the heir is another account.
    let mut gives = world();
    let done = send(&mut gives, &encode("close(address)", &[word(NOBODY)]));

    // Assert: the balance moved, and code and storage are still there.
    assert_eq!(done, Some(vec![]));
    assert_eq!((gives.balance(TARGET), gives.balance(NOBODY)), (n(0), n(70)));
    assert_eq!(gives.code_at(TARGET), runtime());
    assert_eq!(gives.storage(TARGET).get(&n(0)), Some(&n(1)));

    // The heir is the contract itself: nothing is burnt.
    let mut keeps = world();
    assert_eq!(send(&mut keeps, &encode("close(address)", &[word(TARGET)])), Some(vec![]));
    assert_eq!(keeps.balance(TARGET), n(70));
    assert_eq!(keeps.code_at(TARGET), runtime());
    // The counter is full, and nothing ends.
    keeps.set_storage(TARGET, n(0), U256::MAX);
    let (result, _) = keeps.transact(SENDER, U256::ZERO, &encode("close(address)", &[word(NOBODY)]));
    assert!(matches!(result, ExecutionResult::Revert { .. }));
    assert_eq!(keeps.balance(TARGET), n(70));
}

/// Makes a contract through the deployment proxy and calls it, all in one
/// transaction. The call's input follows the creation code.
fn makes_and_calls(init: &[u8], made: Address, input: &[u8]) -> Vec<u8> {
    let push = |x: usize| [&[0x61][..], &(x as u16).to_be_bytes()].concat();
    let sent = [&[0; 32][..], init].concat();
    let head = 100;
    let mut code = [
        &push(sent.len()), &push(head), &[0x5f, 0x39][..],
        // CALL of the proxy with everything the contract holds is not
        // needed: the balance is sent with the second call.
        &[0x5f, 0x5f], &push(sent.len()), &[0x5f, 0x5f, 0x73], PROXY.as_slice(), &[0x5a, 0xf1, 0x50],
        &push(input.len()), &push(head + sent.len()), &[0x5f, 0x39],
        &[0x5f, 0x5f], &push(input.len()), &[0x5f, 0x5f, 0x73], made.as_slice(), &[0x5a, 0xf1, 0x5f, 0x52, 0x60, 32, 0x5f, 0xf3],
    ].concat();
    code.resize(head, 0);
    [code, sent, input.to_vec()].concat()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/evm check"]
fn a_contract_of_the_same_transaction_is_deleted_and_burns_what_it_keeps() {
    let init = evmrun::init_code(&runtime());
    let made = create2_address(PROXY, &[0; 32], &init);
    for (heir, left, given) in [(NOBODY, 0, 9), (made, 0, 0)] {
        // Arrange: the address holds 9 before there is a contract.
        let mut world = World::new(&makes_and_calls(&init, made, &encode("close(address)", &[word(heir)])));
        world.deploy(PROXY, &from_hex(PROXY_CODE));
        world.fund(SENDER, n(1_000_000));
        world.fund(made, n(9));

        // Act
        let ok = send(&mut world, &[]);

        // Assert: the frame succeeded, and nothing of the contract is left.
        assert_eq!(ok, Some(vec![n(1)]));
        assert_eq!((world.balance(made), world.balance(NOBODY)), (n(left), n(given)));
        assert!(world.code_at(made).is_empty() && world.storage(made).is_empty());
    }
}
