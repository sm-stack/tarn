//! The runtime of tests/hybrid: every method of the table once, those asked
//! for first and those found by halves, `receive`, and selectors beside those
//! of the table, which no method takes. Run by `make -C tests/hybrid check`.
use evmrun::{keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const ANN: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const BOB: Address = address!("70997970c51812dc3a010c7d01b50e0d17dc79c8");
const METHODS: [&str; 18] = [
    "transfer(address,uint256)", "balanceOf(address)", "approve(address,uint256)", "transferFrom(address,address,uint256)",
    "allowance(address,address)", "owner()", "total()", "cap()", "fee()", "setOwner(address)", "setCap(uint256)", "setFee(uint256)",
    "mint(address,uint256)", "burn(uint256)", "deposit()", "cash(uint256)", "sum(uint256[])", "twice(uint256)",
];

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn word(a: Address) -> U256 {
    U256::from_be_bytes(a.into_word().0)
}

fn selector(signature: &str) -> u32 {
    u32::from_be_bytes(keccak(signature.as_bytes())[..4].try_into().unwrap())
}

fn encode(selector: u32, args: &[U256]) -> Vec<u8> {
    selector.to_be_bytes().into_iter().chain(args.iter().flat_map(|w| w.to_be_bytes::<32>())).collect()
}

/// Ann owns the desk, whose cap is 1000.
fn world() -> World {
    let mut world = World::new(&load_code("../tests/hybrid/formal/Witness.hex"));
    world.set_storage(TARGET, n(0), word(ANN));
    world.set_storage(TARGET, n(2), n(1000));
    for who in [ANN, BOB] {
        world.fund(who, n(1000));
    }
    world
}

fn send(world: &mut World, from: Address, value: u64, data: &[u8]) -> Result<Vec<u8>, Vec<u8>> {
    match world.transact(from, n(value), data).0 {
        ExecutionResult::Success { output, .. } => Ok(output.data().to_vec()),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{data:02x?}: {reason:?}"),
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/hybrid check"]
fn every_method_is_found_and_does_its_own() {
    let (ann, bob) = (word(ANN), word(BOB));
    let mut world = world();
    let mut met = vec![];
    for (from, value, signature, args, answer) in [
        (ANN, 0, "owner()", vec![], ann),
        (ANN, 0, "cap()", vec![], n(1000)),
        (ANN, 0, "setCap(uint256)", vec![n(900)], n(1000)),
        (ANN, 0, "cap()", vec![], n(900)),
        (ANN, 0, "setFee(uint256)", vec![n(7)], n(0)),
        (BOB, 0, "fee()", vec![], n(7)),
        (ANN, 0, "mint(address,uint256)", vec![bob, n(500)], n(500)),
        (BOB, 0, "total()", vec![], n(500)),
        (BOB, 0, "balanceOf(address)", vec![bob], n(500)),
        (BOB, 0, "transfer(address,uint256)", vec![ann, n(200)], n(1)),
        (BOB, 0, "approve(address,uint256)", vec![ann, n(90)], n(1)),
        (ANN, 0, "transferFrom(address,address,uint256)", vec![bob, ann, n(50)], n(1)),
        (ANN, 0, "allowance(address,address)", vec![bob, ann], n(40)),
        (BOB, 0, "burn(uint256)", vec![n(100)], n(400)),
        (BOB, 0, "balanceOf(address)", vec![bob], n(150)),
        (BOB, 30, "deposit()", vec![], n(30)),
        (BOB, 0, "cash(uint256)", vec![n(20)], n(20)),
        (BOB, 0, "balanceOf(address)", vec![bob], n(160)),
        (BOB, 0, "sum(uint256[])", vec![n(32), n(3), n(4), n(5), n(6)], n(15)),
        (BOB, 0, "twice(uint256)", vec![n(21)], n(42)),
        (ANN, 0, "setOwner(address)", vec![bob], n(1)),
        (ANN, 0, "owner()", vec![], bob),
    ] {
        // Act
        let got = send(&mut world, from, value, &encode(selector(signature), &args));

        // Assert
        assert_eq!(got, Ok(answer.to_be_bytes::<32>().to_vec()), "{signature}");
        met.push(signature);
    }
    assert!(METHODS.iter().all(|method| met.contains(method)));

    // Empty calldata is `receive`, and only that.
    assert_eq!(send(&mut world, BOB, 5, &[]), Ok(vec![]));
    assert_eq!(send(&mut world, BOB, 0, &encode(selector("balanceOf(address)"), &[bob])), Ok(n(165).to_be_bytes::<32>().to_vec()));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/hybrid check"]
fn a_selector_of_no_method_reverts() {
    let mut world = world();
    let known = METHODS.map(selector);
    // Every place where a comparison could take the wrong side is next to a
    // selector of the table: a pivot is one past such a selector.
    let near = known.iter().flat_map(|&s| [s.wrapping_sub(1), s.wrapping_add(1), s ^ 1 << 31, s ^ 1 << 8]);
    for selector in near.chain([0, 1, u32::MAX]).filter(|s| !known.contains(s)) {
        for value in [0, 1] {
            assert_eq!(send(&mut world, ANN, value, &encode(selector, &[n(1); 3])), Err(vec![]), "{selector:08x}");
        }
    }
    // Calldata too short for a selector is no method's, and not `receive`.
    for data in [&[0u8][..], &[0xa9, 0x05, 0x9c], &encode(known[17], &[])] {
        assert_eq!(send(&mut world, ANN, 0, data), Err(vec![]), "{data:02x?}");
    }
    // A method is paid only where it is payable.
    assert_eq!(send(&mut world, ANN, 1, &encode(known[17], &[n(1)])), Err(vec![]));
}
