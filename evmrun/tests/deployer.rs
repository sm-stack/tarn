//! The contract of tests/deployer, made by its own constructor: the account
//! has the code, the child's initcode and the operator, in that order. Run
//! by `make -C tests/deployer check`.
use evmrun::{create2_address, keccak, load_code, World};
use revm::context::result::{ExecutionResult, Output};
use revm::primitives::{address, Address, TxKind, U256};

const OPERATOR: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const OTHER: Address = address!("2222222222222222222222222222222222222222");

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn word(a: Address) -> U256 {
    U256::from_be_bytes(a.into_word().0)
}

fn words(args: &[U256]) -> Vec<u8> {
    args.iter().flat_map(|w| w.to_be_bytes::<32>()).collect()
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    [&keccak(signature.as_bytes())[..4], &words(args)].concat()
}

/// The world after the creation transaction, with the count at `start`.
fn deployed(start: u64) -> (World, Address) {
    let mut world = World::new(&[]);
    [OPERATOR, OTHER].map(|who| world.fund(who, n(1_000_000)));
    let init = [load_code("../tests/deployer/out/Creation.hex"), words(&[word(OPERATOR), n(start)])].concat();
    match world.transact_to(TxKind::Create, OTHER, U256::ZERO, &init).0 {
        ExecutionResult::Success { output: Output::Create(_, Some(at)), .. } => (world, at),
        result => panic!("{result:?}"),
    }
}

fn send(world: &mut World, from: Address, to: Address, data: &[u8]) -> Result<Vec<U256>, Vec<u8>> {
    match world.transact_to(TxKind::Call(to), from, U256::ZERO, data).0 {
        ExecutionResult::Success { output, .. } => Ok(output.data().chunks(32).map(U256::from_be_slice).collect()),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{reason:?}"),
    }
}

fn make(salt: u64, x: u64) -> Vec<u8> {
    encode("make(uint256,uint256)", &[n(salt), n(x)])
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/deployer check"]
fn the_account_has_the_image_and_then_the_operator() {
    let (mut world, at) = deployed(3);
    let built = load_code("../tests/deployer/out/Witness.hex");
    let image = load_code("../tests/deployer/out/Embedded.hex");
    assert!(built.ends_with(&image) && image.len() == 26);
    assert_eq!(world.code_at(at), [built, words(&[word(OPERATOR)])].concat());
    assert_eq!(send(&mut world, OTHER, at, &encode("operator()", &[])), Ok(vec![word(OPERATOR)]));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/deployer check"]
fn a_child_runs_the_image_and_its_argument() {
    let (mut world, at) = deployed(3);
    let image = load_code("../tests/deployer/out/Embedded.hex");
    let child = create2_address(at, &n(9).to_be_bytes(), &[image, words(&[n(77)])].concat());
    assert_eq!(send(&mut world, OPERATOR, at, &make(9, 77)), Ok(vec![word(child), n(4)]));
    assert_eq!(send(&mut world, OTHER, child, &[]), Ok(vec![n(77)]));
    assert_eq!((world.storage(at)[&n(0)], world.storage(at)[&n(1)]), (n(4), word(child)));
    // The address is taken now.
    assert_eq!(send(&mut world, OPERATOR, at, &make(9, 77)), Err(vec![]));
    assert_eq!(world.storage(at)[&n(0)], n(4));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/deployer check"]
fn others_make_a_child_only_once_it_is_open() {
    let (mut world, at) = deployed(0);
    let open = |on: u64| encode("open(bool)", &[n(on)]);
    assert_eq!(send(&mut world, OTHER, at, &make(1, 5)), Err(vec![]));
    assert_eq!(send(&mut world, OTHER, at, &open(1)), Err(vec![]));
    assert_eq!(send(&mut world, OPERATOR, at, &open(1)), Ok(vec![]));
    assert_eq!(send(&mut world, OTHER, at, &make(1, 0)), Err(vec![]));
    assert!(send(&mut world, OTHER, at, &make(1, 5)).is_ok());
    assert_eq!(send(&mut world, OPERATOR, at, &open(0)), Ok(vec![]));
    assert_eq!(send(&mut world, OTHER, at, &make(2, 5)), Err(vec![]));
    assert!(send(&mut world, OPERATOR, at, &make(2, 5)).is_ok());
}
