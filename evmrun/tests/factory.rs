//! The wallet factory of tests/factory and the wallets it makes: where they
//! are, what they do when called, what the factory reads of them, and what is
//! left of one that ends in the transaction that made it or in a later one
//! (EIP-6780). Run by `make -C tests/factory check`.
use evmrun::{create2_address, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, TxKind, B256, U256};

const OWNER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const OTHER: Address = address!("2222222222222222222222222222222222222222");
const HEIR: Address = address!("0000000000000000000000000000000000000309");

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn word(a: Address) -> U256 {
    U256::from_be_bytes(a.into_word().0)
}

fn address(w: U256) -> Address {
    Address::from_word(w.into())
}

fn hash(bytes: &[u8]) -> U256 {
    U256::from_be_bytes(keccak(bytes))
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    let mut data = keccak(signature.as_bytes())[..4].to_vec();
    args.iter().for_each(|w| data.extend(w.to_be_bytes::<32>()));
    data
}

fn wallet() -> Vec<u8> {
    load_code("../tests/factory/wallet/out/Witness.hex")
}

/// The address of EIP-1014 for a salt and an owner.
fn place(salt: U256, owner: Address) -> Address {
    let init = load_code("../tests/factory/wallet/out/Creation.hex");
    create2_address(TARGET, &salt.to_be_bytes(), &[&init[..], owner.into_word().as_slice()].concat())
}

/// Where the factory writes down the owner of a wallet.
fn owner_slot(wallet: Address) -> U256 {
    hash(&[wallet.into_word().0, n(1).to_be_bytes()].concat())
}

fn world() -> World {
    let mut world = World::new(&load_code("../tests/factory/factory/out/Witness.hex"));
    for who in [OWNER, OTHER] {
        world.fund(who, n(1_000_000));
    }
    world
}

/// The words returned, or the data of a revert.
fn send(world: &mut World, from: Address, to: Address, value: u64, data: &[u8]) -> Result<Vec<U256>, Vec<u8>> {
    match world.transact_to(TxKind::Call(to), from, n(value), data).0 {
        ExecutionResult::Success { output, .. } => Ok(output.data().chunks(32).map(U256::from_be_slice).collect()),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{reason:?}"),
    }
}

fn deploy(world: &mut World, salt: u64, owner: Address) -> Result<Vec<U256>, Vec<u8>> {
    send(world, OTHER, TARGET, 0, &encode("deploy(uint256,address)", &[n(salt), word(owner)]))
}

fn collect(world: &mut World, from: Address, salt: u64) -> Result<Vec<U256>, Vec<u8>> {
    send(world, from, TARGET, 0, &encode("collect(uint256,address)", &[n(salt), word(HEIR)]))
}

#[test]
#[ignore = "requires the generated witnesses, run make -C tests/factory check"]
fn a_wallet_is_where_its_salt_and_owner_say() {
    for (salt, owner) in [(0, OWNER), (7, OWNER), (7, OTHER), (u64::MAX, HEIR)] {
        // Arrange
        let blob = B256::repeat_byte(1);
        let mut world = world().carrying(vec![blob]);
        let at = place(n(salt), owner);

        // Act
        let data = encode("deploy(uint256,address)", &[n(salt), word(owner)]);
        let (out, _) = world.transact(OTHER, U256::ZERO, &data);

        // Assert: the address, the proved runtime there, its owner, what the
        // factory wrote down and the event with the gas on both sides.
        assert_eq!(out.output().unwrap().as_ref(), at.into_word().as_slice());
        assert_eq!(world.code_at(at), wallet());
        assert_eq!(world.storage(at), [(n(0), word(owner))].into());
        assert_eq!(world.storage(TARGET), [(n(0), n(1)), (owner_slot(at), word(owner))].into());
        let [log] = out.logs() else { panic!("one event") };
        let topic = hash(b"Deployed(address,address,uint256,uint256,uint256)");
        assert_eq!(log.data.topics(), [topic, word(at), word(owner)].map(B256::from));
        let words: Vec<_> = log.data.data.chunks(32).map(U256::from_be_slice).collect();
        assert_eq!(words[2], U256::from_be_bytes(blob.0));
        // At least CREATE2 and the deposit of the code lie between them.
        assert!(words[0] - words[1] > n(32_000 + 200 * wallet().len() as u64));

        // The address is taken now. Nothing changes, and there is no data.
        assert_eq!(deploy(&mut world, salt, owner), Err(vec![]));
        assert_eq!(world.storage(TARGET)[&n(0)], n(1));
    }
}

#[test]
#[ignore = "requires the generated witnesses, run make -C tests/factory check"]
fn create_makes_a_new_wallet_each_time() {
    let mut world = world();
    let data = encode("spawn(address)", &[word(OWNER)]);
    let made: Vec<_> = (0..3).map(|_| address(send(&mut world, OTHER, TARGET, 0, &data).unwrap()[0])).collect();

    // The addresses follow the factory's nonce.
    let first = (0..5).find(|&k| TARGET.create(k) == made[0]).expect("a small nonce");
    for (k, &at) in made.iter().enumerate() {
        assert_eq!(at, TARGET.create(first + k as u64));
        assert_eq!(world.code_at(at), wallet());
        assert_eq!(world.storage(at), [(n(0), word(OWNER))].into());
    }
    assert_eq!(world.storage(TARGET)[&n(0)], n(3));
}

#[test]
#[ignore = "requires the generated witnesses, run make -C tests/factory check"]
fn a_wallet_takes_ether_and_pays_only_for_its_owner() {
    // Arrange
    let mut world = world();
    let at = address(deploy(&mut world, 1, OWNER).unwrap()[0]);
    let pay = encode("pay(address,uint256)", &[word(HEIR), n(30)]);

    // Act and Assert
    assert_eq!(send(&mut world, OWNER, at, 0, &encode("owner()", &[])), Ok(vec![word(OWNER)]));
    assert_eq!(send(&mut world, OTHER, at, 100, &[]), Ok(vec![]));
    assert_eq!(send(&mut world, OTHER, at, 0, &pay), Err(vec![]));
    assert_eq!(send(&mut world, OTHER, at, 0, &encode("close(address)", &[word(OTHER)])), Err(vec![]));
    assert_eq!(send(&mut world, OWNER, at, 0, &pay), Ok(vec![]));
    assert_eq!((world.balance(at), world.balance(HEIR)), (n(70), n(30)));
    // More than it holds: the call fails and so does the payment.
    let much = encode("pay(address,uint256)", &[word(HEIR), n(71)]);
    assert_eq!(send(&mut world, OWNER, at, 0, &much), Err(vec![]));
}

#[test]
#[ignore = "requires the generated witnesses, run make -C tests/factory check"]
fn the_factory_reads_what_is_at_an_address() {
    let mut world = world();
    let at = place(n(1), OWNER);
    let inspect = |world: &mut World, a| send(world, OTHER, TARGET, 0, &encode("inspect(address)", &[word(a)])).unwrap();

    // Nobody is there, then only ether, then the wallet.
    assert_eq!(inspect(&mut world, at), [n(0); 4]);
    assert_eq!(send(&mut world, OWNER, at, 9, &[]), Ok(vec![]));
    assert_eq!(inspect(&mut world, at), [n(9), hash(&[]), n(0), n(0)]);
    deploy(&mut world, 1, OWNER).unwrap();
    let first = U256::from_be_slice(&wallet()[..32]);
    assert_eq!(inspect(&mut world, at), [n(9), hash(&wallet()), first, word(OWNER)]);
}

#[test]
#[ignore = "requires the generated witnesses, run make -C tests/factory check"]
fn a_deposit_address_is_emptied_and_can_be_used_again() {
    // Arrange: the salt is hashed with the caller, and the factory owns.
    let mut world = world();
    let own = |who: Address| hash(&[who.into_word().0, n(5).to_be_bytes()].concat());
    let at = place(own(OWNER), TARGET);

    for amount in [40, 2, 0] {
        send(&mut world, OTHER, at, amount, &[]).unwrap();
        let before = world.balance(HEIR);

        // Act: another caller has another address, which is empty.
        assert_eq!(collect(&mut world, OTHER, 5), Ok(vec![n(0)]));
        let got = collect(&mut world, OWNER, 5);

        // Assert: made and destroyed in one transaction, so nothing is left.
        assert_eq!(got, Ok(vec![n(amount)]));
        assert_eq!(world.balance(HEIR) - before, n(amount));
        assert_eq!(world.balance(at), n(0));
        assert_eq!(world.code_at(at), Vec::<u8>::new());
        assert!(world.storage(at).values().all(|v| v.is_zero()));
    }

    // Nobody can take a deposit address with a wallet of the factory's.
    let taken = encode("deploy(uint256,address)", &[own(OWNER), word(TARGET)]);
    assert_eq!(send(&mut world, OTHER, TARGET, 0, &taken), Err(vec![]));
}

#[test]
#[ignore = "requires the generated witnesses, run make -C tests/factory check"]
fn a_wallet_closed_later_keeps_its_code_and_its_address() {
    // Arrange
    let mut world = world();
    let at = address(deploy(&mut world, 1, OWNER).unwrap()[0]);
    send(&mut world, OTHER, at, 12, &[]).unwrap();

    // Act: another transaction than the one that made it.
    assert_eq!(send(&mut world, OWNER, at, 0, &encode("close(address)", &[word(HEIR)])), Ok(vec![]));

    // Assert: the ether is gone. The code, the owner and the address stay.
    assert_eq!((world.balance(at), world.balance(HEIR)), (n(0), n(12)));
    assert_eq!(world.code_at(at), wallet());
    assert_eq!(world.storage(at), [(n(0), word(OWNER))].into());
    assert_eq!(deploy(&mut world, 1, OWNER), Err(vec![]));
}
