//! The runtime of tests/raw against the calldata that Solidity writes and
//! calldata that it does not. Run by `make -C tests/raw check`.
use evmrun::{keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const FILL: &str = "fill((address,uint256,(uint256,address)[],bytes))";
const AMOUNT: &str = "amountOf((address,uint256))";
const MAKER: u64 = 0xa11ce;

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    let words = args.iter().flat_map(|w| w.to_be_bytes::<32>());
    keccak(signature.as_bytes())[..4].iter().copied().chain(words).collect()
}

/// The words of a call of `fill` as Solidity encodes it, with a signature of
/// 65 bytes.
fn order(maker: U256, amount: U256, payouts: &[(U256, U256)]) -> Vec<U256> {
    let count = n(payouts.len() as u64);
    let mut words = vec![n(0x20), maker, amount, n(0x80), n(0xa0) + n(64) * count, count];
    words.extend(payouts.iter().flat_map(|&(part, to)| [part, to]));
    words.extend([n(65), U256::MAX, U256::MAX, n(0xff) << 248]);
    words
}

fn world() -> World {
    let mut world = World::new(&load_code("../tests/raw/formal/Witness.hex"));
    world.fund(SENDER, n(1_000_000));
    world
}

/// The word that a call returns, or the bytes that it reverts with.
fn send(world: &mut World, value: u64, data: &[u8]) -> Result<U256, Vec<u8>> {
    match world.transact(SENDER, n(value), data).0 {
        ExecutionResult::Success { output, .. } => {
            assert_eq!(output.data().len(), 32);
            Ok(U256::from_be_slice(output.data()))
        }
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{reason:?}"),
    }
}

fn held(world: &mut World, signature: &str, who: u64) -> U256 {
    send(world, 0, &encode(signature, &[n(who)])).unwrap()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/raw check"]
fn an_order_as_solidity_encodes_it_is_filled() {
    for count in 0..5u64 {
        let mut world = world();
        let payouts: Vec<_> = (0..count).map(|i| (n(10 + i), n(0xb0b + i % 2))).collect();
        let due = 7 + payouts.iter().map(|p| p.0.to::<u64>()).sum::<u64>();
        let data = encode(FILL, &order(n(MAKER), n(7), &payouts));

        let (result, _) = world.transact(SENDER, n(due), &data);

        let ExecutionResult::Success { output, logs, .. } = result else { panic!("{result:?}") };
        assert_eq!(output.data()[..], n(1).to_be_bytes::<32>());
        assert_eq!((logs.len(), logs[0].topics()[0].0), (1, keccak(b"Filled(address,uint256)")));
        assert_eq!((logs[0].topics()[1].0, &logs[0].data.data[..]), (n(MAKER).to_be_bytes(), &n(7).to_be_bytes::<32>()[..]));
        assert_eq!(held(&mut world, "filled(address)", MAKER), n(7));
        for to in [0xb0b, 0xb0c] {
            let all = payouts.iter().filter(|p| p.1 == n(to)).fold(U256::ZERO, |sum, p| sum + p.0);
            assert_eq!(held(&mut world, "paid(address)", to), all);
        }
        assert_eq!(world.balance(TARGET), n(due));
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/raw check"]
fn another_encoding_has_the_error_of_the_method() {
    let payouts = [(n(1), n(2)), (n(3), n(4))];
    let good = order(n(MAKER), n(7), &payouts);
    let bad = encode("BadOffset()", &[]);
    let wrong = |sent, due| encode("WrongValue(uint256,uint256)", &[n(sent), n(due)]);
    // The words that hold an offset, and the length of the list.
    for at in [0, 3, 4, 5] {
        for value in [good[at] + n(1), good[at] - n(1), good[at] + n(32), good[at] + (n(1) << 32), good[at] | (n(1) << 255), U256::MAX] {
            let mut words = good.clone();
            words[at] = value;
            assert_eq!(send(&mut world(), 11, &encode(FILL, &words)), Err(bad.clone()), "word {at} is {value}");
        }
    }
    assert_eq!(send(&mut world(), 11, &encode(FILL, &good)), Ok(n(1)));
    assert_eq!(send(&mut world(), 10, &encode(FILL, &good)), Err(wrong(10, 11)));
    // Nothing after the selector: the first word is zero and no offset.
    assert_eq!(send(&mut world(), 0, &encode(FILL, &[])), Err(bad));
    // The table still asks for the four bytes of the selector.
    assert_eq!(send(&mut world(), 0, &encode(FILL, &[])[..3]), Err(vec![]));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/raw check"]
fn a_raw_method_decodes_nothing_and_the_others_do() {
    let high = n(1) << 200;
    let mut world = world();

    let filled = send(&mut world, 5, &encode(FILL, &order(high | n(MAKER), n(5), &[])));

    assert_eq!(filled, Ok(n(1)));
    assert_eq!(held(&mut world, "filled(address)", MAKER), n(5));
    assert_eq!(send(&mut world, 0, &encode("filled(address)", &[high | n(MAKER)])), Err(vec![]));
    assert_eq!(send(&mut world, 0, &encode("filled(address)", &[])), Err(vec![]));
    // What is cut off reads as zero, and a word past the arguments is ignored.
    assert_eq!(send(&mut world, 0, &encode(AMOUNT, &[high, n(9)])), Ok(n(9)));
    assert_eq!(send(&mut world, 0, &encode(AMOUNT, &[high])), Ok(n(0)));
    assert_eq!(send(&mut world, 0, &encode(AMOUNT, &[high, n(9), n(8)])), Ok(n(9)));
    assert_eq!(send(&mut world, 0, &encode("version()", &[])), Ok(n(1)));
    // Value is the table's to refuse, for a raw method too.
    assert_eq!(send(&mut world, 1, &encode(AMOUNT, &[high, n(9)])), Err(vec![]));
}
