//! The runtime of tests/flash: `bytes` of the calldata sent on in a callback,
//! byte for byte as Solidity encodes them, and what the decoder refuses. Run
//! by `make -C tests/flash check`.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const USER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const TOKEN: Address = address!("00000000000000000000000000000000000000aa");
const BORROWER: Address = address!("00000000000000000000000000000000000000bb");
const LOAN: &str = "flashLoan(address,address,uint256,bytes)";
const CALLBACK: &str = "onFlashLoan(address,address,uint256,uint256,bytes)";

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn word(a: Address) -> U256 {
    U256::from_be_slice(a.as_slice())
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

/// Logs what it is sent and returns `answer`.
fn answering(answer: U256) -> Vec<u8> {
    [&[0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, 0xa0, 0x7f][..], &answer.to_be_bytes::<32>(), &from_hex("5f5260205ff3")].concat()
}

fn lender(answer: U256) -> World {
    let mut world = World::new(&load_code("../tests/flash/formal/Witness.hex"));
    world.deploy(TOKEN, &answering(n(1)));
    world.deploy(BORROWER, &answering(answer));
    world
}

fn magic() -> U256 {
    U256::from_be_bytes(keccak(b"ERC3156FlashBorrower.onFlashLoan"))
}

/// The output and what each callee was sent, or the data of the revert.
fn send(world: &mut World, data: &[u8]) -> Result<(Vec<u8>, Vec<Vec<u8>>), Vec<u8>> {
    match world.transact(USER, U256::ZERO, data).0 {
        ExecutionResult::Success { output, logs, .. } =>
            Ok((output.data().to_vec(), logs.iter().map(|log| log.data.data.to_vec()).collect())),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{reason:?}"),
    }
}

fn loan(data: &[u8]) -> Vec<u8> {
    with_bytes(LOAN, &[word(BORROWER), word(TOKEN), n(20_000)], data)
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/flash check"]
fn a_callback_has_the_bytes_and_clean_padding() {
    for len in [0, 1, 4, 31, 32, 33, 63, 64, 100, 1000] {
        // Arrange: no byte is zero, and those after the last are dirty.
        let data: Vec<u8> = (0..len).map(|i| (i % 255 + 1) as u8).collect();
        let clean = loan(&data);
        let mut dirty = clean.clone();
        dirty[4 + 5 * 32 + len..].fill(0xff);
        let back = with_bytes(CALLBACK, &[word(USER), word(TOKEN), n(20_000), n(18)], &data);
        let taken = encode("transfer(address,uint256)", &[word(BORROWER), n(20_000)]);
        let repaid = encode("transferFrom(address,address,uint256)", &[word(BORROWER), word(TARGET), n(20_018)]);

        for call in [clean, dirty] {
            // Act
            let (output, sent) = send(&mut lender(magic()), &call).unwrap();

            // Assert
            assert_eq!(output, n(1).to_be_bytes::<32>());
            assert_eq!(sent, [taken.clone(), back.clone(), repaid.clone()], "{len} bytes");
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/flash check"]
fn bytes_that_lie_wrong_revert_without_data() {
    // Arrange: 40 bytes from word 4 on, so the call has 7 words.
    let good = loan(&[7; 40]);
    let with = |word: usize, value: U256| {
        let mut call = good.clone();
        call[4 + 32 * word..][..32].copy_from_slice(&value.to_be_bytes::<32>());
        call
    };
    let refused = |call: Vec<u8>, what: &str| assert_eq!(send(&mut lender(magic()), &call), Err(vec![]), "{what}");

    // Act and Assert: into the head, off a word, and past the end.
    for offset in [0, 32, 64, 96, 127, 129, 144, 159, 7 * 32, 8 * 32] {
        refused(with(3, n(offset)), &format!("offset {offset}"));
    }
    refused(with(3, U256::MAX << 5), "an offset that wraps");
    for length in [n(65), n(96), U256::from(1) << 64, U256::from(1) << 160, U256::MAX] {
        refused(with(4, length), &format!("length {length}"));
    }
    // Stricter than solc: the padding has to be there.
    refused(good[..good.len() - 1].to_vec(), "padding cut off");
    refused(good[..4 + 4 * 32].to_vec(), "no length");
    // What lies further on than it has to, or before more, is taken.
    let gap = [&with(3, n(5 * 32))[..4 + 4 * 32], &[0xee; 32], &good[4 + 4 * 32..], &[1, 2, 3]].concat();
    let sent = send(&mut lender(magic()), &gap).unwrap().1;
    assert_eq!(sent, send(&mut lender(magic()), &good).unwrap().1);
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/flash check"]
fn a_borrower_that_does_not_accept_gets_nothing() {
    let refused = send(&mut lender(magic() - n(1)), &loan(b"hello"));

    assert_eq!(refused, Err(encode("NotAccepted()", &[])));
}
