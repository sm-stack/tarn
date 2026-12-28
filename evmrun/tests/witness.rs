//! The runtime of tests/witness against the bytes that its source says. Run by
//! `make -C tests/witness check`.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const ONE: Address = address!("000000000000000000000000000000000000beef");
const COUNTS: [u64; 5] = [0, 1, 2, 3, 40];

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn words(xs: &[U256]) -> Vec<u8> {
    xs.iter().flat_map(|x| x.to_be_bytes::<32>()).collect()
}

/// Words that are wider than an address.
fn items(count: u64) -> Vec<U256> {
    (0..count).map(|i| (n(i + 1) << 200) | n(i * i + 11)).collect()
}

/// An account that succeeds where the hash of its calldata is that of `want`.
fn expects(want: &[u8]) -> Vec<u8> {
    let mut code = from_hex("365f5f37365f20");
    code.push(0x7f);
    code.extend(keccak(want));
    // EQ, a jump past the REVERT, and STOP.
    code.extend(from_hex("14602f575f5ffd5b00"));
    code
}

fn world(code: &[u8]) -> World {
    let mut world = World::new(&load_code("../tests/witness/formal/Witness.hex"));
    world.deploy(ONE, code);
    world.fund(SENDER, U256::MAX >> 1);
    world
}

fn call(world: &mut World, signature: &str, args: &[u8]) -> ExecutionResult {
    world.transact(SENDER, U256::ZERO, &[&keccak(signature.as_bytes())[..4], args].concat()).0
}

fn output(result: &ExecutionResult) -> Vec<u8> {
    let ExecutionResult::Success { output, .. } = result else { panic!("{result:?}") };
    output.data().to_vec()
}

fn logged(result: &ExecutionResult) -> Vec<(Address, Vec<U256>, Vec<u8>)> {
    assert!(result.is_success(), "{result:?}");
    result.logs().iter().map(|l| (l.address, l.topics().iter().map(|t| (*t).into()).collect(), l.data.data.to_vec())).collect()
}

/// The length has bits above its mask.
#[test]
#[ignore = "requires the generated witness, run make -C tests/witness check"]
fn bytes_of_a_masked_length_are_sent_and_hashed() {
    for len in [0usize, 1, 31, 32, 65, 200] {
        let bytes: Vec<u8> = (0..len).map(|i| i as u8 ^ 0xa5).collect();
        let sent = [from_hex("1626ba7e"), words(&[n(1), n(0x40), n(len as u64)]), bytes.clone()].concat();
        let length = (n(7) << 32) | n(len as u64);
        let args = [words(&[n(64), U256::from_be_bytes(ONE.into_word().0), length]), bytes.clone()].concat();

        let right = call(&mut world(&expects(&sent)), "asked(uint256,address)", &args);
        let wrong = call(&mut world(&expects(&sent[1..])), "asked(uint256,address)", &args);

        let hash = U256::from_be_bytes(keccak(&bytes));
        assert_eq!(output(&right), words(&[n(1), hash]), "{len}");
        assert_eq!(output(&wrong), words(&[n(0), hash]), "{len}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/witness check"]
fn a_masked_count_says_how_long_the_list_is() {
    for count in COUNTS {
        let xs = items(count);
        let expected: Vec<U256> = xs.iter().enumerate().flat_map(|(i, x)| [*x, n(i as u64)]).collect();

        let result = call(&mut world(&[0]), "pairs(uint256)", &words(&[&[(n(3) << 8) | n(count)], &xs[..]].concat()));

        assert_eq!(logged(&result), [(TARGET, vec![n(1)], words(&expected))], "{count}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/witness check"]
fn one_side_writes_a_list_and_the_other_its_length() {
    for count in COUNTS {
        let xs = items(count);
        let expected: Vec<U256> = xs.iter().enumerate().flat_map(|(i, x)| [n(i as u64), *x]).collect();
        let args = |listed: u64| words(&[&[n(64), n(listed), n(count)], &xs[..]].concat());
        let (mut one, mut other) = (world(&[0]), world(&[0]));

        let listed = call(&mut one, "either(uint256[],bool)", &args(1));
        let stored = call(&mut other, "either(uint256[],bool)", &args(0));

        assert_eq!(logged(&listed), [(TARGET, vec![n(1)], words(&expected))], "{count}");
        assert_eq!((output(&listed), output(&stored)), (words(&[n(1)]), words(&[n(2)])), "{count}");
        assert_eq!(one.storage(TARGET).get(&n(1)), None, "{count}");
        assert_eq!(other.storage(TARGET).get(&n(1)).copied().unwrap_or_default(), n(count), "{count}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/witness check"]
fn lists_are_written_with_more_words_on_the_stack_than_a_swap_reaches() {
    let kept = |k: u64| (n(k) << 200) | n(k * k + 5);
    for count in COUNTS {
        let xs = items(count);
        let expected: Vec<U256> = xs.iter().flat_map(|x| [*x, x.wrapping_add(kept(3))]).collect();
        let more: Vec<U256> = std::iter::once(kept(9)).chain(xs.iter().map(|x| *x ^ kept(7))).collect();
        let mut world = world(&[0]);
        for k in 1..=18 { world.set_storage(TARGET, n(k), kept(k)); }

        let result = call(&mut world, "deep(uint256[])", &words(&[&[n(32), n(count)], &xs[..]].concat()));

        assert_eq!(logged(&result), [(TARGET, vec![n(1)], words(&expected)), (TARGET, vec![n(2)], words(&more))], "{count}");
        for k in 1..=18 { assert_eq!(world.storage(TARGET)[&n(32 + k)], kept(k) + n(k), "{count}, word {k}"); }
    }
}
