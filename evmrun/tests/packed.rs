//! The runtimes of tests/packed: fields of one slot that change together, with
//! their neighbors, against the same steps in Rust. Run by
//! `make -C tests/packed check`.
use evmrun::{keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, B256, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");

fn n(x: u64) -> U256 {
    U256::from(x)
}

/// Words that no two calls share, and that fill all 256 bits.
fn random(seed: u64) -> U256 {
    U256::from_be_bytes(keccak(&seed.to_be_bytes()))
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    let words = args.iter().flat_map(|w| w.to_be_bytes::<32>());
    keccak(signature.as_bytes())[..4].iter().copied().chain(words).collect()
}

/// The slot of `key` in the mapping at slot 0.
fn slot(key: U256) -> U256 {
    let bytes = [key.to_be_bytes::<32>(), [0; 32]].concat();
    U256::from_be_bytes(B256::from(keccak(&bytes)).0)
}

fn mask(bits: usize) -> U256 {
    (U256::ONE << bits) - U256::ONE
}

fn field(word: U256, at: usize, bits: usize) -> U256 {
    (word >> at) & mask(bits)
}

fn with(word: U256, at: usize, bits: usize, value: U256) -> U256 {
    word & !(mask(bits) << at) | (value & mask(bits)) << at
}

fn returned(result: ExecutionResult) -> Vec<U256> {
    let ExecutionResult::Success { output, .. } = result else { panic!("{result:?}") };
    output.data().chunks(32).map(U256::from_be_slice).collect()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/packed check"]
fn two_neighbors_change_and_the_others_stay() {
    let code = load_code("../tests/packed/formal/Witness.hex");
    let edges = [U256::ZERO, U256::MAX, mask(216), !mask(216), mask(248), !mask(248)];
    for seed in 0..200 {
        let key = random(5 * seed);
        let old = edges.get(seed as usize).copied().unwrap_or_else(|| random(5 * seed + 1));
        let (each, time) = (random(5 * seed + 2), random(5 * seed + 3));
        let mut world = World::new(&code);
        world.set_storage(TARGET, slot(key), old);

        let (result, _) = world.transact(SENDER, U256::ZERO, &encode("cross(uint256,uint256,uint256)", &[key, each, time]));

        assert!(returned(result).is_empty());
        let new = with(old, 56, 160, each.wrapping_sub(field(old, 56, 160)));
        let new = with(new, 216, 32, time.wrapping_sub(field(old, 216, 32)));
        assert_eq!(world.storage(TARGET).get(&slot(key)).copied().unwrap_or_default(), new, "seed {seed}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/packed check"]
fn an_upper_field_goes_to_the_bottom_of_another_word() {
    let code = load_code("../tests/packed/carry/formal/Witness.hex");
    for seed in 0..200 {
        let (from, to) = (random(4 * seed), if seed % 8 == 0 { random(4 * seed) } else { random(4 * seed + 1) });
        let mut world = World::new(&code);
        world.set_storage(TARGET, slot(to), random(4 * seed + 2));
        world.set_storage(TARGET, slot(from), random(4 * seed + 3));
        let word = |world: &World, key| world.storage(TARGET).get(&slot(key)).copied().unwrap_or_default();
        let (source, old) = (word(&world, from), word(&world, to));

        let (result, _) = world.transact(SENDER, U256::ZERO, &encode("carry(uint256,uint256)", &[from, to]));

        let rest = field(old, 56, 144);
        assert_eq!(returned(result), [rest, rest]);
        assert_eq!(word(&world, to), with(old, 0, 56, source >> 200), "seed {seed}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/packed check"]
fn no_ether_and_no_short_call_is_taken() {
    for (path, signature, words) in [
        ("../tests/packed/formal/Witness.hex", "cross(uint256,uint256,uint256)", 3),
        ("../tests/packed/carry/formal/Witness.hex", "carry(uint256,uint256)", 2),
    ] {
        let mut world = World::new(&load_code(path));
        world.fund(SENDER, n(1));
        let data = encode(signature, &vec![n(1); words]);

        for (value, data) in [(1, &data[..]), (0, &data[..data.len() - 1]), (0, &[1, 2, 3, 4][..])] {
            let (result, _) = world.transact(SENDER, n(value), data);

            assert!(matches!(&result, ExecutionResult::Revert { output, .. } if output.is_empty()), "{result:?}");
        }
        assert!(world.storage(TARGET).values().all(|w| w.is_zero()));
    }
}
