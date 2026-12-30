//! The runtime of tests/memtable against what its source says: tables in memory
//! that loops make, read and write by an index. Run by `make -C tests/memtable
//! check`.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const COUNTS: [u64; 8] = [0, 1, 2, 3, 4, 7, 40, 129];

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn words(xs: &[U256]) -> Vec<u8> {
    xs.iter().flat_map(|x| x.to_be_bytes::<32>()).collect()
}

/// The data of `Panic(0x32)`: an index is out of range.
fn outside() -> Vec<u8> {
    [&from_hex("4e487b71")[..], &words(&[n(0x32)])].concat()
}

/// Words in no order, some of them equal and one the largest there is.
fn items(count: u64, seed: u64) -> Vec<U256> {
    (0..count).map(|i| match i % 7 {
        5 => U256::MAX,
        3 => n(9),
        _ => U256::from_be_bytes(keccak(&words(&[n(i), n(seed)]))),
    }).collect()
}

fn account(i: u64) -> Address {
    Address::from_word(n(0xbeef00 + i).into())
}

fn world() -> World {
    let mut world = World::new(&load_code("../tests/memtable/formal/Witness.hex"));
    world.fund(SENDER, U256::MAX >> 1);
    world
}

enum Arg<'a> {
    Word(U256),
    Array(&'a [U256]),
}

fn call(world: &mut World, signature: &str, args: &[Arg]) -> ExecutionResult {
    let mut head = Vec::new();
    let mut tail = Vec::new();
    for arg in args {
        match arg {
            Arg::Word(x) => head.push(*x),
            Arg::Array(xs) => {
                head.push(n(32 * (args.len() + tail.len()) as u64));
                tail.push(n(xs.len() as u64));
                tail.extend(*xs);
            }
        }
    }
    let data = [&keccak(signature.as_bytes())[..4], &words(&head), &words(&tail)].concat();
    world.transact(SENDER, U256::ZERO, &data).0
}

fn stored(world: &World, slot: u64) -> U256 {
    world.storage(TARGET).get(&n(slot)).copied().unwrap_or_default()
}

fn output(result: &ExecutionResult) -> Vec<u8> {
    let ExecutionResult::Success { output, .. } = result else { panic!("{result:?}") };
    output.data().to_vec()
}

fn reverted(result: &ExecutionResult) -> Vec<u8> {
    let ExecutionResult::Revert { output, .. } = result else { panic!("{result:?}") };
    output.to_vec()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/memtable check"]
fn both_sorts_give_the_words_in_order() {
    for signature in ["sort(uint256[])", "heap(uint256[])"] {
        for count in COUNTS {
            for seed in 0..4 {
                let xs = items(count, seed);
                let mut sorted = xs.clone();
                sorted.sort();

                let result = call(&mut world(), signature, &[Arg::Array(&xs)]);

                assert_eq!(output(&result), [words(&[n(32), n(count)]), words(&sorted)].concat(), "{signature} {count}");
            }
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/memtable check"]
fn amounts_come_together_by_their_key() {
    let mut world = world();

    let result = call(&mut world, "tally(uint256,uint256[],uint256[])",
        &[Arg::Word(n(5)), Arg::Array(&[n(4), n(1), n(4), n(0)]), Arg::Array(&[n(10), n(7), n(30), n(0)])]);

    let logs: Vec<_> = result.logs().iter().map(|l| (l.topics().to_vec(), l.data.data.to_vec())).collect();
    assert_eq!(logs, [(vec![n(1).into()], words(&[n(7)])), (vec![n(4).into()], words(&[n(40)]))]);
    assert_eq!(stored(&world, 0), n(4));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/memtable check"]
fn a_key_past_the_end_and_a_sum_that_overflows_panic() {
    let tally = |keys: &[U256], amounts: &[U256]| {
        call(&mut world(), "tally(uint256,uint256[],uint256[])", &[Arg::Word(n(2)), Arg::Array(keys), Arg::Array(amounts)])
    };

    let past = tally(&[n(1), n(2)], &[n(1), n(1)]);
    let far = tally(&[U256::from(1) << 251], &[n(1)]);
    let over = tally(&[n(1), n(1)], &[U256::MAX, n(1)]);

    assert_eq!(reverted(&past), outside());
    assert_eq!(reverted(&far), outside());
    assert_eq!(reverted(&over), [&from_hex("4e487b71")[..], &words(&[n(0x11)])].concat());
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/memtable check"]
fn a_word_that_comes_twice_is_named() {
    let xs: Vec<U256> = (0..20).map(|i| n(i * i + 3)).collect();
    let mut twice = xs.clone();
    twice[17] = xs[2];
    let mut first = world();

    let good = call(&mut first, "distinct(uint256[])", &[Arg::Array(&xs)]);
    let bad = call(&mut world(), "distinct(uint256[])", &[Arg::Array(&twice)]);

    assert_eq!(output(&good), keccak(&words(&xs)));
    assert_eq!(stored(&first, 1), U256::from_be_bytes(keccak(&words(&xs))));
    assert_eq!(reverted(&bad), [&keccak(b"Taken(uint256)")[..4], &words(&[xs[2]])].concat());
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/memtable check"]
fn places_that_the_source_names_are_tested_too() {
    let run = |xs: &[U256]| call(&mut world(), "ends(uint256[])", &[Arg::Array(xs)]);

    assert_eq!(output(&run(&[n(5), n(6), n(7)])), words(&[n(6), n(7), n(3)]));
    assert_eq!(output(&run(&[n(5), n(6)])), words(&[n(6), n(5), n(2)]));
    assert_eq!(reverted(&run(&[n(5)])), outside());
    assert_eq!(reverted(&run(&[])), outside());
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/memtable check"]
fn each_account_is_paid_its_sum_once() {
    let to: Vec<U256> = (0..4).map(|i| U256::from_be_bytes(account(i).into_word().0)).collect();
    let args = [Arg::Array(&to), Arg::Array(&[n(3), n(0), n(3), n(1)]), Arg::Array(&[n(5), n(2), n(6), n(1)])];
    let mut good = world();
    good.fund(TARGET, n(100));
    let mut poor = world();
    poor.fund(TARGET, n(3));

    let paid = call(&mut good, "pay(address[],uint256[],uint256[])", &args);
    let again = call(&mut good, "pay(address[],uint256[],uint256[])", &args);
    let short = call(&mut poor, "pay(address[],uint256[],uint256[])", &args);

    assert!(paid.is_success() && again.is_success(), "{paid:?} {again:?}");
    assert_eq!([0, 1, 2, 3].map(|i| good.balance(account(i))), [n(4), n(2), n(0), n(22)]);
    assert_eq!(good.balance(TARGET), n(100 - 28));
    assert_eq!(reverted(&short), [&keccak(b"Short(uint256)")[..4], &words(&[n(3)])].concat());
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/memtable check"]
fn a_turn_that_leaves_adds_nothing() {
    let run = |xs: &[U256], stop: u64| {
        let mut world = world();
        let result = call(&mut world, "least(uint256[],uint256)", &[Arg::Array(xs), Arg::Word(n(stop))]);
        (result, stored(&world, 0), stored(&world, 1))
    };
    let xs = [n(8), n(3), n(5), n(1), n(9)];

    let (found, sum, kept) = run(&xs, 1);
    let (none, all, not) = run(&xs, 77);
    let (empty, ..) = run(&xs, 8);

    assert_eq!((output(&found), sum, kept), (words(&[n(3)]), n(16), n(3)));
    assert_eq!((output(&none), all, not), (words(&[n(1)]), n(26), n(0)));
    assert_eq!(output(&empty), words(&[U256::MAX]));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/memtable check"]
fn an_answer_goes_into_the_table_and_is_asked_for_again() {
    // Answers with the first word of the calldata and one, and with 31 bytes.
    let next = from_hex("5f356001015f5260205ff3");
    let short = from_hex("601f5ff3");
    let run = |code: &[u8], keys: &[U256]| {
        let mut world = world();
        world.deploy(account(0), code);
        call(&mut world, "quotes(address,uint256[])", &[Arg::Word(U256::from_be_bytes(account(0).into_word().0)), Arg::Array(keys)])
    };

    for count in COUNTS {
        let keys = items(count, 3);
        let twice: Vec<U256> = keys.iter().map(|k| k.wrapping_add(n(2))).collect();
        assert_eq!(output(&run(&next, &keys)), [words(&[n(32), n(count)]), words(&twice)].concat(), "{count}");
    }
    assert!(!run(&short, &[n(1)]).is_success());
    assert_eq!(output(&run(&short, &[])), words(&[n(32), n(0)]));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/memtable check"]
fn a_write_under_two_lists_preserves_their_bytes() {
    let signature = "snapshots(uint256[],uint256)";
    let replacement = U256::MAX;
    for count in COUNTS {
        let xs = items(count, 1);
        let args = [Arg::Array(&xs), Arg::Word(replacement)];

        let mut world = world();
        let result = call(&mut world, signature, &args);

        if count == 0 {
            assert_eq!(reverted(&result), outside());
            continue;
        }
        let mut expected = vec![n(32), n(128 * count), replacement];
        expected.extend_from_slice(&xs[1..]);
        expected.extend_from_slice(&xs);
        assert_eq!(stored(&world, 0), U256::from_be_bytes(keccak(&words(&expected[2..]))));
        for (i, &x) in xs.iter().enumerate() {
            expected.extend([n(i as u64), x]);
        }
        assert_eq!(output(&result), words(&expected), "{count}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/memtable check"]
fn a_temporary_suffix_preserves_both_children_and_the_original_extent() {
    for count in COUNTS {
        let xs = items(count, 4);
        let mut world = world();
        let result = call(&mut world, "overlap(uint256[])", &[Arg::Array(&xs)]);

        let mut extended = xs.clone();
        extended.extend([n(7), n(8)]);
        assert_eq!(stored(&world, 0), U256::from_be_bytes(keccak(&words(&extended))));
        assert_eq!(stored(&world, 1), U256::from_be_bytes(keccak(&words(&xs))));
        let mut expected = xs;
        if let Some(first) = expected.first_mut() {
            *first = U256::ZERO;
        }
        expected.extend((0..count).map(n));
        assert_eq!(output(&result), keccak(&words(&expected)), "{count}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/memtable check"]
fn tidy_keeps_the_store_on_the_arm_that_returns_the_list() {
    let code = load_code("../tests/memtable/tidy/formal/Witness.hex");
    let xs = [n(4), n(7)];
    for (signature, left) in [("left(uint256[],uint256)", true), ("right(uint256[],uint256)", false)] {
        for k in [7, 8] {
            let mut world = World::new(&code);
            world.fund(SENDER, U256::MAX >> 1);
            let result = call(&mut world, signature, &[Arg::Array(&xs), Arg::Word(n(k))]);

            let handover = (k < 8) == left;
            assert_eq!(stored(&world, 0), if handover { n(k) } else { n(0) });
            assert_eq!(output(&result), if handover { words(&[n(32), n(2), n(4), n(7)]) } else { words(&[n(32), n(0)]) });
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/memtable check"]
fn equal_indices_keep_the_table_check_and_address_together() {
    let mut world = World::new(&load_code("../tests/memtable/tidy/formal/Witness.hex"));
    world.fund(SENDER, U256::MAX >> 1);
    let xs = [n(4), n(7)];
    let mut replace = |x, y| call(&mut world, "replace(uint256[],uint256,uint256)",
        &[Arg::Array(&xs), Arg::Word(n(x)), Arg::Word(n(y))]);

    assert_eq!(output(&replace(1, 1)), words(&[n(32), n(2), n(4), n(8)]));
    assert_eq!(reverted(&replace(2, 2)), outside());
    assert!(reverted(&replace(0, 1)).is_empty());
}
