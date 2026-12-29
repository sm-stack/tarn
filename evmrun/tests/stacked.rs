//! The runtime of tests/stacked against the bytes that its source says: lists
//! with several words a turn, or none, that are handed over more than once and
//! lie open while a turn hashes, calls and logs. Run by `make -C tests/stacked
//! check`.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const ONE: Address = address!("000000000000000000000000000000000000beef");
const TWO: Address = address!("00000000000000000000000000000000cafe0000");
/// Logs its calldata and returns it, or reverts with it.
const ECHOES: &str = "365f5f37365fa0365ff3";
const REFUSES: &str = "365f5f37365ffd";
/// The same, without a log where it gets 36 bytes, and a revert where the last
/// of these is 13.
const ASKED: &str = "365f5f3736602414600e57365fa05b60233560f81c600d14601e57365ff35b365ffd";
const COUNTS: [u64; 5] = [0, 1, 2, 3, 40];

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn who(at: Address) -> U256 {
    U256::from_be_bytes(at.into_word().0)
}

fn words(xs: &[U256]) -> Vec<u8> {
    xs.iter().flat_map(|x| x.to_be_bytes::<32>()).collect()
}

/// Words of which none is 0, 5 or 7 and each is wider than an address.
fn items(count: u64) -> Vec<U256> {
    (0..count).map(|i| (n(i + 1) << 200) | n(i * i + 11)).collect()
}

fn world(one: &str, two: &str) -> World {
    let mut world = World::new(&load_code("../tests/stacked/formal/Witness.hex"));
    world.deploy(ONE, &from_hex(one));
    world.deploy(TWO, &from_hex(two));
    world.fund(SENDER, U256::MAX >> 1);
    world.fund(TARGET, n(1 << 40));
    world
}

/// The array first in the calldata, then `rest` and, after its tail, `behind`.
fn call(world: &mut World, signature: &str, xs: &[U256], rest: &[U256], behind: &[u8]) -> ExecutionResult {
    let head = 32 * (1 + rest.len() as u64);
    let data = [&keccak(signature.as_bytes())[..4], &words(&[n(head)]), &words(rest), &words(&[n(xs.len() as u64)]), &words(xs), behind].concat();
    world.transact(SENDER, U256::ZERO, &data).0
}

/// What each log has: who wrote it, its topics and its bytes.
type Logged = (Address, Vec<U256>, Vec<u8>);

fn logged(result: &ExecutionResult) -> Vec<Logged> {
    assert!(result.is_success(), "{result:?}");
    result.logs().iter().map(|l| (l.address, l.topics().iter().map(|t| (*t).into()).collect(), l.data.data.to_vec())).collect()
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
#[ignore = "requires the generated witness, run make -C tests/stacked check"]
fn five_words_a_turn_go_behind_two() {
    for count in COUNTS {
        let xs = items(count);
        let mut expected = vec![n(1), n(count)];
        for (i, x) in xs.iter().enumerate() {
            expected.extend([n(2), who(ONE), n(i as u64), *x, n(7)]);
        }

        let result = call(&mut world(ECHOES, ECHOES), "received(uint256[],address)", &xs, &[who(ONE)], &[]);

        assert_eq!(logged(&result), [(TARGET, vec![n(1)], words(&expected))], "{count}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/stacked check"]
fn one_list_goes_to_a_log_and_two_calls() {
    for count in COUNTS {
        let xs = items(count);
        let bytes = [words(&[n(count)]), words(&xs)].concat();

        let result = call(&mut world(ECHOES, ECHOES), "twice(uint256[],address,address)", &xs, &[who(ONE), who(TWO)], &[]);
        let first = call(&mut world(REFUSES, ECHOES), "twice(uint256[],address,address)", &xs, &[who(ONE), who(TWO)], &[]);
        let second = call(&mut world(ECHOES, REFUSES), "twice(uint256[],address,address)", &xs, &[who(ONE), who(TWO)], &[]);

        let to = |selector: &str| [from_hex(selector), bytes.clone()].concat();
        assert_eq!(logged(&result), [(TARGET, vec![n(1)], bytes.clone()), (ONE, vec![], to("01e4d72a")), (TWO, vec![], to("17b1f942"))], "{count}");
        assert_eq!((reverted(&first), reverted(&second)), (to("01e4d72a"), to("17b1f942")), "{count}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/stacked check"]
fn words_go_behind_a_list_and_an_error_ends_a_turn() {
    for count in COUNTS {
        let mut xs = items(count);
        let mut expected = vec![n(0x20), n(count + 2), n(2), n(3)];
        for x in &xs {
            expected.extend([n(1), n(5), who(SENDER), who(ONE), n(0), *x]);
        }
        expected.extend([1, 2, 3, 4, 0, 5].map(n));

        let result = call(&mut world(ECHOES, ECHOES), "executed(uint256[],address)", &xs, &[who(ONE)], &[]);

        assert_eq!(logged(&result), [(ONE, vec![], [from_hex("4ce34aa2"), words(&expected)].concat())], "{count}");
        if count > 0 {
            xs[count as usize - 1] = n(0);
            let result = call(&mut world(ECHOES, ECHOES), "executed(uint256[],address)", &xs, &[who(ONE)], &[]);
            assert_eq!(reverted(&result), [&keccak(b"Missing(uint256)")[..4], &words(&[n(count - 1)])].concat(), "{count}");
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/stacked check"]
fn a_zero_starts_the_list_anew() {
    for (xs, from) in [(vec![], 0), (vec![3], 0), (vec![0], 0), (vec![1, 2, 0, 4, 5], 2), (vec![0, 1, 0], 2), (vec![0, 0, 9], 1)] {
        let xs: Vec<U256> = xs.into_iter().map(n).collect();

        let result = call(&mut world(ECHOES, ECHOES), "since(uint256[])", &xs, &[], &[]);

        assert_eq!(logged(&result), [(TARGET, vec![n(1)], words(&xs[from..]))], "{xs:?}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/stacked check"]
fn a_turn_hashes_while_the_list_is_open() {
    for count in COUNTS {
        let xs = items(count);
        let hashes: Vec<u8> = xs.iter().flat_map(|x| keccak(&words(&[n(1), n(2), *x]))).collect();

        let result = call(&mut world(ECHOES, ECHOES), "digest(uint256[])", &xs, &[], &[]);

        assert_eq!(output(&result), keccak(&hashes), "{count}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/stacked check"]
fn a_turn_calls_and_logs_while_the_list_is_open() {
    for (callee, ok) in [(ASKED, 1), (REFUSES, 0)] {
        for count in COUNTS {
            let xs = items(count);
            let mut world = world(callee, ECHOES);

            let result = call(&mut world, "asked(uint256[],address)", &xs, &[who(ONE)], &[]);

            // The STATICCALL of a callee that refuses ends the first turn.
            if ok == 0 && count > 0 {
                assert_eq!(reverted(&result), [from_hex("01e4d72a"), words(&xs[..1])].concat());
                continue;
            }
            let mut expected = vec![];
            let mut out = vec![];
            for (i, x) in xs.iter().enumerate() {
                expected.push((ONE, vec![], words(&[*x, n(i as u64)])));
                expected.push((TARGET, vec![n(2), *x], words(&[n(i as u64)])));
                out.extend([n(ok), n(36)]);
            }
            expected.push((TARGET, vec![n(1)], words(&out)));
            assert_eq!(logged(&result), expected, "{count}");
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/stacked check"]
fn a_failed_call_in_a_later_turn_ends_the_method() {
    let mut xs = items(3);
    xs[2] = n(13);
    let mut world = world(ASKED, ECHOES);

    let result = call(&mut world, "asked(uint256[],address)", &xs, &[who(ONE)], &[]);

    assert_eq!(reverted(&result), [from_hex("01e4d72a"), words(&[n(13)])].concat());
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/stacked check"]
fn turns_add_no_word_one_or_two() {
    let cases: [&[u64]; 9] = [&[], &[0], &[2], &[3], &[7], &[2, 3, 0, 4], &[2, 5, 3], &[1, 7, 2], &[4, 5, 5, 6, 1, 7, 5]];
    for xs in cases {
        let (mut sum, mut out) = (0, vec![]);
        for (i, &x) in xs.iter().enumerate() {
            sum += x;
            match x {
                0 => {}
                5 => out.clear(),
                7 => {
                    out.extend([7, sum]);
                    break;
                }
                x if x % 2 == 0 => out.extend([i as u64, x]),
                x => out.push(x),
            }
        }
        out.insert(0, sum);

        let result = call(&mut world(ECHOES, ECHOES), "mixed(uint256[])", &xs.iter().map(|x| n(*x)).collect::<Vec<_>>(), &[], &[]);

        assert_eq!(output(&result), words(&out.into_iter().map(n).collect::<Vec<_>>()), "{xs:?}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/stacked check"]
fn bytes_go_behind_a_list() {
    for count in COUNTS {
        for len in [0, 1, 31, 32, 33, 100] {
            let xs = items(count);
            let bytes: Vec<u8> = (0..len).map(|i| i as u8 ^ 0xa5).collect();
            let at_ = 64 + 32 * (1 + count);
            let mut expected = vec![n(count)];
            for (i, x) in xs.iter().enumerate() {
                expected.extend([*x, n(i as u64)]);
            }
            let mut tail = [words(&[n(len as u64)]), bytes.clone()].concat();
            tail.resize(tail.len().next_multiple_of(32), 0);

            let result = call(&mut world(ECHOES, ECHOES), "behind(uint256[],bytes)", &xs, &[n(at_)], &tail);

            assert_eq!(logged(&result), [(TARGET, vec![n(1)], [words(&expected), bytes].concat())], "{count} {len}");
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/stacked check"]
fn the_reply_of_the_one_that_did_it_goes_back() {
    for count in COUNTS {
        let xs = items(count);
        let bytes = [words(&[n(count)]), words(&xs)].concat();
        let ask = |one, two| call(&mut world(one, two), "either(uint256[],address,address)", &xs, &[who(ONE), who(TWO)], &[]);

        let (first, second, none) = (ask(ECHOES, REFUSES), ask(REFUSES, ECHOES), ask(REFUSES, REFUSES));

        assert_eq!((output(&first), logged(&first)), (bytes.clone(), vec![(ONE, vec![], bytes.clone())]), "{count}");
        assert_eq!((output(&second), logged(&second)), (bytes.clone(), vec![(TWO, vec![], bytes.clone())]), "{count}");
        assert_eq!(reverted(&none), bytes, "{count}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/stacked check"]
fn a_turn_hashes_sends_and_logs_bytes_of_any_length() {
    for count in COUNTS {
        for len in [0, 1, 31, 32, 33, 100] {
            let xs = items(count);
            let bytes: Vec<u8> = (0..len).map(|i| i as u8 ^ 0xa5).collect();
            let mut tail = [words(&[n(len as u64)]), bytes.clone()].concat();
            tail.resize(tail.len().next_multiple_of(32), 0);
            let (mut hashes, mut expected) = (vec![], vec![]);
            for (i, x) in xs.iter().enumerate() {
                let hash = keccak(&[words(&[*x, n(i as u64)]), bytes.clone()].concat());
                let sent = [&hash[..], &bytes].concat();
                expected.push((ONE, vec![], sent.clone()));
                expected.push((TARGET, vec![n(2)], [words(&[n(sent.len() as u64)]), sent].concat()));
                hashes.extend(hash);
            }

            let result = call(&mut world(ECHOES, ECHOES), "noted(uint256[],address,bytes)", &xs, &[who(ONE), n(96 + 32 * (1 + count))], &tail);

            assert_eq!((output(&result), logged(&result)), (keccak(&hashes).to_vec(), expected), "{count} {len}");
        }
    }
}

/// Two words a turn behind the number of them, as `answered` and `changed`
/// write them.
fn numbered(xs: &[U256]) -> Vec<U256> {
    std::iter::once(n(xs.len() as u64)).chain(xs.iter().zip(0..).flat_map(|(x, i)| [*x, n(i)])).collect()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/stacked check"]
fn an_answer_is_read_after_the_list() {
    // Nothing, and the first word of what it got.
    for (callee, answers) in [("00", false), (ECHOES, true)] {
        for count in COUNTS {
            let xs = items(count);
            let mut world = world(callee, ECHOES);

            let result = call(&mut world, "answered(uint256[],address)", &xs, &[who(ONE)], &[]);

            let expected = if answers { vec![(ONE, vec![], words(&numbered(&xs)))] } else { vec![] };
            assert_eq!(logged(&result), expected, "{count}");
            assert_eq!(stored(&world, 1), n(if answers { count } else { 0 }));
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/stacked check"]
fn a_word_changes_after_the_log() {
    for count in COUNTS {
        for more in [0, 1] {
            let xs = items(count);
            let mut world = world(ECHOES, ECHOES);

            let result = call(&mut world, "changed(uint256[],bool)", &xs, &[n(more)], &[]);

            assert_eq!(logged(&result), [(TARGET, vec![n(1)], words(&numbered(&xs)))], "{count}");
            assert_eq!((stored(&world, 1), stored(&world, 3)), (n(7 + more), n(4 * more)));
        }
    }
}
