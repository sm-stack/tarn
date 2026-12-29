//! The runtime of tests/pair against the bytes that its source says: loops
//! whose turns write two lists, one on the other in memory. Run by `make -C
//! tests/pair check`.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const ONE: Address = address!("000000000000000000000000000000000000beef");
/// Logs its calldata and returns it, or reverts with it.
const ECHOES: &str = "365f5f37365fa0365ff3";
const REFUSES: &str = "365f5f37365ffd";
/// The same, but where it gets 32 bytes it returns them without a log, or
/// reverts with them if the word is 13.
const ASKED: &str = "365f5f3736602014600e57365fa05b5f35600d14601a57365ff35b365ffd";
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

fn hash(xs: &[U256]) -> U256 {
    U256::from_be_bytes(keccak(&words(xs)))
}

/// Words of which none is 1, 5 or 7 and each is wider than an address.
fn items(count: u64) -> Vec<U256> {
    (0..count).map(|i| (n(i + 1) << 200) | n(i * i + 11)).collect()
}

fn world(callee: &str) -> World {
    let mut world = World::new(&load_code("../tests/pair/formal/Witness.hex"));
    world.deploy(ONE, &from_hex(callee));
    world.fund(SENDER, U256::MAX >> 1);
    world
}

/// The array first in the calldata and then `rest`.
fn call(world: &mut World, signature: &str, xs: &[U256], rest: &[U256]) -> ExecutionResult {
    let head = 32 * (1 + rest.len() as u64);
    let data = [&keccak(signature.as_bytes())[..4], &words(&[n(head)]), &words(rest), &words(&[n(xs.len() as u64)]), &words(xs)].concat();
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
#[ignore = "requires the generated witness, run make -C tests/pair check"]
fn each_list_goes_to_a_log() {
    for count in COUNTS {
        let xs = items(count);
        let mut out = vec![n(count)];
        for (i, x) in xs.iter().enumerate() {
            out.extend([*x, n(i as u64)]);
        }

        let result = call(&mut world(ECHOES), "both(uint256[])", &xs, &[]);

        assert_eq!(logged(&result), [(TARGET, vec![n(1)], words(&out)), (TARGET, vec![n(2)], words(&xs))], "{count}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pair check"]
fn the_second_list_goes_first() {
    for count in COUNTS {
        let xs = items(count);
        let (mut out, mut other) = (vec![], vec![n(7), n(count)]);
        for (i, x) in xs.iter().enumerate() {
            out.extend([*x, n(i as u64), who(ONE)]);
            other.push(hash(&[*x, n(i as u64)]));
        }

        let result = call(&mut world(ECHOES), "swapped(uint256[],address)", &xs, &[who(ONE)]);

        assert_eq!(output(&result), [words(&[hash(&other), n(0x40), n(count)]), words(&out)].concat(), "{count}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pair check"]
fn turns_add_other_numbers_of_words() {
    let cases: [&[u64]; 12] = [
        &[],
        &[0],
        &[2],
        &[3],
        &[5],
        &[7],
        &[2, 3, 0, 4],
        &[2, 5, 3, 6],
        &[1, 7, 2],
        &[3, 3, 3, 3, 3, 3],
        &[9, 2, 5, 11, 4, 5, 8, 13],
        &[4, 5, 5, 6, 1, 7, 5],
    ];
    for xs in cases {
        let (mut sum, mut odd, mut out, mut other) = (0, 0, vec![], vec![]);
        for (i, &x) in xs.iter().enumerate() {
            sum += x;
            match x {
                0 => {}
                5 => {
                    out.clear();
                    other.push(i as u64);
                }
                7 => {
                    out.push(7);
                    other.extend([sum, 7]);
                    break;
                }
                x if x % 2 == 0 => out.extend([i as u64, x]),
                x => {
                    odd = 1;
                    other.extend([x, i as u64, sum]);
                }
            }
        }
        other.insert(0, sum);
        let all = |xs: Vec<u64>| words(&xs.into_iter().map(n).collect::<Vec<_>>());

        let result = call(&mut world(ECHOES), "mixed(uint256[])", &xs.iter().map(|x| n(*x)).collect::<Vec<_>>(), &[]);

        assert_eq!((logged(&result), output(&result)), (vec![(TARGET, vec![n(1), n(odd)], all(out))], all(other)), "{xs:?}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pair check"]
fn a_turn_calls_and_logs_on_both_lists() {
    for count in COUNTS {
        let mut xs = items(count);
        if count > 1 {
            xs[1] = n(13);
        }
        let (mut out, mut other, mut expected) = (vec![], vec![n(0x20), n(count)], vec![]);
        for (i, x) in xs.iter().enumerate() {
            let i = n(i as u64);
            out.extend([*x, i]);
            expected.push((ONE, vec![], [from_hex("01e4d72a"), words(&[i]), words(&out)].concat()));
            expected.push((TARGET, vec![n(3)], words(&[i])));
            other.extend([n((*x != n(13)) as u64), n(32)]);
        }
        expected.push((TARGET, vec![n(1)], words(&out)));
        expected.push((ONE, vec![], [from_hex("4ce34aa2"), words(&other)].concat()));

        let result = call(&mut world(ASKED), "asked(uint256[],address)", &xs, &[who(ONE)]);

        assert_eq!(logged(&result), expected, "{count}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pair check"]
fn an_error_ends_a_turn() {
    let mut xs = items(3);
    xs[2] = n(1);

    let odd = call(&mut world(ASKED), "asked(uint256[],address)", &xs, &[who(ONE)]);
    let refused = call(&mut world(REFUSES), "asked(uint256[],address)", &xs, &[who(ONE)]);

    assert_eq!(reverted(&odd), [&keccak(b"Odd(uint256)")[..4], &words(&[n(2)])].concat());
    assert_eq!(reverted(&refused), [from_hex("01e4d72a"), words(&[n(0), xs[0], n(0)])].concat());
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pair check"]
fn paths_meet_after_the_loop() {
    for count in COUNTS {
        for skip in [0, 1] {
            let xs = items(count);
            let hashes: Vec<U256> = xs.iter().map(|x| hash(&[n(1), *x])).collect();
            let mut out = vec![n(count)];
            for x in &xs {
                out.extend([n(2), who(ONE), *x]);
            }
            let mut world = world(ECHOES);

            let result = call(&mut world, "after(uint256[],address,bool)", &xs, &[who(ONE), n(skip)]);

            let mut expected = vec![(TARGET, vec![hash(&hashes)], words(&out))];
            if skip == 0 {
                expected.push((ONE, vec![], words(&[hash(&hashes)])));
            }
            assert_eq!(logged(&result), expected, "{count} {skip}");
            assert_eq!((stored(&world, 0), stored(&world, 1)), (n(count), if skip == 1 { hash(&hashes) } else { n(0) }));
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pair check"]
fn an_answer_is_read_after_both_lists() {
    // Nothing, the first word of what it got, and 5.
    for (callee, word) in [("00", None), (ECHOES, Some(true)), ("600560005260206000f3", Some(false))] {
        for count in COUNTS {
            let xs = items(count);
            let index: Vec<U256> = (0..count).map(n).collect();
            let mut out = vec![n(count)];
            for (i, x) in xs.iter().enumerate() {
                out.extend([*x, n(i as u64)]);
            }
            let mut world = world(callee);

            let result = call(&mut world, "answered(uint256[],address)", &xs, &[who(ONE)]);

            if word == Some(false) {
                assert_eq!(reverted(&result), [&keccak(b"Odd(uint256)")[..4], &words(&[n(5)])].concat());
                continue;
            }
            let mut expected = vec![(TARGET, vec![n(1)], words(&index))];
            expected.extend(word.map(|_| (ONE, vec![], words(&out))));
            assert_eq!(logged(&result), expected, "{count}");
            assert_eq!(stored(&world, 1), n(if word.is_some() { count } else { 0 }));
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pair check"]
fn a_word_changes_after_both_logs() {
    for count in COUNTS {
        for more in [0, 1] {
            let xs = items(count);
            let index: Vec<U256> = (0..count).map(n).collect();
            let other: Vec<U256> = std::iter::once(n(count)).chain(xs.iter().flat_map(|x| [*x, *x])).collect();
            let mut world = world(ECHOES);

            let result = call(&mut world, "changed(uint256[],bool)", &xs, &[n(more)]);

            assert_eq!(logged(&result), [(TARGET, vec![n(2)], words(&other)), (TARGET, vec![n(1)], words(&index))], "{count}");
            assert_eq!((stored(&world, 1), stored(&world, 3)), (n(7 + more), n(4 * more)));
        }
    }
}
