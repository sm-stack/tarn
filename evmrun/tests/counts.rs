//! The runtime of tests/counts against what its source says: loops whose count
//! is made from a length. Run by `make -C tests/counts check`.
use evmrun::{keccak, load_code, World};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const COUNTS: [u64; 9] = [0, 1, 2, 3, 4, 7, 8, 33, 64];

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn words(xs: &[U256]) -> Vec<u8> {
    xs.iter().flat_map(|x| x.to_be_bytes::<32>()).collect()
}

/// Words that are all different.
fn items(count: u64) -> Vec<U256> {
    (0..count).map(|i| U256::from_be_bytes(keccak(&words(&[n(i)])))).collect()
}

/// A call whose arguments are arrays, of words or of bytes, as head and tail.
fn call(signature: &str, arrays: &[(u64, Vec<u8>)]) -> ExecutionResult {
    let mut head = Vec::new();
    let mut tail = Vec::new();
    for (len, body) in arrays {
        head.push(n((32 * arrays.len() + tail.len()) as u64));
        tail.extend(words(&[n(*len)]));
        tail.extend(body);
        tail.resize(tail.len().next_multiple_of(32), 0);
    }
    let data = [&keccak(signature.as_bytes())[..4], &words(&head), &tail].concat();
    transact(&data)
}

fn transact(data: &[u8]) -> ExecutionResult {
    let mut world = World::new(&load_code("../tests/counts/formal/Witness.hex"));
    world.fund(SENDER, U256::MAX >> 1);
    world.transact(SENDER, U256::ZERO, data).0
}

fn array(xs: &[U256]) -> (u64, Vec<u8>) {
    (xs.len() as u64, words(xs))
}

fn output(result: &ExecutionResult) -> Vec<u8> {
    let ExecutionResult::Success { output, .. } = result else { panic!("{result:?}") };
    output.data().to_vec()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/counts check"]
fn a_word_that_is_there_twice_is_found() {
    for count in COUNTS {
        let once = items(count);
        // Words that all start from the same slot.
        let crowded: Vec<_> = (0..count).map(|i| n(i) << 200).collect();
        for xs in [once, crowded] {
            let apart = call("twice(uint256[])", &[array(&xs)]);
            assert_eq!(output(&apart), words(&[n(0)]), "{count}");

            for i in 0..xs.len().min(5) {
                let again = [&xs[..], &xs[i..=i]].concat();

                let result = call("twice(uint256[])", &[array(&again)]);

                assert_eq!(output(&result), words(&[n(1)]), "{count} {i}");
            }
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/counts check"]
fn three_bytes_go_to_each_word() {
    for count in COUNTS {
        let bytes: Vec<u8> = (0..count).map(|i| i as u8 + 1).collect();
        let groups: Vec<_> = bytes.chunks(3).map(|c| {
            let at = |i| c.get(i).copied().unwrap_or(0) as u64;
            n(at(0) << 16 | at(1) << 8 | at(2))
        }).collect();

        let result = call("groups(bytes)", &[(count, bytes)]);

        assert_eq!(output(&result), [words(&[n(32), n(groups.len() as u64)]), words(&groups)].concat(), "{count}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/counts check"]
fn lists_of_a_sum_a_product_and_half_a_length_are_hashed() {
    for count in COUNTS {
        for more in [0, 1, 5] {
            let (xs, ys) = (items(count), items(more));
            let joined = [&xs[..], &ys, &(0..3 * count).map(n).collect::<Vec<_>>()].concat();

            let result = call("joined(uint256[],uint256[])", &[array(&xs), array(&ys)]);

            assert_eq!(output(&result), keccak(&words(&joined)), "{count} {more}");
        }

        let xs = items(count);
        let halves: Vec<_> = (0..count).flat_map(|i| {
            xs[..count as usize / 2].iter().map(move |x| x.wrapping_add(n(i)))
        }).collect();

        let result = call("halves(uint256[])", &[array(&xs)]);

        assert_eq!(output(&result), keccak(&words(&halves)), "{count}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/counts check"]
fn the_bits_of_any_word_say_how_many() {
    let selector = keccak(b"bits(uint256)");
    for x in [U256::ZERO, n(1), n(63), n(64), n(1279), U256::from(5) << 250, U256::MAX] {
        let low = (0..(x & n(63)).to::<u64>()).map(n);
        let high = (0..(x >> 250usize).to::<u64>()).map(|i| n(100 + i));
        let left = (0..(x % n(10)).to::<u64>()).map(|i| n(200 + i));
        let list: Vec<_> = low.chain(high).chain(left).collect();

        let result = transact(&[&selector[..4], &words(&[x])].concat());

        assert_eq!(output(&result), keccak(&words(&list)), "{x}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/counts check"]
fn a_count_above_the_length_reverts() {
    let list = |xs: &[u64]| {
        let size = xs.len() as u64;
        let turns = xs.iter().flat_map(|x| (0..*x).chain((0..size - 2).map(|j| 100 + j)));
        turns.map(n).collect::<Vec<_>>()
    };
    let part = |xs: &[u64]| call("part(uint256[])", &[array(&xs.iter().map(|x| n(*x)).collect::<Vec<_>>())]);

    for xs in [&[2, 0][..], &[1, 2, 3], &[0, 0, 0, 0]] {
        assert_eq!(output(&part(xs)), keccak(&words(&list(xs))), "{xs:?}");
    }
    assert_eq!(output(&part(&[])), keccak(&[]));
    // One more than there are, and one element where two are asked for.
    for xs in [&[2, 3][..], &[1], &[0]] {
        assert!(matches!(part(xs), ExecutionResult::Revert { .. }), "{xs:?}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/counts check"]
fn a_test_before_the_list_bounds_its_count() {
    let ask = |signature: &str, xs: &[U256]| transact(&[&keccak(signature.as_bytes())[..4], &words(xs)].concat());
    let hashed = |list: Vec<u64>| keccak(&words(&list.into_iter().map(n).collect::<Vec<_>>()));
    let high = U256::MAX << 32;
    for count in COUNTS {
        let masked = hashed((0..count).map(|i| 32 * i).collect());
        let supplied = hashed((0..count).map(|i| i + 3).collect());
        let between = hashed((0..count).map(|i| i + 2).collect());
        // The least that passes, more than that, and bits that the mask drops.
        for a in [n(count), n(u32::MAX as u64), high | n(count)] {
            assert_eq!(output(&ask("masked(uint256,uint256)", &[a, n(count)])), masked, "{a} {count}");
            assert_eq!(output(&ask("supplied(uint256,uint256)", &[a, n(count)])), supplied, "{a} {count}");
        }
        for b in [count, count + 9] {
            let c = n(b + 1) << 224;
            assert_eq!(output(&ask("between(uint256,uint256,uint256)", &[n(count), n(b), c])), between, "{b} {count}");
        }
        // One less, and a word that is large in the bits that are dropped alone.
        for (a, total) in [(n(count), n(count + 1)), (high, n(count + 1)), (U256::MAX, n(1) << 32), (U256::MAX, high)] {
            for signature in ["masked(uint256,uint256)", "supplied(uint256,uint256)"] {
                assert!(matches!(ask(signature, &[a, total]), ExecutionResult::Revert { .. }), "{signature} {a} {total}");
            }
        }
        for (a, b, c) in [(n(count + 1), n(count), U256::MAX), (n(count), n(count), n(count) << 224), (U256::MAX, U256::MAX, U256::MAX)] {
            let result = ask("between(uint256,uint256,uint256)", &[a, b, c]);
            assert!(matches!(result, ExecutionResult::Revert { .. }), "{a} {b} {c}");
        }
    }
}
