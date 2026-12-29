//! The runtime of tests/lists against the bytes that its source says: lists
//! that are open while another loop runs, in a turn or after it. Run by `make
//! -C tests/lists check`.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const ONE: Address = address!("000000000000000000000000000000000000beef");
/// Logs its calldata and returns it, or reverts with it.
const ECHOES: &str = "365f5f37365fa0365ff3";
const REFUSES: &str = "365f5f37365ffd";
const COUNTS: [u64; 5] = [0, 1, 2, 3, 17];

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn words(xs: &[U256]) -> Vec<u8> {
    xs.iter().flat_map(|x| x.to_be_bytes::<32>()).collect()
}

fn hash(xs: &[U256]) -> U256 {
    U256::from_be_bytes(keccak(&words(xs)))
}

/// Words of which none is 0 or 5.
fn items(count: u64, seed: u64) -> Vec<U256> {
    (0..count).map(|i| (n(i + seed) << 200) | n(i * i + 11)).collect()
}

fn world(callee: &str) -> World {
    let mut world = World::new(&load_code("../tests/lists/formal/Witness.hex"));
    world.deploy(ONE, &from_hex(callee));
    world.fund(SENDER, U256::MAX >> 1);
    world
}

/// The arrays first in the calldata and then `rest`.
fn call(world: &mut World, signature: &str, arrays: &[&[U256]], rest: &[U256]) -> ExecutionResult {
    let mut at = 32 * (arrays.len() + rest.len()) as u64;
    let (mut head, mut tail) = (vec![], vec![]);
    for xs in arrays {
        head.push(n(at));
        tail.push(n(xs.len() as u64));
        tail.extend_from_slice(xs);
        at += 32 * (1 + xs.len() as u64);
    }
    head.extend_from_slice(rest);
    let data = [&keccak(signature.as_bytes())[..4], &words(&head), &words(&tail)].concat();
    world.transact(SENDER, U256::ZERO, &data).0
}

/// What each log has: who wrote it, its topics and its bytes.
type Logged = (Address, Vec<U256>, Vec<u8>);

fn logged(result: &ExecutionResult) -> Vec<Logged> {
    assert!(result.is_success(), "{result:?}");
    result.logs().iter().map(|l| (l.address, l.topics().iter().map(|t| (*t).into()).collect(), l.data.data.to_vec())).collect()
}

fn output(result: &ExecutionResult) -> Vec<u8> {
    let ExecutionResult::Success { output, .. } = result else { panic!("{result:?}") };
    output.data().to_vec()
}

fn reverted(result: &ExecutionResult) -> Vec<u8> {
    let ExecutionResult::Revert { output, .. } = result else { panic!("{result:?}") };
    output.to_vec()
}

/// 100, 110, 120 and on, stored by the contract itself.
fn with_times(count: u64) -> (World, Vec<U256>) {
    let mut world = world(ECHOES);
    let times: Vec<U256> = (0..count).map(|i| n(100 + 10 * i)).collect();
    assert!(call(&mut world, "set(uint256[])", &[&times], &[]).is_success());
    (world, times)
}

fn first(times: &[U256], t: U256) -> U256 {
    n(times.iter().position(|x| *x >= t).unwrap_or(times.len()) as u64)
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/lists check"]
fn a_turn_searches_and_then_adds() {
    let (mut world, times) = with_times(37);
    let cases: [&[u64]; 5] = [&[], &[100], &[0, 460], &[101, 455, 230, 230, 109], &[460, 459, 451, 450, 449, 101, 100, 99, 300, 310, 305]];
    for ago in cases {
        let ago: Vec<U256> = ago.iter().map(|x| n(*x)).collect();
        let found: Vec<U256> = ago.iter().map(|t| first(&times, *t)).collect();
        let at: Vec<U256> = found.iter().map(|i| times[i.to::<usize>()]).collect();
        let count = n(ago.len() as u64);

        let one = call(&mut world, "observe(uint256[],uint256)", &[&ago], &[n(37)]);
        let both = call(&mut world, "both(uint256[],uint256)", &[&ago], &[n(37)]);

        assert_eq!(output(&one), [words(&[n(0x20), count]), words(&found)].concat());
        let second = n(0x60) + n(32) * count;
        assert_eq!(output(&both), [words(&[n(0x40), second, count]), words(&found), words(&[count]), words(&at)].concat());
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/lists check"]
fn an_error_ends_a_turn_after_its_search() {
    let (mut world, _) = with_times(8);

    let late = call(&mut world, "observe(uint256[],uint256)", &[&[n(110), n(171)]], &[n(8)]);

    assert_eq!(reverted(&late), [&keccak(b"Late(uint256)")[..4], &words(&[n(8)])].concat());
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/lists check"]
fn a_loop_in_the_turn_adds_four_words() {
    for count in COUNTS {
        let xs: Vec<U256> = (0..count).map(|i| hash(&[n(i)])).collect();
        let mut out = vec![n(count)];
        for x in &xs {
            out.extend(x.as_limbs().iter().map(|limb| n(*limb)));
        }

        let result = call(&mut world(ECHOES), "chunks(uint256[])", &[&xs], &[]);

        assert_eq!(output(&result), words(&out), "{count}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/lists check"]
fn a_turn_hashes_two_lists_and_adds_to_a_third() {
    for (salts, offer, asked) in [(0, 3, 3), (1, 0, 0), (1, 2, 0), (2, 0, 3), (3, 1, 1), (4, 5, 2), (9, 7, 11)] {
        let (mut salts, offer, asked) = (items(salts, 1), items(offer, 40), items(asked, 90));
        // The transfers of this one end where its salt is.
        if salts.len() > 2 && offer.len() > 1 {
            salts[1] = offer[1];
        }
        let (mut all, mut count) = (vec![], 0);
        for salt in &salts {
            let left: Vec<U256> = offer.iter().map(|x| hash(&[n(1), *x, *salt])).collect();
            let right = [&[n(2)][..], &asked].concat();
            all.extend([*salt, hash(&[hash(&left), hash(&right)])]);
            for x in offer.iter().take_while(|x| *x != salt) {
                all.extend([n(3), *x]);
                count += 1;
            }
            for x in &asked {
                all.extend([n(4), *x]);
                count += 1;
            }
        }
        let sent = [from_hex("4ce34aa2"), words(&[n(0x20), n(count)]), words(&all)].concat();
        let to = [U256::from_be_bytes(ONE.into_word().0)];
        let run = |callee| call(&mut world(callee), "orders(uint256[],uint256[],uint256[],address)", &[&salts, &offer, &asked], &to);

        let (taken, refused) = (run(ECHOES), run(REFUSES));

        assert_eq!(logged(&taken), [(ONE, vec![], sent.clone())]);
        assert_eq!(reverted(&refused), sent);
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/lists check"]
fn the_innermost_of_three_loops_calls_and_starts_again() {
    for count in [0, 1, 2, 5] {
        for five in [None, Some(0), Some(1), Some(4)] {
            let mut xs = items(count, 3);
            if let Some(x) = five.and_then(|i: usize| xs.get_mut(i)) {
                *x = n(5);
            }
            let (mut out, mut expected) = (vec![], vec![]);
            for i in 0..count {
                for x in &xs {
                    for k in 0..3 {
                        expected.push((ONE, vec![], words(&[*x, n(k)])));
                        out.extend([*x, n(k)]);
                        if *x == n(5) {
                            out = vec![hash(&out)];
                        }
                    }
                    out.push(n(i));
                }
            }
            expected.push((TARGET, vec![n(1)], words(&out)));

            let to = [U256::from_be_bytes(ONE.into_word().0)];
            let result = call(&mut world(ECHOES), "deep(uint256[],address)", &[&xs], &to);

            assert_eq!(logged(&result), expected, "{count} {five:?}");
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/lists check"]
fn two_lists_and_loops_of_other_things() {
    for count in COUNTS {
        for (width, stop) in [(0, 0), (1, 1), (1, 0), (4, 4), (4, 2), (6, 0)] {
            let xs = items(count, 1);
            // The sums stay below 2^256: 17 words of at most 208 bits.
            let mut ys = items(width, 60);
            if let Some(y) = ys.get_mut(stop) {
                *y = n(0);
            }
            let sum = ys.iter().fold(n(0), |a, y| a + *y);
            let (mut a, mut b) = (vec![], vec![]);
            for x in &xs {
                a.extend_from_slice(&ys);
                a.push(*x);
                b.push(sum);
            }
            let last = ys.iter().take_while(|y| **y != n(0)).last().copied().unwrap_or_default();
            for y in &ys {
                b.extend([*y, last]);
            }

            let result = call(&mut world(ECHOES), "two(uint256[],uint256[])", &[&xs, &ys], &[]);

            assert_eq!(logged(&result), [(TARGET, vec![n(1)], words(&a)), (TARGET, vec![n(2)], words(&b))], "{count} {width} {stop}");
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/lists check"]
fn one_way_goes_on_with_the_list() {
    for count in COUNTS {
        for stop in [0, 2, 99] {
            for width in COUNTS {
                let (mut xs, ys) = (items(count, 1), items(width, 60));
                if let Some(x) = xs.get_mut(stop) {
                    *x = n(0);
                }
                let out: Vec<U256> = xs.iter().take_while(|x| **x != n(0)).copied().collect();
                let mut all = [vec![n(7)], out.clone()].concat();
                for (j, y) in ys.iter().enumerate() {
                    all.extend([*y, n(j as u64)]);
                }

                let less = call(&mut world(ECHOES), "more(uint256[],uint256[],bool)", &[&xs, &ys], &[n(0)]);
                let more = call(&mut world(ECHOES), "more(uint256[],uint256[],bool)", &[&xs, &ys], &[n(1)]);

                assert_eq!(logged(&less), [(TARGET, vec![n(1)], words(&out))]);
                assert_eq!(logged(&more), [(TARGET, vec![n(2)], words(&all))]);
            }
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/lists check"]
fn each_turn_hashes_a_list_of_its_own() {
    for salts in COUNTS {
        for width in COUNTS {
            let (salts, xs) = (items(salts, 1), items(width, 60));
            let last = salts.iter().fold(n(0), |last, salt| {
                let pairs = xs.iter().flat_map(|x| [*x, *salt]);
                hash(&[last].into_iter().chain(pairs).collect::<Vec<_>>())
            });

            let result = call(&mut world(ECHOES), "chain(uint256[],uint256[])", &[&salts, &xs], &[]);

            assert_eq!(output(&result), words(&[last]), "{} {width}", salts.len());
        }
    }
}
