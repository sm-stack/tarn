//! The runtime of tests/nested against the same loops in Rust: loops in the
//! turns of loops, each with its own ways out, and a search in storage for
//! each turn. Run by `make -C tests/nested check`.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
/// More than any count here: a way out that no turn takes.
const NEVER: u64 = 99;

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn words(xs: &[U256]) -> Vec<u8> {
    xs.iter().flat_map(|x| x.to_be_bytes::<32>()).collect()
}

fn world() -> World {
    let mut world = World::new(&load_code("../tests/nested/formal/Witness.hex"));
    world.fund(SENDER, U256::MAX >> 1);
    world
}

fn call(world: &mut World, signature: &str, xs: &[U256]) -> ExecutionResult {
    let data = [&keccak(signature.as_bytes())[..4], &words(xs)].concat();
    world.transact(SENDER, U256::ZERO, &data).0
}

fn output(result: &ExecutionResult) -> Vec<u8> {
    let ExecutionResult::Success { output, .. } = result else { panic!("{result:?}") };
    output.data().to_vec()
}

fn reverted(result: &ExecutionResult) -> Vec<u8> {
    let ExecutionResult::Revert { output, .. } = result else { panic!("{result:?}") };
    output.to_vec()
}

fn error(signature: &str, x: U256) -> Vec<u8> {
    [&keccak(signature.as_bytes())[..4], &words(&[x])].concat()
}

/// Xorshift, so that a failure comes again.
struct Dice(u64);

impl Dice {
    fn below(&mut self, most: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % most
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/nested check"]
fn an_inner_loop_goes_on_with_the_words_of_the_outer_one() {
    let mut world = world();
    for (a, b) in (0..6).flat_map(|a| (0..6).map(move |b| (a, b))) {
        let (mut sum, mut runs) = (0, 0);
        for i in 0..a {
            for j in 0..b {
                sum += i * j;
                runs += 1;
            }
            sum += i;
        }

        let result = call(&mut world, "pairs(uint256,uint256)", &[n(a), n(b)]);

        assert_eq!(output(&result), words(&[n(sum), n(runs)]), "{a} {b}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/nested check"]
fn a_way_out_of_the_inner_loop_leaves_the_outer_one_on() {
    let mut world = world();
    for (a, b, x) in (0..5).flat_map(|a| (0..5).flat_map(move |b| [0, 1, 3, 4, NEVER].map(|x| (a, b, x)))) {
        let (mut sum, mut hits) = (0, 0);
        for i in 0..a {
            for j in 0..b {
                if j == x {
                    break;
                }
                sum += j;
            }
            hits += 1;
            sum += i;
        }

        let result = call(&mut world, "upTo(uint256,uint256,uint256)", &[n(a), n(b), n(x)]);

        assert_eq!(output(&result), words(&[n(sum), n(hits)]), "{a} {b} {x}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/nested check"]
fn three_loops_lie_in_each_other() {
    let mut world = world();
    for (a, b, c) in (0..4).flat_map(|a| (0..4).flat_map(move |b| (0..4).map(move |c| (a, b, c)))) {
        let mut sum = 0;
        for i in 0..a {
            for j in 0..b {
                for k in 0..c {
                    sum += i * j + k;
                }
                sum += 1;
            }
            sum += i;
        }

        let result = call(&mut world, "deep(uint256,uint256,uint256)", &[n(a), n(b), n(c)]);

        assert_eq!(output(&result), words(&[n(sum)]), "{a} {b} {c}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/nested check"]
fn each_of_three_loops_is_left_by_itself() {
    let ways = [0, 1, 2, NEVER];
    for (count, x, y, z) in (0..4).flat_map(|c| ways.into_iter().flat_map(move |x| ways.into_iter().flat_map(move |y| ways.map(|z| (c, x, y, z))))) {
        let (mut sum, mut last, mut written) = (0, 0, None);
        for i in 0..count {
            if i == x {
                break;
            }
            for j in 0..count {
                if j == y {
                    break;
                }
                for k in 0..count {
                    if k == z {
                        last += 7;
                        break;
                    }
                    sum += 1;
                    written = Some(sum);
                }
                sum += j;
            }
            last += i;
        }
        let mut world = world();

        let result = call(&mut world, "cut(uint256,uint256,uint256,uint256)", &[count, x, y, z].map(n));

        assert_eq!(output(&result), words(&[n(sum), n(last)]), "{count} {x} {y} {z}");
        assert_eq!(world.storage(TARGET).get(&n(3)).copied().unwrap_or_default(), n(written.unwrap_or(0)), "{count} {x} {y} {z}");
    }
}

/// What `at_` says of the checkpoints `book`: its logs and the sum, or the
/// bytes of its revert.
fn search(book: &[(u64, U256)], now: u64, step: u64, count: u64) -> Result<(Vec<Vec<U256>>, U256), Vec<u8>> {
    let panic = [&keccak(b"Panic(uint256)")[..4], &words(&[n(0x11)])].concat();
    let (mut target, mut sum, mut logs) = (now, U256::ZERO, Vec::new());
    for _ in 0..count {
        let after = book.partition_point(|&(time, _)| time <= target);
        let Some(place) = after.checked_sub(1) else { return Err(error("NoCheckpoint(uint256)", n(target))) };
        logs.push(vec![n(target), n(place as u64), book[place].1]);
        sum = sum.checked_add(book[place].1).ok_or(panic.clone())?;
        target = target.checked_sub(step).ok_or(panic.clone())?;
    }
    Ok((logs, sum))
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/nested check"]
fn each_turn_searches_the_checkpoints() {
    let mut dice = Dice(0x9e37_79b9_7f4a_7c15);
    let (mut found, mut early, mut over) = (0, 0, 0);
    for size in [0, 1, 2, 3, 7, 8, 33] {
        let mut world = world();
        let mut book = Vec::new();
        let mut time = 40;
        for _ in 0..size {
            time += 1 + dice.below(9);
            let value = if dice.below(12) == 0 { U256::MAX - n(3) } else { n(dice.below(1 << 40)) };
            assert!(call(&mut world, "push(uint256,uint256)", &[n(time), value]).is_success());
            book.push((time, value));
        }
        for _ in 0..120 {
            let (now, step, count) = (dice.below(time + 20), dice.below(12), dice.below(8));
            let expected = search(&book, now, step, count);

            let result = call(&mut world, "at_(uint256,uint256,uint256)", &[n(now), n(step), n(count)]);

            match expected {
                Ok((logs, sum)) => {
                    let topic = U256::from_be_bytes(keccak(b"Found(uint256,uint256,uint256)"));
                    let had: Vec<Vec<U256>> = result.logs().iter().map(|l| {
                        let topics: Vec<U256> = l.topics().iter().map(|t| (*t).into()).collect();
                        assert_eq!(topics[0], topic);
                        [vec![topics[1]], l.data.data.chunks(32).map(U256::from_be_slice).collect()].concat()
                    }).collect();
                    assert_eq!((output(&result), had), (words(&[sum]), logs), "{size} {now} {step} {count}");
                    found += count;
                }
                Err(bytes) => {
                    assert_eq!(reverted(&result), bytes, "{size} {now} {step} {count}");
                    if bytes[..4] == keccak(b"Panic(uint256)")[..4] { over += 1 } else { early += 1 }
                }
            }
        }
    }
    assert!(found > 300 && early > 50 && over > 20, "{found} {early} {over}");
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/nested check"]
fn times_go_up() {
    let mut world = world();
    assert!(call(&mut world, "push(uint256,uint256)", &[n(5), n(1)]).is_success());

    let same = call(&mut world, "push(uint256,uint256)", &[n(5), n(2)]);

    assert_eq!(reverted(&same), error("NoCheckpoint(uint256)", n(5)));
}

/// Ether is taken from two wei on.
const PICKY: &str = "60023410600857005b5f5ffd";
const PAYEE: Address = address!("000000000000000000000000000000000000030a");

fn slot(key: u64, base: u64) -> U256 {
    U256::from_be_bytes(keccak(&words(&[n(key), n(base)])))
}

/// The runtime of tests/nested/mixed with these words in its two mappings.
fn mixed(next: &[u64], owner: &[u64]) -> World {
    let mut world = World::new(&load_code("../tests/nested/mixed/formal/Witness.hex"));
    world.fund(SENDER, U256::MAX >> 1);
    world.fund(TARGET, n(1000));
    world.deploy(PAYEE, &from_hex(PICKY));
    world.set_storage(TARGET, n(1), n(10));
    for (base, xs) in [(2, next), (3, owner)] {
        for (key, &x) in xs.iter().enumerate() {
            world.set_storage(TARGET, slot(key as u64, base), n(x));
        }
    }
    world
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/nested check"]
fn a_loop_in_one_side_of_an_if_goes_on_where_the_sides_meet() {
    let next = [4, 9, 2, 7];
    for (from, count, x) in (0..4).flat_map(|f| (0..5).flat_map(move |c| [4, 9, 7, NEVER].map(|x| (f, c, x)))) {
        let (mut sum, mut written) = (x, 0);
        for i in 0..count {
            if from < i {
                sum += next[..count as usize].iter().take_while(|&&v| v != x).sum::<u64>();
            } else {
                sum += 3;
            }
            written = sum;
            sum += 10;
        }
        let mut world = mixed(&next, &[]);

        let result = call(&mut world, "armed(uint256,uint256,uint256)", &[from, count, x].map(n));

        assert_eq!(output(&result), words(&[n(sum)]), "{from} {count} {x}");
        assert_eq!(world.storage(TARGET).get(&n(0)).copied().unwrap_or_default(), n(written), "{from} {count} {x}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/nested check"]
fn loops_follow_each_other_in_a_turn() {
    let mut world = mixed(&[], &[]);
    for (count, x) in (0..6).flat_map(|c| [0, 1, 2, 4, NEVER].map(|x| (c, x))) {
        let mut sum = 0;
        for i in 0..count {
            sum += i * count.min(x);
            for k in 0..5 {
                if sum < k {
                    break;
                }
                sum += 1;
            }
        }
        sum += 2 * count.min(x);

        let result = call(&mut world, "twice(uint256,uint256)", &[n(count), n(x)]);

        assert_eq!(output(&result), words(&[n(sum)]), "{count} {x}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/nested check"]
fn an_address_and_a_flag_are_carried() {
    let owner = [5, 5, 8, 5, 8, 8, 8, 1, 5, 5];
    let mut world = mixed(&[], &owner);
    for (who, count) in [1, 5, 8].into_iter().flat_map(|w| (0..6).map(move |c| (w, c))) {
        let (mut hits, mut last) = (0, who);
        for i in 0..count {
            for j in 0..count {
                let o = owner[i + j..].first().copied().unwrap_or(0);
                if o == last {
                    hits += 1;
                    break;
                }
                last = o;
            }
        }

        let result = call(&mut world, "find(address,uint256)", &[n(who), n(count as u64)]);

        assert_eq!(output(&result), words(&[n(hits), n(last)]), "{who} {count}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/nested check"]
fn a_turn_calls_until_the_account_takes_it() {
    for count in 0..6 {
        let mut world = mixed(&[], &[]);

        let result = call(&mut world, "paid(address,uint256)", &[PAYEE.into_word().into(), n(count)]);

        assert_eq!(output(&result), words(&[n(count * count.min(2))]), "{count}");
        assert_eq!(world.balance(PAYEE), n(if count > 2 { 2 * count } else { 0 }), "{count}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/nested check"]
fn four_loops_lie_in_each_other() {
    let mut world = mixed(&[], &[]);
    for (count, most) in (0..5).flat_map(|c| [0, 3, 9, NEVER].map(|m| (c, m))) {
        let mut sum = 0;
        for _ in 0..count * count {
            for _ in 0..count {
                sum += count.min(2);
                if most < sum {
                    break;
                }
            }
        }

        let result = call(&mut world, "four(uint256,uint256)", &[n(count), n(most)]);

        assert_eq!(output(&result), words(&[n(sum)]), "{count} {most}");
    }
}
