//! The runtime of tests/pieces: pieces shorter than a word, what a call
//! returned in the data of a return and of a revert, a list whose loop stops
//! early, also in tests/pieces/marked, the loops of tests/pieces/crowded and
//! tests/pieces/kept, the lengths of tests/pieces/lengths and the hashes of
//! tests/pieces/words. Run by `make -C tests/pieces check`.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const TO: Address = address!("000000000000000000000000000000000000beef");
/// Returns its calldata, and reverts with it.
const ECHOES: &str = "365f5f37365ff3";
const REFUSES: &str = "365f5f37365ffd";
const LENGTHS: [usize; 8] = [0, 1, 31, 32, 33, 64, 95, 200];

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn words(xs: &[U256]) -> Vec<u8> {
    xs.iter().flat_map(|x| x.to_be_bytes::<32>()).collect()
}

fn who(at: Address) -> U256 {
    U256::from_be_bytes(at.into_word().0)
}

fn data(len: usize) -> Vec<u8> {
    (0..len).map(|i| i as u8 ^ 0xa5).collect()
}

/// A length, the bytes and zeros up to a whole word.
fn tail(bytes: &[u8]) -> Vec<u8> {
    let mut out = [words(&[n(bytes.len() as u64)]), bytes.to_vec()].concat();
    out.resize(32 + bytes.len().next_multiple_of(32), 0);
    out
}

fn world(callee: &str) -> World {
    running("formal", callee)
}

/// The runtime in `at`, under tests/pieces.
fn running(at: &str, callee: &str) -> World {
    let mut world = World::new(&load_code(&format!("../tests/pieces/{at}/Witness.hex")));
    world.deploy(TO, &from_hex(callee));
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

fn reverted(result: &ExecutionResult) -> Vec<u8> {
    let ExecutionResult::Revert { output, .. } = result else { panic!("{result:?}") };
    output.to_vec()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pieces check"]
fn two_bytes_go_in_front_of_two_words() {
    let (domain, hash) = (U256::MAX - n(5), n(0x1234) << 200);
    let bytes = [vec![0x19, 0x01], words(&[domain, hash])].concat();

    let encoded = call(&mut world(ECHOES), "encodeTransactionData(bytes32,bytes32)", &words(&[domain, hash]));
    let digest = call(&mut world(ECHOES), "transactionHash(bytes32,bytes32)", &words(&[domain, hash]));

    assert_eq!(output(&encoded), [words(&[n(32)]), tail(&bytes)].concat());
    assert_eq!(output(&digest), keccak(&bytes));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pieces check"]
fn the_caller_goes_after_the_calldata_to_the_handler() {
    for len in LENGTHS.into_iter().filter(|len| *len != 0) {
        // No method has a selector that starts with 0xa5a4a7a6 or less.
        let sent = [data(len), SENDER.to_vec()].concat();
        for (callee, fails) in [(ECHOES, false), (REFUSES, true)] {
            let mut world = world(callee);
            output(&call(&mut world, "setHandler(address)", &words(&[who(TO)])));

            let (result, _) = world.transact(SENDER, U256::ZERO, &data(len));

            assert_eq!(if fails { reverted(&result) } else { output(&result) }, sent, "{len} {fails}");
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pieces check"]
fn a_reply_goes_into_what_is_returned_and_reverted_with() {
    for len in LENGTHS {
        let args = [words(&[who(TO), n(64)]), tail(&data(len))].concat();
        for (callee, ok) in [(ECHOES, 1), (REFUSES, 0)] {
            let executed = call(&mut world(callee), "execute(address,bytes)", &args);
            let simulated = call(&mut world(callee), "simulateAndRevert(address,bytes)", &args);

            assert_eq!(output(&executed), [words(&[n(ok), n(64)]), tail(&data(len))].concat(), "{len} {ok}");
            // As Safe has it: no zeros after the bytes.
            assert_eq!(reverted(&simulated), [words(&[n(ok), n(len as u64)]), data(len)].concat(), "{len} {ok}");
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pieces check"]
fn a_reply_goes_into_the_next_call() {
    let other = address!("000000000000000000000000000000000000cafe");
    for len in LENGTHS {
        // Returns as many bytes of its own code, from its first on.
        let first = [vec![0x61], (len as u16).to_be_bytes().to_vec(), from_hex("5f5f3961"), (len as u16).to_be_bytes().to_vec(), from_hex("5ff3")].concat();
        let mut world = world(ECHOES);
        world.deploy(other, &first);

        let result = call(&mut world, "relayed(address,address)", &words(&[who(other), who(TO)]));

        let mut code = first;
        code.resize(len.max(code.len()), 0);
        assert_eq!(output(&result), [words(&[n(32)]), tail(&code[..len])].concat(), "{len}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pieces check"]
fn a_loop_stops_early_in_a_side_and_the_other_side_logs_pieces() {
    for (slots, count) in [(&[7u64, 8, 9][..], 3), (&[7, 5, 9], 2), (&[5], 1), (&[], 0)] {
        for most in [slots.len() as u64, 8] {
            let mut world = running("marked/formal", ECHOES);
            slots.iter().enumerate().for_each(|(i, &x)| world.set_storage(TARGET, n(100 + i as u64), n(x)));
            // A slot that is not set is 0 and stops nothing.
            let read = if slots.contains(&5) || most < 8 { count } else { 8 };
            let list: Vec<U256> = (0..read).map(|i| n(slots.get(i).copied().unwrap_or(0))).collect();
            let last = list.last().copied().unwrap_or(n(0));

            let result = call(&mut world, "marked(address,uint256,bytes)", &[words(&[who(TO), n(most), n(96)]), tail(&data(3))].concat());

            let mark = keccak(&[words(&[last]), words(&list)].concat());
            assert_eq!(output(&result), mark, "{slots:?} {most}");
            assert_eq!(world.storage(TARGET)[&n(9)], U256::from_be_bytes(mark), "{slots:?} {most}");
        }
    }
    for len in LENGTHS {
        let mut world = running("marked/formal", ECHOES);

        let result = call(&mut world, "marked(address,uint256,bytes)", &[words(&[who(TO), n(0x141), n(96)]), tail(&data(len))].concat());

        assert_eq!(output(&result), words(&[n(0x141)]), "{len}");
        let log = &result.logs()[0].data;
        assert_eq!(log.topics()[0].0.to_vec(), words(&[n(0x141)]), "{len}");
        assert_eq!(log.data.as_ref(), [TO.to_vec(), data(len), vec![0x41]].concat(), "{len}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pieces check"]
fn slots_are_returned_as_bytes() {
    for (from, len) in [(0, 0), (3, 1), (7, 5)] {
        let mut world = world(ECHOES);
        (0..9).for_each(|i| world.set_storage(TARGET, n(from + i), n(1000 + i)));

        let result = call(&mut world, "getStorageAt(uint256,uint256)", &words(&[n(from), n(len)]));

        let kept: Vec<U256> = (0..len).map(|i| n(1000 + i)).collect();
        assert_eq!(output(&result), [words(&[n(32), n(32 * len)]), words(&kept)].concat(), "{from} {len}");
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pieces check"]
fn a_page_ends_where_the_list_or_the_page_does() {
    // The last that is enabled is the first of the list, and 1 is its end.
    let modules: Vec<Address> = (0..5).map(|i| Address::from_word((who(TO) + n(i)).into())).collect();
    let mut world = world(ECHOES);
    for at in modules.iter().rev() { output(&call(&mut world, "enable(address)", &words(&[who(*at)]))); }
    let list: Vec<U256> = modules.iter().map(|at| who(*at)).collect();
    let mut page = |start: U256, most: usize| output(&call(&mut world, "getModulesPaginated(address,uint256)", &words(&[start, n(most as u64)])));

    for (start, rest) in [(n(1), &list[..]), (list[1], &list[2..]), (list[4], &[])] {
        for most in [0, 1, 2, 3, 4, 5, 6, 40] {
            let got = page(start, most);

            let found = &rest[..rest.len().min(most)];
            let next = if most >= rest.len() { n(1) } else { found.last().copied().unwrap_or(start) };
            assert_eq!(got, [words(&[n(64), next, n(found.len() as u64)]), words(found)].concat(), "{start} {most}");
        }
    }
    // Who is in no list leads to 0, where the walk stops too.
    assert_eq!(page(n(77), 3), words(&[n(64), n(77), n(0)]));
}

const FOUR: &str = "four(uint256,uint256,uint256)";
const ORDER: &str = "order(address,address,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256)";

/// A word with each byte of its own.
fn mixed(i: u64) -> U256 {
    U256::from_be_bytes(keccak(&words(&[n(i)])))
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pieces check"]
fn four_words_are_hashed_to_a_slot() {
    let (a, b, c) = (mixed(1), mixed(2), mixed(3));
    let slot = |nonce: u64| U256::from_be_bytes(keccak(&words(&[a, b, n(nonce), c])));
    let mut world = running("words/formal", ECHOES);
    world.set_storage(TARGET, n(0), n(7));
    world.set_storage(TARGET, slot(7), n(99));

    let result = call(&mut world, FOUR, &words(&[a, b, c]));

    assert_eq!(output(&result), words(&[n(99)]));
    assert_eq!(world.storage(TARGET)[&n(0)], n(8));
    assert_eq!(world.storage(TARGET)[&slot(7)], c);
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pieces check"]
fn an_order_of_twelve_words_has_its_digest() {
    let kind = "OrderComponents(address offerer,address zone,OfferItem[] offer,ConsiderationItem[] consideration,uint8 orderType,uint256 startTime,uint256 endTime,bytes32 zoneHash,uint256 salt,bytes32 conduitKey,uint256 counter)ConsiderationItem(uint8 itemType,address token,uint256 identifierOrCriteria,uint256 startAmount,uint256 endAmount,address recipient)OfferItem(uint8 itemType,address token,uint256 identifierOrCriteria,uint256 startAmount,uint256 endAmount)";
    let (counter, domain) = (mixed(20), mixed(21));
    let args: Vec<U256> = [who(SENDER), who(TO)].into_iter().chain((0..8).map(mixed)).collect();
    let mut world = running("words/formal", ECHOES);
    world.set_storage(TARGET, who(SENDER), counter);
    world.set_storage(TARGET, n(1), domain);

    let result = call(&mut world, ORDER, &words(&args));

    let order = keccak(&[keccak(kind.as_bytes()).to_vec(), words(&args), words(&[counter])].concat());
    assert_eq!(output(&result), keccak(&[vec![0x19, 0x01], words(&[domain]), order.to_vec()].concat()));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pieces check"]
fn more_words_than_the_stack_has_outlive_a_hash() {
    for from in [n(100), U256::MAX - n(4)] {
        let w: Vec<U256> = (0..18).map(mixed).collect();
        let mut world = running("words/formal", ECHOES);
        w.iter().enumerate().for_each(|(i, &x)| world.set_storage(TARGET, from.wrapping_add(n(i as u64)), x));

        let result = call(&mut world, "pressed(uint256)", &words(&[from]));

        let sums: Vec<U256> = (0..12).map(|i| w[i] ^ w[i + 6]).collect();
        let hash = U256::from_be_bytes(keccak(&words(&sums)));
        let out = w[1..].iter().fold(hash ^ w[0], |out, &x| out.wrapping_mul(n(3)).wrapping_add(x));
        assert_eq!(output(&result), words(&[hash, out]));
        assert_eq!(world.storage(TARGET).get(&from).copied().unwrap_or(n(0)), n(0));
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pieces check"]
fn more_words_than_the_stack_has_outlive_a_list_of_any_length() {
    let from = n(100);
    let w: Vec<U256> = (0..18).map(mixed).collect();
    let through = |x: U256| w.iter().fold(x, |x, &w| x.wrapping_mul(n(3)).wrapping_add(w));
    for len in [0u64, 1, 2, 7, 40] {
        let mut world = running("kept/formal", ECHOES);
        w.iter().enumerate().for_each(|(i, &x)| world.set_storage(TARGET, from + n(i as u64), x));
        let xs: Vec<U256> = (0..len).map(|i| mixed(50 + i)).collect();

        let result = call(&mut world, "mixed(uint256,uint256[])", &[words(&[from, n(64), n(len)]), words(&xs)].concat());

        let hash = U256::from_be_bytes(keccak(&words(&xs.iter().map(|&x| through(x)).collect::<Vec<_>>())));
        assert_eq!(output(&result), words(&[hash, through(hash)]), "{len}");
        assert_eq!(world.storage(TARGET).get(&from).copied().unwrap_or(n(0)), n(0), "{len}");
    }
}

/// Answers `yes` to the call whose data has this hash and 0 to any other.
fn knows(asked: &[u8], yes: &[u8]) -> Vec<u8> {
    [&from_hex("365f5f37365f207f")[..], &keccak(asked), &from_hex("147f"), yes, &from_hex("025f5260205ff3")].concat()
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pieces check"]
fn a_crowded_loop_asks_with_the_bytes_and_adds_up() {
    let owners: Vec<Address> = (0..3).map(|i| Address::from_word((who(TO) + n(i)).into())).collect();
    let salt = n(0x5a17) << 200;
    for len in LENGTHS {
        // Arrange: the first and the last show the hash, the second is asked.
        let (bytes, part) = (data(len), data(len / 2 + 1));
        let hash = keccak(&[bytes.clone(), words(&[salt])].concat());
        let asked = [
            from_hex("20c13b0b"),
            words(&[salt, n(96), n(128 + len.next_multiple_of(32) as u64)]),
            tail(&bytes),
            tail(&part),
        ].concat();
        let shown = |owner: Address| [words(&[who(owner), U256::from_be_bytes(hash)]), vec![1]].concat();
        let places = [shown(owners[0]), [words(&[who(owners[1]), n(195)]), vec![0]].concat(), shown(owners[2])].concat();
        let sigs = [places, words(&[n(part.len() as u64)]), part.clone()].concat();
        let args = |sigs: &[u8], count: u64, quorum: u64, most: u64| {
            let first = tail(&bytes);
            [words(&[n(192), n(192 + first.len() as u64), n(count), n(quorum), n(most), salt]), first, tail(sigs)].concat()
        };
        let mut world = running("crowded/formal", ECHOES);
        world.deploy(owners[1], &knows(&asked, &hash));
        for (owner, weight) in owners.iter().zip([5, 9, 7]) {
            world.set_storage(TARGET, U256::from_be_bytes(keccak(&words(&[who(*owner), n(0)]))), n(weight));
        }
        let mut check = |args: &[u8]| call(&mut world, "check(bytes,bytes,uint256,uint256,uint256,bytes32)", args);

        // Act and assert
        for (count, sum, first) in [(0, 0, n(0)), (1, 5, who(owners[0])), (2, 14, who(owners[1])), (3, 21, who(owners[1]))] {
            assert_eq!(output(&check(&args(&sigs, count, sum, 9))), words(&[n(sum), first]), "{len} {count}");
            assert!(reverted(&check(&args(&sigs, count, sum + 1, 9))).is_empty(), "{len} {count}: the quorum");
        }
        assert!(reverted(&check(&args(&sigs, 3, 21, 8))).is_empty(), "{len}: the most that one has");
        let mut other = sigs.clone();
        *other.last_mut().unwrap() ^= 1;
        assert!(reverted(&check(&args(&other, 3, 21, 9))).is_empty(), "{len}: other bytes for who is asked");
        let twice = [shown(owners[0]), shown(owners[0])].concat();
        assert!(reverted(&check(&args(&twice, 2, 10, 9))).is_empty(), "{len}: an owner twice");
    }
}

/// `len` bytes of `args` behind a selector, from byte `at` of the calldata on,
/// and zeros where it ends.
fn slice(args: &[u8], at: usize, len: usize) -> Vec<u8> {
    let mut out: Vec<u8> = args.iter().skip(at - 4).take(len).copied().collect();
    out.resize(len, 0);
    out
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pieces check"]
fn bytes_follow_a_list_by_a_length_that_is_worked_out() {
    let high = n(0xabcd) << 200;
    for len in LENGTHS {
        for count in [0, 1, 3] {
            // Arrange: what the methods cut off is set, but for the shift.
            let args = |size: U256, x: U256| [words(&[high + n(count as u64), size, x]), data(150)].concat();
            let mut world = running("lengths/formal", ECHOES);
            let mut logged = |name: &str, args: &[u8]| {
                let result = call(&mut world, name, args);
                output(&result);
                result.logs()[0].data.clone()
            };
            let masked = args(high + n(len as u64), n(7));
            let list = |args: &[u8]| slice(args, 100, 32 * count);
            let cases = [
                ("masked(uint256,uint256)", masked.clone(), len),
                ("early(uint256,uint256)", masked.clone(), len),
                ("field(uint256,uint256)", args((n(len as u64) << 224) + high, n(7)), len),
                ("sum(uint256,uint256)", masked.clone(), len + 2 * count),
                ("whole(uint256,uint256)", args(n(len as u64), n(7)), len),
            ];

            for (name, args, len) in cases {
                // Act
                let log = logged(name, &args);

                // Assert
                assert_eq!(log.data.as_ref(), [list(&args), slice(&args, 68, len)].concat(), "{name} {count} {len}");
                assert_eq!(log.topics()[0].0.to_vec(), args[..32], "{name} {count} {len}");
            }
            for (x, between) in [(4, vec![]), (5, vec![5])] {
                let args = args(high + n(len as u64), n(x));
                let log = logged("sides(uint256,uint256,uint256)", &args);
                assert_eq!(log.data.as_ref(), [list(&args), between, slice(&args, 68, len)].concat(), "sides {count} {len} {x}");
            }
            let args = args(high + n(len as u64), high + n(33));
            let one = slice(&args, 68, len);
            let hash = keccak(&[list(&args), one.clone(), slice(&args, 36, 33), one.clone()].concat());
            let twice = call(&mut world, "twice(uint256,uint256,uint256)", &args);
            assert_eq!(output(&twice), keccak(&[one, hash.to_vec()].concat()), "twice {count} {len}");
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/pieces check"]
fn a_length_of_64_bits_or_more_reverts() {
    for size in [n(1) << 64, U256::MAX] {
        for count in [0, 2] {
            let mut world = running("lengths/formal", ECHOES);

            let result = call(&mut world, "whole(uint256,uint256)", &[words(&[n(count), size]), data(64)].concat());

            assert!(reverted(&result).is_empty(), "{size} {count}");
        }
    }
}
