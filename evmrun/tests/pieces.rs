//! The runtime of tests/pieces: pieces shorter than a word, what a call
//! returned in the data of a return and of a revert, and a list whose loop
//! stops early, also in tests/pieces/marked. Run by `make -C tests/pieces check`.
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
