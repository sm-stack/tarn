//! The runtime of tests/encode: what `event!` and `interface!` write of bytes
//! and arrays of the calldata. Run by `make -C tests/encode check`.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const CALLEE: Address = address!("00000000000000000000000000000000000000aa");
/// Reverts with its calldata.
const ECHO: &str = "365f5f37365ffd";
/// Returns 7 the first time in a transaction and then reverts: BALANCE of an
/// account costs more than 1,000 gas only once.
const ONCE: &str = "5a61123431505a90036103e8106013575f5ffd5b60075f5260205ff3";
/// Around every multiple of a word.
const LENGTHS: [usize; 9] = [0, 1, 31, 32, 33, 64, 65, 100, 320];

type Logs = Vec<(Vec<U256>, Vec<u8>)>;

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn who(at: Address) -> U256 {
    U256::from_be_slice(at.as_slice())
}

/// What the ABI lays out for a method: a word of the head, or a tail with its
/// length and its bytes, filled up to whole words with `fill`.
enum Arg<'a> {
    Word(U256),
    Bytes(&'a [u8], u8),
    Words(&'a [U256]),
}

fn abi(args: &[Arg]) -> Vec<u8> {
    let (mut head, mut tails) = (Vec::new(), Vec::new());
    for arg in args {
        let place = n((32 * args.len() + tails.len()) as u64);
        let word = match arg {
            Arg::Word(w) => *w,
            Arg::Bytes(bytes, fill) => {
                tails.extend(n(bytes.len() as u64).to_be_bytes::<32>());
                tails.extend(*bytes);
                tails.resize(tails.len().next_multiple_of(32), *fill);
                place
            }
            Arg::Words(words) => {
                tails.extend(n(words.len() as u64).to_be_bytes::<32>());
                words.iter().for_each(|w| tails.extend(w.to_be_bytes::<32>()));
                place
            }
        };
        head.extend(word.to_be_bytes::<32>());
    }
    [head, tails].concat()
}

fn method(signature: &str, args: &[Arg]) -> Vec<u8> {
    [&keccak(signature.as_bytes())[..4], &abi(args)].concat()
}

fn topic(event: &str) -> U256 {
    U256::from_be_bytes(keccak(event.as_bytes()))
}

/// A `bytes4` as its word.
fn front(x: u32) -> U256 {
    U256::from(x) << 224
}

/// Bytes none of which is zero, so that a wrong place or a zero too many shows.
fn text(len: usize) -> Vec<u8> {
    (0..len).map(|i| (i % 251) as u8 + 1).collect()
}

/// `count` addresses, the last of them the greatest.
fn accounts(count: u64) -> Vec<U256> {
    (1..=count).map(|i| if i == count { U256::MAX >> 96 } else { n(i) << 80 }).collect()
}

fn ours() -> Vec<u8> {
    load_code("../tests/encode/formal/Witness.hex")
}

fn world(callee: &str) -> World {
    let mut world = World::new(&ours());
    world.deploy(CALLEE, &from_hex(callee));
    world
}

/// A callee that returns this word. With `writes` it stores something first,
/// which no STATICCALL may do.
fn answers(word: U256, writes: bool) -> String {
    let store = if writes { "60015f55" } else { "" };
    format!("{store}7f{}5f5260205ff3", evmrun::to_hex(&word.to_be_bytes::<32>()))
}

/// What is returned and logged, or the data of a revert.
fn send(world: &mut World, data: &[u8]) -> Result<(Vec<u8>, Logs), Vec<u8>> {
    match world.transact(SENDER, U256::ZERO, data).0 {
        ExecutionResult::Success { output, logs, .. } => Ok((
            output.data().to_vec(),
            logs.iter().map(|log| (log.data.topics().iter().map(|t| U256::from_be_bytes(t.0)).collect(), log.data.data.to_vec())).collect(),
        )),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{reason:?}"),
    }
}

fn word(x: U256) -> Result<(Vec<u8>, Logs), Vec<u8>> {
    Ok((x.to_be_bytes::<32>().to_vec(), vec![]))
}

const SETUP: &str = "setup(address[],uint256,address,address)";
const EXECUTE: &str = "execute(address,uint256,bytes,uint256,bytes)";
const BATCHED: &str = "batched(bytes32,uint256[],address[])";
const APPROVED: &str = "approved(address,bytes,bytes)";
const KNOWS: &str = "knows(address,bytes32)";
const QUOTE: &str = "quote(address,uint256[],bytes32[])";
const NOTED: &str = "noted(address,bytes)";
const BATCH: &str = "batch(address,address[],uint256[],bytes)";
const PAY: &str = "pay(address,uint256,address[])";

#[test]
#[ignore = "requires the generated witness, run make -C tests/encode check"]
fn a_log_has_the_owners_between_the_words() {
    let mut world = world("");
    for count in [0, 1, 2, 3, 10, 50] {
        let owners = accounts(count);
        let args = [Arg::Words(&owners), Arg::Word(n(2)), Arg::Word(n(3)), Arg::Word(U256::MAX >> 96)];
        let log = (vec![topic("SafeSetup(address,address[],uint256,address,address)"), who(SENDER)], abi(&args));
        assert_eq!(send(&mut world, &method(SETUP, &args)), Ok((vec![], vec![log])), "{count} owners");
        // One that is no address, wherever it stands.
        for i in 0..owners.len() {
            let mut owners = owners.clone();
            owners[i] |= n(1) << 160;
            let args = [Arg::Words(&owners), Arg::Word(n(2)), Arg::Word(n(3)), Arg::Word(n(4))];
            assert_eq!(send(&mut world, &method(SETUP, &args)), Err(vec![]), "{count} owners, {i}");
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/encode check"]
fn a_log_has_bytes_and_words_in_the_order_of_the_event() {
    let mut world = world("");
    for a in LENGTHS {
        for b in LENGTHS {
            let (data, signatures) = (text(a), text(b));
            let args = |operation: u64, fill: u8| {
                abi(&[Arg::Word(n(5)), Arg::Word(U256::MAX), Arg::Bytes(&data, fill), Arg::Word(n(operation)), Arg::Bytes(&signatures, fill)])
            };
            let call = |operation: u64| [&keccak(EXECUTE.as_bytes())[..4], &args(operation, 0xee)].concat();
            let log = (vec![topic("SafeMultiSigTransaction(address,uint256,bytes,uint8,bytes)")], args(255, 0));
            assert_eq!(send(&mut world, &call(255)), Ok((vec![], vec![log])), "{a} and {b}");
            assert_eq!(send(&mut world, &call(256)), Err(vec![]));
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/encode check"]
fn two_arrays_follow_each_other() {
    let mut world = world("");
    let kind = front(0xffff_fffe);
    for a in [0, 1, 5] {
        for b in [0, 1, 4] {
            let (values, targets) = (vec![U256::MAX; a], accounts(b));
            let arrays = || [Arg::Words(&values), Arg::Words(&targets)];
            let call = |kind| method(BATCHED, &[Arg::Word(kind)].into_iter().chain(arrays()).collect::<Vec<_>>());
            let log = (vec![topic("Batched(bytes4,uint256[],address[])"), kind], abi(&arrays()));
            assert_eq!(send(&mut world, &call(kind)), Ok((vec![], vec![log])), "{a} and {b}");
            // A fifth byte is none of a `bytes4`.
            for more in [n(1), n(1) << 223] {
                assert_eq!(send(&mut world, &call(kind | more)), Err(vec![]));
            }
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/encode check"]
fn a_callee_gets_what_the_abi_says() {
    let mut world = world(ECHO);
    let to = || Arg::Word(who(CALLEE));
    assert_eq!(send(&mut world, &method(KNOWS, &[to(), Arg::Word(front(0x01ff_c9a7))])),
        Err(method("supportsInterface(bytes4)", &[Arg::Word(front(0x01ff_c9a7))])));
    for a in LENGTHS {
        let x = text(a);
        assert_eq!(send(&mut world, &method(NOTED, &[to(), Arg::Bytes(&x, 0xee)])), Err(method("note(bytes)", &[Arg::Bytes(&x, 0)])));
        for b in LENGTHS {
            let y = text(b);
            assert_eq!(send(&mut world, &method(APPROVED, &[to(), Arg::Bytes(&x, 0xee), Arg::Bytes(&y, 0xdd)])),
                Err(method("isValidSignature(bytes,bytes)", &[Arg::Bytes(&x, 0), Arg::Bytes(&y, 0)])), "{a} and {b}");
        }
        for (b, c) in [(0, 0), (1, 3), (4, 0), (3, 3)] {
            let (targets, values) = (accounts(b), vec![U256::MAX; c]);
            assert_eq!(send(&mut world, &method(BATCH, &[to(), Arg::Words(&targets), Arg::Words(&values), Arg::Bytes(&x, 0xee)])),
                Err(method("batch(address[],uint256[],bytes)", &[Arg::Words(&targets), Arg::Words(&values), Arg::Bytes(&x, 0)])));
            assert_eq!(send(&mut world, &method(QUOTE, &[to(), Arg::Words(&values), Arg::Words(&targets)])),
                Err(method("quote(uint256[],bytes32[])", &[Arg::Words(&values), Arg::Words(&targets)])));
            assert_eq!(send(&mut world, &method(PAY, &[to(), Arg::Word(n(255)), Arg::Words(&targets)])),
                Err(method("pay(uint8,address[])", &[Arg::Word(n(255)), Arg::Words(&targets)])));
            assert_eq!(send(&mut world, &method(PAY, &[to(), Arg::Word(n(256)), Arg::Words(&targets)])), Err(vec![]));
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/encode check"]
fn an_answer_is_a_value_of_its_type_and_a_view_writes_nothing() {
    let to = || Arg::Word(who(CALLEE));
    let (x, magic) = (text(33), front(0x20c1_3b0b));
    let approved = method(APPROVED, &[to(), Arg::Bytes(&x, 0), Arg::Bytes(&x, 0)]);
    assert_eq!(send(&mut world(&answers(magic, false)), &approved), word(magic));
    assert_eq!(send(&mut world(&answers(magic, true)), &approved), Err(vec![]));
    assert_eq!(send(&mut world(&answers(magic | n(1), false)), &approved), Err(vec![]));
    // STOP, and an account without code: no answer at all.
    assert_eq!(send(&mut world("00"), &approved), Err(vec![]));
    assert_eq!(send(&mut world(""), &approved), Err(vec![]));

    let quote = method(QUOTE, &[to(), Arg::Words(&[n(1)]), Arg::Words(&[])]);
    assert_eq!(send(&mut world(&answers(U256::MAX, false)), &quote), word(U256::MAX));
    let pay = method(PAY, &[to(), Arg::Word(n(1)), Arg::Words(&[n(1)])]);
    assert_eq!(send(&mut world(&answers(n(1), true)), &pay), word(n(1)));
    assert_eq!(send(&mut world(&answers(n(2), true)), &pay), Err(vec![]));

    let noted = method(NOTED, &[to(), Arg::Bytes(&x, 0)]);
    assert_eq!(send(&mut world(&answers(n(21), false)), &noted), word(n(42)));
    // The second call fails, and the first answer stands.
    assert_eq!(send(&mut world(ONCE), &noted), word(n(7)));
}

/// Calls of each method, by name, each with its callee.
fn calls() -> Vec<(String, Vec<u8>, String)> {
    let mut all = Vec::new();
    let to = || Arg::Word(who(CALLEE));
    let one = answers(n(1), false);
    for count in [0, 1, 3, 10] {
        let (owners, values) = (accounts(count), vec![n(9); count as usize]);
        all.push((format!("setup, {count} owners"), method(SETUP, &[Arg::Words(&owners), Arg::Word(n(1)), Arg::Word(n(0)), Arg::Word(n(4))]), String::new()));
        all.push((format!("batched, twice {count} words"), method(BATCHED, &[Arg::Word(front(1)), Arg::Words(&values), Arg::Words(&owners)]), String::new()));
        all.push((format!("quote, twice {count} words"), method(QUOTE, &[to(), Arg::Words(&values), Arg::Words(&values)]), one.clone()));
        all.push((format!("batch, twice {count} words and 32 bytes"), method(BATCH, &[to(), Arg::Words(&owners), Arg::Words(&values), Arg::Bytes(&text(32), 0)]), one.clone()));
        all.push((format!("pay, {count} addresses"), method(PAY, &[to(), Arg::Word(n(1)), Arg::Words(&owners)]), one.clone()));
    }
    for len in [0, 32, 100, 1024] {
        let x = text(len);
        all.push((format!("execute, twice {len} bytes"), method(EXECUTE, &[Arg::Word(n(5)), Arg::Word(n(6)), Arg::Bytes(&x, 0), Arg::Word(n(1)), Arg::Bytes(&x, 0)]), String::new()));
        all.push((format!("approved, twice {len} bytes"), method(APPROVED, &[to(), Arg::Bytes(&x, 0), Arg::Bytes(&x, 0)]), answers(front(0x20c1_3b0b), false)));
        all.push((format!("noted, {len} bytes"), method(NOTED, &[to(), Arg::Bytes(&x, 0)]), one.clone()));
    }
    all.push(("knows".into(), method(KNOWS, &[to(), Arg::Word(front(0x01ff_c9a7))]), one));
    all
}

/// Prints the gas of both beside each other. What each returns and logs has to
/// be the same.
#[test]
#[ignore = "requires the generated witness and forge, run make -C tests/encode check"]
fn solidity_does_the_same_for_more_gas() {
    let solc: Vec<_> = ["2000", "999999"].map(|runs| load_code(&format!("../tests/encode/baseline/out-r{runs}/Encode.sol/Encode.json"))).into();
    println!("| Call | Tarn | solc, 2,000 runs | solc, 999,999 runs |\n| --- | ---: | ---: | ---: |");
    let mut dearer = Vec::new();
    for (name, data, callee) in calls() {
        let mut world = world(&callee);
        let gas = world.call(&data).gas;
        let did = send(&mut world, &data);
        assert!(did.is_ok(), "{name}");
        let theirs: Vec<u64> = solc.iter().map(|code| {
            world.deploy(TARGET, code);
            assert_eq!(send(&mut world, &data), did, "{name}");
            world.call(&data).gas
        }).collect();
        println!("| {name} | {gas} | {} | {} |", theirs[0], theirs[1]);
        if theirs.iter().any(|t| *t <= gas) { dearer.push(name); }
    }
    println!("Bytes: {}, {} and {}", ours().len(), solc[0].len(), solc[1].len());
    assert_eq!(dearer, [""; 0]);
}

/// What reverts here reverts there, with the same data. No gas is compared.
#[test]
#[ignore = "requires the generated witness and forge, run make -C tests/encode check"]
fn solidity_reverts_with_the_same() {
    let to = || Arg::Word(who(CALLEE));
    let (x, dirty, one) = (text(33), [n(1) << 160], answers(n(1), false));
    let approved = || method(APPROVED, &[to(), Arg::Bytes(&x, 0), Arg::Bytes(&x, 0)]);
    let calls = [
        ("an owner that is no address", method(SETUP, &[Arg::Words(&dirty), Arg::Word(n(1)), Arg::Word(n(0)), Arg::Word(n(0))]), String::new()),
        ("an operation of nine bits", method(EXECUTE, &[Arg::Word(n(5)), Arg::Word(n(6)), Arg::Bytes(&x, 0), Arg::Word(n(256)), Arg::Bytes(&x, 0)]), String::new()),
        ("a kind of five bytes", method(BATCHED, &[Arg::Word(front(1) | n(1)), Arg::Words(&[]), Arg::Words(&[])]), String::new()),
        ("a target that is no address", method(BATCH, &[to(), Arg::Words(&dirty), Arg::Words(&[]), Arg::Bytes(&x, 0)]), one.clone()),
        ("a kind of nine bits", method(PAY, &[to(), Arg::Word(n(256)), Arg::Words(&[])]), one.clone()),
        ("an answer of five bytes", approved(), answers(front(1) | n(1), false)),
        ("no answer", approved(), "00".into()),
        ("no code", approved(), String::new()),
        ("a callee that reverts", approved(), ECHO.into()),
        ("a bool of two", method(PAY, &[to(), Arg::Word(n(1)), Arg::Words(&[])]), answers(n(2), false)),
    ];
    for (name, data, callee) in calls {
        let mut world = world(&callee);
        let did = send(&mut world, &data);
        assert!(did.is_err(), "{name}");
        for runs in ["2000", "999999"] {
            world.deploy(TARGET, &load_code(&format!("../tests/encode/baseline/out-r{runs}/Encode.sol/Encode.json")));
            assert_eq!(send(&mut world, &data), did, "{name}");
        }
    }
}
