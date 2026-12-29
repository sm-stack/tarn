//! The contracts of tests/tables, each made by its own constructor, against the same
//! tables in Rust. Every entry is read and so are the places right past the
//! end, and what lies behind the tables is where the code looks for it. Run by
//! `make -C tests/tables check`.
use evmrun::{init_code, keccak, load_code, World};
use revm::context::result::{ExecutionResult, Output};
use revm::primitives::{address, Address, TxKind, U256};

const SENDER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
const DAYS: [u64; 12] = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334];
const RATES: [u64; 5] = [500, 0, 3000, 0, 0];

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn ten(k: usize) -> U256 {
    n(10).pow(n(k as u64))
}

fn words(xs: &[U256]) -> Vec<u8> {
    xs.iter().flat_map(|x| x.to_be_bytes::<32>()).collect()
}

/// The world after the creation transaction, with 10^`k` as the immutable word.
fn deployed(k: u64) -> (World, Address) {
    let mut world = World::new(&[]);
    world.fund(SENDER, n(1_000_000));
    let init = [load_code("../tests/tables/out/Creation.hex"), words(&[n(k)])].concat();
    match world.transact_to(TxKind::Create, SENDER, U256::ZERO, &init).0 {
        ExecutionResult::Success { output: Output::Create(_, Some(at)), .. } => (world, at),
        result => panic!("{result:?}"),
    }
}

fn call(world: &mut World, at: Address, signature: &str, xs: &[U256]) -> ExecutionResult {
    let data = [&keccak(signature.as_bytes())[..4], &words(xs)].concat();
    world.transact_to(TxKind::Call(at), SENDER, U256::ZERO, &data).0
}

fn answer(result: &ExecutionResult) -> Result<Vec<U256>, Vec<u8>> {
    match result {
        ExecutionResult::Success { output, .. } => Ok(output.data().chunks(32).map(U256::from_be_slice).collect()),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{reason:?}"),
    }
}

fn panics(code: u64) -> Result<Vec<U256>, Vec<u8>> {
    Err([&[0x4e, 0x48, 0x7b, 0x71][..], &words(&[n(code)])].concat())
}

/// Places past the end of a table of `len` entries: the next, one whose offset
/// comes to an entry again modulo 2^256, and the last word.
fn past(len: usize) -> [U256; 4] {
    [n(len as u64), n(len as u64 + 1), U256::from(1) << 251, U256::MAX]
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/tables check"]
fn every_entry_is_the_one_of_the_source() {
    // Arrange
    let (mut world, at) = deployed(0);
    let mut ask = |signature: &str, xs: &[U256]| answer(&call(&mut world, at, signature, xs));

    // Act, Assert
    for i in 0..256 {
        let high = U256::MAX << 64;
        assert_eq!(ask("letter(uint256)", &[high | n(i)]), Ok(vec![n(ALPHABET[i as usize % 64].into())]));
    }
    for k in 0..78 {
        assert_eq!(ask("power(uint256)", &[n(k)]), Ok(vec![ten(k as usize)]));
    }
    for (k, before) in DAYS.into_iter().enumerate() {
        assert_eq!(ask("day(uint256,uint256)", &[n(k as u64), n(9)]), Ok(vec![n(before + 9 + 31)]));
    }
    for i in past(78) { assert_eq!(ask("power(uint256)", &[i]), panics(0x32)); }
    for i in past(12) { assert_eq!(ask("day(uint256,uint256)", &[i, n(0)]), panics(0x32)); }
    assert_eq!(ask("day(uint256,uint256)", &[n(3), U256::MAX]), panics(0x11));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/tables check"]
fn a_turn_reads_one_letter_after_another() {
    // Arrange
    let (mut world, at) = deployed(0);

    for x in [n(0), n(63), n(0x123456789), U256::MAX] {
        // Act
        let got = answer(&call(&mut world, at, "encode(uint256)", &[x]));

        // Assert
        let letters = (0..4).fold(U256::ZERO, |out, i| {
            let six = ((x >> (6 * i as usize)) & n(63)).to::<usize>();
            (out << 8) | n(ALPHABET[six].into())
        });
        assert_eq!(got, Ok(vec![letters]));
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/tables check"]
fn a_hash_after_a_read_has_its_own_words() {
    // Arrange: an entry goes to the word of memory that a hash starts at.
    let (mut world, at) = deployed(0);
    let x = n(77);

    for (i, rate) in RATES.into_iter().enumerate() {
        // Act
        let result = call(&mut world, at, "digest(uint256,uint256)", &[n(i as u64), x]);

        // Assert
        let hash = |y: U256| U256::from_be_bytes(keccak(&words(&[x, y])));
        assert_eq!(answer(&result), Ok(vec![hash(n(i as u64)), hash(n(rate))]));
        let log = &result.logs()[0];
        assert_eq!(log.data.topics()[1].0, n(i as u64).to_be_bytes::<32>());
        assert_eq!(log.data.data[..], words(&[n(rate)]));
    }
    for i in past(5) { assert_eq!(answer(&call(&mut world, at, "digest(uint256,uint256)", &[i, x])), panics(0x32)); }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/tables check"]
fn a_list_that_is_open_keeps_its_words() {
    // Arrange
    let (mut world, at) = deployed(0);
    let mut ask = |xs: &[usize]| {
        let list: Vec<U256> = [n(32), n(xs.len() as u64)].into_iter().chain(xs.iter().map(|&x| n(x as u64))).collect();
        answer(&call(&mut world, at, "powers(uint256[])", &list))
    };

    for xs in [&[][..], &[77], &[3, 0, 77, 1, 2, 40, 5]] {
        // Act
        let got = ask(xs);

        // Assert
        let want: Vec<U256> = [n(32), n(xs.len() as u64)].into_iter().chain(xs.iter().map(|&x| ten(x))).collect();
        assert_eq!(got, Ok(want));
    }
    assert_eq!(ask(&[3, 78]), panics(0x32));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/tables check"]
fn what_lies_behind_the_tables_is_found() {
    // Arrange: the constructor reads its word from a table of its own code.
    let (mut world, at) = deployed(5);
    let built = load_code("../tests/tables/out/Witness.hex");
    let image = load_code("../tests/tables/out/Embedded.hex");

    // Act
    let start = answer(&call(&mut world, at, "start()", &[]));
    let made = answer(&call(&mut world, at, "make(uint256)", &[n(30)]));

    // Assert
    assert_eq!(world.code_at(at), [built.clone(), words(&[ten(5)])].concat());
    assert!(built.ends_with(&image) && image.ends_with(&[0, 0]));
    assert_eq!(start, Ok(vec![ten(5)]));
    let child = at.create(1);
    assert_eq!(made, Ok(vec![U256::from_be_bytes(child.into_word().0)]));
    assert_eq!(world.code_at(child), words(&[ten(30)]));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/tables check"]
fn a_table_lies_once_in_the_code() {
    // Arrange
    let built = load_code("../tests/tables/out/Witness.hex");
    let wide: Vec<u8> = (0..78).flat_map(|k| ten(k).to_be_bytes::<32>()).collect();
    let days: Vec<u8> = DAYS.iter().flat_map(|&d| (d as u16).to_be_bytes()).collect();
    let rates: Vec<u8> = RATES.iter().flat_map(|&r| (r as u16).to_be_bytes()).collect();

    for table in [&ALPHABET[..], &wide, &days, &rates] {
        // Act
        let times = built.windows(table.len()).filter(|bytes| *bytes == table).count();

        // Assert
        assert_eq!(times, 1);
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/tables check"]
fn a_read_costs_less_than_a_slot() {
    // Arrange
    let (mut world, at) = deployed(0);
    let empty = [&keccak(b"start()")[..4]].concat();

    // Act
    let gas = |world: &mut World, data: &[u8]| world.transact_to(TxKind::Call(at), SENDER, U256::ZERO, data).1.steps.iter().map(|step| step.2).sum::<u64>();
    let letter = gas(&mut world, &[&keccak(b"letter(uint256)")[..4], &words(&[n(9)])].concat());
    let power = gas(&mut world, &[&keccak(b"power(uint256)")[..4], &words(&[n(9)])].concat());

    // Assert
    println!("letter {letter}, power {power}, start {}", gas(&mut world, &empty));
    assert!(letter < 200 && power < 200);
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/tables check"]
fn a_router_has_the_table_and_its_facet_does_without() {
    // Arrange: the facet first, since the constructor looks for it.
    let out = |file: &str| format!("../tests/tables/split/out/{file}");
    let list: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(out("facets.json")).unwrap()).unwrap();
    let [facet] = &list.as_array().unwrap()[..] else { panic!("{list}") };
    let code = load_code(&out(facet["code"].as_str().unwrap()));
    let mut world = World::new(&[]);
    world.fund(SENDER, n(1_000_000));
    let made = world.create(&[0; 32], &init_code(&code)).unwrap().at;
    let rate = n(7);
    let init = [load_code(&out("Creation.hex")), words(&[rate])].concat();
    let ExecutionResult::Success { output: Output::Create(_, Some(at)), .. } =
        world.transact_to(TxKind::Create, SENDER, U256::ZERO, &init).0 else { panic!("no router") };

    // Act
    let letters: Vec<_> = (0..65).map(|i| answer(&call(&mut world, at, "letter(uint256)", &[n(i)]))).collect();
    let mixed = answer(&call(&mut world, at, "mix(uint256,uint256)", &[n(2), n(3)]));
    let folded = answer(&call(&mut world, at, "fold(uint256)", &[n(5)]));

    // Assert
    let times = |code: &[u8]| code.windows(64).filter(|bytes| bytes == ALPHABET).count();
    assert_eq!(made, facet["address"].as_str().unwrap().parse::<Address>().unwrap());
    assert_eq!((times(&world.code_at(at)), times(&code)), (1, 0));
    for (i, letter) in letters.into_iter().enumerate() {
        assert_eq!(letter, Ok(vec![n(ALPHABET[i % 64].into())]));
    }
    let b = n(3) + n(2) * rate;
    assert_eq!(mixed, Ok(vec![(b * b - n(2)) / n(3)]));
    assert_eq!(folded, Ok(vec![(0..4).fold(n(5), |out, i| out * n(5) + n(i))]));
}
