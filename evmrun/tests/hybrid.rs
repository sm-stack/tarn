//! The runtime of tests/hybrid: every method of the table once, those asked
//! for first and those found by halves, `receive`, and selectors beside those
//! of the table, which go to the fallback. Then what the build's model of a table
//! says of each method, beside the run. Run by `make -C tests/hybrid check`.
use evmrun::{frames::instructions, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, U256};

const ANN: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const BOB: Address = address!("70997970c51812dc3a010c7d01b50e0d17dc79c8");
const METHODS: [&str; 18] = [
    "transfer(address,uint256)", "balanceOf(address)", "approve(address,uint256)", "transferFrom(address,address,uint256)",
    "allowance(address,address)", "owner()", "total()", "cap()", "fee()", "setOwner(address)", "setCap(uint256)", "setFee(uint256)",
    "mint(address,uint256)", "burn(uint256)", "deposit()", "cash(uint256)", "sum(uint256[])", "twice(uint256)",
];

fn n(x: u64) -> U256 {
    U256::from(x)
}

fn word(a: Address) -> U256 {
    U256::from_be_bytes(a.into_word().0)
}

fn selector(signature: &str) -> u32 {
    u32::from_be_bytes(keccak(signature.as_bytes())[..4].try_into().unwrap())
}

fn encode(selector: u32, args: &[U256]) -> Vec<u8> {
    selector.to_be_bytes().into_iter().chain(args.iter().flat_map(|w| w.to_be_bytes::<32>())).collect()
}

/// Ann owns the desk, whose cap is 1000.
fn world() -> World {
    let mut world = World::new(&load_code("../tests/hybrid/formal/Witness.hex"));
    world.set_storage(TARGET, n(0), word(ANN));
    world.set_storage(TARGET, n(2), n(1000));
    for who in [ANN, BOB] {
        world.fund(who, n(1000));
    }
    world
}

fn send(world: &mut World, from: Address, value: u64, data: &[u8]) -> Result<Vec<u8>, Vec<u8>> {
    match world.transact(from, n(value), data).0 {
        ExecutionResult::Success { output, .. } => Ok(output.data().to_vec()),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{data:02x?}: {reason:?}"),
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/hybrid check"]
fn every_method_is_found_and_does_its_own() {
    let (ann, bob) = (word(ANN), word(BOB));
    let mut world = world();
    let mut met = vec![];
    for (from, value, signature, args, answer) in [
        (ANN, 0, "owner()", vec![], ann),
        (ANN, 0, "cap()", vec![], n(1000)),
        (ANN, 0, "setCap(uint256)", vec![n(900)], n(1000)),
        (ANN, 0, "cap()", vec![], n(900)),
        (ANN, 0, "setFee(uint256)", vec![n(7)], n(0)),
        (BOB, 0, "fee()", vec![], n(7)),
        (ANN, 0, "mint(address,uint256)", vec![bob, n(500)], n(500)),
        (BOB, 0, "total()", vec![], n(500)),
        (BOB, 0, "balanceOf(address)", vec![bob], n(500)),
        (BOB, 0, "transfer(address,uint256)", vec![ann, n(200)], n(1)),
        (BOB, 0, "approve(address,uint256)", vec![ann, n(90)], n(1)),
        (ANN, 0, "transferFrom(address,address,uint256)", vec![bob, ann, n(50)], n(1)),
        (ANN, 0, "allowance(address,address)", vec![bob, ann], n(40)),
        (BOB, 0, "burn(uint256)", vec![n(100)], n(400)),
        (BOB, 0, "balanceOf(address)", vec![bob], n(150)),
        (BOB, 30, "deposit()", vec![], n(30)),
        (BOB, 0, "cash(uint256)", vec![n(20)], n(20)),
        (BOB, 0, "balanceOf(address)", vec![bob], n(160)),
        (BOB, 0, "sum(uint256[])", vec![n(32), n(3), n(4), n(5), n(6)], n(15)),
        (BOB, 0, "twice(uint256)", vec![n(21)], n(42)),
        (ANN, 0, "setOwner(address)", vec![bob], n(1)),
        (ANN, 0, "owner()", vec![], bob),
    ] {
        // Act
        let got = send(&mut world, from, value, &encode(selector(signature), &args));

        // Assert
        assert_eq!(got, Ok(answer.to_be_bytes::<32>().to_vec()), "{signature}");
        met.push(signature);
    }
    assert!(METHODS.iter().all(|method| met.contains(method)));

    // Empty calldata is `receive`, and only that.
    assert_eq!(send(&mut world, BOB, 5, &[]), Ok(vec![]));
    assert_eq!(send(&mut world, BOB, 0, &encode(selector("balanceOf(address)"), &[bob])), Ok(n(165).to_be_bytes::<32>().to_vec()));
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/hybrid check"]
fn a_selector_of_no_method_is_the_fallback() {
    // Arrange: the handler gives back what it is sent.
    let mut world = world();
    let handler = address!("00000000000000000000000000000000000000aa");
    world.deploy(handler, &[0x36, 0x5f, 0x5f, 0x37, 0x36, 0x5f, 0xf3]);
    let known = METHODS.map(selector);
    // Every place where a comparison could take the wrong side is next to a
    // selector of the table: a pivot is one past such a selector.
    let near = known.iter().flat_map(|&s| [s.wrapping_sub(1), s.wrapping_add(1), s ^ 1 << 31, s ^ 1 << 8]);
    let mut unknown: Vec<Vec<u8>> = near.chain([0, 1, u32::MAX]).filter(|s| !known.contains(s))
        .map(|selector| encode(selector, &[n(1); 3])).collect();
    // Calldata too short for a selector is no method's, and not `receive`.
    unknown.extend([vec![0], vec![0xa9, 0x05, 0x9c]]);
    for (to, answers) in [(Address::ZERO, false), (handler, true)] {
        world.set_storage(TARGET, n(6), word(to));
        for data in &unknown {
            // Act, Assert
            let answer = if answers { data.clone() } else { vec![] };
            assert_eq!(send(&mut world, ANN, 0, data), Ok(answer), "{data:02x?}");
            assert_eq!(send(&mut world, ANN, 1, data), Err(vec![]), "{data:02x?} with value");
        }
        // The selector of a method is that method's, also where it reverts:
        // without its arguments, and paid where it is not payable.
        assert_eq!(send(&mut world, ANN, 0, &encode(known[17], &[])), Err(vec![]));
        assert_eq!(send(&mut world, ANN, 1, &encode(known[17], &[n(1)])), Err(vec![]));
    }
}

/// The tests before method `place` and its own, by the `asks` of the witness:
/// of each whether it is a fork, and the pivot or the selector it asks for.
fn way(asks: &str, place: usize) -> Vec<(bool, u32)> {
    fn go(words: &mut dyn Iterator<Item = &str>, place: usize) -> Option<Vec<(bool, u32)>> {
        let selectors = METHODS.map(selector);
        match words.next().expect("an order") {
            "miss" => None,
            "first" => {
                let m: usize = words.next().unwrap().parse().unwrap();
                let rest = go(words, place);
                let rest = if m == place { Some(vec![]) } else { rest };
                rest.map(|way| [vec![(false, selectors[m])], way].concat())
            }
            "fork" => {
                let pivot: u32 = words.next().unwrap().parse().unwrap();
                let (low, high) = (go(words, place), go(words, place));
                low.or(high).map(|way| [vec![(true, pivot)], way].concat())
            }
            word => panic!("{word} in the order"),
        }
    }
    let plain = asks.replace(['(', ')', '.'], " ");
    go(&mut plain.split_whitespace(), place).expect("every method is asked for")
}

/// `TEST` of src/project/ask.rs: DUP, PUSH4, EQ or LT, PUSH2 and JUMPI.
const TEST: u64 = 22;

#[test]
#[ignore = "requires the generated witness, run make -C tests/hybrid check"]
fn the_model_of_the_table_is_what_a_call_pays() {
    // Arrange
    let code = load_code("../tests/hybrid/formal/Witness.hex");
    let witness = std::fs::read_to_string("../tests/hybrid/formal/Witness.lean").unwrap();
    let asks = witness.lines().find_map(|line| line.strip_prefix("def asks : Asking.Asks := ")).expect("the build chose an order");
    let all = instructions(&code);
    for (place, signature) in METHODS.iter().enumerate() {
        // Act
        let (_, profile) = world().transact(ANN, n(0), &encode(selector(signature), &[n(1); 3]));

        // Assert: a test has its number in a PUSH4 and ends in a JUMPI.
        let ran = profile.by_offset();
        let mut met: Vec<((bool, u32), u64)> = vec![];
        for (i, &(pc, _, data)) in all.iter().enumerate().filter(|(_, (_, op, _))| *op == 0x63) {
            let Some(end) = (i + 1..i + 5).find(|&j| all.get(j).is_some_and(|x| x.1 == 0x57)) else { continue };
            let Some(kind) = all[i + 1..end].iter().map(|x| x.1).find(|op| [0x10, 0x14, 0x18].contains(op)) else { continue };
            if !ran.contains_key(&(TARGET, pc)) {
                continue;
            }
            // The selector is copied before the number or after it.
            let start = if all[i - 1].1 == 0x80 && !all[i + 1..end].iter().any(|x| x.1 == 0x81) { i - 1 } else { i };
            let gas = all[start..=end].iter().map(|x| ran[&(TARGET, x.0)].exclusive).sum();
            met.push(((kind == 0x10, u32::from_be_bytes(data.try_into().unwrap())), gas));
        }
        let mut told = way(asks, place);
        let gas: u64 = met.iter().map(|x| x.1).sum();
        // The last test of a leaf has the selector to itself: no DUP.
        let last = met.iter().filter(|x| x.1 == TEST - 3).count() as u64;
        assert!(last <= 1, "{signature}: {met:?}");
        assert_eq!(gas + 3 * last, TEST * told.len() as u64, "{signature}: {met:?}");
        // The code may lay a half out in either place.
        let mut asked: Vec<_> = met.iter().map(|x| x.0).collect();
        told.sort_unstable();
        asked.sort_unstable();
        assert_eq!(asked, told, "{signature}");
    }
}
