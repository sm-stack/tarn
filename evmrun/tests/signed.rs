//! The runtime of tests/signed against the signed arithmetic of Rust's
//! `I256`: each result, each panic byte for byte, every word that is no
//! number of its type, and the bits of a slot that signed fields share. That
//! solc does the same is tested in tests/foundry. Run by
//! `make -C tests/signed check`.
use evmrun::{from_hex, keccak, load_code, World, TARGET};
use revm::context::result::ExecutionResult;
use revm::primitives::{address, Address, I256, U256};

const USER: Address = address!("f39fd6e51aad88f6f4ce6ab8827279cfffb92266");
const ORACLE: Address = address!("00000000000000000000000000000000000000aa");
const OVERFLOW: u64 = 0x11;
const ZERO: u64 = 0x12;

type Answer = Result<Vec<U256>, Vec<u8>>;

fn n(x: u64) -> U256 {
    U256::from(x)
}

/// The word of a number with a sign.
fn i(x: i64) -> U256 {
    I256::try_from(x).unwrap().into_raw()
}

fn encode(signature: &str, args: &[U256]) -> Vec<u8> {
    let words = args.iter().flat_map(|w| w.to_be_bytes::<32>());
    keccak(signature.as_bytes())[..4].iter().copied().chain(words).collect()
}

fn panic(code: u64) -> Answer {
    Err(encode("Panic(uint256)", &[n(code)]))
}

fn world() -> World {
    World::new(&load_code("../tests/signed/formal/Witness.hex"))
}

fn send(world: &mut World, signature: &str, args: &[U256]) -> Answer {
    match world.transact(USER, U256::ZERO, &encode(signature, args)).0 {
        ExecutionResult::Success { output, .. } => Ok(output.data().chunks(32).map(U256::from_be_slice).collect()),
        ExecutionResult::Revert { output, .. } => Err(output.to_vec()),
        ExecutionResult::Halt { reason, .. } => panic!("{signature} {args:?}: {reason:?}"),
    }
}

/// Whether the word is an `int<bits>`.
fn fits(x: I256, bits: usize) -> bool {
    let half = I256::from_raw(U256::from(1) << (bits - 1));
    bits == 256 || x < half && x >= -half
}

/// The words next to each limit, of either width, and some between.
fn words() -> Vec<I256> {
    let near = [23, 24, 127, 128, 159, 160, 255].map(|bits| U256::from(1) << bits);
    let near = near.into_iter().flat_map(|p| [p - n(1), p, p + n(1), U256::ZERO.wrapping_sub(p), U256::ZERO.wrapping_sub(p + n(1))]);
    let small = [0, 1, 2, 7, 59, 60, 61, -1, -2, -7, -60, -887272, 887272].map(i);
    small.into_iter().chain(near).map(I256::from_raw).collect()
}

/// What Solidity gives for the operator on two numbers of `bits` bits.
fn expected(name: &str, a: I256, b: I256, bits: usize) -> Answer {
    if !fits(a, bits) || !fits(b, bits) {
        return Err(vec![]);
    }
    let result = match name {
        "add" => a.checked_add(b),
        "sub" => a.checked_sub(b),
        "mul" => a.checked_mul(b),
        _ if b.is_zero() => return panic(ZERO),
        "div" => a.checked_div(b),
        // `MIN % -1` is zero, and the division behind it overflows in Rust.
        _ => Some(if b == I256::MINUS_ONE { I256::ZERO } else { a % b }),
    };
    result.filter(|x| fits(*x, bits)).map_or(panic(OVERFLOW), |x| Ok(vec![x.into_raw()]))
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/signed check"]
fn operators_are_those_of_signed_numbers() {
    let mut world = world();
    for name in ["add", "sub", "mul", "div", "mod"] {
        for bits in [24, 256] {
            let signature = format!("{name}{bits}(int{bits},int{bits})");
            for a in words() {
                for b in words() {
                    let answer = send(&mut world, &signature, &[a.into_raw(), b.into_raw()]);

                    assert_eq!(answer, expected(name, a, b, bits), "{signature} {a} {b}");
                }
            }
        }
    }
}

#[test]
#[ignore = "requires the generated witness, run make -C tests/signed check"]
fn comparisons_and_casts_see_the_sign() {
    let mut world = world();
    for a in words() {
        for b in words() {
            let flags = [a < b, a <= b, a > b, a >= b, a == b, a != b].map(|holds| n(holds.into())).to_vec();
            let answer = if fits(a, 24) && fits(b, 24) { Ok(flags) } else { Err(vec![]) };
            assert_eq!(send(&mut world, "rank(int24,int24)", &[a.into_raw(), b.into_raw()]), answer, "{a} {b}");
        }
        let word = a.into_raw();
        let cast = |holds: bool| if holds { Ok(vec![word]) } else { Err(vec![]) };
        assert_eq!(send(&mut world, "toI24(int256)", &[word]), cast(fits(a, 24)), "{a}");
        assert_eq!(send(&mut world, "toU160(int256)", &[word]), cast(word < U256::from(1) << 160), "{a}");
        assert_eq!(send(&mut world, "fromU256(uint256)", &[word]), cast(word < U256::from(1) << 127), "{a}");
        assert_eq!(send(&mut world, "widen(int24)", &[word]), cast(fits(a, 24)), "{a}");
    }
}

/// The bits of a slot: signed fields are cut to their width, and a write of
/// one leaves the others.
#[test]
#[ignore = "requires the generated witness, run make -C tests/signed check"]
fn signed_fields_share_a_slot() {
    let mut world = world();
    let signature = "setTick(int24,int128,int56,int24,int8)";
    let base = U256::from_be_bytes(keccak(&[i(-60).to_be_bytes::<32>(), n(1).to_be_bytes::<32>()].concat()));
    world.set_storage(TARGET, base, n(9));

    let first = send(&mut world, signature, &[i(-60), i(-70), i(-5), i(-887272), i(-128)]);
    let second = send(&mut world, signature, &[i(-60), i(30), i(-6), i(887272), i(127)]);

    let mask = |bits: usize| (U256::from(1) << bits) - n(1);
    let net = (i(-40) & mask(128)) << 128 | n(9);
    let third = i(-6) & mask(56) | n(887272) << 56 | n(127) << 80 | n(1) << 88;
    assert_eq!((first, second), (Ok(vec![]), Ok(vec![])));
    assert_eq!([base, base + n(2)].map(|slot| world.storage(TARGET)[&slot]), [net, third]);
    assert_eq!(world.storage(TARGET)[&n(0)], (i(-60) & mask(24)) << 160);
    assert_eq!(send(&mut world, "ticks(int24)", &[i(-60)]), Ok(vec![n(9), i(-40), n(0), i(-6), n(887272), n(127), n(1)]));
    let below = encode("Below(int24,int24)", &[i(-887273), i(-887272)]);
    assert_eq!(send(&mut world, signature, &[i(-887273), i(0), i(0), i(0), i(0)]), Err(below));
}

/// One bit above the width of a member, for each member.
#[test]
#[ignore = "requires the generated witness, run make -C tests/signed check"]
fn a_member_that_is_too_large_reverts() {
    let mut world = world();
    let store = "store(bytes32,(uint128,uint128,uint128,uint128,uint128,uint128))";
    let good: Vec<U256> = (1..=7).map(n).collect();
    let sign = [n(27), n(1), n(1), n(1)];

    assert_eq!(send(&mut world, store, &good), Ok(vec![]));
    for at in 1..7 {
        let mut bad = good.clone();
        bad[at] |= U256::from(1) << 128;
        assert_eq!(send(&mut world, store, &bad), Err(vec![]), "member {at}");
    }
    for v in [256 + 27, 1 << 8] {
        assert_eq!(send(&mut world, "sign((uint8,bytes32,bytes32),bytes32)", &[&[n(v)], &sign[1..]].concat()), Err(vec![]));
    }
    assert_eq!(send(&mut world, "price(uint160,uint24)", &[n(0), n(1 << 24)]), Err(vec![]));
    assert_eq!(send(&mut world, "price(uint160,uint24)", &[U256::from(1) << 160, n(0)]), Err(vec![]));
}

/// The text of a revert, byte for byte.
#[test]
#[ignore = "requires the generated witness, run make -C tests/signed check"]
fn a_text_is_an_error_string() {
    let text = b"the lower tick of a range is below the upper";
    let mut said = encode("Error(string)", &[n(32), n(text.len() as u64)]);
    said.extend(text);
    said.resize(4 + 64 + 64, 0);

    let answer = send(&mut world(), "move((int24,int24,uint24),int128)", &[i(60), i(60), n(1), n(1)]);

    assert_eq!(answer, Err(said));
}

/// An answer that is no `int24`, and one that is.
#[test]
#[ignore = "requires the generated witness, run make -C tests/signed check"]
fn an_answer_is_checked() {
    for (word, answer) in [(i(-5), Ok(vec![i(55)])), (n(0xfffffb), Err(vec![])), (i(1 << 23), Err(vec![]))] {
        let mut world = world();
        world.deploy(ORACLE, &[&[0x7f][..], &word.to_be_bytes::<32>(), &from_hex("5f5260205ff3")].concat());

        let given = send(&mut world, "spacing(address,int24)", &[U256::from_be_slice(ORACLE.as_slice()), i(60)]);

        assert_eq!(given, answer, "{word}");
    }
}
