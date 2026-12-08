//! Calls of `verify(uint256 root, uint256 depth, uint256 leaf, uint256[]
//! proofSiblings, uint8[] proofPathIndices)`, each with what it must do.
//! Random words are no path and no arrays, so these are all `evmrun diff`
//! runs.
//!
//!   imt-rs paths <PoseidonT3 code> <count>         calls of every kind in turn, of every
//!                                                  depth from 0 to 32 in turn
//!   imt-rs paths <PoseidonT3 code> <count> <kind>  calls of one kind
//!   imt-rs path <PoseidonT3 code> <depth>          one path that leads to its root
//!
//! Each line is the call's data after the selector, as hex, as the ABI
//! encodes the five arguments; `paths` adds the word returned, or
//! `revert:` and the four bytes of the error. The kinds:
//!
//!   true      a path that leads to the root: 1
//!   sibling   one sibling another number below the modulus: 0
//!   leaf      the leaf another number below the modulus: 0
//!   root      the root another number: 0
//!   turned    one index turned, 0 for 1 or 1 for 0: 0
//!   index     one index neither 0 nor 1: WrongMerkleProofPath
//!   great     one sibling not below the modulus: ValueGreaterThanSnarkScalarField
//!   leaf-great       the leaf not below the modulus: the same
//!   siblings-length  a sibling fewer or more than the depth: WrongMerkleProofPath
//!   indices-length   an index fewer or more than the depth: the same
//!   both      a sibling not below the modulus and an index neither 0 nor
//!             1: the error of the level that comes first, the sibling's
//!             where they are the same
//!   leaf-and-length  the leaf not below the modulus and the indices of
//!             another length: ValueGreaterThanSnarkScalarField
//!   depth     the depth another number than both lengths: WrongMerkleProofPath
//!
//! With no level, a kind that changes a level is a path that leads to its
//! root. The hash of a level is what the code given computes: the library
//! as deployed, run here in revm.

use evmrun::{from_hex, load_code, to_hex, World};
use ruint::aliases::U256;

const KINDS: [&str; 13] = [
    "true", "sibling", "leaf", "root", "turned", "index", "great", "leaf-great", "siblings-length", "indices-length", "both",
    "leaf-and-length", "depth",
];
/// `ValueGreaterThanSnarkScalarField()` and `WrongMerkleProofPath()`.
const TOO_GREAT: &str = "revert:8c3738da";
const WRONG_PATH: &str = "revert:776891e3";
/// The deepest tree the library makes.
const MAX_DEPTH: u64 = 32;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn word(&mut self) -> U256 {
        U256::from_limbs([self.next(), self.next(), self.next(), self.next()])
    }
}

/// The BN254 scalar field's order.
fn modulus() -> U256 {
    U256::from_str_radix("30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001", 16).expect("the modulus")
}

/// `hash(uint256[2])` of the library's code.
fn hash(library: &World, a: U256, b: U256) -> U256 {
    let call = [from_hex("561558fe"), a.to_be_bytes::<32>().to_vec(), b.to_be_bytes::<32>().to_vec()].concat();
    let outcome = library.call(&call);
    assert!(outcome.error.is_none() && outcome.output.len() == 32, "the library's hash: {:?}", outcome.error);
    U256::from_be_slice(&outcome.output)
}

/// A call of `kind` and of `depth` levels, and what it must do.
fn call(library: &World, rng: &mut Rng, depth: u64, kind: &str) -> (String, String) {
    let p = modulus();
    let n = depth as usize;
    let mut leaf = rng.word() % p;
    let mut siblings: Vec<U256> = (0..n).map(|_| rng.word() % p).collect();
    let mut indices: Vec<U256> = (0..n).map(|_| U256::from(rng.next() & 1)).collect();
    let mut node = leaf;
    for (sibling, index) in siblings.iter().zip(&indices) {
        node = if index.is_zero() { hash(library, node, *sibling) } else { hash(library, *sibling, node) };
    }
    let (mut root, mut said) = (node, U256::from(depth));
    let (at, other) = if n == 0 { (0, 0) } else { ((rng.next() % depth) as usize, (rng.next() % depth) as usize) };
    // A number not below the modulus: the modulus itself one time in four.
    let great = if rng.next() & 3 == 0 { p } else { p + rng.word() % (U256::MAX - p + U256::from(1)) };
    let another = |x: U256, rng: &mut Rng| (x + U256::from(1) + rng.word() % (p - U256::from(1))) % p;
    let mut expected = String::from(if kind == "true" || n == 0 { "1" } else { "0" });
    match kind {
        "true" => {}
        "sibling" if n > 0 => siblings[at] = another(siblings[at], rng),
        "leaf" => (leaf, expected) = (another(leaf, rng), "0".into()),
        "root" => (root, expected) = (if rng.next() & 1 == 0 { another(root, rng) } else { root ^ (U256::from(1) << (rng.next() % 256) as usize) }, "0".into()),
        "turned" if n > 0 => indices[at] = U256::from(1) - indices[at],
        "index" if n > 0 => (indices[other], expected) = (U256::from(2 + rng.next() % 254), WRONG_PATH.into()),
        "great" if n > 0 => (siblings[at], expected) = (great, TOO_GREAT.into()),
        "both" if n > 0 => {
            indices[other] = U256::from(2 + rng.next() % 254);
            siblings[at] = great;
            expected = if at <= other { TOO_GREAT.into() } else { WRONG_PATH.into() };
        }
        "leaf-great" | "leaf-and-length" => (leaf, expected) = (great, TOO_GREAT.into()),
        "siblings-length" | "indices-length" => expected = WRONG_PATH.into(),
        "depth" => (said, expected) = (if rng.next() & 1 == 0 { U256::from(depth + 1) } else { rng.word() | U256::from(64) }, WRONG_PATH.into()),
        "sibling" | "turned" | "index" | "great" | "both" => {}
        other => panic!("no kind {other}"),
    }
    // A length one more, or one fewer where there is one to drop.
    let mut resize = |list: &mut Vec<U256>, fill: U256| {
        if list.is_empty() || rng.next() & 1 == 0 { list.push(fill) } else { list.truncate(list.len() - 1) }
    };
    if kind == "siblings-length" {
        resize(&mut siblings, p - U256::from(5));
    }
    if kind == "indices-length" || kind == "leaf-and-length" {
        resize(&mut indices, U256::from(1));
    }
    let offset = |words: usize| U256::from(32 * words);
    let mut words = vec![root, said, leaf, offset(5), offset(6 + siblings.len()), U256::from(siblings.len())];
    words.extend(&siblings);
    words.push(U256::from(indices.len()));
    words.extend(&indices);
    let data: Vec<u8> = words.iter().flat_map(|word| word.to_be_bytes::<32>()).collect();
    let expected = match expected.as_str() {
        "1" | "0" => format!("{:064x}", expected.parse::<u8>().expect("a bit")),
        _ => expected,
    };
    (to_hex(&data), expected)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let library = |path: &str| World::new(&load_code(path));
    match args.get(1).map(String::as_str) {
        Some("paths") => {
            let (library, count) = (library(&args[2]), args[3].parse::<u64>().expect("a count"));
            let mut rng = Rng(0x243f6a8885a308d3);
            for k in 0..count {
                // Every kind at every depth: 13 and 33 share no factor.
                let kind = args.get(4).map_or(KINDS[(k % 13) as usize], String::as_str);
                let (data, expected) = call(&library, &mut rng, k % (MAX_DEPTH + 1), kind);
                println!("{data} {expected}");
            }
        }
        Some("path") => {
            let mut rng = Rng(0x13198a2e03707344);
            println!("{}", call(&library(&args[2]), &mut rng, args[3].parse().expect("a depth"), "true").0);
        }
        _ => eprintln!("usage: imt-rs paths <PoseidonT3 code> <count> [<kind>] | path <PoseidonT3 code> <depth>"),
    }
}
