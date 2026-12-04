//! Calls of the tree climbs of `Pieces.lean`, laid out as Solidity's ABI lays
//! out their `bytes path`: random words alone are no such call.
//!
//!   sphincs-rs climb8 <count>   climb8(pkSeed, treeWord, leaf, cur, path), a
//!                               path of eight nodes
//!   sphincs-rs climb <count>    climb(pkSeed, treeWord, leaf, cur, height,
//!                               path), heights 0 to 24
//!   sphincs-rs one <height>     one call of `climb`, for its gas
//!   sphincs-rs chain <count>    chain(a, sigma, n): a prefix word whose
//!                               last byte is 1, as a chain's at step 0 is,
//!                               any word, and a count that is 0 to 4 or,
//!                               one time in eight, any word
//!   sphincs-rs forged <file>    the first known answer of `kat.txt` eight
//!                               times over, each with one hex digit of its
//!                               signature changed, from its first bytes
//!                               to its last
//!
//! Each line of a climb is the call's data after the selector, as hex. No
//! answer is given: the kernels are run against Solidity. Half the seeds are
//! a valid key's (low 16 bytes zero) and half the leaves are below 2^10, as
//! the verifier's are; the rest are any words.

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn word(&mut self) -> [u8; 32] {
        let mut word = [0u8; 32];
        for chunk in word.chunks_mut(8) {
            chunk.copy_from_slice(&self.next().to_be_bytes());
        }
        word
    }
}

fn number(n: u64) -> [u8; 32] {
    let mut word = [0u8; 32];
    word[24..].copy_from_slice(&n.to_be_bytes());
    word
}

fn hex(words: &[[u8; 32]]) -> String {
    words.iter().flat_map(|word| word.iter()).map(|byte| format!("{byte:02x}")).collect()
}

/// The seed, the tree's word, the leaf's index and the node to climb from.
fn start(rng: &mut Rng) -> Vec<[u8; 32]> {
    let mut seed = rng.word();
    if rng.next() % 2 == 0 {
        seed[16..].fill(0);
    }
    let leaf = if rng.next() % 2 == 0 { number(rng.next() % 1024) } else { rng.word() };
    vec![seed, rng.word(), leaf, rng.word()]
}

/// A path of `height` nodes of 16 bytes as `bytes`: its length, then its
/// bytes in whole words, the last filled with zeros.
fn path(rng: &mut Rng, height: u64) -> Vec<[u8; 32]> {
    let mut words = vec![number(16 * height)];
    for at in 0..height.div_ceil(2) {
        let mut word = rng.word();
        if 2 * at + 1 == height {
            word[16..].fill(0);
        }
        words.push(word);
    }
    words
}

/// The hex digits of a signature (15,480 of them) that `forged` changes,
/// one in each copy.
const FORGED: [usize; 8] = [10, 40, 200, 8500, 8900, 11000, 13200, 15470];

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let count = args.get(2).and_then(|n| n.parse::<u64>().ok());
    let mut rng = Rng(0x2545f4914f6cdd1d);
    match (args.get(1).map(String::as_str), count) {
        (Some("climb8"), Some(count)) => {
            for _ in 0..count {
                let mut words = start(&mut rng);
                words.push(number(32 * 5));
                words.extend(path(&mut rng, 8));
                println!("{}", hex(&words));
            }
        }
        (Some("climb"), Some(count)) => {
            for _ in 0..count {
                let mut words = start(&mut rng);
                let height = rng.next() % 25;
                words.extend([number(height), number(32 * 6)]);
                words.extend(path(&mut rng, height));
                println!("{}", hex(&words));
            }
        }
        (Some("one"), Some(height)) => {
            let mut words = start(&mut rng);
            words.extend([number(height), number(32 * 6)]);
            words.extend(path(&mut rng, height));
            println!("{}", hex(&words));
        }
        (Some("chain"), Some(count)) => {
            for _ in 0..count {
                let mut prefix = rng.word();
                prefix[31] = 1;
                let steps = if rng.next() % 8 == 0 { rng.word() } else { number(rng.next() % 5) };
                println!("{}", hex(&[prefix, rng.word(), steps]));
            }
        }
        (Some("forged"), _) => {
            let text = std::fs::read_to_string(&args[2]).expect("the known answers");
            let fields: Vec<&str> = text.lines().next().expect("a known answer").split(' ').collect();
            let (key, message, signature) = (fields[0], fields[1], fields[2]);
            for at in FORGED {
                let mut digits: Vec<char> = signature.chars().collect();
                let digit = digits[at].to_digit(16).expect("a hex digit");
                digits[at] = char::from_digit(digit ^ 1, 16).unwrap();
                println!("{key} {message} {}", digits.iter().collect::<String>());
            }
        }
        _ => {
            eprintln!("usage: sphincs-rs climb8 <count> | climb <count> | one <height> | chain <count> | forged <file>");
            std::process::exit(1);
        }
    }
}
