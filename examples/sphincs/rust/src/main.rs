//! Calls of the kernels of this example, laid out as Solidity's ABI lays
//! out their `bytes`: random words alone are no such call.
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
//!   sphincs-rs leaf <count>     leaf(h, pkSeed, leaf, treeWord, sig): any
//!                               encoding word, a valid key's seed, so that
//!                               each chain's prefix word ends in 1, and a
//!                               signature of 64 values of 16 bytes
//!   sphincs-rs leafone <byte>   one such call whose encoding is that byte
//!                               32 times, for its gas: 0 is three steps
//!                               of every chain, 170 one, 255 none
//!   sphincs-rs forged <file>    the first known answer of `kat.txt` eight
//!                               times over, each with one hex digit of its
//!                               signature changed, from its first bytes
//!                               to its last
//!   sphincs-rs calls <file> <0|1>  each line of the file, a key, a message
//!                               and a signature, as the call of `verify`
//!                               Solidity would make, with that answer
//!   sphincs-rs refused <file>   the first known answer of the file laid
//!                               out the ways the verifier's code tells
//!                               apart, each with what a call must do: a
//!                               revert with no data where the decoder
//!                               refuses the call, with `Error(string)` for
//!                               a signature of another length and a key
//!                               whose low halves are not zero, and 1
//!                               where the signature lies at another place
//!   sphincs-rs shaped <count>   calls of `verify` with a valid key's two
//!                               words, any message and any 7,740 bytes
//!
//! Each line of a climb is the call's data after the selector, as hex. No
//! answer is given: the kernels are run against Solidity. Half the seeds are
//! a valid key's (low 16 bytes zero) and half the leaves are below 2^10, as
//! the verifier's are; the rest are any words. A line of `calls` and of
//! `refused` ends in what the call must do, as `evmrun diff` reads it.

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

/// A call of `leaf`: the encoding, any word or one byte 32 times; a valid
/// key's seed; the leaf's index; the tree's word; and the 64 values of a
/// one-time signature as `bytes`.
fn one_time(rng: &mut Rng, encoding: Option<u8>) -> Vec<[u8; 32]> {
    let h = encoding.map_or_else(|| rng.word(), |byte| [byte; 32]);
    let mut seed = rng.word();
    seed[16..].fill(0);
    let leaf = if rng.next() % 2 == 0 { number(rng.next() % 1024) } else { rng.word() };
    let mut words = vec![h, seed, leaf, rng.word(), number(32 * 5), number(1024)];
    words.extend((0..32).map(|_| rng.word()));
    words
}

/// The hex digits of a signature (15,480 of them) that `forged` changes,
/// one in each copy.
const FORGED: [usize; 8] = [10, 40, 200, 8500, 8900, 11000, 13200, 15470];

/// The bytes a string of hex digits writes.
fn unhex(text: &str) -> Vec<u8> {
    (0..text.len() / 2).map(|at| u8::from_str_radix(&text[2 * at..2 * at + 2], 16).expect("hex")).collect()
}

fn digits(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// A word with these bytes first and zeros after.
fn high(bytes: &[u8]) -> [u8; 32] {
    let mut word = [0u8; 32];
    word[..bytes.len()].copy_from_slice(bytes);
    word
}

/// The length of a signature.
const SIGNATURE: u64 = 7740;

/// A call of `verify` after its selector.
struct VerifyCall {
    seed: [u8; 32],
    root: [u8; 32],
    message: Vec<u8>,
    /// The word that says where the signature lies: 128 from Solidity.
    offset: [u8; 32],
    /// Where the word of the length is put: at the offset, from Solidity.
    at: usize,
    length: [u8; 32],
    /// What follows the length: from Solidity the signature and four zeros.
    tail: Vec<u8>,
}

impl VerifyCall {
    /// The call Solidity makes for a key (the root, then the seed), a
    /// message and a signature.
    fn standard(key: &[u8], message: &[u8], signature: &[u8]) -> VerifyCall {
        VerifyCall {
            seed: high(&key[16..]),
            root: high(&key[..16]),
            message: message.to_vec(),
            offset: number(128),
            at: 128,
            length: number(signature.len() as u64),
            tail: [signature, &[0u8; 4][..]].concat(),
        }
    }

    fn body(&self) -> Vec<u8> {
        let mut body = [&self.seed[..], &self.root[..], &self.message[..], &self.offset[..]].concat();
        body.resize(self.at, 0);
        body.extend(self.length);
        body.extend(&self.tail);
        body
    }
}

/// The bytes of Solidity's `Error(string)` with a text of at most 32 bytes.
fn error(text: &str) -> Vec<u8> {
    [&[0x08, 0xc3, 0x79, 0xa0][..], &number(32), &number(text.len() as u64), &high(text.as_bytes())].concat()
}

/// The known answers of a file, a line each: key, message, signature.
fn answers(file: &str) -> Vec<(Vec<u8>, Vec<u8>, Vec<u8>)> {
    let text = std::fs::read_to_string(file).expect("the known answers");
    let line = |line: &str| {
        let fields: Vec<Vec<u8>> = line.split(' ').map(unhex).collect();
        (fields[0].clone(), fields[1].clone(), fields[2].clone())
    };
    text.lines().map(line).collect()
}

/// The number 2^64, the least the decoder refuses as an offset or a length.
fn two_64() -> [u8; 32] {
    let mut word = [0u8; 32];
    word[23] = 1;
    word
}

/// See the top of this file.
fn refused(key: &[u8], message: &[u8], signature: &[u8]) {
    let usual = || VerifyCall::standard(key, message, signature);
    let say = |call: VerifyCall, what: &str| println!("{} {what}", digits(&call.body()));
    let (no_data, accepted) = ("revert", digits(&number(1)));
    let length = format!("revert:{}", digits(&error("Invalid sig length")));
    let public_key = format!("revert:{}", digits(&error("Invalid public key")));
    let whole = usual().body();
    let longer = [signature, &[0u8; 68][..]].concat();

    // The decoder: fewer than four words; a signature's offset of 2^64 or
    // more, and one that leaves no word of length within the data; a length
    // of 2^64 or more; a signature that ends past the data. The offset 0
    // reads the seed's word as the length.
    println!("{} {no_data}", digits(&whole[..1]));
    println!("{} {no_data}", digits(&whole[..127]));
    say(VerifyCall { offset: two_64(), ..usual() }, no_data);
    say(VerifyCall { offset: high(&[0x80]), ..usual() }, no_data);
    say(VerifyCall { offset: number(whole.len() as u64 + 4 - 35), ..usual() }, no_data);
    say(VerifyCall { length: two_64(), ..usual() }, no_data);
    say(VerifyCall { length: high(&[0x80]), ..usual() }, no_data);
    say(VerifyCall { tail: signature[..signature.len() - 1].to_vec(), ..usual() }, no_data);
    say(VerifyCall { length: number(SIGNATURE + 1), tail: signature.to_vec(), ..usual() }, no_data);
    say(VerifyCall { offset: number(0), ..usual() }, no_data);

    // The signature's length, where the decoder is content: one byte less,
    // one more, none, a word more; and the offset 96, where the length read
    // is the offset's own word.
    say(VerifyCall { length: number(SIGNATURE - 1), ..usual() }, &length);
    say(VerifyCall { length: number(SIGNATURE + 1), tail: longer.clone(), ..usual() }, &length);
    say(VerifyCall { length: number(0), ..usual() }, &length);
    say(VerifyCall { length: number(SIGNATURE + 32), tail: longer.clone(), ..usual() }, &length);
    say(VerifyCall { offset: number(96), ..usual() }, &length);

    // The key: a bit in the low half of the seed's word, of the root's, of
    // both. A length that is wrong too is said first.
    let (mut low_seed, mut low_root, mut mid_seed) = (usual().seed, usual().root, usual().seed);
    (low_seed[31], low_root[31], mid_seed[16]) = (1, 1, 0x80);
    say(VerifyCall { seed: low_seed, ..usual() }, &public_key);
    say(VerifyCall { root: low_root, ..usual() }, &public_key);
    say(VerifyCall { seed: low_seed, root: low_root, ..usual() }, &public_key);
    say(VerifyCall { seed: mid_seed, ..usual() }, &public_key);
    say(VerifyCall { seed: low_seed, length: number(SIGNATURE - 1), ..usual() }, &length);

    // The signature elsewhere: with no bytes after it, with more than four,
    // a word later, and a byte later, at no multiple of 32.
    say(VerifyCall { tail: signature.to_vec(), ..usual() }, &accepted);
    say(VerifyCall { tail: longer, ..usual() }, &accepted);
    say(VerifyCall { offset: number(160), at: 160, ..usual() }, &accepted);
    say(VerifyCall { offset: number(129), at: 129, tail: signature.to_vec(), ..usual() }, &accepted);
}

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
        (Some("leaf"), Some(count)) => {
            for _ in 0..count {
                println!("{}", hex(&one_time(&mut rng, None)));
            }
        }
        (Some("leafone"), Some(byte)) => println!("{}", hex(&one_time(&mut rng, Some(byte as u8)))),
        (Some("calls"), _) => {
            let answer = number(args[3].parse::<u64>().expect("the answer, 0 or 1"));
            for (key, message, signature) in answers(&args[2]) {
                println!("{} {}", digits(&VerifyCall::standard(&key, &message, &signature).body()), digits(&answer));
            }
        }
        (Some("refused"), _) => {
            let (key, message, signature) = answers(&args[2]).swap_remove(0);
            refused(&key, &message, &signature);
        }
        (Some("shaped"), Some(count)) => {
            for _ in 0..count {
                let key = rng.word();
                let message = rng.word();
                let signature: Vec<u8> = (0..SIGNATURE.div_ceil(32)).flat_map(|_| rng.word()).take(SIGNATURE as usize).collect();
                println!("{}", digits(&VerifyCall::standard(&key, &message, &signature).body()));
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
            eprintln!("usage: sphincs-rs climb8 <count> | climb <count> | one <height> | chain <count> | leaf <count> | leafone <byte> | forged <file> | calls <file> <0|1> | refused <file> | shaped <count>");
            std::process::exit(1);
        }
    }
}
