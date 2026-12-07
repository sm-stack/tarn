//! Calls of `verify(bytes32 pkSeed, bytes32 pkRoot, bytes32 message, bytes
//! sig)`, laid out as Solidity's ABI lays them out and the ways it does not.
//!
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
//!   sphincs-rs signed <keys> <each>  signatures made here (`sign.rs`): so
//!                               many keys, each signing so many messages
//!   sphincs-rs changed <file>   each line of the file 24 times over, each
//!                               with one bit changed: in a FORS tree's
//!                               secret and in its path, in each layer's
//!                               counter, chain values and path, twice
//!                               each, and in the root and in the message
//!
//! A line of `calls` and of `refused` is the call's data after the
//! selector, as hex, and what the call must do, as `evmrun diff` reads it.
//! A line of `forged`, `signed` and `changed` is a line of `kat.txt`: the
//! key (the root, then the seed), the message, the signature.

mod sign;

use std::sync::atomic::{AtomicUsize, Ordering};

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
const SIGNATURE: u64 = sign::SIGNATURE as u64;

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

/// What `work` gives each of `count` numbers, in their order, computed on
/// every processor.
fn each<T: Send>(count: usize, work: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let (next, workers) = (AtomicUsize::new(0), std::thread::available_parallelism().map_or(1, |n| n.get()));
    let run = || {
        let mut done = Vec::new();
        loop {
            let at = next.fetch_add(1, Ordering::Relaxed);
            if at >= count {
                return done;
            }
            done.push((at, work(at)));
        }
    };
    let mut all: Vec<(usize, T)> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers).map(|_| scope.spawn(run)).collect();
        handles.into_iter().flat_map(|handle| handle.join().expect("a worker")).collect()
    });
    all.sort_by_key(|&(at, _)| at);
    all.into_iter().map(|(_, value)| value).collect()
}

/// The stretches of a signature `changed` changes a bit in, each by its
/// first byte and its length: of a FORS tree its secret and its path, and
/// of each layer its counter, its 64 chain values and its path.
fn stretches(tree: usize) -> Vec<(usize, usize)> {
    let opening = 16 + 176 * tree;
    let mut all = vec![(opening, 16), (opening + 16, 160)];
    for (layer, path) in [(4240, 128), (5396, 128), (6552, 160)] {
        all.extend([(layer, 4), (layer + 4, 1024), (layer + 1028, path)]);
    }
    all
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let count = args.get(2).and_then(|n| n.parse::<u64>().ok());
    let mut rng = Rng(0x2545f4914f6cdd1d);
    match (args.get(1).map(String::as_str), count) {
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
        (Some("signed"), Some(keys)) => {
            let per: usize = args[3].parse().expect("how many messages a key signs");
            let seeds: Vec<[u8; 32]> = (0..keys).map(|_| rng.word()).collect();
            let messages: Vec<[u8; 32]> = (0..keys as usize * per).map(|_| rng.word()).collect();
            let keys = each(seeds.len(), |at| sign::Key::of(&seeds[at]));
            let signatures = each(messages.len(), |at| keys[at / per].sign(&messages[at]));
            for (at, signature) in signatures.iter().enumerate() {
                println!("{} {} {}", digits(&keys[at / per].public()), digits(&messages[at]), digits(signature));
            }
        }
        (Some("changed"), _) => {
            for (key, message, signature) in answers(&args[2]) {
                // The stretches of a signature, then the root and the message.
                let places = stretches(rng.next() as usize % 24);
                for turn in 0..24 {
                    let (mut key, mut message, mut signature) = (key.clone(), message.clone(), signature.clone());
                    let bit = 1u8 << (rng.next() % 8);
                    match turn % (places.len() + 2) {
                        place if place < places.len() => {
                            let (from, length) = places[place];
                            signature[from + rng.next() as usize % length] ^= bit;
                        }
                        place if place == places.len() => key[rng.next() as usize % 16] ^= bit,
                        _ => message[rng.next() as usize % 32] ^= bit,
                    }
                    println!("{} {} {}", digits(&key), digits(&message), digits(&signature));
                }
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
            eprintln!("usage: sphincs-rs forged <file> | calls <file> <0|1> | refused <file> | signed <keys> <each> | changed <file>");
            std::process::exit(1);
        }
    }
}
