//! Calls of `verify(bytes32[] proof, bytes32 root, bytes32 leaf)`, each with
//! what it must answer. Random words are no path that leads anywhere, so
//! these go first in `evmrun diff`.
//!
//!   merkle-rs paths <count>      paths of every depth up to 40: most lead to
//!                                the root, the rest have a word of the path
//!                                or the root changed
//!   merkle-rs paths <count> bad  one call in three is one Solidity refuses,
//!                                and must revert with no data
//!   merkle-rs path <depth>       one path that leads to the root, as hex
//!   merkle-rs paths-at <count>   the same for `verifyAt(bytes32[] proof,
//!                                bytes32 root, bytes32 leaf, uint256 index)`,
//!                                with an index of any size
//!   merkle-rs path-at <depth>    one such path that leads to the root
//!
//! Each line is the call's data after the selector, as hex, then the word
//! returned, or `revert`. Two words are hashed the smaller first; with an
//! index, the node first where the bit of the index for its level is 0.

use evmrun::keccak;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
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

/// What a leaf and a path hash up to.
fn root_of(leaf: [u8; 32], path: &[[u8; 32]]) -> [u8; 32] {
    path.iter().fold(leaf, |node, sibling| {
        let (low, high) = if node <= *sibling { (node, *sibling) } else { (*sibling, node) };
        keccak(&[low, high].concat())
    })
}

/// What a leaf at place `index` and a path hash up to: the lowest bit of the
/// index orders a level's two words, and a level halves it.
fn root_at(leaf: [u8; 32], index: [u8; 32], path: &[[u8; 32]]) -> [u8; 32] {
    let bit = |level: usize| level < 256 && index[31 - level / 8] >> (level % 8) & 1 == 1;
    path.iter().enumerate().fold(leaf, |node, (level, sibling)| {
        let (left, right) = if bit(level) { (*sibling, node) } else { (node, *sibling) };
        keccak(&[left, right].concat())
    })
}

/// The words of a call with an index: where the path starts, the root, the
/// leaf, the index, the path's length and the path.
fn call_at(root: [u8; 32], leaf: [u8; 32], index: [u8; 32], path: &[[u8; 32]]) -> Vec<[u8; 32]> {
    let mut words = vec![number(32 * 4), root, leaf, index, number(path.len() as u64)];
    words.extend(path);
    words
}

/// A call's words: where the path starts, the root, the leaf, then `skip`
/// other words, the path's length and the path.
fn call(rng: &mut Rng, skip: usize, root: [u8; 32], leaf: [u8; 32], length: u64, path: &[[u8; 32]]) -> Vec<[u8; 32]> {
    let mut words = vec![number(32 * (3 + skip as u64)), root, leaf];
    words.extend((0..skip).map(|_| rng.word()));
    words.push(number(length));
    words.extend(path);
    words
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut rng = Rng(0x2545f4914f6cdd1d);
    if let (Some("path"), Some(depth)) = (args.get(1).map(String::as_str), args.get(2).and_then(|n| n.parse::<u64>().ok())) {
        let (leaf, path): ([u8; 32], Vec<[u8; 32]>) = (rng.word(), (0..depth).map(|_| rng.word()).collect());
        println!("{}", hex(&call(&mut rng, 0, root_of(leaf, &path), leaf, depth, &path)));
        return;
    }
    if let (Some("path-at"), Some(depth)) = (args.get(1).map(String::as_str), args.get(2).and_then(|n| n.parse::<u64>().ok())) {
        let (leaf, index, path): ([u8; 32], [u8; 32], Vec<[u8; 32]>) = (rng.word(), rng.word(), (0..depth).map(|_| rng.word()).collect());
        println!("{}", hex(&call_at(root_at(leaf, index, &path), leaf, index, &path)));
        return;
    }
    if let (Some("paths-at"), Some(count)) = (args.get(1).map(String::as_str), args.get(2).and_then(|n| n.parse::<u64>().ok())) {
        for _ in 0..count {
            let (leaf, mut index) = (rng.word(), rng.word());
            // An index of every size: a small one has only zeros past its bits.
            let keep = rng.below(33) as usize;
            index[..32 - keep].fill(0);
            let mut path: Vec<[u8; 32]> = (0..rng.below(41)).map(|_| rng.word()).collect();
            let mut root = root_at(leaf, index, &path);
            // One in four does not lead to the root: a word of the path, the
            // root, or a bit of the index within the depth is another.
            let mut leads = true;
            if rng.below(4) == 0 {
                leads = false;
                match (path.len() as u64, rng.below(3)) {
                    (0, _) | (_, 0) => root[rng.below(32) as usize] ^= 1,
                    (depth, 1) => path[rng.below(depth) as usize][rng.below(32) as usize] ^= 1,
                    (depth, _) => {
                        let level = rng.below(depth) as usize;
                        index[31 - level / 8] ^= 1 << (level % 8);
                    }
                }
            }
            println!("{} {}", hex(&call_at(root, leaf, index, &path)), hex(&[number(leads as u64)]));
        }
        return;
    }
    let (Some("paths"), Some(count)) = (args.get(1).map(String::as_str), args.get(2).and_then(|n| n.parse::<u64>().ok())) else {
        eprintln!("usage: merkle-rs paths <count> [bad] | path <depth> | paths-at <count> | path-at <depth>");
        std::process::exit(1);
    };
    let bad = args.get(3).map(String::as_str) == Some("bad");
    for round in 0..count {
        let leaf = rng.word();
        let mut path: Vec<[u8; 32]> = (0..rng.below(41)).map(|_| rng.word()).collect();
        let mut root = root_of(leaf, &path);
        let depth = path.len() as u64;
        if bad && round % 3 == 2 {
            // What Solidity refuses: a start or a length no array has, a
            // length the data does not hold, a start past the data.
            let huge = {
                let mut word = [0u8; 32];
                word[23] = 1;
                word
            };
            let mut words = call(&mut rng, 0, root, leaf, depth, &path);
            match rng.below(4) {
                0 => words[0] = huge,
                1 => words[3] = huge,
                2 => words[3] = number(depth + 1 + rng.below(3)),
                _ => words[0] = number(32 * (4 + depth + 1 + rng.below(4))),
            }
            println!("{} revert", hex(&words));
            continue;
        }
        // One in four does not lead to the root: a word of the path or the root is another.
        let mut leads = true;
        if rng.below(4) == 0 {
            leads = false;
            if path.is_empty() || rng.below(2) == 0 {
                root[rng.below(32) as usize] ^= 1;
            } else {
                let at = rng.below(depth) as usize;
                path[at][rng.below(32) as usize] ^= 1;
            }
        }
        let skip = if rng.below(4) == 0 { rng.below(3) as usize } else { 0 };
        println!("{} {}", hex(&call(&mut rng, skip, root, leaf, depth, &path)), hex(&[number(leads as u64)]));
    }
}
