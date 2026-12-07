//! leanSPHINCS at the layered parameters (24 FORS trees of height 10, 64
//! chains of four positions with digits that sum to 128, three layers of
//! heights 8, 8 and 10 from the bottom): a key from a seed, a signature of a
//! message, and whether a signature is one. Written from EthLib's definition
//! as `../../spec` keeps it. That keeps verification and the parts of
//! signing, not key generation: a seed is hashed after the scheme's name,
//! and the public parameter is the hash of that under a parameter of zeros,
//! as the verifier's repository does it. Signing has no choice in it, and
//! the six known answers are what their seeds sign here, byte for byte
//! (a test below).
//!
//! Nothing here is trusted and nothing is proved of it. A signature it
//! writes is an input: the verifier's code accepting it is the check.

use evmrun::keccak;

pub type Digest = [u8; 16];

/// The bytes of a signature: a randomizer, 24 openings of 11 values, and
/// three layers of a counter, 64 chain values and a path.
pub const SIGNATURE: usize = 16 + TREES * 16 * (FORS_HEIGHT + 1) + 3 * (4 + 16 * CHAINS) + 16 * (8 + 8 + 10);

const TREES: usize = 24;
const FORS_HEIGHT: usize = 10;
const CHAINS: usize = 64;
const TOP: u8 = 3;
const TARGET: u32 = 128;
/// The height of each layer's tree, the bottom's first, and the bits of
/// the index below each layer.
const HEIGHT: [usize; 3] = [8, 8, 10];
const BELOW: [usize; 3] = [0, 8, 16];

/// What a hash computes, as the byte of its address says it.
const PRF: u8 = 0;
const CHAIN: u8 = 1;
const LEAF: u8 = 2;
const NODE: u8 = 3;
const ENCODING: u8 = 4;
const PARAM: u8 = 5;
const RND: u8 = 7;
const MSG: u8 = 12;
const FORS_PRF: u8 = 14;
const FORS_LEAF: u8 = 15;
const FORS_NODE: u8 = 17;

/// An address: `lo` in 4 bytes, `hi` in 3, the kind with a chain's step,
/// the layer, the tree in 4, three zeros; every field little end first.
fn address(kind: u8, step: u8, layer: u8, tree: u32, hi: u32, lo: u32) -> [u8; 16] {
    let mut bytes = [0u8; 16];
    bytes[..4].copy_from_slice(&lo.to_le_bytes());
    bytes[4..7].copy_from_slice(&hi.to_le_bytes()[..3]);
    bytes[7] = kind + 32 * step;
    bytes[8] = layer;
    bytes[9..13].copy_from_slice(&tree.to_le_bytes());
    bytes
}

/// Keccak-256 of the parameter, an address and a payload.
fn whole(param: &Digest, address: [u8; 16], payload: &[&[u8]]) -> [u8; 32] {
    let mut input = [&param[..], &address[..]].concat();
    for part in payload {
        input.extend_from_slice(part);
    }
    keccak(&input)
}

fn half(word: &[u8; 32], which: usize) -> Digest {
    word[16 * which..16 * which + 16].try_into().unwrap()
}

/// The scheme's hash: the first 16 bytes of `whole`.
fn th(param: &Digest, address: [u8; 16], payload: &[&[u8]]) -> Digest {
    half(&whole(param, address, payload), 0)
}

/// A one-time key: a leaf of a tree of a layer.
#[derive(Clone, Copy)]
struct Ots {
    layer: usize,
    tree: u32,
    leaf: u32,
}

impl Ots {
    /// The key of a layer on the way from a bottom leaf up.
    fn on_way(layer: usize, index: u32) -> Ots {
        let leaf = (index >> BELOW[layer]) & ((1 << HEIGHT[layer]) - 1);
        Ots { layer, tree: index >> (BELOW[layer] + HEIGHT[layer]), leaf }
    }

    fn address(&self, kind: u8, step: u8, hi: u32) -> [u8; 16] {
        address(kind, step, self.layer as u8, self.tree, hi, self.leaf)
    }
}

/// The 64 digits of two bits of a digest read little end first, where they
/// sum to the target.
fn codeword(digest: &Digest) -> Option<[u8; CHAINS]> {
    let digits: [u8; CHAINS] = std::array::from_fn(|i| (digest[i / 4] >> (2 * (i % 4))) & 3);
    (digits.iter().map(|&digit| digit as u32).sum::<u32>() == TARGET).then_some(digits)
}

fn encoding(param: &Digest, key: Ots, message: &[u8], counter: u32) -> Option<[u8; CHAINS]> {
    codeword(&th(param, key.address(ENCODING, 0, 0), &[message, &counter.to_le_bytes()]))
}

/// A chain's value `steps` positions after the one at position `from`.
fn walk(param: &Digest, key: Ots, chain: usize, from: u8, steps: u8, value: Digest) -> Digest {
    (from..from + steps).fold(value, |value, at| th(param, key.address(CHAIN, at, chain as u32), &[&value]))
}

fn ots_leaf(param: &Digest, key: Ots, ends: &[Digest]) -> Digest {
    th(param, key.address(LEAF, 0, 0), &[&ends.concat()])
}

fn tree_node(param: &Digest, layer: usize, tree: u32, level: usize, at: u32, left: &Digest, right: &Digest) -> Digest {
    th(param, address(NODE, 0, layer as u8, tree, level as u32, at), &[left, right])
}

fn fors_leaf(param: &Digest, index: u32, tree: usize, leaf: u32, secret: &Digest) -> Digest {
    th(param, address(FORS_LEAF, 0, 0, 0, tree as u32 + 64 * leaf, index), &[secret])
}

fn fors_node(param: &Digest, index: u32, tree: usize, level: usize, at: u32, left: &Digest, right: &Digest) -> Digest {
    th(param, address(FORS_NODE, 0, 0, 0, tree as u32 + 64 * (level as u32 + 16 * at), index), &[left, right])
}

/// The levels of a tree over some leaves, up to the level of `top` nodes:
/// a node from its two children, told its level and its place.
fn levels(leaves: Vec<Digest>, top: usize, node: impl Fn(usize, u32, &Digest, &Digest) -> Digest) -> Vec<Vec<Digest>> {
    let mut all = vec![leaves];
    while all.last().unwrap().len() > top {
        let below = all.last().unwrap();
        let next = (0..below.len() / 2).map(|at| node(all.len(), at as u32, &below[2 * at], &below[2 * at + 1])).collect();
        all.push(next);
    }
    all
}

/// The sibling of a leaf's ancestor on each of the levels given.
fn path(levels: &[Vec<Digest>], leaf: u32) -> Vec<u8> {
    levels.iter().enumerate().flat_map(|(level, nodes)| nodes[((leaf >> level) ^ 1) as usize]).collect()
}

/// The two halves of the digest of a message and a randomizer, as the
/// bottom leaf they name and the leaf of each FORS tree: the low 26 bits
/// and then 10 bits a tree, of the 64 bytes read little end first.
fn digest(param: &Digest, message: &[u8], randomizer: &Digest) -> (u32, [u32; TREES]) {
    let bytes = [0, 1].map(|call| whole(param, address(MSG, 0, 0, 0, call, 0), &[message, randomizer])).concat();
    let bits = |from: usize, count: usize| (0..count).fold(0, |n, i| n | ((bytes[(from + i) / 8] as u32 >> ((from + i) % 8)) & 1) << i);
    (bits(0, 26), std::array::from_fn(|tree| bits(26 + FORS_HEIGHT * tree, FORS_HEIGHT)))
}

pub struct Key {
    /// What every secret is derived from.
    seed: [u8; 32],
    param: Digest,
    /// The top layer's one tree, every level.
    top: Vec<Vec<Digest>>,
}

impl Key {
    /// The key of a seed of 32 bytes. Its top tree is 1,024 one-time keys,
    /// about 231,000 hashes.
    pub fn of(seed: &[u8; 32]) -> Key {
        let seed = keccak(&[&b"leanSPHINCS"[..], seed].concat());
        let param = half(&whole(&[0; 16], address(PARAM, 0, 0, 0, 0, 0), &[&seed]), 0);
        let mut key = Key { seed, param, top: Vec::new() };
        key.top = key.tree(2, 0);
        key
    }

    /// The root and the parameter, as a line of the known answers has them.
    pub fn public(&self) -> [u8; 32] {
        [self.top[HEIGHT[2]][0], self.param].concat().try_into().unwrap()
    }

    fn derive(&self, address: [u8; 16], suffix: &[u8]) -> [u8; 32] {
        whole(&self.param, address, &[&self.seed, suffix])
    }

    /// Where the 64 chains of a one-time key start: two from a derivation.
    fn starts(&self, key: Ots) -> Vec<Digest> {
        let pairs: Vec<[u8; 32]> = (0..CHAINS / 2).map(|pair| self.derive(key.address(PRF, 0, pair as u32), &[])).collect();
        (0..CHAINS).map(|chain| half(&pairs[chain / 2], chain % 2)).collect()
    }

    /// Every level of a tree of a layer, from its one-time keys' leaves.
    fn tree(&self, layer: usize, tree: u32) -> Vec<Vec<Digest>> {
        let leaf = |leaf: u32| {
            let key = Ots { layer, tree, leaf };
            let ends: Vec<Digest> = self.starts(key).into_iter().enumerate().map(|(chain, start)| walk(&self.param, key, chain, 0, TOP, start)).collect();
            ots_leaf(&self.param, key, &ends)
        };
        let leaves = (0..1 << HEIGHT[layer]).map(leaf).collect();
        levels(leaves, 1, |level, at, left, right| tree_node(&self.param, layer, tree, level, at, left, right))
    }

    /// A layer's signature of a message, by the key on the way from a bottom
    /// leaf up: the least counter that makes a codeword, each chain at its
    /// digit's position, the key's path. With it the root of the key's tree.
    fn layer(&self, layer: usize, index: u32, message: &[u8]) -> (Vec<u8>, Digest) {
        let key = Ots::on_way(layer, index);
        let (counter, digits) = (0u32..).find_map(|counter| Some((counter, encoding(&self.param, key, message, counter)?))).unwrap();
        let values = self.starts(key).into_iter().enumerate().flat_map(|(chain, start)| walk(&self.param, key, chain, 0, digits[chain], start));
        let own;
        let tree = if layer == 2 {
            &self.top
        } else {
            own = self.tree(layer, key.tree);
            &own
        };
        let signature = counter.to_le_bytes().into_iter().chain(values).chain(path(&tree[..HEIGHT[layer]], key.leaf)).collect();
        (signature, tree[HEIGHT[layer]][0])
    }

    /// The opening of one FORS tree at a leaf, and the tree's two nodes of
    /// level 9, which are its part of the FORS key.
    fn fors(&self, index: u32, tree: usize, leaf: u32) -> (Vec<u8>, Vec<u8>) {
        let secret = |leaf: u32| half(&self.derive(address(FORS_PRF, 0, 0, 0, tree as u32 + 64 * (leaf / 2), index), &[]), leaf as usize % 2);
        let leaves = (0..1 << FORS_HEIGHT).map(|leaf| fors_leaf(&self.param, index, tree, leaf, &secret(leaf))).collect();
        let all = levels(leaves, 2, |level, at, left, right| fors_node(&self.param, index, tree, level, at, left, right));
        ([&secret(leaf)[..], &path(&all, leaf)].concat(), all[FORS_HEIGHT - 1].concat())
    }

    /// The signature of a message of 32 bytes.
    pub fn sign(&self, message: &[u8; 32]) -> Vec<u8> {
        let randomizer = half(&self.derive(address(RND, 0, 0, 0, 0, 0), message), 0);
        let (index, leaves) = digest(&self.param, message, &randomizer);
        let (mut signature, mut signed) = (randomizer.to_vec(), Vec::new());
        for (tree, &leaf) in leaves.iter().enumerate() {
            let (opening, nodes) = self.fors(index, tree, leaf);
            signature.extend(opening);
            signed.extend(nodes);
        }
        for layer in 0..3 {
            let (part, root) = self.layer(layer, index, &signed);
            signature.extend(part);
            signed = root.to_vec();
        }
        signature
    }
}

/// Whether a signature signs a message under a public key (the root, then
/// the parameter), as the definition verifies it. For this crate's tests.
#[cfg(test)]
pub fn accepts(public: &[u8], message: &[u8], signature: &[u8]) -> bool {
    let (root, param): (Digest, Digest) = (public[..16].try_into().unwrap(), public[16..].try_into().unwrap());
    let value = |at: usize| -> Digest { signature[at..at + 16].try_into().unwrap() };
    let (index, leaves) = digest(&param, message, &value(0));
    let (mut at, mut signed) = (16, Vec::new());
    for (tree, &leaf) in leaves.iter().enumerate() {
        let mut node = fors_leaf(&param, index, tree, leaf, &value(at));
        for level in 0..FORS_HEIGHT - 1 {
            let (place, sibling) = (leaf >> level, value(at + 16 + 16 * level));
            let (left, right) = if place % 2 == 0 { (node, sibling) } else { (sibling, node) };
            node = fors_node(&param, index, tree, level + 1, place / 2, &left, &right);
        }
        let other = value(at + 16 * FORS_HEIGHT);
        signed.extend(if leaf >> (FORS_HEIGHT - 1) == 0 { [node, other].concat() } else { [other, node].concat() });
        at += 16 * (FORS_HEIGHT + 1);
    }
    for layer in 0..3 {
        let key = Ots::on_way(layer, index);
        let counter = u32::from_le_bytes(signature[at..at + 4].try_into().unwrap());
        let Some(digits) = encoding(&param, key, &signed, counter) else { return false };
        let ends: Vec<Digest> = (0..CHAINS).map(|chain| walk(&param, key, chain, digits[chain], TOP - digits[chain], value(at + 4 + 16 * chain))).collect();
        let mut node = ots_leaf(&param, key, &ends);
        at += 4 + 16 * CHAINS;
        for level in 0..HEIGHT[layer] {
            let (place, sibling) = (key.leaf >> level, value(at + 16 * level));
            let (left, right) = if place % 2 == 0 { (node, sibling) } else { (sibling, node) };
            node = tree_node(&param, layer, key.tree, level + 1, place / 2, &left, &right);
        }
        at += 16 * HEIGHT[layer];
        signed = node.to_vec();
    }
    signed == root
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unhex(text: &str) -> Vec<u8> {
        (0..text.len() / 2).map(|at| u8::from_str_radix(&text[2 * at..2 * at + 2], 16).unwrap()).collect()
    }

    #[test]
    fn the_known_answers_are_accepted_and_a_changed_one_is_not() {
        // Arrange
        let text = include_str!("../../baseline/kat.txt");
        let answers: Vec<Vec<Vec<u8>>> = text.lines().map(|line| line.split(' ').map(unhex).collect()).collect();
        let mut changed = answers[0][2].clone();
        changed[SIGNATURE - 1] ^= 1;

        // Act
        let accepted: Vec<bool> = answers.iter().map(|line| accepts(&line[0], &line[1], &line[2])).collect();
        let refused = accepts(&answers[0][0], &answers[0][1], &changed);

        // Assert
        assert_eq!(accepted, vec![true; 6]);
        assert!(!refused);
    }

    /// The seeds the verifier's repository made its six known answers
    /// from (`script/make_leansphincs_layered_kat.py`), in the order of
    /// `kat.txt`: signing has no choice in it, so the bytes must be the same.
    #[test]
    fn the_known_answers_are_what_their_seeds_sign() {
        // Arrange
        let named = keccak(b"leanSphincs-layered KAT seed");
        let seeds: [[u8; 32]; 6] = [[0x11; 32], std::array::from_fn(|at| at as u8), [0; 32], [0xff; 32], named, named];
        let text = include_str!("../../baseline/kat.txt");
        let answers: Vec<Vec<Vec<u8>>> = text.lines().map(|line| line.split(' ').map(unhex).collect()).collect();

        // Act
        let made: Vec<Vec<Vec<u8>>> = std::iter::zip(&seeds, &answers)
            .map(|(seed, line)| {
                let key = Key::of(seed);
                vec![key.public().to_vec(), line[1].clone(), key.sign(line[1][..].try_into().unwrap())]
            })
            .collect();

        // Assert
        assert_eq!(made, answers);
    }

    #[test]
    fn a_signature_made_here_is_accepted() {
        // Arrange
        let key = Key::of(&[7; 32]);
        let message = [0x5a; 32];

        // Act
        let signature = key.sign(&message);

        // Assert
        assert_eq!(signature.len(), SIGNATURE);
        assert!(accepts(&key.public(), &message, &signature));
    }
}
