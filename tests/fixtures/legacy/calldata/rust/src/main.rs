//! Inputs for the kernels that read an array from calldata, each with what
//! the call must do. Random words are never an array as Solidity's ABI lays
//! one out, so these go first in `evmrun diff`.
//!
//!   calldata-rs sum <count>            arrays for `sum(uint256[])`, with their sums
//!   calldata-rs horner <count>         a point and coefficients for
//!                                      `horner(uint256,uint256[])`, with the value
//!   calldata-rs sum|horner <count> bad one call in three is one Solidity
//!                                      refuses, and must revert with no data
//!
//! Each line is the call's data after the selector, as hex, then the words
//! returned, or `revert`. An array may start past the words before it and
//! be followed by more data: both are still what Solidity accepts.

use adder::field::P;
use ruint::aliases::U256;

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

    /// A word: often one near an edge of the words or of the field.
    fn word(&mut self) -> U256 {
        let random = U256::from_limbs([self.next(), self.next(), self.next(), self.next()]);
        match self.below(8) {
            0 => U256::ZERO,
            1 => U256::MAX,
            2 => P,
            3 => P - U256::from(1),
            4 => U256::from(self.below(1000)),
            _ => random,
        }
    }
}

fn hex(words: &[U256]) -> String {
    words.iter().map(|word| format!("{word:064x}")).collect()
}

/// What Solidity refuses of a call whose array starts `skip` words after the
/// `head` words of its arguments, chosen by `kind`: the words of the call.
fn broken(rng: &mut Rng, kind: u64, head: &[U256], offset_at: usize, items: &[U256]) -> Vec<U256> {
    let mut words = head.to_vec();
    let start = U256::from(32 * head.len());
    let huge = U256::from(1) << 64;
    match kind {
        // The array starts where no word can be.
        0 => words[offset_at] = huge + U256::from(rng.below(1000)),
        // It starts past the end of the data.
        1 => words[offset_at] = start + U256::from(32 * (items.len() as u64 + 1 + rng.below(4))),
        // Its length is more than any array's.
        2 => {
            words.push(huge + U256::from(items.len()));
            words.extend(items);
        }
        // Its length says more elements than the data holds.
        3 => {
            words.push(U256::from(items.len() as u64 + 1 + rng.below(3)));
            words.extend(items);
        }
        // The data ends before the length.
        _ => {}
    }
    words
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (kind, count) = (args.get(1).map(String::as_str), args.get(2).and_then(|n| n.parse::<u64>().ok()));
    let (Some(kind @ ("sum" | "horner")), Some(count)) = (kind, count) else {
        eprintln!("usage: calldata-rs sum|horner <count> [bad]");
        std::process::exit(1);
    };
    let bad = args.get(3).map(String::as_str) == Some("bad");
    let mut rng = Rng(0x2545f4914f6cdd1d);
    for round in 0..count {
        let items: Vec<U256> = (0..rng.below(24)).map(|_| rng.word()).collect();
        let x = rng.word();
        // The words before the array: its offset, after the point for `horner`.
        let mut head = if kind == "horner" { vec![x, U256::ZERO] } else { vec![U256::ZERO] };
        let offset_at = head.len() - 1;
        if bad && round % 3 == 2 {
            head[offset_at] = U256::from(32 * head.len());
            let how = rng.below(5);
            println!("{} revert", hex(&broken(&mut rng, how, &head, offset_at, &items)));
            continue;
        }
        // Now and then other words lie between the offset and the array, and after it.
        let skip = if rng.below(4) == 0 { rng.below(3) as usize } else { 0 };
        head[offset_at] = U256::from(32 * (head.len() + skip));
        let mut words = head;
        words.extend((0..skip).map(|_| rng.word()));
        words.push(U256::from(items.len()));
        words.extend(&items);
        if rng.below(4) == 0 {
            words.push(rng.word());
        }
        let value = if kind == "sum" {
            items.iter().fold(U256::ZERO, |sum, &item| sum.wrapping_add(item))
        } else {
            items.iter().rev().fold(U256::ZERO, |acc, &c| acc.mul_mod(x, P).add_mod(c, P))
        };
        println!("{} {value:064x}", hex(&words));
    }
}
