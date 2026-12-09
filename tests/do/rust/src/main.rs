//! Calls of the kernels of this test whose loops stop, laid out as
//! Solidity's ABI lays out `(uint256[] xs, uint256 limit)`: random words
//! alone are no such call.
//!
//!   do-rs stop <count>   an array of 0 to 12 words and a limit: most words
//!                        are from 1 to the limit, one in eight is zero and
//!                        one in eight is over the limit, so that a loop
//!                        runs to its end, stops early, or raises
//!   do-rs one <n> <k>    one call for its gas: `n` words of 1 and a limit
//!                        of 1, word `k` zero where `k` is below `n`
//!
//! Each line is the call's data after the selector, as hex. No answer is
//! given: the kernels are run against Solidity.

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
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

/// The offset of the array, the limit, the array's length and its words.
fn call(limit: u64, xs: &[u64]) -> String {
    let mut words = vec![number(64), number(limit), number(xs.len() as u64)];
    words.extend(xs.iter().map(|&x| number(x)));
    hex(&words)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let numbers: Vec<u64> = args.iter().skip(2).filter_map(|arg| arg.parse().ok()).collect();
    match (args.get(1).map(String::as_str), &numbers[..]) {
        (Some("stop"), &[count]) => {
            let mut rng = Rng(0x2545f4914f6cdd1d);
            for _ in 0..count {
                let limit = 1 + rng.next() % 1000;
                let xs: Vec<u64> = (0..rng.next() % 13)
                    .map(|_| match rng.next() % 8 {
                        0 => 0,
                        1 => limit + 1 + rng.next() % 5,
                        _ => 1 + rng.next() % limit,
                    })
                    .collect();
                println!("{}", call(limit, &xs));
            }
        }
        (Some("one"), &[n, k]) => {
            let xs: Vec<u64> = (0..n).map(|i| (i != k) as u64).collect();
            println!("{}", call(1, &xs));
        }
        _ => {
            eprintln!("usage: do-rs stop <count> | one <n> <k>");
            std::process::exit(1);
        }
    }
}
