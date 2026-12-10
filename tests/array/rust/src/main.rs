//! Calls of the kernels of this test, laid out as Solidity's ABI lays out
//! one `uint256[]`: random words alone are no such call.
//!
//!   array-rs sort <count>    an array of 0 to 24 words, most from a few
//!                            small numbers so that some come twice, one
//!                            in eight any word
//!   array-rs words <count>   an array of 0 to 20 words, any words; one in
//!                            eight is zero
//!   array-rs long            one call whose array is said to be 2^32 words
//!                            long, with none: the kernels revert on it
//!   array-rs one <n> <kind>  one call for its gas, of `n` words: `up`
//!                            (sorted), `down` (sorted the other way),
//!                            `same` (one word) or `any`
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

    fn word(&mut self) -> [u8; 32] {
        let mut word = [0u8; 32];
        for part in word.chunks_mut(8) {
            part.copy_from_slice(&self.next().to_be_bytes());
        }
        word
    }
}

fn number(n: u64) -> [u8; 32] {
    let mut word = [0u8; 32];
    word[24..].copy_from_slice(&n.to_be_bytes());
    word
}

/// The offset of the array, its length and its words.
fn call(xs: &[[u8; 32]]) -> String {
    let mut words = vec![number(32), number(xs.len() as u64)];
    words.extend(xs);
    words.iter().flat_map(|word| word.iter()).map(|byte| format!("{byte:02x}")).collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let count: u64 = args.get(2).and_then(|arg| arg.parse().ok()).unwrap_or(0);
    let mut rng = Rng(0x2545f4914f6cdd1d);
    match (args.get(1).map(String::as_str), args.get(3).map(String::as_str)) {
        (Some("sort"), None) => {
            for _ in 0..count {
                let n = rng.next() % 25;
                let span = 1 + rng.next() % 40;
                let xs: Vec<[u8; 32]> = (0..n).map(|_| if rng.next() % 8 == 0 { rng.word() } else { number(rng.next() % span) }).collect();
                println!("{}", call(&xs));
            }
        }
        (Some("words"), None) => {
            for _ in 0..count {
                let n = rng.next() % 21;
                let xs: Vec<[u8; 32]> = (0..n).map(|_| if rng.next() % 8 == 0 { number(0) } else { rng.word() }).collect();
                println!("{}", call(&xs));
            }
        }
        (Some("long"), None) => {
            let words = [number(32), number(1 << 32)];
            println!("{}", words.iter().flat_map(|word| word.iter()).map(|byte| format!("{byte:02x}")).collect::<String>());
        }
        (Some("one"), Some(kind)) => {
            let xs: Vec<[u8; 32]> = (0..count)
                .map(|i| match kind {
                    "up" => number(1 + i),
                    "down" => number(count - i),
                    "same" => number(7),
                    _ => rng.word(),
                })
                .collect();
            println!("{}", call(&xs));
        }
        _ => {
            eprintln!("usage: array-rs sort <count> | words <count> | long | one <n> up|down|same|any");
            std::process::exit(1);
        }
    }
}
