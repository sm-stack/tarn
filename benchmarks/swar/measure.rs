// Built against the checkout's release evmrun by run.sh.
use evmrun::{load_code, World};
use std::env;

fn pack(values: &[u64], lanes: usize) -> Vec<u8> {
    let mut bytes = Vec::new();
    for chunk in values.chunks_exact(lanes) {
        for v in chunk.iter().rev() {
            bytes.extend_from_slice(&v.to_be_bytes()[8 - 32 / lanes..]);
        }
    }
    bytes
}

fn prime(p: u64, lanes: usize, trial: u64) -> (Vec<u8>, Vec<u8>) {
    let s = [p - 1, 0, 1, p / 2][trial as usize % 4];
    let values = |factor, bias| -> Vec<u64> {
        (0..256u64)
            .map(|j| match (j + trial) % 8 {
                0 => 0,
                1 => 1,
                2 => p - 1,
                _ => (j * factor + trial * bias) % p,
            })
            .collect()
    };
    let a = values(104729, 214013);
    let b = values(32452843, 65537);
    let z: Vec<_> = a.iter().zip(&b).map(|(x, y)| (s * x + y) % p).collect();
    let mut input = vec![0; 24];
    input.extend(s.to_be_bytes());
    input.extend(pack(&a, lanes));
    input.extend(pack(&b, lanes));
    (input, pack(&z, lanes))
}

// Independent carryless convolution followed by polynomial long division.
fn gf16(x: u8, y: u8) -> u8 {
    let mut z = 0;
    for i in 0..4 {
        if y >> i & 1 != 0 {
            z ^= x << i;
        }
    }
    for i in (4..=6).rev() {
        if z >> i & 1 != 0 {
            z ^= 0x13 << (i - 4);
        }
    }
    z
}

fn binary(trial: u64) -> (Vec<u8>, Vec<u8>) {
    let planes = |f: fn(u8, u8) -> u8| {
        let mut bytes = vec![0; 128];
        for i in 0..256 {
            let pair = (i * 17 + trial as usize) as u8;
            let v = f(pair >> 4, pair & 15);
            for j in 0..4 {
                bytes[32 * j + 31 - i / 8] |= ((v >> j) & 1) << (i % 8);
            }
        }
        bytes
    };
    let mut input = planes(|x, _| x);
    input.extend(planes(|_, y| y));
    input.extend([0; 30]);
    input.extend([1, 0]); // count = 256
    (input, planes(gf16))
}

fn main() {
    let root = env::args().nth(1).unwrap();
    for name in ["Baby", "Falcon", "Binary"] {
        let codes = ["Scalar", "Packed"]
            .map(|mode| load_code(&format!("{root}/{name}{mode}/.adder/out/bench.hex")));
        let worlds = codes.each_ref().map(|code| World::new(code));
        for trial in 0..16 {
            let (input, expected) = match name {
                "Baby" => prime(2013265921, 4, trial),
                "Falcon" => prime(12289, 8, trial),
                _ => binary(trial),
            };
            for (i, world) in worlds.iter().enumerate() {
                let result = world.call(&input);
                assert_eq!(result.error, None);
                assert!(!result.reverted);
                assert_eq!(result.output, expected, "{name} variant {i} trial {trial}");
                if trial == 0 {
                    let (traced, profile) = world.profile(&input);
                    assert_eq!(traced.output, expected);
                    assert_eq!(traced.gas, result.gas);
                    let gas: u64 = profile.steps.iter().map(|step| step.2).sum();
                    println!(
                        "{name}{} bytes={} opcode_gas={gas} call_gas={} output={} B",
                        ["Scalar", "Packed"][i],
                        codes[i].len(),
                        result.gas,
                        expected.len()
                    );
                }
            }
        }
        println!("{name} passed all 16 paired calls against the scalar reference");
    }
}
