//! Poseidon2 written in Rust against `adder::field::Scalar` (the Rust-source
//! path), and the generators for this example's derived files.
//!
//!   poseidon2-rs graphs <outdir>                           write permute.graph and hash2.graph
//!   poseidon2-rs consts <Poseidon2T4.sol> <consts.rs> <Consts.lean>
//!
//! `graphs` records each kernel on symbolic values and compares the recording
//! with a native run. `adder` compiles the graphs; no Lean proof starts there.

mod consts;
mod generate;
mod poseidon2;

use adder::field::{Fr, P};
use adder::graph::{record, FGraph, Sym};
use ruint::aliases::U256;

struct Kernel {
    name: &'static str,
    inputs: usize,
    symbolic: fn(&[Sym]) -> Vec<Sym>,
    native: fn(&[Fr]) -> Vec<Fr>,
}

const KERNELS: [Kernel; 2] = [
    Kernel {
        name: "permute",
        inputs: 4,
        symbolic: |s| poseidon2::permute([s[0], s[1], s[2], s[3]]).to_vec(),
        native: |s| poseidon2::permute([s[0], s[1], s[2], s[3]]).to_vec(),
    },
    Kernel {
        name: "hash2",
        inputs: 2,
        symbolic: |s| vec![poseidon2::hash2(s[0], s[1])],
        native: |s| vec![poseidon2::hash2(s[0], s[1])],
    },
];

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

/// The recording must agree with running the same source on native field elements.
fn recording_matches_native(kernel: &Kernel, g: &FGraph, outputs: &[u32]) {
    let mut rng = Rng(0x9e3779b97f4a7c15);
    for _ in 0..64 {
        let words: Vec<U256> = (0..kernel.inputs).map(|_| rng.word()).collect();
        let calldata: Vec<u8> = words.iter().flat_map(|w| w.to_be_bytes::<32>()).collect();
        let values = g.eval(&calldata);
        let native = (kernel.native)(&words.iter().map(|w| Fr(*w % P)).collect::<Vec<_>>());
        for (o, n) in outputs.iter().zip(native) {
            assert_eq!(values[*o as usize], n.0, "{}: recording differs from native run", kernel.name);
        }
    }
}

fn graphs(outdir: &str) {
    std::fs::create_dir_all(outdir).expect("create outdir");
    for kernel in &KERNELS {
        let (g, outputs) = record(kernel.inputs, kernel.symbolic);
        recording_matches_native(kernel, &g, &outputs);
        std::fs::write(format!("{outdir}/{}.graph", kernel.name), g.to_text(&outputs)).expect("write");
        println!("{}: {} recorded nodes", kernel.name, g.nodes.len());
    }
}

fn read(path: &str) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|why| panic!("read {path}: {why}"))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("graphs") => graphs(&args[2]),
        Some("consts") => {
            let solidity = read(&args[2]);
            std::fs::write(&args[3], generate::rust_consts(&solidity)).expect("write");
            std::fs::write(&args[4], generate::lean_consts(&solidity)).expect("write");
        }
        _ => eprintln!("usage: poseidon2-rs graphs <outdir> | consts <sol> <consts.rs> <Consts.lean>"),
    }
}
