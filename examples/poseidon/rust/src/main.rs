//! The generator of this example's constants, read from the Solidity baseline.
//!
//!   poseidon-rs consts <PoseidonT3.sol> <PoseidonT4.sol> <Consts.lean>
//!
//! No kernel is written in Rust here: the sources are the Lean functions.

mod generate;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let read = |path: &str| std::fs::read_to_string(path).unwrap_or_else(|why| panic!("{path}: {why}"));
    match args.get(1).map(String::as_str) {
        Some("consts") => std::fs::write(&args[4], generate::lean_consts(&read(&args[2]), &read(&args[3]))).expect("write"),
        _ => eprintln!("usage: poseidon-rs consts <PoseidonT3.sol> <PoseidonT4.sol> <Consts.lean>"),
    }
}
