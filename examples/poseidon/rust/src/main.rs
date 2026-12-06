//! The generator of this example's constants, read from the Solidity baseline.
//!
//!   poseidon-rs consts <PoseidonT3.sol> <Consts.lean>
//!
//! And a hash with its partial rounds written another way, as graph text on
//! standard output: a hint for the optimizer, which proves what it builds
//! from it against the Lean source or does not use it.
//!
//!   poseidon-rs sparse <PoseidonT3.sol>
//!
//! No kernel is written in Rust here: the sources are the Lean functions.

mod generate;
mod sparse;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let read = |path: &str| std::fs::read_to_string(path).unwrap_or_else(|why| panic!("{path}: {why}"));
    match args.get(1).map(String::as_str) {
        Some("consts") => std::fs::write(&args[3], generate::lean_consts(&read(&args[2]))).expect("write"),
        Some("sparse") => print!("{}", sparse::graph(&generate::t3(&read(&args[2])))),
        _ => eprintln!("usage: poseidon-rs consts <PoseidonT3.sol> <Consts.lean> | sparse <PoseidonT3.sol>"),
    }
}
