//! The generator of this example's constants, read from the Solidity baseline.
//!
//!   poseidon-rs consts <PoseidonT3.sol> <PoseidonT4.sol> <Consts.lean>
//!
//! And a hash with its partial rounds written another way, as graph text on
//! standard output: a hint for the optimizer, which proves what it builds
//! from it against the Lean source or does not use it.
//!
//!   poseidon-rs sparse <Poseidon.sol> <3|4>
//!
//! No kernel is written in Rust here: the sources are the Lean functions.

mod generate;
mod sparse;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let read = |path: &str| std::fs::read_to_string(path).unwrap_or_else(|why| panic!("{path}: {why}"));
    match args.get(1).map(String::as_str) {
        Some("consts") => std::fs::write(&args[4], generate::lean_consts(&read(&args[2]), &read(&args[3]))).expect("write"),
        Some("sparse") => {
            let parameters = match args[3].as_str() {
                "3" => generate::t3(&read(&args[2])),
                "4" => generate::t4(&read(&args[2])),
                other => panic!("no library of {other} lanes"),
            };
            print!("{}", sparse::graph(&parameters));
        }
        _ => eprintln!("usage: poseidon-rs consts <PoseidonT3.sol> <PoseidonT4.sol> <Consts.lean> | sparse <Poseidon.sol> <3|4>"),
    }
}
