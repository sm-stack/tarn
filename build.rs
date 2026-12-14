use sha2::{Digest, Sha256};
use std::fs;

fn main() {
    for name in ["Lang", "Plain", "Evm", "Check"] {
        let path = format!("formal/Adder/{name}.lean");
        println!("cargo:rerun-if-changed={path}");
        let hash = Sha256::digest(fs::read(&path).expect("read Adder core"));
        println!("cargo:rustc-env=ADDER_CORE_{name}={hash:x}");
    }
}
