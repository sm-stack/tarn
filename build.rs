use sha2::{Digest, Sha256};
use std::fs;

#[path = "src/project/pins.rs"]
mod pins;

fn main() {
    for &(name, expected) in pins::CORE.iter().chain(pins::SURFACE) {
        let path = format!("formal/Tarn/{name}.lean");
        println!("cargo:rerun-if-changed={path}");
        let hash = Sha256::digest(fs::read(&path).expect("read Tarn core"));
        assert_eq!(
            format!("{hash:x}"),
            expected,
            "core hash mismatch for {name}.lean"
        );
    }
}
