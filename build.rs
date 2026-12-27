use sha2::{Digest, Sha256};
use std::fs;

#[path = "src/project/pins.rs"]
mod pins;
#[path = "src/project/bridge_digest.rs"]
mod bridge_digest;

fn main() {
    for &(name, expected, _) in pins::all().chain(pins::TX) {
        let path = format!("formal/Tarn/{name}.lean");
        println!("cargo:rerun-if-changed={path}");
        let hash = Sha256::digest(fs::read(&path).expect("read pinned Tarn source"));
        assert_eq!(
            format!("{hash:x}"),
            expected,
            "core hash mismatch for {name}.lean"
        );
    }
    let root = std::path::Path::new(".");
    for path in bridge_digest::files(root).expect("list the bridge to EthLib") {
        println!("cargo:rerun-if-changed={}", path.display());
    }
    for dir in bridge_digest::DIRS {
        println!("cargo:rerun-if-changed={dir}");
    }
    println!("cargo:rustc-env=TARN_BRIDGE_SHA256={}", bridge_digest::of(root).expect("read the bridge to EthLib"));
}
