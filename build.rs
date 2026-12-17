use sha2::{Digest, Sha256};
use std::fs;

fn main() {
    // Pin reviewed sources independently of the working tree used to build the CLI.
    for (name, expected) in [
        (
            "Lang",
            "f388bd3763717662525c05c82766514108e273be0c694451b2e122bef7fede05",
        ),
        (
            "Plain",
            "1f42d80646f8d96ea8b3ec1b5f904de0647e008b4de34316d1cb79303ccd7665",
        ),
        (
            "Evm",
            "cec56cdb6518e6ce85ad999cc74630164a04776f941d90792de97c4f0957b460",
        ),
        (
            "Check",
            "5bd2edb456c345efc7ccb22ab5448c5419d486237da76d6f51a9e50c1482b109",
        ),
        (
            "Core",
            "891ab4b52c4c7b60d13eb0dee7fdafcca2917279cbbf9ccbad39ae406c8f67ae",
        ),
    ] {
        let path = format!("formal/Adder/{name}.lean");
        println!("cargo:rerun-if-changed={path}");
        let hash = Sha256::digest(fs::read(&path).expect("read Adder core"));
        assert_eq!(
            format!("{hash:x}"),
            expected,
            "core hash mismatch for {name}.lean"
        );
        println!("cargo:rustc-env=ADDER_CORE_{name}={expected}");
    }
}
