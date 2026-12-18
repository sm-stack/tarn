use sha2::{Digest, Sha256};
use std::fs;

fn main() {
    // Pin reviewed sources independently of the working tree used to build the CLI.
    for (name, expected) in [
        (
            "Lang",
            "cc48aebc1561d30274e63674942fce87774c0c8b1307a6474739c4b1fa72d075",
        ),
        (
            "Plain",
            "1c694ae5f86abb853177c517d12cf27ce1cbabae52908541661e92f51e0f1a09",
        ),
        (
            "Evm",
            "4f74e252f2e270bd8111d60d78a3c84af0fd0cdba358f954d6a095ceccbf766f",
        ),
        (
            "Check",
            "44af97142eb43edb1f25cd621c3b0496d695b012b0a0915c80e275952476dd3b",
        ),
        (
            "Core",
            "2eb6f8e38bc0f9c5c969ce563df9c9358839d43ae4da6aeda1885655fa175709",
        ),
    ] {
        let path = format!("formal/Tarn/{name}.lean");
        println!("cargo:rerun-if-changed={path}");
        let hash = Sha256::digest(fs::read(&path).expect("read Tarn core"));
        assert_eq!(
            format!("{hash:x}"),
            expected,
            "core hash mismatch for {name}.lean"
        );
        println!("cargo:rustc-env=TARN_CORE_{name}={expected}");
    }
}
