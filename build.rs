use sha2::{Digest, Sha256};
use std::fs;

fn main() {
    // Pin reviewed sources independently of the working tree used to build the CLI.
    for (name, expected) in [
        (
            "Lang",
            "4cb3ca0742a657c9a628b09c0f22695c02879e537c1bc3aa68b406a9907576ea",
        ),
        (
            "Plain",
            "a05764acaf374f76e1338038bef023cf31a53783720ab44f64f7bc8b7eb26dbd",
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
            "385f3b51434c044f15eec26e92759508576ce86c973f1c93a5b97bebc2c05112",
        ),
        (
            "DynamicReturnDef",
            "bd3db4ee04b39b02d24947eb7891a1ef5f7dda503c25f43b73302d1b787d04c1",
        ),
        (
            "IR",
            "ce755626f5125cc20052302dc30dcbe65291c952d2b60ad8db96f7918144beaf",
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
