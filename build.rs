use sha2::{Digest, Sha256};
use std::fs;

fn main() {
    // Pin reviewed sources independently of the working tree used to build the CLI.
    let core = [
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
            "3cb6bdda07db1a0bf721350a00cb57c4c277c7aef1dcddc4ed05e1a85ce649fe",
        ),
    ];
    // These additional pins are checked and reported only by audit --tx.
    let tx = [
        (
            "Kernel",
            "cb528a8e259e86240494c6b252ab34bb98cf9ca20fbbb743a99482faa71a2ccd",
        ),
        (
            "Surface/Checked",
            "c206cd66f4d43d2e0ac5773dbecaef887a462744ffdac32414f13f8fa92ec929",
        ),
        (
            "Surface/DoArr",
            "1009a4144b8979fb6a71989edd5de03e98bc531783d2cf9276a2e6792c175405",
        ),
        (
            "TxProto/Run",
            "551ccd91bcf6fa77ddbd0eea95483f918ceae67cfc11561c6095329672dd2194",
        ),
        (
            "TxProto/Machine",
            "bc37fa1f7fc01d2503b578586837530d571c0ce53ad138083db0ed309737eb05",
        ),
        (
            "TxProto/Store",
            "79ee97771f891d564ec8c4ca3654053b2dba52f46d3f7b78a59a807b46d19d8e",
        ),
        (
            "TxProto/History",
            "0c1170d0f8a473164de00ba77d61787040b4f301c9b358d88c90176ff6ecb635",
        ),
        (
            "TxProto/Check",
            "b70078a72355ff9dc1dcfeef01656e9ef7c9c588afdd06660bd36938feee4d29",
        ),
        (
            "TxProto/Sound",
            "97fee88dbd1d198aa579821a4f8f1230c6b625e4cf9519dbb0ded45340ea72b2",
        ),
        (
            "TxProto/Lift",
            "3c358a3903c563c28d9a001ba644d9ede89a8006f24461f5458a8b46e2ca90c2",
        ),
        (
            "TxProto/IR",
            "e3cf80b419cacb994f897298f7a371bdcc82bf7512a0cd0079d04fdac1562387",
        ),
        (
            "TxProto/Join",
            "2cea900d59ca7cbaa98c5b0d434f799004c2a9b904fd0ec49bd5ded4f7c74e40",
        ),
        (
            "TxProto/Actions",
            "a1e22e961a909f5d761be0f226176d29197fb0f491e6db1cfcc2b86c8baac7d2",
        ),
        (
            "Surface/PreludeABI",
            "f3171d3891b74aa76c6c01a1bb3173e4065fb02978abe15f54ae7a378c2ef7dd",
        ),
        (
            "TxProto/Schema",
            "0e55cea244d41da12be00e99aee545726e8c6fb723e9f75c0da67ef1d3d5d6cf",
        ),
    ];
    for (name, expected) in core.into_iter().chain(tx) {
        let path = format!("formal/Tarn/{name}.lean");
        println!("cargo:rerun-if-changed={path}");
        let hash = Sha256::digest(fs::read(&path).expect("read Tarn core"));
        assert_eq!(
            format!("{hash:x}"),
            expected,
            "core hash mismatch for {name}.lean"
        );
    }
    for (name, expected) in core {
        println!("cargo:rustc-env=TARN_CORE_{name}={expected}");
    }
    let pins = tx.map(|(name, expected)| format!("{name}.lean={expected}"));
    println!("cargo:rustc-env=TARN_TX_PINS={}", pins.join(","));
}
