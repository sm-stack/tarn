//! Check process status and diagnostics at the evmrun CLI boundary.

use std::process::Command;

#[test]
fn unknown_subcommand_is_a_usage_error() {
    let output = Command::new(env!("CARGO_BIN_EXE_evmrun"))
        .arg("nonexistent-subcommand")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&output.stderr).contains("usage: evmrun"));
}
