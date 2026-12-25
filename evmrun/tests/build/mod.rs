//! Another build of a project's graph by the optimizer alone, for the tests
//! that compare builds. It proves nothing. `make build` makes the binary.
use evmrun::load_code;
use std::{collections::BTreeMap, path::Path, process::Command};

pub struct Built {
    pub code: Vec<u8>,
    /// By selector, the gas that a call which returns pays at most over the
    /// build for gas, as the build says.
    pub pays: BTreeMap<u32, i64>,
    pub said: String,
}

/// `tarn lean` on `../tests/<project>/out/Witness.graph`, with its files in
/// `out/<name>` there.
pub fn lean(project: &str, name: &str, flags: &str) -> Built {
    let root = format!("../tests/{project}/out");
    let out = format!("{root}/{name}");
    let done = Command::new(Path::new("../target/release/tarn"))
        .args(["lean", &format!("{root}/Witness.graph"), &out, "Witness", "--verify-ir", "--byte-gas", "1530"])
        .args(flags.split(' ')).output().expect("target/release/tarn, which make build makes");
    let said = String::from_utf8(done.stdout).expect("text");
    assert!(done.status.success(), "{said}{}", String::from_utf8_lossy(&done.stderr));
    let pays = said.lines().filter_map(|line| {
        let (id, rest) = line.trim().strip_prefix("[fit]   0x")?.split_once(": ")?;
        Some((u32::from_str_radix(id, 16).ok()?, rest.split(' ').next()?.parse().ok()?))
    }).collect();
    Built { code: load_code(&format!("{out}/Witness.hex")), pays, said }
}
