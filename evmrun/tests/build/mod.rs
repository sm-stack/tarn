//! Another build of a project's graph by the optimizer alone, for the tests
//! that compare builds. It proves nothing. `make build` makes the binary.
#![allow(dead_code)] // No test uses all of it.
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
    let said = run(&root, &out, "Witness", flags);
    let pays = said.lines().filter_map(|line| {
        let (id, rest) = line.trim().strip_prefix("[fit]   0x")?.split_once(": ")?;
        Some((u32::from_str_radix(id, 16).ok()?, rest.split(' ').next()?.parse().ok()?))
    }).collect();
    Built { code: load_code(&format!("{out}/Witness.hex")), pays, said }
}

/// The build with the region of `out/Shared.region.graph`, beside the one that
/// `lean` left in `out/<name>` with the same `flags`: its code, if it is kept,
/// and what it says.
pub fn region(project: &str, name: &str, flags: &str) -> (Option<Vec<u8>>, String) {
    let root = format!("../tests/{project}/out");
    let out = format!("{root}/{name}");
    let said = run(&root, &out, "Shared", &format!("{flags} --region {root}/Shared.region.graph --beside {out}/Witness.price"));
    let code = format!("{out}/Shared.hex");
    (Path::new(&code).exists().then(|| load_code(&code)), said)
}

/// `tarn lean` on `<root>/<graph>.graph`, and what it says.
fn run(root: &str, out: &str, graph: &str, flags: &str) -> String {
    let done = Command::new(Path::new("../target/release/tarn"))
        .args(["lean", &format!("{root}/{graph}.graph"), out, graph, "--verify-ir", "--byte-gas", "1530"])
        .args(flags.split(' ')).output().expect("target/release/tarn, which make build makes");
    let said = String::from_utf8(done.stdout).expect("text");
    assert!(done.status.success(), "{said}{}", String::from_utf8_lossy(&done.stderr));
    said
}
