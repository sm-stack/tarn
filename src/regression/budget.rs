use crate::costs::{Plans, Proof, Ran, VERSION};
use serde::Deserialize;
use std::{collections::BTreeMap, fs, path::{Path, PathBuf}};

#[derive(Deserialize)]
pub struct Budget<T> {
    pub bytes: usize,
    #[serde(default)]
    rom_bytes: usize,
    pub gas: T,
}

pub fn limit(name: &str, metric: &str, actual: u64, max: u64) {
    assert!(
        actual <= max,
        "{name}: {metric} regressed from {max} to {actual} (+{})",
        actual - max
    );
}

/// The costs of the bytes at `base`, with what the marker beside them says of
/// their proof.
pub fn load(base: &Path) -> Result<Plans, String> {
    let file = base.with_extension("costs.json");
    let failed = |why: String| format!("no costs in {}: {why}", file.display());
    let text = fs::read_to_string(&file).map_err(|e| failed(e.to_string()))?;
    let mut plans: Plans = serde_json::from_str(&text).map_err(|e| failed(e.to_string()))?;
    if plans.version != VERSION {
        return Err(failed(format!("version {}", plans.version)));
    }
    let proved = !base.with_extension("unverified").exists();
    let taken = plans.plans.get_mut(plans.taken).ok_or_else(|| failed("no layout was taken".into()))?;
    taken.proof = if proved { Proof::Checked } else { Proof::Untried };
    Ok(plans)
}

/// The name of the files that a build of `dir` leaves in `out/`.
pub fn base(dir: &Path) -> PathBuf {
    let config = fs::read_to_string(dir.join("Tarn.toml")).unwrap().parse::<toml::Table>().unwrap();
    dir.join(".tarn/out").join(config["name"].as_str().unwrap())
}

/// Hold the layout taken to its budget. That names each [[profile]] case, or
/// each [[test]] where there is no other. A case that was not measured is over
/// any budget, one outside of the profile too.
pub fn check(name: &str, plans: &Plans, expected: Budget<BTreeMap<String, u64>>) {
    let costs = &plans.plans[plans.taken];
    limit(name, "runtime bytes", costs.bytes as u64, expected.bytes as u64);
    if expected.rom_bytes > 0 {
        limit(name, "ROM bytes", costs.rom.expect("a ROM") as u64, expected.rom_bytes as u64);
    }
    let mut measured = BTreeMap::new();
    for (id, call) in &costs.cases {
        match &call.ran {
            Ran::Returned(gas) | Ran::Reverted(gas) => measured.insert(id.as_str(), *gas),
            Ran::Unmeasured(why) => panic!("{name}: {id} was not measured: {why}"),
        };
    }
    let kind = if measured.keys().any(|id| id.starts_with("profile/")) { "profile/" } else { "test/" };
    let measured: BTreeMap<_, _> = measured.into_iter().filter_map(|(id, gas)| Some((id.strip_prefix(kind)?, gas))).collect();
    assert_eq!(expected.gas.keys().collect::<Vec<_>>(), measured.keys().collect::<Vec<_>>(), "{name}: changed workload");
    for (case, max) in &expected.gas {
        limit(name, &format!("{case} gas"), measured[case.as_str()], *max);
    }
}
