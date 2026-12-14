use serde::Deserialize;
use std::collections::BTreeMap;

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

pub fn check(name: &str, profile: &str, expected: Budget<BTreeMap<String, u64>>) {
    let size = |label: &str| {
        profile
            .split_once(label)
            .unwrap()
            .1
            .split_whitespace()
            .next()
            .unwrap()
            .parse()
            .unwrap()
    };
    limit(
        name,
        "runtime bytes",
        size("Runtime "),
        expected.bytes as u64,
    );
    if expected.rom_bytes > 0 {
        limit(name, "ROM bytes", size("ROM "), expected.rom_bytes as u64);
    }
    let mut measured = BTreeMap::new();
    for line in profile.lines() {
        if let Some((label, tail)) = line.trim().split_once(" · ") {
            if let Some((gas, _)) = tail.split_once(" gas (") {
                measured.insert(label.to_owned(), gas.parse::<u64>().unwrap());
            }
        }
    }
    assert_eq!(
        expected.gas.keys().collect::<Vec<_>>(),
        measured.keys().collect::<Vec<_>>(),
        "{name}: changed workload"
    );
    for (case, gas) in expected.gas {
        limit(name, &format!("{case} gas"), measured[&case], gas);
    }
}
