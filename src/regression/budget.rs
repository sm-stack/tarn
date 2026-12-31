use serde::Deserialize;

#[derive(Deserialize)]
pub struct Budget<T> {
    pub bytes: usize,
    pub gas: T,
}

pub fn limit(name: &str, metric: &str, actual: u64, max: u64) {
    assert!(
        actual <= max,
        "{name}: {metric} regressed from {max} to {actual} (+{})",
        actual - max
    );
}
