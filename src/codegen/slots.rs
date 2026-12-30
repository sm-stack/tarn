//! How many workers run at once in several optimizers together.
//!
//! TxSplit.lean lays out several facets side by side and one ends long before
//! another. Each process may start as many workers as the build has jobs, and
//! a worker takes a slot for each layout it makes: a locked file in the
//! directory of `TARN_SLOTS`. The system drops the lock with the process, so a
//! facet that is done, or was stopped, leaves its slots to the others. Which
//! worker makes a layout decides no layout.
use std::fs::{self, File};
use std::path::PathBuf;
use std::sync::OnceLock;
use std::time::Duration;

struct Pool {
    dir: PathBuf,
    slots: usize,
}

impl Pool {
    /// A slot that no other worker has. A lock that cannot be asked for is
    /// taken: then the first worker of the process goes on alone.
    fn free(&self) -> Option<File> {
        (0..self.slots).find_map(|i| {
            let file = File::options().create(true).append(true).open(self.dir.join(i.to_string())).ok()?;
            file.try_lock().ok()?;
            Some(file)
        })
    }
}

fn pool() -> Option<&'static Pool> {
    static POOL: OnceLock<Option<Pool>> = OnceLock::new();
    POOL.get_or_init(|| {
        let dir = PathBuf::from(std::env::var_os("TARN_SLOTS")?);
        fs::create_dir_all(&dir).ok()?;
        Some(Pool { dir, slots: super::Analysis::workers() })
    }).as_ref()
}

/// The slot of the process itself, which works from its start to its end. It
/// goes on without one if it finds none, so that no build waits for another.
pub fn join() -> Option<File> {
    pool()?.free()
}

/// A slot for one layout, or `None` once `done` says that none is left to
/// make. With no pool every worker has one.
pub(super) fn wait(done: impl Fn() -> bool) -> Option<Option<File>> {
    let Some(pool) = pool() else { return Some(None) };
    while !done() {
        if let Some(slot) = pool.free() { return Some(Some(slot)); }
        std::thread::sleep(Duration::from_millis(20));
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_slot_is_one_workers_until_it_drops_it() {
        // Arrange
        let tmp = tempfile::tempdir().unwrap();
        let pool = || Pool { dir: tmp.path().into(), slots: 2 };
        let (one, other) = (pool(), pool());

        // Act
        let (first, second) = (one.free(), other.free());
        let third = one.free();
        drop(first);
        let fourth = other.free();

        // Assert
        assert!(second.is_some() && third.is_none() && fourth.is_some());
    }
}
