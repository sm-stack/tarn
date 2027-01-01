//! How many workers run at once in several optimizers together.
//!
//! TxSplit.lean lays out several facets side by side and one ends long before
//! another. Each process may start as many workers as the build has jobs, and
//! no worker makes a layout without a slot: a locked file in the directory of
//! `TARN_SLOTS`. A process takes one before it does anything and keeps it for
//! its first worker. The others take one for each layout. The system drops the
//! locks with the process, so a facet that is done, or was stopped, leaves its
//! slots to the others. Which worker makes a layout decides no layout.
use std::fs::{self, File, TryLockError};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::OnceLock;
use std::time::Duration;

struct Pool {
    dir: PathBuf,
    slots: usize,
}

impl Pool {
    fn at(dir: &Path, slots: usize) -> Self {
        // Where this fails, so does each lock.
        let _ = fs::create_dir_all(dir);
        Self { dir: dir.into(), slots }
    }

    fn open(&self, name: &str) -> io::Result<File> {
        File::options().create(true).append(true).open(self.dir.join(name))
    }

    fn free(&self) -> io::Result<Option<File>> {
        for i in 0..self.slots {
            let file = self.open(&i.to_string())?;
            if got(file.try_lock())? { return Ok(Some(file)); }
        }
        Ok(None)
    }

    /// The slot of a process. While it waits it has the door locked, so that
    /// the workers of the others do not take what one of them gives back.
    fn first(&self) -> io::Result<File> {
        let door = self.open("door")?;
        while !got(door.try_lock())? { pause(); }
        loop {
            if let Some(slot) = self.free()? { return Ok(slot); }
            pause();
        }
    }

    fn join(&self) -> Result<File, String> {
        self.first().map_err(|why| format!("cannot take a slot for a worker in {}: {why}", self.dir.display()))
    }

    /// A slot for one more worker, if no process waits for its first.
    fn more(&self) -> io::Result<Option<File>> {
        let door = self.open("door")?;
        if got(door.try_lock_shared())? { self.free() } else { Ok(None) }
    }
}

fn got(lock: Result<(), TryLockError>) -> io::Result<bool> {
    match lock {
        Ok(()) => Ok(true),
        Err(TryLockError::WouldBlock) => Ok(false),
        Err(TryLockError::Error(why)) => Err(why),
    }
}

fn pause() {
    std::thread::sleep(Duration::from_millis(20));
}

fn pool() -> Option<&'static Pool> {
    static POOL: OnceLock<Option<Pool>> = OnceLock::new();
    POOL.get_or_init(|| Some(Pool::at(Path::new(&std::env::var_os("TARN_SLOTS")?), super::Analysis::workers()))).as_ref()
}

/// Wait for the slot of this process, which has it to its end. Where there is a
/// pool and the system gives no lock, nothing may work.
pub fn join() -> Result<(), String> {
    static SLOT: OnceLock<Result<Option<File>, String>> = OnceLock::new();
    SLOT.get_or_init(|| pool().map(Pool::join).transpose()).as_ref().map(|_| ()).map_err(String::clone)
}

/// What the workers of one process share: the layouts that are left to make.
pub(super) struct Trials<'a> {
    pool: Option<&'a Pool>,
    begun: AtomicUsize,
    all: usize,
    stopped: AtomicBool,
}

/// Held by a worker. If it panics the others stop, also those that wait.
pub(super) struct Alarm<'a>(&'a AtomicBool);

impl Drop for Alarm<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() { self.0.store(true, SeqCst); }
    }
}

impl Trials<'static> {
    pub(super) fn new(all: usize) -> Self {
        // The command has joined, so this only fails for a caller that did not.
        join().unwrap_or_else(|why| panic!("{why}"));
        Trials::of(pool(), all)
    }
}

impl<'a> Trials<'a> {
    fn of(pool: Option<&'a Pool>, all: usize) -> Self {
        Self { pool, begun: AtomicUsize::new(0), all, stopped: AtomicBool::new(false) }
    }

    pub(super) fn alarm(&self) -> Alarm<'_> { Alarm(&self.stopped) }

    fn over(&self) -> bool {
        self.stopped.load(SeqCst) || self.begun.load(SeqCst) >= self.all
    }

    /// The next layout for `worker`, from the last to the first, and the slot
    /// to hold while it makes it. The first worker has that of the process.
    pub(super) fn next(&self, worker: usize) -> Option<(usize, Option<Permit>)> {
        let mut permit = if worker == 0 { None } else {
            Some(Permit::take(super::Analysis::workers())?)
        };
        let slot = match self.pool.filter(|_| worker > 0) {
            Some(pool) => loop {
                if self.over() { return None; }
                match pool.more() {
                    Ok(Some(slot)) => break Some(slot),
                    Ok(None) => pause(),
                    Err(_) => return None,
                }
            },
            None => None,
        };
        if self.over() { return None; }
        if let Some(p) = &mut permit { p._file = slot; }
        Some((self.all.checked_sub(1 + self.begun.fetch_add(1, SeqCst))?, permit))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;
    use std::process::Command;
    use std::sync::mpsc;

    #[test]
    fn a_process_that_waits_for_its_slot_comes_before_more_workers() {
        // Arrange: one process has both slots.
        let tmp = tempfile::tempdir().unwrap();
        let pool = Pool::at(tmp.path(), 2);
        let own = pool.first().unwrap();
        let waits = pool.open("door").unwrap();
        waits.lock().unwrap();
        assert!(pool.more().unwrap().is_none(), "the free slot is for the one that waits");
        drop(waits);
        let more = (0..500).find_map(|_| pool.more().unwrap().or_else(|| { pause(); None }));
        assert!(more.is_some() && pool.more().unwrap().is_none());

        // Act: another comes, and then the first gives one back.
        let (told, tells) = mpsc::channel();
        std::thread::scope(|scope| {
            scope.spawn(|| told.send(Pool::at(tmp.path(), 2).first().unwrap()));
            let door = pool.open("door").unwrap();
            while got(door.try_lock_shared()).unwrap() { door.unlock().unwrap(); pause(); }
            assert!(tells.try_recv().is_err(), "no slot was free");
            drop(more);
            let second = tells.recv_timeout(Duration::from_secs(20)).unwrap();

            // Assert
            assert!(pool.more().unwrap().is_none(), "both are taken again");
            drop(second);
            // A test beside this one that starts a process holds a copy of
            // the lock until that process runs.
            assert!((0..500).any(|_| pool.more().unwrap().is_some() || { pause(); false }));
        });
        drop(own);
    }

    /// Each process runs this test again with `LOG` set and then does what
    /// `Analysis::uniform` does. A line is written after a slot is taken and
    /// before it is given back, so the log never shows more than there were.
    #[test]
    fn processes_side_by_side_have_no_more_workers_than_slots() {
        const LOG: &str = "TARN_TEST_SLOTS_LOG";
        const SLOTS: usize = 3;
        if let Some(log) = std::env::var_os(LOG) {
            let log = File::options().append(true).open(log).unwrap();
            join().unwrap();
            let trials = Trials::new(12);
            let layout = |mut file: &File| {
                file.write_all(b"+").unwrap();
                std::thread::sleep(Duration::from_millis(15));
                file.write_all(b"-").unwrap();
            };
            std::thread::scope(|scope| {
                // The first process has room for a variant. Its permit and
                // the nested uniform workers must count against the same cap.
                if let Some(worker) = Variant::reserve() {
                    assert!(trials.next(0).is_some());
                    let log = &log;
                    scope.spawn(move || worker.run(|| layout(log)));
                } else {
                    assert_ne!(log.metadata().unwrap().len(), 0);
                }
                for worker in 0..super::super::Analysis::workers() {
                    let (trials, log) = (&trials, &log);
                    scope.spawn(move || while let Some((_, _slot)) = trials.next(worker) {
                        layout(log);
                    });
                }
            });
            return;
        }

        // Arrange
        let tmp = tempfile::tempdir().unwrap();
        let log = tmp.path().join("log");
        File::create(&log).unwrap();
        let start = || Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "codegen::slots::tests::processes_side_by_side_have_no_more_workers_than_slots"])
            .env(LOG, &log).env("TARN_SLOTS", tmp.path().join("slots")).env("TARN_JOBS", SLOTS.to_string())
            .stdout(std::process::Stdio::null()).spawn().unwrap();

        // Act: the first has all slots by the time the others come.
        let mut processes = vec![start()];
        while fs::metadata(&log).unwrap().len() < 8 { pause(); }
        processes.extend((0..3).map(|_| start()));
        for process in &mut processes { assert!(process.wait().unwrap().success()); }

        // Assert
        let (mut now, mut most) = (0usize, 0);
        let said = fs::read(&log).unwrap();
        for &line in &said {
            if line == b'+' { now += 1 } else { now -= 1 }
            most = most.max(now);
        }
        assert_eq!((said.len(), now), (4 * 12 * 2, 0));
        assert!((2..=SLOTS).contains(&most), "{most} at once with {SLOTS} slots");
    }

    #[test]
    fn a_pool_that_gives_no_lock_is_an_error() {
        // Arrange: a file is where the directory should be.
        let tmp = tempfile::tempdir().unwrap();
        let file = tmp.path().join("file");
        File::create(&file).unwrap();

        // Act
        let why = Pool::at(&file, 2).join().unwrap_err();

        // Assert
        assert!(why.starts_with(&format!("cannot take a slot for a worker in {}: ", file.display())), "{why}");
    }

    #[test]
    fn a_worker_that_panics_stops_those_that_wait_for_a_slot() {
        // This case needs a second permit even with RAYON_NUM_THREADS=1.
        // Isolate its permit counter from other tests in the parent process.
        const CHILD: &str = "TARN_TEST_SLOT_PANIC";
        if std::env::var_os(CHILD).is_none() {
            let status = Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "codegen::slots::tests::a_worker_that_panics_stops_those_that_wait_for_a_slot"])
                .env(CHILD, "1").env("TARN_JOBS", "2").status().unwrap();
            assert!(status.success());
            return;
        }
        // Arrange: other processes have every slot and keep them.
        let tmp = tempfile::tempdir().unwrap();
        let (told, tells) = mpsc::channel();
        let dir = tmp.path().to_owned();
        let others = Pool::at(&dir, 2);
        let _held = (others.first().unwrap(), others.first().unwrap());

        // Act
        std::thread::spawn(move || {
            let pool = Pool::at(&dir, 2);
            let trials = Trials::of(Some(&pool), 5);
            let ended = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| std::thread::scope(|scope| {
                let trials = &trials;
                let run = |worker| scope.spawn(move || {
                    let _alarm = trials.alarm();
                    while trials.next(worker).is_some() { panic!("a layout failed"); }
                });
                let waits = run(1);
                std::thread::sleep(Duration::from_millis(60));
                assert!(!waits.is_finished());
                run(0).join().unwrap();
            })));
            told.send((ended.is_err(), trials.begun.load(SeqCst))).unwrap();
        });

        // Assert
        let (panicked, begun) = tells.recv_timeout(Duration::from_secs(20)).expect("the worker still waits");
        assert!(panicked);
        assert_eq!(begun, 1);
    }
}

// The caller owns the process slot. A variant lends its own slot to lane
// zero of a nested uniform search while it joins that search. Extra lanes
// never wait for a permit held by a joining caller.
static EXTRA: AtomicUsize = AtomicUsize::new(0);
pub struct Permit { _file: Option<File> }
impl Drop for Permit {
    fn drop(&mut self) { EXTRA.fetch_sub(1,SeqCst); }
}
impl Permit {
    fn take(max:usize) -> Option<Self> {
        EXTRA.try_update(SeqCst,SeqCst,|n|(n+1<max).then_some(n+1)).ok()?;
        Some(Self{_file:None})
    }
}

pub struct Variant {
    permit: Permit,
    parts: Vec<crate::graph::PartList>,
    count: bool,
}

pub struct Changes {
    parts: Vec<crate::graph::PartList>,
    counts: Option<super::repeats::Counts>,
    effort: crate::effort::Effort,
}

impl Changes {
    pub fn merge(self) {
        crate::graph::Parts::intern(&self.parts);
        if let Some(c) = self.counts { c.merge(); }
        crate::effort::layouts(self.effort.layouts);
        crate::effort::sums(self.effort.sums);
    }
}

impl Variant {
    pub fn reserve() -> Option<Self> {
        if crate::effort::limited() { return None; }
        let mut permit = Permit::take(super::Analysis::workers())?;
        if let Some(pool) = pool() { permit._file = Some(pool.more().ok()??); }
        Some(Self{permit,parts:crate::graph::Parts::since(0), count:super::counting()})
    }

    /// Run on a fresh scoped thread. Only linked results, never thread-local
    /// part indices, may leave the worker.
    pub fn run<T>(self, f:impl FnOnce()->T) -> (T, Changes) {
        let _permit = self.permit;
        crate::graph::Parts::intern(&self.parts);
        if self.count {super::start_counting();}
        let value = f();
        (value, Changes {parts:crate::graph::Parts::since(self.parts.len()),
            counts:super::repeats::take_counts(),effort:crate::effort::done()})
    }
}


pub fn host_ram_bytes() -> Option<u64> {
    #[cfg(target_os = "macos")]
    {
        let output = std::process::Command::new("sysctl")
            .args(["-n", "hw.memsize"])
            .output()
            .ok()?;
        if output.status.success() {
            return std::str::from_utf8(&output.stdout)
                .ok()?
                .trim()
                .parse()
                .ok();
        }
    }
    #[cfg(target_os = "linux")]
    {
        let mem = fs::read_to_string("/proc/meminfo").ok()?;
        let total = mem.lines().find_map(|s| s.strip_prefix("MemTotal:"))?;
        return total
            .trim()
            .strip_suffix("kB")?
            .trim()
            .parse::<u64>()
            .ok()?
            .checked_mul(1024);
    }
    #[cfg(not(target_os = "linux"))]
    None
}
pub(super) fn default_workers() -> usize {
    static CAP: OnceLock<usize> = OnceLock::new();
    *CAP.get_or_init(|| {
        let limit = if host_ram_bytes().is_some_and(|n| n >= 32 << 30) { 8 } else { 4 };
        std::thread::available_parallelism().map_or(1, |n| n.get().min(limit))
    })
}
