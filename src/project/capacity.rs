//! A limit on the memory of the processes that a thread starts, for work that
//! the build can do without. Past it the process is ended with all that it
//! started, and the build goes on without the work. That is no answer to keep,
//! unlike a limit on steps, which are counted: what a process holds is sampled,
//! and the limit is the user's to raise. Each process is held to it by itself:
//! how many run at once is the machine's.
use super::*;
use std::cell::Cell;
use std::sync::mpsc::{channel, RecvTimeoutError};
use std::time::Duration;

thread_local! {
    /// In MB.
    static MOST: Cell<Option<usize>> = const { Cell::new(None) };
}

/// The memory in MB that a process may take to read the source for a trial
/// that the build can do without: with frames expanded or shared, or with a set
/// of them that the manifest did not ask for, which it may take to prove too.
/// Below the 4 GB that one Lean job of a proof takes.
pub(super) const TRIAL_MB: usize = 3500;

/// The variable that sets it, after `--trial-memory` and before `TRIAL_MB`.
pub(super) const VARIABLE: &str = "TARN_TRIAL_MEMORY_MB";

/// A limit as a person writes it. Lean reads its own `-M` as an `int`.
pub(super) fn megabytes(text: &str) -> Option<usize> {
    text.parse::<i32>().ok().filter(|&n| n > 0).map(|n| n as usize)
}

/// The limit for the trials of this command: what its option asks for, or what
/// is in `VARIABLE`, or `TRIAL_MB`. The variable is not read where the option is
/// given.
pub(super) fn trial(asked: Option<usize>, variable: Option<&std::ffi::OsStr>) -> Result<usize> {
    let Some(text) = variable.filter(|_| asked.is_none()) else { return Ok(asked.unwrap_or(TRIAL_MB)) };
    text.to_str().and_then(megabytes)
        .ok_or_else(|| usage(format!("{VARIABLE} expects a positive number of megabytes, not {text:?}. Unset it for the default of {TRIAL_MB}")))
}

pub(super) fn set() -> bool {
    MOST.get().is_some()
}

/// Do `work`, where no process that this thread starts may hold over `most` MB.
/// `TARN_FAULT="trial-memory <MB>"` asks for less, to test what a build does then.
pub(super) fn within<T>(most: usize, work: impl FnOnce() -> T) -> T {
    let fault = env::var("TARN_FAULT").ok();
    let less = fault.and_then(|fault| fault.strip_prefix("trial-memory ")?.parse().ok());
    with(Some(less.map_or(most, |less: usize| less.min(most))), work)
}

/// Do `work` with no limit: what others need too, and may have built before.
pub(super) fn without<T>(work: impl FnOnce() -> T) -> T {
    with(None, work)
}

fn with<T>(most: Option<usize>, work: impl FnOnce() -> T) -> T {
    struct Back(Option<usize>);
    impl Drop for Back {
        fn drop(&mut self) {
            MOST.set(self.0);
        }
    }
    let _back = Back(MOST.replace(most));
    work()
}

/// The resident memory of a process, which both Darwin and Linux give in KiB.
pub(super) fn rss_kib(pid: u32) -> Option<u64> {
    let out = Command::new("ps").args(["-o", "rss=", "-p", &pid.to_string()]).output().ok()?;
    std::str::from_utf8(&out.stdout).ok()?.trim().parse().ok()
}

/// `root` and all that it started, each with its resident memory in KiB.
fn tree(root: u32) -> Vec<(u32, u64)> {
    let Ok(out) = Command::new("ps").args(["-axo", "pid=,ppid=,rss="]).output() else { return vec![] };
    let rows: Vec<[u64; 3]> = String::from_utf8_lossy(&out.stdout).lines()
        .filter_map(|line| line.split_whitespace().map(|n| n.parse().ok()).collect::<Option<Vec<_>>>()?.try_into().ok())
        .collect();
    let mut tree: Vec<_> = rows.iter().filter(|r| r[0] == u64::from(root)).map(|r| (root, r[2])).collect();
    let mut at = 0;
    while let Some(&(parent, _)) = tree.get(at) {
        tree.extend(rows.iter().filter(|r| r[1] == u64::from(parent)).map(|r| (r[0] as u32, r[2])));
        at += 1;
    }
    tree
}

/// `wait` for the process `root`, that this thread started. An error if it, or
/// one that it started, went over the limit: then all of them were ended.
pub(super) fn watched<T>(root: u32, wait: impl FnOnce() -> T) -> Result<T> {
    let Some(most) = MOST.get() else { return Ok(wait()) };
    let signal = |name: &str, pids: Vec<u32>| Command::new("kill").arg(name).args(pids.iter().map(u32::to_string)).output();
    let (running, ended) = channel::<()>();
    let (waited, over) = std::thread::scope(|scope| {
        let watch = scope.spawn(move || loop {
            if ended.recv_timeout(Duration::from_millis(50)) != Err(RecvTimeoutError::Timeout) {
                return false;
            }
            if tree(root).iter().any(|&(_, kib)| kib > most as u64 * 1024) {
                // Stopped it starts no other while the rest are found.
                let _ = signal("-STOP", vec![root]);
                let _ = signal("-KILL", tree(root).into_iter().map(|(pid, _)| pid).collect());
                return true;
            }
        });
        let waited = wait();
        drop(running);
        (waited, watch.join().unwrap_or(false))
    });
    if over { Err(optimize::over_memory(most).into()) } else { Ok(waited) }
}

#[test]
fn the_option_comes_before_the_variable_and_that_before_the_default() {
    let limit = |asked, variable: Option<&str>| trial(asked, variable.map(std::ffi::OsStr::new)).map_err(|e| e.to_string());

    assert_eq!(limit(None, None), Ok(3500));
    assert_eq!(limit(None, Some("8000")), Ok(8000));
    for variable in [None, Some("8000"), Some("0"), Some("much")] {
        assert_eq!(limit(Some(12000), variable), Ok(12000), "{variable:?}");
    }
    for wrong in ["0", "-1", "", "8GB", "3.5", "2147483648"] {
        let error = limit(None, Some(wrong)).unwrap_err();
        assert!(error.contains(&format!("TARN_TRIAL_MEMORY_MB expects a positive number of megabytes, not {wrong:?}")), "{error}");
    }
}

#[test]
fn a_process_over_its_memory_is_ended_with_all_it_started() {
    // Arrange: a shell that waits for another, which writes its number. Any
    // process holds over a megabyte.
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("pid");
    let run = |script: &str, most| within(most, || run_command(Command::new("sh").args(["-c", script])).map_err(|e| e.to_string()));
    let nested = format!("sh -c 'echo $$ > {0}.new; mv {0}.new {0}; sleep 20; true'; true", file.display());

    // Act
    let start = std::time::Instant::now();
    let over = within(1, || {
        let mut child = Command::new("sh").args(["-c", &nested]).spawn().unwrap();
        while !file.exists() { std::thread::sleep(Duration::from_millis(5)); }
        MOST.set(Some(0));
        watched(child.id(), || child.wait()).unwrap_err().to_string()
    });

    // Assert
    let inner: u32 = fs::read_to_string(&file).unwrap().trim().parse().unwrap();
    assert!(start.elapsed().as_secs() < 10 && !optimize::settled(&over) && over.contains("over 0 MB"), "{over}");
    assert!(tree(inner).is_empty() && !set());
    assert!(within(1, || without(|| run_command(&mut Command::new("true"))).is_ok() && set()));
    assert_eq!(run("echo said", 1000), Ok(b"said\n".to_vec()));
    let failed = run("echo said; exit 3", 1000).unwrap_err();
    assert!(failed.contains(" failed\nsaid") && !optimize::settled(&failed), "{failed}");
}
