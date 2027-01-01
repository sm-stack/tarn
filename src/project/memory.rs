//! Advisory memory and timing estimates. They may delay the next sibling,
//! never skip one, stop one or change the proof presented to the kernel.
use super::*;
use serde::{Deserialize, Serialize};
use std::{
    cell::RefCell,
    collections::BTreeMap,
    sync::{atomic::{AtomicU32, AtomicU64, Ordering::Relaxed}, mpsc, Mutex},
    time::{Duration, Instant},
};

pub(super) const RESERVE: u64 = 1 << 30;
type Probe = (Option<u64>, bool);

#[cfg(any(target_os = "linux", test))]
fn kb(text: &str, key: &str) -> Option<u64> {
    let value = text.lines().find_map(|s| s.strip_prefix(key))?;
    value.trim().strip_suffix(" kB")?.trim().parse::<u64>().ok()?.checked_mul(1024)
}

#[cfg(any(target_os = "linux", test))]
fn linux(mem: &str, membership: &str, root: &Path) -> Option<u64> {
    let mut free = kb(mem, "MemAvailable:")?;
    // A v2 leaf may be unlimited while a parent shares its budget with
    // other children. Subtract usage at the same level as each limit.
    let relative = membership.lines().find_map(|s| s.strip_prefix("0::/"))
        .map(Path::new)
        .filter(|p| p.components().all(|c| matches!(c, std::path::Component::Normal(_))))
        .unwrap_or(Path::new(""));
    for group in relative.ancestors() {
        let dir = root.join(group);
        let limit = match fs::read_to_string(dir.join("memory.max")) {
            Ok(s) => s,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(_) => return None,
        };
        if limit.trim() == "max" { continue; }
        let limit: u64 = limit.trim().parse().ok()?;
        let used = fs::read_to_string(dir.join("memory.current")).ok()?;
        free = free.min(limit.saturating_sub(used.trim().parse().ok()?));
    }
    Some(free)
}

#[cfg(any(target_os = "linux", test))]
fn psi(text: &str) -> Option<bool> {
    let some = text.lines().find_map(|s| s.strip_prefix("some "))?;
    let pct: f64 = some.split_whitespace().find_map(|s| s.strip_prefix("avg10="))?.parse().ok()?;
    (0.0..=100.0).contains(&pct).then_some(pct > 10.0)
}

#[cfg(any(target_os = "macos", test))]
fn vm_stat(text: &str) -> Option<u64> {
    let size: u64 = text.lines().next()?.split_once("page size of ")?.1.split_once(" bytes")?.0.parse().ok()?;
    let count = |key: &str| {
        let v = text.lines().find_map(|line| line.strip_prefix(key))?;
        v.trim().trim_end_matches('.').parse::<u64>().ok()
    };
    // Purgeable pages can already be inactive. Count only half the
    // inactive queue since reclaiming dirty pages may require writeback.
    let pages = count("Pages free:")?.checked_add(count("Pages speculative:")?)?
        .checked_add(count("Pages inactive:")? / 2)?;
    pages.checked_mul(size).filter(|_| size > 0)
}

#[cfg(any(target_os = "macos", test))]
fn level(text: &str) -> Option<bool> { Some(text.trim().parse::<u32>().ok()? > 1) }

#[cfg(target_os = "macos")]
fn output(program: &str, args: &[&str]) -> Option<String> {
    let out = Command::new(program).args(args).output().ok()?;
    out.status.success().then(|| String::from_utf8(out.stdout).ok())?
}

#[cfg(target_os = "macos")]
fn read_probe() -> Option<Probe> {
    let pressure = level(&output("sysctl", &["-n", "kern.memorystatus_vm_pressure_level"])?)?;
    Some((output("vm_stat", &[]).and_then(|s| vm_stat(&s)), pressure))
}

#[cfg(target_os = "linux")]
fn read_probe() -> Option<Probe> {
    let pressure = match fs::read_to_string("/proc/pressure/memory") {
        Ok(s) => psi(&s)?,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
        Err(_) => return None,
    };
    let free = fs::read_to_string("/proc/meminfo").ok().and_then(|mem| {
        let membership = fs::read_to_string("/proc/self/cgroup").unwrap_or_default();
        linux(&mem, &membership, Path::new("/sys/fs/cgroup"))
    });
    Some((free, pressure))
}

pub(super) fn probe() -> Probe {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    { read_probe().unwrap_or_default() }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    { (None, false) }
}

/// Bytes already promised to active jobs cannot also pay for a new job.
/// An unknown need requires a solo pilot when the host probe is available.
pub(super) fn admit(active: &[(Option<u64>, u64)], next: Option<u64>, cap: usize,
    (free, pressure): Probe) -> bool {
    if active.is_empty() { return true; }
    if active.len() >= cap || pressure { return false; }
    let Some(free) = free else { return true };
    let Some(mut room) = free.checked_sub(RESERVE) else { return false };
    for &(need, rss) in active {
        let Some(left) = need.and_then(|n| room.checked_sub(n.saturating_sub(rss))) else { return false };
        room = left;
    }
    next.is_some_and(|n| n <= room)
}

#[derive(Default)]
pub(super) struct Lane {
    pub pid: AtomicU32,
    current: Mutex<Option<(Instant, u64)>>,
    pub peak: AtomicU64,
}

// pid, parent, current bytes, high-water bytes
type Process = (u32, u32, u64, u64);

#[cfg(target_os = "linux")]
fn processes() -> Option<Vec<Process>> {
    Some(fs::read_dir("/proc").ok()?.flatten().filter_map(|entry| {
        let id = entry.file_name().to_str()?.parse().ok()?;
        let text = fs::read_to_string(entry.path().join("status")).ok()?;
        let parent = text.lines().find_map(|s| s.strip_prefix("PPid:"))?.trim().parse().ok()?;
        let rss = kb(&text, "VmRSS:")?;
        Some((id, parent, rss, kb(&text, "VmHWM:").unwrap_or(rss)))
    }).collect())
}

#[cfg(target_os = "macos")]
fn processes() -> Option<Vec<Process>> {
    let text = output("ps", &["-axo", "pid=,ppid=,rss="])?;
    text.lines().map(|line| {
        let mut fields = line.split_whitespace();
        let pid = fields.next()?.parse().ok()?;
        let parent = fields.next()?.parse().ok()?;
        let bytes = fields.next()?.parse::<u64>().ok()?.checked_mul(1024)?;
        Some((pid, parent, bytes, bytes))
    }).collect()
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn processes() -> Option<Vec<Process>> { None }

fn usage(root: u32, all: &[Process]) -> (u64, u64) {
    let mut family = vec![root];
    let (mut rss, mut high) = (0u64, 0u64);
    let mut i = 0;
    while let Some(&id) = family.get(i) {
        for &(pid, parent, now, peak) in all {
            if pid == id {
                rss = rss.saturating_add(now);
                high = high.saturating_add(peak);
            } else if parent == id && !family.contains(&pid) {
                family.push(pid);
            }
        }
        i += 1;
    }
    (rss, high)
}

impl Lane {
    fn sample(&self, at: Instant, table: Option<&[Process]>) {
        let pid = self.pid.load(Relaxed);
        let current = table.filter(|_| pid != 0).map(|all| {
            let (rss, peak) = usage(pid, all);
            self.peak.fetch_max(peak, Relaxed);
            (at, rss)
        });
        *self.current.lock().unwrap() = current;
    }

    // A failed or stalled sampler cannot reduce the outstanding promise.
    pub fn rss(&self) -> u64 {
        if self.pid.load(Relaxed) == 0 { return 0; }
        self.current.lock().unwrap().filter(|(at, _)| at.elapsed() < Duration::from_secs(2))
            .map_or(0, |(_, rss)| rss)
    }
}

/// A single sampler for all Lake process trees in this window. Closing
/// the channel wakes it immediately, including during unwinding.
pub(super) fn monitor<T>(lanes: &[Lane], run: impl FnOnce() -> T) -> T {
    std::thread::scope(|scope| {
        let (stop, rx) = mpsc::channel::<()>();
        let _ = std::thread::Builder::new().spawn_scoped(scope, move || {
            let mut delay = Duration::from_millis(300);
            while let Err(mpsc::RecvTimeoutError::Timeout) = rx.recv_timeout(delay) {
                delay = Duration::from_secs(1);
                let at = Instant::now();
                let table = processes();
                for lane in lanes { lane.sample(at, table.as_deref()); }
            }
        });
        let answer = run();
        drop(stop);
        answer
    })
}

#[derive(Clone, Copy, Default, Serialize, Deserialize)]
pub(super) struct Sample {
    pub ms: u64,
    pub rss_kb: u64,
    n: u64,
}

impl Sample {
    pub fn need(self, pilot: u64) -> Option<u64> {
        let bytes = if self.rss_kb == 0 { pilot } else { self.rss_kb.saturating_mul(1024) };
        (bytes > 0).then(|| bytes.saturating_add(bytes.saturating_mul(15).div_ceil(100)))
    }
}

#[derive(Clone, Default, Serialize, Deserialize)]
struct Search { ms: u64 }

#[derive(Default, Serialize, Deserialize)]
struct Times {
    v: u8,
    modules: BTreeMap<String, Sample>,
    #[serde(default)]
    search: Search,
}

impl Times {
    fn read(path: &Path) -> Self {
        fs::read(path).ok().and_then(|b| serde_json::from_slice::<Self>(&b).ok())
            .filter(|t| t.v == 1).unwrap_or_default()
    }

    fn merge(self, path: &Path) -> Result<()> {
        if self.modules.is_empty() && self.search.ms == 0 { return Ok(()); }
        // The lock must survive replacement of times.json by rename.
        let lock = fs::File::options().create(true).append(true).open(path.with_extension("lock"))?;
        lock.lock()?;
        let mut saved = Self::read(path);
        saved.v = 1;
        for (name, mut value) in self.modules {
            if let Some(old) = saved.modules.get(&name) {
                value.n = value.n.saturating_add(old.n);
                if value.rss_kb == 0 { value.rss_kb = old.rss_kb; }
            }
            saved.modules.insert(name, value);
        }
        if self.search.ms > 0 { saved.search = self.search; }
        let tmp = tempfile::NamedTempFile::new_in(path.parent().unwrap())?;
        serde_json::to_writer(tmp.as_file(), &saved)?;
        tmp.persist(path)?;
        Ok(())
    }
}

// Only the coordinator owns estimates. Workers publish RSS through Lane.
thread_local! {
    static HISTORY: RefCell<Times> = RefCell::default();
    static CHANGES: RefCell<Times> = RefCell::default();
}

pub(super) struct Session(Option<PathBuf>);
pub(super) fn session(cache: Option<&cache::Cache>) -> Session {
    let path = cache.map(|c| c.epoch.join("times.json"));
    HISTORY.set(path.as_deref().map(Times::read).unwrap_or_default());
    CHANGES.set(Times::default());
    Session(path)
}

impl Drop for Session {
    fn drop(&mut self) {
        let changes = CHANGES.take();
        if let Some(path) = &self.0 { let _ = changes.merge(path); }
    }
}

pub(super) fn previous(name: &str) -> Sample {
    HISTORY.with_borrow(|t| t.modules.get(name).copied().unwrap_or_default())
}

pub(super) fn record(name: &str, ms: u64, peak: u64, built: bool) {
    if !built { return; }
    CHANGES.with_borrow_mut(|t| {
        let sample = t.modules.entry(name.to_owned()).or_default();
        sample.ms = ms;
        if peak > 0 { sample.rss_kb = peak.div_ceil(1024); }
        sample.n += 1;
    });
}

pub(super) fn search(start: Instant) {
    CHANGES.with_borrow_mut(|t| t.search.ms = start.elapsed().as_millis() as u64);
}

pub(super) fn remaining(estimates: &[Sample], completed: &[u64], lanes: usize) -> Option<u64> {
    let mean = completed.iter().copied().fold(0u64, u64::saturating_add).checked_div(completed.len() as u64);
    let mut total = 0u64;
    for s in estimates {
        total = total.saturating_add(if s.ms > 0 { s.ms } else { mean.unwrap_or(0) });
    }
    (total > 0).then(|| total.div_ceil(lanes.max(1) as u64))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn linux_uses_the_tightest_remaining_budget_up_to_the_mount_root() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let mem = "MemTotal: 987654 kB\nMemAvailable:   512 kB\n";
        let membership = "7:cpu:/other\n0::/team/job/leaf\n";
        let available = || linux(mem, membership, root);
        let write = |file: &str, value: &str| fs::write(root.join(file), value).unwrap();
        assert_eq!(available(), Some(512 << 10));
        assert_eq!(linux("MemAvailable: 100 MB", "", root), None);
        fs::create_dir_all(root.join("team/job/leaf")).unwrap();
        write("team/job/leaf/memory.max", "max\n");
        write("team/job/memory.max", "800000");
        write("team/job/memory.current", "20");
        assert_eq!(available(), Some(512 << 10));
        write("team/memory.max", "800\n");
        write("team/memory.current", "300");
        assert_eq!(available(), Some(500));
        write("team/job/memory.current", "799900");
        assert_eq!(available(), Some(100));
        write("memory.max", "300");
        assert_eq!(available(), None);
        write("memory.current", "800");
        assert_eq!(available(), Some(0));
        write("memory.current", "50");
        for fallback in ["", "0::/", "0::/../outside", "0::/missing"] {
            assert_eq!(linux(mem, fallback, root), Some(250));
        }
        write("team/job/memory.max", "oops");
        assert_eq!(available(), None);
    }

    #[test]
    fn mac_pages_and_pressure_do_not_double_count_purgeable_pages() {
        let mac = "Mach Virtual Memory Statistics: (page size of 16384 bytes)
Pages free: 1.
Pages inactive: 2.
Pages speculative: 3.
Pages purgeable: 4.";
        assert_eq!(vm_stat(mac), Some(5 * 16384));
        assert_eq!(vm_stat(&mac.replace("Pages inactive: 2.", "Pages inactive: 3.")), Some(5 * 16384));
        assert_eq!(vm_stat(mac.split("Pages purgeable:").next().unwrap()), Some(5 * 16384));
        assert_eq!(vm_stat(&mac.replace("16384", "many")), None);
        assert_eq!(vm_stat(&mac.replace("Pages free:", "Other:")), None);
        assert_eq!(psi("some avg10=10.00 avg60=25.00"), Some(false));
        assert_eq!(psi("some avg10=10.01 avg60=0.00"), Some(true));
        assert_eq!(psi("full avg10=20.00"), None);
        assert_eq!(level("1\n"), Some(false));
        assert_eq!(level("2"), Some(true));
        assert_eq!(level("bad"), None);
    }

    #[test]
    fn failed_or_stale_samples_restore_the_full_promise_but_keep_the_peak() {
        let lane = Lane::default();
        lane.pid.store(2, Relaxed);
        let table = [(2, 1, 5, 9)];
        let allowed = || admit(&[(Some(10), lane.rss())], Some(5), 2, (Some(RESERVE + 10), false));
        lane.sample(Instant::now(), Some(&table));
        assert!(allowed());
        lane.sample(Instant::now(), None);
        assert!(!allowed());
        lane.sample(Instant::now() - Duration::from_secs(3), Some(&table));
        assert!(!allowed());
        lane.sample(Instant::now(), Some(&table));
        lane.pid.store(0, Relaxed);
        assert!(!allowed());
        assert_eq!(lane.peak.load(Relaxed), 9);
        assert_eq!(usage(2, &[(4, 3, 5, 9), (3, 2, 6, 6), (2, 1, 1, 3), (7, 1, 50, 50)]), (12, 18));
    }

    #[test]
    fn admission_reserves_unconsumed_promises_on_generated_traces() {
        for cap in [1, 2, 4] {
            for pressure in [true, false] {
                for free in [None, Some(0), Some(RESERVE + 30), Some(RESERVE + 60)] {
                    for used in [5, 20, 30] {
                        for n in 0..=cap {
                            let active = vec![(Some(20), used); n];
                            let cost = RESERVE + 15 + n as u64 * (20u64.saturating_sub(used));
                            let allowed = n == 0 || n < cap && !pressure && free.is_none_or(|f| f >= cost);
                            assert_eq!(admit(&active, Some(15), cap, (free, pressure)), allowed);
                        }
                    }
                }
            }
        }
        let room = (Some(u64::MAX), false);
        assert!(admit(&[], None, 4, room));
        assert!(!admit(&[(None, 0)], Some(1), 4, room));
        assert!(!admit(&[(Some(1), 0)], None, 4, room));
        assert_eq!(Sample::default().need(100), Some(115));
        assert_eq!(Sample {rss_kb: 100, ..Sample::default()}.need(200), Some(115 * 1024));
    }

    #[test]
    fn estimates_merge_by_epoch_replace_corruption_and_keep_cached_steps() {
        let tmp = tempfile::tempdir().unwrap();
        let path = tmp.path().join("times.json");
        fs::write(&path, "broken").unwrap();
        assert!(Times::read(&path).modules.is_empty());
        std::thread::scope(|scope| {
            for id in [1, 2] {
                let path = &path;
                scope.spawn(move || {
                    let _session = Session(Some(path.clone()));
                    record("Main", 1200, 2048, true);
                    record(&format!("Part{id}"), 2000 * id, 4096, true);
                    record("cached", 2000, 1024, false);
                    record("Main", 3000, 1024, false);
                    search(Instant::now() - Duration::from_secs(1));
                });
            }
        });
        let times = Times::read(&path);
        assert_eq!(times.modules.len(), 3);
        assert_eq!(times.modules["Main"].n, 2);
        assert_eq!(times.modules["Main"].ms, 1200);
        assert_eq!(times.modules["Main"].rss_kb, 2);
        assert_eq!(times.modules["Part1"].rss_kb, 4);
        assert!(times.search.ms >= 1000);
        assert!(Times::read(&tmp.path().join("other/times.json")).modules.is_empty());
        let left = [times.modules["Part1"], times.modules["Part2"], Sample::default()];
        assert_eq!(remaining(&left, &[2000, 4000], 1), Some(9000));
        assert_eq!(remaining(&left, &[2000, 4000], 3), Some(3000));
        assert_eq!(remaining(&[Sample::default()], &[], 1), None);
    }
}
