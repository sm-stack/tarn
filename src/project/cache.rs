//! Content fingerprints for local build products. No proof or replay results
//! are cached here. Include file names and lengths, including for empty files.
use super::*;
use sha2::{Digest, Sha256};
use std::sync::OnceLock;

#[derive(Default, Clone)]
pub(super) struct Key(Sha256);

impl Key {
    pub fn add(&mut self, bytes: impl AsRef<[u8]>) {
        let bytes = bytes.as_ref();
        self.0.update((bytes.len() as u64).to_le_bytes());
        self.0.update(bytes);
    }

    pub fn file(&mut self, path: impl AsRef<Path>) -> Result<()> {
        let path = path.as_ref();
        self.add(path.as_os_str().as_encoded_bytes());
        self.add(fs::read(path)?);
        Ok(())
    }

    pub fn directory(&mut self, dir: &Path) -> Result<()> {
        for path in files(dir)? {
            self.file(path)?;
        }
        Ok(())
    }

    pub fn digest(&self) -> String {
        format!("{:x}", self.0.clone().finalize())
    }

    pub fn matches(&self, stamp: impl AsRef<Path>) -> bool {
        fs::read_to_string(stamp).ok().as_deref() == Some(&self.digest())
    }

    pub fn save(&self, path: &Path) -> Result<()> {
        let parent = path.parent().unwrap();
        fs::create_dir_all(parent)?;
        let tmp = tempfile::NamedTempFile::new_in(parent)?;
        fs::write(tmp.path(), self.digest())?;
        tmp.persist(path)?;
        Ok(())
    }

    pub fn compiler() -> Result<Self> {
        static HASH: OnceLock<Key> = OnceLock::new();
        if let Some(key) = HASH.get() {
            return Ok(key.clone());
        }
        let mut key = Key::default();
        key.add(fs::read(own_exe()?)?);
        let _ = HASH.set(key.clone());
        Ok(key)
    }

    pub fn project(p: &Project) -> Result<Self> {
        let mut key = Self::compiler()?;
        key.file(manifest())?;
        p.add_calldata(&mut key);
        for path in sources()? {
            key.file(path)?;
        }
        key.add(Self::library(p)?.digest());
        Ok(key)
    }

    pub fn library(p: &Project) -> Result<Self> {
        let mut key = Self::default();
        key.file("lean-toolchain")?;
        key.file("lake-manifest.json")?;
        let formal = p.formal(Path::new(".."))?;
        key.file(formal.join("lakefile.toml"))?;
        if let Some(pool) = &p.workers {
            key.add(&pool.fingerprint);
        }
        for file in lean_sources(&formal.join("Tarn"))? {
            key.file(file)?;
        }
        Ok(key)
    }
}

pub(super) fn manifest() -> &'static str {
    if Path::new("../Tarn.toml").exists() {
        "../Tarn.toml"
    } else {
        "../tarn.toml"
    }
}

pub(super) fn files(dir: &Path) -> Result<Vec<PathBuf>> {
    let mut paths = vec![];
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        if entry.file_type()?.is_file() {
            paths.push(entry.path());
        }
    }
    paths.sort();
    Ok(paths)
}

// Pin layout witnesses to the same checker and generator as trial exports.
// Project edits preserving the graph can still reuse the layout. A trial past
// the limit on its work is kept as well, since the limit is in the key and the
// work is the same on every machine. No other failure is.
pub(super) fn layout(cmd: &mut Command, library: Option<&Key>) -> Result<Vec<u8>> {
    keep::started(cmd);
    let out = PathBuf::from(cmd.get_args().nth(2).unwrap());
    // The trials of a build have their directories side by side. It is not in
    // the key: what they tell each other changes no answer.
    if let Some(build) = out.parent() {
        cmd.env(tarn::bounds::SHARED, build.join("bounds"));
    }
    let run = |cmd: &mut Command| run_command(cmd).inspect_err(|e| keep::failed(&out, &e.to_string()));
    let Some(library) = library else {
        let result = run(cmd);
        // A verifier failure is a compiler bug even when another candidate
        // can be laid out. Never silently treat it as a search refusal.
        if tarn::verify_ir::enabled() {
            if let Err(e) = &result {
                assert!(!e.to_string().contains("invalid IR "), "{e}");
            }
        }
        return result;
    };
    let mut args = cmd.get_args();
    let command = args.next().unwrap();
    debug_assert_eq!(command, "__candidate");
    let graph = args.next().unwrap();
    args.next();
    let mut key = Key::compiler()?;
    key.add(library.digest());
    key.add(fs::read(graph)?);
    for arg in args {
        key.add(arg.as_encoded_bytes());
    }
    stored(Path::new("cache/layout"), &key, &out, || run(cmd))
}

/// The file that stands for a trial past its limit, with its diagnostic.
const PAST: &str = "past";

/// The files that `run` leaves in `out`, from the entry of `key` if it is there.
fn stored(parent: &Path, key: &Key, out: &Path, run: impl FnOnce() -> Result<Vec<u8>>) -> Result<Vec<u8>> {
    let root = parent.join(key.digest());
    let stamp = root.join("digest");
    let data = root.join("data");
    let digest = |dir: &Path| -> Result<Key> {
        let mut sum = key.clone();
        for file in files(dir)? {
            sum.add(file.file_name().unwrap().as_encoded_bytes());
            sum.add(fs::read(file)?);
        }
        Ok(sum)
    };
    if digest(&data).is_ok_and(|sum| sum.matches(&stamp)) {
        if let Ok(error) = fs::read_to_string(data.join(PAST)) {
            keep::failed(out, &error);
            return Err(error.into());
        }
        fs::create_dir_all(out)?;
        for file in files(&data)? {
            fs::copy(&file, out.join(file.file_name().unwrap()))?;
        }
        return Ok(vec![]);
    }
    let save = |fill: &dyn Fn(&Path) -> Result<()>| -> Result<()> {
        fs::create_dir_all(parent)?;
        let tmp = tempfile::tempdir_in(parent)?;
        let dir = tmp.path().join("data");
        fs::create_dir(&dir)?;
        fill(&dir)?;
        digest(&dir)?.save(&tmp.path().join("digest"))?;
        replace(tmp, &root)
    };
    let log = match run() {
        Ok(log) => log,
        Err(e) => {
            if let Some(past) = optimize::past_limit(&e.to_string()) {
                save(&|dir| Ok(fs::write(dir.join(PAST), &past)?))?;
            }
            return Err(e);
        }
    };
    if !["code.hex", "code-loop.hex", "code.obj", "code-loop.obj"]
        .iter()
        .any(|name| out.join(name).is_file())
    {
        return Ok(log);
    }
    save(&|dir| {
        for file in files(out)? {
            fs::copy(&file, dir.join(file.file_name().unwrap()))?;
        }
        Ok(())
    })?;
    Ok(log)
}

// Concurrent publishers have the same key, so whichever of them comes last
// may find its entry there or the damaged one gone. A damaged entry can be
// replaced without touching the live output directory.
pub(super) fn replace(entry: tempfile::TempDir, root: &Path) -> Result<()> {
    if root.exists() {
        let old = tempfile::tempdir_in(root.parent().unwrap())?;
        match fs::rename(root, old.path().join("old")) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e.into()),
            _ => {}
        }
    }
    match fs::rename(entry.path(), root) {
        Err(e) if !matches!(e.kind(), std::io::ErrorKind::DirectoryNotEmpty | std::io::ErrorKind::AlreadyExists) => Err(e.into()),
        _ => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Mutex;

    #[test]
    fn fingerprints_cover_names_bytes_options_and_missing_files() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().join("out");
        fs::create_dir(&dir).unwrap();
        let stamp = tmp.path().join("stamp");
        let key = |option: &[u8]| {
            let mut k = Key::default();
            k.add(option);
            k.directory(&dir).unwrap();
            k
        };
        let file = dir.join("data");
        fs::write(&file, b"abcd").unwrap();
        key(b"fast").save(&stamp).unwrap();
        assert!(key(b"fast").matches(&stamp));
        assert!(!key(b"full").matches(&stamp));
        fs::write(&file, b"abce").unwrap();
        assert!(!key(b"fast").matches(&stamp));
        fs::write(&file, b"abcd").unwrap();
        fs::rename(&file, dir.join("other")).unwrap();
        assert!(!key(b"fast").matches(&stamp));
        fs::remove_file(dir.join("other")).unwrap();
        assert!(!key(b"fast").matches(&stamp));
    }

    #[test]
    fn of_the_failures_only_one_past_the_limit_is_kept() {
        // Arrange
        let tmp = tempfile::tempdir().unwrap();
        let ask = |parent: &str, rule: &str| {
            let mut ran = false;
            let error = stored(&tmp.path().join(parent), &Key::default(), &tmp.path().join("out"), || {
                ran = true;
                Err(format!("\"tarn\" failed\n{}\n", optimize::refusal("layout", rule, "after 7")).into())
            }).unwrap_err().to_string();
            (ran, error)
        };

        // Act
        let (first, again) = (ask("a", crate::EFFORT), ask("a", crate::EFFORT));
        let other = [ask("b", "objects"), ask("b", "objects")];

        // Assert: it reads the same from the cache.
        assert!(first.0 && !again.0);
        assert!(optimize::past_limit(&again.1).is_some());
        assert_eq!(optimize::past_limit(&first.1), optimize::past_limit(&again.1));
        assert!(other[0].0 && other[1].0);

        // A damaged entry is no answer.
        let entry = fs::read_dir(tmp.path().join("a")).unwrap().next().unwrap().unwrap().path();
        fs::write(entry.join("data").join(PAST), "changed").unwrap();
        assert!(ask("a", crate::EFFORT).0);
    }

    #[test]
    fn publishers_of_one_entry_all_succeed() {
        // Arrange
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("entry");
        let start = std::sync::Barrier::new(4);
        let failed = Mutex::new(vec![]);
        // Act
        std::thread::scope(|s| {
            for _ in 0..4 {
                s.spawn(|| {
                    for _ in 0..200 {
                        let entry = tempfile::tempdir_in(tmp.path()).unwrap();
                        fs::write(entry.path().join("data"), "same").unwrap();
                        start.wait();
                        // A panic here would leave the others waiting.
                        if let Err(e) = replace(entry, &root) {
                            failed.lock().unwrap().push(e.to_string());
                        }
                    }
                });
            }
        });
        // Assert
        assert_eq!(failed.into_inner().unwrap(), Vec::<String>::new());
        assert_eq!(fs::read_to_string(root.join("data")).unwrap(), "same");
        assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), 1);
        // Another failure is still one.
        let entry = tempfile::tempdir_in(tmp.path()).unwrap();
        assert!(replace(entry, &tmp.path().join("none/entry")).is_err());
    }

    /// The copy waits until its file is replaced, then starts itself.
    #[test]
    fn a_replaced_binary_starts_itself_again() {
        const NAME: &str = "project::cache::tests::a_replaced_binary_starts_itself_again";
        const DIR: &str = "TARN_TEST_REPLACED";
        let wait = |path: PathBuf| {
            for _ in 0..2000 {
                if path.exists() {
                    return;
                }
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
            panic!("timed out waiting for {}", path.display());
        };
        if let Some(dir) = env::var_os(DIR).map(PathBuf::from) {
            fs::write(dir.join("ready"), "").unwrap();
            wait(dir.join("replaced"));
            let list = Command::new(own_exe().unwrap()).arg("--list").output().unwrap();
            assert!(String::from_utf8_lossy(&list.stdout).contains(NAME));
            return;
        }
        // Arrange
        let tmp = tempfile::tempdir().unwrap();
        let (exe, other) = (tmp.path().join("tarn"), tmp.path().join("other"));
        fs::copy(env::current_exe().unwrap(), &exe).unwrap();
        fs::copy(&exe, &other).unwrap();
        let copy = Command::new(&exe)
            .args([NAME, "--exact"])
            .env(DIR, tmp.path())
            .stdout(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        wait(tmp.path().join("ready"));
        // Act
        fs::rename(&other, &exe).unwrap();
        fs::write(tmp.path().join("replaced"), "").unwrap();
        // Assert
        let out = copy.wait_with_output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
    }

    #[test]
    fn scheduling_preserves_tie_order_and_limits_workers() {
        use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
        let active = AtomicUsize::new(0);
        let peak = AtomicUsize::new(0);
        let result = parallel(2, (0..8).collect(), |i| {
            peak.fetch_max(active.fetch_add(1, SeqCst) + 1, SeqCst);
            std::thread::sleep(std::time::Duration::from_millis(8 - i));
            active.fetch_sub(1, SeqCst);
            i
        });
        assert_eq!(result, (0..8).collect::<Vec<_>>());
        assert!(peak.load(SeqCst) <= 2);
    }
}
