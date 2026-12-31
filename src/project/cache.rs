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
        key.0.update(fs::read(own_exe()?)?);
        let _ = HASH.set(key.clone());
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

#[cfg(test)]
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

#[cfg(test)]
mod tests {
    use super::*;


    #[test]
    fn fingerprints_cover_names_bytes_options_and_missing_files() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().join("out");
        fs::create_dir(&dir).unwrap();
        let stamp = tmp.path().join("stamp");
        let key = |option: &[u8]| {
            let mut k = Key::default();
            k.add(option);
            for path in files(&dir).unwrap() { k.file(path).unwrap(); }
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
}

/// One shared lease for the whole build, including all Lake subprocesses.
pub(super) struct Cache {
    pub epoch: PathBuf,
    pub warm: bool,
    lock: fs::File,
}

pub(super) fn configure(command: &mut Command, cache: Option<&Cache>) {
    for key in ["TARN_CACHE", "TARN_CACHE_RECORD", "TARN_BOUNDS", "TARN_FACETS_WARM", "TARN_FACETS_RECORD"] {
        command.env_remove(key);
    }
    if let Some(cache) = cache {
        command.env("TARN_CACHE", &cache.epoch).env("TARN_BOUNDS", cache.epoch.join("bounds"));
    }
}

fn entries(path: &Path) -> impl Iterator<Item = PathBuf> {
    fs::read_dir(path).into_iter().flatten().flatten()
        .filter(|e| e.file_type().is_ok_and(|t| !t.is_symlink())).map(|e| e.path())
}

fn size(path: &Path) -> u64 {
    if path.is_dir() { entries(path).map(|p| size(&p)).sum() }
    else { path.metadata().map_or(0, |m| m.len()) }
}

fn epochs(root: &Path) -> Vec<PathBuf> {
    let mut dirs: Vec<_> = entries(root).filter(|p| p.is_dir() && p.file_name().and_then(|s| s.to_str())
        .is_some_and(|s| s.len() == 16 && s.bytes().all(|b| b.is_ascii_hexdigit()))).collect();
    dirs.sort_by_cached_key(|p| std::cmp::Reverse(p.metadata().and_then(|m| m.modified()).ok()));
    dirs
}

pub(super) fn describe(root: &Path) {
    println!("  Cache {} ({} bytes)", root.display(), size(root));
    for dir in epochs(root) { println!("    {}", dir.display()); }
}

impl Cache {
    pub fn open(project: &Path) -> Result<Self> {
        let root = project.join(".tarn/cache");
        fs::create_dir_all(&root)?;
        let lock = fs::File::options().create(true).append(true).open(root.join("lock"))?;
        lock.lock_shared()?;
        let epoch = root.join(&Key::compiler()?.digest()[..16]);
        fs::create_dir_all(&epoch)?;
        let _ = fs::File::open(&epoch).and_then(|f| f.set_modified(std::time::SystemTime::now()));
        Ok(Self { epoch, lock, warm: false })
    }

    fn collect(&self, cap: u64) {
        let Some(root) = self.epoch.parent() else { return };
        for dir in epochs(root).into_iter().filter(|d| *d != self.epoch).skip(1) {
            let _ = fs::remove_dir_all(dir);
        }
        let mut files = Vec::new();
        for tier in ["stretch", "arms", "bounds", "codes"] {
            let path = self.epoch.join(tier);
            if path.is_symlink() { continue; }
            for file in entries(&path) {
                if file.file_name().is_some_and(|n| n.as_encoded_bytes().starts_with(b".")) {
                    discard(&file);
                } else {
                    files.push(file);
                }
            }
        }
        let mut total = size(&self.epoch);
        if total > cap {
            files.sort_by_cached_key(|p| p.metadata().and_then(|m| m.modified()).ok());
            for path in files {
                let n = size(&path);
                if discard(&path) { total = total.saturating_sub(n); }
                if total <= cap / 4 * 3 { break; }
            }
        }
        // Bound the input to compaction even after a large fanout build.
        let stretch = self.epoch.join("stretch");
        if !stretch.is_symlink() { tarn::store::collect(&stretch); }
    }
}

fn discard(path: &Path) -> bool {
    if path.is_dir() { fs::remove_dir_all(path) } else { fs::remove_file(path) }.is_ok()
}

impl Drop for Cache {
    fn drop(&mut self) {
        if self.lock.unlock().is_ok() && self.lock.try_lock().is_ok() {
            let mb = env::var("TARN_CACHE_MAX_MB").ok().and_then(|n| n.parse::<u64>().ok()).unwrap_or(512);
            self.collect(mb.saturating_mul(1 << 20));
        }
    }
}

#[cfg(test)]
#[test]
fn the_cache_stays_under_its_cap() {
    let tmp = tempfile::tempdir().unwrap();
    let cache = Cache::open(tmp.path()).unwrap();
    let root = cache.epoch.parent().unwrap();
    for epoch in ["1234567890abcdef", "aaaaaaaaaaaaaaaa"] {
        fs::create_dir(root.join(epoch)).unwrap();
    }
    let codes = cache.epoch.join("codes");
    for i in 0..6 {
        let dir = codes.join(i.to_string());
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("data"), vec![0; 300000]).unwrap();
    }
    cache.collect(1 << 20);
    assert!(size(&cache.epoch) <= 768 << 10);
    assert_eq!(epochs(root).len(), 2);
    assert!(cache.epoch.exists());
}

#[test]
fn another_compiler_reads_nothing() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join(".tarn/cache");
    let other = root.join("1234567890abcdef");
    fs::create_dir_all(other.join("codes")).unwrap();
    fs::write(other.join("codes/old"), "unrelated compiler").unwrap();
    fs::File::open(&other).unwrap().set_modified(std::time::UNIX_EPOCH).unwrap();
    fs::create_dir(root.join("abcdef1234567890")).unwrap();
    let cache = Cache::open(tmp.path()).unwrap();
    assert_ne!(cache.epoch, other);
    assert!(!cache.epoch.join("codes").exists());
    let mut cmd = Command::new("tarn");
    configure(&mut cmd, Some(&cache));
    let (_, path) = cmd.get_envs().find(|(k, _)| *k == "TARN_CACHE").unwrap();
    assert_eq!(path, Some(cache.epoch.as_os_str()));
    drop(cache);
    assert!(!other.exists());
}
