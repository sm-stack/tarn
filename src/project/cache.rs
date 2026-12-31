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
        key.add(fs::read(own_exe()?)?);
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
