//! Immutable, independently checksummed segments. A malformed or unavailable
//! segment costs time only. The parent collects under its exclusive lease.
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs::{self, File},
    io::{self, Read, Seek, SeekFrom, Write},
    path::{Path, PathBuf},
    sync::{Mutex, OnceLock},
};

pub(crate) type Key = [u8; 32];
const ROW: usize = 44;
const MAX_INDEX: usize = 64 << 20;
const MAGIC: &[u8] = b"TARNSEG1";
const BUFFER: usize = 8 << 20;
type Batch = BTreeMap<Key, Vec<u8>>;

struct Segment {
    file: File,
    index: Vec<(Key, u64, u32)>,
}

impl Segment {
    fn open(path: &Path) -> Option<Self> {
        let mut file = File::open(path).ok()?;
        let end = file.metadata().ok()?.len().checked_sub(8)?;
        let mut header = [0; 12];
        file.read_exact(&mut header).ok()?;
        if &header[..8] != MAGIC {
            return None;
        }
        let size = (u32::from_le_bytes(header[8..].try_into().ok()?) as usize).checked_mul(ROW)?;
        let mut next = 12 + size as u64;
        if next > end || size > MAX_INDEX {
            return None;
        }
        let mut bytes = vec![0; size];
        file.read_exact(&mut bytes).ok()?;
        let mut digest = [0; 8];
        file.seek(SeekFrom::Start(end)).ok()?;
        file.read_exact(&mut digest).ok()?;
        if digest != Sha256::digest(&bytes)[..8] {
            return None;
        }
        let mut index = Vec::new();
        for row in bytes.chunks_exact(ROW) {
            let key: Key = row[..32].try_into().ok()?;
            let at = u64::from_le_bytes(row[32..40].try_into().ok()?);
            let len = u32::from_le_bytes(row[40..].try_into().ok()?);
            if at != next
                || len as usize > BUFFER
                || index.last().is_some_and(|&(k, _, _)| k >= key)
            {
                return None;
            }
            next = next.checked_add(len as u64 + 8)?;
            index.push((key, at, len));
        }
        (next == end).then_some(Self { file, index })
    }

    fn get(&mut self, key: &Key) -> Option<Vec<u8>> {
        let i = self.index.binary_search_by_key(key, |row| row.0).ok()?;
        let (_, at, len) = self.index[i];
        self.file.seek(SeekFrom::Start(at)).ok()?;
        let mut data = vec![0; len as usize];
        Self::read_blob(&mut self.file, &mut data)?;
        Some(data)
    }

    fn read_blob(input: &mut impl Read, data: &mut [u8]) -> Option<()> {
        input.read_exact(data).ok()?;
        let mut digest = [0; 8];
        input.read_exact(&mut digest).ok()?;
        (digest == Sha256::digest(data)[..8]).then_some(())
    }

    // The collector visits all entries. Read the contiguous bodies once,
    // without a binary search, a seek and two system calls per stretch.
    fn scan(mut self, mut into: Option<&mut Batch>) -> Option<()> {
        let Some(&(_, first, _)) = self.index.first() else {
            return Some(());
        };
        self.file.seek(SeekFrom::Start(first)).ok()?;
        let mut input = io::BufReader::with_capacity(128 << 10, self.file);
        let mut data = Vec::new();
        for (key, _, len) in self.index {
            data.resize(len as usize, 0);
            Self::read_blob(&mut input, &mut data)?;
            if let Some(batch) = &mut into {
                batch
                    .entry(key)
                    .or_insert_with(|| std::mem::take(&mut data));
            }
        }
        Some(())
    }
}

fn publish(dir: &Path, batch: &Batch, max_index: usize) -> io::Result<PathBuf> {
    // Never retire readable inputs in favor of a segment the reader rejects.
    if batch.len() > max_index.min(MAX_INDEX) / ROW {
        return Err(io::ErrorKind::InvalidInput.into());
    }
    fs::create_dir_all(dir)?;
    let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
    let mut index = Vec::with_capacity(ROW * batch.len());
    let mut offset = 12 + (ROW * batch.len()) as u64;
    for (key, body) in batch {
        index.extend_from_slice(key);
        index.extend_from_slice(&offset.to_le_bytes());
        index.extend_from_slice(&(body.len() as u32).to_le_bytes());
        offset += body.len() as u64 + 8;
    }
    tmp.write_all(MAGIC)?;
    tmp.write_all(&(batch.len() as u32).to_le_bytes())?;
    tmp.write_all(&index)?;
    let mut out = io::BufWriter::new(&mut tmp);
    for body in batch.values() {
        out.write_all(body)?;
        out.write_all(&Sha256::digest(body)[..8])?;
    }
    out.write_all(&Sha256::digest(&index)[..8])?;
    out.flush()?;
    drop(out);
    let path = dir.join(format!(
        "seg-{}-{}",
        std::process::id(),
        tmp.path().file_stem().unwrap_or_default().to_string_lossy()
    ));
    tmp.persist_noclobber(&path)?;
    Ok(path)
}

fn paths(dir: &Path) -> impl Iterator<Item = PathBuf> {
    fs::read_dir(dir)
        .into_iter()
        .flatten()
        .flatten()
        .filter(|e| {
            e.file_type().is_ok_and(|t| t.is_file())
                && e.file_name().as_encoded_bytes().starts_with(b"seg-")
        })
        .map(|e| e.path())
}

pub fn collect(dir: &Path) {
    collect_with_limit(dir, MAX_INDEX);
}

fn collect_with_limit(dir: &Path, max_index: usize) {
    let files: Vec<_> = paths(dir).collect();
    let merge = files.len() > 64;
    let mut batch = Batch::new();
    for path in &files {
        let valid = Segment::open(path).and_then(|seg| seg.scan(merge.then_some(&mut batch)));
        if valid.is_none() {
            let _ = fs::remove_file(path);
        }
    }
    if merge && publish(dir, &batch, max_index).is_ok() {
        for path in files {
            let _ = fs::remove_file(path);
        }
    }
}

pub(crate) struct Store {
    dir: PathBuf,
    segments: Vec<Segment>,
    pending: Batch,
    bytes: usize,
    hits: usize,
    queries: usize,
}

impl Store {
    fn flush(&mut self) {
        if self.pending.is_empty() {
            return;
        }
        if let Some(seg) = publish(&self.dir, &self.pending, MAX_INDEX)
            .ok()
            .and_then(|p| Segment::open(&p))
        {
            self.segments.push(seg);
        }
        self.bytes = 0;
        self.pending.clear();
    }

    pub fn get(&mut self, key: &Key) -> Option<Vec<u8>> {
        self.queries += 1;
        let data = self
            .pending
            .get(key)
            .cloned()
            .or_else(|| self.segments.iter_mut().find_map(|seg| seg.get(key)))?;
        self.hits += 1;
        Some(data)
    }

    pub fn put(&mut self, key: Key, data: Vec<u8>) {
        if data.len() > BUFFER {
            return;
        }
        self.bytes += ROW + data.len() + 8;
        self.pending.insert(key, data);
        if self.bytes >= BUFFER {
            self.flush();
        }
    }
}

pub(crate) fn store() -> Option<&'static Mutex<Store>> {
    static STORE: OnceLock<Option<Mutex<Store>>> = OnceLock::new();
    STORE
        .get_or_init(|| {
            let dir = PathBuf::from(std::env::var_os("TARN_CACHE")?).join("stretch");
            let segments = paths(&dir).filter_map(|p| Segment::open(&p)).collect();
            Some(Mutex::new(Store {
                dir,
                segments,
                pending: Batch::new(),
                bytes: 0,
                hits: 0,
                queries: 0,
            }))
        })
        .as_ref()
}

pub fn flush() {
    if let Some(mut data) = store().and_then(|s| s.lock().ok()) {
        data.flush();
        if std::env::var_os("TARN_TIME").is_some() {
            println!(
                "  [probe] stretch hits={} queries={}",
                data.hits, data.queries
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn an_oversized_index_preserves_the_original_segments() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let mut originals = Vec::new();
        for i in 0..65 {
            let batch = BTreeMap::from([([i; 32], vec![i])]);
            originals.push(publish(dir, &batch, MAX_INDEX).unwrap());
        }

        collect_with_limit(dir, 65 * ROW - 1);
        assert_eq!(paths(dir).count(), 65);
        for (i, path) in originals.iter().enumerate() {
            let i = i as u8;
            assert_eq!(Segment::open(path).unwrap().get(&[i; 32]), Some(vec![i]));
        }

        collect_with_limit(dir, 65 * ROW);
        assert_eq!(paths(dir).count(), 1);
        let mut merged = Segment::open(&paths(dir).next().unwrap()).unwrap();
        for i in 0..65 {
            assert_eq!(merged.get(&[i; 32]), Some(vec![i]));
        }
    }

    #[test]
    fn a_broken_segment_is_a_miss() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let key = [1; 32];
        let batch = BTreeMap::from([(key, vec![7, 9])]);
        for at in [0, 12, 56, 58, 67] {
            let path = publish(dir, &batch, MAX_INDEX).unwrap();
            assert_eq!(Segment::open(&path).unwrap().get(&key), Some(vec![7, 9]));
            let mut raw = fs::read(&path).unwrap();
            if at == 67 {
                raw.truncate(at);
            } else {
                raw[at] ^= 1;
            }
            fs::write(&path, raw).unwrap();
            assert!(Segment::open(&path).and_then(|mut s| s.get(&key)).is_none());
            collect(dir);
            assert!(!path.exists());
        }
        for _ in 0..65 {
            publish(dir, &batch, MAX_INDEX).unwrap();
        }
        collect(dir);
        assert_eq!(paths(dir).count(), 1);
    }
}
