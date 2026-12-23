//! One SHA-256 over the Lean sources of the bridge to EthLib. `build.rs`
//! takes it of the checkout that it builds, and `tarn audit --ethlib` of the
//! library that a project uses. The two have to agree.
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::{fs, io};

/// The sources of the core package, below the root of the repository.
pub fn files(root: &Path) -> io::Result<Vec<PathBuf>> {
    let mut names: Vec<PathBuf> = ["lakefile.toml", "lean-toolchain", "ethlib.pin", "Bridge.lean"]
        .iter().map(|name| Path::new("bridges/ethlib").join(name)).collect();
    for item in fs::read_dir(root.join("bridges/ethlib/Bridge"))? {
        let name = item?.file_name();
        if Path::new(&name).extension().is_some_and(|ext| ext == "lean") {
            names.push(Path::new("bridges/ethlib/Bridge").join(name));
        }
    }
    names.sort();
    Ok(names)
}

pub fn of(root: &Path) -> io::Result<String> {
    let mut hash = Sha256::new();
    for name in files(root)? {
        let text = fs::read(root.join(&name))?;
        let name = name.to_string_lossy();
        hash.update((name.len() as u64).to_le_bytes());
        hash.update(name.as_bytes());
        hash.update((text.len() as u64).to_le_bytes());
        hash.update(text);
    }
    Ok(format!("{:x}", hash.finalize()))
}
