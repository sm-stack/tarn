//! Temporary projects use the same Lake package as a checked-in contract.
use std::{fs, path::Path};

pub fn package(dir: &Path, name: &str, entry: &str, source: &str) {
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("formal");
    let src = dir.join("src");
    fs::create_dir_all(&src).unwrap();
    fs::copy(library.join("lean-toolchain"), src.join("lean-toolchain")).unwrap();
    fs::write(src.join("Main.lean"), source).unwrap();
    fs::write(src.join("Statements.lean"),
        include_str!("../../tests/tx/fixed/src/Statements.lean").replace("dispatch", entry)).unwrap();
    fs::write(src.join("lakefile.toml"), format!(
        "name = {name:?}\ndefaultTargets = ['Statements']\n\n[[require]]\nname = 'tarn'\npath = {library:?}\n\n\
         [[lean_lib]]\nname = 'Statements'\nroots = ['Main', 'Witness', 'Statements']\n")).unwrap();
    fs::write(dir.join("Tarn.toml"), format!("name = {name:?}\nentry = {entry:?}\n")).unwrap();
}
