//! The compiled files of a stateful project. Lake takes one that has a
//! matching trace for the source, whoever wrote both. An audit therefore
//! removes them, and Lake compiles what was scanned.
//!
//! An audit without `--ethlib` keeps the generated modules and Statements,
//! whose proofs take the longest: it loads them as data, compares the type of
//! the theorem with the entry and the bytes and replays every proof. Where
//! another module that imports them is compiled, they go too, since syntax in
//! them would act on it.
//!
//! The library is another matter. A clone of Lake's lies below the project and
//! is built again (`clone.rs`). A path is a checkout of the user's, which other
//! projects share. Its objects are never removed, and the audit says so.
use super::*;

/// Where Lake puts compiled modules, below `.lake/build`.
const MODULES: [&str; 2] = ["lib/lean", "ir"];

/// Remove what Lake built in the package `root`, except the modules `kept`.
/// This goes by the files and not by the sources: a file system may find an
/// object under another case of its name.
pub(super) fn clear(root: &Path, kept: &[String]) -> Result<()> {
    let build = root.join(".lake/build");
    if build.symlink_metadata().is_err() {
        return Ok(());
    }
    clone::within(root, ".lake/build")?;
    let kept: Vec<_> = kept.iter().map(|name| name.replace('.', "/")).collect();
    sweep(&build, "", &kept)
}

fn sweep(dir: &Path, at: &str, kept: &[String]) -> Result<()> {
    for item in fs::read_dir(dir)? {
        let item = item?;
        let (path, kind) = (item.path(), item.file_type()?);
        let name = item.file_name().to_string_lossy().into_owned();
        let below = format!("{at}{name}");
        if kind.is_dir() {
            sweep(&path, &format!("{below}/"), kept)?;
            // One that still has a kept module stays.
            let _ = fs::remove_dir(&path);
            continue;
        }
        // Main.olean, Main.olean.hash, Main.setup.json and so on.
        let module = format!("{at}{}", name.split('.').next().unwrap_or_default());
        let keep = MODULES.iter().filter_map(|m| module.strip_prefix(m)?.strip_prefix('/')).any(|m| kept.iter().any(|k| k == m));
        if !(keep && kind.is_file()) {
            fs::remove_file(path)?;
        }
    }
    Ok(())
}

/// What an audit in `formal/` says of the library package that it read.
pub(super) fn premise(library: &Path) -> Result<String> {
    let dir = library.canonicalize()?;
    let head = Path::new(clone::DIR).join(".git/HEAD");
    if dir.starts_with(env::current_dir()?.canonicalize()?.join(clone::DIR)) {
        return Ok(format!("Tarn library {} (git {}, its files compared with the commit and its objects built by this audit)",
            dir.display(), fs::read_to_string(head)?.trim()));
    }
    let within = dir.starts_with(env::current_dir()?.canonicalize()?.join("..").canonicalize()?);
    let note = if within { ". They lie in the project: remove its .lake first unless you built it" } else { "" };
    Ok(format!("Tarn library {} (path; library objects not rebuilt){note}", dir.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn below(dir: &Path) -> Vec<String> {
        let mut found: Vec<_> = lean_free(dir, dir);
        found.sort();
        found
    }

    fn lean_free(root: &Path, dir: &Path) -> Vec<String> {
        fs::read_dir(dir).unwrap().flat_map(|item| {
            let path = item.unwrap().path();
            if path.is_dir() { lean_free(root, &path) } else { vec![path.strip_prefix(root).unwrap().display().to_string()] }
        }).collect()
    }

    #[test]
    fn only_the_kept_modules_stay() {
        let tmp = tempfile::tempdir().unwrap();
        let build = tmp.path().join(".lake/build");
        clear(tmp.path(), &[]).unwrap();
        for file in [
            "lib/lean/Main.olean", "lib/lean/Main.olean.hash", "lib/lean/Main.trace", "lib/lean/Main.olean.private", "ir/Main.setup.json",
            "lib/lean/statements.trace", "lib/lean/StatementsX.olean", "lib/lean/Statements/Deep.olean", "lib/lean/Orphan.olean",
            "lib/lean/Witness.olean", "lib/Statements.olean", "bin/x", "Statements.olean",
            "lib/lean/Safe/Witness.olean", "lib/lean/Safe/Witness.trace", "ir/Safe/Witness.c", "ir/Statements.c",
        ] {
            fs::create_dir_all(build.join(file).parent().unwrap()).unwrap();
            fs::write(build.join(file), "").unwrap();
        }

        clear(tmp.path(), &["Statements".into(), "Safe.Witness".into()]).unwrap();
        assert_eq!(below(&build), ["ir/Safe/Witness.c", "ir/Statements.c", "lib/lean/Safe/Witness.olean", "lib/lean/Safe/Witness.trace"]);
        clear(tmp.path(), &[]).unwrap();
        assert_eq!(below(&build), [""; 0]);
    }

    /// A link could name the objects of a library that others share.
    #[cfg(unix)]
    #[test]
    fn a_link_out_of_the_project_is_not_followed() {
        let tmp = tempfile::tempdir().unwrap();
        let (root, shared) = (tmp.path().join("formal"), tmp.path().join("shared"));
        fs::create_dir_all(root.join(".lake")).unwrap();
        fs::create_dir_all(shared.join("lib")).unwrap();
        fs::write(shared.join("lib/Tarn.olean"), "").unwrap();
        std::os::unix::fs::symlink(&shared, root.join(".lake/build")).unwrap();
        let error = clear(&root, &[]).unwrap_err().to_string();
        assert!(error.contains("Remove the link"), "{error}");

        fs::remove_file(root.join(".lake/build")).unwrap();
        fs::create_dir(root.join(".lake/build")).unwrap();
        std::os::unix::fs::symlink(shared.join("lib"), root.join(".lake/build/lib")).unwrap();
        clear(&root, &[]).unwrap();
        assert!(!root.join(".lake/build/lib").exists() && shared.join("lib/Tarn.olean").exists());
    }
}
