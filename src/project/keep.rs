//! Keeps the failed trials of a build for a report: what a layout was given
//! and what it left, under .tarn/failed. A trial works in a temporary
//! directory that ends with the build. Nothing here fails a build, and
//! nothing is read back or removed later.
use super::*;
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::Mutex;

/// Whether to keep a refused layout too, and not a bug alone.
static ALL: AtomicBool = AtomicBool::new(false);
/// The graph and the flags of each layout by its output directory.
static STARTED: Mutex<Option<HashMap<PathBuf, (PathBuf, Vec<String>)>>> = Mutex::new(None);

pub(super) fn all(on: bool) {
    ALL.store(on, Relaxed);
}

/// Remember what `tarn __candidate <graph> <out> <flags>` was asked.
pub(super) fn started(cmd: &Command) {
    let mut args = cmd.get_args().skip(1);
    if let (Some(graph), Some(out)) = (args.next(), args.next()) {
        let flags = args.map(|a| a.to_string_lossy().into_owned()).collect();
        let mut runs = STARTED.lock().unwrap_or_else(|e| e.into_inner());
        runs.get_or_insert_default().insert(out.into(), (graph.into(), flags));
    }
}

/// Keep the layout in `out` that failed with `error`, where it counts as a
/// bug of the compiler or everything is kept.
pub(super) fn failed(out: &Path, error: &str) {
    if !ALL.load(Relaxed) && !optimize::is_bug(error) {
        return;
    }
    let runs = STARTED.lock().unwrap_or_else(|e| e.into_inner());
    let Some((graph, flags)) = runs.as_ref().and_then(|r| r.get(out)) else { return };
    match write(Path::new("failed"), graph, flags, out, error) {
        Ok(dir) => eprintln!("  Kept the failed trial in .tarn/{}", dir.display()),
        Err(e) => eprintln!("  Cannot keep the failed trial: {e}"),
    }
}

fn write(root: &Path, graph: &Path, flags: &[String], out: &Path, error: &str) -> Result<PathBuf> {
    let source = fs::read(graph)?;
    let mut key = cache::Key::default();
    key.add(&source);
    flags.iter().for_each(|flag| key.add(flag));
    let dir = root.join(&key.digest()[..16]);
    if dir.exists() {
        fs::remove_dir_all(&dir)?;
    }
    fs::create_dir_all(&dir)?;
    fs::write(dir.join("graph"), source)?;
    fs::write(dir.join("flags"), flags.join(" ") + "\n")?;
    fs::write(dir.join("error"), error)?;
    if let Some(input) = optimize::failing_input(error) {
        fs::write(dir.join("calldata.hex"), input)?;
    }
    // A layout can fail before it has a directory.
    for file in cache::files(out).unwrap_or_default() {
        fs::copy(&file, dir.join(file.file_name().unwrap()))?;
    }
    Ok(dir)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_failed_trial_keeps_its_input_and_what_it_left() {
        // Arrange
        let temp = tempfile::tempdir().unwrap();
        let (root, out, graph) = (temp.path().join("failed"), temp.path().join("out"), temp.path().join("g"));
        fs::create_dir(&out).unwrap();
        fs::write(&graph, "W 4\nO 0\n").unwrap();
        for ext in ["ir", "facts", "plan", "hex"] {
            fs::write(out.join("code").with_extension(ext), ext).unwrap();
        }
        let flags = ["--hot".to_owned(), "1".into()];
        let run = |flags: &[String], error: &str| write(&root, &graph, flags, &out, error).unwrap();

        // Act
        let dir = run(&flags, "old");
        fs::write(dir.join("stale"), "").unwrap();
        let again = run(&flags, "new");
        let other = run(&flags[..0], "new");

        // Assert: one directory to a trial, with nothing of an earlier build.
        assert_eq!(dir, again);
        assert_ne!(dir, other);
        let read = |name: &str| fs::read_to_string(dir.join(name)).unwrap();
        assert_eq!([read("graph"), read("flags"), read("error")], ["W 4\nO 0\n", "--hot 1\n", "new"]);
        assert_eq!([read("code.ir"), read("code.facts"), read("code.plan"), read("code.hex")], ["ir", "facts", "plan", "hex"]);
        assert!(!dir.join("stale").exists());
        assert!(run(&flags, "no output yet").join("error").exists());
    }

    #[test]
    fn a_trial_that_left_nothing_is_kept_too() {
        let temp = tempfile::tempdir().unwrap();
        fs::write(temp.path().join("g"), "W 4\n").unwrap();
        let dir = write(&temp.path().join("failed"), &temp.path().join("g"), &[], &temp.path().join("none"), "e").unwrap();
        assert_eq!(cache::files(&dir).unwrap().len(), 3);
    }
}
