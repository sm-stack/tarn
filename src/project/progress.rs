//! What a stateful project shows while Lake works. Results go to standard
//! output, all of this to standard error.
use super::*;
use std::{
    io::{BufRead, BufReader, IsTerminal, Read},
    process::Stdio,
    time::{Duration, Instant},
};

/// How often a log that is no terminal gets a line.
const PAUSE: Duration = Duration::from_secs(10);

/// What the next Lake command of the package in `formal` has to build first.
fn first_run(formal: &Path) -> Option<&'static str> {
    let built = |library: PathBuf| library.join(".lake/build/lib/lean/Tarn/Tx/Dispatch.olean").is_file();
    if !tx::library(formal).is_some_and(built) {
        Some("Building the Lean library and the contract. The first run compiles Tarn and may take a few minutes.")
    } else if !formal.join(".lake/build").is_dir() {
        Some("Building the contract for the first time.")
    } else {
        None
    }
}

/// Say so before the first Lake command, which may also clone the library.
pub(super) fn announce(formal: &Path) {
    if let Some(message) = first_run(formal) {
        eprintln!("{message}");
    }
}

/// The count and the module of a line such as `✔ [12/98] Built Tarn.Lang (2s)`.
fn step(line: &str) -> Option<String> {
    let (_, rest) = line.split_once('[')?;
    let (count, rest) = rest.split_once("] Built ")?;
    let (done, all) = count.split_once('/')?;
    (done.parse::<u32>().is_ok() && all.parse::<u32>().is_ok())
        .then(|| format!("  [{count}] {}", rest.split_whitespace().next().unwrap_or_default()))
}

/// `lake build`, with each module as it is done: in place on a terminal and a
/// line now and then in a log. The error is that of `run_command`.
pub(super) fn lake_build(targets: &[&str]) -> Result<()> {
    let mut cmd = Command::new("lake");
    cmd.arg("build").args(targets).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn().map_err(|e| format!("cannot run {cmd:?}: {e}"))?;
    let mut stderr = child.stderr.take().ok_or("lake has no standard error")?;
    // Read apart, or a full pipe would stop Lake.
    let errors = std::thread::spawn(move || {
        let mut bytes = Vec::new();
        stderr.read_to_end(&mut bytes).map(|_| bytes)
    });

    let terminal = std::io::stderr().is_terminal();
    let mut log = Vec::new();
    let mut shown = false;
    let mut last = Instant::now();
    let mut lines = BufReader::new(child.stdout.take().ok_or("lake has no standard output")?);
    loop {
        let start = log.len();
        if lines.read_until(b'\n', &mut log)? == 0 {
            break;
        }
        let Some(step) = step(&String::from_utf8_lossy(&log[start..])) else { continue };
        if terminal {
            eprint!("\r\x1b[2K{step:.70}");
            shown = true;
        } else if last.elapsed() >= PAUSE {
            eprintln!("{step}");
            last = Instant::now();
        }
    }
    if shown {
        eprint!("\r\x1b[2K");
    }
    let errors = errors.join().map_err(|_| "cannot read the errors of lake")??;
    if child.wait()?.success() {
        return Ok(());
    }
    Err(format!("{cmd:?} failed\n{}{}", String::from_utf8_lossy(&log), String::from_utf8_lossy(&errors)).into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn progress_is_the_modules_that_were_built() {
        assert_eq!(step("✔ [12/98] Built Tarn.Lang (2.1s)\n").as_deref(), Some("  [12/98] Tarn.Lang"));
        assert_eq!(step("⚠ [3/8] Built Main (900ms)").as_deref(), Some("  [3/8] Main"));
        for line in ["ℹ [5/8] Replayed Tarn.Lang", "✖ [8/8] Building Main (1s)", "error: xs[i] Built", "Build completed successfully (8 jobs)."] {
            assert_eq!(step(line), None, "{line}");
        }
    }

    #[test]
    fn the_first_run_says_what_it_builds() {
        let tmp = tempfile::tempdir().unwrap();
        let formal = tmp.path().join("formal");
        fs::create_dir(&formal).unwrap();
        fs::write(formal.join("lakefile.toml"), "[[require]]\nname = \"tarn\"\npath = \"../library\"\n").unwrap();
        assert!(first_run(&formal).unwrap().contains("compiles Tarn"));

        let built = tmp.path().join("library/.lake/build/lib/lean/Tarn/Tx");
        fs::create_dir_all(&built).unwrap();
        fs::write(built.join("Dispatch.olean"), "").unwrap();
        assert_eq!(first_run(&formal), Some("Building the contract for the first time."));

        fs::create_dir_all(formal.join(".lake/build")).unwrap();
        assert_eq!(first_run(&formal), None);
    }
}
