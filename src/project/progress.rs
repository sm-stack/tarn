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

/// The log without what Lake says of library modules that did not fail. It
/// repeats their warnings in every build, above the error of the project.
fn own_lines(log: &str) -> String {
    let mut library = false;
    log.split_inclusive('\n').filter(|line| {
        let module = ["] Built ", "] Building ", "] Replayed "].iter()
            .find_map(|verb| line.split_once(verb))
            .filter(|(head, _)| head.contains(" [") && head.ends_with(|c: char| c.is_ascii_digit()));
        if let Some((head, name)) = module {
            library = name.starts_with("Tarn.") && !head.starts_with('✖');
        } else if ["Some required targets", "error: build failed"].iter().any(|end| line.starts_with(end)) {
            library = false;
        }
        !library
    }).collect()
}

/// `lake build`, with each module as it is done: in place on a terminal and a
/// line now and then in a log. The error is that of `run_command`, without the
/// warnings of the library.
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
    Err(format!("{cmd:?} failed\n{}{}", own_lines(&String::from_utf8_lossy(&log)), String::from_utf8_lossy(&errors)).into())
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
    fn a_failure_leaves_out_warnings_of_the_library() {
        let warned = "⚠ [143/206] Replayed Tarn.Tx.Graph\nwarning: Tarn/Tx/Graph.lean:9:0: deprecated\nHint: Replace it\n";
        let main = "⚠ [204/206] Replayed Notes\nwarning: Notes.lean:1:0: unused\n✖ [205/206] Building Main (1s)\nerror: Main.lean:3:0: broken\n";
        let end = "Some required targets logged failures:\n- Main\n";
        assert_eq!(own_lines(&format!("{warned}{main}{end}")), format!("{main}{end}"));
        assert_eq!(own_lines(&format!("{warned}{end}")), end);
        // An error of the library itself stays.
        let broken = "✖ [9/206] Building Tarn.Lang\nerror: Tarn/Lang.lean:1:0: broken\n";
        assert_eq!(own_lines(broken), broken);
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
