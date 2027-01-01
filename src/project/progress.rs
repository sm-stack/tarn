//! What a stateful project shows while Lake works. Results go to standard
//! output, all of this to standard error.
use super::*;
use std::{
    io::{BufRead, BufReader, IsTerminal, Read},
    process::{Child, Stdio},
    time::{Duration, Instant},
};

/// How often a log that is no terminal gets a line.
const PAUSE: Duration = Duration::from_secs(10);

/// Whether the library of the package in `formal` has these modules of
/// `Tarn.Tx`, and so all that they import, as Lake left them.
pub(super) fn library_built(formal: &Path, modules: &[&str]) -> bool {
    tx::library(formal).is_some_and(|library| {
        modules.iter().all(|module| library.join(format!(".lake/build/lib/lean/Tarn/Tx/{module}.olean")).is_file())
    })
}

/// What the next Lake command of the package in `formal` has to build first.
fn first_run(formal: &Path) -> Option<&'static str> {
    if !library_built(formal, &["Dispatch"]) {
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
fn built_step(line: &str) -> Option<(&str, &str)> {
    // Lake 4.36 prefixes successful jobs with a check or the log level.
    // Replayed diagnostics can quote the same text later in the line.
    let rest = ["✔ [", "ℹ [", "⚠ ["].iter().find_map(|prefix| line.strip_prefix(prefix))?;
    let (count, rest) = rest.split_once("] Built ")?;
    let (done, all) = count.split_once('/')?;
    done.parse::<u32>().ok()?;
    all.parse::<u32>().ok()?;
    Some((count, rest.split_whitespace().next()?))
}

fn step(line: &str) -> Option<String> {
    let (count, module) = built_step(line)?;
    Some(format!("  [{count}] {module}"))
}

/// What stands before the module in the line that Lake begins its part of the
/// log with, and the module, such as `✖ [8/8` and `Main (1s)`.
fn heading(line: &str) -> Option<(&str, &str)> {
    ["] Built ", "] Building ", "] Replayed "].iter()
        .find_map(|verb| line.split_once(verb))
        .filter(|(head, _)| head.contains(" [") && head.ends_with(|c: char| c.is_ascii_digit()))
}

/// The kind, the place and the text of a message of Lean, as in
/// `error: Main.lean:3:0: broken`.
fn parts(message: &str) -> Option<(&str, &str, &str)> {
    let (kind, rest) = message.split_once(": ")?;
    let (place, text) = rest.split_once(": ")?;
    Some((kind, place, text.trim_end()))
}

/// What the reader says of a method that an error above it left as a `sorry`.
const READS_SORRY: &str = "unsupported Tx primitive sorryAx";

/// Whether a text is Lean's warning of a `sorry`.
fn warns_of_sorry(text: &str) -> bool {
    text.replace('`', "'") == "declaration uses 'sorry'"
}

/// The place of the `contract` that `error` is of. The error itself stands
/// at a method in the list, and the warnings of the command at its start. The
/// one right `before` the error is of the same command.
fn reads_sorry<'a>(before: &'a str, error: &str) -> Option<&'a str> {
    let ((kind, place, text), (failed, _, why)) = (parts(before)?, parts(error)?);
    (kind == "warning" && warns_of_sorry(text) && failed == "error" && why == READS_SORRY).then_some(place)
}

/// Whether a message only says once more that an error above it left a `sorry`
/// behind. `failed` has the places of every error of the module, and those of
/// the commands that `reads_sorry` finds. A sorry that
/// the author wrote has a place of its own, and its warning stays.
fn follows(message: &str, failed: &[&str]) -> bool {
    let Some((kind, place, text)) = parts(message) else { return false };
    let line = !text.contains('\n');
    match kind {
        "warning" => line && warns_of_sorry(text) && failed.contains(&place),
        "info" => line && text.contains(" depends on axioms: [") && text.contains("sorryAx"),
        "error" if line => text == READS_SORRY
            || text.starts_with("cannot evaluate code because ") && text.ends_with(" uses 'sorry' and/or contains errors"),
        // A pin of axioms that is off by sorryAx and by nothing else.
        "error" => text.contains("Docstring on `#guard_msgs` does not match")
            && text.split_once("\n- ").and_then(|(_, pins)| pins.split_once("\n+ "))
                .is_some_and(|(pin, found)| found.contains("sorryAx, ") && found.replacen("sorryAx, ", "", 1) == pin),
        _ => false,
    }
}

/// The log of a build that failed, without what hides its errors: what Lake
/// says of library modules that did not fail, which it repeats in every build,
/// the modules that were built, the command line of each that was not, and what
/// only follows from an error above it. The first error of a module stays,
/// whatever it says, and so does every error that is none of these.
fn own_lines(log: &str) -> String {
    let footer = |line: &str| ["Some required targets", "error: build failed"].iter().any(|end| line.starts_with(end));
    let starts = |line: &str| {
        heading(line).is_some() || footer(line) || ["error: ", "warning: ", "info: ", "trace: "].iter().any(|kind| line.starts_with(kind))
    };
    let mut messages: Vec<String> = Vec::new();
    for line in log.split_inclusive('\n') {
        match messages.last_mut() {
            Some(message) if !starts(line) => message.push_str(line),
            _ => messages.push(line.into()),
        }
    }

    let mut kept = String::new();
    for module in messages.chunk_by(|_, next| heading(next).is_none() && !footer(next)) {
        if let Some((head, name)) = heading(&module[0]) {
            if head.starts_with('✔') || name.starts_with("Tarn.") && !head.starts_with('✖') {
                continue;
            }
        }
        let is_error = |message: &&String| message.starts_with("error: ");
        let mut failed: Vec<&str> = module.iter().filter(is_error).filter_map(|m| Some(parts(m)?.1)).collect();
        failed.extend(module.windows(2).filter_map(|pair| reads_sorry(&pair[0], &pair[1])));
        let mut after_error = false;
        for message in module {
            if message.starts_with("trace: .> ") || after_error && follows(message, &failed) {
                continue;
            }
            after_error |= is_error(&message);
            kept.push_str(message);
        }
    }
    kept
}

/// One line on the declarations of the project's own modules that a passing
/// build left with a `sorry`. Lake says it again of a module it does not
/// build again, so every run has it.
pub(super) fn sorry_note(log: &str) -> Option<String> {
    let mut own = false;
    let mut places: Vec<&str> = Vec::new();
    for line in log.lines() {
        if let Some((_, name)) = heading(line) {
            own = !name.starts_with("Tarn.");
        } else if let (true, Some(("warning", place, text))) = (own, parts(line)) {
            // A command that makes several declarations has a warning of each.
            if warns_of_sorry(text) && !places.contains(&place) {
                places.push(place);
            }
        }
    }
    let uses = if places.len() == 1 { "declaration uses" } else { "declarations use" };
    (!places.is_empty()).then(|| format!("warning: {uses} `sorry` at {}. `tarn build` will refuse it.", places.join(", ")))
}

/// Lake's standard error without two notes on a new package, which would stand
/// between an error and its hint.
fn own_notes(errors: &str) -> String {
    let note = |line: &str| line.starts_with("info: ")
        && (line.ends_with(": no previous manifest, creating one from scratch") || line == "info: toolchain not updated; already up-to-date");
    errors.split_inclusive('\n').filter(|line| !note(line.trim_end())).collect()
}

fn gib(bytes: u64) -> f64 { bytes as f64 / (1u64 << 30) as f64 }

fn status(text: &str, width: usize, terminal: bool) -> String {
    let line: String = text.chars().map(|c| if c.is_ascii_graphic() { c } else { ' ' })
        .take(width.saturating_sub(1)).collect();
    if terminal { format!("\r\x1b[2K{line}") } else { line }
}

pub(super) struct Proof {
    total: usize,
    cap: usize,
    terminal: bool,
    width: usize,
    start: Instant,
    last: Instant,
    lanes: usize,
    peak: (u64, String),
}

impl Proof {
    pub fn new(total: usize, cap: usize) -> Self {
        let terminal = std::io::stderr().is_terminal();
        let width = if terminal {
            fs::File::open("/dev/tty").ok().and_then(|tty|
                Command::new("stty").arg("size").stdin(tty).output().ok())
                .and_then(|o| String::from_utf8_lossy(&o.stdout).split_whitespace().nth(1)?.parse().ok())
                .or_else(|| env::var("COLUMNS").ok()?.parse().ok()).filter(|n| *n > 0).unwrap_or(80)
        } else {
            eprintln!("proof: starting {total} siblings, up to {cap} lane{}", if cap == 1 { "" } else { "s" });
            usize::MAX
        };
        let start = Instant::now();
        Self { total, cap, terminal, width, start, last: start, lanes: 0, peak: (0, String::new()) }
    }

    pub fn show(&mut self, done: usize, active: &[(&str, u64)], free: Option<u64>, eta: Option<u64>) {
        use std::fmt::Write;
        self.lanes = self.lanes.max(active.len());
        if !self.terminal { return; }
        let mut text = format!("proof {done}/{}  lanes {}/{}", self.total, active.len(), self.cap);
        for &(name, rss) in active {
            let name = name.rsplit('.').next().unwrap_or(name);
            let _ = write!(text, "  {name} {:.1}G", gib(rss));
        }
        if let Some(bytes) = free { let _ = write!(text, "  free {:.1}G", gib(bytes)); }
        if let Some(ms) = eta {
            if ms >= 60000 { let _ = write!(text, "  ~{}m left", ms.div_ceil(60000)); }
            else { let _ = write!(text, "  ~{}s left", ms.div_ceil(1000)); }
        }
        eprint!("{}", status(&text, self.width, true));
    }

    pub fn finished(&mut self, name: &str, peak: u64, done: usize) {
        if peak > self.peak.0 { self.peak = (peak, name.to_owned()); }
        if !self.terminal && self.last.elapsed() >= PAUSE {
            eprintln!("proof {done}/{}  finished {name}", self.total);
            self.last = Instant::now();
        }
    }

    pub fn end(&self, done: usize) {
        let peak = if self.peak.0 == 0 { "not sampled".into() }
            else { format!("{:.2} GiB ({})", gib(self.peak.0), self.peak.1) };
        let line = format!("proof: {done} siblings in {} s, peak {peak}, lanes 1 to {}",
            self.start.elapsed().as_secs(), self.lanes);
        eprintln!("{}", status(&line, self.width, self.terminal));
    }
}

pub(super) fn sibling(target: &str, lane: &memory::Lane) -> Result<bool> {
    build_in(Path::new("."), &[target], Some(lane)).map(|log| rebuilt(&log, target))
}

fn rebuilt(log: &str, target: &str) -> bool {
    let module = target.trim_start_matches('+');
    log.lines().filter_map(built_step).any(|(_, name)| name == module)
}

/// `lake build`, with each module as it is done: in place on a terminal and a
/// line now and then in a log. Returns the log. The error is that of
/// `run_command`, with the lines of the log that `own_lines` keeps.
pub(super) fn lake_build(targets: &[&str]) -> Result<String> {
    lake_build_in(Path::new("."), targets)
}

pub(super) fn lake_build_in(dir: &Path, targets: &[&str]) -> Result<String> {
    build_in(dir, targets, None)
}

fn build_in(dir: &Path, targets: &[&str], sibling: Option<&memory::Lane>) -> Result<String> {
    let mut cmd = lake_command();
    cmd.current_dir(dir);
    cmd.arg("build").args(targets).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn().map_err(|e| Unfinished(format!("cannot run {cmd:?}: {e}")))?;
    use std::sync::atomic::Ordering::Relaxed;
    let start = Instant::now();
    let mut read = |lane: &memory::Lane| {
        lane.pid.store(child.id(), Relaxed);
        let result = read_build(&cmd, &mut child, sibling.is_some());
        lane.pid.store(0, Relaxed);
        result
    };
    if let Some(lane) = sibling { return read(lane); }
    let lane = memory::Lane::default();
    let log = memory::monitor(std::slice::from_ref(&lane), || read(&lane))?;
    // The probe builds Statements alongside already current imports.
    // Attribute the invocation only to targets that actually rebuilt.
    let ms = start.elapsed().as_millis() as u64;
    for target in targets {
        memory::record(target.trim_start_matches('+'), ms, lane.peak.load(Relaxed), rebuilt(&log, target));
    }
    Ok(log)
}

/// Dropping a Child alone leaves it running. Keep the lane occupied until
/// Lake exits, even if a pipe fails or the stderr reader unwinds.
struct Reap<'a>(&'a mut Child);

impl Drop for Reap<'_> {
    fn drop(&mut self) {
        // A successful wait is cached by Child and makes kill a no-op.
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn read_build(cmd: &Command, child: &mut Child, sibling: bool) -> Result<String> {
    let child = Reap(child);
    let mut stderr = child.0.stderr.take().ok_or("lake has no standard error")?;
    let mut lines = BufReader::new(child.0.stdout.take().ok_or("lake has no standard output")?);
    // Read apart, or a full pipe would stop Lake.
    let errors = std::thread::spawn(move || {
        let mut bytes = Vec::new();
        stderr.read_to_end(&mut bytes).map(|_| bytes)
    });

    let terminal = std::io::stderr().is_terminal();
    let mut log = Vec::new();
    let mut shown = false;
    let mut last = Instant::now();
    loop {
        let start = log.len();
        if lines.read_until(b'\n', &mut log)? == 0 {
            break;
        }
        let Some(step) = step(&String::from_utf8_lossy(&log[start..])) else { continue };
        if sibling { continue; }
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
    let log = String::from_utf8_lossy(&log);
    let status = child.0.wait()?;
    if status.success() {
        return Ok(log.into_owned());
    }
    let text = own_lines(&log) + &own_notes(&String::from_utf8_lossy(&errors));
    Err(ended(&format!("{cmd:?}"), status, text.trim_end()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proof_status_fits_the_terminal_and_pipes_are_plain() {
        let text = "proof 3/8  lanes 2/4  Part7 1.5G  ~12s left";
        for w in 0..100 {
            let tty = status(text, w, true);
            let plain = status(text, w, false);
            assert_eq!(tty.strip_prefix("\r\x1b[2K"), Some(plain.as_str()));
            assert!(plain.len() <= w && !plain.contains('\x1b'));
        }
        assert_eq!(status(text, 80, false), text);
        assert!(rebuilt("✔ [2/3] Built Witness.Data (1s)", "+Witness.Data"));
        assert!(!rebuilt("✔ [2/3] Built Main (1s)", "+Witness.Data"));
        let hit = "✔ [1/3] Built Witness.Part10 (2s)\nℹ [2/3] Replayed Witness.Part1 (2s)";
        assert!(!rebuilt(hit, "+Witness.Part1"));
    }

    #[test]
    fn replayed_diagnostics_cannot_report_a_rebuild() {
        for line in [
            "warning: Foo.lean:3:0: [1/2] Built Foo",
            "info: ✔ [1/2] Built Foo (1s)",
            "  [1/2] Built Foo",
            "  ⚠ [1/2] Built Foo (2s)",
            "✔ [1/2] Built Foo.Bar (2s)",
        ] {
            let log = format!("ℹ [1/2] Replayed Foo\n{line}");
            assert!(!rebuilt(&log, "+Foo"), "{log}");
        }
        for icon in ["✔", "ℹ", "⚠"] {
            assert!(rebuilt(&format!("{icon} [1/2] Built Foo (1s)"), "+Foo"));
        }
    }

    #[cfg(unix)]
    #[test]
    fn a_pipe_failure_stops_and_reaps_the_lake_child() {
        use std::os::unix::process::ExitStatusExt;
        let mut cmd = Command::new("sleep");
        cmd.arg("30").stdout(Stdio::null()).stderr(Stdio::piped());
        let mut child = cmd.spawn().unwrap();

        let err = read_build(&cmd, &mut child, true).unwrap_err();
        assert_eq!(err.to_string(), "lake has no standard output");
        assert_eq!(child.try_wait().unwrap().unwrap().signal(), Some(9));
    }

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
        assert_eq!(own_lines(&format!("✔ [8/206] Built Witness (1s)\n{broken}trace: .> LEAN_PATH=/a lean /a/Tarn/Lang.lean\n{end}")), format!("{broken}{end}"));
    }

    #[test]
    fn a_failure_leaves_out_what_follows_from_its_first_error() {
        // What Lake 4.36 says of a misspelled name in a method.
        let sorry = "warning: Main.lean:33:0: declaration uses `sorry`\n";
        let first = "✖ [205/206] Building Main (708ms)\n";
        let typo = "error: Main.lean:23:12: Unknown identifier `oldd`\n";
        let reader = "error: Main.lean:33:0: unsupported Tx primitive sorryAx\n";
        let evaluated = "error: Main.lean:33:0: cannot evaluate code because 'dispatch.specialized.ap' uses 'sorry' and/or contains errors\n";
        let log = format!("{first}trace: .> LEAN_PATH=/a:/b /bin/lean /a/Main.lean --json\n{typo}{sorry}{reader}{evaluated}{sorry}{sorry}");
        assert_eq!(own_lines(&log), format!("{first}{typo}"));

        // The same where the reader's error stands at the method, on the line
        // of the command or below it. A sorry of the author's stays.
        let own = "warning: Main.lean:31:0: declaration uses `sorry`\n";
        for place in ["33:29", "34:2"] {
            let reader = reader.replace("33:0", place);
            let log = format!("{first}{typo}{own}{sorry}{sorry}{reader}{evaluated}{sorry}");
            assert_eq!(own_lines(&log), format!("{first}{typo}{own}"));
        }

        // Without an error above them they are what there is to say.
        let written = format!("{first}{sorry}{reader}");
        assert_eq!(own_lines(&format!("{written}{evaluated}")), written);
        assert_eq!(own_lines(&format!("{first}{evaluated}")), format!("{first}{evaluated}"));
        // An error of one module explains nothing in the next.
        let next = first.replace("Main", "Other");
        assert_eq!(own_lines(&format!("{first}{typo}{next}{evaluated}")), format!("{first}{typo}{next}{evaluated}"));
    }

    #[test]
    fn a_failure_keeps_every_error_of_its_own() {
        let first = "✖ [8/9] Building Statements (1s)\nerror: Statements.lean:18:0: Tactic `decide` proved that the proposition\n  DAG.upper tidied.nodes witness = true\nis false\n";
        let pin = |found: &str| format!("error: Statements.lean:23:0: ❌️ Docstring on `#guard_msgs` does not match generated message:\n\n- info: 'f' depends on axioms: [propext, Quot.sound]\n+ info: 'f' depends on axioms: [{found}]\n");
        let info = "info: Statements.lean:23:15: 'f' depends on axioms: [propext, sorryAx, Quot.sound]\n";
        assert_eq!(own_lines(&format!("{first}{info}{}", pin("propext, sorryAx, Quot.sound"))), first);
        for own in [
            // Another axiom beside sorryAx, or in its place.
            pin("propext, sorryAx, Lean.ofReduceBool, Quot.sound"),
            pin("propext, Classical.choice, Quot.sound"),
            // A sorry that is written somewhere else.
            "warning: Statements.lean:40:8: declaration uses `sorry`\n".into(),
            "error: Statements.lean:41:0: unsupported Tx primitive sorryAx of mine\n".into(),
            "error: Statements.lean:42:0: Type mismatch\n  sorryAx\nhas type\n  Nat\n".into(),
            "warning: Statements.lean:43:0: unused variable `x`\n".into(),
        ] {
            assert_eq!(own_lines(&format!("{first}{own}")), format!("{first}{own}"));
        }
    }

    #[test]
    fn a_passing_build_names_each_sorry_of_the_project() {
        let sorry = |place: &str| format!("warning: {place}: declaration uses `sorry`\n");
        let library = format!("⚠ [143/206] Replayed Tarn.Tx.Graph\n{}", sorry("Tarn/Tx/Graph.lean:9:0"));
        let unused = "⚠ [204/206] Replayed Notes\nwarning: Notes.lean:1:0: unused variable `x`\n";
        assert_eq!(sorry_note(&format!("{library}{unused}Build completed successfully (206 jobs).\n")), None);

        let main = format!("⚠ [205/206] Built Main (1s)\n{0}{0}", sorry("Main.lean:12:8"));
        assert_eq!(sorry_note(&format!("{library}{main}")).unwrap(),
            "warning: declaration uses `sorry` at Main.lean:12:8. `tarn build` will refuse it.");
        let both = format!("⚠ [204/206] Replayed Notes\n{}{main}", sorry("Notes.lean:3:0"));
        assert_eq!(sorry_note(&both).unwrap(),
            "warning: declarations use `sorry` at Notes.lean:3:0, Main.lean:12:8. `tarn build` will refuse it.");
    }

    #[test]
    fn notes_on_a_new_package_are_no_errors() {
        let notes = "info: mycounter: no previous manifest, creating one from scratch\ninfo: toolchain not updated; already up-to-date\n";
        let errors = "info: tarn: cloning https://example.org/tarn.git\nerror: external command 'git' exited with code 128\n";
        assert_eq!(own_notes(&format!("{notes}{errors}")), errors);
    }

    #[test]
    fn the_first_run_says_what_it_builds() {
        let tmp = tempfile::tempdir().unwrap();
        let formal = tmp.path().join("src");
        fs::create_dir(&formal).unwrap();
        fs::write(formal.join("lakefile.toml"), "[[require]]\nname = \"tarn\"\npath = \"../library\"\n").unwrap();
        assert!(first_run(&formal).unwrap().contains("compiles Tarn"));

        let built = tmp.path().join("library/.lake/build/lib/lean/Tarn/Tx");
        fs::create_dir_all(&built).unwrap();
        fs::write(built.join("Dispatch.olean"), "").unwrap();
        assert_eq!(first_run(&formal), Some("Building the contract for the first time."));
        assert!(library_built(&formal, &["Dispatch"]) && !library_built(&formal, &["Dispatch", "Generate"]));

        fs::create_dir_all(formal.join(".lake/build")).unwrap();
        assert_eq!(first_run(&formal), None);
    }
}
