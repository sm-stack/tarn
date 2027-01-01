//! The replay of every proof below the Statements of a stateful project. One
//! `leanchecker --fresh Statements` holds what it imports twice, as it was
//! loaded and as the kernel makes it, with all that the kernel keeps of the
//! largest proofs on top. Here Main goes that way, with everything it imports.
//! Each remaining module is replayed in its own process, including any below
//! Main with a proof that the first replay leaves out. These processes read
//! compiled imports and write nothing for one another.
//!
//! That says as much as one replay does if every process finds the same
//! objects that the others check. The probe rules out what a replay does not
//! compare (`Apart.lean`), and `alone` what it could read in place of a module.
//! One replay over all is safe only without independent theorem copies:
//! fresh replay merges them by name. Either way the objects
//! have to be the same before the probe and after the last process (`Seal`).
use super::*;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};

/// What `leanchecker` would replay other than the object that an import loads:
/// it takes a part beside the object whether that says it has one or not, and
/// every module whose name begins with this one.
fn alone(object: &Path) -> bool {
    !object.with_extension("").is_dir() && ["olean.server", "olean.private"].iter().all(|part| !object.with_extension(part).exists())
}

/// The modules to replay after Main, or why there is one replay for all.
fn rest(report: &str) -> Result<std::result::Result<Vec<String>, String>> {
    let copies: Vec<String> = serde_json::from_str(report.lines().find_map(|line| line.strip_prefix("Tx copies "))
        .ok_or("the probe did not list duplicate owners")?)?;
    let fallback = |why: String| {
        if copies.is_empty() { Ok(Err(why)) }
        else { Err(format!("cannot replay independent theorem copies: {why}").into()) }
    };
    let said = report.lines().find_map(|line| line.strip_prefix("Tx replay ")).ok_or("the probe did not say what to replay")?;
    if let Some(why) = said.strip_prefix("as one: ") {
        return fallback(why.into());
    }
    let modules: Vec<(String, PathBuf)> = serde_json::from_str(said)?;
    if modules.last().is_none_or(|(name, _)| name != "Statements") {
        return Err("the probe did not name Statements last".into());
    }
    // Main is the explicit fresh target. Each other copy needs its own
    // named replay, even if Main imports the defining module.
    for owner in &copies {
        if owner != "Main" && !modules.iter().any(|(name, _)| name == owner) {
            return Err(format!("missing replay of duplicate owner {owner}").into());
        }
    }
    if let Some((name, _)) = modules.iter().find(|(_, object)| !alone(object)) {
        return fallback(format!("{name} has more than one object"));
    }
    Ok(Ok(modules.into_iter().map(|(name, _)| name).collect()))
}

/// The objects of modules that are not the toolchain's, and what was in each
/// file of theirs before the probe read it.
pub(super) struct Seal {
    objects: Vec<PathBuf>,
    parts: BTreeMap<PathBuf, String>,
}

impl Seal {
    /// Of the `modules` of the project here and of the Tarn package `library`,
    /// after they were built.
    pub(super) fn of(modules: &[String], library: &Path) -> Result<Self> {
        let (here, library) = (env::current_dir()?, library.canonicalize()?);
        let object = |name: &String| {
            let package = if name.split('.').next() == Some("Tarn") { &library } else { &here };
            package.join(".lake/build/lib/lean").join(format!("{}.olean", name.replace('.', "/")))
        };
        Self::new(modules.iter().map(object).collect())
    }

    fn new(objects: Vec<PathBuf>) -> Result<Self> {
        Ok(Self { parts: hashes(&objects)?, objects })
    }

    /// Whether these are all the objects that the probe loaded below Statements.
    fn covers(&self, report: &str) -> Result<()> {
        let line = report.lines().find_map(|line| line.strip_prefix("Tx imports Statements ")).ok_or("missing Statements import closure")?;
        let modules: Vec<(String, PathBuf)> = serde_json::from_str(line)?;
        match modules.iter().find(|(_, object)| !self.parts.contains_key(object)) {
            Some((name, _)) => Err(format!("{name} was loaded, and the imports of the sources do not lead to it. Remove .lake/build and run the audit again").into()),
            None => Ok(()),
        }
    }

    fn holds(&self) -> Result<()> {
        if hashes(&self.objects)? != self.parts {
            return Err("a compiled module changed during the audit. Run it again with nothing else building here".into());
        }
        Ok(())
    }
}

/// The SHA-256 of each file that the `objects` have.
fn hashes(objects: &[PathBuf]) -> Result<BTreeMap<PathBuf, String>> {
    let parts = objects.iter().flat_map(|object| ["olean", "olean.server", "olean.private"].map(|part| object.with_extension(part)));
    parts.filter(|path| path.exists()).map(|path| {
        let mut hash = Sha256::new();
        std::io::copy(&mut fs::File::open(&path)?, &mut hash)?;
        Ok((path, format!("{:x}", hash.finalize())))
    }).collect()
}

/// Keep the fresh replay on its own. For the rest, the first failure in
/// import order wins, even if a later module finishes first.
fn each(report: &str, seal: &Seal, jobs: usize, check: impl Fn(&[&str]) -> Result<()> + Sync) -> Result<()> {
    seal.covers(report)?;
    match rest(report)? {
        Ok(modules) => {
            check(&["--fresh", "Main"])?;
            // Skip queued work past a refusal. Earlier checks must still
            // run, including one that a worker has taken but not started.
            let failed = AtomicUsize::new(modules.len());
            let errors = parallel(jobs, modules.into_iter().enumerate().collect(), |(i, module)| {
                if i > failed.load(Ordering::Relaxed) {
                    return None;
                }
                let error = check(&[&module]).err()?;
                failed.fetch_min(i, Ordering::Relaxed);
                // The boxed error cannot cross threads. Keep the distinction
                // run_command makes between an interrupted and a failed check.
                Some((error.is::<Unfinished>(), error.to_string()))
            });
            if let Some((unfinished, message)) = errors.into_iter().flatten().next() {
                return Err(if unfinished { Unfinished(message).into() } else { message.into() });
            }
        }
        Err(why) => {
            eprintln!("In one process, since {why}.");
            check(&["--fresh", "Statements"])?;
        }
    }
    seal.holds()
}

/// Replay what the probe of Statements reported, over the objects of `seal`.
pub(super) fn every(report: &str, seal: &Seal) -> Result<()> {
    let limit = auto_jobs(cpus(), host_ram_bytes());
    let jobs = ["TARN_JOBS", "CHECK_JOBS"].into_iter()
        .find_map(|name| env::var(name).ok()?.parse::<usize>().ok().filter(|&n| n > 0))
        .unwrap_or(limit).min(limit);
    each(report, seal, jobs, |args| lake(&[&["env", "leanchecker"], args].concat()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Mutex;

    const MODULES: [&str; 3] = ["Main", "Witness", "Statements"];

    /// A project of Main, Witness and Statements, and what the probe says of it.
    fn project(dir: &Path) -> String {
        let object = |name: &str| dir.join(format!("{name}.olean"));
        let said = |names: &[&str]| serde_json::to_string(&names.iter().map(|n| (n, object(n))).collect::<Vec<_>>()).unwrap();
        for name in MODULES { fs::write(object(name), name).unwrap(); }
        format!("Tx imports Statements {}\nTx copies []\nTx replay {}\n", said(&MODULES), said(&MODULES[1..]))
    }

    fn seal(dir: &Path, modules: &[&str]) -> Seal {
        Seal::new(modules.iter().map(|name| dir.join(format!("{name}.olean"))).collect()).unwrap()
    }

    fn run(report: &str, seal: &Seal, jobs: usize, then: impl Fn(&str) + Sync) -> (Vec<String>, Result<()>) {
        let ran = Mutex::new(vec![]);
        let result = each(report, seal, jobs, |args| {
            ran.lock().unwrap().push(args.join(" "));
            then(args[args.len() - 1]);
            Ok(())
        });
        (ran.into_inner().unwrap(), result)
    }

    #[test]
    fn main_goes_first_and_each_module_after_it_by_itself() {
        let tmp = tempfile::tempdir().unwrap();
        let report = project(tmp.path());

        let (ran, result) = run(&report, &seal(tmp.path(), &MODULES), 1, |_| ());

        result.unwrap();
        assert_eq!(ran, ["--fresh Main", "Witness", "Statements"]);
    }

    /// The hashes are those from before the probe: what it read has to be what
    /// is replayed, by modules and at once.
    #[test]
    fn an_object_that_changes_after_the_seal_is_refused() {
        for at_once in [false, true] {
            for (file, during) in [("Main.olean", true), ("Main.olean", false), ("Statements.olean.private", true)] {
                // Arrange
                let tmp = tempfile::tempdir().unwrap();
                let mut report = project(tmp.path());
                if at_once { report = report.replace("Tx replay [", "Tx replay as one: ["); }
                let seal = seal(tmp.path(), &MODULES);
                let change = || fs::write(tmp.path().join(file), "other").unwrap();

                // Act: the probe is over, or the last process is about to end.
                if !during { change() }
                let (_, result) = run(&report, &seal, 2, |module| if during && module == "Statements" { change() });

                // Assert
                assert!(result.unwrap_err().to_string().contains("changed during the audit"), "{file} {during} {at_once}");
            }
        }
    }

    #[test]
    fn a_loaded_module_without_a_hash_is_refused() {
        let tmp = tempfile::tempdir().unwrap();
        let report = project(tmp.path());

        let (ran, result) = run(&report, &seal(tmp.path(), &["Main", "Statements"]), 2, |_| ());

        assert!(result.unwrap_err().to_string().contains("Witness was loaded") && ran.is_empty());
    }

    #[test]
    fn what_leanchecker_would_read_instead_has_one_replay_for_all() {
        for beside in ["Witness.olean.private", "Witness.olean.server", "Witness/Other.olean"] {
            let tmp = tempfile::tempdir().unwrap();
            let report = project(tmp.path());
            let path = tmp.path().join(beside);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, "").unwrap();

            let (ran, result) = run(&report, &seal(tmp.path(), &MODULES), 2, |_| ());

            result.unwrap();
            assert_eq!(ran, ["--fresh Statements"], "{beside}");
        }
        let tmp = tempfile::tempdir().unwrap();
        let report = project(tmp.path()).replace("Tx replay [", "Tx replay as one: the kernel makes another T than Main has [");
        let (ran, _) = run(&report, &seal(tmp.path(), &MODULES), 2, |_| ());
        assert_eq!(ran, ["--fresh Statements"]);
    }

    #[test]
    fn independent_copies_require_each_owner_and_never_fall_back() {
        let tmp = tempfile::tempdir().unwrap();
        let report = project(tmp.path()).replace("Tx copies []", r#"Tx copies ["Witness","Statements"]"#);
        let seal = seal(tmp.path(), &MODULES);
        let (ran, result) = run(&report, &seal, 1, |_| ());
        result.unwrap();
        assert_eq!(ran, ["--fresh Main", "Witness", "Statements"]);

        let missing = report.replace("Tx copies [", r#"Tx copies ["Left","#);
        let merged = report.replace("Tx replay [", "Tx replay as one: another inductive [");
        for bad in [&missing, &merged] {
            let (ran, result) = run(bad, &seal, 1, |_| ());
            assert!(result.is_err() && ran.is_empty(), "{bad}");
        }
        fs::create_dir(tmp.path().join("Witness")).unwrap();
        let (ran, result) = run(&report, &seal, 1, |_| ());
        assert!(result.is_err() && ran.is_empty());
    }

    #[test]
    fn a_report_without_the_modules_is_an_error() {
        let tmp = tempfile::tempdir().unwrap();
        let whole = project(tmp.path());
        let imports = whole.split_once("Tx replay ").unwrap().0;
        for replay in ["", "Tx replay []\n", "Tx replay [[\"Witness\",\"/w.olean\"]]\n"] {
            let report = &format!("{imports}\n{replay}");
            let (ran, result) = run(report, &seal(tmp.path(), &MODULES), 2, |_| ());

            assert!(result.is_err() && ran.is_empty(), "{report}");
        }
    }

    #[test]
    fn a_failed_fresh_replay_starts_no_named_checks() {
        let tmp = tempfile::tempdir().unwrap();
        let report = project(tmp.path());
        let result = each(&report, &seal(tmp.path(), &MODULES), 2, |args| {
            assert_eq!(args, ["--fresh", "Main"]);
            Err("main failed".into())
        });
        assert_eq!(result.unwrap_err().to_string(), "main failed");
    }

    #[test]
    fn one_job_stops_at_the_first_refusal() {
        let tmp = tempfile::tempdir().unwrap();
        let report = project(tmp.path());
        let ran = Mutex::new(vec![]);
        let result = each(&report, &seal(tmp.path(), &MODULES), 1, |args| {
            ran.lock().unwrap().push(args.join(" "));
            if args == ["Witness"] { Err("no".into()) } else { Ok(()) }
        });

        assert_eq!(result.unwrap_err().to_string(), "no");
        assert_eq!(ran.into_inner().unwrap(), ["--fresh Main", "Witness"]);
    }

    #[test]
    fn concurrent_checks_join_and_report_the_first_error_in_import_order() {
        let tmp = tempfile::tempdir().unwrap();
        let report = project(tmp.path());
        let seal = seal(tmp.path(), &MODULES);
        for both in [false, true] {
            let (send, recv) = std::sync::mpsc::channel();
            let recv = Mutex::new(recv);
            let ran = Mutex::new(vec![]);
            let result = each(&report, &seal, 2, |args| {
                if args == ["Witness"] {
                    recv.lock().unwrap().recv_timeout(std::time::Duration::from_secs(5)).unwrap();
                }
                ran.lock().unwrap().push(args.join(" "));
                match args {
                    ["Statements"] => {
                        send.send(()).unwrap();
                        Err("rejected".into())
                    }
                    ["Witness"] if both => Err(Unfinished("interrupted".into()).into()),
                    _ => Ok(()),
                }
            });

            let error = result.unwrap_err();
            assert_eq!(ran.into_inner().unwrap(), ["--fresh Main", "Statements", "Witness"]);
            assert_eq!(error.is::<Unfinished>(), both);
            assert_eq!(error.to_string(), if both { "interrupted" } else { "rejected" });
        }
    }
}
