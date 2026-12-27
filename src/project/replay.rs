//! The replay of every proof below the Statements of a stateful project. One
//! `leanchecker --fresh Statements` holds what it imports twice, as it was
//! loaded and as the kernel makes it, with all that the kernel keeps of the
//! largest proofs on top. Here Main goes that way, with everything it imports.
//! Each module after it is replayed in a process of its own over what was
//! replayed before, in the order of the imports.
//!
//! That says as much as one replay does if a later process finds what an
//! earlier one checked. The probe rules out what a replay does not compare
//! (`Apart.lean`), `alone` what it could read in place of a module, and the
//! objects have to be the same before the first process and after the last.
//! Where one of these does not hold, one replay goes over all.
use super::*;
use sha2::{Digest, Sha256};

/// What `leanchecker` would replay other than the object that an import loads:
/// it takes a part beside the object whether that says it has one or not, and
/// every module whose name begins with this one.
fn alone(object: &Path) -> bool {
    !object.with_extension("").is_dir() && ["olean.server", "olean.private"].iter().all(|part| !object.with_extension(part).exists())
}

/// The modules after Main, or why there is one replay for all.
fn rest(report: &str) -> Result<std::result::Result<Vec<String>, String>> {
    let said = report.lines().find_map(|line| line.strip_prefix("Tx replay ")).ok_or("the probe did not say what to replay")?;
    if let Some(why) = said.strip_prefix("as one: ") {
        return Ok(Err(why.into()));
    }
    let modules: Vec<(String, PathBuf)> = serde_json::from_str(said)?;
    if modules.last().is_none_or(|(name, _)| name != "Statements") {
        return Err("the probe did not name Statements last".into());
    }
    if let Some((name, _)) = modules.iter().find(|(_, object)| !alone(object)) {
        return Ok(Err(format!("{name} has more than one object")));
    }
    Ok(Ok(modules.into_iter().map(|(name, _)| name).collect()))
}

/// The objects of all modules that are not the toolchain's, and their hash.
fn sealed(report: &str) -> Result<Vec<(PathBuf, String)>> {
    let line = report.lines().find_map(|line| line.strip_prefix("Tx imports Statements ")).ok_or("missing Statements import closure")?;
    let modules: Vec<(String, PathBuf)> = serde_json::from_str(line)?;
    let parts = modules.iter().flat_map(|(_, object)| ["olean", "olean.server", "olean.private"].map(|part| object.with_extension(part)));
    parts.filter(|path| path.exists()).map(|path| {
        let mut hash = Sha256::new();
        std::io::copy(&mut fs::File::open(&path)?, &mut hash)?;
        Ok((path, format!("{:x}", hash.finalize())))
    }).collect()
}

/// Run `check` for `leanchecker`'s arguments of each process in turn.
fn each(report: &str, mut check: impl FnMut(&[&str]) -> Result<()>) -> Result<()> {
    let modules = match rest(report)? {
        Ok(modules) => modules,
        Err(why) => {
            eprintln!("In one process, since {why}.");
            return check(&["--fresh", "Statements"]);
        }
    };
    let before = sealed(report)?;
    check(&["--fresh", "Main"])?;
    for module in &modules {
        check(&[module])?;
    }
    if sealed(report)? != before {
        return Err("a compiled module changed while the proofs were replayed. Run the audit again with nothing else building here".into());
    }
    Ok(())
}

/// Replay what the probe of Statements reported.
pub(super) fn every(report: &str) -> Result<()> {
    each(report, |args| lake(&[&["env", "leanchecker"], args].concat()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A project of Main, Witness and Statements, and what the probe says of it.
    fn project(dir: &Path) -> String {
        let object = |name: &str| dir.join(format!("{name}.olean"));
        let said = |names: &[&str]| serde_json::to_string(&names.iter().map(|n| (n, object(n))).collect::<Vec<_>>()).unwrap();
        for name in ["Main", "Witness", "Statements"] { fs::write(object(name), name).unwrap(); }
        format!("Tx imports Statements {}\nTx replay {}\n", said(&["Main", "Witness", "Statements"]), said(&["Witness", "Statements"]))
    }

    fn run(report: &str, mut then: impl FnMut(&str)) -> (Vec<String>, Result<()>) {
        let mut ran = vec![];
        let result = each(report, |args| {
            ran.push(args.join(" "));
            then(args[args.len() - 1]);
            Ok(())
        });
        (ran, result)
    }

    #[test]
    fn main_goes_first_and_each_module_after_it_by_itself() {
        let tmp = tempfile::tempdir().unwrap();
        let report = project(tmp.path());

        let (ran, result) = run(&report, |_| ());

        result.unwrap();
        assert_eq!(ran, ["--fresh Main", "Witness", "Statements"]);
    }

    #[test]
    fn an_object_that_changes_in_between_is_refused() {
        let tmp = tempfile::tempdir().unwrap();
        let report = project(tmp.path());

        // Main was replayed, and Statements finds another.
        let (_, result) = run(&report, |module| if module == "Witness" { fs::write(tmp.path().join("Main.olean"), "other").unwrap() });

        assert!(result.unwrap_err().to_string().contains("changed while"));
    }

    #[test]
    fn what_leanchecker_would_read_instead_has_one_replay_for_all() {
        for beside in ["Witness.olean.private", "Witness.olean.server", "Witness/Other.olean"] {
            let tmp = tempfile::tempdir().unwrap();
            let report = project(tmp.path());
            let path = tmp.path().join(beside);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, "").unwrap();

            let (ran, result) = run(&report, |_| ());

            result.unwrap();
            assert_eq!(ran, ["--fresh Statements"], "{beside}");
        }
        let (ran, _) = run("Tx replay as one: the kernel makes another T than Main has\n", |_| ());
        assert_eq!(ran, ["--fresh Statements"]);
    }

    #[test]
    fn a_report_without_the_modules_is_an_error() {
        for report in ["", "Tx replay []\n", "Tx replay [[\"Witness\",\"/w.olean\"]]\n"] {
            let (ran, result) = run(report, |_| ());

            assert!(result.is_err() && ran.is_empty(), "{report}");
        }
    }

    #[test]
    fn a_refused_module_ends_the_replay() {
        let tmp = tempfile::tempdir().unwrap();
        let mut ran = 0;

        let result = each(&project(tmp.path()), |args| { ran += 1; if args == ["Witness"] { Err("no".into()) } else { Ok(()) } });

        assert!(result.is_err());
        assert_eq!(ran, 2);
    }
}
