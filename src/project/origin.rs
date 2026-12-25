//! Which file Lake compiles for a module. The object file does not say: it
//! stands in its package's build directory wherever a `srcDir` led Lake to
//! the source. A file that was scanned is evidence for a theorem only if it
//! is the one that was compiled.
//!
//! This trusts Lake's answers. It does not look for objects that something
//! other than Lake wrote: `objects.rs` removes them before an audit.
use super::*;

/// The directories of a search path in the package `dir` that exist.
pub(super) fn search_path(dir: &Path, variable: &str) -> Result<Vec<PathBuf>> {
    let paths = run_command(lake_command().current_dir(dir).args(["env", "printenv", variable]))?;
    let mut dirs: Vec<PathBuf> = env::split_paths(String::from_utf8(paths)?.trim())
        .filter_map(|p| p.canonicalize().ok())
        .collect();
    dirs.sort();
    dirs.dedup();
    Ok(dirs)
}

/// The canonical source of each module, for Lake in the package `dir`. `dirs`
/// is LEAN_SRC_PATH there.
///
/// Lake resolves an import among the libraries, whose directories are in
/// `dirs`, and a target among the executables first, which are not there. So
/// one library may have the file, and the target has to be that file.
pub(super) fn sources(dir: &Path, modules: &[&str], dirs: &[PathBuf]) -> Result<Vec<PathBuf>> {
    if modules.is_empty() {
        return Ok(vec![]);
    }
    let mut files = vec![];
    for name in modules {
        let file = format!("{}.lean", name.replace('.', "/"));
        let mut found: Vec<_> = dirs.iter().map(|d| d.join(&file)).filter(|p| p.is_file()).collect();
        if found.len() > 1 {
            let all: Vec<_> = found.iter().map(|p| p.display().to_string()).collect();
            return Err(format!("module {name} has {} sources on Lake's path, and only one is compiled: {}. Remove the srcDir that adds one, or rename a module", all.len(), all.join(", ")).into());
        }
        let path = found.pop().ok_or_else(|| format!("no library on Lake's path has a source of module {name}"))?;
        files.push(path.canonicalize()?);
    }
    let targets = modules.iter().map(|name| format!("+{name}:lean"));
    let out = String::from_utf8(run_command(lake_command().current_dir(dir).arg("query").args(targets))?)?;
    let compiled: Vec<_> = out.lines().collect();
    if compiled.len() != modules.len() {
        return Err(format!("lake query named {} sources for {} modules", compiled.len(), modules.len()).into());
    }
    for ((name, file), path) in modules.iter().zip(&files).zip(compiled) {
        let path = Path::new(path).canonicalize().map_err(|e| format!("cannot read the source of {name}, {path}: {e}"))?;
        agree(name, &path, file)?;
    }
    Ok(files)
}

/// Refuse a module that Lake in the package `dir` does not compile from the
/// canonical path beside it.
pub(super) fn check(dir: &Path, expected: &[(String, PathBuf)]) -> Result<()> {
    let names: Vec<_> = expected.iter().map(|(name, _)| name.as_str()).collect();
    let found = sources(dir, &names, &search_path(dir, "LEAN_SRC_PATH")?)?;
    for ((name, file), path) in expected.iter().zip(&found) {
        agree(name, path, file)?;
    }
    Ok(())
}

/// `check` for modules of the Lake package in the current directory.
pub(super) fn check_own<'a>(modules: impl IntoIterator<Item = &'a str>) -> Result<()> {
    let project = env::current_dir()?.canonicalize()?;
    let own = |name: &str| (name.to_owned(), project.join(format!("{}.lean", name.replace('.', "/"))));
    check(&project, &modules.into_iter().map(own).collect::<Vec<_>>())
}

fn agree(name: &str, compiled: &Path, expected: &Path) -> Result<()> {
    if compiled == expected {
        return Ok(());
    }
    Err(format!("Lake compiles module {name} from {}, not from {}. Remove the srcDir that leads there", compiled.display(), expected.display()).into())
}
