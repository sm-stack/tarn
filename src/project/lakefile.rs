//! What the Lake package of a stateful project may be configured to do.
//! `lakefile.toml` is not Lean, so no scan of the sources reads it, and it can
//! have Lake compile other files, or with other options, than were scanned.
//! It may hold the keys listed here and no others.
//!
//! The same holds for every package that it requires. The Tarn library has to
//! have the lakefile this binary was built with. It alone may come from git,
//! and from its own repository: Lake runs the `lakefile.lean` of a clone as
//! soon as it has it, before anything here can refuse it.
//!
//! `lean-toolchain` names the Lean that elan runs, and fetches if it is not
//! there. It has to be the pinned one, before the first call of Lake or Lean.
//! That of a required package too, where it has one: an update by Lake writes
//! the newest of them into the project's. `lake_command` tells it not to.
use super::*;
use std::collections::BTreeSet;

const PACKAGE: &[&str] = &["name", "defaultTargets", "require", "lean_lib"];
const REQUIRE: &[&str] = &["name", "path", "git", "rev", "subDir"];
const LEAN_LIB: &[&str] = &["name", "roots", "srcDir"];
const TARN: &str = include_str!("../../formal/lakefile.toml");
const BRIDGE: &str = include_str!("../../bridges/ethlib/lakefile.toml");
/// Variables that would add to what the package says.
pub(super) const ENVIRONMENT: &[&str] = &["LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PKG_URL_MAP"];

/// Which package of git Lake may clone.
#[derive(Clone, Copy, PartialEq)]
enum Clones {
    /// The library, from its own repository.
    Library,
    /// What a stateless Tarn.toml names in `tarn_git`.
    Named,
}

/// A package on disk, and whether it is required as the Tarn library.
type Place = (PathBuf, bool);

/// Check the project's package and what it requires. Call it before Lake or
/// Lean runs and, since Lake may fetch the library, once more after.
pub(super) fn check(root: &Path) -> Result<()> {
    toolchain(root)?;
    let mut seen = BTreeSet::new();
    let top = root.canonicalize()?;
    package(root, &top, &mut seen)?;
    for place in locked(root, Clones::Library)? {
        required(place, &top, &mut seen)?;
    }
    Ok(())
}

/// Check the package that Tarn writes for a stateless project: that Lake reads
/// its `lakefile.toml`.
pub(super) fn generated(root: &Path) -> Result<()> {
    toml_only(root)?;
    locked(root, Clones::Named).map(drop)
}

/// Check the package that `audit --ethlib` writes, over the library and the
/// bridge, whose lakefile may set options that no project may.
pub(super) fn bridged(root: &Path, tarn: &Path, bridge: &Path) -> Result<()> {
    toolchain(root)?;
    toml_only(root)?;
    library(tarn)?;
    exactly(bridge, BRIDGE, "the bridge to EthLib")?;
    let (top, bridge) = (root.canonicalize()?, bridge.canonicalize()?);
    let mut seen = BTreeSet::new();
    for (dir, is_tarn) in locked(root, Clones::Library)? {
        if is_tarn || dir.canonicalize()? != bridge {
            required((dir, is_tarn), &top, &mut seen)?;
        }
    }
    Ok(())
}

/// The library's own package.
pub(super) fn library(formal: &Path) -> Result<()> {
    exactly(formal, TARN, "the Tarn library")
}

/// Refuse every Lean but the one that the library is checked with. Another
/// could be any program: elan takes the name of a repository.
pub(super) fn toolchain(root: &Path) -> Result<()> {
    let path = root.canonicalize().map_err(|e| format!("cannot find {}: {e}", root.display()))?.join("lean-toolchain");
    let named = fs::read_to_string(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let (named, pin) = (named.trim(), doctor::PIN.trim());
    if named != pin {
        return Err(format!("{} is {named}, and this tarn works with {pin} alone", path.display()).into());
    }
    Ok(())
}

/// A package whose lakefile this binary knows byte for byte.
fn exactly(root: &Path, text: &str, what: &str) -> Result<()> {
    toml_only(root)?;
    let path = root.join("lakefile.toml");
    if fs::read_to_string(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))? != text {
        return Err(format!("{}: the lakefile of {what} is not the one this tarn was built with", path.display()).into());
    }
    Ok(())
}

/// Lake reads `lakefile.lean` and ignores the `lakefile.toml` beside it.
pub(super) fn toml_only(root: &Path) -> Result<()> {
    let path = root.join("lakefile.lean");
    if path.symlink_metadata().is_ok() {
        return Err(format!("{}: Lake would run it and not read lakefile.toml. Only lakefile.toml is allowed", path.display()).into());
    }
    Ok(())
}

/// The packages on disk that the lock file names, wherever it puts them.
fn locked(root: &Path, clones: Clones) -> Result<Vec<Place>> {
    let overrides = root.join(".lake/package-overrides.json");
    if overrides.symlink_metadata().is_ok() {
        return Err(format!("{}: package overrides are not allowed", overrides.display()).into());
    }
    let path = root.join("lake-manifest.json");
    if !path.exists() {
        return Ok(vec![]);
    }
    let bad = |what: &str| format!("{}: {what}", path.display());
    let manifest: serde_json::Value = serde_json::from_str(&fs::read_to_string(&path)?).map_err(|e| bad(&e.to_string()))?;
    let packages = Path::new(".lake/packages");
    if manifest.get("packagesDir").is_some_and(|dir| !dir.is_null() && dir.as_str().map(Path::new) != Some(packages)) {
        return Err(bad("packagesDir is not .lake/packages").into());
    }
    let mut dirs = vec![];
    for entry in manifest.get("packages").and_then(|p| p.as_array()).into_iter().flatten() {
        let text = |key: &str| entry.get(key).and_then(|v| v.as_str());
        let name = text("name").ok_or_else(|| bad("a package has no name"))?;
        // Lake would run any other file, whatever it is called.
        if entry.get("configFile").is_some_and(|f| !matches!(f.as_str(), Some("lakefile.toml" | "lakefile"))) {
            return Err(bad(&format!("the configFile of {name} is not lakefile.toml")).into());
        }
        let dir = match text("type") {
            Some("path") => root.join(text("dir").ok_or_else(|| bad(&format!("{name} has no dir")))?),
            Some("git") if clones == Clones::Library => {
                cloned(root, name, text("url").unwrap_or_default(), text("rev").unwrap_or_default()).map_err(|e| bad(&e))?;
                root.join(packages).join(name).join(text("subDir").unwrap_or("."))
            }
            Some("git") => root.join(packages).join(name).join(text("subDir").unwrap_or(".")),
            _ => return Err(bad(&format!("{name} is neither a path nor a git package")).into()),
        };
        // One that is not there yet Lake will fetch.
        if dir.exists() {
            dirs.push((dir, name == "tarn"));
        }
    }
    Ok(dirs)
}

/// Lake may clone the library, from where its releases are, and nothing else.
/// `top` is where Lake runs: it takes a path of that name there for the URL.
fn cloned(top: &Path, name: &str, url: &str, rev: &str) -> std::result::Result<(), String> {
    if name != "tarn" {
        return Err(format!("{name:?} comes from git, which only tarn may. Lake would run its lakefile.lean. Name a path"));
    }
    let own = url.strip_suffix(".git").unwrap_or(url) == REPOSITORY || release().is_some_and(|(git, _)| git == url);
    if !own {
        return Err(format!("tarn comes from {url:?}, not from {REPOSITORY}. Name a path for another copy"));
    }
    if top.join(url).symlink_metadata().is_ok() {
        return Err(format!("{} exists, and Lake would clone it in place of {url}", top.join(url).display()));
    }
    // git reads an option there.
    if rev.starts_with('-') {
        return Err(format!("rev {rev:?} starts with a dash"));
    }
    Ok(())
}

fn required((dir, is_tarn): Place, top: &Path, seen: &mut BTreeSet<PathBuf>) -> Result<()> {
    if is_tarn {
        library(&dir)?;
        return toolchain(&dir);
    }
    if dir.join("lean-toolchain").symlink_metadata().is_ok() {
        toolchain(&dir)?;
    }
    package(&dir, top, seen)
}

fn package(root: &Path, top: &Path, seen: &mut BTreeSet<PathBuf>) -> Result<()> {
    let root = root.canonicalize().map_err(|e| format!("cannot find the package {}: {e}", root.display()))?;
    if !seen.insert(root.clone()) {
        return Ok(());
    }
    toml_only(&root)?;
    let path = root.join("lakefile.toml");
    let text = fs::read_to_string(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let bad = |what: String| format!("{}: {what}", path.display());
    let table: toml::Table = text.parse().map_err(|e| bad(format!("{e}")))?;
    if table.get("name").and_then(|n| n.as_str()) == Some("tarn") {
        return Err(bad("only the [[require]] of tarn may lead to a package of that name".into()).into());
    }
    allow(&table, PACKAGE, "").map_err(bad)?;
    for lib in entries(&table, "lean_lib").map_err(bad)? {
        allow(lib, LEAN_LIB, " of [[lean_lib]]").map_err(bad)?;
        let named = lib.get("name").into_iter().chain(lib.get("roots").and_then(|r| r.as_array()).into_iter().flatten());
        for name in named {
            // «..» is a component of a name, and Lake makes a path of it.
            let name = name.as_str().unwrap_or_default();
            if !name.split('.').all(valid_name) {
                return Err(bad(format!("{name:?} is not a plain module name")).into());
            }
        }
        if let Some(dir) = lib.get("srcDir") {
            let dir = dir.as_str().unwrap_or_default();
            let found = root.join(dir).canonicalize().map_err(|e| bad(format!("srcDir {dir:?}: {e}")))?;
            // The scan skips .lake, which has what Lake builds and fetches.
            if !found.starts_with(&root) || found.starts_with(root.join(".lake")) {
                return Err(bad(format!("srcDir {dir:?} is {}, outside the sources of the package", found.display())).into());
            }
        }
    }
    let mut names = BTreeSet::new();
    for require in entries(&table, "require").map_err(bad)? {
        allow(require, REQUIRE, " of [[require]]").map_err(bad)?;
        let name = require.get("name").and_then(|n| n.as_str()).unwrap_or_default();
        if !names.insert(name) {
            return Err(bad(format!("two [[require]] of {name:?}")).into());
        }
        let text = |key: &str| require.get(key).and_then(|v| v.as_str());
        // Lake takes the path where both are there.
        if let Some(url) = text("git") {
            cloned(top, name, url, text("rev").unwrap_or_default()).map_err(bad)?;
        }
        if let Some(dir) = text("path").map(|p| root.join(p)).filter(|p| p.exists()) {
            required((dir, name == "tarn"), top, seen)?;
        }
    }
    Ok(())
}

fn entries<'a>(table: &'a toml::Table, key: &str) -> std::result::Result<Vec<&'a toml::Table>, String> {
    let Some(value) = table.get(key) else { return Ok(vec![]) };
    value.as_array().and_then(|a| a.iter().map(|v| v.as_table()).collect()).ok_or_else(|| format!("{key} is not a list of tables"))
}

/// Every key is a known one, and its value a string or a list. An inline
/// table could hold keys of its own.
fn allow(table: &toml::Table, keys: &[&str], place: &str) -> std::result::Result<(), String> {
    for (key, value) in table {
        if !keys.contains(&key.as_str()) {
            return Err(format!("key {key:?}{place} is not allowed. A stateful project may set {}", keys.join(", ")));
        }
        let strings = |v: &toml::Value| v.as_array().is_some_and(|a| a.iter().all(|v| v.is_str()));
        let sound = match key.as_str() {
            "require" | "lean_lib" => true,
            "defaultTargets" | "roots" => strings(value),
            _ => value.is_str(),
        };
        if !sound {
            return Err(format!("key {key:?}{place} has a value of the wrong type"));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// No rule here costs a project of this repository anything.
    #[test]
    fn the_projects_of_this_repository_keep_to_the_listed_keys() {
        let files = Command::new("git").args(["ls-files", "*Tarn.toml"]).output().unwrap();
        let mut count = 0;
        for file in String::from_utf8(files.stdout).unwrap().lines() {
            let formal = Path::new(file).with_file_name("formal");
            if fs::read_to_string(file).unwrap().contains("kind") && formal.is_dir() {
                check(&formal).unwrap_or_else(|e| panic!("{file}: {e}"));
                count += 1;
            }
        }
        assert!(count > 30, "{count}");
    }

    /// The package over the bridge, before Lake runs and after it has written
    /// the lock file.
    #[test]
    fn the_package_over_the_bridge_is_checked_with_what_it_requires() {
        let tmp = tempfile::tempdir().unwrap();
        let [root, tarn, bridge, project] = ["out", "tarn", "bridge", "project"].map(|name| tmp.path().join(name));
        for (dir, text) in [(&root, ""), (&tarn, TARN), (&bridge, BRIDGE), (&project, "name = \"p\"\n")] {
            fs::create_dir(dir).unwrap();
            fs::write(dir.join("lakefile.toml"), text).unwrap();
        }
        for dir in [&root, &tarn] {
            fs::write(dir.join("lean-toolchain"), doctor::PIN).unwrap();
        }
        let entry = |name: &str, more: &str| format!("{{\"name\":\"{name}\",\"type\":\"path\",\"dir\":\"../{name}\"{more}}}");
        let lock = |entries: &[String]| fs::write(root.join("lake-manifest.json"), format!("{{\"packages\":[{}]}}", entries.join(","))).unwrap();
        let checked = || bridged(&root, &tarn, &bridge).map_err(|e| e.to_string());
        let refused = |expected: &str| {
            let error = checked().unwrap_err();
            assert!(error.contains(expected), "{error}");
        };

        checked().unwrap();
        lock(&["tarn", "bridge", "project"].map(|name| entry(name, "")));
        checked().unwrap();
        lock(&[entry("bridge", ",\"configFile\":\"x.lean\"")]);
        refused("the configFile of bridge is not lakefile.toml");
        lock(&["{\"name\":\"x\",\"type\":\"git\",\"url\":\"../x\"}".to_owned()]);
        refused("only tarn may");
        lock(&[entry("project", "")]);
        fs::write(project.join("lakefile.toml"), "name = \"p\"\nmoreLeanArgs = [\"-x\"]\n").unwrap();
        refused("\"moreLeanArgs\" is not allowed");
        fs::write(project.join("lakefile.toml"), "name = \"p\"\n").unwrap();
        for (dir, what) in [(&bridge, "the bridge to EthLib"), (&tarn, "the Tarn library")] {
            let lake = dir.join("lakefile.toml");
            let good = fs::read_to_string(&lake).unwrap();
            fs::write(&lake, format!("{good}\n")).unwrap();
            refused(&format!("the lakefile of {what} is not the one"));
            fs::write(&lake, good).unwrap();
            fs::write(dir.join("lakefile.lean"), "").unwrap();
            refused("Only lakefile.toml is allowed");
            fs::remove_file(dir.join("lakefile.lean")).unwrap();
        }
        fs::write(root.join("lakefile.lean"), "").unwrap();
        refused("Only lakefile.toml is allowed");
    }
}
