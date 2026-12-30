//! What the Lake package of a stateful project may be configured to do.
//! `lakefile.toml` is not Lean, so no scan of the sources reads it, and it can
//! have Lake compile other files, or with other options, than were scanned.
//! It may hold the keys listed here and no others.
//!
//! The same holds for every package that it requires. The Tarn library has to
//! have the lakefile this binary was built with. It alone may come from git,
//! and from its own history: Lake runs the `lakefile.lean` of a clone as soon
//! as it has it, before anything here can refuse it. `clone.rs` looks at a
//! clone that is there already.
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

/// A package on disk, and whether it is required as the Tarn library.
type Place = (PathBuf, bool);

/// Check the project's package and what it requires. Call it before Lake or
/// Lean runs and, since Lake may fetch the library, once more after.
pub(super) fn check(root: &Path) -> Result<()> {
    toolchain(root)?;
    let mut walk = Walk::new(root)?;
    walk.package(root)?;
    let (places, clone) = locked(root)?;
    for place in places {
        walk.required(place)?;
    }
    if clone.is_none() && !walk.gits.is_empty() && root.join(clone::DIR).symlink_metadata().is_ok() {
        return Err(format!("{} is there, and no lake-manifest.json names its commit. Remove the directory, and Lake fetches it again", root.join(clone::DIR).display()).into());
    }
    // Last, since this may ask the network.
    for (url, rev) in walk.gits.into_iter().chain(clone) {
        clone::official(&url, &rev)?;
    }
    Ok(())
}

/// Check the package that Tarn writes for a stateless project: that Lake reads
/// its `lakefile.toml`, and that the library comes from its own history if
/// `source`, the URL and the revision in Tarn.toml, has it come from git.
pub(super) fn generated(root: &Path, source: Option<(&str, &str)>) -> Result<()> {
    toml_only(root)?;
    let (_, clone) = locked(root)?;
    if let Some((url, rev)) = source {
        cloned(root, "tarn", url, rev).map_err(|e| format!("Tarn.toml: {e}"))?;
    }
    for (url, rev) in source.map(|(url, rev)| (url.to_owned(), rev.to_owned())).into_iter().chain(clone) {
        clone::official(&url, &rev)?;
    }
    Ok(())
}

/// Check the package that `audit --ethlib` writes, over the library and the
/// bridge, whose lakefile may set options that no project may.
pub(super) fn bridged(root: &Path, tarn: &Path, bridge: &Path) -> Result<()> {
    toolchain(root)?;
    toml_only(root)?;
    library(tarn)?;
    exactly(bridge, BRIDGE, "the bridge to EthLib")?;
    let bridge = bridge.canonicalize()?;
    let mut walk = Walk::new(root)?;
    for (dir, is_tarn) in locked(root)?.0 {
        if is_tarn || dir.canonicalize()? != bridge {
            walk.required((dir, is_tarn))?;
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

/// The packages on disk that the lock file names, wherever it puts them, and
/// the URL and the commit of the library if that is a clone.
fn locked(root: &Path) -> Result<(Vec<Place>, Option<(String, String)>)> {
    let overrides = root.join(".lake/package-overrides.json");
    if overrides.symlink_metadata().is_ok() {
        return Err(format!("{}: package overrides are not allowed", overrides.display()).into());
    }
    let path = root.join("lake-manifest.json");
    if !path.exists() {
        return Ok((vec![], None));
    }
    let bad = |what: &str| format!("{}: {what}", path.display());
    let manifest: serde_json::Value = serde_json::from_str(&fs::read_to_string(&path)?).map_err(|e| bad(&e.to_string()))?;
    let packages = Path::new(".lake/packages");
    if manifest.get("packagesDir").is_some_and(|dir| !dir.is_null() && dir.as_str().map(Path::new) != Some(packages)) {
        return Err(bad("packagesDir is not .lake/packages").into());
    }
    let (mut dirs, mut clone) = (vec![], None);
    for entry in manifest.get("packages").and_then(|p| p.as_array()).into_iter().flatten() {
        let text = |key: &str| entry.get(key).and_then(|v| v.as_str());
        let name = text("name").ok_or_else(|| bad("a package has no name"))?;
        // Lake would run any other file, whatever it is called.
        if entry.get("configFile").is_some_and(|f| !matches!(f.as_str(), Some("lakefile.toml" | "lakefile"))) {
            return Err(bad(&format!("the configFile of {name} is not lakefile.toml")).into());
        }
        let dir = match text("type") {
            Some("path") => root.join(text("dir").ok_or_else(|| bad(&format!("{name} has no dir")))?),
            Some("git") => {
                let (url, rev) = (text("url").unwrap_or_default(), text("rev").unwrap_or_default());
                cloned(root, name, url, rev).map_err(|e| bad(&e))?;
                if text("subDir") != Some("formal") {
                    return Err(bad("the subDir of tarn is not formal").into());
                }
                clone = Some((url.to_owned(), rev.to_owned()));
                root.join(clone::DIR).join("formal")
            }
            _ => return Err(bad(&format!("{name} is neither a path nor a git package")).into()),
        };
        // One that is not there yet Lake will fetch.
        if dir.exists() {
            dirs.push((dir, name == "tarn"));
        }
    }
    if let Some((url, rev)) = &clone {
        toml_only(&root.join(clone::DIR).join("formal"))?;
        clone::check(root, url, rev)?;
    }
    Ok((dirs, clone))
}

/// Lake may clone the library, from where its releases are, and nothing else.
/// `top` is where Lake runs: it takes a path of that name there for the URL.
///
/// That the check of `top` is enough rests on `materializeGitRepo` in
/// `Lake/Load/Materialize.lean` of Lean 4.36, which makes a repository with
/// `git init` and `git fetch`. `git clone` would look for a path of that name
/// in other ways. Read it again when the toolchain changes.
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
    clone::named(rev)
}

/// The packages that one requires, directly or not.
struct Walk {
    /// Where Lake runs.
    top: PathBuf,
    seen: BTreeSet<PathBuf>,
    /// The URL and the revision of each requirement from git.
    gits: BTreeSet<(String, String)>,
}

impl Walk {
    fn new(root: &Path) -> Result<Self> {
        Ok(Self { top: root.canonicalize()?, seen: BTreeSet::new(), gits: BTreeSet::new() })
    }

    fn required(&mut self, (dir, is_tarn): Place) -> Result<()> {
        if is_tarn {
            library(&dir)?;
            return toolchain(&dir);
        }
        if dir.join("lean-toolchain").symlink_metadata().is_ok() {
            toolchain(&dir)?;
        }
        self.package(&dir)
    }

    fn package(&mut self, root: &Path) -> Result<()> {
        let root = root.canonicalize().map_err(|e| format!("cannot find the package {}: {e}", root.display()))?;
        if !self.seen.insert(root.clone()) {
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
                let rev = text("rev").unwrap_or_default();
                cloned(&self.top, name, url, rev).map_err(bad)?;
                if text("subDir") != Some("formal") {
                    return Err(bad("the subDir of tarn is not formal".into()).into());
                }
                self.gits.insert((url.to_owned(), rev.to_owned()));
            }
            if let Some(dir) = text("path").map(|p| root.join(p)).filter(|p| p.exists()) {
                self.required((dir, name == "tarn"))?;
            }
        }
        Ok(())
    }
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

    const FORBIDDEN: [&str; 3] = ["tarn.closedFrames", "tarn.unroll", "tarn.kernelHeartbeats"];

    // TOML parses a dotted key as nested tables and a quoted key as one name.
    fn manifest_option(value: &toml::Value) -> Option<&'static str> {
        match value {
            toml::Value::Table(table) => FORBIDDEN.into_iter().find(|name| {
                let (section, key) = name.split_once('.').unwrap();
                table.contains_key(*name) || table.get(section).and_then(|t| t.get(key)).is_some()
            }).or_else(|| table.values().find_map(manifest_option)),
            toml::Value::Array(items) => items.iter().find_map(manifest_option),
            _ => None,
        }
    }

    fn benchmark_option(file: &Path) -> Option<&'static str> {
        let read = || fs::read_to_string(file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
        match file.file_name()?.to_str()? {
            "Tarn.toml" | "Tarn.toml.in" => manifest_option(&read().parse().unwrap()),
            name if name.ends_with(".lean") => {
                let tokens = liveness::tokens(&read());
                FORBIDDEN.into_iter().find(|option| {
                    tokens.windows(2).any(|pair| pair[0] == "set_option" && pair[1] == *option)
                })
            }
            _ => None,
        }
    }

    #[test]
    fn benchmark_manifests_check_keys_including_templates_and_ignore_values() {
        let tmp = tempfile::tempdir().unwrap();
        for file in ["Tarn.toml", "Tarn.toml.in"] {
            let path = tmp.path().join(file);
            for (text, expected) in [
                ("tarn.unroll = 8", Some("tarn.unroll")),
                ("[tarn]\nclosedFrames = true", Some("tarn.closedFrames")),
                ("[[profile]]\n\"tarn.kernelHeartbeats\" = 100", Some("tarn.kernelHeartbeats")),
                ("name = \"tarn.unroll\"\nopt = \"size\"\n[weights]\nunroll = 1", None),
            ] {
                fs::write(&path, text).unwrap();
                assert_eq!(benchmark_option(&path), expected, "{file}: {text}");
            }
        }
    }

    /// Benchmarks use the compiler defaults. None needs extra kernel heartbeats.
    #[test]
    fn benchmarks_keep_the_default_frame_unroll_and_heartbeat_options() {
        let files = Command::new("git").args(["ls-files", "-z", "benchmarks/"]).output().unwrap();
        assert!(files.status.success() && !files.stdout.is_empty());
        for file in String::from_utf8(files.stdout).unwrap().split_terminator('\0') {
            // Links point at another tracked source or at the generated XMSS statements.
            if Path::new(file).is_symlink() {
                continue;
            }
            if let Some(name) = benchmark_option(Path::new(file)) {
                panic!("{file} overrides {name}");
            }
        }
    }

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
