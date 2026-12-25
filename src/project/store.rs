//! One built library for all projects that name the same sources with
//! `tarn_git`, instead of a clone and a build of 400 to 900 MB in each. An
//! entry is named by the digest of its sources, is built once under a lock
//! and is then read-only. A seal lists the hash of every built file, and each
//! command holds the entry to its name and to its seal before use.
//!
//! That finds damage and edits. It does not stop a process of the same user
//! that rewrites a product and its seal together: as with a library built in
//! the project, the compiled library is trusted, and its sources are pinned
//! by `tarn audit`. An entry is never repaired or removed here.
use super::*;
use sha2::{Digest, Sha256};
use std::fmt::Write;

/// The store's directory, or `0` for a library in each project.
const VARIABLE: &str = "TARN_STORE";
/// In a project's `.tarn`: the entry its pin was resolved to.
const NOTE: &str = "library.json";

#[derive(Debug, PartialEq, serde::Serialize, Deserialize)]
struct Pin {
    git: String,
    rev: String,
    digest: String,
}

/// The library of one project, in the store.
#[derive(Debug)]
pub(super) struct Entry {
    root: PathBuf,
    digest: String,
    /// Whether it was whole when the command began.
    sealed: bool,
}

fn root() -> Result<Option<PathBuf>> {
    root_from(|name| env::var_os(name))
}

/// Where `clone` notes the commits that the library's repository has. It is
/// outside the project, and there without a store too.
pub(super) fn notes() -> Result<Option<PathBuf>> {
    let shared = root_from(|name| env::var_os(name).filter(|v| name != VARIABLE || v != "0"))?;
    Ok(shared.map(|root| root.join("official")))
}

fn root_from(var: impl Fn(&str) -> Option<std::ffi::OsString>) -> Result<Option<PathBuf>> {
    for (name, below) in [(VARIABLE, ""), ("XDG_CACHE_HOME", "tarn/lib"), ("HOME", ".cache/tarn/lib")] {
        let Some(path) = var(name).filter(|v| !v.is_empty()).map(PathBuf::from) else { continue };
        if name == VARIABLE && path.as_os_str() == "0" {
            return Ok(None);
        }
        if !path.is_absolute() {
            return Err(format!("{name} must be an absolute path. {VARIABLE}=0 builds the library in each project").into());
        }
        return Ok(Some(if below.is_empty() { path } else { path.join(below) }));
    }
    Ok(None)
}

/// Every file below `dir` but those in `skip`, by relative name.
fn tree(dir: &Path, skip: Option<&str>) -> Result<Vec<PathBuf>> {
    fn visit(dir: &Path, at: &Path, skip: Option<&str>, found: &mut Vec<PathBuf>) -> Result<()> {
        for item in fs::read_dir(dir.join(at))? {
            let item = item?;
            let path = at.join(item.file_name());
            let kind = item.file_type()?;
            if kind.is_dir() {
                if skip.is_none_or(|name| path != Path::new(name)) {
                    visit(dir, &path, skip, found)?;
                }
            } else if kind.is_file() {
                found.push(path);
            } else {
                return Err(format!("{} is neither a file nor a directory", dir.join(path).display()).into());
            }
        }
        Ok(())
    }
    let mut found = vec![];
    visit(dir, Path::new(""), skip, &mut found)?;
    found.sort();
    Ok(found)
}

/// A line of hash and name for each file.
fn listing(dir: &Path, files: Vec<PathBuf>) -> Result<String> {
    let jobs = std::thread::available_parallelism().map_or(1, usize::from).min(8);
    let hash = |path: PathBuf| -> std::result::Result<(PathBuf, String), String> {
        let data = fs::read(dir.join(&path)).map_err(|e| format!("{}: {e}", path.display()))?;
        Ok((path, format!("{:x}", Sha256::digest(data))))
    };
    let mut text = String::new();
    for line in parallel(jobs, files, hash) {
        let (path, hash) = line?;
        writeln!(text, "{hash}  {}", path.to_str().ok_or("a library path must be UTF-8")?)?;
    }
    Ok(text)
}

/// The name of an entry. Compiled files differ from system to system.
fn digest(formal: &Path) -> Result<String> {
    let mut key = cache::Key::default();
    key.add(env::consts::OS);
    key.add(env::consts::ARCH);
    key.add(listing(formal, tree(formal, Some(".lake"))?)?);
    Ok(key.digest())
}

fn products(formal: &Path) -> Result<String> {
    if !formal.join(".lake").is_dir() {
        return Ok(String::new());
    }
    let dir = formal.join(".lake");
    listing(&dir, tree(&dir, None)?)
}

/// The first file two listings disagree on.
fn difference(then: &str, now: &str) -> String {
    let set = |text: &str| text.lines().map(str::to_owned).collect::<std::collections::BTreeSet<_>>();
    set(then)
        .symmetric_difference(&set(now))
        .filter_map(|line| line.split_once("  ").map(|(_, name)| name.to_owned()))
        .min()
        .unwrap_or_default()
}

/// Let the owner write below `dir`, or nobody.
fn writable(dir: &Path, on: bool) -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let set = |path: &Path| -> Result<()> {
        let mode = fs::metadata(path)?.permissions().mode();
        let mode = if on { mode | 0o200 } else { mode & !0o222 };
        Ok(fs::set_permissions(path, fs::Permissions::from_mode(mode))?)
    };
    // A directory must be writable before what is in it can change.
    set(dir)?;
    for item in fs::read_dir(dir)? {
        let item = item?;
        if item.file_type()?.is_dir() {
            writable(&item.path(), on)?;
        } else {
            set(&item.path())?;
        }
    }
    Ok(())
}

fn git(args: &[&std::ffi::OsStr]) -> Result<String> {
    Ok(String::from_utf8(run_command(Command::new("git").args(args))?)?.trim().to_owned())
}

/// A checkout of `rev` in `tmp`, and its commit.
fn checkout(tmp: &Path, url: &str, rev: &str) -> Result<String> {
    let dir = tmp.join(".git");
    let run = |args: &[&str]| {
        let mut all = vec!["--git-dir".as_ref(), dir.as_os_str(), "--work-tree".as_ref(), tmp.as_os_str()];
        all.extend(args.iter().map(std::ffi::OsStr::new));
        git(&all)
    };
    if url.starts_with('-') || rev.starts_with('-') {
        return Err("tarn_git and tarn_rev cannot start with a dash".into());
    }
    run(&["init", "-q"])?;
    // A server may refuse a commit by name, and an abbreviated one always.
    let commit = if run(&["fetch", "-q", "--depth", "1", url, rev]).is_ok() {
        run(&["rev-parse", "--verify", "FETCH_HEAD^{commit}"])?
    } else {
        run(&["fetch", "-q", url, "+refs/heads/*:refs/remotes/origin/*", "+refs/tags/*:refs/tags/*"])?;
        run(&["rev-parse", "--verify", &format!("{rev}^{{commit}}")])
            .map_err(|_| format!("{url} has no revision {rev}. Check tarn_rev in Tarn.toml"))?
    };
    run(&["read-tree", &format!("{commit}:formal")])
        .map_err(|_| format!("{url} at {rev} has no directory formal"))?;
    run(&["checkout-index", "-a", &format!("--prefix={}/formal/", tmp.display())])?;
    Ok(commit)
}

fn index(root: &Path, commit: &str) -> PathBuf {
    root.join("commits").join(commit)
}

/// Whether `digest` is one, and names an entry.
fn held(root: &Path, digest: &str) -> bool {
    digest.len() == 64
        && digest.bytes().all(|c| c.is_ascii_hexdigit())
        && root.join(digest).join("formal").is_dir()
}

/// The digest of the sources at `rev`, which are then in the store.
fn fetch(root: &Path, url: &str, rev: &str) -> Result<String> {
    let whole = rev.len() == 40 && rev.bytes().all(|c| c.is_ascii_hexdigit());
    if whole {
        if let Some(digest) = fs::read_to_string(index(root, rev)).ok().filter(|d| held(root, d)) {
            return Ok(digest);
        }
    }
    fs::create_dir_all(root.join("commits"))?;
    let tmp = tempfile::tempdir_in(root)?;
    eprintln!("Fetching Tarn library {rev} from {url}");
    let commit = checkout(tmp.path(), url, rev)?;
    let formal = tmp.path().join("formal");
    let digest = digest(&formal)?;
    let entry = Entry { root: root.into(), digest: digest.clone(), sealed: false };
    let _lock = entry.lock(true)?;
    if !entry.formal().exists() {
        fs::create_dir_all(entry.directory())?;
        fs::rename(formal, entry.formal())?;
    }
    let file = tempfile::NamedTempFile::new_in(root)?;
    fs::write(file.path(), &digest)?;
    file.persist(index(root, &commit))?;
    Ok(digest)
}

impl Entry {
    /// The library that a project pins, fetched if no project here has it.
    /// The project notes what a tag stood for, as Lake's manifest does.
    pub fn open(url: &str, rev: &str) -> Result<Option<Self>> {
        let Some(root) = root()? else { return Ok(None) };
        Self::open_in(&root, url, rev, Path::new(NOTE)).map(Some).map_err(|e| {
            format!("{e}\nThe library store is {}. Set {VARIABLE}=0 to build the library in the project instead.", root.display()).into()
        })
    }

    fn open_in(root: &Path, url: &str, rev: &str, note: &Path) -> Result<Self> {
        let digest = match noted(note, url, rev) {
            Some(digest) if held(root, &digest) => digest,
            _ => fetch(root, url, rev)?,
        };
        let mut entry = Self { root: root.into(), digest, sealed: false };
        {
            let _lock = entry.lock(false)?;
            entry.sealed = entry.check()?;
        }
        let pin = Pin { git: url.into(), rev: rev.into(), digest: entry.digest.clone() };
        let note = note.to_str().ok_or("project path must be UTF-8")?;
        write_changed(note, &serde_json::to_string_pretty(&pin)?)?;
        Ok(entry)
    }

    /// What the project's note names, without a fetch or a check.
    pub fn noted(tarn: &Path, url: &str, rev: &str) -> Result<Option<Self>> {
        let Some(root) = root()? else { return Ok(None) };
        Ok(noted(&tarn.join(NOTE), url, rev)
            .filter(|digest| held(&root, digest))
            .map(|digest| Self { root, digest, sealed: false }))
    }

    fn directory(&self) -> PathBuf {
        self.root.join(&self.digest)
    }

    pub fn formal(&self) -> PathBuf {
        self.directory().join("formal")
    }

    fn seal(&self) -> PathBuf {
        self.directory().join("seal")
    }

    fn lock(&self, alone: bool) -> Result<fs::File> {
        let path = self.root.join(format!("{}.lock", self.digest));
        let file = fs::File::options().create(true).truncate(false).write(true).open(path)?;
        let free = if alone { file.try_lock() } else { file.try_lock_shared() };
        if let Err(e) = free {
            if let fs::TryLockError::Error(e) = e {
                return Err(e.into());
            }
            eprintln!("Waiting for another process to build the Tarn library");
            if alone { file.lock()? } else { file.lock_shared()? }
        }
        Ok(file)
    }

    /// Fails where the entry is not what it was, and says whether it is built.
    fn check(&self) -> Result<bool> {
        let damaged = |what: String| -> Box<dyn std::error::Error> {
            let dir = self.directory();
            format!("the stored Tarn library was changed: {what}\nRemove it with: chmod -R u+w {0} && rm -r {0}", shell_quote(&dir)).into()
        };
        if digest(&self.formal())? != self.digest {
            return Err(damaged("its sources do not have the digest that names it".into()));
        }
        let Ok(then) = fs::read_to_string(self.seal()) else { return Ok(false) };
        let now = products(&self.formal())?;
        if then != now {
            return Err(damaged(format!("formal/.lake/{}", difference(&then, &now))));
        }
        Ok(true)
    }

    /// Whether a project can use the entry as it is.
    pub fn ready(&self, worker: bool) -> bool {
        self.sealed && (!worker || self.formal().join(".lake/build/bin/tarn-gen-worker").is_file())
    }

    /// Build what is missing, once for all who ask at the same time.
    pub fn build(&self, worker: bool) -> Result<()> {
        self.build_with(worker, |formal| {
            eprintln!("Building Tarn library in {}", formal.display());
            let mut targets = targets(formal)?;
            if worker {
                targets.push("tarn-gen-worker".into());
            }
            run_command(lake_command().current_dir(formal).arg("build").args(targets)).map(drop)
        })
    }

    fn build_with(&self, worker: bool, run: impl Fn(&Path) -> Result<()>) -> Result<()> {
        let _lock = self.lock(true)?;
        let entry = Self { root: self.root.clone(), digest: self.digest.clone(), sealed: self.check()? };
        if entry.ready(worker) {
            return Ok(());
        }
        let formal = self.formal();
        if entry.sealed {
            fs::remove_file(self.seal())?;
        }
        writable(&formal, true)?;
        run(&formal)?;
        if digest(&formal)? != self.digest {
            return Err("the build of the Tarn library changed its sources".into());
        }
        writable(&formal, false)?;
        // Last, so that an interrupted build is never taken for a whole one.
        let file = tempfile::NamedTempFile::new_in(self.directory())?;
        fs::write(file.path(), products(&formal)?)?;
        file.persist(self.seal())?;
        Ok(())
    }
}

/// All modules, since nothing can be built in an entry on demand later. Those
/// of stateful projects, which do not use the store, are built only where
/// another module imports them.
fn targets(formal: &Path) -> Result<Vec<String>> {
    let mut targets = vec!["Tarn".to_owned()];
    for file in lean_sources(&formal.join("Tarn"))? {
        let name = file.strip_prefix(formal)?.with_extension("");
        if !name.starts_with("Tarn/Tx") {
            targets.push(format!("+{}", name.to_str().ok_or("a library path must be UTF-8")?.replace('/', ".")));
        }
    }
    Ok(targets)
}

fn noted(note: &Path, url: &str, rev: &str) -> Option<String> {
    let pin: Pin = serde_json::from_slice(&fs::read(note).ok()?).ok()?;
    (pin.git == url && pin.rev == rev).then_some(pin.digest)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};

    /// A repository with a library of two files, and the commit of its tag v1.
    fn repository(dir: &Path) -> (String, String) {
        let formal = dir.join("formal/Tarn");
        fs::create_dir_all(&formal).unwrap();
        fs::write(dir.join("formal/lean-toolchain"), "toolchain\n").unwrap();
        fs::write(formal.join("Prelude.lean"), "def one := 1\n").unwrap();
        fs::write(dir.join("README"), "no part of the library").unwrap();
        let run = |args: &[&str]| {
            let mut all = vec!["-C", dir.to_str().unwrap(), "-c", "user.name=t", "-c", "user.email=t@t"];
            all.extend(args);
            git(&all.iter().map(std::ffi::OsStr::new).collect::<Vec<_>>()).unwrap()
        };
        run(&["init", "-q"]);
        run(&["add", "."]);
        run(&["commit", "-q", "-m", "one"]);
        run(&["-c", "tag.gpgSign=false", "tag", "v1"]);
        (dir.to_str().unwrap().into(), run(&["rev-parse", "HEAD"]))
    }

    fn compile(count: &AtomicUsize, formal: &Path) -> Result<()> {
        count.fetch_add(1, SeqCst);
        fs::create_dir_all(formal.join(".lake/build"))?;
        fs::write(formal.join(".lake/build/Prelude.olean"), "one")?;
        Ok(())
    }

    /// `f` gets the store, the repository, its commit and two projects.
    fn scene(f: impl Fn(&Path, &str, &str, &Path, &Path)) {
        let tmp = tempfile::tempdir().unwrap();
        let path = |name: &str| {
            let dir = tmp.path().join(name);
            fs::create_dir(&dir).unwrap();
            dir
        };
        let (root, repo, a, b) = (path("store"), path("repo"), path("a"), path("b"));
        let (url, commit) = repository(&repo);
        f(&root, &url, &commit, &a.join(NOTE), &b.join(NOTE));
        writable(&root, true).unwrap();
    }

    #[test]
    fn the_variable_at_fault_is_named() {
        let root = |vars: &[(&str, &str)]| {
            root_from(|name| vars.iter().find(|(n, _)| *n == name).map(|(_, v)| v.into())).map_err(|e| e.to_string())
        };
        let home = ("HOME", "/home/a");
        for (vars, expected) in [
            (vec![home], Some("/home/a/.cache/tarn/lib")),
            (vec![home, ("XDG_CACHE_HOME", "/c")], Some("/c/tarn/lib")),
            (vec![home, ("XDG_CACHE_HOME", "c"), (VARIABLE, "/s")], Some("/s")),
            (vec![home, (VARIABLE, "0")], None),
            (vec![], None),
        ] {
            assert_eq!(root(&vars).unwrap(), expected.map(PathBuf::from));
        }
        assert!(root(&[home, ("XDG_CACHE_HOME", "c")]).unwrap_err().starts_with("XDG_CACHE_HOME must"));
        assert!(root(&[home, (VARIABLE, "s")]).unwrap_err().starts_with("TARN_STORE must"));
    }

    #[test]
    fn a_stored_library_leaves_out_the_stateful_modules() {
        let formal = Path::new(env!("CARGO_MANIFEST_DIR")).join("formal");
        let targets = targets(&formal).unwrap();
        for name in ["Tarn", "+Tarn.Machine", "+Tarn.Gen.GenBundle", "+Tarn.Proof.PrefixMul", "+Tarn.Surface.Library"] {
            assert!(targets.iter().any(|t| t == name), "{name}");
        }
        assert!(targets.iter().all(|t| !t.starts_with("+Tarn.Tx")));
    }

    #[test]
    fn two_projects_share_one_build() {
        scene(|root, url, commit, a, b| {
            // Arrange
            let count = AtomicUsize::new(0);
            let first = Entry::open_in(root, url, "v1", a).unwrap();
            assert!(!first.ready(false));
            let second = Entry::open_in(root, url, &commit[..10], b).unwrap();
            // Act
            std::thread::scope(|s| {
                for entry in [&first, &second] {
                    s.spawn(|| entry.build_with(false, |formal| compile(&count, formal)).unwrap());
                }
            });
            // Assert
            assert_eq!(first.formal(), second.formal());
            assert_eq!(count.load(SeqCst), 1);
            let third = Entry::open_in(root, url, commit, b).unwrap();
            assert!(third.ready(false) && !third.ready(true));
            assert!(!third.formal().join("README").exists());
            assert!(fs::write(third.formal().join("Tarn/Prelude.lean"), "").is_err());
            assert!(fs::write(third.formal().join(".lake/build/new"), "").is_err());
        });
    }

    #[test]
    fn a_known_commit_needs_no_repository() {
        scene(|root, url, commit, a, b| {
            let first = Entry::open_in(root, url, "v1", a).unwrap();
            fs::rename(url, format!("{url}-gone")).unwrap();
            // The note of the project, and the index of the store.
            for (rev, note) in [("v1", a), (commit, b)] {
                assert_eq!(Entry::open_in(root, url, rev, note).unwrap().digest, first.digest);
            }
            assert!(Entry::open_in(root, url, "v2", b).is_err());
        });
    }

    #[test]
    fn a_changed_entry_is_refused() {
        for (file, what) in [
            ("Tarn/Prelude.lean", "its sources"),
            ("Tarn/Added.lean", "its sources"),
            (".lake/build/Prelude.olean", "formal/.lake/build/Prelude.olean"),
            (".lake/build/Added.olean", "formal/.lake/build/Added.olean"),
        ] {
            scene(|root, url, _, a, b| {
                // Arrange
                let count = AtomicUsize::new(0);
                let entry = Entry::open_in(root, url, "v1", a).unwrap();
                entry.build_with(false, |formal| compile(&count, formal)).unwrap();
                writable(&entry.formal(), true).unwrap();
                // Act
                fs::write(entry.formal().join(file), "other").unwrap();
                // Assert
                for note in [a, b] {
                    let error = Entry::open_in(root, url, "v1", note).unwrap_err().to_string();
                    assert!(error.contains(what) && error.contains("Remove it with"), "{error}");
                }
                assert!(entry.build_with(false, |formal| compile(&count, formal)).is_err());
                assert_eq!(count.load(SeqCst), 1);
            });
        }
    }

    #[test]
    #[ignore = "requires Lake and the pinned Lean toolchain"]
    fn a_stored_library_serves_two_packages() {
        // Arrange
        let tmp = tempfile::tempdir().unwrap();
        let repo = tmp.path().join("repo");
        let (root, note) = (tmp.path().join("store"), tmp.path().join("note"));
        fs::create_dir_all(repo.join("formal/Tarn")).unwrap();
        fs::write(repo.join("formal/lakefile.toml"), "name = \"tarn\"\n[[lean_lib]]\nname = \"Tarn\"\n").unwrap();
        fs::write(repo.join("formal/lake-manifest.json"), "{\"version\": \"1.1.0\", \"packagesDir\": \".lake/packages\", \"packages\": [], \"name\": \"tarn\"}").unwrap();
        fs::write(repo.join("formal/Tarn.lean"), "import Tarn.Prelude\n").unwrap();
        // Not a root: only the store asks for every module.
        fs::write(repo.join("formal/Tarn/Aside.lean"), "import Tarn.Prelude\n").unwrap();
        let (url, _) = repository(&repo);
        fs::write(repo.join("formal/lean-toolchain"), doctor::PIN).unwrap();
        git(&["-C", &url, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qam", "pin"].map(std::ffi::OsStr::new)).unwrap();
        let entry = Entry::open_in(&root, &url, "HEAD", &note).unwrap();
        entry.build(false).unwrap();
        // Act
        for name in ["a", "b"] {
            let dir = tmp.path().join(name);
            fs::create_dir(&dir).unwrap();
            fs::write(dir.join("lean-toolchain"), doctor::PIN).unwrap();
            fs::write(dir.join("Main.lean"), "import Tarn\nimport Tarn.Aside\nexample : one = 1 := rfl\n").unwrap();
            fs::write(dir.join("lakefile.toml"), format!(
                "name = \"main\"\ndefaultTargets = [\"Main\"]\n[[require]]\nname = \"tarn\"\npath = \"{}\"\n[[lean_lib]]\nname = \"Main\"\n",
                entry.formal().display()
            )).unwrap();
            for args in [["update", "tarn"], ["build", "Main"]] {
                run_command(Command::new("lake").current_dir(&dir).args(args)).unwrap();
            }
        }
        // Assert
        assert!(Entry::open_in(&root, &url, "HEAD", &note).unwrap().ready(false));
        writable(&root, true).unwrap();
    }

    #[test]
    fn an_interrupted_build_is_taken_up_again() {
        scene(|root, url, _, a, _| {
            let entry = Entry::open_in(root, url, "v1", a).unwrap();
            let stopped = entry.build_with(false, |formal| {
                compile(&AtomicUsize::new(0), formal)?;
                Err("stopped".into())
            });
            assert!(stopped.is_err());
            assert!(!Entry::open_in(root, url, "v1", a).unwrap().ready(false));
            entry.build_with(false, |formal| compile(&AtomicUsize::new(0), formal)).unwrap();
            assert!(Entry::open_in(root, url, "v1", a).unwrap().ready(false));
        });
    }
}
