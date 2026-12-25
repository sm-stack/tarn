//! The Tarn library as Lake clones it, below the project that is audited. Who
//! sent the project may have sent the clone, so nothing in it is believed:
//! its commit has to be one of the library's own history, and an audit
//! compares the files with that commit and builds the objects again.
//!
//! Lake runs git inside the clone, and git runs what a configuration or a
//! hook names. Both are looked at first, by a git that reads neither.
//!
//! The files are not compared for a command that is no audit. Lake prints a
//! warning where they were edited.
use super::*;
use std::{collections::BTreeSet, io::Write, process::Stdio, sync::Mutex};

/// Where Lake puts the library, below the package that requires it.
pub(super) const DIR: &str = ".lake/packages/tarn";

/// What builds leave in a clone. `.upstream` is EthLib, which
/// `tarn ethlib fetch` puts there and `ethlib` compares with its own commit.
const BUILT: [&str; 2] = ["formal/.lake", "bridges/ethlib/.lake"];
const UPSTREAM: &str = "bridges/ethlib/.upstream";

/// What Lake, git and `fetch.sh` write to a configuration. Every other key is
/// refused, since many of them name a program.
const CONFIG: &[&str] = &[
    "core.repositoryformatversion", "core.filemode", "core.bare", "core.logallrefupdates", "core.ignorecase",
    "core.precomposeunicode", "core.symlinks", "core.sparsecheckout", "core.sparsecheckoutcone",
    "extensions.partialclone", "extensions.worktreeconfig", "extensions.objectformat", "extensions.refstorage",
    "remote.origin.url", "remote.origin.fetch", "remote.origin.promisor", "remote.origin.partialclonefilter",
];

/// Have every git below this process run no hook. Called before any thread.
pub(super) fn without_hooks() {
    let count = env::var("GIT_CONFIG_COUNT").ok().and_then(|n| n.parse().ok()).unwrap_or(0usize);
    env::set_var(format!("GIT_CONFIG_KEY_{count}"), "core.hooksPath");
    env::set_var(format!("GIT_CONFIG_VALUE_{count}"), "/dev/null");
    env::set_var("GIT_CONFIG_COUNT", (count + 1).to_string());
}

/// git away from the current directory, whose repository may be anyone's.
/// Paths have to be absolute.
fn git() -> Command {
    let mut cmd = Command::new("git");
    cmd.current_dir("/").env("GIT_NO_LAZY_FETCH", "1").env("GIT_NO_REPLACE_OBJECTS", "1");
    for name in ["GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY", "GIT_COMMON_DIR"] {
        cmd.env_remove(name);
    }
    cmd
}

fn text(cmd: &mut Command) -> Result<String> {
    Ok(String::from_utf8(run_command(cmd)?)?.trim().to_owned())
}

fn commit(rev: &str) -> bool {
    rev.len() == 40 && rev.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
}

/// A release tag or a full commit. Any other name may be a ref that others
/// than the authors write, such as `refs/pull/1/head`.
pub(super) fn named(rev: &str) -> std::result::Result<(), String> {
    let tag = rev.strip_prefix('v').is_some_and(|rest| {
        rest.starts_with(|c: char| c.is_ascii_digit()) && rest.bytes().all(|c| c.is_ascii_alphanumeric() || matches!(c, b'.' | b'-' | b'+'))
    });
    if tag || commit(rev) { Ok(()) } else {
        Err(format!("rev {rev:?} of tarn is neither a release tag (v...) nor a full commit in lower case"))
    }
}

/// Refuse a commit that is not in the library's own history: GitHub serves
/// those of every fork under the URL of the repository. This asks the
/// repository once for each commit, and never for that of a release binary.
pub(super) fn official(url: &str, rev: &str) -> Result<()> {
    static KNOWN: Mutex<BTreeSet<String>> = Mutex::new(BTreeSet::new());
    if !commit(rev) || release().is_some_and(|(_, own)| own == rev) || KNOWN.lock().unwrap().contains(rev) {
        return Ok(());
    }
    asked(url, rev, store::notes()?.as_deref())?;
    KNOWN.lock().unwrap().insert(rev.to_owned());
    Ok(())
}

/// `official`, with the directory where the answers are kept.
fn asked(url: &str, rev: &str, notes: Option<&Path>) -> Result<()> {
    let note = notes.map(|dir| dir.join(rev));
    if note.as_ref().is_some_and(|note| note.is_file()) {
        return Ok(());
    }
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path().canonicalize()?;
    run_command(git().args(["init", "-q", "--bare"]).arg(&dir))?;
    // The commits without their files, some hundred KB.
    run_command(git().arg("--git-dir").arg(&dir).args([
        "fetch", "-q", "--no-tags", "--filter=tree:0", url, "+refs/heads/main:refs/heads/main", "+refs/tags/v*:refs/tags/v*",
    ])).map_err(|e| format!("cannot ask {url} whether {rev} is a commit of the library. This takes the network once for each commit\n{e}"))?;
    if !text(git().arg("--git-dir").arg(&dir).args(["rev-list", "--all"]))?.lines().any(|line| line == rev) {
        return Err(format!("{rev} is not in the history of main or of a release of {url}, which also serves the commits of forks. Name a release tag, a commit of main, or a path for another copy").into());
    }
    if let Some(note) = note {
        fs::create_dir_all(note.parent().expect("a file in a directory"))?;
        fs::write(note, url)?;
    }
    Ok(())
}

/// Refuse a repository in which git would run something, or that is not one
/// of its own. `url` is where it has to come from.
pub(super) fn quiet(dir: &Path, url: &str) -> Result<()> {
    let own = dir.join(".git");
    let bad = |what: String| format!("{}: {what}. Remove {}, and it is fetched again", own.display(), dir.display());
    if !own.symlink_metadata().is_ok_and(|m| m.is_dir()) || own.join("commondir").symlink_metadata().is_ok() {
        return Err(bad("this is no repository that was cloned here".into()).into());
    }
    for name in ["config", "config.worktree"] {
        let path = own.join(name);
        match path.symlink_metadata() {
            Err(_) if name == "config.worktree" => continue,
            Ok(m) if m.is_file() => {}
            _ => return Err(bad(format!("{name} is not a file")).into()),
        }
        let listed = run_command(git().args(["config", "--no-includes", "-z", "--list", "--file"]).arg(path.canonicalize()?))?;
        for entry in String::from_utf8(listed)?.split('\0').filter(|entry| !entry.is_empty()) {
            let (key, value) = entry.split_once('\n').unwrap_or((entry, ""));
            if !CONFIG.contains(&key) {
                return Err(bad(format!("{name} sets {key}, which could have git run a program")).into());
            }
            let plain = |url: &str| url.strip_suffix(".git").unwrap_or(url).to_owned();
            if key == "extensions.partialclone" && value != "origin" {
                return Err(bad(format!("{name} has {key} as {value:?}, not as origin")).into());
            }
            if key == "remote.origin.url" && plain(value) != plain(url) {
                return Err(bad(format!("it comes from {value:?}, not from {url}")).into());
            }
        }
    }
    Ok(())
}

/// Check the clone below the package `root` before Lake runs there: that it is
/// at `rev`, so that Lake checks nothing out of it, and that git runs nothing
/// in it. No clone is fine, since Lake then fetches one.
pub(super) fn check(root: &Path, url: &str, rev: &str) -> Result<()> {
    let dir = root.join(DIR);
    if dir.symlink_metadata().is_err() {
        return Ok(());
    }
    within(root, DIR)?;
    quiet(&dir, url)?;
    let head = fs::read_to_string(dir.join(".git/HEAD"))?;
    if head.trim() != rev {
        return Err(format!("{} is at {}, and lake-manifest.json names {rev}. Remove the directory, and Lake fetches it again", dir.display(), head.trim()).into());
    }
    Ok(())
}

/// Refuse a link on the way to `below`: what is there would be another's.
pub(super) fn within(root: &Path, below: &str) -> Result<()> {
    let (path, found) = (root.canonicalize()?.join(below), root.join(below).canonicalize()?);
    if found != path {
        return Err(format!("{} leads to {}. An audit removes compiled files there, so it has to be a directory of the project. Remove the link", path.display(), found.display()).into());
    }
    Ok(())
}

/// Compare the clone below `root` with its commit and remove the objects that
/// came with it. `bridge` is whether those of the bridge to EthLib are read.
pub(super) fn renew(root: &Path, bridge: bool) -> Result<()> {
    let dir = root.join(DIR);
    if dir.symlink_metadata().is_err() {
        return Ok(());
    }
    let head = fs::read_to_string(dir.join(".git/HEAD"))?;
    same(&dir, head.trim())?;
    for built in &BUILT[..1 + usize::from(bridge)] {
        if dir.join(built).symlink_metadata().is_ok() {
            within(root, &format!("{DIR}/{built}"))?;
            fs::remove_dir_all(dir.join(built))?;
        }
    }
    Ok(())
}

/// Refuse a clone with a file more, less or other than its commit `rev`,
/// ignored ones too. The commit's name fixes its tree, and the tree's name
/// every file. So the tree of the files is computed in an empty repository,
/// and of the clone's own only the commit is read.
fn same(dir: &Path, rev: &str) -> Result<()> {
    let dir = dir.canonicalize()?;
    let own = dir.join(".git");
    // Git would take another text for an option or for a name to look up.
    if !commit(rev) {
        return Err(format!("{} is at {rev:?}, which is no commit. Remove the directory, and Lake fetches it again", dir.display()).into());
    }
    let data = run_command(git().arg("--git-dir").arg(&own).args(["cat-file", "commit", rev]))?;
    let empty = Empty::new(&dir)?;
    let here = || empty.git();
    let hash = fed(here().args(["hash-object", "-t", "commit", "--stdin"]), &data)?;
    if String::from_utf8(hash)?.trim() != rev {
        return Err(format!("{}: the commit {rev} does not have the hash that names it. Remove the directory, and Lake fetches it again", dir.display()).into());
    }
    let tree = std::str::from_utf8(&data)?.lines().next().and_then(|line| line.strip_prefix("tree ")).ok_or("a commit without a tree")?.to_owned();
    let mut add = here();
    add.args(["add", "-A", "-f", "--", "."]).args(BUILT.iter().chain([&UPSTREAM]).map(|built| format!(":(exclude,top){built}")));
    run_command(add.current_dir(&dir))?;
    if text(here().arg("write-tree"))? == tree {
        return Ok(());
    }
    // Which one is only for the message, so here the clone may be asked.
    let found = text(here().args(["ls-files", SHOWN]).current_dir(&dir)).unwrap_or_default();
    let named = text(git().arg("--git-dir").arg(&own).args(["-c", "core.quotePath=false", "ls-tree", "-r", SHOWN, &tree])).unwrap_or_default();
    let set = |text: &str| text.lines().map(str::to_owned).collect::<BTreeSet<_>>();
    let first = set(&found).symmetric_difference(&set(&named)).filter_map(|line| line.splitn(3, ' ').nth(2).map(str::to_owned)).min();
    Err(format!("the Tarn library in {} is not its commit {rev}: {} differs. Remove the directory, and Lake fetches it again",
        dir.display(), first.as_deref().unwrap_or("a file")).into())
}

/// A mode, a name and a path, for a file of the index and one of a tree.
const SHOWN: &str = "--format=%(objectmode) %(objectname) %(path)";

/// The first file of a sparse checkout `dir` that its commit `rev` does not
/// have as it is. Files that are missing are no matter: a build that needs one
/// fails. Neither the index of the clone nor the names in its store count. The
/// commit and its trees are packed and indexed again in an empty repository,
/// which computes the name of each from what it holds.
pub(super) fn foreign(dir: &Path, rev: &str) -> Result<Option<String>> {
    let dir = dir.canonicalize()?;
    let empty = Empty::new(&dir)?;
    let pack = fed(git().arg("--git-dir").arg(dir.join(".git"))
        .args(["pack-objects", "-q", "--revs", "--stdout", "--filter=blob:none", "--missing=allow-any"]), format!("{rev}\n").as_bytes())?;
    fed(empty.git().args(["index-pack", "--stdin"]), &pack)?;
    let named = text(empty.git().args(["ls-tree", "-r", SHOWN, rev]))
        .map_err(|e| format!("{} does not have the files of its commit {rev} by name\n{e}", dir.display()))?;
    let named: BTreeSet<_> = named.lines().collect();
    run_command(empty.git().args(["add", "-A", "-f", "--", "."]).current_dir(&dir))?;
    let found = text(empty.git().args(["ls-files", SHOWN]).current_dir(&dir))?;
    Ok(found.lines().find(|line| !named.contains(line)).map(|line| line.splitn(3, ' ').nth(2).unwrap_or(line).to_owned()))
}

/// A repository with nothing in it, to name the files of another by.
struct Empty {
    tmp: tempfile::TempDir,
    files: PathBuf,
}

impl Empty {
    fn new(files: &Path) -> Result<Self> {
        let tmp = tempfile::tempdir()?;
        run_command(git().args(["init", "-q", "--bare"]).arg(tmp.path().canonicalize()?))?;
        Ok(Self { tmp, files: files.to_owned() })
    }

    fn git(&self) -> Command {
        let mut cmd = git();
        // No setting of the user may change what is hashed.
        cmd.env("GIT_CONFIG_GLOBAL", "/dev/null").env("GIT_CONFIG_NOSYSTEM", "1").env("GIT_ATTR_NOSYSTEM", "1");
        cmd.arg("--git-dir").arg(self.tmp.path()).arg("--work-tree").arg(&self.files).args(["-c", "core.bare=false", "-c", "core.quotePath=false"]);
        cmd
    }
}

/// `run_command` with an input, which git reads before it answers.
fn fed(cmd: &mut Command, input: &[u8]) -> Result<Vec<u8>> {
    let mut child = cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()?;
    // One that stops early says why below.
    let _ = child.stdin.take().ok_or("git has no standard input")?.write_all(input);
    let out = child.wait_with_output()?;
    if out.status.success() { Ok(out.stdout) } else {
        Err(format!("{cmd:?} failed\n{}", String::from_utf8_lossy(&out.stderr).trim_end()).into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(dir: &Path, args: &[&str]) -> String {
        let identity = ["-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false"];
        text(Command::new("git").current_dir(dir).args(identity).args(args)).unwrap()
    }

    /// A repository with a release and a later commit on main, and a pull
    /// request of a fork.
    fn repository(dir: &Path) -> [String; 3] {
        fs::create_dir_all(dir.join("formal/Tarn")).unwrap();
        fs::write(dir.join(".gitignore"), ".lake/\n").unwrap();
        fs::write(dir.join("formal/Tarn/Lang.lean"), "def one := 1\n").unwrap();
        run(dir, &["init", "-q", "-b", "main"]);
        let mut made = vec![];
        for (file, at) in [("a", "refs/tags/v1.0.0"), ("b", "refs/heads/main"), ("c", "refs/pull/1/head")] {
            fs::write(dir.join(file), file).unwrap();
            run(dir, &["add", "-A"]);
            run(dir, &["commit", "-q", "--no-verify", "-m", file]);
            made.push(run(dir, &["rev-parse", "HEAD"]));
            run(dir, &["update-ref", at, "HEAD"]);
        }
        run(dir, &["update-ref", "refs/heads/main", &made[1]]);
        made.try_into().unwrap()
    }

    /// A project whose clone is what Lake would leave.
    fn cloned() -> (tempfile::TempDir, String, String) {
        let tmp = tempfile::tempdir().unwrap();
        let from = tmp.path().join("library");
        let [rev, ..] = repository(&from);
        let url = format!("file://{}", from.display());
        let dir = tmp.path().join("formal").join(DIR);
        fs::create_dir_all(&dir).unwrap();
        run(&dir, &["init", "-q"]);
        run(&dir, &["remote", "add", "origin", &url]);
        run(&dir, &["fetch", "-q", "--tags", "--force", "--filter=tree:0", "origin", &rev]);
        run(&dir, &["checkout", "-q", "--detach", &rev, "--"]);
        (tmp, url, rev)
    }

    #[test]
    fn a_revision_is_a_release_tag_or_a_full_commit() {
        let full = "0123456789abcdef0123456789abcdef01234567";
        for rev in ["v0.1.0", "v0.1.0-beta.1", "v1.2.3+x", full] {
            named(rev).unwrap();
        }
        for rev in ["", "main", "HEAD", "refs/pull/1/head", "pull/1/head", "refs/tags/v1", "v", "vx", "v1/../x", "v1^{}", "v1 x",
            "--upload-pack=x", &full[..12], &full.to_uppercase(), &format!("{full}0")]
        {
            assert!(named(rev).is_err(), "{rev}");
        }
    }

    #[test]
    fn a_commit_of_a_fork_is_no_commit_of_the_library() {
        let tmp = tempfile::tempdir().unwrap();
        let from = tmp.path().join("library");
        let [release, main, fork] = repository(&from);
        let (url, notes) = (format!("file://{}", from.display()), tmp.path().join("notes"));

        for rev in [&release, &main] {
            asked(&url, rev, Some(&notes)).unwrap();
        }
        // The repository has the object, and a fetch by its name would work.
        run(&from, &["cat-file", "-e", &fork]);
        let error = asked(&url, &fork, Some(&notes)).unwrap_err().to_string();
        assert!(error.contains("is not in the history of main or of a release"), "{error}");

        // An answer is asked for once.
        fs::rename(&from, tmp.path().join("gone")).unwrap();
        asked(&url, &main, Some(&notes)).unwrap();
        let error = asked(&url, &main, None).unwrap_err().to_string();
        assert!(error.contains("cannot ask file://"), "{error}");
        assert!(asked(&url, &fork, Some(&notes)).is_err());
    }

    #[test]
    fn a_clone_that_could_run_a_program_is_refused() {
        let (tmp, url, rev) = cloned();
        let root = tmp.path().join("formal");
        let own = root.join(DIR).join(".git");
        check(&root, &url, &rev).unwrap();
        let config = fs::read_to_string(own.join("config")).unwrap();
        let refused = |expected: &str| {
            let error = check(&root, &url, &rev).unwrap_err().to_string();
            assert!(error.contains(expected), "{error}");
        };

        for (added, key) in [
            ("[core]\n\tfsmonitor = touch ran\n", "core.fsmonitor"), ("[core]\n\thooksPath = x\n", "core.hookspath"),
            ("[core]\n\tworktree = /\n", "core.worktree"), ("[include]\n\tpath = x\n", "include.path"),
            ("[diff]\n\texternal = x\n", "diff.external"), ("[filter \"x\"]\n\tsmudge = x\n", "filter.x.smudge"),
            ("[remote \"origin\"]\n\tuploadpack = x\n", "remote.origin.uploadpack"), ("[url \"/x\"]\n\tinsteadOf = h\n", "url./x.insteadof"),
        ] {
            for file in ["config", "config.worktree"] {
                let base = if file == "config" { &*config } else { "" };
                fs::write(own.join(file), format!("{base}{added}")).unwrap();
                refused(&format!("{file} sets {key}, which"));
                fs::write(own.join("config"), &config).unwrap();
            }
            fs::remove_file(own.join("config.worktree")).unwrap();
        }
        fs::write(own.join("config"), config.replace(&url, "ext::sh -c x")).unwrap();
        refused("it comes from \"ext::sh -c x\"");
        fs::write(own.join("config"), &config).unwrap();
        fs::write(own.join("config"), format!("{config}[extensions]\n\tpartialClone = /x\n")).unwrap();
        refused("config has extensions.partialclone as \"/x\", not as origin");
        fs::write(own.join("config"), format!("{config}[extensions]\n\tpartialClone = origin\n")).unwrap();
        check(&root, &url, &rev).unwrap();
        fs::write(own.join("config"), &config).unwrap();
        fs::write(own.join("commondir"), "/x").unwrap();
        refused("this is no repository that was cloned here");
        fs::remove_file(own.join("commondir")).unwrap();
        fs::write(own.join("HEAD"), "ref: refs/heads/main\n").unwrap();
        refused("is at ref: refs/heads/main, and lake-manifest.json names");
        fs::remove_dir_all(&own).unwrap();
        fs::write(&own, "gitdir: /x\n").unwrap();
        refused("this is no repository that was cloned here");
        fs::remove_dir_all(root.join(DIR)).unwrap();
        check(&root, &url, &rev).unwrap();
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(tmp.path().join("library"), root.join(DIR)).unwrap();
            refused("Remove the link");
        }
    }

    /// Neither a flag of the clone's index nor an ignore rule hides a file.
    #[test]
    fn a_clone_with_another_file_than_its_commit_is_refused() {
        let (tmp, _, _) = cloned();
        let root = tmp.path().join("formal");
        let dir = root.join(DIR);
        for built in [BUILT[0], BUILT[1], UPSTREAM] {
            fs::create_dir_all(dir.join(built).join("build")).unwrap();
            fs::write(dir.join(built).join("build/x"), "").unwrap();
        }
        renew(&root, false).unwrap();
        assert!(!dir.join(BUILT[0]).exists() && dir.join(BUILT[1]).exists());
        renew(&root, true).unwrap();
        assert!(!dir.join(BUILT[1]).exists() && dir.join(UPSTREAM).exists());

        let refused = |file: &str| {
            let error = renew(&root, false).unwrap_err().to_string();
            assert!(error.contains(&format!("{file} differs")), "{error}");
        };
        let lang = dir.join("formal/Tarn/Lang.lean");
        let good = fs::read_to_string(&lang).unwrap();
        run(&dir, &["update-index", "--assume-unchanged", "formal/Tarn/Lang.lean"]);
        fs::write(&lang, "def one := 2\n").unwrap();
        assert_eq!(run(&dir, &["status", "--porcelain", "--untracked-files=no"]), "");
        refused("formal/Tarn/Lang.lean");
        fs::write(&lang, good).unwrap();
        renew(&root, false).unwrap();
        for file in ["formal/lakefile.lean", "formal/Tarn/.lake/x", "bridges/x"] {
            fs::create_dir_all(dir.join(file).parent().unwrap()).unwrap();
            fs::write(dir.join(file), "x").unwrap();
            refused(file);
            fs::remove_file(dir.join(file)).unwrap();
        }
        fs::write(dir.join("formal/.gitignore"), "*\n").unwrap();
        refused("formal/.gitignore");
        fs::remove_file(dir.join("formal/.gitignore")).unwrap();
        fs::remove_file(dir.join("a")).unwrap();
        refused("a");
    }

    /// What the store of the clone says of a commit is held to its name.
    #[test]
    fn a_forged_commit_is_refused() {
        let (tmp, _, rev) = cloned();
        let dir = tmp.path().join("formal").join(DIR);
        fs::write(dir.join("formal/Tarn/Lang.lean"), "def one := 2\n").unwrap();
        run(&dir, &["add", "-A"]);
        run(&dir, &["commit", "-q", "--no-verify", "-m", "forged"]);
        let forged = run(&dir, &["rev-parse", "HEAD"]);
        let object = |rev: &str| dir.join(".git/objects").join(&rev[..2]).join(&rev[2..]);
        // git takes the object by the name of its file.
        for pack in fs::read_dir(dir.join(".git/objects/pack")).unwrap() {
            fs::remove_file(pack.unwrap().path()).unwrap();
        }
        fs::create_dir_all(object(&rev).parent().unwrap()).unwrap();
        let _ = fs::remove_file(object(&rev));
        fs::copy(object(&forged), object(&rev)).unwrap();
        for text in ["", "HEAD", "--textconv", "main"] {
            assert!(same(&dir, text).unwrap_err().to_string().contains("which is no commit"), "{text}");
        }
        let error = same(&dir, &rev).unwrap_err().to_string();
        assert!(error.contains("does not have the hash that names it") || error.contains("hash mismatch"), "{error}");
        same(&dir, &forged).unwrap();
    }

    /// The checkout of EthLib is a part of its commit. No flag of the index
    /// hides an edit, and no object under the name of another a foreign file.
    #[test]
    fn a_sparse_checkout_with_another_file_than_its_commit_is_found() {
        let (tmp, _, rev) = cloned();
        let dir = tmp.path().join("formal").join(DIR);
        run(&dir, &["sparse-checkout", "set", "--no-cone", "/formal/"]);
        assert!(!dir.join("a").exists());
        assert_eq!(foreign(&dir, &rev).unwrap(), None);

        let lang = dir.join("formal/Tarn/Lang.lean");
        let good = fs::read_to_string(&lang).unwrap();
        for flag in ["--assume-unchanged", "--skip-worktree"] {
            run(&dir, &["update-index", flag, "formal/Tarn/Lang.lean"]);
            fs::write(&lang, "def one := 2\n").unwrap();
            assert_eq!(run(&dir, &["status", "--porcelain", "--untracked-files=all"]), "");
            assert_eq!(foreign(&dir, &rev).unwrap().as_deref(), Some("formal/Tarn/Lang.lean"));
            fs::write(&lang, &good).unwrap();
        }
        fs::write(dir.join(".git/info/exclude"), "*\n").unwrap();
        fs::write(dir.join("formal/Evil.lean"), "").unwrap();
        assert_eq!(foreign(&dir, &rev).unwrap().as_deref(), Some("formal/Evil.lean"));
        fs::remove_file(dir.join("formal/Evil.lean")).unwrap();
        assert_eq!(foreign(&dir, &rev).unwrap(), None);

        // A tree of the edited files, stored as the tree of the commit.
        fs::write(&lang, "def one := 2\n").unwrap();
        run(&dir, &["update-index", "--no-assume-unchanged", "--no-skip-worktree", "formal/Tarn/Lang.lean"]);
        run(&dir, &["add", "-f", "--sparse", "formal/Tarn/Lang.lean"]);
        let object = |name: &str| dir.join(".git/objects").join(&name[..2]).join(&name[2..]);
        let (own, forged) = (run(&dir, &["rev-parse", &format!("{rev}^{{tree}}")]), run(&dir, &["write-tree"]));
        let packs: Vec<_> = fs::read_dir(dir.join(".git/objects/pack")).unwrap().map(|p| p.unwrap().path()).collect();
        let aside = tmp.path().join("packs");
        fs::create_dir(&aside).unwrap();
        for pack in &packs {
            fs::rename(pack, aside.join(pack.file_name().unwrap())).unwrap();
        }
        for pack in fs::read_dir(&aside).unwrap().map(|p| p.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "pack")) {
            fed(git().arg("--git-dir").arg(dir.join(".git")).args(["unpack-objects", "-q"]), &fs::read(pack).unwrap()).unwrap();
        }
        assert_ne!(own, forged);
        let _ = fs::remove_file(object(&own));
        fs::copy(object(&forged), object(&own)).unwrap();
        assert!(foreign(&dir, &rev).is_err());
    }
}
