//! The Tarn library as Lake clones it, below the project. Who sent the project
//! may have sent the clone, so its commit has to be one of the library's own
//! history.
//!
//! Lake runs git inside the clone, and git runs what a configuration or a
//! hook names. Both are looked at first, by a git that reads neither.
//!
//! The files are not compared with the commit. Lake prints a warning where they
//! were edited.
use super::*;
use std::{collections::BTreeSet, sync::Mutex};

/// Where Lake puts the library, below the package that requires it.
pub(super) const DIR: &str = ".lake/packages/tarn";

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
        return Err(format!("{} leads to {}. It has to be a directory of the project. Remove the link", path.display(), found.display()).into());
    }
    Ok(())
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
}
