//! What a trial lays out and how, written in one place: its command line, its
//! part of the key of the layout cache and what tells it from the other trials
//! of a build all come from here. So nothing that decides a layout can be in
//! one of them and not in another, the limit on its work least of all.
use super::*;
use tarn::effort::Effort;

/// What decides a layout beside its graph.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Spec {
    flags: Vec<String>,
    limit: Effort,
}

impl Spec {
    pub fn new(limit: Effort) -> Self {
        Self { flags: vec![], limit }
    }

    pub fn with<'a>(mut self, flags: impl IntoIterator<Item = &'a str>) -> Self {
        self.flags.extend(flags.into_iter().map(str::to_owned));
        self
    }

    /// The same from flags in one text.
    pub fn and(self, flags: &str) -> Self {
        self.with(flags.split_whitespace())
    }

    pub fn limit(&self) -> Effort {
        self.limit
    }

    /// All of it, as the trial reads it. The limit comes last.
    pub fn args(&self) -> Vec<String> {
        let limit = ["--most-layouts".into(), self.limit.layouts.to_string(), "--most-sums".into(), self.limit.sums.to_string()];
        self.flags.iter().cloned().chain(limit).collect()
    }
}

/// The flags without the limit.
impl std::fmt::Display for Spec {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.flags.join(" "))
    }
}

/// A layout to make of the graph in one file, in a directory of its own.
#[derive(Clone, Debug)]
pub(super) struct Job {
    pub graph: PathBuf,
    pub out: PathBuf,
    pub spec: Spec,
}

impl Job {
    pub fn new(graph: impl Into<PathBuf>, out: impl Into<PathBuf>, spec: Spec) -> Self {
        Self { graph: graph.into(), out: out.into(), spec }
    }

    /// The process that makes it. The trials of a build have their directories
    /// side by side, and what they tell each other there changes no answer.
    pub fn command(&self) -> Result<Command> {
        let mut cmd = Command::new(own_exe()?);
        cmd.env("TARN_VERIFY_IR", "1").arg("__candidate").arg(&self.graph).arg(&self.out).args(self.spec.args());
        if let Some(build) = self.out.parent() {
            cmd.env(tarn::bounds::SHARED, build.join("bounds"));
        }
        Ok(cmd)
    }

    /// What the cache keeps its layout under.
    pub fn key(&self, library: &cache::Key) -> Result<cache::Key> {
        let mut key = cache::Key::compiler()?;
        key.add(library.digest());
        key.add(fs::read(&self.graph)?);
        for arg in self.spec.args() {
            key.add(arg);
        }
        Ok(key)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_command_and_the_key_have_the_whole_spec() {
        // Arrange
        let temp = tempfile::tempdir().unwrap();
        let graph = temp.path().join("g");
        fs::write(&graph, "W 4\nO 0\n").unwrap();
        let limit = Effort { layouts: 7, sums: 9 };
        let job = |spec| Job::new(&graph, temp.path().join("build/out"), spec);
        let plain = job(Spec::new(limit).and("--hot 1"));

        // Act
        let cmd = plain.command().unwrap();
        let args: Vec<_> = cmd.get_args().skip(3).map(|a| a.to_str().unwrap()).collect();
        let key = |job: &Job| job.key(&cache::Key::default()).unwrap().digest();

        // Assert: a limit alone is another trial.
        assert_eq!(args, ["--hot", "1", "--most-layouts", "7", "--most-sums", "9"]);
        assert_eq!(args, plain.spec.args());
        assert_eq!(plain.spec.to_string(), "--hot 1");
        let shared = cmd.get_envs().find(|(name, _)| *name == tarn::bounds::SHARED).unwrap().1;
        assert_eq!(shared, Some(temp.path().join("build/bounds").as_os_str()));
        for other in [Effort { layouts: 8, ..limit }, Effort { sums: 8, ..limit }] {
            assert_ne!(key(&plain), key(&job(Spec::new(other).and("--hot 1"))), "{other:?}");
        }
        assert_ne!(key(&plain), key(&job(Spec::new(limit).and("--hot 0"))));
        assert_eq!(key(&plain), key(&Job::new(&graph, "elsewhere", plain.spec.clone())));
    }

    /// The driver starts a trial through `Job` alone.
    #[test]
    fn no_other_place_writes_the_command_of_a_trial() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/project");
        for file in ["optimize.rs", "cache.rs", "keep.rs", "reuse.rs", "split/mod.rs", "profile.rs"] {
            let text = fs::read_to_string(root.join(file)).unwrap();
            assert!(!text.contains("\"__candidate\""), "{file}");
        }
    }
}
