//! What an export of the source is asked for, and the record of it that
//! `out/` keeps beside the bytes: the set of frames, what is inlined, the
//! frames that the reader gave and the digest of its graph. Which plan is
//! worth a try is not decided here.
use super::*;
use serde::Serialize;
use sha2::{Digest, Sha256};

/// Which definitions the reader keeps as functions of their own.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub(super) enum FrameSet {
    /// Those that the source marks `@[internal]` and no other.
    Source,
    /// Those and what the reader finds.
    Discover,
    /// Those and the named ones, each once and in the order of their names.
    /// Made by `of`, so it is never empty.
    Explicit(Vec<String>),
}

impl FrameSet {
    /// Of a list of names, where no list at all asks for a search.
    pub fn of(names: Option<&[String]>) -> Self {
        let Some(names) = names else { return Self::Discover };
        let mut names = names.to_vec();
        names.sort();
        names.dedup();
        if names.is_empty() { Self::Source } else { Self::Explicit(names) }
    }

    pub fn names(&self) -> &[String] {
        match self {
            Self::Explicit(names) => names,
            Self::Source | Self::Discover => &[],
        }
    }

    /// The set as `Export.lean` reads it. There `null` searches and `[]` does
    /// not.
    pub fn json(&self) -> String {
        match self {
            Self::Discover => "null".into(),
            _ => serde_json::Value::from(self.names()).to_string(),
        }
    }
}

/// What an export makes of the source beside its frames.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub(super) enum Form {
    /// Whether the reader takes the source. Leaves no graph, so no record.
    #[serde(skip)]
    Check,
    Plain,
    /// The calls or frames to expand.
    Inline(String),
    /// Definitions that become frames where the source has none: `+f,+g`.
    Outline(String),
    /// With the equations of the library.
    Refined,
}

impl Form {
    /// Of what `frame_plan` or the search of a bundle says.
    pub fn placed(text: &str) -> Self {
        match text {
            "" => Self::Plain,
            _ if text.starts_with('+') => Self::Outline(text.into()),
            _ => Self::Inline(text.into()),
        }
    }

    /// The text of `placed`.
    pub fn placement(&self) -> &str {
        match self {
            Self::Inline(text) | Self::Outline(text) => text,
            Self::Check | Self::Plain | Self::Refined => "",
        }
    }
}

/// All that decides an export beside the source, the entry and the library.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct ExportPlan {
    pub set: FrameSet,
    /// Whether a function over an array is cut into its reads, a function of
    /// words and its writes, so that a satellite is passed words alone.
    pub arrays: bool,
    pub form: Form,
    /// A set that the manifest did not ask for (`optimize/sets.rs`). Its proof
    /// has a cap on its memory, as every trial of an export has.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub rival: bool,
}

impl ExportPlan {
    /// The module of the export in `.tarn/`. A trial has a directory instead.
    pub fn module(&self) -> &'static str {
        match self.form {
            Form::Check => "DryRun",
            Form::Plain => "Export",
            Form::Inline(_) | Form::Outline(_) => "Planned",
            Form::Refined => "Refined",
        }
    }

    /// The directory of its trial and the key of what is there. Two plans that
    /// differ in anything, their frames alone too, never share one.
    pub fn aside(&self, project: &cache::Key) -> (cache::Key, PathBuf) {
        let mut key = project.clone();
        key.add(self.label());
        let dir = Path::new("cache/plans").join(key.digest());
        (key, dir)
    }

    /// The same export in another form.
    pub fn with(&self, form: Form) -> Self {
        Self { form, ..self.clone() }
    }

    /// What tells two plans apart, in a cache and among the exports of a
    /// search. `parse` reads it back.
    pub fn label(&self) -> String {
        serde_json::to_string(self).expect("a plan with a graph")
    }

    pub fn parse(label: &str) -> Result<Self> {
        let plan: Self = serde_json::from_str(label)?;
        let named = plan.set == FrameSet::Discover || plan.set == FrameSet::of(Some(plan.set.names()));
        let placed = plan.form == Form::Refined || plan.form == Form::placed(plan.form.placement());
        if !named || !placed || !plan.set.names().iter().all(|name| super::lean_name(name)) {
            return Err(format!("no plan of an export: {label}").into());
        }
        Ok(plan)
    }

    /// The plan of the bytes at `base`.
    pub fn load(base: &Path) -> Result<Self> {
        Ok(Record::load(base)?.plan)
    }
}

const VERSION: u32 = 1;

/// What a build keeps of the export that its bytes are of.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Record {
    version: u32,
    pub plan: ExportPlan,
    /// The frames that the reader gave. The place of one is its id in the
    /// graph and in the witness.
    frames: Vec<String>,
    /// The SHA-256 of the graph.
    graph: String,
}

impl Record {
    /// Of the export of `plan` that is in `module`.
    pub fn of(plan: &ExportPlan, module: &str) -> Result<Self> {
        let frames = fs::read_to_string(format!("{module}.frames"))?;
        let graph = Sha256::digest(fs::read(format!("{module}.graph"))?);
        Ok(Self {
            version: VERSION,
            plan: plan.clone(),
            frames: frames.lines().map(str::to_owned).collect(),
            graph: graph.iter().map(|b| format!("{b:02x}")).collect(),
        })
    }

    fn file(base: &Path) -> PathBuf {
        base.with_extension("export.json")
    }

    pub fn load(base: &Path) -> Result<Self> {
        let file = Self::file(base);
        let again = |why: &dyn std::fmt::Display| format!("no record of the export in {}: {why}. Run tarn build", file.display());
        let record: Self = serde_json::from_str(&fs::read_to_string(&file).map_err(|e| again(&e))?).map_err(|e| again(&e))?;
        if record.version != VERSION {
            return Err(again(&format!("version {}", record.version)).into());
        }
        ExportPlan::parse(&record.plan.label()).map_err(|e| again(&e))?;
        Ok(record)
    }

    pub fn save(&self, base: &Path) -> Result<()> {
        write_new(Self::file(base), serde_json::to_string_pretty(self)? + "\n")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn project(build: &str) -> Project {
        toml::from_str(&format!("name = 'example'\n{build}")).unwrap()
    }

    fn explicit(names: &[&str]) -> FrameSet {
        FrameSet::Explicit(names.iter().map(|&name| name.into()).collect())
    }

    #[test]
    fn an_empty_list_is_no_missing_one() {
        // Arrange
        use FrameSet::*;
        let temp = tempfile::tempdir().unwrap();
        let (base, module) = (temp.path().join("example"), temp.path().join("Export"));
        fs::write(module.with_extension("frames"), "g\nf\n").unwrap();
        fs::write(module.with_extension("graph"), "N 0\n").unwrap();
        for (build, set, json) in [
            ("", Discover, "null"),
            ("[build]\nsplit = 'never'", Source, "[]"),
            ("[build]\nframes = []", Source, "[]"),
            ("[build]\nsplit = 'auto'\nframes = []", Source, "[]"),
            ("[build]\nsplit = 'auto'", Discover, "null"),
            ("[build]\nframes = 'auto'", Discover, "null"),
            ("[build]\nsplit = 'auto'\nframes = ['g', 'f', 'g']", explicit(&["f", "g"]), r#"["f","g"]"#),
        ] {
            for form in [Form::Plain, Form::Inline("f@g".into()), Form::Outline("+f".into()), Form::Refined] {
                // Act
                let plan = project(build).plan(form);
                Record::of(&plan, module.to_str().unwrap()).unwrap().save(&base).unwrap();
                let loaded = Record::load(&base).unwrap();

                // Assert
                assert_eq!((&plan.set, plan.set.json().as_str()), (&set, json), "{build}");
                assert_eq!(loaded, Record::of(&plan, module.to_str().unwrap()).unwrap());
                assert_eq!((&loaded.plan, ExportPlan::parse(&plan.label()).unwrap()), (&plan, plan.clone()));
                assert_eq!(loaded.frames, ["g", "f"]);
            }
        }
    }

    #[test]
    fn frames_alone_tell_two_plans_apart() {
        // Arrange: the same text to inline under each set.
        let sets = [FrameSet::Source, FrameSet::Discover, explicit(&["f"]), explicit(&["f", "g"])];
        let plans = |form: Form| sets.clone().map(|set| ExportPlan { set, arrays: false, form: form.clone(), rival: false });
        let project = cache::Key::default();

        for form in [Form::Plain, Form::Inline("f".into())] {
            // Act
            let dirs: std::collections::BTreeSet<_> = plans(form.clone()).iter().map(|p| p.aside(&project).1).collect();
            let noted = reuse::Plans::default();
            for plan in &plans(form.clone()) {
                reuse::note(&noted, plan, &Err("stopped".into()));
            }

            // Assert
            assert_eq!((dirs.len(), noted.lock().unwrap().len()), (sets.len(), sets.len()), "{form:?}");
        }
        // The order in which a manifest names them makes no other set.
        let named = |names: [&str; 3]| FrameSet::of(Some(&names.map(String::from)));
        assert_eq!(named(["g", "f", "g"]), named(["f", "f", "g"]));
    }

    #[test]
    fn a_record_says_all_or_is_none() {
        // Arrange
        let temp = tempfile::tempdir().unwrap();
        let base = temp.path().join("example");
        let good = r#"{"version":1,"plan":{"set":"source","arrays":false,"form":"plain"},"frames":[],"graph":""}"#;
        let load = |text: &str| {
            fs::write(base.with_extension("export.json"), text).unwrap();
            Record::load(&base).map(|r| r.plan.set).map_err(|e| e.to_string())
        };

        // Act and assert
        assert!(Record::load(&base).unwrap_err().to_string().contains("Run tarn build"));
        assert_eq!(load(good), Ok(FrameSet::Source));
        for (part, other) in [
            (r#""set":"source","#, ""),
            (r#""set":"source""#, r#""set":null"#),
            (r#""set":"source""#, r#""set":[]"#),
            (r#""set":"source""#, r#""set":{"explicit":[]}"#),
            (r#""set":"source""#, r#""set":{"explicit":["g","f"]}"#),
            (r#""set":"source""#, r#""set":{"explicit":["f g"]}"#),
            (r#""arrays":false,"#, ""),
            (r#""form":"plain""#, r#""form":"check""#),
            (r#""form":"plain""#, r#""form":{"inline":""}"#),
            (r#""form":"plain""#, r#""form":{"inline":"+f"}"#),
            (r#""version":1"#, r#""version":2"#),
        ] {
            assert!(good.contains(part));
            let error = load(&good.replace(part, other)).unwrap_err();
            assert!(error.contains("Run tarn build"), "{other}: {error}");
        }
    }
}
