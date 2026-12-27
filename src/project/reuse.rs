//! The outcome of a search, kept under what the search read: the graph, the
//! frames and the ABI of the export, the settings and the library. After an
//! edit that leaves those as they were, a comment say, the export runs again
//! and no trial does. An outcome holds no line numbers: the spans are written
//! anew from the current export. No proof is kept here.
use super::*;
use std::collections::{BTreeMap, HashMap};
use std::sync::Mutex;

/// What an export other than the plain one gave. The next one would give it
/// again, so a reader that was stopped or failed gave none of these.
#[derive(Clone, Debug, PartialEq, serde::Serialize, Deserialize)]
pub(super) enum Outcome {
    /// The digest of its files.
    Made(String),
    Refused,
}

/// The exports of a search other than the plain one, by plan. `None` is one
/// that gave nothing.
pub(super) type Plans = Mutex<BTreeMap<String, Option<Outcome>>>;

/// How a search ended.
#[derive(Debug, PartialEq)]
pub(super) enum State {
    /// Each trial has its answer: another search would end the same.
    Complete(BTreeMap<String, Outcome>),
    /// So many trials have none. What the others made stays in the cache, and
    /// the search is not kept, so the next build makes up for them alone.
    Partial(usize),
}

impl State {
    /// Of a search in which `failed` trials gave no answer.
    pub fn of(plans: BTreeMap<String, Option<Outcome>>, failed: usize) -> Self {
        let missing = plans.values().filter(|made| made.is_none()).count();
        if failed + missing > 0 {
            // A plan without an answer is a trial that failed, except where
            // only its files could not be read.
            return Self::Partial(failed.max(missing));
        }
        Self::Complete(plans.into_iter().filter_map(|(plan, made)| Some((plan, made?))).collect())
    }
}

/// The settings that a search or a proof generator reads. The library is in
/// its own digest, and `theorems` are of the audit.
pub(super) fn settings(p: &Project) -> Result<cache::Key> {
    let mut key = cache::Key::compiler()?;
    let mut manifest: toml::Table = toml::from_str(&fs::read_to_string(cache::manifest())?)?;
    for name in ["tarn_path", "tarn_git", "tarn_rev", "theorems"] {
        manifest.remove(name);
    }
    key.add(toml::to_string(&manifest)?);
    p.add_calldata(&mut key);
    key.add(cache::Key::library(p)?.digest());
    Ok(key)
}

/// The digest of the sources without comments and blank lines.
pub(super) fn text() -> Result<String> {
    let mut key = cache::Key::default();
    for path in sources()? {
        key.add(path.as_os_str().as_encoded_bytes());
        key.add(plain(&fs::read_to_string(path)?));
    }
    Ok(key.digest())
}

/// Lean source without comments. Each is blanked in place, since a column
/// can decide how Lean reads a line, and lines left blank go. A `--` or `/-`
/// that touches the token before it stays, as it may belong to an operator.
fn plain(text: &str) -> String {
    let b = text.as_bytes();
    let find = |from: usize, end: &[u8]| {
        b[from..].windows(end.len()).position(|w| w == end).map_or(b.len(), |n| from + n)
    };
    let mut out: Vec<u8> = Vec::with_capacity(b.len());
    // Nothing before this belongs to the current line's layout.
    let mut fixed = 0;
    let mut i = 0;
    while i < b.len() {
        let before = i.checked_sub(1).map_or(b' ', |j| b[j]);
        let apart = before.is_ascii_whitespace() || before == b'(';
        let rest = &b[i..];
        let mut literal = None;
        if rest.starts_with(b"--") {
            let end = find(i, b"\n");
            if !apart {
                out.extend(&b[i..end]);
            }
            i = end;
            continue;
        } else if rest.starts_with(b"/-") {
            let mut depth = 0;
            let start = i;
            while i < b.len() {
                match &b[i..b.len().min(i + 2)] {
                    b"/-" => (depth, i) = (depth + 1, i + 2),
                    b"-/" => (depth, i) = (depth - 1, i + 2),
                    _ => i += 1,
                }
                if depth == 0 {
                    break;
                }
            }
            for &c in &b[start..i] {
                match c {
                    _ if !apart => out.push(c),
                    b'\n' => end_line(&mut out, fixed),
                    // One column for each character, not for each byte.
                    _ if c & 0xc0 != 0x80 => out.push(b' '),
                    _ => {}
                }
            }
            continue;
        } else if rest[0] == b'"' {
            let mut j = i + 1;
            while j < b.len() && b[j] != b'"' {
                j += if b[j] == b'\\' { 2 } else { 1 };
            }
            literal = Some(j + 1);
        } else if rest[0] == b'r' && !(before.is_ascii_alphanumeric() || b"_'.!?".contains(&before)) {
            let hashes = rest[1..].iter().take_while(|&&c| c == b'#').count();
            if rest.get(1 + hashes) == Some(&b'"') {
                let end = [b"\"".as_slice(), &b"#".repeat(hashes)].concat();
                literal = Some(find(i + 2 + hashes, &end) + end.len());
            }
        } else if rest.starts_with(b"'\"'") {
            literal = Some(i + 3);
        } else if rest.starts_with(b"'\\\"'") {
            literal = Some(i + 4);
        }
        if let Some(end) = literal {
            let end = end.min(b.len());
            out.extend(&b[i..end]);
            (fixed, i) = (out.len(), end);
        } else {
            if rest[0] == b'\n' {
                end_line(&mut out, fixed);
            } else {
                out.push(rest[0]);
            }
            i += 1;
        }
    }
    end_line(&mut out, fixed);
    String::from_utf8_lossy(&out).into_owned()
}

fn end_line(out: &mut Vec<u8>, fixed: usize) {
    while out.len() > fixed && matches!(out.last(), Some(b' ' | b'\t' | b'\r')) {
        out.pop();
    }
    if out.last().is_some_and(|&c| c != b'\n') {
        out.push(b'\n');
    }
}

/// The rows of a `.source` file without where they are. A loop is named by
/// its offset in the file, so it is numbered by first use instead.
fn placeless(source: &str) -> String {
    let mut loops = HashMap::new();
    let mut out = String::with_capacity(source.len());
    for line in source.lines() {
        for word in line.split(' ') {
            let place = word.split_once(".lean:").is_some_and(|(_, at)| {
                at.split(':').all(|n| !n.is_empty() && n.bytes().all(|c| c.is_ascii_digit()))
            });
            if !place {
                for (i, part) in word.split('@').enumerate() {
                    if i > 0 && !part.is_empty() && part.bytes().all(|c| c.is_ascii_digit()) {
                        let next = loops.len();
                        out += &format!("@{}", loops.entry(part).or_insert(next));
                    } else {
                        out += if i > 0 { "@" } else { "" };
                        out += part;
                    }
                }
            }
            out.push(' ');
        }
        out.push('\n');
    }
    out
}

fn add_export(key: &mut cache::Key, module: &str) -> Result<()> {
    for ext in ["graph", "frames"] {
        key.add(fs::read(format!("{module}.{ext}"))?);
    }
    key.add(placeless(&fs::read_to_string(format!("{module}.source"))?));
    Ok(())
}

fn label(plan: &ExportPlan) -> String {
    format!("{} {}", plan.module(), plan.frames())
}

/// What an export gave, by its module or the error it told.
fn outcome(result: &std::result::Result<String, String>) -> Option<Outcome> {
    let digest = |module: &str| -> Result<String> {
        let mut key = cache::Key::default();
        add_export(&mut key, module)?;
        Ok(key.digest())
    };
    match result {
        Ok(module) => digest(module).ok().map(Outcome::Made),
        Err(error) => optimize::settled(error).then_some(Outcome::Refused),
    }
}

/// Note what a search was given beside the plain export.
pub(super) fn note(plans: &Plans, plan: &ExportPlan, result: &std::result::Result<String, String>) {
    plans.lock().unwrap().insert(label(plan), outcome(result));
}

pub(super) struct Search {
    key: cache::Key,
    text: String,
    root: PathBuf,
}

#[derive(serde::Serialize, Deserialize)]
struct Inputs {
    text: String,
    plans: BTreeMap<String, Outcome>,
}

impl Search {
    /// Of the plain export that was just made.
    pub fn of(p: &Project, options: &[u8]) -> Result<Self> {
        let mut key = settings(p)?;
        key.add(options);
        add_export(&mut key, "Export")?;
        let root = Path::new("cache/search").join(key.digest());
        Ok(Self { key, text: text()?, root })
    }

    fn digest(&self, root: &Path) -> Result<cache::Key> {
        let mut sum = self.key.clone();
        sum.add(fs::read(root.join("inputs"))?);
        for file in cache::files(&root.join("data"))? {
            sum.add(file.file_name().unwrap().as_encoded_bytes());
            sum.add(fs::read(file)?);
        }
        Ok(sum)
    }

    /// Whether the search would see the other exports it saw then. Without
    /// a change outside comments it would. Otherwise each is made again,
    /// since the plain graph does not determine what inlining or a library
    /// equation makes of the source.
    fn stands(&self, p: &Project, inputs: &Inputs, winner: &ExportPlan) -> bool {
        inputs.plans.iter().all(|(name, then)| {
            if self.text == inputs.text && *name != label(winner) {
                return true;
            }
            let plan = match name.split_once(' ') {
                Some(("Refined", _)) => ExportPlan::Refined,
                Some((_, frames)) => ExportPlan::Inline(frames.into()),
                None => return false,
            };
            let now = match &plan {
                ExportPlan::Refined => p.export(&plan).map(String::from),
                _ => p.plan_key().and_then(|key| p.trial_export(&plan, &key)),
            };
            outcome(&now.map_err(optimize::told)).as_ref() == Some(then)
        })
    }

    /// Put the outcome in out/, with the winner's export and spans of now.
    pub fn restore(&self, p: &Project) -> Result<Option<Vec<u8>>> {
        let data = self.root.join("data");
        if !self.digest(&self.root).is_ok_and(|sum| sum.matches(self.root.join("digest"))) {
            return Ok(None);
        }
        let inputs: Inputs = serde_json::from_slice(&fs::read(self.root.join("inputs"))?)?;
        let plan = ExportPlan::load(&data.join(&p.name))?;
        if plan != ExportPlan::Spec && !inputs.plans.contains_key(&label(&plan))
            || !self.stands(p, &inputs, &plan)
        {
            return Ok(None);
        }
        if matches!(plan, ExportPlan::Inline(_)) {
            if data.join("bundle.json").is_file() {
                p.export(&plan)?;
            } else {
                p.stage_plan(&plan)?;
            }
        }
        let out = Path::new("out");
        fs::create_dir_all(out)?;
        split::clear("out", &p.name)?;
        for file in cache::files(out)? {
            let name = file.file_name().unwrap().to_string_lossy().into_owned();
            if name.strip_prefix(&p.name).is_some_and(|ext| ext.starts_with('.')) {
                fs::remove_file(file)?;
            }
        }
        for file in cache::files(&data)? {
            fs::copy(&file, out.join(file.file_name().unwrap()))?;
        }
        let base = out.join(&p.name);
        let code = bytes(fs::read_to_string(base.with_extension("hex"))?.trim())?;
        spans::save(&base, plan.module(), &p.entry, &code)?;
        if self.text != inputs.text {
            self.save(p, inputs.plans)?;
        }
        Ok(Some(code))
    }

    /// Keep what the search left in out/.
    pub fn save(&self, p: &Project, plans: BTreeMap<String, Outcome>) -> Result<()> {
        let parent = self.root.parent().unwrap();
        fs::create_dir_all(parent)?;
        let tmp = tempfile::tempdir_in(parent)?;
        let data = tmp.path().join("data");
        fs::create_dir(&data)?;
        let spans = format!("{}.spans", p.name);
        for file in cache::files(Path::new("out"))? {
            let name = file.file_name().unwrap();
            if name != spans.as_str() {
                fs::copy(&file, data.join(name))?;
            }
        }
        let inputs = Inputs { text: self.text.clone(), plans };
        fs::write(tmp.path().join("inputs"), serde_json::to_string_pretty(&inputs)?)?;
        self.digest(tmp.path())?.save(&tmp.path().join("digest"))?;
        cache::replace(tmp, &self.root)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_an_answer_is_kept_of_an_export() {
        // Arrange
        let temp = tempfile::tempdir().unwrap();
        let module = temp.path().join("Planned").to_str().unwrap().to_owned();
        for ext in ["graph", "frames", "source"] {
            fs::write(format!("{module}.{ext}"), ext).unwrap();
        }
        let failed = |error: Box<dyn std::error::Error>| outcome(&Err(optimize::told(error)));

        // Act
        let made = outcome(&Ok(module.clone()));
        let again = outcome(&Ok(module.clone()));
        fs::remove_file(format!("{module}.frames")).unwrap();
        let unread = outcome(&Ok(module));

        // Assert: a file that cannot be read is no refusal, and neither is a
        // reader that was stopped or that found a bug.
        assert!(matches!(made, Some(Outcome::Made(_))) && made == again);
        assert_eq!(unread, None);
        assert_eq!(failed(Unfinished("ended by signal 9".into()).into()), None);
        assert_eq!(failed(fs::read("/no/such/file").unwrap_err().into()), None);
        assert_eq!(failed("error: (kernel) declaration type mismatch".into()), None);
        for refused in [optimize::refusal("export", "refine", "none"), "maximum number of heartbeats (400000) has been reached".into()] {
            assert_eq!(failed(refused.into()), Some(Outcome::Refused));
        }
    }

    #[test]
    fn a_search_is_complete_when_every_trial_has_its_answer() {
        let plans = |last: Option<Outcome>| BTreeMap::from([("a".to_owned(), Some(Outcome::Refused)), ("b".into(), last)]);
        let made = || Outcome::Made("1".into());

        assert_eq!(State::of(plans(Some(made())), 0), State::Complete([("a".into(), Outcome::Refused), ("b".into(), made())].into()));
        assert_eq!(State::of(plans(Some(made())), 2), State::Partial(2));
        assert_eq!(State::of(plans(None), 1), State::Partial(1));
        assert_eq!(State::of(plans(None), 0), State::Partial(1));
    }

    #[test]
    fn comments_and_blank_lines_are_no_part_of_the_text() {
        let code = "def f (n : Nat) :=\n  g \"a -- b\" n\n";
        for same in [
            "-- note\ndef f (n : Nat) :=\n  g \"a -- b\" n\n",
            "def f (n : Nat) := -- note \" é\n\n  g \"a -- b\" n   \n\n",
            "/- a /- nested -/ -- \" -/\ndef f (n : Nat) :=\n/-- doc -/\n  g \"a -- b\" n",
        ] {
            assert_eq!(plain(same), code, "{same}");
        }
    }

    #[test]
    fn everything_else_is_part_of_the_text() {
        let base = plain("def f := g 1\n  h '\"' x -- c\n");
        for other in [
            "def f := g 2\n  h '\"' x -- c\n",
            "def f := g 1\n   h '\"' x -- c\n",
            "def f := g 1 h '\"' x -- c\n",
            "def f := g 1\n  h '\"' y -- c\n",
            // The code after a comment within a line has moved.
            "def f := /- é -/ g 1\n  h '\"' x -- c\n",
        ] {
            assert_ne!(plain(other), base, "{other}");
        }
        for (a, b) in [
            ("\"x\n\n y\"", "\"x\n y\""),
            ("\"\\\" -- a\"", "\"\\\" -- b\""),
            ("r\"\\\" ++ \" -- a\"", "r\"\\\" ++ \" -- b\""),
            ("r#\"\" -- a\"#", "r#\"\" -- b\"#"),
            ("'\\\"' ++ \" -- a\"", "'\\\"' ++ \" -- b\""),
            ("x <--1", "x <--2"),
        ] {
            assert_ne!(plain(a), plain(b), "{a}");
        }
    }

    #[test]
    fn rows_lose_their_place_and_nothing_else() {
        let rows = "f abi src/Main.lean:8 26532750 1 sum(uint256[])(uint256)\n\
                    f loop src/Main.lean:14:2 f@404\nf@404 loop src/A.lean:15 f@404@426\n\
                    f says src/Main.lean:16:2 4e487b71\nf says src/Main.lean:19:2 -\n";
        let moved = rows.replace(":14:2", ":17:4").replace(":16:2", ":20:4").replace(":19:2", ":23:2").replace(":15 ", ":18 ").replace("404", "498").replace("426", "530");
        assert_eq!(placeless(rows), placeless(&moved));
        assert_ne!(placeless(rows), placeless(&rows.replace("f@404@426", "f@404@404")));
        assert_ne!(placeless(rows), placeless(&rows.replace("26532750", "26532751")));
        assert_ne!(placeless(rows), placeless(&rows.replace("sum(", "sun(")));
        // The bytes that a requirement reverts with stay.
        assert_ne!(placeless(rows), placeless(&rows.replace("4e487b71", "4e487b72")));
        assert_ne!(placeless(rows), placeless(&rows.replace(":19:2 -", ":19:2 00")));
    }
}
