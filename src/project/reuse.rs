//! The outcome of a search, kept under what the search read: the graph, the
//! frames and the ABI of the export, the settings and the library. After an
//! edit that leaves those as they were, a comment say, the export runs again
//! and no trial does. An outcome holds no line numbers: the spans are written
//! anew from the current export. No proof is kept here.
use super::*;
use std::collections::{BTreeMap, HashMap};
use std::sync::Mutex;

/// What the exports other than the plain one gave, by plan.
pub(super) type Plans = Mutex<BTreeMap<String, String>>;

const REFUSED: &str = "refused";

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

/// What an export of `plan` gave: the digest of its files, or a refusal.
fn outcome(result: Result<String>) -> String {
    result
        .and_then(|module| {
            let mut key = cache::Key::default();
            add_export(&mut key, &module)?;
            Ok(key.digest())
        })
        .unwrap_or_else(|_| REFUSED.into())
}

/// Note what a search was given beside the plain export.
pub(super) fn note(plans: &Plans, plan: &ExportPlan, result: &Result<String>) {
    let result = result.as_ref().map(Clone::clone).map_err(|_| REFUSED.into());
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
    plans: BTreeMap<String, String>,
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
            outcome(now) == *then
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
    pub fn save(&self, p: &Project, plans: BTreeMap<String, String>) -> Result<()> {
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
