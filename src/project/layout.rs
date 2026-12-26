//! `storage.lock.json` beside Statements, whose text `include_str` puts into
//! the theorem `layoutLocked`. An audit compares the compiled text with the file
//! and finds the one `storage!` of the source at that layout. A lock that no
//! theorem is about is refused.
//!
//! It takes no other `include_str` in Statements or a generated module.
use super::*;
use sha2::{Digest, Sha256};

/// From `formal/`, as `include_str` has it from Statements.
pub(super) const LOCK: &str = "../storage.lock.json";
const READS: &str = "include_str";
const FORM: &str = "theorem layoutLocked : Name.layout = include_str \"../storage.lock.json\" := rfl";

/// What the probe prints: the layout of `layoutLocked`, its text, and each
/// layout of the source.
#[derive(Deserialize)]
struct Layout {
    name: String,
    text: String,
    declared: Vec<Declared>,
}

/// A layout and where the source declares it.
#[derive(Deserialize)]
struct Declared {
    name: String,
    module: String,
    line: usize,
    column: usize,
}

/// Whether a module reads a file.
pub(super) fn reads(source: &str) -> bool {
    source.contains(READS)
}

/// The layout, by its name in the source, that Statements says the lock is, or
/// nothing where it reads no file and there is no lock. Comments count as well: where one ends is
/// not for a scan of lines to tell.
pub(super) fn stated(statements: &str, lock: &Path) -> Result<Option<String>> {
    let mut found = None;
    for (i, line) in statements.lines().enumerate().filter(|(_, line)| line.contains(READS)) {
        let name = named(line).filter(|_| found.is_none())
            .ok_or_else(|| {
                let old = if line.contains("by decide") { "\nReplace `:= by decide +kernel` with `:= rfl`." } else { "" };
                format!("Statements.lean:{}: an audit takes `{READS}` once, on a line of its own:\n  {FORM}{old}", i + 1)
            })?;
        found = Some(name);
    }
    if found.is_none() && lock.symlink_metadata().is_ok() {
        return Err(format!("there is a storage.lock.json, and Statements.lean does not say that it is the layout. Add to it:\n  {FORM}").into());
    }
    Ok(found)
}

fn named(line: &str) -> Option<String> {
    let name = line.trim_end().strip_prefix("theorem layoutLocked : ")?
        .strip_suffix(" = include_str \"../storage.lock.json\" := rfl")?;
    (name.ends_with(".layout") && name.split('.').all(valid_name)).then(|| name.to_owned())
}

/// Refuse a generated module that reads a file.
pub(super) fn reads_nothing(path: &Path, source: &str) -> Result<()> {
    match source.lines().position(|line| line.contains(READS)) {
        Some(i) => Err(format!("{}:{}: a generated module has no `{READS}`", path.display(), i + 1).into()),
        None => Ok(()),
    }
}

/// Compare what the probe says of `stated` with the lock and the source. Returns
/// a line for the report. Called in `formal/`.
pub(super) fn check(stated: &str, report: &str) -> Result<String> {
    let line = report.lines().rev().find_map(|line| line.strip_prefix("Tx layout ")).ok_or("missing report on layoutLocked")?;
    let layout: Layout = serde_json::from_str(line)?;
    let name = &layout.name;
    if !within(name, stated) {
        return Err(format!("the compiled layoutLocked is about {name} and Statements.lean says {stated}. Run tarn build --proof-only").into());
    }
    // The storage of the contract is the one there is.
    let mut storages = vec![];
    for Declared { name: own, module, line, column } in &layout.declared {
        let path = audit::module_path(module);
        let source = fs::read_to_string(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        if declared(own, *line, *column, &source) {
            storages.push((path, *line, own));
        }
    }
    if !storages.iter().any(|(.., own)| *own == name) {
        return Err(format!("{name} is not of a `storage!` in Main or what it imports").into());
    }
    if storages.len() > 1 {
        storages.sort();
        let places: Vec<_> = storages.iter().map(|(path, line, own)| format!("{own} at {}:{line}", path.display())).collect();
        return Err(format!("storage.lock.json is of one `storage!`, and Main has {}: {}", places.len(), places.join(", ")).into());
    }
    let lock = fs::read(LOCK).map_err(|e| format!("cannot read storage.lock.json: {e}"))?;
    if lock != layout.text.as_bytes() {
        let at = lock.iter().zip(layout.text.as_bytes()).take_while(|(a, b)| a == b).count();
        return Err(format!("storage.lock.json is not {name}, from byte {at}. Restore the file, or change it with the source").into());
    }
    Ok(format!("storage.lock.json is {name} · SHA-256 {:x}", Sha256::digest(&lock)))
}

/// Whether `name` is `short` in some namespace.
fn within(name: &str, short: &str) -> bool {
    name.strip_suffix(short).is_some_and(|space| space.is_empty() || space.ends_with('.'))
}

/// Whether the declaration of `layout` in `source` is a `storage!`. Lean
/// counts lines from 1 and columns from 0, in characters.
fn declared(layout: &str, line: usize, column: usize, source: &str) -> bool {
    let text = || {
        let rest = source.split_inclusive('\n').skip(line.checked_sub(1)?).collect::<String>();
        let rest = rest.chars().skip(column).collect::<String>();
        let rest = rest.strip_prefix("storage!")?;
        rest.starts_with(char::is_whitespace).then(|| rest.split_whitespace().next().map(str::to_owned))?
    };
    text().is_some_and(|name| within(layout, &format!("{}.layout", name.trim_end_matches('{'))))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn statements_reads_the_lock_in_one_form_alone() {
        let good = "theorem layoutLocked : Safe.Vault.layout = include_str \"../storage.lock.json\" := rfl";
        let other = good.replace("storage.lock", "other");
        let none = Path::new("/nonexistent/storage.lock.json");
        let decided = good.replace("rfl", "by decide +kernel");
        let named = good.replace("layoutLocked", "locked");

        assert_eq!(stated(&format!("import Main\n\n{good}\n"), none).unwrap().unwrap(), "Safe.Vault.layout");
        assert_eq!(stated("import Main\n", none).unwrap(), None);
        assert!(stated("import Main\n", Path::new("Cargo.toml")).unwrap_err().to_string().contains("does not say that it is the layout"));
        assert!(stated(&decided, none).unwrap_err().to_string().contains("Replace `:= by decide +kernel` with `:= rfl`"));
        for bad in [&other, &decided, &named, &format!("  {good}"), &format!("{good}\n{good}"), &format!("{good}\n-- {READS}"),
            &format!("{good} -- {good}"), &format!("def x := s!\"{{{READS} \"a\"}}\""), &good.replace("Safe.Vault.layout", "f Vault.layout")] {
            let why = stated(bad, none).unwrap_err().to_string();
            assert!(why.contains("an audit takes `include_str` once"), "{bad}: {why}");
        }
        assert!(reads_nothing(Path::new("Witness.lean"), "def code := 1\n").is_ok());
        assert!(reads_nothing(Path::new("Witness.lean"), &format!("\n{other}")).unwrap_err().to_string().starts_with("Witness.lean:2: "));
    }

    #[test]
    fn a_layout_is_of_the_storage_at_its_place() {
        let source = "namespace Safe\nstorage! Vault {\n  a : U256 }\ndef Other.layout := \"\"\nopen A in storage! B{ a : U256 }\n";

        assert!(declared("Safe.Vault.layout", 2, 0, source));
        assert!(declared("Safe.B.layout", 5, 10, source));
        for (name, line, column) in [("Safe.Other.layout", 4, 0), ("Safe.Other.layout", 2, 0), ("Safe.TheVault.layout", 2, 0),
            ("Safe.Vault.layout", 2, 1), ("Safe.Vault.layout", 0, 0), ("Safe.Vault.layout", 9, 0)] {
            assert!(!declared(name, line, column, source), "{name} {line}:{column}");
        }
    }
}
