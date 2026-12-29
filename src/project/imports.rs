//! The modules that a build will load, found before it runs. Lake compiles a
//! file against the objects of what it imports, and what is in those acts at
//! once. So an audit follows the imports of the sources first and refuses one
//! that leads to a module it does not scan or know.
//!
//! Lean lists the imports of a file with the parser that Lake uses, and loads
//! none of them. What a build has loaded is compared once more after it
//! (`audit::reached`).
use super::*;
use std::{collections::{BTreeMap, BTreeSet}, io::Write, process::Stdio};

/// The toolchain's own modules, which are in no package.
const CORE: [&str; 3] = ["Init", "Std", "Lean"];

#[derive(Deserialize)]
struct Listed {
    imports: Vec<File>,
}

#[derive(Deserialize)]
struct File {
    result: Option<Header>,
    #[serde(default)]
    errors: Vec<String>,
}

#[derive(Deserialize)]
struct Header {
    imports: Vec<Import>,
}

#[derive(Deserialize)]
struct Import {
    module: String,
}

/// Check that the modules `roots` lead to files of the project, of the Tarn
/// `library`, of `others` and of the toolchain alone, and that Lake in the
/// package `dir` compiles those very files. Returns their names. Called in
/// `formal/`.
pub(super) fn check(roots: &[&str], library: &Path, others: &[audit::Other], dir: &Path) -> Result<Vec<String>> {
    let known = known(library, others)?;
    let found = reached(roots, &known, &listed(&known)?)?;
    // A package could have a module under a name of the toolchain, and an
    // object without a source answers as well.
    let toolchain = String::from_utf8(run_command(Command::new("lean").arg("--print-prefix"))?)?;
    let toolchain = Path::new(toolchain.trim()).canonicalize()?;
    for variable in ["LEAN_SRC_PATH", "LEAN_PATH"] {
        closure::refuse_shadows(&origin::search_path(dir, variable)?, &toolchain)?;
    }
    origin::check(dir, &found)?;
    Ok(found.into_iter().map(|(name, _)| name).collect())
}

/// The file of each module that may be imported.
fn known(library: &Path, others: &[audit::Other]) -> Result<BTreeMap<String, PathBuf>> {
    let mut known = BTreeMap::new();
    let mut add = |root: &Path, files: Vec<PathBuf>| -> Result<()> {
        for path in files {
            let stem = path.strip_prefix(root)?.with_extension("");
            let name = stem.iter().map(|part| part.to_string_lossy()).collect::<Vec<_>>().join(".");
            known.insert(name, path);
        }
        Ok(())
    };
    let here = env::current_dir()?.canonicalize()?;
    let own = lean_sources(Path::new("."))?.into_iter().map(|path| Ok(here.join(path.strip_prefix(".")?)));
    add(&here, own.collect::<Result<_>>()?)?;
    let library = library.canonicalize()?;
    for (root, first) in [(&*library, "Tarn")].into_iter().chain(others.iter().map(|o| (&*o.sources, o.first))) {
        let mut files = if root.join(first).is_dir() { lean_sources(&root.join(first))? } else { vec![] };
        files.extend(Some(root.join(first).with_extension("lean")).filter(|path| path.is_file()));
        add(root, files)?;
    }
    Ok(known)
}

/// The modules of the project and what each imports, for what is decided
/// before `check`, or where a file that does not compile is no error.
pub(super) struct Own {
    files: BTreeMap<String, PathBuf>,
    imports: BTreeMap<String, File>,
}

impl Own {
    /// Called in `formal/`.
    pub(super) fn read() -> Result<Self> {
        let files: BTreeMap<_, _> = lean_sources(Path::new("."))?.into_iter().map(|path| {
            let stem = path.with_extension("");
            let parts: Vec<_> = stem.iter().map(|part| part.to_string_lossy()).filter(|part| part != ".").collect();
            (parts.join("."), path)
        }).collect();
        let imports = listed(&files)?.into_iter().map(|(name, file)| (name.to_owned(), file)).collect();
        Ok(Self { files, imports })
    }

    pub(super) fn has(&self, name: &str) -> bool {
        self.files.contains_key(name)
    }

    /// The module `name` and those whose names begin with it, in any case of
    /// its letters: a file system may take two for one.
    pub(super) fn under(&self, name: &str) -> Vec<String> {
        let within = |own: &str| own.split_at_checked(name.len()).is_some_and(|(first, rest)| first.eq_ignore_ascii_case(name) && (rest.is_empty() || rest.starts_with('.')));
        self.files.keys().filter(|own| within(own)).cloned().collect()
    }

    pub(super) fn reaches(&self, roots: &[&str], modules: &[String]) -> bool {
        self.reached(roots).keys().any(|name| modules.iter().any(|module| module == name))
    }

    /// The modules that `roots` lead to, each with its file. Where that is not
    /// certain it is all of them: at worst something is compiled again. So it
    /// is if Lean cannot list the imports of one, and where a name is not ASCII,
    /// as one in « » is not: such a part may hold a dot, and a file system may
    /// take two spellings of a letter for one. It may do so with two cases too.
    pub(super) fn reached(&self, roots: &[&str]) -> BTreeMap<&str, &PathBuf> {
        let mut found = BTreeMap::new();
        let mut work: Vec<_> = roots.iter().map(|&root| root.to_owned()).collect();
        while let Some(name) = work.pop() {
            if !name.is_ascii() {
                return self.all();
            }
            for (own, path) in self.files.iter().filter(|(own, _)| own.eq_ignore_ascii_case(&name)) {
                if found.insert(&**own, path).is_some() {
                    continue;
                }
                let file = &self.imports[own];
                let Some(header) = file.result.as_ref().filter(|_| file.errors.is_empty()) else { return self.all() };
                work.extend(header.imports.iter().map(|import| import.module.clone()));
            }
        }
        found
    }

    fn all(&self) -> BTreeMap<&str, &PathBuf> {
        self.files.iter().map(|(name, path)| (&**name, path)).collect()
    }
}

/// What each file imports, or why Lean cannot say.
fn listed(known: &BTreeMap<String, PathBuf>) -> Result<BTreeMap<&str, File>> {
    if known.is_empty() {
        return Ok(BTreeMap::new());
    }
    let mut child = Command::new("lean").args(["--deps-json", "--stdin"])
        .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().map_err(|e| format!("cannot run lean: {e}"))?;
    let files: Vec<_> = known.values().map(|path| path.to_str().filter(|path| !path.contains('\n')).ok_or("a source path that Lean cannot read"))
        .collect::<std::result::Result<_, _>>()?;
    // Lean answers after the last line, so neither side waits for the other.
    child.stdin.take().ok_or("lean has no standard input")?.write_all((files.join("\n") + "\n").as_bytes())?;
    let out = child.wait_with_output()?;
    let listed: Listed = serde_json::from_slice(&out.stdout).map_err(|e| format!("lean did not list the imports: {e}"))?;
    if !out.status.success() || listed.imports.len() != known.len() {
        return Err(format!("lean listed the imports of {} files for {}", listed.imports.len(), known.len()).into());
    }
    Ok(known.keys().map(String::as_str).zip(listed.imports).collect())
}

/// The modules below `roots`, each with its file.
fn reached(roots: &[&str], known: &BTreeMap<String, PathBuf>, listed: &BTreeMap<&str, File>) -> Result<Vec<(String, PathBuf)>> {
    let mut found = BTreeMap::new();
    for root in roots {
        let mut seen = BTreeSet::new();
        let mut work = vec![((*root).to_owned(), None)];
        while let Some((name, from)) = work.pop() {
            if CORE.contains(&name.split('.').next().unwrap_or_default()) || !seen.insert(name.clone()) {
                continue;
            }
            let Some(path) = known.get(&name) else {
                return Err(match from {
                    None => format!("there is no source of module {root}"),
                    Some(from) => format!("unscanned external import {name} in {root}: {from} has it, and it is no module of the project, of Tarn or of Lean. Nothing was compiled"),
                }.into());
            };
            let file = &listed[&*name];
            let header = file.result.as_ref().filter(|_| file.errors.is_empty()).ok_or_else(|| file.errors.join("\n"))?;
            work.extend(header.imports.iter().map(|i| (i.module.clone(), Some(path.display().to_string()))));
            found.insert(name, path.clone());
        }
    }
    Ok(found.into_iter().collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn importing(names: &[&str]) -> File {
        File { result: Some(Header { imports: names.iter().map(|m| Import { module: (*m).into() }).collect() }), errors: vec![] }
    }

    #[test]
    fn a_build_needs_what_main_and_statements_import_and_no_spec() {
        let own = |late: File| {
            let files = [
                ("Main", importing(&["Init", "Tarn.Tx.Dispatch", "Lib.Bank"])),
                ("Statements", importing(&["Main", "Safe.Witness", "late"])),
                ("Spec", importing(&["Statements", "SpecLemmas"])),
                ("SpecLemmas", importing(&[])),
                ("Lib.Bank", importing(&["Lib.Deep"])),
                ("Lib.Deep", importing(&["Lib.Bank"])),
                ("Late", late),
                ("Odd-name", importing(&[])),
                ("Safe.Witness", importing(&["Main"])),
            ];
            let paths = files.iter().map(|(name, _)| (name.to_string(), PathBuf::from(name))).collect();
            Own { files: paths, imports: files.into_iter().map(|(name, file)| (name.to_owned(), file)).collect() }
        };
        let kept = ["Statements".to_owned(), "Safe.Witness".to_owned()];
        let plain = own(importing(&[]));

        let read: Vec<_> = plain.reached(&["Main", "Statements"]).into_keys().collect();
        assert_eq!(read, ["Late", "Lib.Bank", "Lib.Deep", "Main", "Safe.Witness", "Statements"]);
        assert!(!plain.reaches(&["Main"], &kept) && plain.reaches(&["Spec"], &kept) && plain.reaches(&["STATEMENTS"], &kept));
        assert!(!plain.reaches(&["Tarn.Tx.Dispatch"], &kept) && plain.has("Late") && !plain.has("late"));
        assert_eq!(own(importing(&["Spec"])).reached(&["Statements"]).len(), 8);
        // Where it cannot tell it says all.
        for name in ["É", "«Odd-name»", "«Safe.Witness»", "Lib.«Deep.er»"] {
            assert_eq!(own(importing(&[name])).reached(&["Late"]).len(), 9, "{name}");
        }
        assert_eq!(own(File { result: None, errors: vec!["no header".into()] }).reached(&["Late"]).len(), 9);
    }

    #[test]
    fn an_import_leads_to_a_known_module_or_is_refused() {
        let known: BTreeMap<_, _> = ["Main", "Spec", "Helper", "Tarn.Tx.Dispatch"].map(|name| (name.to_owned(), PathBuf::from(name))).into();
        let of = |main: &[&str], helper: &str| {
            let listed = [("Main", importing(main)), ("Spec", importing(&["Support"])), ("Helper", importing(&[helper])), ("Tarn.Tx.Dispatch", importing(&["Lean", "Init"]))].into();
            reached(&["Main"], &known, &listed).map(|found| found.into_iter().map(|f| f.0).collect::<Vec<_>>()).map_err(|e| e.to_string())
        };

        // What the roots do not reach may import what it wants.
        assert_eq!(of(&["Tarn.Tx.Dispatch", "Helper"], "Std.Data.HashMap").unwrap(), ["Helper", "Main", "Tarn.Tx.Dispatch"]);
        assert_eq!(of(&["Helper"], "Main").unwrap(), ["Helper", "Main"]);
        for name in ["Support", "Tarn.Evil", "Tarn", "Leaning", "main", "Lake"] {
            let error = of(&["Helper"], name).unwrap_err();
            assert!(error.contains(&format!("unscanned external import {name} in Main: Helper has it")), "{error}");
        }
    }
}
