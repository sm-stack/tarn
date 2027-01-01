//! `audit --claim`: what a theorem says and what its proof rests on.
//!
//! Several theorems in one command share what comes before their reports: the
//! objects of the project are removed once and rebuilt in dependency order. Nothing of
//! that lasts until the next command, which cannot know who wrote the objects
//! that it finds. Each theorem is judged by itself, and one that fails fails
//! the command.
//!
//! The first section sums up what a reader has to grant: the premises, the
//! code they give an account, the fork and the axioms. All but the price of a
//! byte is read from the compiled theorem and not from a source or a manifest.
//!
//! The second one is for a person too. It lists every definition that the
//! statement reaches, so that none can hide behind another, and marks those
//! that no pin covers. Between them stand the pinned definitions of the words
//! that a claim is made with, as their files have them, so that `OnSuccess` is
//! read with what it says and leaves open. The last one is judged: an axiom
//! outside the allowed set is an error. Under a compiler claim or
//! `--strict-axioms` so is an edited statement pin or imported frontend
//! extension, a library definition in the statement that no pin covers,
//! and another toolchain than the library's. No section replays a proof, as a
//! plain `audit` does.
use super::{doctor::PIN, *};
use sha2::{Digest, Sha256};
use std::{collections::{BTreeMap, BTreeSet}, fmt::Write};

const USAGE: &str = "expected audit --claim <Module.theorem> [--claim <Module.theorem> ...] [--strict-axioms] or audit --claims <Module> [--strict-axioms]";

const STRICT: &[&str] = &["propext", "Quot.sound"];
const CHOICE: &str = "Classical.choice";
/// The module whose definitions are the claims of a stateful Spec, and those of
/// other modules that say what a claim or a theorem about the bytecode means.
const CLAIMS: &str = "Tarn.Tx.Claims";
const WORDS: &[&str] = &["Tarn.EVM.Runs", "Tarn.EVM.RunsBundle", "Tarn.Tx.Run.wp", "Tarn.Tx.Resolved", "Tarn.Tx.Preserves", "Tarn.Tx.Leaves", "Tarn.Tx.Locked", "Tarn.Tx.Reentered"];
/// The module of the EVM that a theorem about the bytecode is about, and that
/// of the same machine for a router with facets.
const MACHINE: &str = "Tarn.Machine";
const BUNDLE: &str = "Tarn.Tx.Bundle";
/// What says that bytecode runs as a tree says, each with its module: from the
/// start of a call, and from any state. The first two are made of the others.
const CALLS: [(&str, &str, &str); 2] = [
    ("Tarn.EVM.Runs", MACHINE, "a run of the model, which has no gas and names no fork"),
    ("Tarn.EVM.RunsBundle", BUNDLE, "a run of a router and the facets it enters in the model, which has no gas and names no fork"),
];
const STATES: [(&str, &str, &str); 2] = [
    ("Tarn.EVM.From", MACHINE, "a run of the model from a state that need not be the start of a call"),
    ("Tarn.EVM.Enters", BUNDLE, "a run of a router and its facets from a state that need not be the start of a call"),
];
/// The type of a fork in EthLib.
const FORK: &str = "EthLib.Base.Fork";

/// The theorems to report, in the order given.
pub(super) struct Request(Vec<Asked>);

struct Asked {
    all: bool,
    name: String,
    strict: bool,
}

/// A theorem before the build: each module that its name can begin with, with
/// the rest of the name, and the embedded Main that it is read against.
struct Placed<'a> {
    asked: &'a Asked,
    modules: Vec<(String, String)>,
}

/// What is the same for every claim of one command.
struct Setting<'a> {
    /// Where shown paths start.
    root: PathBuf,
    /// The line on the toolchain.
    active: String,
    dirs: Vec<PathBuf>,
    /// The line on the price of a byte.
    price: &'a str,
    /// Whether Lake had to compile the modules of the project again.
    cleared: bool,
}

/// None if these are the arguments of another form of audit.
pub(super) fn request(args: &[String]) -> Result<Option<Request>> {
    if !args.iter().any(|a| a == "--claim" || a == "--claims" || a == "--strict-axioms") {
        return Ok(None);
    }
    let (mut names, mut strict) = (Vec::<String>::new(), false);
    let mut all = false;
    let mut rest = args.iter();
    while let Some(arg) = rest.next() {
        match arg.as_str() {
            "--claims" if names.is_empty() => {
                all = true;
                names.push(rest.next().ok_or(USAGE)?.clone());
            }
            "--claim" if !all => {
                let name = rest.next().ok_or(USAGE)?;
                if names.contains(name) {
                    return Err(format!("--claim {name} is given twice. {USAGE}").into());
                }
                names.push(name.clone());
            }
            "--strict-axioms" if !strict => strict = true,
            _ => return Err(USAGE.into()),
        }
    }
    // Every part goes into Lean source as a string.
    if names.is_empty() || names.iter().any(|name| (!all && !name.contains('.')) || !valid_name(name)) {
        return Err(USAGE.into());
    }
    // A claim about generated code is one of the compiler's, which never
    // needs choice.
    Ok(Some(Request(names.into_iter().map(|name| Asked { all, strict: strict || compiler(&name), name }).collect())))
}

fn valid_name(name: &str) -> bool {
    name.split('.').all(|s| !s.is_empty() && s.chars().all(|c| c.is_alphanumeric() || "_'!?".contains(c)))
}

fn compiler(name: &str) -> bool {
    name.split('.').any(|s| matches!(s, "Verified" | "Created" | "Bundled"))
}

impl Asked {
    fn modules(&self, dirs: &[PathBuf]) -> Vec<(String, String)> {
        if !self.all {
            return modules(&self.name, dirs);
        }
        let file = format!("{}.lean", self.name.replace('.', "/"));
        if dirs.iter().any(|d| d.join(&file).is_file()) {
            vec![(self.name.clone(), String::new())]
        } else {
            vec![]
        }
    }
}

/// Query compiled declarations after the usual source and shadow checks.
/// Never splice a returned name into the probe before validating it.
fn public_claims(module: &str, strict: bool, foreign: Option<&str>) -> Result<Vec<Asked>> {
    write_changed(".lake/Closure.lean", &format!(
        "{}\nrun_cmd liftTermElabM (Closure.publicClaims \"{module}\".toName)\n", include_str!("Closure.lean")))?;
    let text = String::from_utf8(run_command(lake_command().args(["env", "lean", ".lake/Closure.lean"]))?)?;
    let line = text.lines().rev().find_map(|s| s.strip_prefix("PublicClaims ")).ok_or("missing theorem inventory")?;
    expand_claims(module, serde_json::from_str(line)?, strict, foreign)
}

/// An ordinary module can contain compiler claims. Apply the same pin
/// check after discovering their names as for an explicit request.
fn expand_claims(module: &str, names: Vec<String>, strict: bool, foreign: Option<&str>) -> Result<Vec<Asked>> {
    if names.is_empty() {
        return Err(format!("{module} declares no public theorems").into());
    }
    names.into_iter().map(|n| {
        if !valid_name(&n) {
            return Err(format!("cannot audit theorem name {n:?} in {module}").into());
        }
        let name = format!("{module}.{n}");
        let strict = strict || compiler(&name);
        if let Some(error) = foreign.filter(|_| strict) {
            return Err(error.to_owned().into());
        }
        Ok(Asked { all: false, strict, name })
    }).collect()
}

/// Each module that `name` can begin with and that has a source in `dirs`, with
/// the rest of the name: a theorem may or may not repeat its module's name.
fn modules(name: &str, dirs: &[PathBuf]) -> Vec<(String, String)> {
    let parts: Vec<&str> = name.split('.').collect();
    (1..parts.len()).map(|i| {
        let module = parts[..i].join(".");
        (module, parts[i..].join("."))
    }).filter(|(module, _)| {
        let file = format!("{}.lean", module.replace('.', "/"));
        dirs.iter().any(|d| d.join(&file).is_file())
    }).collect()
}

/// The rows on the machine: what the statement reaches that says bytecode runs.
fn machine(report: &Report, sources: &[Option<Source>]) -> Vec<String> {
    // The name alone says nothing: another file may define it too.
    let rows = |names: &[(&str, &str, &str)]| names.iter().filter_map(|(name, module, says)| {
        let c = report.closure.iter().find(|c| c.name == *name)?;
        let own = &report.modules[c.module].name;
        let pinned = own == module && sources[c.module].as_ref().is_some_and(|s| s.owner == Owner::Pinned);
        Some(if pinned {
            format!("reaches {name}, {says}")
        } else {
            format!("reaches a {name} of {own}, which is not the pinned {module}. Read that definition")
        })
    }).collect::<Vec<_>>();
    let found = rows(&CALLS);
    let found = if found.is_empty() { rows(&STATES) } else { found };
    if found.is_empty() {
        return vec!["does not reach Tarn.EVM.Runs or Tarn.EVM.RunsBundle: the statement is about no run of bytecode in the model".into()];
    }
    found
}

#[derive(Deserialize)]
struct Constant {
    name: String,
    kind: String,
    /// The constant that led to this one.
    via: String,
    lines: Option<(usize, usize)>,
    module: usize,
}

#[derive(Deserialize)]
struct Module {
    name: String,
    olean: PathBuf,
    core: bool,
}

/// Bytes that the statement writes as a number, `Tarn.bytesOf length number`.
#[derive(Deserialize)]
struct Literal {
    length: usize,
    /// In hexadecimal.
    number: String,
}

#[derive(Deserialize)]
struct Piece {
    text: String,
    bytes: Option<Literal>,
}

/// A premise `chain.codeAt addr = code`.
#[derive(Deserialize)]
struct Code {
    /// The address, if it is a number.
    hex: Option<String>,
    at: String,
    /// What `++` puts together.
    parts: Vec<Piece>,
}

#[derive(Deserialize)]
struct Binder {
    name: String,
    #[serde(rename = "type")]
    of: String,
    premise: bool,
    /// Whether the type says `codeAt` itself.
    names: bool,
    /// The definition under a premise that says it instead.
    opens: Option<String>,
    code: Option<Code>,
}

/// The statement up to its last arrow, and what it concludes.
#[derive(Default, Deserialize)]
struct Said {
    binders: Vec<Binder>,
    /// The constant at the head of the conclusion, and its kind.
    head: Option<(String, String)>,
    names: bool,
}

#[derive(Deserialize)]
struct Report {
    hashes: Vec<String>,
    claim: Constant,
    statement: String,
    said: Said,
    /// Each fork of EthLib that the statement is at, and what says so.
    forks: Vec<(String, String)>,
    /// The selectors of the methods in its tables that decode no argument of
    /// those that the signature has.
    undecoded: Vec<String>,
    modules: Vec<Module>,
    closure: Vec<Constant>,
    axioms: Vec<Constant>,
}

struct Source {
    /// The file as a reader finds it.
    shown: String,
    lines: usize,
    owner: Owner,
    /// The text that has the pinned hash, if there is one.
    pinned: Option<String>,
}

#[derive(Clone, Copy, PartialEq)]
enum Owner {
    /// A pin covers the file and its hash is the pinned one.
    Pinned,
    Project,
    Library,
    Edited,
    Package,
}

impl Owner {
    fn label(self) -> &'static str {
        match self {
            Self::Pinned => "pinned",
            Self::Project => "project",
            Self::Library => "Tarn, not pinned",
            Self::Edited => "Tarn, DIFFERS FROM ITS PIN",
            Self::Package => "other package",
        }
    }
}

/// The probe imports `Lean`, and Lake searches packages before the toolchain.
/// A package with a module of that name could answer in its place.
pub(super) fn refuse_shadows(dirs: &[PathBuf], toolchain: &Path) -> Result<()> {
    for dir in dirs.iter().filter(|d| !d.starts_with(toolchain)) {
        for root in ["Lean", "Init", "Std"] {
            for name in [root.to_owned(), format!("{root}.lean"), format!("{root}.olean")] {
                let path = dir.join(name);
                if path.exists() {
                    return Err(format!("{}: reserved root module name {root}, which is the toolchain's", path.display()).into());
                }
            }
        }
    }
    Ok(())
}

fn read_lines(path: &Path) -> Result<usize> {
    Ok(fs::read_to_string(path).map_err(|e| format!("cannot read {}: {e}", path.display()))?.lines().count())
}

fn pin(module: &str) -> Option<&'static pins::Pin> {
    let rel = module.strip_prefix("Tarn.")?.replace('.', "/");
    pins::all().chain(pins::TX).find(|&&(n, ..)| n == rel)
}

fn owner(module: &str, package: &Path, project: &Path, text: &[u8]) -> Owner {
    match pin(module) {
        Some(&(_, hash, _)) if format!("{:x}", Sha256::digest(text)) == hash => Owner::Pinned,
        Some(_) => Owner::Edited,
        // The root has exports but no statement definitions. Check it as
        // frontend source without adding it to the semantic pin count.
        None if module == "Tarn" && text != audit::TARN_ROOT => Owner::Edited,
        None if module == "Tarn" || module.starts_with("Tarn.") => Owner::Library,
        None if package == project => Owner::Project,
        None => Owner::Package,
    }
}

fn source(m: &Module, path: &Path, root: &Path, frontend_only: bool) -> Result<Source> {
    let stem = m.name.replace('.', "/");
    let object = Path::new(".lake/build/lib/lean").join(format!("{stem}.olean"));
    let package = m.olean.to_str().zip(object.to_str())
        .and_then(|(path, tail)| path.strip_suffix(tail))
        .map(|p| PathBuf::from(p.trim_end_matches('/')))
        .ok_or_else(|| format!("unexpected object path for {}: {}", m.name, m.olean.display()))?;
    let text = fs::read_to_string(path)?;
    let mut owner = owner(&m.name, &package, &env::current_dir()?.canonicalize()?, text.as_bytes());
    if frontend_only && owner == Owner::Edited && source::unpinned(path, &text).is_ok() {
        owner = Owner::Library;
    }
    let pinned = (owner == Owner::Pinned).then_some(text);
    let lines = read_lines(path)?;
    let path = path.to_owned();
    let base = if m.name == "Tarn" || m.name.starts_with("Tarn.") { &package } else { root };
    let shown = path.strip_prefix(base).unwrap_or(&path).display().to_string();
    Ok(Source { shown, lines, owner, pinned })
}

/// `file:first-last`, or why there is none.
fn place(c: &Constant, s: &Source) -> String {
    let Some((a, b)) = c.lines else {
        return format!("{} (no line of its own)", s.shown);
    };
    let shown = &s.shown;
    if a == b { format!("{shown}:{a}") } else { format!("{shown}:{a}-{b}") }
}

/// How many lines the constants stand on together.
fn covered(rows: &[&Constant]) -> usize {
    rows.iter().filter_map(|c| c.lines).flat_map(|(a, b)| a..=b).collect::<BTreeSet<_>>().len()
}

/// A part of an inductive type that is listed itself.
fn part(c: &Constant) -> bool {
    matches!(c.kind.as_str(), "constructor" | "recursor" | "projection")
}

fn wrapped(out: &mut String, indent: &str, names: impl Iterator<Item = String>) {
    let mut width = 0;
    for name in names {
        if width == 0 || width + name.len() + 2 > 96 {
            out.push_str(if width == 0 { indent } else { "\n" });
            if width != 0 {
                out.push_str(indent);
            }
            width = indent.len();
        } else {
            out.push_str("  ");
            width += 2;
        }
        width += name.len();
        out.push_str(&name);
    }
    if width != 0 {
        out.push('\n');
    }
}

/// The line on the price of a byte. No theorem has a price in it.
pub(super) fn price(fork: &str, gas: u64, from: &str) -> String {
    format!("{fork}, {gas} gas for a deployed byte ({from}). It ranks layouts and is no part of the claim")
}

impl Piece {
    fn shown(&self) -> String {
        let Some(Literal { length, number }) = &self.bytes else { return self.text.clone() };
        // As `bytesOf` does: the low bytes of the number, zeros in front.
        let digits = format!("{number:0>width$}", width = 2 * length);
        let code = bytes(&digits[digits.len() - 2 * length..]).expect("hexadecimal digits");
        format!("{} ({length} bytes, SHA-256 {:x})", self.text, Sha256::digest(code))
    }
}

/// One line of at most `most` characters.
fn brief(text: &str, most: usize) -> String {
    let line = text.split_whitespace().collect::<Vec<_>>().join(" ");
    match line.char_indices().nth(most) {
        Some((at, _)) => format!("{} ... ({} characters)", &line[..at], line.chars().count()),
        None => line,
    }
}

/// The lines `a` to `b` of a file, counted from 1, if that is a range.
fn cut(text: &str, (a, b): (usize, usize)) -> Option<Vec<&str>> {
    (0 < a && a <= b).then(|| text.lines().skip(a - 1).take(b - a + 1).collect())
}

/// The words of a claim that the statement reaches, nearest first, each with
/// its lines in a file that has the pinned hash. A definition of the same name
/// elsewhere, or in an edited file, is none of them: the closure warns of it.
fn words<'a>(report: &'a Report, sources: &'a [Option<Source>]) -> Vec<(&'a Constant, &'a Source, Vec<&'a str>)> {
    report.closure.iter().filter(|c| !part(c) && (report.modules[c.module].name == CLAIMS || WORDS.contains(&&*c.name))).filter_map(|c| {
        let source = sources[c.module].as_ref()?;
        Some((c, source, cut(source.pinned.as_ref()?, c.lines?)?))
    }).collect()
}

fn meanings(words: &[(&Constant, &Source, Vec<&str>)]) -> String {
    if words.is_empty() {
        return String::new();
    }
    let mut out = String::from("definitions (what the words of the claim mean, from files with the pinned hash)\n");
    for (c, source, text) in words {
        writeln!(out, "  {}  {}", c.name, place(c, source)).unwrap();
        for line in text {
            writeln!(out, "  | {line}").unwrap();
        }
    }
    out.push('\n');
    out
}

/// `opened` has the definitions that the report shows below.
fn assumptions(report: &Report, sources: &[Option<Source>], price: &str, opened: &[&str]) -> String {
    let mut out = String::from("assumptions (what a reader grants, from the type of the compiled theorem)\n");
    let mut row = |head: &str, text: &str| writeln!(out, "  {head:<11} {text}").unwrap();
    let said = &report.said;
    for b in &said.binders {
        row(if b.premise { "premise" } else { "for every" }, &format!("{} : {}", b.name, brief(&b.of, 160)));
    }
    row("concludes", &match &said.head {
        None => "a term with no constant at its head".into(),
        Some((name, kind)) if matches!(kind.as_str(), "inductive" | "structure" | "class") => name.clone(),
        Some((name, kind)) if opened.contains(&&**name) => format!("{name}, a definition ({kind}) that is shown below"),
        // It may hold premises of its own.
        Some((name, kind)) => format!("{name}, a definition ({kind}) that is not opened here. Read it"),
    });

    let mut known = false;
    for b in said.binders.iter().filter(|b| b.names || b.opens.is_some()) {
        known = true;
        let text = match (&b.code, &b.opens) {
            (Some(c), _) => {
                let at = c.hex.as_ref().map_or_else(|| c.at.clone(), |hex| format!("0x{hex:0>40}"));
                let parts: Vec<_> = c.parts.iter().map(Piece::shown).collect();
                format!("at {at}: {}, by {}", parts.join(" ++ "), b.name)
            }
            (None, Some(by)) => format!("{} says something of codeAt in {by}. Read that definition", b.name),
            (None, None) => format!("{} says something else of codeAt than one code at one address. Read it", b.name),
        };
        row("code", &text);
    }
    if said.names {
        row("code", "the conclusion says something of codeAt itself. Read it");
    } else if !known {
        row("code", "no premise says anything of codeAt");
    }

    let reached = |name: &str| report.closure.iter().any(|c| c.name == name);
    for text in machine(report, sources) {
        row("machine", &text);
    }
    // `invoked` is the handler applied to decoded arguments, in `encodedCall`.
    if reached("Tarn.Tx.External.invoked") && !report.undecoded.is_empty() {
        let methods: Vec<_> = report.undecoded.iter().map(|hex| format!("0x{hex:0>8}")).collect();
        row("arguments", &format!("{}: none decoded. The statement says nothing of those that the signature has", methods.join(", ")));
    }
    for (fork, by) in &report.forks {
        let title = if fork == "fusaka" { " (Osaka)" } else { "" };
        // A definition may be at a fork, or name one from which a rule holds.
        let whose = if *by == report.claim.name { "given by the statement itself".into() } else { format!("named by {by}, a definition under the statement") };
        row("fork", &format!("{fork}{title} of EthLib, {whose}"));
    }
    let any: Vec<_> = said.binders.iter().filter(|b| b.of == FORK).map(|b| &*b.name).collect();
    if !any.is_empty() {
        row("fork", &format!("any of EthLib that the premises allow: {}", any.join(", ")));
    } else if report.forks.is_empty() {
        row("fork", if reached(FORK) { "none given, though the statement reaches the forks of EthLib" } else { "none: the statement reaches no fork of EthLib" });
    }
    row("price fork", price);

    let order = |c: &&Constant| STRICT.iter().chain([&CHOICE]).position(|n| *n == c.name).unwrap_or(usize::MAX);
    let mut names: Vec<_> = report.axioms.iter().collect();
    names.sort_by_key(order);
    row("axioms", &format!("[{}]", names.iter().map(|c| &*c.name).collect::<Vec<_>>().join(", ")));
    out.push_str("  A premise inside a definition is not listed here. The closure has every definition.\n");
    out
}

fn closure(report: &Report, sources: &[Option<Source>]) -> String {
    let mut out = String::from("closure (what the statement says: its type, every definition and instance under it, no proof)\n");
    for line in report.statement.lines() {
        writeln!(out, "  | {line}").unwrap();
    }
    let rows = |i: usize| report.closure.iter().filter(move |c| c.module == i).collect::<Vec<_>>();
    let used: Vec<usize> = (0..report.modules.len()).filter(|&i| report.closure.iter().any(|c| c.module == i)).collect();
    // Only the type's transitive dependencies belong in the reading list.
    // An import used solely during elaboration still gets checked below.
    let reached = used.iter().filter_map(|&i| {
        let name = &report.modules[i].name;
        let &(_, _, role) = pin(name)?;
        (sources[i].as_ref()?.owner == Owner::Pinned).then_some((name, role))
    }).collect::<Vec<_>>();
    out.push_str("  Pin roles for this statement. Read every reached definition, even in integrity-only files.\n");
    for (roles, title) in audit::GROUPS {
        let names = reached.iter().filter(|(_, role)| roles.contains(role));
        writeln!(out, "  {title} · modules reached: {}", names.clone().count()).unwrap();
        wrapped(&mut out, "    ", names.map(|(name, _)| (*name).clone()));
    }
    // A pin can establish integrity without scanning the definition. Count
    // only constants in the statement, not helpers imported for elaboration.
    let mut hash_only = Vec::new();
    for c in report.closure.iter().filter(|c| !part(c)) {
        let Some(s) = &sources[c.module] else { continue };
        if s.owner == Owner::Pinned && matches!(pin(&report.modules[c.module].name), Some((_, _, pins::Role::HashOnly))) {
            hash_only.push((c, s));
        }
    }
    if hash_only.is_empty() {
        out.push_str("  No constant of the statement is in a hash-only module.\n");
    } else {
        writeln!(out, "  Constants of the statement in hash-only modules: {}", hash_only.len()).unwrap();
        for (c, s) in hash_only {
            writeln!(out, "    {} {}  {}  via {}", c.kind, c.name, place(c, s), c.via).unwrap();
        }
    }
    out.push_str("  Modules to read. `reached` counts the lines of the constants listed.\n");
    out.push_str("     lines  reached  constants  module\n");
    for &i in &used {
        let Some(s) = &sources[i] else { continue };
        let all = rows(i);
        let name = &report.modules[i].name;
        writeln!(out, "    {:>6}  {:>7}  {:>9}  {name}  [{}]", s.lines, covered(&all), all.len(), s.owner.label()).unwrap();
        if s.owner == Owner::Pinned {
            wrapped(&mut out, "      ", all.iter().filter(|c| !part(c) && c.lines.is_some()).map(|c| c.name.clone()));
        }
    }
    let toolchain: Vec<_> = used.iter().filter(|&&i| sources[i].is_none()).map(|&i| (rows(i).len(), &report.modules[i].name)).collect();
    writeln!(out, "  Lean toolchain: {} constants in {} modules", toolchain.iter().map(|t| t.0).sum::<usize>(), toolchain.len()).unwrap();
    wrapped(&mut out, "    ", toolchain.iter().map(|(n, name)| format!("{name} {n}")));

    let loose: Vec<_> = report.closure.iter()
        .filter_map(|c| sources[c.module].as_ref().filter(|s| s.owner != Owner::Pinned).map(|s| (c, s)))
        .filter(|(c, _)| !part(c))
        .collect();
    if loose.is_empty() {
        out.push_str("  Every constant is Lean's or in a pinned module.\n");
    } else {
        writeln!(out, "  WARNING: {} constants of the statement are in no pinned module. Read each one:", loose.len()).unwrap();
        for (c, s) in loose {
            writeln!(out, "    {} {}  {}  via {}", c.kind, c.name, place(c, s), c.via).unwrap();
        }
    }
    for c in report.closure.iter().filter(|c| c.kind == "opaque" || c.kind == "axiom") {
        let mark = if report.modules[c.module].core { "Note" } else { "WARNING" };
        writeln!(out, "  {mark}: {} {} of {} does not unfold, via {}", c.kind, c.name, report.modules[c.module].name, c.via).unwrap();
    }
    out
}

/// Tx.Tree supplies the common call and state types even for pure entries.
/// Only a reference from the statement can add transaction semantics.
fn reads_transactions(report: &Report) -> bool {
    report.closure.iter().any(|c| {
        let module = &report.modules[c.module].name;
        module.starts_with("Tarn.Tx.") && module != "Tarn.Tx.Tree"
    })
}

fn base_module(module: &str) -> bool {
    let Some(rel) = module.strip_prefix("Tarn.") else { return false };
    let stem = rel.replace('.', "/");
    pins::all().any(|&(name, ..)| name == stem)
}

/// Keep frontend integrity failures separate from the semantic reading list.
fn imported(report: &Report, sources: &[Option<Source>]) -> (String, Option<String>) {
    let named = |owner| report.modules.iter().zip(sources)
        .filter(|(_, s)| s.as_ref().is_some_and(|s| s.owner == owner))
        .map(|(m, _)| m.name.as_str())
        .collect::<Vec<_>>();
    let (mut same, edited) = (named(Owner::Pinned), named(Owner::Edited));
    if !reads_transactions(report) {
        same.retain(|module| base_module(module));
    }

    let mut out = format!("imports (macros and elaborators act without a constant above)\n  {} pinned modules have the pinned bytes\n", same.len());
    wrapped(&mut out, "    ", same.iter().map(|name| (*name).to_string()));
    for name in &edited {
        writeln!(out, "  {name}  DIFFERS FROM ITS PIN").unwrap();
    }
    let error = (!edited.is_empty()).then(|| format!("{} imports modules that differ from their pins: {}", report.claim.name, edited.join(", ")));
    (out, error)
}

/// A strict claim is read against the pins, so what it says may use nothing of
/// the library that has none. A proof may: only the statement is looked at.
fn loose(report: &Report, sources: &[Option<Source>]) -> Option<String> {
    let names: BTreeSet<_> = report.closure.iter()
        .filter(|c| sources[c.module].as_ref().is_some_and(|s| s.owner == Owner::Library))
        .map(|c| report.modules[c.module].name.as_str())
        .collect();
    let names: Vec<_> = names.into_iter().collect();
    (!names.is_empty()).then(|| format!("{} says something with modules of Tarn that no pin covers: {}", report.claim.name, names.join(", ")))
}

/// The report's line on the toolchain and, if it is not the library's, the
/// error. `version` is what the active `lean --version` prints, and `file` the
/// text of the package's lean-toolchain. An override of elan shows only in the
/// first and a fork of the same version only in the second.
fn toolchain(version: &str, file: Option<&str>) -> (String, Option<String>) {
    let pin = PIN.trim();
    let number = |s: &str| s.split_whitespace().nth(2).map(|v| v.trim_end_matches(',').to_owned());
    let named = file.map_or("no lean-toolchain", str::trim);
    let same = named == pin && number(version).as_deref() == pin.rsplit(":v").next();
    let shown = format!("{}, {named}", version.trim());
    let label = if same { "pinned".into() } else { format!("DIFFERS FROM THE PIN {pin}") };
    let error = (!same).then(|| format!("the active toolchain is not the pinned {pin}: {shown}"));
    (format!("Toolchain {shown}  [{label}]"), error)
}

/// The section and, if the proof rests on more than is allowed, the error.
fn axioms(report: &Report, strict: bool) -> (String, Option<String>) {
    let mut out = String::from("axioms (what the proof rests on: every proof under it is entered)\n");
    let mut bad = vec![];
    for c in &report.axioms {
        let module = &report.modules[c.module];
        let known = module.core && (STRICT.contains(&&*c.name) || c.name == CHOICE);
        let why = if known && (!strict || c.name != CHOICE) {
            "allowed"
        } else if known {
            "REFUSED: not in a compiler claim or under --strict-axioms"
        } else if c.name == "sorryAx" {
            "REFUSED: a proof is missing"
        } else if c.name.starts_with("Lean.ofReduce") || c.name == "Lean.trustCompiler" || c.name.contains("._native.") {
            "REFUSED: trusts compiled code"
        } else {
            "REFUSED: an added axiom"
        };
        writeln!(out, "  {}  {why}  {} via {}", c.name, module.name, c.via).unwrap();
        if why != "allowed" {
            bad.push(c.name.clone());
        }
    }
    if report.axioms.is_empty() {
        out.push_str("  none\n");
    }
    let choice = report.axioms.iter().any(|c| c.name == CHOICE);
    writeln!(out, "  {CHOICE} is {}used", if choice { "" } else { "not " }).unwrap();
    writeln!(out, "  Allowed here: [{}{}]", STRICT.join(", "), if strict { String::new() } else { format!(", {CHOICE}") }).unwrap();
    let error = (!bad.is_empty()).then(|| format!("{} rests on axioms that are not allowed: {}", report.claim.name, bad.join(", ")));
    (out, error)
}

impl Request {
    /// Paths in the report are relative to the package root.
    /// A project whose objects were cleared supplies its witness module so
    /// Lake can compile the independent proof parts in bounded batches.
    fn run(&self, root: &Path, price: &str, witness: Option<&str>) -> Result<()> {
        let cleared = witness.is_some();
        // elan takes the nearest one, and fetches and runs what it names.
        let here = env::current_dir()?;
        let named = here.ancestors().find(|d| d.join("lean-toolchain").symlink_metadata().is_ok())
            .ok_or_else(|| format!("no lean-toolchain in {} or above it. Write one that names {}", here.display(), PIN.trim()))?;
        lakefile::toolchain(named)?;
        let file = Some(fs::read_to_string(named.join("lean-toolchain"))?);
        let version = String::from_utf8(run_command(Command::new("lean").arg("--version"))?)?;
        let (active, foreign) = toolchain(&version, file.as_deref());
        // Another Lean may fail on the probe, so say why first.
        if let Some(e) = foreign.as_ref().filter(|_| self.0.iter().any(|asked| asked.strict)) {
            println!("{active}");
            return Err(e.clone().into());
        }
        let dirs = origin::search_path(Path::new("."), "LEAN_SRC_PATH")?;
        let toolchain = String::from_utf8(run_command(Command::new("lean").arg("--print-prefix"))?)?;
        let toolchain = Path::new(toolchain.trim()).canonicalize()?;
        refuse_shadows(&dirs, &toolchain)?;
        let mut placed = vec![];
        for asked in &self.0 {
            let modules = asked.modules(&dirs);
            if modules.is_empty() {
                return Err(format!("no module of this package begins {}. {USAGE}", asked.name).into());
            }
            placed.push(Placed { asked, modules });
        }
        // Rebuild independent proof siblings in bounded batches before the
        // final target. No report below compiles anything.
        if let Some(witness) = witness {
            let roots: Vec<_> = placed.iter().flat_map(|p| &p.modules).map(|(m, _)| m.as_str()).collect();
            parts::rebuild(witness, &roots)?;
        }
        let targets: BTreeSet<_> = placed.iter().flat_map(|p| &p.modules).map(|(m, _)| format!("+{m}")).collect();
        run_command(lake_command().arg("build").args(&targets))?;
        // Object files without a source count too.
        refuse_shadows(&origin::search_path(Path::new("."), "LEAN_PATH")?, &toolchain)?;
        let setting = Setting { root: root.canonicalize()?, active, dirs, price, cleared };
        // Keep the module fixed. A namespace below it may itself be a module.
        let expanded;
        if let [one] = &placed[..] {
            if one.asked.all {
                let module = &one.asked.name;
                expanded = public_claims(module, one.asked.strict, foreign.as_deref())?;
                placed = expanded.iter().map(|asked| Placed {
                    asked,
                    modules: vec![(module.clone(), asked.name[module.len() + 1..].to_string())],
                }).collect();
            }
        }
        let (mut errors, mut said) = (vec![], BTreeMap::new());
        for (i, claim) in placed.iter().enumerate() {
            if i > 0 {
                println!();
            }
            match claim.report(&setting, &mut said) {
                Ok(found) => errors.extend(found),
                // One that did not run to its end says nothing of the claim.
                Err(e) if e.is::<Unfinished>() => return Err(e),
                Err(e) => errors.push(format!("{}: {e}", claim.asked.name)),
            }
        }
        if errors.is_empty() { Ok(()) } else { Err(errors.join("\n").into()) }
    }

    /// In the directory of a manifest, or in a Lake package without one.
    pub(super) fn execute(&self) -> Result<()> {
        let Some(project) = tx::manifest()? else {
            return self.run(Path::new("."), "none: there is no Tarn.toml here", None);
        };
        env::set_current_dir("src")?;
        lakefile::check(Path::new("."))?;
        let dirs = origin::search_path(Path::new("."), "LEAN_SRC_PATH")?;
        let modules: BTreeSet<_> = self.0.iter().flat_map(|asked| asked.modules(&dirs)).map(|(m, _)| m).collect();
        let modules: Vec<_> = modules.iter().map(String::as_str).collect();
        if audit::look_imports(&modules).is_ok() {
            project.clear(&modules)?;
        } else {
            objects::clear(Path::new("."), &[])?;
        }
        project.renew(Path::new("."))?;
        self.run(Path::new(".."), &project.price(), Some(&project.module("Witness")))
    }
}

impl Placed<'_> {
    /// Print what the compiled theorem says and rests on. Returns what is not
    /// allowed of it. `said` has the module and the name of each theorem before
    /// this one, with how the command named it: two names can be of one theorem,
    /// and only Lean knows.
    fn report<'a>(&'a self, setting: &Setting, said: &mut BTreeMap<(String, String), &'a str>) -> Result<Vec<String>> {
        let Setting { root, active, dirs, price, cleared } = setting;
        let (name, strict) = (&self.asked.name, self.asked.strict);
        let pairs: Vec<_> = self.modules.iter().map(|(m, n)| format!("(\"{m}\".toName, [\"{n}\".toName, \"{name}\".toName])")).collect();
        write_changed(".lake/Closure.lean", &format!(
            "{}\nrun_cmd liftTermElabM (Closure.run [{}])\n", include_str!("Closure.lean"), pairs.join(", ")))?;
        let text = String::from_utf8(run_command(lake_command().args(["env", "lean", ".lake/Closure.lean"]))?)?;
        let line = text.lines().rev().find_map(|s| s.strip_prefix("Claim ")).ok_or("missing claim report")?;
        let report: Report = serde_json::from_str(line)?;
        let theorem = (report.modules[report.claim.module].name.clone(), report.claim.name.clone());
        if let Some(first) = said.get(&theorem) {
            return Err(format!("this is {} of {}, which --claim {first} names too. Give it once", theorem.1, theorem.0).into());
        }
        said.insert(theorem, name);
        let read = |i: usize, m: &Module| !m.core
            && (i == report.claim.module || m.name == "Tarn" || pin(&m.name).is_some() || report.closure.iter().any(|c| c.module == i));
        let names: Vec<_> = report.modules.iter().enumerate().filter(|&(i, m)| read(i, m)).map(|(_, m)| m.name.as_str()).collect();
        let mut files = origin::sources(Path::new("."), &names, dirs)?.into_iter();
        let mut sources = vec![];
        let ordered = reads_transactions(&report);
        for (i, m) in report.modules.iter().enumerate() {
            let path = if read(i, m) { files.next() } else { None };
            let frontend_only = !ordered && pin(&m.name).is_some() && !base_module(&m.name)
                && !report.closure.iter().any(|c| c.module == i);
            sources.push(path.map(|p| source(m, &p, root, frontend_only)).transpose()?);
        }
        let at = sources[report.claim.module].as_ref().map_or("Lean".into(), |s| place(&report.claim, s));
        println!("Claim {}  {at}\n{active}\n", report.claim.name);
        let words = words(&report, &sources);
        println!("{}", assumptions(&report, &sources, price, &words.iter().map(|(c, ..)| &*c.name).collect::<Vec<_>>()));
        print!("{}", meanings(&words));
        println!("{}", closure(&report, &sources));
        let (section, edited) = imported(&report, &sources);
        println!("{section}");
        let (section, error) = axioms(&report, strict);
        print!("{section}");
        println!("  No proof was replayed. `lake env leanchecker --fresh {}` does that.", report.modules[report.claim.module].name);
        println!("  {}", if *cleared {
            "The project's modules were compiled again by this command, and those of the library were not."
        } else {
            "Modules that Lake found up to date were not compiled again. Remove .lake first where others built them."
        });
        let pins = edited.into_iter().chain(loose(&report, &sources)).filter(|_| strict);
        let mut errors = pins.chain(error).collect::<Vec<_>>();
        for premise in &report.hashes {
            let message = format!("{} has a hash under an unbounded binder in premise {premise}", report.claim.name);
            println!("  {} {message}. Use finite spans or state a collision in the conclusion.",
                if strict { "REFUSED" } else { "WARNING" });
            if strict {
                errors.push(message);
            }
        }
        Ok(errors)
    }
}


#[cfg(test)]
mod tests {
    use super::*;

    fn parse(args: &str) -> Result<Option<Request>> {
        request(&args.split(' ').map(String::from).collect::<Vec<_>>())
    }

    #[test]
    fn other_forms_of_audit_are_left_alone() {
        for args in ["--expanded", "--tx", "--tx Api", "Api"] {
            assert!(parse(args).unwrap().is_none(), "{args}");
        }
        assert!(request(&[]).unwrap().is_none());
    }

    #[test]
    fn compiler_claims_are_strict() {
        for (args, claims) in [
            ("--claim Spec.f", &[("Spec.f", false)][..]),
            ("--claim Spec.f --strict-axioms", &[("Spec.f", true)]),
            ("--strict-axioms --claim Spec.f", &[("Spec.f", true)]),
            ("--claim Statements.Verified.bytecode", &[("Statements.Verified.bytecode", true)]),
            ("--claim Statements.Created.bytecode", &[("Statements.Created.bytecode", true)]),
            ("--claim Statements.Bundled.bytecode", &[("Statements.Bundled.bytecode", true)]),
            ("--claim Bundled.Theorem.Bundled.bytecode", &[("Bundled.Theorem.Bundled.bytecode", true)]),
            // The flag is for each of several, and a compiler claim makes no other strict.
            ("--claim Spec.g --strict-axioms --claim Spec.f", &[("Spec.g", true), ("Spec.f", true)]),
            ("--claim Spec.f --claim Statements.Verified.bytecode --claim Spec.g",
                &[("Spec.f", false), ("Statements.Verified.bytecode", true), ("Spec.g", false)]),
        ] {
            let Request(asked) = parse(args).unwrap().unwrap();
            assert_eq!(asked.iter().map(|a| (&*a.name, a.strict)).collect::<Vec<_>>(), claims, "{args}");
        }
    }

    /// A ground layout check, independent of the symbolic hash in Lean.
    #[test]
    fn sample_market_spans_with_keccak() {
        let word = |n: u8| {
            let mut w = [0u8; 32];
            w[31] = n;
            w
        };
        let hash = |key: [u8; 32], base: [u8; 32]| evmrun::keccak(&[key, base].concat());
        let mut used = BTreeSet::from([word(0), word(1)]);
        let mut insert = |mut q: [u8; 32], width: usize| {
            for _ in 0..width {
                assert!(used.insert(q), "overlapping storage word {q:?}");
                for byte in q.iter_mut().rev() {
                    *byte = byte.wrapping_add(1);
                    if *byte != 0 { break; }
                }
            }
        };
        for oracle in [3, 4] {
            let id = evmrun::keccak(&[word(1), word(2), word(oracle), word(5), word(6)].concat());
            insert(hash(id, word(3)), 3);
            insert(hash(id, word(8)), 5);
            for owner in [0, 1, 2] {
                insert(hash(word(owner), hash(id, word(2))), 2);
            }
        }
        assert_eq!(used.len(), 30);
    }

    #[test]
    fn claims_selects_exactly_one_facade() {
        for args in ["--claims Spec", "--claims A.Spec --strict-axioms", "--strict-axioms --claims Spec"] {
            let Request(names) = parse(args).unwrap().unwrap();
            assert_eq!(names.len(), 1);
            assert!(names[0].all);
            assert_eq!(names[0].strict, args.contains("--strict-axioms"));
        }
        for args in ["--claims", "--claims Spec.", "--claims Spec --claim A.f", "--claims Spec --claims Other",
            "--claims Spec.X/Other", "--claims ../A", "--claims Spec --strict-axioms --strict-axioms"] {
            assert!(parse(args).is_err(), "{args}");
        }
    }

    #[test]
    fn malformed_claims_are_refused() {
        for args in ["--claim", "--strict-axioms", "--claim f", "--claim Spec.", "--claim Spec.f\".g",
            "--claim Spec.f extra", "--claim Spec.f --claim", "--claim Spec.f --claim g", "--claim Spec.f --claim Spec.f",
            "--claim Spec.f Spec.g", "--strict-axioms --claim Spec.f --strict-axioms", "--tx --claim Spec.f"]
        {
            assert!(parse(args).is_err(), "{args}");
        }
    }

    #[test]
    fn only_the_pinned_bytes_are_pinned() {
        let dir = Path::new("package");
        let text = fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/formal/Tarn/Tx/Run.lean")).unwrap();
        assert!(owner("Tarn", dir, dir, audit::TARN_ROOT) == Owner::Library);
        assert!(owner("Tarn", dir, dir, b"import Tarn.Lang") == Owner::Edited);
        assert!(owner("Tarn.Tx.Run", dir, dir, &text) == Owner::Pinned);
        assert!(owner("Tarn.Tx.Run", dir, dir, &[&text[..], b"\n"].concat()) == Owner::Edited);
        assert!(owner("Tarn.Tx.Rules", dir, dir, &text) == Owner::Library);
        assert!(owner("Run", dir, dir, &text) == Owner::Project);
        assert!(owner("Run", Path::new("elsewhere"), dir, &text) == Owner::Package);
    }

    #[test]
    fn compiler_claims_discovered_after_expansion_require_the_pin() {
        let (_, mismatch) = toolchain("Lean (version 4.35.0, other)", Some(PIN));
        let other = mismatch.as_deref();
        assert!(expand_claims("Spec", vec!["word".into()], false, other).is_ok());
        for compiler in ["Verified", "Created", "Bundled"] {
            let names = vec!["word".into(), format!("{compiler}.bytecode")];
            let err = expand_claims("Spec", names.clone(), false, other).err().unwrap();
            assert_eq!(err.to_string(), other.unwrap());
            let claims = expand_claims("Spec", names, false, None).unwrap();
            assert!(!claims[0].strict && claims[1].strict);
        }
    }

    #[test]
    fn only_the_librarys_toolchain_is_pinned() {
        let ours = "Lean (version 4.36.0, arm64-apple-darwin, commit 0, Release)\n";
        assert!(toolchain(ours, Some(PIN)).1.is_none());
        for (version, file) in [
            (ours.replace("4.36.0", "4.35.0"), Some(PIN)),
            (ours.replace("4.36.0", "4.36.0-rc1"), Some(PIN)),
            (String::new(), Some(PIN)),
            (ours.into(), Some("leanprover/lean4:v4.35.0\n")),
            (ours.into(), Some("elsewhere/lean4:v4.36.0\n")),
            (ours.into(), None),
        ] {
            let (line, error) = toolchain(&version, file);
            assert!(line.contains("DIFFERS FROM THE PIN") && error.is_some(), "{line}");
        }
    }

    #[test]
    fn the_assumptions_say_each_premise_code_fork_and_axiom() {
        let at = |name: &str, kind: &str| serde_json::json!({ "name": name, "kind": kind, "via": "f", "lines": null, "module": 0 });
        let binder = |name: &str, premise: bool, names: bool, opens: Option<&str>, code: serde_json::Value| serde_json::json!(
            { "name": name, "type": "A\n  B", "premise": premise, "names": names, "opens": opens, "code": code });
        let literal = |length: usize, number: &str| serde_json::json!({ "text": "bytesOf", "bytes": { "length": length, "number": number } });
        let mut json = serde_json::json!({
            "claim": at("f", "theorem"), "statement": "", "modules": [{ "name": MACHINE, "olean": "", "core": false }], "closure": [at("Tarn.EVM.Runs", "def")],
            "hashes": [],
            "axioms": [at("Classical.choice", "axiom"), at("own", "axiom"), at("Quot.sound", "axiom"), at("propext", "axiom")],
            "said": { "head": ["Tarn.EVM.Runs", "def"], "names": false, "binders": [
                binder("cd", false, false, None, serde_json::Value::Null),
                binder("pin", true, true, None, serde_json::json!({ "hex": "a1", "at": "161",
                    "parts": [literal(3, "102"), { "text": "data", "bytes": null }] })),
                binder("cut", true, true, None, serde_json::json!({ "hex": null, "at": "cd.self", "parts": [literal(1, "102")] })),
                binder("odd", true, true, None, serde_json::Value::Null),
                binder("deep", true, false, Some("Setup"), serde_json::Value::Null),
            ] },
            "forks": [["fusaka", "f"], ["glamsterdam", "Good"]], "undecoded": ["1", "fb0f3ee1"],
        });
        let file = |owner| [Some(Source { shown: String::new(), lines: 0, owner, pinned: None })];
        let by = |json: &serde_json::Value, owner| assumptions(&serde_json::from_value(json.clone()).unwrap(), &file(owner), "P", &[]);
        let say = |json: &serde_json::Value| by(json, Owner::Pinned);
        let hash = |code: &[u8]| format!("{:x}", Sha256::digest(code));

        let said = say(&json);
        for line in [
            "  for every   cd : A B",
            "  premise     pin : A B",
            "  concludes   Tarn.EVM.Runs, a definition (def) that is not opened here. Read it",
            &format!("  code        at 0x{:0>40}: bytesOf (3 bytes, SHA-256 {}) ++ data, by pin", "a1", hash(&[0, 1, 2])),
            &format!("  code        at cd.self: bytesOf (1 bytes, SHA-256 {}), by cut", hash(&[2])),
            "  code        odd says something else of codeAt than one code at one address. Read it",
            "  code        deep says something of codeAt in Setup. Read that definition",
            "  machine     reaches Tarn.EVM.Runs, a run of the model, which has no gas and names no fork",
            "  fork        fusaka (Osaka) of EthLib, given by the statement itself",
            "  fork        glamsterdam of EthLib, named by Good, a definition under the statement",
            "  price fork  P",
            "  axioms      [propext, Quot.sound, Classical.choice, own]",
        ] {
            assert!(said.lines().any(|l| l == line), "{line}\n{said}");
        }

        // The name in an edited file, or in another module, is not the machine.
        for (module, owner) in [(MACHINE, Owner::Edited), ("Own", Owner::Project), ("Tarn.Tx.Run", Owner::Pinned)] {
            json["modules"][0]["name"] = module.into();
            let line = format!("  machine     reaches a Tarn.EVM.Runs of {module}, which is not the pinned Tarn.Machine. Read that definition");
            assert!(by(&json, owner).lines().any(|l| l == line), "{line}");
        }

        assert!(!said.contains("  arguments"), "{said}");
        json["closure"] = serde_json::json!([at("Tarn.Tx.External.invoked", "def")]);
        assert!(say(&json).lines().any(|l| l == "  arguments   0x00000001, 0xfb0f3ee1: none decoded. The statement says nothing of those that the signature has"));

        json["said"] = serde_json::json!({ "head": null, "names": true, "binders": [
            { "name": "fork", "type": FORK, "premise": false, "names": false, "opens": null, "code": null }] });
        (json["forks"], json["closure"], json["axioms"]) = (serde_json::json!([]), serde_json::json!([at(FORK, "inductive")]), serde_json::json!([]));
        let said = say(&json);
        for part in ["the conclusion says something of codeAt", "  machine     does not reach Tarn.EVM.Runs", "any of EthLib that the premises allow: fork", "  axioms      []\n"] {
            assert!(said.contains(part), "{part}\n{said}");
        }
        json["said"] = serde_json::json!({ "head": ["Eq", "inductive"], "names": false, "binders": [] });
        assert!(say(&json).lines().any(|l| l == "  concludes   Eq"));
        assert!(say(&json).contains("  code        no premise says") && say(&json).contains("none given, though"));
        json["closure"] = serde_json::json!([]);
        assert!(say(&json).contains("the statement reaches no fork of EthLib"));
    }

    #[test]
    fn reading_list_follows_the_statement_even_when_imports_are_identical() {
        let at = |name: &str, module| serde_json::json!({
            "name": name, "kind": "def", "via": "f", "lines": null, "module": module
        });
        let module = |name: &str| serde_json::json!({ "name": name, "olean": "", "core": false });
        let mut report: Report = serde_json::from_value(serde_json::json!({
            "claim": at("f", 0), "statement": "", "hashes": [], "axioms": [], "forks": [], "undecoded": [],
            "said": { "head": null, "names": false, "binders": [] },
            "modules": [module(MACHINE), module("Tarn.Tx.Tree"), module(CLAIMS)],
            "closure": [at("Tarn.EVM.Runs", 0), at("Tarn.Tx.Own", 1)],
        })).unwrap();
        let file = |owner| Some(Source { shown: String::new(), lines: 0, owner, pinned: None });
        let mut sources = [file(Owner::Pinned), file(Owner::Pinned), file(Owner::Pinned)];
        let (pure, error) = imported(&report, &sources);
        assert!(error.is_none() && pure.contains("Tarn.Tx.Tree") && !pure.contains(CLAIMS));
        let before = closure(&report, &sources);
        assert!(before.contains("Tier 1: core compiler semantics · modules reached: 2"));
        assert!(before.contains("Tier 2: typed surface, ABI, spec and library definitions · modules reached: 0"));
        sources[2] = file(Owner::Edited);
        assert!(imported(&report, &sources).1.unwrap().contains(CLAIMS));
        sources[2] = file(Owner::Pinned);
        report.closure.push(serde_json::from_value(at("Tarn.Tx.Tx.OnSuccess", 2)).unwrap());
        assert!(imported(&report, &sources).0.contains(CLAIMS));
        assert!(closure(&report, &sources).contains("Tier 2: typed surface, ABI, spec and library definitions · modules reached: 1\n    Tarn.Tx.Claims"));
    }

    #[test]
    fn hash_only_reading_counts_definitions_but_not_imports_or_projections() {
        let mut report: Report = serde_json::from_value(serde_json::json!({
            "claim": {"name": "f", "kind": "theorem", "via": "", "lines": null, "module": 0},
            "statement": "", "hashes": [], "axioms": [], "forks": [], "undecoded": [],
            "said": { "head": null, "names": false, "binders": [] },
            "modules": [{"name": "Tarn.Surface.PreludeSpec", "olean": "", "core": false}],
            "closure": [{"name": "Tarn.Prelude.Slice.val", "kind": "projection", "via": "f", "lines": null, "module": 0}],
        })).unwrap();
        let mut sources = [Some(Source { shown: "PreludeSpec.lean".into(), lines: 20, owner: Owner::Pinned, pinned: None })];
        let none = "No constant of the statement is in a hash-only module.";
        assert!(closure(&report, &sources).contains(none));

        report.closure.push(serde_json::from_value(serde_json::json!({
            "name": "Tarn.Prelude.arg0", "kind": "def", "via": "g", "lines": [12, 13], "module": 0
        })).unwrap());
        let text = closure(&report, &sources);
        assert!(text.contains("Constants of the statement in hash-only modules: 1\n    def Tarn.Prelude.arg0  PreludeSpec.lean:12-13  via g"));
        assert!(!text.contains(none) && !text.contains("WARNING"));
        sources[0].as_mut().unwrap().owner = Owner::Edited;
        let edited = closure(&report, &sources);
        assert!(edited.contains(none) && edited.contains("WARNING: 1 constants"));
    }

    #[test]
    fn the_words_of_a_claim_are_shown_from_pinned_files_alone() {
        // Arrange: a claim, a constructor of it and a definition of no claim
        // in one module, and a word of a claim in another.
        let at = |name: &str, kind: &str, lines: Option<(usize, usize)>, module: usize| serde_json::json!(
            { "name": name, "kind": kind, "via": "f", "lines": lines, "module": module });
        let module = |name: &str| serde_json::json!({ "name": name, "olean": "", "core": false });
        let claim = "Tarn.Tx.Tx.OnSuccess";
        let report: Report = serde_json::from_value(serde_json::json!({
            "claim": at("f", "theorem", None, 0), "statement": "", "hashes": [], "axioms": [], "forks": [], "undecoded": [],
            "said": { "head": [claim, "def"], "names": false, "binders": [] },
            "modules": [module(CLAIMS), module("Tarn.Machine")],
            "closure": [at(claim, "def", Some((2, 3)), 0), at("Tarn.Tx.Tx.OnSuccess.match_1", "def", None, 0),
                at("Tarn.EVM.Runs", "def", Some((1, 1)), 1), at("Tarn.EVM.step", "def", Some((2, 2)), 1)],
        })).unwrap();
        let file = |shown: &str, text: &str, owner| Some(Source {
            shown: shown.into(), lines: 3, owner, pinned: (owner == Owner::Pinned).then(|| text.into()) });
        let sources = |owner| [file("Claims.lean", "import A\n/-- May revert. -/\ndef OnSuccess\n", owner), file("Machine.lean", "def Runs\ndef step\n", Owner::Pinned)];

        // Act
        let (pinned, edited) = (sources(Owner::Pinned), sources(Owner::Edited));
        let (shown, less) = (words(&report, &pinned), words(&report, &edited));

        // Assert
        assert_eq!(meanings(&shown), "definitions (what the words of the claim mean, from files with the pinned hash)\n  \
            Tarn.Tx.Tx.OnSuccess  Claims.lean:2-3\n  | /-- May revert. -/\n  | def OnSuccess\n  \
            Tarn.EVM.Runs  Machine.lean:1\n  | def Runs\n\n");
        assert!(!meanings(&less).contains("OnSuccess") && meanings(&less).contains("Runs"));
        assert_eq!(meanings(&[]), "");
        assert!(assumptions(&report, &pinned, "P", &[claim]).contains(&format!("  concludes   {claim}, a definition (def) that is shown below\n")));
        assert!(assumptions(&report, &pinned, "P", &[]).contains("that is not opened here. Read it"));
    }

    #[test]
    fn the_machine_is_a_run_of_a_pinned_module_or_none() {
        // Arrange: what a statement reaches, each constant in a module of its own.
        let say = |reached: &[(&str, &str, Owner)]| {
            let at = |name: &str, module: usize| serde_json::json!({ "name": name, "kind": "def", "via": "f", "lines": null, "module": module });
            let report: Report = serde_json::from_value(serde_json::json!({
                "claim": at("f", 0), "statement": "", "hashes": [], "axioms": [], "forks": [], "undecoded": [], "said": { "head": null, "names": false, "binders": [] },
                "modules": reached.iter().map(|(_, module, _)| serde_json::json!({ "name": module, "olean": "", "core": false })).collect::<Vec<_>>(),
                "closure": reached.iter().enumerate().map(|(i, (name, ..))| at(name, i)).collect::<Vec<_>>(),
            })).unwrap();
            let sources: Vec<_> = reached.iter().map(|&(.., owner)| Some(Source { shown: String::new(), lines: 0, owner, pinned: None })).collect();
            machine(&report, &sources)
        };
        let (runs, bundle) = ("Tarn.EVM.Runs", "Tarn.EVM.RunsBundle");
        let (from, enters) = (("Tarn.EVM.From", MACHINE, Owner::Pinned), ("Tarn.EVM.Enters", BUNDLE, Owner::Pinned));
        let none = "does not reach Tarn.EVM.Runs or Tarn.EVM.RunsBundle: the statement is about no run of bytecode in the model";

        // Act and assert: one row for each run of a whole call.
        let one = say(&[from, (runs, MACHINE, Owner::Pinned)]);
        assert!(one.len() == 1 && one[0].starts_with("reaches Tarn.EVM.Runs, a run of the model"), "{one:?}");
        let split = say(&[from, enters, (bundle, BUNDLE, Owner::Pinned)]);
        assert!(split.len() == 1 && split[0].starts_with("reaches Tarn.EVM.RunsBundle, a run of a router and the facets"), "{split:?}");
        assert_eq!(say(&[(bundle, BUNDLE, Owner::Pinned), (runs, MACHINE, Owner::Pinned)]), [&*one[0], &*split[0]]);
        for (state, name) in [(from, "Tarn.EVM.From"), (enters, "Tarn.EVM.Enters")] {
            let said = say(&[state]);
            assert!(said.len() == 1 && said[0].starts_with(&format!("reaches {name}, ")) && said[0].ends_with("need not be the start of a call"), "{said:?}");
        }

        // A claim about the source alone, and one about nothing of Tarn.
        assert_eq!(say(&[("Tarn.Tx.Run.wp", "Tarn.Tx.Answers", Owner::Pinned), ("Tarn.Tx.Tx.OnSuccess", CLAIMS, Owner::Pinned)]), [none]);
        assert_eq!(say(&[("Tarn.Tx.RunsBundle", BUNDLE, Owner::Pinned), ("RunsBundle", "Main", Owner::Project)]), [none]);
        assert_eq!(say(&[]), [none]);

        // The name elsewhere, or in an edited file, is no run of the model.
        for (module, owner) in [(BUNDLE, Owner::Edited), ("Spec", Owner::Project), (MACHINE, Owner::Pinned)] {
            assert_eq!(say(&[(bundle, module, owner)]), [format!("reaches a {bundle} of {module}, which is not the pinned {BUNDLE}. Read that definition")]);
        }
        assert!(pin(MACHINE).is_some() && pin(BUNDLE).is_some());
    }

    #[test]
    fn only_a_range_of_lines_is_cut() {
        let text = "a\nb\nc\n";
        assert_eq!(cut(text, (2, 3)), Some(vec!["b", "c"]));
        assert_eq!(cut(text, (3, 9)), Some(vec!["c"]));
        assert_eq!(cut(text, (1, usize::MAX)).map(|l| l.len()), Some(3));
        assert!(cut(text, (0, 2)).is_none() && cut(text, (3, 2)).is_none());
    }

    // Lean 4.36 gives each `native_decide` an axiom of its own and has none of
    // the older names, so the allowed set decides and not a list of bad ones.
    // An allowed name counts only for the toolchain's own axiom.
    #[test]
    fn only_the_toolchains_three_axioms_are_allowed() {
        let report = |name: &str, core| Report {
            hashes: vec![],
            claim: Constant { name: "f".into(), kind: "theorem".into(), via: String::new(), lines: None, module: 0 },
            statement: String::new(),
            said: Said::default(),
            forks: vec![],
            undecoded: vec![],
            modules: vec![Module { name: "Init.Core".into(), olean: PathBuf::new(), core }],
            closure: vec![],
            axioms: vec![Constant { name: name.into(), kind: "axiom".into(), via: "f".into(), lines: None, module: 0 }],
        };
        for name in STRICT {
            assert!(axioms(&report(name, true), true).1.is_none());
            assert!(axioms(&report(name, false), false).1.is_some());
        }
        assert!(axioms(&report(CHOICE, true), false).1.is_none());
        assert!(axioms(&report(CHOICE, true), true).1.is_some());
        for name in ["Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler", "sorryAx", "f._native.native_decide.ax_1"] {
            assert!(axioms(&report(name, true), false).1.is_some(), "{name}");
        }
    }
}
