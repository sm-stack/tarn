//! One project schema and Lake package. Commands run from src/.
mod ask;
mod audit;
mod backtrace;
mod bridge_digest;
mod cache;
mod cases;
mod cli;
mod clone;
mod closure;
mod deploy;
mod diag;
mod doctor;
mod ethlib;
pub(crate) mod facets;
mod forge;
mod foundry;
mod imports;
mod inspect;
mod interface;
mod lakefile;
mod layout;
mod liveness;
mod objects;
mod origin;
pub(crate) use ask::{order, route, Shared};
mod packed;
mod parts;
mod staged;
mod pins;
mod progress;
mod remote;
mod replay;
mod revert;
mod source;
mod store;
mod tx;

use tarn::pack::CODE_LIMIT;
use cases::Case;
use serde::Deserialize;
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// `optimizer_runs` of a manifest without the key.
const DEFAULT_RUNS: u64 = 200;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Project {
    #[serde(skip)]
    strict_trials: bool,
    #[serde(skip)]
    allow_oversize: bool,
    name: String,
    #[serde(default = "default_entry")]
    entry: String,
    constructor: Option<String>,
    /// How many words of the constructor follow the code in the account.
    #[serde(default)]
    immutables: usize,
    #[serde(default)]
    opt: tx::Goal,
    /// With `opt = "gas"`: what a call that returns may cost more than in the
    /// build for gas alone, where that saves bytes worth it.
    #[serde(default)]
    max_regress: u32,
    /// How often each method is called against the others, by its name or its
    /// signature. One that is not listed has 1.
    #[serde(default)]
    weights: std::collections::BTreeMap<String, u32>,
    /// The fork whose price of a deployed byte layouts are compared by.
    #[serde(default)]
    fork: tx::Fork,
    /// Where paths meet, how many steps may be written twice in a method
    /// before what follows is compiled once. `contract` reads the number
    /// where `renew` leaves it, and never the manifest.
    join_after: Option<u32>,
    #[serde(skip)]
    raw: bool,
    #[serde(skip)]
    fast: bool,
    #[serde(skip)]
    cache: Option<cache::Cache>,
    /// Generate `<namespace>/Witness.lean` and `<namespace>/Creation.lean`, so
    /// that one module can import the witnesses of several projects.
    namespace: Option<String>,
    optimizer_runs: Option<u64>,
    #[serde(default)]
    test: Vec<Case>,
    /// The [[profile]] cases, which rank the layouts.
    #[serde(default, rename = "profile")]
    profiled: Vec<Case>,
}

fn lean_name(name: &str) -> bool {
    name.split('.').all(|s| {
        s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
    })
}

fn default_entry() -> String {
    "contract".into()
}

fn lean_sources(root: &Path) -> Result<Vec<PathBuf>> {
    fn visit(dir: &Path, paths: &mut Vec<PathBuf>) -> Result<()> {
        for item in fs::read_dir(dir)? {
            let item = item?;
            let path = item.path();
            if item.file_type()?.is_dir() {
                // The standalone Lake package stores build products and
                // dependencies under .lake, outside its source modules.
                if item.file_name() != ".lake" {
                    visit(&path, paths)?;
                }
            } else if path.extension().is_some_and(|ext| ext == "lean") {
                paths.push(path);
            }
        }
        Ok(())
    }
    let mut paths = vec![];
    visit(root, &mut paths)?;
    paths.sort();
    for path in &paths {
        let rel = path.strip_prefix(root).unwrap_or(path);
        if let Some(first) = rel.components().next() {
            let name = first.as_os_str().to_string_lossy();
            let top = name.strip_suffix(".lean").unwrap_or(&name);
            if matches!(top, "Init" | "Std" | "Lean" | "Tarn") {
                return Err(format!(
                    "{}: reserved root module name {top}",
                    path.display()
                )
                .into());
            }
        }
    }
    Ok(paths)
}

fn valid_name(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_'))
}

/// Where the releases are, each under the tag `v<version>`.
const REPOSITORY: &str = "https://github.com/sm-stack/tarn";
const VERSION: &str = concat!("v", env!("CARGO_PKG_VERSION"));

/// The repository and the full commit that a release binary was built from.
type Release = Option<(&'static str, &'static str)>;

/// Set by the release workflow, and nothing in a build from source.
fn release() -> Release {
    option_env!("TARN_RELEASE_GIT").zip(option_env!("TARN_RELEASE_REV")).filter(|(git, rev)| !git.is_empty() && !rev.is_empty())
}

/// Where a new project finds the library: the commit of this release binary, or
/// the tag of the version of one built from source. `tarn init` can be told
/// another revision or a checkout here.
#[derive(Debug, PartialEq)]
enum InitLibrary {
    Path(String),
    Git { git: String, rev: String },
}

impl InitLibrary {
    /// `rev`, or the revision of this binary.
    fn git(rev: Option<&str>, release: Release) -> Self {
        let (git, own) = release.unwrap_or((REPOSITORY, VERSION));
        Self::Git { git: git.into(), rev: rev.unwrap_or(own).into() }
    }

    /// The checkout at `path`, or the one at `built_in`, where this binary was
    /// built.
    fn local(path: Option<&str>, built_in: &str, release: Release) -> Result<Self> {
        let root = Path::new(path.unwrap_or(built_in));
        if !is_checkout(root) {
            return Err(cli::misuse("init", match path {
                Some(path) => format!("--local {path} is no Tarn checkout, which has formal/lakefile.toml and formal/lean-toolchain"),
                None if release.is_some() => format!("this is a release binary, and the checkout it was built in ({built_in}) is not on this machine. Leave out --local to take the library of the release, or name a checkout with --local <path>"),
                None => format!("the checkout that this tarn was built in is not at {built_in}. Name one with --local <path>"),
            }));
        }
        let root = root.canonicalize()?;
        Ok(Self::Path(root.to_str().ok_or("the path of a Tarn checkout must be UTF-8")?.into()))
    }

    /// What `init` says of it, in one line.
    fn note(&self, release: Release) -> String {
        match self {
            Self::Path(root) => format!("Tarn library: the checkout {root} (--local), a path of this machine"),
            Self::Git { git, rev } if release.is_some_and(|(_, own)| own == rev) => format!("Tarn library: {VERSION} ({rev}) of {git}"),
            Self::Git { git, rev } => format!("Tarn library: {rev} of {git}"),
        }
    }
}

/// Whether `root` has the library in its `formal`.
fn is_checkout(root: &Path) -> bool {
    ["lakefile.toml", "lean-toolchain"].iter().all(|file| root.join("formal").join(file).is_file())
}

/// `tarn init`, and where the project it wrote finds the library.
fn create(args: &[String]) -> Result<()> {
    let asked = cli::Init::parse(args)?;
    let library = asked.library()?;
    tx::init(&asked.dir, &library)?;
    println!("{}", library.note(release()));
    if asked.source == cli::Source::Own && release().is_none() {
        print!("{}", tag_hint(env!("CARGO_PKG_VERSION"), env!("CARGO_MANIFEST_DIR")));
    }
    Ok(())
}

/// What to know of the tag that a tarn built from source writes. The sources
/// of a checkout go on after a release, and `audit` refuses a library with
/// other pins than the binary's.
fn tag_hint(version: &str, built_in: &str) -> String {
    let mut hint = String::new();
    if version == "0.0.0" {
        hint += "v0.0.0 is an unreleased dev version, and GitHub has no such tag. Use --local or --rev <commit> instead.\n";
    }
    if is_checkout(Path::new(built_in)) {
        hint += &format!("This tarn was built in the checkout {built_in}. For the library there, start with 'tarn init <dir> --local'.\n");
    }
    hint
}

/// The directory's own name, where Lake and Solidity can use it.
fn init_name(dir: &Path) -> Result<String> {
    let path = dir.canonicalize()?;
    let own = path.file_name().unwrap_or_default().to_string_lossy();
    if valid_name(&own) {
        return Ok(own.into_owned());
    }
    println!("{own:?} cannot name a package and a contract, so this project is called contract.");
    Ok("contract".into())
}

/// A path as a shell takes it.
fn shell_quote(path: &Path) -> String {
    let text = path.display().to_string();
    if !text.is_empty() && text.chars().all(|c| c.is_alphanumeric() || "/._-+,:@".contains(c)) {
        text
    } else if text.contains(['"', '$', '`', '\\', '!']) {
        format!("'{}'", text.replace('\'', r"'\''"))
    } else {
        format!("\"{text}\"")
    }
}

fn write_changed(path: &str, data: &str) -> Result<bool> {
    if fs::read_to_string(path).as_deref().ok() == Some(data) {
        return Ok(false);
    }
    write_new(path, data)?;
    Ok(true)
}

/// Write a file and the directory it goes to, and name the file on failure.
fn write_new(path: impl AsRef<Path>, data: impl AsRef<[u8]>) -> Result<()> {
    let path = path.as_ref();
    let failed = |e| Unfinished(format!("cannot write {}: {e}", path.display()));
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir).map_err(failed)?;
    }
    Ok(fs::write(path, data).map_err(failed)?)
}

/// EIP-170: no chain deploys a longer code.
fn deployable(len: usize) -> Result<()> {
    if len > CODE_LIMIT {
        return Err(format!("the runtime has {len} B and exceeds EIP-170 ({CODE_LIMIT} B)").into());
    }
    Ok(())
}

#[test]
fn deployment_respects_the_code_limit() {
    assert!(deployable(CODE_LIMIT).is_ok());
    assert!(deployable(CODE_LIMIT + 1).unwrap_err().to_string().contains("exceeds EIP-170"));
}

/// What did not run to its end: a process that could not start or that was
/// ended from outside, or a file that could not be written. It says nothing
/// of the source or of the compiler, and the next try may pass.
#[derive(Debug)]
struct Unfinished(String);

impl std::fmt::Display for Unfinished {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Unfinished {}

/// The signal by which a process was ended from outside, as its parent, a
/// shell or Lake says it. A crash is a signal too, but the process's own doing.
fn stopped(status: std::process::ExitStatus, said: &str) -> Option<i32> {
    use std::os::unix::process::ExitStatusExt;
    const HUP: i32 = 1;
    const INT: i32 = 2;
    const QUIT: i32 = 3;
    const KILL: i32 = 9;
    const TERM: i32 = 15;
    const XCPU: i32 = 24;
    // A command can have 129 as an exit code of its own.
    let told = |code: i32| Some(code - 128).filter(|signal| [INT, KILL, TERM].contains(signal));
    let lean = |line: &str| told(line.split_once("Lean exited with code ")?.1.trim().parse().ok()?);
    status.signal().filter(|signal| [HUP, INT, QUIT, KILL, TERM, XCPU].contains(signal))
        .or_else(|| told(status.code()?))
        .or_else(|| said.lines().find_map(lean))
}

/// Why `what` did not succeed, with all it said.
fn ended(what: &str, status: std::process::ExitStatus, said: &str) -> Box<dyn std::error::Error> {
    match stopped(status, said) {
        Some(signal) => Unfinished(format!("{what} was ended by signal {signal}\n{said}")).into(),
        None => format!("{what} failed\n{said}").into(),
    }
}

#[test]
fn a_process_ended_from_outside_is_unfinished_and_a_crash_is_not() {
    let run = |script: &str| run_command(Command::new("sh").args(["-c", script])).unwrap_err();
    for script in ["kill -9 $$", "kill -15 $$", "exit 137", "echo 'error: Lean exited with code 137'; exit 1"] {
        let error = run(script);
        assert!(error.is::<Unfinished>() && error.to_string().contains("was ended by signal "), "{script}: {error}");
    }
    for script in ["exit 1", "exit 2", "exit 101", "exit 129", "kill -6 $$", "kill -11 $$", "echo 'error: Lean exited with code 1'; exit 1"] {
        let error = run(script);
        assert!(!error.is::<Unfinished>() && error.to_string().contains(" failed\n"), "{script}: {error}");
    }
    let error = run_command(&mut Command::new("/no/such/command")).unwrap_err();
    assert!(error.is::<Unfinished>() && error.to_string().starts_with("cannot run \"/no/such/command\""), "{error}");
}

/// The binary that is running, to start again or to hash. A build may
/// replace its file meanwhile: Linux then reads the path as
/// "tarn (deleted)", while `/proc` still opens the running one.
fn own_exe() -> Result<PathBuf> {
    if cfg!(target_os = "linux") {
        return Ok(format!("/proc/{}/exe", std::process::id()).into());
    }
    Ok(env::current_exe()?)
}

fn run_command(cmd: &mut Command) -> Result<Vec<u8>> {
    let cannot = |cmd: &Command, e: std::io::Error| Unfinished(format!("cannot run {cmd:?}: {e}"));
    let out = cmd.output().map_err(|e| cannot(cmd, e))?;
    if !out.status.success() {
        let said = [&out.stdout, &out.stderr].map(|text| String::from_utf8_lossy(text)).concat();
        return Err(ended(&format!("{cmd:?}"), out.status, &said));
    }
    Ok(out.stdout)
}

fn host_ram_bytes() -> Option<u64> {
    #[cfg(target_os = "macos")]
    {
        let output = Command::new("sysctl")
            .args(["-n", "hw.memsize"])
            .output()
            .ok()?;
        if output.status.success() {
            return std::str::from_utf8(&output.stdout)
                .ok()?
                .trim()
                .parse()
                .ok();
        }
    }
    #[cfg(target_os = "linux")]
    {
        let mem = fs::read_to_string("/proc/meminfo").ok()?;
        let total = mem.lines().find_map(|s| s.strip_prefix("MemTotal:"))?;
        return total
            .trim()
            .strip_suffix("kB")?
            .trim()
            .parse::<u64>()
            .ok()?
            .checked_mul(1024);
    }
    #[cfg(not(target_os = "linux"))]
    None
}

/// One Lean job for every 8 GiB, since a large proof takes up to about 4 and
/// a build is not the only thing in memory. Two where the size is unknown.
fn auto_jobs(cpus: usize, bytes: Option<u64>) -> usize {
    let jobs = bytes.filter(|&n| n > 0).map_or(2, |n| (n / (8 << 30)).clamp(1, 8) as usize);
    cpus.min(jobs).max(1)
}

/// The threads of one Lean process, where the caller has not set them. Lean
/// itself takes a thread for each CPU, and Lake a module on each.
fn lean_threads(cpus: usize) -> usize {
    cpus.clamp(1, 2)
}

fn cpus() -> usize {
    std::thread::available_parallelism().map_or(1, usize::from)
}

#[test]
fn lean_jobs_respect_memory_and_cpu_limits() {
    for (cpus, gib, jobs) in [(16, 64, 8), (16, 128, 8), (16, 32, 4), (16, 24, 3), (16, 16, 2), (16, 11, 1), (8, 2, 1), (1, 32, 1)] {
        assert_eq!(auto_jobs(cpus, Some(gib << 30)), jobs, "{cpus} CPUs, {gib} GiB");
    }
    assert_eq!(auto_jobs(8, None), 2);
    assert_eq!(auto_jobs(1, None), 1);
    assert_eq!([1, 2, 12].map(lean_threads), [1, 2, 2]);
}

// Keep scheduling independent from selection. Joining by input index also
// makes failures reproducible when several jobs fail.
fn parallel<T: Send, U: Send>(jobs: usize, tasks: Vec<T>, run: impl Fn(T) -> U + Sync) -> Vec<U> {
    if jobs <= 1 || tasks.len() <= 1 {
        return tasks.into_iter().map(run).collect();
    }
    let count = jobs.min(tasks.len());
    let queue = std::sync::Mutex::new(tasks.into_iter().enumerate());
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..count)
            .map(|_| {
                scope.spawn(|| {
                    let mut done = vec![];
                    loop {
                        let task = queue.lock().unwrap().next();
                        let Some((i, task)) = task else { break };
                        done.push((i, run(task)));
                    }
                    done
                })
            })
            .collect();
        let mut results: Vec<_> = workers
            .into_iter()
            .flat_map(|w| w.join().expect("project worker"))
            .collect();
        results.sort_unstable_by_key(|(i, _)| *i);
        results.into_iter().map(|(_, result)| result).collect()
    })
}

/// Lake, which is not to write the toolchain of a dependency into the project's
/// `lean-toolchain` and have elan fetch and run it.
fn lake_command() -> Command {
    let mut cmd = Command::new("lake");
    cmd.arg("--keep-toolchain");
    cmd
}

fn lake(args: &[&str]) -> Result<()> {
    // Lean 4.36 can crash in findOLean when concurrent replay tasks
    // release shared import regions (observed on both macOS and Linux).
    // Keep every named check, but isolate their lifetimes. Full --fresh
    // replay takes a single module and is unchanged.
    if let ["env", "leanchecker", modules @ ..] = args {
        if modules.len() > 1 && modules.iter().all(|m| !m.starts_with('-')) {
            for module in modules {
                run_command(lake_command().args(["env", "leanchecker", *module]))?;
            }
            return Ok(());
        }
    }
    run_command(lake_command().args(args)).map(drop)
}

impl Project {
    /// The manifest, with a word on a key that earlier versions had.
    fn parse(config: &str) -> Result<Self> {
        let p: Self = toml::from_str(config).map_err(|e: toml::de::Error| -> Box<dyn std::error::Error> {
            let text = e.to_string();
            let limits = "Lean's limits count work now, not time, and need no setting";
            let gone = [
                ("kernel_seconds", limits),
                ("max_heartbeats", limits),
                ("bounded_layout", "Every build tries the bounded search of layouts beside the full one and takes the cheapest"),
                ("inline", "Every build but a --fast one tries to expand frames at their calls and does so where that is cheaper"),
            ];
            match gone.iter().find(|(key, _)| text.contains(&format!("unknown field `{key}`"))) {
                Some((key, why)) => format!("{key} is no setting any more: remove the line from Tarn.toml. {why}").into(),
                None => e.into(),
            }
        })?;
        Ok(p)
    }

}

fn bytes(s: &str) -> Result<Vec<u8>> {
    hex_digits(s.strip_prefix("0x").unwrap_or(s))
}

fn hex_digits(s: &str) -> Result<Vec<u8>> {
    if s.len() % 2 != 0 || !s.bytes().all(|c| c.is_ascii_hexdigit()) {
        return Err("expected an even number of hexadecimal digits".into());
    }
    Ok(evmrun::from_hex(s))
}

/// The variable that does what `--strict-trials` does. TxExport.lean reads it.
const STRICT: &str = "TARN_STRICT_TRIALS";

/// The last line of a build that stops before the proof.
const UNPROVED: &str = "Not proved. 'tarn build --proof-only' checks these bytes";

fn usage(message: impl Into<String>) -> Box<dyn std::error::Error> {
    diag::Failure::new(diag::Class::Usage, message).into()
}

fn execute(args: &[String]) -> Result<()> {
    let (cmd, rest) = (args[0].as_str(), &args[1..]);
    let asks = |s: &String| matches!(s.as_str(), "-h" | "--help");
    if asks(&args[0]) {
        println!("{}", cli::HELP);
        return Ok(());
    }
    if let Some(now) = cli::removed(cmd) {
        return Err(usage(format!("'tarn {cmd}' was removed. {now}.")));
    }
    if rest.iter().any(asks) {
        println!("{}", cli::help(cmd).unwrap_or(cli::HELP));
        return Ok(());
    }
    cli::oversize_refused(cmd, rest)?;
    let look = if cmd == "audit" { cli::Look::parse(rest)? } else { None };
    match &look {
        Some(cli::Look::Claim(claim)) => return claim.execute(),
        Some(cli::Look::Package(module)) => {
            lakefile::check(Path::new("."))?;
            objects::clear(Path::new("."), &tx::kept("Witness", vec![], &[module])?)?;
            return inspect::tx(module, None);
        }
        _ => {}
    }
    if cmd == "audit" && look.is_none() && rest.first().is_some_and(|s| s == "--entry") {
        let (entry, runtime, raw) = match rest {
            [_, entry, runtime] => (entry, runtime, false),
            [_, entry, runtime, flag] if flag == "--raw-entry" => (entry, runtime, true),
            _ => return Err(usage("expected audit --entry <entry> <runtime.hex> [--raw-entry]")),
        };
        let supplied = audit::input(runtime)?;
        lakefile::check(Path::new("."))?;
        objects::clear(Path::new("."), &tx::kept("Witness", vec![], &["Main"])?)?;
        clone::renew(Path::new("."), false)?;
        let parts = parts::Parts::of("Witness", "Verified", entry)?;
        return audit::tx(entry, raw, audit::Claim { code: &supplied, embedded: &[], immutables: 0, creation: None, parts: parts.as_ref(), bundle: None, files: &["Witness".into(), "Creation".into()], export: false }, true).map(drop);
    }
    match (cmd, rest) {
        ("init", _) => return create(rest),
        ("doctor", []) => return doctor::run(),
        ("ethlib", [what]) if what == "fetch" => return ethlib::fetch(),
        ("ethlib", _) => return Err(usage("expected ethlib fetch")),
        ("check" | "doctor", [word, ..]) => return Err(cli::misuse(cmd, format!("tarn {cmd} does not take {word:?}"))),
        _ => {}
    }
    Project::execute(cmd, rest, look).map_err(diag::tx)
}

pub fn run(args: &[String]) {
    // Before any thread or child of this process.
    if env::var_os("LEAN_NUM_THREADS").is_none() {
        env::set_var("LEAN_NUM_THREADS", lean_threads(cpus()).to_string());
    }
    for name in lakefile::ENVIRONMENT {
        env::remove_var(name);
    }
    clone::without_hooks();
    if let Err(e) = execute(args) {
        let (text, class) = diag::report(&*e);
        eprintln!("tarn: {text}");
        std::process::exit(if class == Some(diag::Class::Usage) { 2 } else { 1 });
    }
}

#[test]
fn init_surface_named_routes() {
    let dir = tempfile::tempdir().unwrap();
    tx::init(dir.path(), &InitLibrary::git(None, None)).unwrap();
    let main = fs::read_to_string(dir.path().join("src/Main.lean")).unwrap();
    for expected in ["import Tarn\n", "contract dispatch", "error! LimitReached (value : U256)", "tarn_do"] {
        assert!(main.contains(expected), "{main}");
    }
    let spec = fs::read_to_string(dir.path().join("src/Spec.lean")).unwrap();
    assert!(spec.contains("tarn_spec"));
}

#[test]
fn paths_are_quoted_for_a_shell() {
    for (path, quoted) in [
        ("mycounter", "mycounter"),
        ("/tmp/a-b_c.d", "/tmp/a-b_c.d"),
        ("my counter", "\"my counter\""),
        ("a$b c", "'a$b c'"),
        ("it's \"x\"", r#"'it'\''s "x"'"#),
    ] {
        assert_eq!(shell_quote(Path::new(path)), quoted);
    }
}

#[cfg(test)]
const RELEASED: Release = Some(("https://github.com/sm-stack/tarn.git", "0123456789abcdef0123456789abcdef01234567"));

#[test]
fn a_release_binary_names_the_library_by_its_commit() {
    let (git, sha) = RELEASED.unwrap();

    let own = InitLibrary::git(None, RELEASED);
    let other = InitLibrary::git(Some("deadbeef"), RELEASED);

    assert_eq!(own.note(RELEASED), format!("Tarn library: v{} ({sha}) of {git}", env!("CARGO_PKG_VERSION")));
    assert_eq!(other.note(RELEASED), format!("Tarn library: deadbeef of {git}"));
}

#[test]
fn a_tarn_built_from_source_names_the_tag_of_its_version() {
    let tag = format!("v{}", env!("CARGO_PKG_VERSION"));

    let own = InitLibrary::git(None, None);


    assert_eq!(own.note(None), format!("Tarn library: {tag} of https://github.com/sm-stack/tarn"));
}

#[test]
fn the_tag_of_a_dev_version_is_said_to_be_none() {
    let empty = tempfile::tempdir().unwrap();
    let (gone, here) = (empty.path().to_str().unwrap(), env!("CARGO_MANIFEST_DIR"));

    let dev = tag_hint("0.0.0", gone);
    let both = tag_hint("0.0.0", here);
    let released = tag_hint("1.2.3", here);

    assert!(dev.contains("v0.0.0 is an unreleased dev version") && dev.contains("--local or --rev <commit>") && dev.lines().count() == 1, "{dev}");
    assert!(both.starts_with(&dev) && both.contains(here), "{both}");
    assert!(!released.contains("unreleased") && released.contains(here), "{released}");
    assert_eq!(tag_hint("1.2.3", gone), "");
}

#[test]
fn a_local_library_is_a_checkout_by_its_full_path() {
    let built_in = env!("CARGO_MANIFEST_DIR");
    let root = Path::new(built_in).canonicalize().unwrap();
    let empty = tempfile::tempdir().unwrap();
    let gone = empty.path().to_str().unwrap();
    let refused = |path, release| InitLibrary::local(path, gone, release).unwrap_err().to_string();

    let own = InitLibrary::local(None, built_in, None).unwrap();
    let named = InitLibrary::local(Some(&format!("{}/src/..", root.display())), gone, RELEASED).unwrap();
    let (no_path, no_source, no_release) = (refused(Some(gone), None), refused(None, None), refused(None, RELEASED));

    assert_eq!(own, InitLibrary::Path(root.to_str().unwrap().into()));
    assert_eq!(named, own);
    assert!(own.note(None).contains(root.to_str().unwrap()) && own.note(None).contains("--local"));
    assert!(no_path.contains("is no Tarn checkout") && no_path.contains("tarn init --help"), "{no_path}");
    assert!(no_source.starts_with("the checkout that this tarn was built in is not at"), "{no_source}");
    assert!(no_release.starts_with("this is a release binary") && no_release.contains("Leave out --local") && no_release.contains("--local <path>"), "{no_release}");
    assert!([&no_path, &no_source, &no_release].iter().all(|text| text.contains(gone)));
}

#[test]
fn lean_sources_reject_reserved_module_roots() {
    let base = env::temp_dir().join(format!("tarn-reserved-roots-{}", std::process::id()));
    for bad in ["Tarn.lean", "Tarn/Foo.lean", "Init/Bar.lean", "Std/Baz.lean", "Lean/Qux.lean"] {
        let _ = fs::remove_dir_all(&base);
        let file = base.join(bad);
        fs::create_dir_all(file.parent().unwrap()).unwrap();
        fs::write(&file, "def x := 1\n").unwrap();
        let err = lean_sources(&base).unwrap_err().to_string();
        assert!(err.contains("reserved root module name"), "{bad}: {err}");
    }
    let _ = fs::remove_dir_all(&base);
}
