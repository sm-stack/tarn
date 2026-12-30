//! The two-file project interface. All relative build paths below are inside .tarn.
mod ask;
mod audit;
mod backtrace;
mod bridge_digest;
mod cache;
mod capacity;
mod cases;
mod cli;
mod clone;
mod closure;
mod costs;
mod deploy;
mod diag;
mod doctor;
mod ethlib;
pub(crate) mod facets;
mod forge;
mod fuzz;
mod foundry;
mod imports;
mod inspect;
mod interface;
mod job;
mod keep;
mod lakefile;
mod layout;
mod liveness;
mod objects;
mod optimize;
mod origin;
pub(crate) use ask::{order, route, Shared};
pub(crate) use optimize::{broken, exhausted, refusal, unfinished};
mod parts;
mod pins;
mod plan;
mod profile;
mod progress;
mod replay;
mod reuse;
mod revert;
mod rom;
mod source;
mod spans;
mod split;
mod store;
mod tx;
mod verify;
mod worker;

use tarn::pack::CODE_LIMIT;
use tarn::verify_ir::strict_candidates;
use cases::Case;
use job::{Job, Spec};
use plan::{ExportPlan, Form, FrameSet};
use rom::Rom;
use serde::Deserialize;
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// Of a whole command in a source or in what Tarn writes for it. The kernel's
/// limit for one equation is `tarn.kernelHeartbeats` in `Surface/Read/Link.lean`.
const MAX_HEARTBEATS: u64 = 64_000_000;

/// `optimizer_runs` of a manifest without the key.
const DEFAULT_RUNS: u64 = 200;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Project {
    #[serde(skip)]
    workers: Option<worker::Pool>,
    #[serde(skip)]
    jobs: usize,
    #[serde(skip)]
    opt_jobs: usize,
    /// In MB, for each process of a trial that a build can do without.
    #[serde(skip)]
    trial_memory: usize,
    #[serde(skip)]
    no_cache: bool,
    #[serde(skip)]
    strict_trials: bool,
    #[serde(skip)]
    keep_failed: bool,
    /// Whether a runtime over the EIP-170 limit is built, proved and run.
    /// Only `build` and `test` set it.
    #[serde(skip)]
    allow_oversize: bool,
    #[serde(skip)]
    reuse_lib: bool,
    #[serde(skip)]
    checker: audit::Checker,
    #[serde(skip)]
    plans: reuse::Plans,
    #[serde(skip)]
    stored: Option<store::Entry>,
    name: String,
    #[serde(default = "default_entry")]
    entry: String,
    tarn_path: Option<PathBuf>,
    tarn_git: Option<String>,
    tarn_rev: Option<String>,
    optimizer_runs: Option<u64>,
    #[serde(default)]
    build: split::Settings,
    proof_split_segments: Option<usize>,
    #[serde(default)]
    test: Vec<Case>,
    /// The [[profile]] cases, which rank the layouts.
    #[serde(default, rename = "profile")]
    profiled: Vec<Case>,
    /// The same by their name in earlier versions. `parse` moves them over.
    bench: Option<Vec<Case>>,
    /// Whether they came by that name.
    #[serde(skip)]
    old_name: bool,
    #[serde(default)]
    signatures: Vec<String>,
    #[serde(default)]
    theorems: Vec<String>,
}

/// Whether Lean reads `name` as a name and nothing else.
fn lean_name(name: &str) -> bool {
    name.split('.').all(|s| {
        s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
    })
}

/// The line of a Lean driver where it reads how many bytes an entry returns,
/// and the text for it. It is of this binary, not of a library.
const RAW_TYPE: (&str, &str) = ("-- @RAW_TYPE@\n", include_str!("project/RawType.lean"));

fn export_offset() -> usize {
    include_str!("project/Export.lean").lines().position(|l| l == "@MAIN@").unwrap()
}

fn default_entry() -> String {
    "contract".into()
}

// Lake resolves ordinary module imports directly against the source tree.
// Include relative names in the fingerprint so moves invalidate old spans.
fn sources() -> Result<Vec<PathBuf>> {
    lean_sources(Path::new("../src"))
}

fn lean_sources(root: &Path) -> Result<Vec<PathBuf>> {
    fn visit(dir: &Path, paths: &mut Vec<PathBuf>) -> Result<()> {
        for item in fs::read_dir(dir)? {
            let item = item?;
            let path = item.path();
            if item.file_type()?.is_dir() {
                // The standalone Lake package stores build products and
                // dependencies under .lake, outside its source modules.
                if path != Path::new("./.lake") {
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

    /// The keys of a stateless Tarn.toml.
    fn manifest(&self) -> String {
        let quoted = |s: &String| toml::Value::String(s.clone());
        match self {
            Self::Path(root) => format!("tarn_path = {}", quoted(root)),
            Self::Git { git, rev } => format!("tarn_git = {}\ntarn_rev = {}", quoted(git), quoted(rev)),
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
    if asked.tx { tx::init(&asked.dir, &library)? } else { init(&asked.dir, &library)? }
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

fn init(dir: &Path, library: &InitLibrary) -> Result<()> {
    if dir.join("Tarn.toml").exists() || dir.join("src/Main.lean").exists() {
        return Err("Tarn.toml or src/Main.lean already exists".into());
    }
    fs::create_dir_all(dir.join("src"))?;
    let name = init_name(dir)?;
    let library = library.manifest();
    let config = format!(
        r#"name = "{name}"
entry = "add"
optimizer_runs = 200
{library}

[[test]]
name = "two plus three"
fn = "add"
args = [2, 3]
returns = [5]

[[test]]
name = "short call"
fn = "add"
revert = ""
"#
    );
    write_new(dir.join("Tarn.toml"), config)?;
    write_new(dir.join("src/Main.lean"), include_str!("project/Main.lean"))?;
    println!(
        "Created {name} in {}\n  cd {} && tarn test",
        dir.display(),
        shell_quote(dir)
    );
    Ok(())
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

/// What a report says of a code's size.
fn headroom(len: usize) -> String {
    match CODE_LIMIT.checked_sub(len) {
        Some(left) => format!("{len} B · EIP-170 headroom {left} B"),
        None => format!("{len} B · {} B over EIP-170, not deployable", len - CODE_LIMIT),
    }
}

#[test]
fn a_report_says_how_far_a_code_is_from_the_limit() {
    assert_eq!(headroom(CODE_LIMIT), "24576 B · EIP-170 headroom 0 B");
    assert_eq!(headroom(CODE_LIMIT + 2), "24578 B · 2 B over EIP-170, not deployable");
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
    let out = if capacity::set() {
        use std::process::Stdio;
        let child = cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().map_err(|e| cannot(cmd, e))?;
        capacity::watched(child.id(), || child.wait_with_output())?.map_err(|e| cannot(cmd, e))?
    } else {
        cmd.output().map_err(|e| cannot(cmd, e))?
    };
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

/// The definition behind an entry: the wrapper of its methods where there is one.
fn lean_entry(entry: &str, module: &str) -> Result<String> {
    let source = fs::read_to_string(format!("{module}.source"))?;
    let wrapper = format!("{entry}.entry");
    Ok(if spans::wrapper(&source) == Some(wrapper.as_str()) { wrapper } else { entry.into() })
}

impl Project {
    // Pricing may omit reverts, use only [[profile]], or be disabled
    // altogether for --fast. Strict mode still checks the manifest tests
    // without changing the workload used to rank candidates.
    fn strict_checks(&self, module: &str, priced: usize) -> Result<Vec<Case>> {
        if !strict_candidates() || (self.profiled.is_empty() && priced == self.test.len()) {
            return Ok(Vec::new());
        }
        let mut checks = self.test.clone();
        if priced == 0 {
            checks.extend_from_slice(&self.profiled);
        }
        cases::resolve(&mut checks, &deploy::abi_json(&self.abi(module)?))?;
        Ok(checks)
    }

    /// The manifest, with a word on a key that earlier versions had.
    fn parse(config: &str) -> Result<Self> {
        let mut p: Self = toml::from_str(config).map_err(|e: toml::de::Error| -> Box<dyn std::error::Error> {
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
        if let Some(cases) = p.bench.take() {
            if !p.profiled.is_empty() {
                return Err("Tarn.toml has both [[bench]] and [[profile]]. They are one table: rename each [[bench]] to [[profile]]".into());
            }
            (p.profiled, p.old_name) = (cases, true);
        }
        Ok(p)
    }

    fn open() -> Result<Self> {
        let config = fs::read_to_string(if Path::new("Tarn.toml").exists() {
            "Tarn.toml"
        } else {
            "tarn.toml"
        })
        .map_err(|e| {
            format!("cannot read Tarn.toml ({e}). Run tarn init <dir> to start a project")
        })?;
        let mut p = Self::parse(&config)?;
        if p.old_name {
            eprintln!("note: [[bench]] in Tarn.toml is deprecated and now called [[profile]]: rename it, the fields are the same");
        }
        p.validate_cases()?;
        if !valid_name(&p.name) {
            return Err("name must contain only letters, digits, - and _".into());
        }
        if !p.build.frame_set().names().iter().all(|f| lean_name(f)) {
            return Err("build.frames must contain Lean names, e.g. Contract.add".into());
        }
        if p.theorems.iter().any(|name| !lean_name(name)) {
            return Err("theorems must contain Lean names, e.g. Contract.add_correct".into());
        }
        if !lean_name(&p.entry) {
            return Err("entry must be a Lean name, e.g. Contract.add".into());
        }
        if !Path::new("src/Main.lean").is_file() {
            return Err("missing src/Main.lean".into());
        }
        p.formal(Path::new("."))?;
        fs::create_dir_all(".tarn")?;
        env::set_current_dir(".tarn")?;
        lakefile::generated(Path::new("."), p.tarn_git.as_deref().zip(p.tarn_rev.as_deref()))?;
        write_changed(".gitignore", "*\n")?;
        if p.proof_split_segments == Some(0) {
            return Err("proof_split_segments must be positive".into());
        }
        p.build.validate()?;
        if let (Some(url), Some(rev)) = (&p.tarn_git, &p.tarn_rev) {
            p.stored = store::Entry::open(url, rev)?;
        }
        p.configure_library()?;
        Ok(p)
    }

    fn configure(&self) -> Result<()> {
        let dependency = self.dependency(Path::new(".."))?;
        let parts = fs::read_to_string("Artifact.modules").unwrap_or_default();
        let roots = ["Export", "Artifact", "Statements"]
            .into_iter()
            .chain(
                parts
                    .lines()
                    .filter(|s| s.starts_with("Artifact") && *s != "Artifact"),
            )
            .map(|s| toml::Value::String(s.into()))
            .collect();
        let roots = toml::Value::Array(roots);
        let mut modules = vec![];
        for file in sources()? {
            let module = file.strip_prefix("../src")?.with_extension("");
            let name = module
                .to_str()
                .ok_or("source path must be UTF-8")?
                .replace('/', ".");
            if name != "Main" {
                modules.push(toml::Value::String(name));
            }
        }
        let modules = toml::Value::Array(modules);
        let options = format!(
            r#"leanOptions = {{ maxHeartbeats = {MAX_HEARTBEATS}, maxRecDepth = 65536, weak.tarn.projectSites = true }}"#
        );
        let config = format!(
            r#"name = "contract"
defaultTargets = ["Statements"]

{dependency}

[[lean_lib]]
name = "Sources"
srcDir = "../src"
roots = {modules}
{options}

[[lean_lib]]
name = "DryRun"
{options}

[[lean_lib]]
name = "Planned"
{options}

[[lean_lib]]
name = "Refined"
{options}

[[lean_lib]]
name = "Statements"
roots = {roots}
{options}
"#
        );
        write_changed("lakefile.toml", &config).map(drop)
    }

    fn lean_entry(&self, module: &str) -> Result<String> {
        lean_entry(&self.entry, module)
    }

    /// An export in this form with the frames that the manifest asks for.
    fn plan(&self, form: Form) -> ExportPlan {
        ExportPlan { set: self.build.frame_set(), arrays: self.build.project_arrays(), form, rival: false }
    }

    fn export_source(&self, plan: &ExportPlan, module: &str) -> Result<(String, usize, String)> {
        // Keep the cold build to one Lean invocation. Remap diagnostics
        // for the embedded source back to the file the user edits.
        // Older pinned libraries need no refinement support for a plain export.
        let (library, prepare) = match plan.form {
            Form::Refined => ("import Tarn.Surface.Library", "Tarn.Library.refineEntry f"),
            _ => ("", "pure true"),
        };
        let template = include_str!("project/Export.lean");
        let check = plan.form == Form::Check;
        let (reader, output) = template.split_once("-- @OUTPUT@").unwrap();
        let template = if check {
            reader.replace("@CHECK@", "set_option tarn.checkOnly true")
        } else {
            reader.replace("@CHECK@", "") + output
        };
        let offset = export_offset();
        let main = fs::read_to_string("../src/Main.lean")?;
        let native = self.workers.is_some() && !check && module == plan.module();
        let data = if native {
            include_str!("project/Claim.lean").replace("@SOURCE@", "f")
        } else {
            String::new()
        };
        let src = template
            .replace("@DATA@", &data)
            .replace(RAW_TYPE.0, RAW_TYPE.1)
            .replace("@EMPTY_DATA@", if native {
                "IO.FS.writeFile \"@MODULE@.kernel.json\" \"\"\n    IO.FS.writeFile \"@MODULE@.spec\" \"\""
            } else { "pure ()" })
            .replace("@SERIALIZE@", if native {
                r#"IO.FS.writeFile "@MODULE@.kernel.json" (Lean.toJson $kernel).compress"#
            } else { "pure ()" })
            .replace("@CODEC@", if native { "import Tarn.Gen.KernelJson" } else { "" })
            .replace("@PROJECT_ARRAYS@", if plan.arrays {
                "set_option tarn.projectArrays true"
            } else {
                ""
            })
            .replace("@HEARTBEATS@", &MAX_HEARTBEATS.to_string())
            .replace("@OFFSET@", &offset.to_string())
            .replace("@ENTRY@", &self.entry)
            .replace("@MODULE@", module)
            .replace(
                "@OUTLINE@",
                if matches!(plan.form, Form::Outline(_)) {
                    include_str!("project/Outline.lean")
                } else {
                    ""
                },
            )
            .replace("@PLAN@", &serde_json::to_string(plan.form.placement())?)
            .replace("@LIBRARY@", library)
            .replace("@PREPARE@", prepare)
            .replace("@FRAMES@", &plan.set.json())
            .replace("@MAIN@", &main);
        Ok((src, offset, main))
    }

    /// Where the reader refuses the source: the statement and the function
    /// that it is in, and after them the calls that lead there. Each takes
    /// Lean a fraction of a second to try, so it is asked for after an error
    /// alone.
    fn blame(&self) -> Option<Vec<(String, String)>> {
        let template = include_str!("project/Blame.lean");
        let offset = template.lines().position(|l| l == "@MAIN@")?;
        let main = fs::read_to_string("../src/Main.lean").ok()?;
        let arrays = if self.build.project_arrays() { "set_option tarn.projectArrays true" } else { "" };
        let src = template
            .replace("@OFFSET@", &offset.to_string())
            .replace("@PROJECT_ARRAYS@", arrays)
            .replace("@HEARTBEATS@", &MAX_HEARTBEATS.to_string())
            .replace("@PLAN@", "\"\"")
            .replace("@ENTRY@", &self.entry)
            .replace("@MAIN@", &main);
        let _ = fs::remove_file("Blame.out");
        fs::write("Blame.lean", src).ok()?;
        // An older library has no such module.
        progress::lake_build(&["+Tarn.Surface.PreludeBlame"]).ok()?;
        // Its own errors are those that brought us here.
        lake_command().args(["env", "lean", "Blame.lean"]).output().ok()?;
        let found = fs::read_to_string("Blame.out").ok()?;
        let places: Vec<_> = found.lines().filter_map(|l| l.split_once(' ')).map(|(at, name)| (at.to_owned(), name.to_owned())).collect();
        (!places.is_empty()).then_some(places)
    }

    fn add_calldata(&self, key: &mut cache::Key) {
        for data in self.test.iter().chain(&self.profiled).filter_map(|c| c.calldata.as_ref()) {
            key.add(data);
        }
    }

    // A trial export depends on the sources and on the reader's settings,
    // which its text includes, but not on gas weights or caps.
    fn plan_key(&self) -> Result<cache::Key> {
        let mut key = cache::Key::compiler()?;
        key.add(cache::Key::library(self)?.digest());
        for path in sources()? {
            key.file(path)?;
        }
        Ok(key)
    }

    // A speculative placement only needs the reader's side files. Use
    // separate paths so different plans can be evaluated concurrently.
    // Each is held to a cap on its memory, past which it is no trial.
    fn trial_export(&self, plan: &ExportPlan, project: &cache::Key) -> Result<String> {
        let result = self.export_aside(plan, project).map_err(optimize::told);
        reuse::note(&self.plans, plan, &result);
        Ok(result?)
    }

    fn export_aside(&self, plan: &ExportPlan, project: &cache::Key) -> Result<String> {
        let (mut key, dir) = plan.aside(project);
        let module = format!("{}/Planned", dir.display());
        let (src, _, _) = self.export_source(plan, &module)?;
        key.add(&src);
        let stamp = dir.join("digest");
        let products = || -> Result<cache::Key> {
            let mut sum = key.clone();
            for ext in ["graph", "frames", "source"] {
                sum.file(format!("{module}.{ext}"))?;
            }
            Ok(sum)
        };
        if self.no_cache || !products().is_ok_and(|sum| sum.matches(&stamp)) {
            fs::create_dir_all(&dir)?;
            let file = format!("{module}.lean");
            write_changed(&file, &src)?;
            let beats = format!("-DmaxHeartbeats={MAX_HEARTBEATS}");
            // Lean holds itself to `-M` in its kernel alone, and there only
            // from time to time. So it is watched as well.
            let most = self.trial_memory.to_string();
            let args = ["-M", &most, "-Dweak.tarn.projectSites=true", "-DmaxRecDepth=65536", &beats, &file];
            capacity::within(self.trial_memory, || -> Result<()> {
                if plan.rival {
                    let path = env::join_paths(origin::search_path(Path::new("."), "LEAN_PATH")?)?;
                    run_command(Command::new("lean").env("LEAN_PATH", path).args(args)).map(drop)
                } else {
                    lake(&[&["env", "lean"][..], &args].concat())
                }
            })?;
            products()?.save(&stamp)?;
        }
        Ok(module)
    }

    // Single-contract competition has at most one inline form. Publish
    // its side files for diagnostics, leaving Lake to compile the module only
    // if verify needs to import it.
    fn stage_plan(&self, plan: &ExportPlan) -> Result<()> {
        let module = plan.module();
        let trial = self.trial_export(plan, &self.plan_key()?)?;
        let (src, _, _) = self.export_source(plan, module)?;
        write_changed(&format!("{module}.lean"), &src)?;
        for ext in ["graph", "frames", "source"] {
            fs::copy(format!("{trial}.{ext}"), format!("{module}.{ext}"))?;
        }
        Ok(())
    }

    fn export(&self, plan: &ExportPlan) -> Result<&'static str> {
        let _phase = crate::Phase::start("Lean export");
        let module = plan.module();
        let check = plan.form == Form::Check;
        let (src, offset, main) = self.export_source(plan, module)?;
        let file = format!("{module}.lean");
        write_changed(&file, &src)?;
        if let Err(e) = lake(&["build", &format!("+{module}")]) {
            // Lean's file name inside the message may be absolute, while
            // Lake prints a relative name in the diagnostic header.
            let absolute = env::current_dir()?.join(&file);
            let mut log = e
                .to_string()
                .replace(absolute.to_string_lossy().as_ref(), &file);
            for line in 1..=main.lines().count() {
                log = log.replace(
                    &format!("{file}:{}:", offset + line),
                    &format!("src/Main.lean:{line}:"),
                );
            }
            // A rejected attribute leaves no dispatcher. Keep the primary
            // type error and its source span ahead of the missing entry.
            if let Some(line) = log.lines().find(|l| l.contains("cannot infer ABI type")) {
                return Err(line.to_owned().into());
            }
            if log.contains(&format!("Unknown constant `{}`", self.entry)) {
                return Err(
                    format!("missing project entry `{}` in src/Main.lean", self.entry).into(),
                );
            }
            if let Ok(source) = fs::read_to_string(format!("{module}.source")) {
                if let Some(detail) = spans::reader_diagnostic(&source, &self.entry, &log) {
                    log = detail;
                }
            }
            if let Some(message) = spans::located_refusal(&log) {
                return Err(message.into());
            }
            return Err(log.into());
        }
        if check {
            return Ok(module);
        }
        // Lake tracks the module, but not the graph or other side effects
        // of elaboration. Repair deleted or changed side files on a hit.
        let mut key = cache::Key::default();
        key.add(&src);
        key.file(verify::olean(module))?;
        let stamp = Path::new("cache/export").join(key.digest());
        let products = || -> Result<cache::Key> {
            let mut sum = key.clone();
            for ext in ["graph", "frames", "source"] {
                sum.file(format!("{module}.{ext}"))?;
            }
            if self.workers.is_some() {
                sum.file(format!("{module}.kernel.json"))?;
                sum.file(format!("{module}.spec"))?;
            }
            Ok(sum)
        };
        let current = products();
        if current.is_err()
            || (stamp.exists() && !current.as_ref().is_ok_and(|k| k.matches(&stamp)))
        {
            lake(&["env", "lean", "-Dweak.tarn.projectSites=true", &file])?;
            products()?.save(&stamp)?;
        } else if !stamp.exists() {
            current?.save(&stamp)?;
        }
        if plan.form == Form::Refined && fs::metadata("Refined.graph")?.len() == 0 {
            return Err(refusal("export", "refine", "no applicable library equations").into());
        }
        Ok(module)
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

impl Project {
    fn check(&self) -> Result<()> {
        let started = std::time::Instant::now();
        self.export(&self.plan(Form::Check))?;
        println!("Checked {} ({:.2?})", self.name, started.elapsed());
        Ok(())
    }

    /// Compile, check the proof of the bytes and export them. The first step
    /// alone is `unproved`, and `proof_only` the others: it takes the bytes
    /// that are there and no other layout in their place.
    fn make(&self, o: &cli::Options, runs: u64) -> Result<()> {
        // The export of the bytes before. It is no part of the build's cache.
        let export = Path::new("out").join(&self.name).with_extension("sol");
        if export.exists() {
            fs::remove_file(export)?;
        }
        if o.unproved() {
            self.build(o.fast, runs, "out")?;
            println!("  {UNPROVED}");
            return Ok(());
        }
        let code = if o.proof_only { self.verify(runs)? } else { self.build_proved(o.fast, runs)? };
        self.solidity(&code)
    }

    /// Run every case. One that fails runs again, to say where it reverted,
    /// and with `trace` each one does.
    fn run_tests(&self, runs: u64, fuzz: Option<usize>, trace: bool) -> Result<()> {
        let code = self.build(true, runs, "test")?;
        let abi = deploy::abi_json(&self.abi("Export")?);
        let mut tests = self.test.clone();
        cases::resolve(&mut tests, &abi)?;
        let spans = fs::read_to_string(format!("test/{}.spans", self.name))?;
        if tests.is_empty() && fuzz.is_none() {
            if self.profiled.is_empty() {
                return Err("add a [[test]] case to Tarn.toml".into());
            }
            println!("Checking [[profile]] inputs against declared results or Lean");
            tests = self.profile_tests()?;
        }
        println!("Running {} tests in revm (execution gas)", tests.len());
        let bundle = split::Bundle::load("test", &code)?;
        let rom = self.rom("test")?;
        let base = Path::new("test").join(&self.name);
        let errors = revert::errors(&fs::read_to_string("Export.source")?)?;
        let source = std::cell::OnceCell::new();
        let frames = if trace { self.frames(&base, &spans, bundle.as_ref())? } else { vec![] };
        let mut failed = 0;
        for case in &tests {
            let ran = match case.run(&code, rom.as_ref(), bundle.as_ref()) {
                Ok(ran) => ran,
                Err(e) => {
                    failed += 1;
                    eprintln!("  FAIL  {}: {}", case.name, diag::render(&e.to_string()));
                    continue;
                }
            };
            let out = &ran.out;
            let mut lines = match &ran.wrong {
                Some(wrong) => wrong.lines(|data| revert::says(data, &errors)).to_vec(),
                None => vec![],
            };
            if ran.wrong.is_some() || trace {
                let (_, profile) = ran.world.profile(&ran.data);
                let end = profile.steps.last().map(|s| s.0).filter(|_| profile.calls.last().is_some_and(|c| c.code == evmrun::TARGET));
                if out.reverted {
                    let source = source.get_or_init(|| backtrace::Source::load(&self.entry, &base).map_err(|e| e.to_string()));
                    let call = backtrace::Reverted { data: &ran.data, value: ran.value, output: &out.output, pc: end };
                    match source {
                        Ok(source) => {
                            let (places, operands) = source.explain(&call);
                            if let (Some(operands), Some(got)) = (operands, lines.last_mut()) {
                                got.push_str(&format!(": {operands}"));
                            }
                            lines.extend(places);
                        }
                        Err(why) => lines.push(format!("The source gives no line: {why}")),
                    }
                    let data = if out.output.is_empty() { "no data".into() } else { format!("0x{}", evmrun::to_hex(&out.output)) };
                    lines.push(format!("runtime: {data}{}", end.map_or(String::new(), |pc| format!(", REVERT pc={pc:#x}"))));
                } else if out.error.is_some() {
                    lines.extend(end.and_then(|pc| spans::frame_at(&base, &self.entry, pc)).map(|at| format!("at {at}")));
                }
                if trace {
                    lines.extend(profile.tree(&frames).iter().map(|(depth, frame, spent)| {
                        let name = if frame.name == "-" { "code without a name" } else { &frame.name };
                        let times = if spent.entries > 1 { format!(" × {}", spent.entries) } else { String::new() };
                        format!("{}{name}{times} · {} gas, {} of them its own", "  ".repeat(*depth), spent.inclusive, spent.exclusive)
                    }));
                }
            }
            let details: String = lines.iter().map(|line| format!("\n    {line}")).collect();
            if ran.wrong.is_some() {
                failed += 1;
                eprintln!("  FAIL  {} ({} gas){details}", case.name, out.gas);
            } else {
                let how = if out.reverted { format!(" → revert with {}", revert::says(&out.output, &errors)) } else { String::new() };
                println!("  PASS  {} ({} gas){how}{details}", case.name, out.gas);
            }
        }
        if failed > 0 {
            return Err(format!("{failed} failed").into());
        }
        println!("{} passed", tests.len());
        if let Some(n) = fuzz {
            self.fuzz(&code, n, &spans)?;
        }
        Ok(())
    }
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
            return inspect::tx(module);
        }
        _ => {}
    }
    if cmd == "audit" && look.is_none() && rest.first().is_some_and(|s| s == "--tx") {
        let (entry, runtime, raw) = match rest {
            [_, entry, runtime] => (entry, runtime, false),
            [_, entry, runtime, flag] if flag == "--raw-entry" => (entry, runtime, true),
            _ => return Err(usage("expected audit --tx <entry> <runtime.hex> [--raw-entry]")),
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
    if let Some(project) = tx::manifest()? {
        return project.execute(cmd, rest, look).map_err(diag::tx);
    }
    if cmd == "audit" && rest.iter().any(|arg| arg.starts_with("--ethlib")) {
        return Err(usage("audit --ethlib is for stateful projects (kind = \"tx\" in Tarn.toml)"));
    }
    let rpc = match rest {
        [] => None,
        [flag, url, broadcast] if cmd == "deploy" && flag == "--rpc-url" && broadcast == "--broadcast" => Some(url.as_str()),
        _ if cmd == "deploy" => return Err(cli::misuse(cmd, "expected no option, or --rpc-url URL --broadcast")),
        _ => None,
    };
    let o = if look.is_none() && matches!(cmd, "build" | "test" | "audit") { cli::Options::parse(cmd, rest)? } else { Default::default() };
    if o.opt.is_some() {
        return Err(cli::misuse(cmd, "--opt is for stateful projects (kind = \"tx\" in Tarn.toml)"));
    }
    let trial_memory = capacity::trial(o.trial_memory, env::var_os(capacity::VARIABLE).as_deref())?;
    // Read before the project is opened, which may build the library.
    let mut supplied = o.words.iter().map(|arg| audit::input(arg)).collect::<Result<Vec<_>>>()?.into_iter();
    let mut p = Project::open()?;
    // An audit checks the pinned sources before it builds the library.
    if cmd != "audit" || look.is_some() {
        p.ensure_formal()?;
    }
    p.jobs = o.jobs
        .or_else(|| env::var("CHECK_JOBS").ok()?.parse().ok())
        .unwrap_or_else(|| auto_jobs(cpus(), host_ram_bytes()))
        .max(1);
    p.opt_jobs = o.opt_jobs.unwrap_or_else(|| cpus().min(8));
    p.trial_memory = trial_memory;
    if matches!(cmd, "build" | "test") {
        p.workers = worker::Pool::discover(&p)?;
    }
    p.reuse_lib = o.reuse_lib;
    p.checker = o.checker.unwrap_or_default();
    p.no_cache = o.no_cache;
    p.allow_oversize = o.allow_oversize;
    p.keep_failed = o.keep_failed || env::var("TARN_KEEP_FAILED").as_deref() == Ok("1");
    keep::all(p.keep_failed);
    p.strict_trials = o.strict_trials || env::var(STRICT).as_deref() == Ok("1");
    let runs = o.runs.or(p.optimizer_runs).unwrap_or(DEFAULT_RUNS);
    match (cmd, &look) {
        ("check", _) => p.check(),
        ("build", _) => p.make(&o, runs),
        ("test", _) if o.profile => p.profile(runs, o.disasm.as_ref().map(Option::as_deref)),
        ("test", _) => p.run_tests(runs, o.fuzz, o.trace),
        ("deploy", _) => p.deploy(runs, rpc),
        ("audit", None) => p.audit(supplied.next(), supplied.next()),
        ("audit", Some(cli::Look::Summary(None))) => p.inspect(false),
        ("audit", Some(cli::Look::Expanded(None))) => p.inspect(true),
        ("audit", _) => Err(cli::misuse(cmd, "a stateless project has one entry, so --summary and --expanded take no name")),
        _ => Err(usage(cli::HELP)),
    }
    .map_err(|e| diag::locate(&p, cmd, e))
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
    init(dir.path(), &InitLibrary::git(None, None)).unwrap();
    let main = fs::read_to_string(dir.path().join("src/Main.lean")).unwrap();
    for expected in [
        "open Tarn.Surface",
        "@[external]",
        "(a b : U256) : Pure U256",
        "require!",
        "tarn_do",
        "let sum ← a + b",
    ] {
        assert!(main.contains(expected), "{main}");
    }
    assert!(main.starts_with("import Tarn.Prelude\nopen Tarn.Surface\n"));
    let manifest = fs::read_to_string(dir.path().join("Tarn.toml")).unwrap();
    assert!(!manifest.contains("selector") && !manifest.contains("771602f7"));
    let mut p: Project = toml::from_str(&manifest).unwrap();
    let sig = tarn::pack::Signature::parse("add(uint256,uint256)(uint256)").unwrap();
    cases::resolve(&mut p.test, &deploy::abi_json(&[sig])).unwrap();
    let routes: Vec<_> = p.test.iter().map(|c| c.route().unwrap()).collect();
    let add = evmrun::from_hex("771602f7");
    assert_eq!(routes, [(add.clone(), 2), (add, 0)]);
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

    assert_eq!(own.manifest(), format!("tarn_git = \"{git}\"\ntarn_rev = \"{sha}\""));
    assert_eq!(own.note(RELEASED), format!("Tarn library: v{} ({sha}) of {git}", env!("CARGO_PKG_VERSION")));
    assert_eq!(other.manifest(), format!("tarn_git = \"{git}\"\ntarn_rev = \"deadbeef\""));
    assert_eq!(other.note(RELEASED), format!("Tarn library: deadbeef of {git}"));
}

#[test]
fn a_tarn_built_from_source_names_the_tag_of_its_version() {
    let tag = format!("v{}", env!("CARGO_PKG_VERSION"));

    let own = InitLibrary::git(None, None);
    let other = InitLibrary::git(Some("deadbeef"), None);

    assert_eq!(own.manifest(), format!("tarn_git = \"https://github.com/sm-stack/tarn\"\ntarn_rev = \"{tag}\""));
    assert_eq!(own.note(None), format!("Tarn library: {tag} of https://github.com/sm-stack/tarn"));
    assert!(other.manifest().ends_with("\ntarn_rev = \"deadbeef\""));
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
    assert_eq!(own.manifest(), format!("tarn_path = \"{}\"", root.display()));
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
