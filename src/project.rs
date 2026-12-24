//! The two-file project interface. All relative build paths below are inside .tarn.
mod audit;
mod bridge_digest;
mod cache;
mod cases;
mod closure;
mod deploy;
mod diag;
mod doctor;
mod ethlib;
mod fuzz;
mod foundry;
mod inspect;
mod interface;
mod keep;
mod liveness;
mod optimize;
pub(crate) use optimize::{broken, refusal};
mod pins;
mod profile;
mod progress;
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
use rom::Rom;
use serde::Deserialize;
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

const DEFAULT_MAX_HEARTBEATS: u64 = 64_000_000;

/// `optimizer_runs` of a manifest without the key.
const DEFAULT_RUNS: u64 = 200;

const INIT_USAGE: &str = "Usage: tarn init [--tx] <dir>";

const HELP: &str = "New stateful contract: tarn init --tx <dir>
New stateless contract: tarn init <dir>

Usage: tarn <command> [options]
  init [--tx] <dir> | doctor | check | inspect [--expanded] | profile [--disasm [frame]] | verify
  test [--fuzz N]
  build [--fast] [--runs N] [--verify-ir] [--strict-trials] [--keep-failed]
  ship [--fast] [--runs N]
  audit [--checker leanchecker|leap|both] [file|0xHEX [rom-file|0xHEX]]
  audit --ethlib[=assume] [--fork osaka|glamsterdam] [file|0xHEX] | ethlib fetch
  export --sol | deploy [--rpc-url URL --broadcast]

  -j N     Bound concurrent Lean jobs (default CHECK_JOBS or one for every 8 GiB of RAM, up to eight)
  --opt-jobs N  Bound Rust candidate workers (default available CPUs, up to eight)
  --strict-trials  Fail build on internal errors in optimization trials
  --keep-failed  Keep refused trials of a build under .tarn/failed too, not only compiler bugs (up to eight)
  --no-cache  Bypass Tarn caches for build, verify or audit
  --checker   Kernel checker for audit: leanchecker (default), leap, or both
  deploy   Verify and run the CREATE2 deployment script in Forge (local simulation)
  doctor   Check tools, pinned Lean version and Tarn library
  check    Elaborate the entry and check the supported subset without generating bytecode or proofs
  inspect  Print the expanded Lean entry, its dependencies, axioms, ABI and safety notes
           With --tx [module], check selectors and event topics in a Lake package
           With --expanded [name] in a Tx project, print each definition that the entry, or
           the one named, is made of, as the macros left it
           With --claim <Module.theorem> [--strict-axioms], list every definition that the
           theorem's statement reaches and fail on any axiom outside the allowed set
  Tx       Set kind = \"tx\" and entry in Tarn.toml for check, build, verify, ship, export, inspect and audit
           opt = \"size\" there, or --opt size with build or ship, asks for the fewest bytes instead of the least gas
  audit    Recheck the proof and compare deployed runtime bytes with Verified.code
           With --ethlib (Tx only), also carry the theorem to frames of Ethereum's EthLib,
           at Osaka or with --fork glamsterdam
           With --ethlib=assume, leave closed STATICCALLs and code copies as premises there
  ethlib fetch  Download the pinned EthLib sources, once for each Tarn checkout
  ship     Run check, test, build, inspect, verify and audit in order (a Tx project has no test)
  init     Create Tarn.toml and src/Main.lean
           With --tx, Tarn.toml, a Lake package in formal/ and a Foundry test for a stateful contract
  build    Select the cheapest deployable runtime, or compile quickly with --fast
  test     Build with --fast and run [[test]] cases, or check [[bench]] inputs against Lean
  export   Verify and write a standalone Solidity deployment contract with --sol
           For a Tx project, a JSON ABI, an interface and a deployment library
  profile  Measure the selected runtime across [[test]] cases: gas, calls and guards of each
           frame, in Main and in every satellite. With --disasm, also each instruction
  verify   Check the current runtime against the Lean entry (build if missing)
Low-level commands: lean evm fragment frame-plan mutants inject inline yul pack opcodes";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Project {
    #[serde(skip)]
    workers: Option<worker::Pool>,
    #[serde(skip)]
    jobs: usize,
    #[serde(skip)]
    opt_jobs: usize,
    #[serde(skip)]
    no_cache: bool,
    #[serde(skip)]
    strict_trials: bool,
    #[serde(skip)]
    keep_failed: bool,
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
    max_heartbeats: Option<u64>,
    kernel_seconds: Option<u64>,
    tarn_path: Option<PathBuf>,
    tarn_git: Option<String>,
    tarn_rev: Option<String>,
    optimizer_runs: Option<u64>,
    #[serde(default)]
    bounded_layout: bool,
    #[serde(default)]
    build: split::Settings,
    proof_split_segments: Option<usize>,
    #[serde(default)]
    test: Vec<Case>,
    #[serde(default)]
    bench: Vec<Case>,
    #[serde(default)]
    signatures: Vec<String>,
    #[serde(default)]
    theorems: Vec<String>,
}

#[derive(Clone, Debug, PartialEq)]
enum ExportPlan {
    Check,
    Spec,
    Inline(String),
    Refined,
}

impl ExportPlan {
    fn module(&self) -> &'static str {
        match self {
            Self::Check => "DryRun",
            Self::Spec => "Export",
            Self::Inline(_) => "Planned",
            Self::Refined => "Refined",
        }
    }

    fn frames(&self) -> &str {
        match self {
            Self::Inline(names) => names,
            _ => "",
        }
    }

    fn from_frames(frames: String) -> Self {
        if frames.is_empty() {
            Self::Spec
        } else {
            Self::Inline(frames)
        }
    }

    fn load(base: &Path) -> Result<Self> {
        let frames = fs::read_to_string(base.with_extension("frames"))?;
        let marker = base.with_extension("refinement");
        if marker.try_exists()? {
            if !frames.is_empty() || fs::read_to_string(marker)? != "library-v1\n" {
                return Err("invalid refinement plan. Run tarn build".into());
            }
            Ok(Self::Refined)
        } else {
            Ok(Self::from_frames(frames))
        }
    }

    fn save(&self, base: &Path) -> Result<()> {
        write_new(base.with_extension("frames"), self.frames())?;
        let marker = base.with_extension("refinement");
        if self == &Self::Refined {
            write_new(marker, "library-v1\n")?;
        } else if marker.try_exists()? {
            fs::remove_file(marker)?;
        }
        Ok(())
    }
}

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

/// Where a new project finds the library: the checkout this binary was built
/// in or, for a release binary without one, the commit of the release.
#[derive(Debug, PartialEq)]
enum InitLibrary {
    Path(String),
    Git { git: String, rev: String },
}

impl InitLibrary {
    fn find() -> Self {
        let root = env!("CARGO_MANIFEST_DIR");
        Self::choose(
            root,
            Path::new(root).join("formal/lakefile.toml").is_file(),
            option_env!("TARN_RELEASE_GIT"),
            option_env!("TARN_RELEASE_REV"),
        )
    }

    fn choose(
        manifest_dir: &str,
        has_local_formal: bool,
        release_git: Option<&str>,
        release_rev: Option<&str>,
    ) -> Self {
        match (release_git, release_rev) {
            (Some(git), Some(rev)) if !has_local_formal && !git.is_empty() && !rev.is_empty() => {
                Self::Git { git: git.into(), rev: rev.into() }
            }
            _ => Self::Path(manifest_dir.into()),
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

fn init(dir: &Path) -> Result<()> {
    if dir.join("Tarn.toml").exists() || dir.join("src/Main.lean").exists() {
        return Err("Tarn.toml or src/Main.lean already exists".into());
    }
    fs::create_dir_all(dir.join("src"))?;
    let name = init_name(dir)?;
    let library = InitLibrary::find().manifest();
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
    let failed = |e| format!("cannot write {}: {e}", path.display());
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir).map_err(failed)?;
    }
    Ok(fs::write(path, data).map_err(failed)?)
}

// Exit 1 is an ordinary layout refusal. Panic exits 101, and an
// abort or signal has no exit code. Preserve verifier diagnostics even
// when the candidate reports one through the ordinary error path.
fn fatal_candidate(code: Option<i32>, stderr: &str, strict: bool, verify: bool) -> bool {
    (strict || verify) && stderr.contains("invalid IR ") || strict && code != Some(1)
}

#[test]
fn strict_candidate_failure_classification() {
    assert!(!fatal_candidate(Some(1), "stack too deep", true, true));
    assert!(fatal_candidate(Some(1), "invalid IR after placement", true, false));
    assert!(fatal_candidate(Some(1), "invalid IR after placement", false, true));
    assert!(fatal_candidate(Some(101), "panicked", true, false));
    assert!(fatal_candidate(None, "", true, false));
    assert!(!fatal_candidate(Some(101), "panicked", false, false));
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
    let out = cmd
        .output()
        .map_err(|e| format!("cannot run {cmd:?}: {e}"))?;
    if !out.status.success() {
        if cmd.get_args().next() == Some("__candidate".as_ref()) {
            let stderr = String::from_utf8_lossy(&out.stderr);
            if fatal_candidate(out.status.code(), &stderr, strict_candidates(), tarn::verify_ir::enabled()) {
                if let Some(out) = cmd.get_args().nth(2) {
                    keep::failed(Path::new(out), &stderr);
                    keep::report();
                }
                panic!("optimizer candidate failed ({}) {cmd:?}\n{stderr}", out.status);
            }
        }
        return Err(format!(
            "{cmd:?} failed\n{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
        .into());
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

fn lake(args: &[&str]) -> Result<()> {
    // Lean 4.36 can crash in findOLean when concurrent replay tasks
    // release shared import regions (observed on both macOS and Linux).
    // Keep every named check, but isolate their lifetimes. Full --fresh
    // replay takes a single module and is unchanged.
    if let ["env", "leanchecker", modules @ ..] = args {
        if modules.len() > 1 && modules.iter().all(|m| !m.starts_with('-')) {
            for module in modules {
                run_command(Command::new("lake").args(["env", "leanchecker", *module]))?;
            }
            return Ok(());
        }
    }
    run_command(Command::new("lake").args(args)).map(drop)
}

/// The definition behind an entry: the wrapper of its methods where there is one.
fn lean_entry(entry: &str, module: &str) -> Result<String> {
    let source = fs::read_to_string(format!("{module}.source"))?;
    let wrapper = format!("{entry}.entry");
    Ok(if spans::wrapper(&source) == Some(wrapper.as_str()) { wrapper } else { entry.into() })
}

impl Project {
    // Pricing may omit reverts, use only benchmarks, or be disabled
    // altogether for --fast. Strict mode still checks the manifest tests
    // without changing the workload used to rank candidates.
    fn strict_checks(&self, module: &str, priced: usize) -> Result<Vec<Case>> {
        if !strict_candidates() || (self.bench.is_empty() && priced == self.test.len()) {
            return Ok(Vec::new());
        }
        let mut checks = self.test.clone();
        if priced == 0 {
            checks.extend_from_slice(&self.bench);
        }
        cases::resolve(&mut checks, &deploy::abi_json(&self.abi(module)?))?;
        Ok(checks)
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
        let mut p: Self = toml::from_str(&config)?;
        p.validate_cases()?;
        if !valid_name(&p.name) {
            return Err("name must contain only letters, digits, - and _".into());
        }
        let lean_name = |name: &str| name.split('.').all(|s| {
            s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
                && s.chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
        });
        if p.build.frames.iter().any(|f| !lean_name(f)) {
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
            r#"leanOptions = {{ maxHeartbeats = {}, maxRecDepth = 65536, weak.tarn.kernelSeconds = {}, weak.tarn.projectSites = true }}"#,
            self.max_heartbeats.unwrap_or(DEFAULT_MAX_HEARTBEATS),
            self.kernel_seconds.unwrap_or(30)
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

    fn export_source(&self, plan: &ExportPlan, module: &str) -> Result<(String, usize, String)> {
        // Keep the cold build to one Lean invocation. Remap diagnostics
        // for the embedded source back to the file the user edits.
        // Older pinned libraries need no refinement support for a plain export.
        let (library, prepare) = match plan {
            ExportPlan::Refined => ("import Tarn.Surface.Library", "Tarn.Library.refineEntry f"),
            _ => ("", "pure true"),
        };
        let template = include_str!("project/Export.lean");
        let check = plan == &ExportPlan::Check;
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
            .replace("@EMPTY_DATA@", if native {
                "IO.FS.writeFile \"@MODULE@.kernel.json\" \"\"\n    IO.FS.writeFile \"@MODULE@.spec\" \"\""
            } else { "pure ()" })
            .replace("@SERIALIZE@", if native {
                r#"IO.FS.writeFile "@MODULE@.kernel.json" (Lean.toJson $kernel).compress"#
            } else { "pure ()" })
            .replace("@CODEC@", if native { "import Tarn.Gen.KernelJson" } else { "" })
            .replace("@PROJECT_ARRAYS@", if self.build.project_arrays() {
                "set_option tarn.projectArrays true"
            } else {
                ""
            })
            .replace(
                "@HEARTBEATS@",
                &self.max_heartbeats.unwrap_or(DEFAULT_MAX_HEARTBEATS).to_string(),
            )
            .replace("@SECONDS@", &self.kernel_seconds.unwrap_or(30).to_string())
            .replace("@OFFSET@", &offset.to_string())
            .replace("@ENTRY@", &self.entry)
            .replace("@MODULE@", module)
            .replace(
                "@OUTLINE@",
                if plan.frames().starts_with('+') {
                    include_str!("project/Outline.lean")
                } else {
                    ""
                },
            )
            .replace("@PLAN@", &serde_json::to_string(plan.frames())?)
            .replace("@LIBRARY@", library)
            .replace("@PREPARE@", prepare)
            .replace("@FRAMES@", &serde_json::to_string(&self.build.frames)?)
            .replace("@MAIN@", &main);
        Ok((src, offset, main))
    }

    fn add_calldata(&self, key: &mut cache::Key) {
        for data in self.test.iter().chain(&self.bench).filter_map(|c| c.calldata.as_ref()) {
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
    fn trial_export(&self, plan: &ExportPlan, project: &cache::Key) -> Result<String> {
        let result = self.export_aside(plan, project);
        reuse::note(&self.plans, plan, &result);
        result
    }

    fn export_aside(&self, plan: &ExportPlan, project: &cache::Key) -> Result<String> {
        let mut key = project.clone();
        key.add(plan.frames());
        let dir = Path::new("cache/plans").join(key.digest());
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
            lake(&[
                "env",
                "lean",
                "-Dweak.tarn.projectSites=true",
                "-DmaxRecDepth=65536",
                &format!(
                    "-DmaxHeartbeats={}",
                    self.max_heartbeats.unwrap_or(DEFAULT_MAX_HEARTBEATS)
                ),
                &format!(
                    "-Dweak.tarn.kernelSeconds={}",
                    self.kernel_seconds.unwrap_or(30)
                ),
                &file,
            ])?;
            products()?.save(&stamp)?;
        }
        Ok(module)
    }

    // Single-contract competition has at most one inline form. Publish
    // its side files for diagnostics, leaving Lake to compile Planned only
    // if verify needs to import it.
    fn stage_plan(&self, plan: &ExportPlan) -> Result<()> {
        let trial = self.trial_export(plan, &self.plan_key()?)?;
        let (src, _, _) = self.export_source(plan, "Planned")?;
        write_changed("Planned.lean", &src)?;
        for ext in ["graph", "frames", "source"] {
            fs::copy(format!("{trial}.{ext}"), format!("Planned.{ext}"))?;
        }
        Ok(())
    }

    fn export(&self, plan: &ExportPlan) -> Result<&'static str> {
        let module = plan.module();
        let check = plan == &ExportPlan::Check;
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
        if plan == &ExportPlan::Refined && fs::metadata("Refined.graph")?.len() == 0 {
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
        self.export(&ExportPlan::Check)?;
        println!("Checked {} ({:.2?})", self.name, started.elapsed());
        Ok(())
    }

    fn ship(&mut self, fast: bool, runs: u64) -> Result<()> {
        println!("==> check");
        self.check()?;
        println!("==> test");
        self.run_tests(runs, None)?;
        println!("==> build");
        self.build(fast, runs, "out")?;
        println!("==> inspect");
        self.inspect(false)?;
        println!("==> verify");
        self.verify(runs)?;
        println!("==> audit");
        self.audit(None, None)
    }

    fn run_tests(&self, runs: u64, fuzz: Option<usize>) -> Result<()> {
        let code = self.build(true, runs, "test")?;
        let abi = deploy::abi_json(&self.abi("Export")?);
        let mut tests = self.test.clone();
        cases::resolve(&mut tests, &abi)?;
        let spans = fs::read_to_string(format!("test/{}.spans", self.name))?;
        if tests.is_empty() && fuzz.is_none() {
            if self.bench.is_empty() {
                return Err("add a [[test]] case to Tarn.toml".into());
            }
            println!("Checking benchmark inputs against declared results or Lean");
            tests = self.benchmark_tests()?;
        }
        println!("Running {} tests in revm (execution gas)", tests.len());
        let bundle = split::Bundle::load("test", &code)?;
        let rom = self.rom("test")?;
        let trace = revert::Trace::load(&self.entry)?;
        let mut failed = 0;
        for case in &tests {
            let result = case.check(&code, &spans, rom.as_ref(), bundle.as_ref(), &trace);
            if let Err(e) = result {
                failed += 1;
                eprintln!("  FAIL  {} — {}", case.name, diag::render(&e.to_string()));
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

fn usage(message: impl Into<String>) -> Box<dyn std::error::Error> {
    diag::Failure::new(diag::Class::Usage, message).into()
}

fn execute(args: &[String]) -> Result<()> {
    let (cmd, mut rest) = (&args[0], &args[1..]);
    if matches!(cmd.as_str(), "-h" | "--help") || rest == ["--help"] {
        println!("{HELP}");
        return Ok(());
    }
    if cmd == "inspect" {
        if let Some(claim) = closure::request(rest).map_err(|e| usage(e.to_string()))? {
            return claim.execute();
        }
    }
    if cmd == "inspect" && rest.first().is_some_and(|s| s == "--tx") {
        return match rest {
            [_] => inspect::tx("Main"),
            [_, module] => inspect::tx(module),
            _ => Err(usage("expected inspect --tx [module]")),
        };
    }
    if cmd == "audit" && rest.first().is_some_and(|s| s == "--tx") {
        let (entry, runtime, raw) = match rest {
            [_, entry, runtime] => (entry, runtime, false),
            [_, entry, runtime, flag] if flag == "--raw-entry" => (entry, runtime, true),
            _ => return Err(usage("expected audit --tx <entry> <runtime.hex> [--raw-entry]")),
        };
        let supplied = audit::input(runtime)?;
        return audit::tx(entry, raw, audit::Claim { code: &supplied, embedded: &[], immutables: 0, creation: None, files: &["Witness".into(), "Creation".into()], export: false }, true).map(drop);
    }
    if cmd == "init" {
        return match rest {
            [flag, dir] if flag == "--tx" && !dir.starts_with('-') => tx::init(Path::new(dir), &InitLibrary::find()),
            [dir] if !dir.starts_with('-') => init(Path::new(dir)),
            _ => Err(usage(INIT_USAGE)),
        };
    }
    if cmd == "doctor" && rest.is_empty() {
        return doctor::run();
    }
    if cmd == "ethlib" {
        return match rest {
            [what] if what == "fetch" => ethlib::fetch(),
            _ => Err(usage("expected ethlib fetch")),
        };
    }
    if let Some(project) = tx::manifest()? {
        return project.execute(cmd, rest).map_err(diag::tx);
    }
    if cmd == "audit" && rest.iter().any(|arg| arg.starts_with("--ethlib")) {
        return Err(usage("audit --ethlib is for stateful projects (kind = \"tx\" in Tarn.toml)"));
    }
    let mut jobs = None;
    let mut opt_jobs = None;
    let mut no_cache = false;
    let mut strict_trials = false;
    let mut keep_failed = false;
    let mut reuse_lib = false;
    let mut checker = None;
    let mut positional = vec![];
    if matches!(cmd.as_str(), "build" | "verify" | "audit") {
        while let Some((arg, more)) = rest.split_first() {
            rest = more;
            match arg.as_str() {
                "-j" | "--opt-jobs" => {
                    let slot = if arg == "-j" { &mut jobs } else { &mut opt_jobs };
                    if slot.is_some() {
                        return Err(usage(format!("duplicate {arg}")));
                    }
                    let error = || usage(format!("{arg} expects a positive integer"));
                    let (n, more) = rest.split_first().ok_or_else(error)?;
                    *slot = Some(n.parse::<usize>().ok().filter(|&n| n > 0).ok_or_else(error)?);
                    rest = more;
                }
                "--strict-trials" if cmd == "build" && !strict_trials => strict_trials = true,
                "--keep-failed" if cmd == "build" && !keep_failed => keep_failed = true,
                "--no-cache" if !no_cache => no_cache = true,
                "--checker" if cmd == "audit" => {
                    if checker.is_some() {
                        return Err(usage("duplicate --checker"));
                    }
                    let (value, more) = rest
                        .split_first()
                        .ok_or_else(|| usage("--checker expects leanchecker, leap or both"))?;
                    checker = Some(audit::Checker::parse(value).map_err(|e| usage(e.to_string()))?);
                    rest = more;
                }
                // Internal regression harness only. No ambient configuration
                // (environment, manifest or cache) can select this mode.
                "--test-reuse-lib" if cmd == "audit" && !reuse_lib => reuse_lib = true,
                _ => positional.push(arg.clone()),
            }
        }
        rest = &positional;
    }
    let open = || -> Result<Project> {
        let mut p = Project::open()?;
        // Standalone audit checks the pinned sources before building the library.
        if cmd != "audit" {
            p.ensure_formal()?;
        }
        p.jobs = jobs
            .or_else(|| env::var("CHECK_JOBS").ok()?.parse().ok())
            .unwrap_or_else(|| auto_jobs(cpus(), host_ram_bytes()))
            .max(1);
        p.opt_jobs = opt_jobs.unwrap_or_else(|| cpus().min(8));
        if matches!(cmd.as_str(), "build" | "verify" | "ship" | "test") {
            p.workers = worker::Pool::discover(&p)?;
        }
        p.reuse_lib = reuse_lib;
        p.checker = checker.unwrap_or_default();
        p.no_cache = no_cache;
        p.keep_failed = keep_failed || env::var("TARN_KEEP_FAILED").as_deref() == Ok("1");
        keep::all(p.keep_failed);
        p.strict_trials = strict_trials || env::var("TARN_STRICT_TRIALS").as_deref() == Ok("1");
        Ok(p)
    };
    if cmd == "audit" && rest.len() <= 2 {
        let supplied = rest.first().map(|arg| audit::input(arg)).transpose()?;
        let rom = rest.get(1).map(|arg| audit::input(arg)).transpose()?;
        let mut p = open()?;
        return p.audit(supplied, rom).map_err(|e| diag::locate(&p, cmd, e));
    }
    let (mut fast, mut runs) = (false, None);
    while matches!(cmd.as_str(), "build" | "ship") && !rest.is_empty() {
        match rest {
            [a, more @ ..] if a == "--fast" && !fast => {
                fast = true;
                rest = more;
            }
            [a, value, more @ ..] if a == "--runs" && runs.is_none() => {
                runs = Some(
                    value
                        .parse::<u64>()
                        .map_err(|_| usage("--runs expects a nonnegative integer"))?,
                );
                rest = more;
            }
            _ => return Err(usage(HELP)),
        }
    }
    let mut fuzz = None;
    if cmd == "test" && rest.len() == 2 && rest[0] == "--fuzz" {
        fuzz = Some(
            rest[1]
                .parse::<usize>()
                .ok()
                .filter(|&n| n > 0)
                .ok_or_else(|| usage("--fuzz expects a positive integer"))?,
        );
        rest = &[];
    }
    if cmd == "export" {
        if rest != ["--sol"] {
            return Err(usage(HELP));
        }
        rest = &[];
    }
    if cmd == "deploy" && !rest.is_empty() {
        let [flag, url, broadcast] = rest else {
            return Err(usage(HELP));
        };
        if flag != "--rpc-url" || broadcast != "--broadcast" {
            return Err(usage(HELP));
        }
        let p = open()?;
        return p.deploy(p.optimizer_runs.unwrap_or(DEFAULT_RUNS), Some(url));
    }
    let expanded = cmd == "inspect" && rest == ["--expanded"];
    if expanded {
        rest = &[];
    }
    let disasm = match rest {
        [flag] if cmd == "profile" && flag == "--disasm" => Some(None),
        [flag, frame] if cmd == "profile" && flag == "--disasm" => Some(Some(frame.as_str())),
        _ => None,
    };
    if disasm.is_some() {
        rest = &[];
    }
    if cmd == "init" || !rest.is_empty() {
        return Err(usage(HELP));
    }
    let mut p = open()?;
    let runs = runs.or(p.optimizer_runs).unwrap_or(DEFAULT_RUNS);
    match cmd.as_str() {
        "inspect" => p.inspect(expanded),
        "check" => p.check(),
        "build" => p.build(fast, runs, "out").map(drop),
        "test" => p.run_tests(runs, fuzz),
        "ship" => p.ship(fast, runs),
        "profile" => p.profile(runs, disasm),
        "deploy" => p.deploy(runs, None),
        "verify" => p.verify(runs).map(drop),
        "export" => p.solidity(runs),
        _ => return Err(usage(HELP)),
    }
    .map_err(|e| diag::locate(&p, cmd, e))
}

pub fn run(args: &[String]) {
    // Before any thread or child of this process.
    if env::var_os("LEAN_NUM_THREADS").is_none() {
        env::set_var("LEAN_NUM_THREADS", lean_threads(cpus()).to_string());
    }
    if let Err(e) = execute(args) {
        let (text, class) = diag::report(&*e);
        eprintln!("tarn: {text}");
        std::process::exit(if class == Some(diag::Class::Usage) { 2 } else { 1 });
    }
}

#[test]
fn init_surface_named_routes() {
    let dir = tempfile::tempdir().unwrap();
    init(dir.path()).unwrap();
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
fn ship_usage_and_invalid_options() {
    assert!(HELP.contains("ship [--fast] [--runs N]"));
    for options in [
        "--fast --fast",
        "--runs",
        "--runs -1",
        "--runs 0 --runs 1",
        "--fuzz 5",
    ] {
        let args = format!("ship {options}")
            .split_whitespace()
            .map(str::to_owned)
            .collect::<Vec<_>>();
        let err = execute(&args).unwrap_err().to_string();
        assert!(err == HELP || err.contains("--runs expects"), "{err}");
    }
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

#[test]
fn init_library_config_uses_release_pin_when_local_formal_missing() {
    let local = InitLibrary::choose(
        "/repo",
        true,
        Some("https://github.com/sm-stack/tarn.git"),
        Some("deadbeef"),
    );
    assert_eq!(local.manifest(), "tarn_path = \"/repo\"");

    let release = InitLibrary::choose(
        "/runner/work/tarn",
        false,
        Some("https://github.com/sm-stack/tarn.git"),
        Some("deadbeef"),
    );
    assert_eq!(
        release.manifest(),
        "tarn_git = \"https://github.com/sm-stack/tarn.git\"\ntarn_rev = \"deadbeef\""
    );
}

#[test]
fn audit_checker_invalid_options() {
    assert!(HELP.contains("audit [--checker leanchecker|leap|both]"));
    for options in [
        "--checker",
        "--checker bogus",
        "--checker leap --checker both",
    ] {
        let args = format!("audit {options}")
            .split_whitespace()
            .map(str::to_owned)
            .collect::<Vec<_>>();
        let err = execute(&args).unwrap_err().to_string();
        assert!(
            err.contains("--checker") || err.contains("duplicate --checker"),
            "{err}"
        );
    }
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
