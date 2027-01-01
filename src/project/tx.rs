//! The project uses an ordinary Lake package in src/. Main defines the
//! entry, Witness is generated and Statements composes the checked segments.
use super::*;
use std::collections::BTreeMap;

const PLACED: &str = "../out/Witness.placed";

const SATELLITES: &str = "../out/Witness.satellites";

/// Adopt only a returning layout for which the generator produced the
/// checked block interfaces. Recompute all deployment addresses here.
fn install_procedures(name: &str) -> Result<()> {
    let text = fs::read_to_string(SATELLITES)?;
    let children = text.lines().skip(1).map(|row| {
        let (_, hex) = row.rsplit_once(' ').ok_or("missing procedure code")?;
        bytes(hex)
    }).collect::<Result<Vec<_>>>()?;
    let root = audit::input("../out/Witness.hex")?;
    tarn::codegen::Placement::largest_prefix(&root, &children)?;
    if children.is_empty() {
        return Err("expected returning word procedures".into());
    }
    let code: Vec<_> = children.iter().map(Vec::as_slice).collect();
    let creation = deploy::creation(&root, &code)?;
    let addresses = packed::write_accounts(name, &root, &creation, &code)?;
    write_changed(PLACED, &serde_json::to_string(&addresses[1..])?)?;
    Ok(())
}

pub(super) fn returning() -> bool {
    Path::new(PLACED).is_file()
}

/// A returning layout records only the deployed addresses in order.
/// The audit derives the entire interface from the runtime files.
fn placed() -> Result<Option<Vec<String>>> {
    if !Path::new(PLACED).try_exists()? { return Ok(None); }
    if packed::built() || Path::new("../out/facets.json").try_exists()? {
        return Err("conflicting account layouts".into());
    }
    Ok(Some(serde_json::from_str(&fs::read_to_string(PLACED)?)?))
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub(super) enum Fork {
    Osaka,
    #[default]
    Glamsterdam,
}

impl Fork {
    fn byte_gas(self) -> u64 {
        match self {
            Fork::Osaka => tarn::codegen::OSAKA_BYTE,
            Fork::Glamsterdam => tarn::codegen::GLAMSTERDAM_BYTE,
        }
    }
}

/// What a build prefers where bytes and the gas of a call disagree.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub(super) enum Goal {
    #[default]
    Gas,
    /// The fewest bytes: a layout may cost a way a few gas more, and what
    /// the code repeats is shared.
    Size,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Search {
    Fast,
    Scout,
    Full,
}

enum Cut {
    Installed,
    Refused(String),
}

/// What a build takes: the runs a byte is spread over and the goal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Asked {
    runs: u64,
    goal: Goal,
}

impl Project {
    /// What a deployed byte costs where layouts are compared.
    pub(super) fn price(&self) -> String {
        closure::price(&format!("{:?}", self.fork), self.fork.byte_gas(), "`fork` of Tarn.toml")
    }
}

pub(super) fn manifest() -> Result<Option<Project>> {
    let Some(path) = ["Tarn.toml", "tarn.toml"]
        .into_iter()
        .find(|p| Path::new(p).is_file())
    else {
        return Ok(None);
    };
    let config = fs::read_to_string(path)?;
    let p = Project::parse(&config)?;
    if !valid_name(&p.name) || ![Some(&p.entry), p.constructor.as_ref(), p.namespace.as_ref()]
        .into_iter().flatten().all(|name| lean_name(name)) {
        return Err("expected a project name and Lean names of the entry and any constructor and namespace".into());
    }
    let src = Path::new("src");
    lakefile::check(src)?;
    Ok(Some(p))
}


/// Inspect the selected declaration only after checking the package and
/// refreshing the elaborator configuration. Raw entries have no ABI table.
fn raw_entry(src: &Path, entry: &str) -> Result<bool> {
    progress::lake_build_in(src, &["+Main"])?;
    lakefile::check(src)?;
    let driver = include_str!("Entry.lean").replace("@ENTRY@", entry);
    write_new(src.join(".lake/Entry.lean"), driver)?;
    let log = run_command(lake_command().current_dir(src).args(["env", "lean", ".lake/Entry.lean"]))?;
    match String::from_utf8(log)?.lines().rev().find_map(|line| line.strip_prefix("Tarn entry ")) {
        Some("raw") => Ok(true),
        Some("table") => Ok(false),
        _ => Err("missing entry declaration".into()),
    }
}

/// The `[[require]]` of a new Lake package. It is the one place that names
/// the library.
fn requirement(library: &InitLibrary) -> String {
    let quoted = |s: &str| toml::Value::String(s.into());
    match library {
        InitLibrary::Path(root) => format!(
            "# A path of this machine. Before you share the project, put these in its place:
#   git = \"{REPOSITORY}\"
#   rev = \"<release tag or full commit SHA>\"
#   subDir = \"formal\"
[[require]]
name = \"tarn\"
path = {}
",
            quoted(&format!("{root}/formal"))
        ),
        InitLibrary::Git { git, rev } => format!(
            "[[require]]\nname = \"tarn\"\ngit = {}\nrev = {}\nsubDir = \"formal\"\n",
            quoted(git), quoted(rev)
        ),
    }
}

/// Where Lake has the library of the package in `src`, or will put it.
pub(super) fn library(formal: &Path) -> Option<PathBuf> {
    let lakefile = fs::read_to_string(formal.join("lakefile.toml")).ok()?.parse::<toml::Table>().ok()?;
    let require = lakefile.get("require")?.as_array()?.iter().find(|r| r.get("name").and_then(|n| n.as_str()) == Some("tarn"))?;
    let key = |name: &str| require.get(name).and_then(|value| value.as_str());
    match key("path") {
        Some(path) => Some(formal.join(path)),
        None => key("git").map(|_| formal.join(".lake/packages/tarn").join(key("subDir").unwrap_or_default())),
    }
}

/// Create a counter that `tarn build` and `tarn test` take as it is.
pub(super) fn init(dir: &Path, library: &InitLibrary) -> Result<()> {
    let own = ["Tarn.toml", "src/lakefile.toml", "src/lean-toolchain", "src/Main.lean", "src/Statements.lean", "src/Spec.lean", "foundry.toml"];
    if let Some(file) = own.iter().find(|f| dir.join(f).exists()) {
        return Err(format!("{file} already exists").into());
    }
    // Strict claims compare the toolchain with the library's.
    let toolchain = match library {
        InitLibrary::Path(root) => fs::read_to_string(Path::new(root).join("formal/lean-toolchain"))?,
        InitLibrary::Git { .. } => include_str!("../../formal/lean-toolchain").to_owned(),
    };
    fs::create_dir_all(dir)?;
    let name = init_name(dir)?;
    let contract = foundry::contract_name(&name);
    let test = format!("test/{contract}.t.sol");
    if dir.join(&test).exists() {
        return Err(format!("{test} already exists").into());
    }
    // Lake refuses a package that requires one of its own name.
    let package = if name == "tarn" { "contract" } else { &name };
    let manifest = format!(
        "name = \"{name}\"\nentry = \"dispatch\"\nconstructor = \"create\"\noptimizer_runs = 200\n"
    );
    let lakefile = format!(
        "name = \"{package}\"\ndefaultTargets = [\"Statements\"]\n\n{}
[[lean_lib]]\nname = \"Statements\"\nroots = [\"Main\", \"Statements\", \"Witness\", \"Creation\", \"Spec\"]\n",
        requirement(library)
    );
    let solidity = include_str!("tx-init/Test.sol").replace("@NAME@", &contract);
    fs::create_dir_all(dir.join("src"))?;
    fs::create_dir_all(dir.join("test"))?;
    let texts = [
        &manifest, &lakefile, &toolchain, include_str!("tx-init/Main.lean"), include_str!("tx-init/Statements.lean"),
        include_str!("tx-init/Spec.lean"), include_str!("tx-init/foundry.toml"),
    ];
    for (file, text) in own.iter().zip(texts).chain([(&test.as_str(), solidity.as_str())]) {
        write_new(dir.join(file), text)?;
    }
    let ignored = concat!(".tarn/\n", include_str!("tx-init/gitignore"));
    println!("Created {name} in {}", dir.display());
    // A repository often has one already, and its lines are not ours to change.
    if dir.join(".gitignore").exists() {
        let lines: Vec<_> = ignored.lines().filter(|l| !l.is_empty() && !l.starts_with('#')).collect();
        println!("Your .gitignore is as it was. Add to it: {}", lines.join(" "));
    } else {
        write_new(dir.join(".gitignore"), ignored)?;
    }
    println!("\nNext:\n  cd {}\n  tarn check\n  tarn build\n  tarn test\n  tarn audit\n", shell_quote(dir));
    println!("{}", library_note(&dir.join("src")));
    Ok(())
}

/// What the first commands of a new project wait for. `build` generates a proof,
/// for which `check` alone has not built the library.
fn library_note(formal: &Path) -> &'static str {
    if progress::library_built(formal, &["Constructor", "Generate"]) {
        "The Tarn library is built already, so these are ready to run."
    } else {
        "The first run also compiles the Tarn library, which may take a few minutes."
    }
}

/// The selector of each method that `weights` names, by its name or by its
/// signature, among the `methods` of the project.
fn weighted(weights: &BTreeMap<String, u32>, methods: &[(String, u32)]) -> Result<Vec<(u32, u32)>> {
    let mut found: BTreeMap<u32, (&str, u32)> = BTreeMap::new();
    for (name, &weight) in weights {
        let named: BTreeMap<u32, &str> = methods.iter()
            .filter(|(sig, _)| sig == name || sig.split('(').next() == Some(name)).map(|(sig, id)| (*id, sig.as_str())).collect();
        let id = match named.len() {
            1 => *named.keys().next().expect("one"),
            0 => return Err(format!("[weights] in Tarn.toml names {name}, which is no method. There are: {}", methods.iter().map(|m| &m.0[..]).collect::<Vec<_>>().join(", ")).into()),
            _ => return Err(format!("[weights] in Tarn.toml names {name}, which is several methods. Name one by its signature: {}", named.values().map(|sig| format!("\"{sig}\"")).collect::<Vec<_>>().join(", ")).into()),
        };
        if let Some((other, _)) = found.insert(id, (name, weight)) {
            return Err(format!("[weights] in Tarn.toml has two weights for one method: {other} and {name}").into());
        }
    }
    Ok(found.into_iter().map(|(id, (_, weight))| (id, weight)).collect())
}

/// The lines of a trace that name methods by their selectors.
const NAMING: [&str; 4] = ["  [fit]", "  [weights]", "  [region]", "  [proof]"];

/// A trace of the optimizer with the methods for the selectors that it names.
fn with_names(trace: &str, methods: &[(String, u32)]) -> String {
    let line = |line: &str| {
        if !NAMING.iter().any(|of| line.starts_with(of)) { return line.to_string(); }
        let mut parts = line.split("0x");
        let first = parts.next().unwrap_or_default().to_string();
        parts.fold(first, |said, rest| {
            let id = rest.get(..8).and_then(|id| u32::from_str_radix(id, 16).ok());
            match id.and_then(|id| methods.iter().find(|m| m.1 == id)) {
                Some((sig, _)) => format!("{said}{sig}{}", &rest[8..]),
                None => format!("{said}0x{rest}"),
            }
        })
    };
    trace.lines().map(line).collect::<Vec<_>>().join("\n")
}

/// What to say where Statements names the blocks of the code and has another
/// number of names. The library names them after the methods without a list.
fn block_names(statements: &str, entry: &str, blocks: usize) -> Option<String> {
    let (_, rest) = statements.split_once(&format!("\ntx_segments {entry} "))?;
    // The list ends the command, and is not one of a command below.
    let (list, _) = rest.split("\ntx_").next()?.split_once("states [")?.1.split_once(']')?;
    let had = list.split(',').filter(|n| !n.trim().is_empty()).count();
    (had != blocks).then(|| format!("The code has {blocks} blocks to name, and src/Statements.lean names {had} after `states`. Leave the list out, and each is called after its method, or give one name for each."))
}

/// Build `modules` and run one step of TxProbe.lean on them, in one Lean
/// process that imports nothing of the project itself.
pub(super) fn probe(modules: &[&str], step: &str) -> Result<String> {
    probe_after(modules, step, || Ok(())).map(|(report, ())| report)
}

/// As `probe`, with `between` after the build and before Lean loads what it
/// built.
pub(super) fn probe_after<T>(modules: &[&str], step: &str, between: impl FnOnce() -> Result<T>) -> Result<(String, T)> {
    built(&[&["+Tarn.Tx.Dispatch"], modules].concat())?;
    let first = between()?;
    Ok((run_step("TxProbe.lean", &lib(), step)?, first))
}

fn lib() -> String {
    include_str!("TxProbe.lean").replace("-- @INSTANCES@\n", include_str!("Instances.lean"))
        .replace("-- @APART@\n", include_str!("Apart.lean"))
}

/// The file that runs one step of TxProbe.lean.
pub(super) fn probing(step: &str) -> String {
    stepped(&lib(), step)
}

fn stepped(lib: &str, step: &str) -> String {
    format!("{lib}\n#eval ({step} : IO Unit)\n")
}

/// Builds `modules`, then runs `step` after the Lean source `lib`.
pub(super) fn script(name: &str, lib: &str, modules: &[&str], step: &str) -> Result<String> {
    built(modules)?;
    run_step(name, lib, step)
}

fn built(modules: &[&str]) -> Result<()> {
    progress::lake_build(modules)?;
    origin::check_own(modules.iter().map(|m| m.trim_start_matches('+')).filter(|m| !m.starts_with("Tarn.")))
}

fn run_step(name: &str, lib: &str, step: &str) -> Result<String> {
    let path = format!(".lake/{name}");
    write_changed(&path, &stepped(lib, step))?;
    let out = run_command(lake_command().args(["env", "lean", &path]))?;
    Ok(String::from_utf8(out)?)
}

/// What TxExport.lean and TxCreate.lean say before the exit code of an
/// optimizer that failed, where that ended them.
const EXITED: &str = "uncaught exception: the optimizer exited with ";

/// The exit code of the optimizer that ended an export, if one did. The trace
/// before it may tell of others, which another code stood in for.
fn exit_code(said: &str) -> Option<u32> {
    said.rsplit_once(EXITED)?.1.split(|c: char| !c.is_ascii_digit()).next()?.parse().ok()
}

/// Whether an export failed as the optimizer has no layout, which is its exit
/// code 1. Only that may another goal replace.
fn no_layout(e: &(dyn std::error::Error + 'static)) -> bool {
    // A failure while asking for the method order can also have code 1.
    // Only the bare, final noLayout diagnostic is a layout refusal.
    !e.is::<Unfinished>() && !e.is::<diag::Failure>()
        && e.to_string().trim_end().lines().last().and_then(|line| line.strip_prefix(EXITED)) == Some("1")
}

/// The fast and full searches use the same returning array cuts. Only
/// the final refusal counts, never a diagnostic from a discarded trial.
fn retry_fast(e: &(dyn std::error::Error + 'static)) -> bool {
    no_layout(e) && !e.to_string().lines().rev().filter(|l| !l.is_empty()).nth(1)
        .is_some_and(|line| line.starts_with("[array] caller ") && line.contains(" B over the limit after all cuts (")
            && line.ends_with(" candidates) [measured]"))
}

/// Only a refused layout or a split that cannot fit is evidence for
/// retrying the monolith. Never retry a crash, I/O or checker failure.
fn split_refused(e: &(dyn std::error::Error + 'static)) -> bool {
    if e.is::<Unfinished>() || e.is::<diag::Failure>() { return false; }
    let said = e.to_string();
    if let Some((_, why)) = said.rsplit_once("uncaught exception: ") {
        return facets::refused(why.trim_end());
    }
    // TxSplit must re-open the constructor in a separate module. These
    // restrictions are reported at elaboration, before its main runs.
    said.lines().any(|line| line.contains("TxSplit.lean:") && line.contains("error: the constructor ")
        && (line.ends_with(" of a contract with facets has to come from tx_constructor")
            || line.contains("of a contract with facets is read in another module, where the private ")))
}

/// An elaborated entry includes the lifted program. On small entries the
/// native link alone can cost as much as running the interpreter. A staged
/// entry spreads that program over several modules outside Main.
pub(super) fn large_entry(main: &Path, staged: bool) -> bool {
    staged || fs::metadata(main).is_ok_and(|m| m.len() >= 16 * 1024 * 1024)
}

/// Add one executable to a private copy of the checked package description.
/// Lake keeps the package root and lock file. Rehashing
/// tracks the driver, transitive oleans (including staged imports), generated
/// C and Lean toolchain even when a trial has just replaced Main. Compile
/// the project's large data initializers cheaply. Tarn keeps its release
/// settings and its objects are shared by all projects using that checkout.
pub(super) fn build_tool(dir: &Path, tool: &str, private: bool) -> Result<()> {
    use std::io::Write;
    let _phase = crate::Phase::start(format!("{tool} native build"));
    let mut config = tempfile::Builder::new().suffix(".toml").tempfile_in(dir.join(".lake"))?;
    writeln!(config, "moreLeancArgs = [\"-O0\"]")?;
    if private { writeln!(config, "buildDir = \".lake/{tool}/build\"")?; }
    writeln!(config, "{}", fs::read_to_string(dir.join("lakefile.toml"))?)?;
    let src = if private { format!(".lake/{tool}") } else { ".lake".to_owned() };
    writeln!(config, "[[lean_exe]]\nname = \"{tool}\"\nsrcDir = \"{src}\"")?;
    // The scheduler elaborates commands against dynamically imported modules.
    if private { writeln!(config, "supportInterpreter = true")?; }
    run_command(lake_command().current_dir(dir).args(["--rehash", "-f"]).arg(config.path())
        .args(["build", tool]).env("LEAN_ABORT_ON_PANIC", "1"))?;
    Ok(())
}

/// A failed native build or export gives no evidence about the layout.
fn export_command(native: bool) -> Result<Command> {
    let mut command = lake_command();
    command.arg("env");
    if native {
        build_tool(Path::new("."), "TxExport", false)?;
        command.arg(format!(".lake/build/bin/TxExport{}", env::consts::EXE_SUFFIX));
    } else {
        command.args(["lean", "--run", ".lake/TxExport.lean"]);
    }
    Ok(command)
}

/// Run a script that starts the optimizer. Its error says whose it is: that of
/// an optimizer that was stopped from outside is `Unfinished`, and any other
/// but a refusal (1) or a file that failed (2) is a bug of Tarn. A `panic!` of
/// Lean goes on with a default value unless it is told to abort.
fn optimized(command: &mut Command, strict: bool) -> Result<Vec<u8>> {
    if strict {
        command.env(STRICT, "1");
    }
    run_command(command.env("LEAN_ABORT_ON_PANIC", "1")).map_err(|e| {
        let said = e.to_string();
        match exit_code(&said) {
            _ if e.is::<Unfinished>() => e,
            None | Some(1 | 2) => e,
            Some(130 | 137 | 143) => Unfinished(said).into(),
            Some(_) => diag::Failure::new(diag::Class::Internal, format!("{}\n  This is a bug of Tarn and not of your source. Please report it.", said.trim_end())).into(),
        }
    })
}

/// An error of the proof of a code that shares parts, and the build to try.
fn shared(e: Box<dyn std::error::Error>, sites: bool) -> Box<dyn std::error::Error> {
    let said = e.to_string();
    if !sites || e.is::<diag::Failure>() || !["Statements.lean", "Witness/Part"].iter().any(|file| said.contains(file)) { return e; }
    format!("{said}\nThe code has shared parts (opt = \"size\", max_regress, or a code that was over the EIP-170 limit). If its own proof fails and not yours, 'tarn build --opt gas' without max_regress makes a code without them, if it is within the limit.").into()
}

/// What the scout of the optimizer writes of a code that is too far over the
/// limit for a full search (`scout.rs`), and how the trace then says so.
const SCOUT: &str = "../out/Witness.scout";
const SCOUTED: &str = "  [split] scout ";

/// Whether the build ended there, with no code.
fn scouted(trace: &str) -> bool {
    trace.lines().any(|line| line.starts_with(SCOUTED))
}

/// Either early exit can hide a fitting layout if the split is refused.
fn skipped_search(trace: &str) -> bool {
    scouted(trace) || trace.lines().any(|line| line.starts_with(crate::scout::SKIPPED_REGION))
}

/// Under `.lake`: the `join_after` that `contract` takes, which Main was last
/// elaborated with, and that of the last build.
const READ: &str = "join_after";
const BUILT: &str = "join_after.built";
/// The automatic growth allowance for Main and the copy saved with
/// the selected layout. Neither can authorize a change in semantics.
const TURNS: &str = "turns";
const TURN_PLAN: &str = "../out/Witness.turns";
/// Bound the complete certificate as well as the copied source nodes.
/// This includes live state at the cuts, which a term count cannot see.
/// A 122 KiB witness with nested loops took 2.77 million KiB to check.
const TURN_WITNESS: u64 = 128 * 1024;
/// There too: the lock that Statements was last compiled with.
const LOCKED: &str = "storage.lock.json";
/// There too: the digest of the source and the files of the last export.
const TESTED: &str = ".lake/tested";
const EXPORTED: &str = ".lake/exported";
/// Keep the build mode with the bytes across a Lake clean. Only a full
/// build records their digest here. A proof cannot recover the mode.
const MODE: &str = "../out/Witness.mode";
const FAST: &str = "--fast";

/// The modules that the last build wrote, each by its name: the module
/// `witness` with its parts, the creation code beside it and, of a router, the
/// modules `bundled`. An audit keeps the objects of these and Statements, and
/// goes by this list wherever it has to know them.
pub(super) fn written(witness: &str, bundled: Vec<String>) -> Vec<String> {
    let runs = bundled.iter().map(String::as_str).filter(|name| name.ends_with("Runs"));
    [parts::modules(witness, runs), vec![beside(witness, "Creation")], bundled].concat()
}

/// The module `name` where `witness` is.
fn beside(witness: &str, name: &str) -> String {
    format!("{}{name}", witness.strip_suffix("Witness").unwrap_or_default())
}

/// Refuse a source at or below the names that a build writes, however deep, if
/// it is none of the modules `written`. Called in `src/`.
pub(super) fn nothing_else(witness: &str, written: &[String]) -> Result<()> {
    let own = imports::Own::read()?;
    let found = [witness, &beside(witness, "Bundled")].iter().flat_map(|name| own.under(name)).find(|name| !written.contains(name));
    found.map_or(Ok(()), |name| {
        Err(format!("src/{} is no module of the last build, and its name is one that only tarn build writes. Run tarn build again, or remove the file if it is yours", audit::module_path(&name).display()).into())
    })
}

/// The modules whose objects an audit keeps (`objects.rs`): those with the
/// long proofs, unless what it compiles from the modules `roots` imports one.
/// An object without a source is none of them. Called in `src/`.
pub(super) fn kept(witness: &str, bundled: Vec<String>, roots: &[&str]) -> Result<Vec<String>> {
    let own = imports::Own::read()?;
    let kept = [vec!["Statements".to_owned()], written(witness, bundled)].concat();
    if own.reaches(roots, &kept) {
        return Ok(vec![]);
    }
    // Auditing a packed certificate runs a build tool on these inputs.
    // Even a matching Lake trace is insufficient to trust their objects.
    let rebuild = if packed::built() { own.reached(&["Witness.Source", "Witness.Code"]) } else { Default::default() };
    Ok(kept.into_iter().filter(|name| own.has(name) && !rebuild.contains_key(name.as_str())).collect())
}

/// Those of `modules` that import none of `kept`, as no module of the library
/// does. Lake may compile them while the objects of those are there.
pub(super) fn apart(modules: Vec<String>, kept: &[String]) -> Result<Vec<String>> {
    let own = imports::Own::read()?;
    Ok(modules.into_iter().filter(|name| !own.reaches(&[name], kept)).collect())
}

/// Leave the `key` in `stamp`. Lake does not know that `contract` reads
/// `join_after` there, nor that Statements reads the lock. After a change of
/// the key the module is built again.
fn renew(lake: &Path, stamp: &str, key: &str, module: &str) -> Result<()> {
    let stamp = lake.join(stamp);
    if fs::read_to_string(&stamp).unwrap_or_default() == key {
        return Ok(());
    }
    for end in ["olean", "trace"] {
        let path = lake.join("build/lib/lean").join(format!("{module}.{end}"));
        if path.exists() {
            fs::remove_file(path)?;
        }
    }
    write_new(stamp, key)
}

/// The lock, if Statements reads it. Where there is none Lean says so, and not
/// this.
fn lock() -> Result<Option<String>> {
    let path = Path::new("Statements.lean");
    if !path.exists() || !layout::reads(&fs::read_to_string(path)?) {
        return Ok(None);
    }
    Ok(Some(fs::read_to_string(layout::LOCK).unwrap_or_else(|_| "none".into())))
}

/// What to say below a proof that failed, if the witness was built here with
/// another `join_after`. One that still holds needs no build.
fn moved(lake: &Path, key: &str) -> Option<String> {
    let built = fs::read_to_string(lake.join(BUILT)).ok()?;
    (built != key).then(|| "Tarn.toml has another `join_after` than at the last build. Run `tarn build` again.".into())
}

impl Project {
    pub(super) fn execute(cmd: &str, args: &[String], look: Option<cli::Look>) -> Result<()> {
        let (invariant, args) = if cmd == "audit" { ethlib::Invariant::take(args).map_err(|e| usage(e.to_string()))? } else { (None, args.to_vec()) };
        let (target, args) = if cmd == "audit" { ethlib::Target::take(&args).map_err(|e| usage(e.to_string()))? } else { (None, args) };
        // What follows `--` is for Forge.
        let split = args.iter().position(|a| a == "--").filter(|_| matches!(cmd, "test" | "deploy"));
        let (args, own) = split.map_or((&args[..], &[][..]), |at| (&args[..at], &args[at + 1..]));
        let o = match cmd {
            "build" | "audit" | "test" if look.is_none() => cli::Options::parse(cmd, args)?,
            _ => Default::default(),
        };
        let deployment = if cmd == "deploy" { Some(forge::Deployment::parse(&args.iter().filter(|a| *a != "--no-cache").cloned().collect::<Vec<_>>())?) } else { None };
        let supplied = o.words.first().map(|path| audit::input(path)).transpose()?;
        let mut project = manifest()?.ok_or("missing Tarn.toml")?;
        project.allow_oversize = o.allow_oversize;
        project.strict_trials = o.strict_trials || env::var(STRICT).as_deref() == Ok("1");
        project.fast = o.fast;
        if matches!(cmd, "test" | "build") && !o.no_cache {
            project.cache = cache::Cache::open(&env::current_dir()?).ok();
            if let Some(cache) = &mut project.cache {
                cache.warm = !o.fast && !o.rebalance && (o.no_verify || cmd == "test" && !o.verified);
            }
        }
        let _timings = memory::session(project.cache.as_ref());
        // Proof-only builds and audits compile missing artifacts. Load their
        // profile inputs relative to the project before entering src/.
        let needs_cases = match cmd {
            "test" => true,
            "build" if !o.proof_only => true,
            "build" | "audit" if look.is_none() => project.missing_artifacts(Path::new("out")),
            _ => false,
        };
        if needs_cases {
            project.validate_cases()?;
        }
        let src = Path::new("src");
        if cmd == "audit" {
            let root = env::current_dir()?;
            env::set_current_dir(src)?;
            let checked = audit::before_entry(packed::built() || (look.is_none() && project.missing_artifacts(Path::new("../out"))));
            env::set_current_dir(root)?;
            checked?;
        }
        // The entry probe already compiles Main. A rejected build must not
        // leave the previous deployment files or either export stamp behind.
        if cmd == "build" { project.remove_export(src)?; }
        progress::announce(src);
        project.renew(src)?;
        project.raw = raw_entry(src, &project.entry)?;
        project.check_objective()?;
        env::set_current_dir("src").map_err(|e| format!("cannot enter src/, the Lake package of the project: {e}"))?;
        lakefile::check(Path::new("."))?;
        if cmd == "audit" {
            project.recompile(look.as_ref(), target.is_some())?;
        }
        // An audit compares the lock itself and goes by no stamp.
        if cmd != "audit" {
            if let Some(lock) = lock()? {
                renew(Path::new(".lake"), LOCKED, &lock, "Statements")?;
            }
        }
        let done = match (cmd, look, target) {
            ("check", ..) => project.check(),
            ("build", ..) => project.make(&o),
            ("test", ..) => project.test(&o, own),
            ("deploy", ..) => project.deploy(&deployment.expect("parsed above"), own),
            ("audit", Some(cli::Look::Summary(module)), _) => match module {
                Some(module) => inspect::tx(&module, None),
                None => inspect::tx("Main", Some(&project.entry)),
            },
            ("audit", Some(cli::Look::Expanded(name)), _) => inspect::tx_expanded(name.as_ref().unwrap_or(&project.entry)),
            ("audit", _, Some(target)) => project.refine(supplied, target, invariant.as_ref()),
            ("audit", ..) => project.prove(supplied, true, false).map(drop),
            _ => Err(usage(cli::HELP)),
        };
        // Lake may have fetched a package in between.
        let done = done.and_then(|()| lakefile::check(Path::new(".")));
        if done.is_ok() && cmd == "audit" {
            liveness::warn();
        }
        let done = done.map_err(|e| if matches!(cmd, "build" | "audit") { shared(e, Path::new(ethlib::SITES).exists()) } else { e });
        match (done, moved(Path::new(".lake"), &project.join_key())) {
            (Err(e), Some(said)) if matches!(cmd, "build" | "audit") && !e.is::<diag::Failure>() => Err(format!("{e}\n{said}").into()),
            (done, _) => done,
        }
    }

    /// Remove the objects that this audit is to have compiled from the sources.
    fn recompile(&self, look: Option<&cli::Look>, bridge: bool) -> Result<()> {
        match look {
            None => {
                // The modules of the bridge import Statements. Else what the
                // audit reads of the source is Main.
                self.clear(&[if bridge { "Statements" } else { "Main" }])?;
                clone::renew(Path::new("."), bridge)
            }
            // What only prints does not wait for the library.
            Some(cli::Look::Summary(Some(module))) => self.clear(&[module]),
            Some(_) => self.clear(&["Main"]),
        }
    }

    /// Remove the project's objects before the modules `roots` are compiled.
    pub(super) fn clear(&self, roots: &[&str]) -> Result<()> {
        // Of facets that do not fit their build none is kept.
        let bundled = self.bundle().ok().flatten().map(|b| b.modules()).unwrap_or_default();
        objects::clear(Path::new("."), &kept(&self.module("Witness"), bundled, roots)?)
    }

    /// What of the keys about gas and bytes does not go together.
    fn check_objective(&self) -> Result<()> {
        if self.max_regress > 0 && self.opt == Goal::Size {
            return Err("max_regress is for opt = \"gas\". A build for size has a limit of its own".into());
        }
        if !self.weights.is_empty() && self.raw {
            return Err("[weights] names the methods of a contract table, which a direct entry has not".into());
        }
        Ok(())
    }

    /// The options of the optimizer that say how gas and bytes are compared,
    /// with the selector of each weight.
    fn objective(&self, asked: Asked, weights: &[(u32, u32)], fast: bool) -> Vec<String> {
        let mut args = vec!["--runs".into(), asked.runs.to_string(), "--byte-gas".into(), self.fork.byte_gas().to_string()];
        // The first layout shares only if needed to fit.
        match asked.goal {
            _ if fast => {
                let limit = facets::limit().saturating_sub(self.deposit(0)).max(1);
                args.extend(["--fast".into(), "1".into(), "--fit".into(), limit.to_string()]);
            }
            Goal::Size => args.extend(["--small".into(), "1".into()]),
            Goal::Gas => {
                let limit = facets::limit().saturating_sub(self.deposit(0)).max(1);
                args.extend(["--fit".into(), limit.to_string()]);
                if self.max_regress > 0 { args.extend(["--max-regress".into(), self.max_regress.to_string()]); }
            }
        }
        args.extend(weights.iter().flat_map(|(id, weight)| ["--weight".into(), format!("0x{id:08x}={weight}")]));
        args
    }

    /// The methods of this entry, each with its selector.
    fn methods(&self) -> Result<Vec<(String, u32)>> {
        let report = inspect::tx_tables("Main", Some(&self.entry))?;
        Ok(inspect::tx_report::<inspect::TxAbi>(&report, "Tx ABI ")?.selectors)
    }

    /// The flags of a build over what the manifest says.
    fn asked(&self, o: &cli::Options) -> Asked {
        Asked { runs: o.runs.or(self.optimizer_runs).unwrap_or(DEFAULT_RUNS), goal: o.opt.unwrap_or(self.opt) }
    }

    /// Main reads the stamp during elaboration, including the first grade probe.
    pub(super) fn renew(&self, src: &Path) -> Result<()> {
        let turns = fs::read_to_string(src.join(TURN_PLAN)).unwrap_or_default();
        renew(&src.join(".lake"), TURNS, &turns, "Main")?;
        renew(&src.join(".lake"), READ, &self.join_key(), "Main")
    }

    /// The key as a stamp has it. Without the key it is empty.
    fn join_key(&self) -> String {
        self.join_after.map(|n| n.to_string()).unwrap_or_default()
    }

    /// Elaborate Main, where `contract` and `tx_constructor` read the
    /// source. No code and no proof of any.
    fn check(&self) -> Result<()> {
        let log = progress::lake_build(&["+Main"])?;
        origin::check_own(["Main"])?;
        println!("Checked {}", self.name);
        if let Some(note) = progress::sorry_note(&log) {
            eprintln!("{note}");
        }
        Ok(())
    }

    /// Compile, then check the proof of the bytes and export them. The first
    /// step alone is `unproved`, and `proof_only` the others.
    fn make(&self, o: &cli::Options) -> Result<()> {
        // The source may be edited while Lean reads it.
        let source = self.source()?;
        if !o.proof_only {
            self.build(self.asked(o))?;
        }
        if o.unproved() {
            if self.fast { println!("First layout: gas and size are not those of 'tarn build'"); }
            println!("{UNPROVED}");
            return Ok(());
        }
        self.export(true)?;
        if let Some(key) = self.exported(source)? {
            key.save(Path::new(EXPORTED))?;
        }
        Ok(())
    }

    /// The manifest and the Lean files that a build reads, without those that
    /// it writes. A Spec that Main and Statements do not import is not read.
    fn source(&self) -> Result<cache::Key> {
        let mut key = cache::Key::compiler()?;
        key.file(cache::manifest())?;
        self.case_inputs(&mut key, &Path::new("..").canonicalize()?, facets::limit());
        for file in ["lakefile.toml", "lean-toolchain"] {
            key.file(file)?;
        }
        if let Some(lock) = lock()? {
            key.add(layout::LOCK);
            key.add(lock);
        }
        let made = ["Witness", "Creation", "Bundled"].map(|name| Path::new(".").join(audit::module_path(&self.module(name))));
        for path in imports::Own::read()?.reached(&["Main", "Statements"]).into_values() {
            if !made.iter().any(|file| path == file || path.starts_with(file.with_extension(""))) {
                key.file(path)?;
            }
        }
        Ok(key)
    }

    /// The outputs of the layout, before any proof or Forge export.
    fn artifacts() -> Result<cache::Key> {
        let mut key = cache::Key::default();
        for file in ["Witness.hex", "Creation.hex", "Embedded.hex", "facets.json", "Witness.turns"] {
            let path = Path::new("../out").join(file);
            if path.try_exists()? { key.file(path)?; }
        }
        let closed = if let Some(addresses) = placed()? {
            Some((PLACED, addresses.len()))
        } else if packed::built() {
            Some(("../out/Witness.packed", packed::Layout::read()?.count()-1))
        } else { None };
        if let Some((layout, count)) = closed {
            key.file(layout)?;
            key.file("../out/bundle.json")?;
            for i in 0..count {
                key.file(format!("../out/sat_{i}.hex"))?;
                key.file(format!("../out/sat_{i}.creation.hex"))?;
            }
        }
        for (i, _) in facets::read()?.unwrap_or_default().iter().enumerate() {
            key.file(format!("../out/Facet{i}.hex"))?;
        }
        Ok(key)
    }

    /// Only a confirmed full build can have a deployable export.
    fn exported(&self, source: cache::Key) -> Result<Option<cache::Key>> {
        self.stamp(source, false)
    }

    fn stamp(&self, mut source: cache::Key, fast: bool) -> Result<Option<cache::Key>> {
        let artifacts = Self::artifacts()?;
        if fast {
            if fs::read_to_string(MODE).as_deref().ok() != Some(FAST) { return Ok(None); }
            source.add(FAST);
        } else if !artifacts.matches(MODE) { return Ok(None); }
        source.add(artifacts.digest());
        if let Some(library) = library(Path::new(".")) {
            for path in lean_sources(&library.join("Tarn"))? {
                source.file(path)?;
            }
        }
        let out = Path::new("../out");
        for file in &foundry::tx_files(&self.name) {
            let path = out.join(file);
            source.add(file);
            source.add(if path.exists() { fs::read(path)? } else { vec![] });
        }
        Ok(Some(source))
    }

    /// Whether the export is of a build that passed on the present source.
    fn current(&self) -> Result<bool> {
        Ok(self.exported(self.source()?)?.is_some_and(|key| key.matches(EXPORTED)))
    }

    /// Build unless the export is of this source, then run Forge's tests.
    fn test(&self, o: &cli::Options, own: &[String]) -> Result<()> {
        let forge = self.test.is_empty() || Path::new("../foundry.toml").exists() || !own.is_empty();
        if forge { forge::ready()?; }
        let proved = !self.fast && !o.rebalance && self.current()?;
        if proved {
            println!("Testing the proved build");
        } else if o.verified {
            self.make(&Default::default())?;
        } else {
            let mut source = self.source()?;
            source.add([forge as u8, self.allow_oversize as u8, self.strict_trials as u8]);
            if o.rebalance || o.no_cache || !self.stamp(source.clone(), self.fast)?.is_some_and(|k| k.matches(TESTED)) {
                println!("Building {} first", self.name);
                self.build(self.asked(o))?;
                if forge { self.export(false)?; }
                else { self.write_case_abi()?; }
                if let Some(key) = self.stamp(source, self.fast)? { key.save(Path::new(TESTED))?; }
            }
        }
        let code = audit::input("../out/Witness.hex")?;
        self.sized(&code)?;
        if !self.test.is_empty() {
            self.run_cases(&code)?;
        }
        if forge { self.forge_tests(o, own)?; }
        if self.fast {
            println!("Tested the first layout: gas is not that of 'tarn build'");
        } else if !proved && !o.verified {
            println!("Tested unproved bytes of the full search. 'tarn build' proves and exports them");
        }
        Ok(())
    }

    fn forge_tests(&self, o: &cli::Options, own: &[String]) -> Result<()> {
        let mut args = vec![];
        if o.trace {
            args.push("-vvvv".into());
        }
        if let Some(runs) = o.fuzz {
            args.extend(["--fuzz-runs".into(), runs.to_string()]);
        }
        args.extend_from_slice(own);
        forge::test(&self.name, &self.entry, &args)
    }

    /// Check the proof of the last build again, then deploy it. Bytes that
    /// nobody has seen yet are not built here.
    fn deploy(&self, deployment: &forge::Deployment, own: &[String]) -> Result<()> {
        if fs::read_to_string(MODE).as_deref().ok() == Some(FAST) {
            return Err("Cannot deploy a --fast build. Run 'tarn build' first, then deploy its output.".into());
        }
        if !self.current()? {
            return Err("out/ is not what this tarn built from the present source. Run 'tarn build', and deploy what it made".into());
        }
        self.sized(&audit::input("../out/Witness.hex")?)?;
        self.export(true)?;
        forge::deploy(&foundry::contract_name(&self.name), deployment, own)
    }

    /// The audit, then its theorem on frames of EthLib.
    fn refine(&self, supplied: Option<Vec<u8>>, target: ethlib::Target, invariant: Option<&ethlib::Invariant>) -> Result<()> {
        // What needs no proof is refused before one, which takes longer.
        facets::refuse(facets::built())?;
        let built = Path::new("../out/Witness.hex").exists().then(|| audit::input("../out/Witness.hex")).transpose()?;
        built.as_ref().map_or(Ok(()), |bytes| self.sized(bytes))?;
        let sources = ethlib::Sources::find()?;
        invariant.map_or(Ok(()), |given| given.exists())?;
        if let Some(note) = target.note(self.fork) {
            eprintln!("{note}");
        }
        if let Some(bytes) = &built {
            // What is said of the build is not said of other bytes.
            if let Some(actual) = &supplied { self.deployed(actual, bytes)?; }
            let (code, tail) = self.parts(bytes)?;
            ethlib::scan(target, code, &tail, self.immutables)?;
        }
        let (report, bytes, _) = self.prove(supplied, true, false)?;
        // Where there was no build before.
        facets::refuse(facets::built())?;
        let creation = self.creation(&bytes)?;
        let (code, tail) = self.parts(&bytes)?;
        let files = [self.module("Witness"), self.module("Creation")];
        let claim = audit::Claim { code, embedded: &tail, immutables: self.immutables, creation: creation.as_ref(), files: &files, parts: None, bundle: None, export: false };
        ethlib::audit(&sources, target, invariant, &self.name, &self.entry, &claim, &report)
    }

    /// Compare a runtime with the build. Deployed code carries its immutable
    /// words, which are returned, and the build does not.
    fn deployed<'a>(&self, actual: &'a [u8], bytes: &[u8]) -> Result<&'a [u8]> {
        let words = self.immutables > 0 && actual.len() == bytes.len() + 32 * self.immutables;
        let (code, words) = actual.split_at(if words { bytes.len() } else { actual.len() });
        audit::compare(code, bytes)?;
        Ok(words)
    }

    /// The checked code and the initcode of its creations, which the build
    /// puts last.
    fn parts<'a>(&self, bytes: &'a [u8]) -> Result<(&'a [u8], Vec<u8>)> {
        let tail = if Path::new("../out/Embedded.hex").exists() { audit::input("../out/Embedded.hex")? } else { vec![] };
        let code = bytes.strip_suffix(&tail[..]).ok_or("Witness.hex does not end in Embedded.hex")?;
        Ok((code, tail))
    }

    fn missing_artifacts(&self, out: &Path) -> bool {
        !out.join("Witness.hex").exists() || (self.constructor.is_some() && !out.join("Creation.hex").exists())
    }

    /// Check the proof of the bytes under `out/`, building them if there are
    /// none. Returns the probe's report and the bytes that it speaks of: the
    /// runtime and, with a constructor, the creation code before arguments.
    fn prove(&self, supplied: Option<Vec<u8>>, fresh: bool, export: bool) -> Result<(String, Vec<u8>, Option<Vec<u8>>)> {
        let absent = self.missing_artifacts(Path::new("../out"));
        if absent {
            audit::tx_main(&self.entry, self.raw, fresh)?;
            self.build(self.asked(&Default::default()))?;
        }
        let parts = parts::Parts::of(&self.module("Witness"), &self.inside("Witness", "Verified"), &self.entry)?;
        if let Some(parts) = parts.as_ref().filter(|_| absent && fresh) {
            // An audit takes them as they are. Of objects that came with the
            // project none may be there when Lean compiles against them.
            objects::clear(Path::new("."), &[])?;
            parts.make(true)?;
        }
        let bytes = audit::input("../out/Witness.hex")?;
        self.sized(&bytes)?;
        if let Some(actual) = supplied {
            for (i, word) in self.deployed(&actual, &bytes)?.chunks(32).enumerate() {
                println!("  immutable word {i} 0x{}", evmrun::to_hex(word));
            }
        }
        let creation = self.creation(&bytes)?;
        let (code, tail) = self.parts(&bytes)?;
        let files = [self.module("Witness"), self.module("Creation")];
        let bundle = self.bundle()?;
        let claim = audit::Claim { code, embedded: &tail, immutables: self.immutables, creation: creation.as_ref(), files: &files, parts: parts.as_ref(), bundle: bundle.as_ref(), export };
        let _phase = crate::Phase::start("Lean proof");
        let report = audit::tx(&self.entry, self.raw, claim, fresh)?;
        let init = creation.map(|c| [&c.prologue[..], &bytes].concat());
        Ok((report, bytes, init))
    }

    /// The facets of the last build, if it is a router with some.
    fn bundle(&self) -> Result<Option<audit::Bundle>> {
        if let Some(addresses) = placed()? {
            let mut named = Vec::new();
            for (i, address) in addresses.into_iter().enumerate() {
                let code = audit::input(&format!("../out/sat_{i}.hex"))?;
                let init = audit::input(&format!("../out/sat_{i}.creation.hex"))?;
                audit::compare(&init, &tarn::pack::init_code(&code)?)?;
                named.push((address, code));
            }
            return Ok(Some(audit::Bundle::procedures(named)?));
        }
        if packed::built() { return Ok(Some(packed::Layout::read()?.bundle()?)); }
        facets::read()?.map(|named| audit::Bundle::new(self.module("Bundled"), named, self.constructor.is_some())).transpose()
    }

    /// How many bytes the account holds: the runtime, which ends in the
    /// initcode of its creations, and then the immutable words.
    fn deposit(&self, runtime: usize) -> usize {
        runtime + 32 * self.immutables
    }

    /// Whether a chain deploys a runtime of so many bytes.
    fn fits(&self, runtime: usize) -> Result<()> {
        if self.allow_oversize { Ok(()) } else { deployable(self.deposit(runtime)) }
    }

    fn sized(&self, runtime: &[u8]) -> Result<()> {
        self.fits(runtime.len())
    }

    /// Check the proof, then write the ABI, the interface and the deployment
    /// library for the bytes that were just checked, never for what a file
    /// holds afterwards.
    fn export(&self, proved: bool) -> Result<()> {
        let bundle = self.bundle()?;
        let facets: Vec<&[u8]> = bundle.iter().flat_map(|b| b.facets.iter().map(Vec::as_slice)).collect();
        // A direct runtime needs no method table for a zero-argument
        // deployment. Its Solidity interface has no named methods.
        let direct = self.raw && self.constructor.is_none() && self.immutables == 0;
        let without = if self.raw && !direct {
            Some("a direct entry has no ABI")
        } else if self.immutables > 0 && self.constructor.is_none() {
            Some("no constructor in Tarn.toml writes the immutable words")
        } else {
            None
        };
        let interface = !direct && without.is_none();
        let (report, runtime, init) = if proved {
            let result = self.prove(None, false, interface)?;
            println!("Verified {}", self.name);
            result
        } else {
            let bytes = audit::input("../out/Witness.hex")?;
            let init = self.creation(&bytes)?.map(|c| [&c.prologue[..], &bytes].concat());
            let report = if interface { inspect::interface(&self.entry, self.constructor.as_deref())? } else { String::new() };
            (report, bytes, init)
        };
        if let Some(why) = without {
            println!("No Solidity export: {why}");
            return Ok(());
        }
        let (abi, arguments) = if direct {
            (Vec::new(), interface::Arguments::Typed(Vec::new()))
        } else {
            interface::abi(&report, init.is_some())?
        };
        let words = match &arguments { interface::Arguments::Typed(args) => args.len(), interface::Arguments::Raw => 0 };
        let long = |init: &[u8]| init.len() + 32 * words > 2 * CODE_LIMIT;
        let init = if deployable(self.deposit(runtime.len())).is_err() {
            None
        } else {
            Some(init.map_or_else(|| deploy::creation(&runtime, &facets), Ok)?)
        };
        if init.as_deref().is_some_and(long) && !self.allow_oversize {
            return Err(format!("the creation code exceeds the EIP-3860 limit of {} B", 2 * CODE_LIMIT).into());
        }
        let init = init.filter(|init| !long(init));
        if bundle.as_ref().is_some_and(|b| b.packed) {
            let creation = init.as_deref().ok_or("packed root requires deployable initcode")?;
            packed::write_accounts(&self.name, &runtime, creation, &facets)?;
        }
        let files = foundry::tx_emit(&self.name, Path::new("../out"), &abi, init.as_deref(), &facets, &arguments, proved)?;
        println!("Exported out/{}", files.join(", out/"));
        if init.is_none() {
            println!("{}", foundry::OVERSIZE);
        }
        Ok(())
    }

    fn remove_export(&self, src: &Path) -> Result<()> {
        for stamp in [TESTED, EXPORTED] {
            let path = src.join(stamp);
            if path.try_exists()? { fs::remove_file(path)?; }
        }
        foundry::tx_remove(&self.name, &src.join("../out"))
    }

    /// The generated module `name` as a Lean name.
    pub(super) fn module(&self, name: &str) -> String {
        self.namespace.as_ref().map_or(name.into(), |ns| format!("{ns}.{name}"))
    }

    /// The namespace inside it. Without the key it is the one Statements uses.
    fn inside(&self, name: &str, plain: &str) -> String {
        self.namespace.as_ref().map_or(plain.into(), |_| self.module(name))
    }

    fn install(&self, name: &str, from: &str) -> Result<()> {
        let path = audit::module_path(&self.module(name));
        write_changed(&path.to_string_lossy(), &fs::read_to_string(from)?)?;
        Ok(())
    }

    /// Lean runs the optimizer between the graph and the certificate. Returns
    /// the trace and the bytes of the runtime.
    fn lay_out(&self, asked: Asked, weights: &[(u32, u32)], search: Search, profile: Option<&Path>, native: bool) -> Result<(String, usize)> {
        let room = if self.allow_oversize { usize::MAX } else { facets::limit().saturating_sub(self.deposit(0)) };
        // Only a table of methods can be split.
        let scout = if self.allow_oversize || self.raw || search != Search::Scout { Vec::new() } else { vec!["--scout".to_owned(), room.max(1).to_string()] };
        if Path::new(SCOUT).try_exists()? { fs::remove_file(SCOUT)?; }
        let mut command = export_command(native)?;
        cache::configure(&mut command, self.cache.as_ref());
        let _phase = crate::Phase::start("TxExport");
        if search == Search::Full { command.env(crate::scout::FULL_SEARCH, "1"); }
        command.env_remove("TARN_HEAT_PROFILE");
        if let Some(path) = profile { command.env("TARN_HEAT_PROFILE", path); }
        let trace = optimized(
            command.arg(own_exe()?)
                .args(["lean", "../out/Witness.graph", "../out", "Witness"])
                .arg("--verify-ir")
                .args(["--witness-limit", &room.to_string()])
                .args(self.objective(asked, weights, search == Search::Fast))
                .args(scout),
            self.strict_trials,
        )?;
        let trace = String::from_utf8(trace)?;
        let code = if packed::built() {
            packed::Layout::read()?.root()?.len()
        } else if scouted(&trace) {
            let said = fs::read_to_string(SCOUT)?;
            said.split_whitespace().nth(2).and_then(|n| n.parse().ok()).ok_or_else(|| format!("{SCOUT}: {said}"))?
        } else {
            audit::input("../out/Witness.hex")?.len()
        };
        let tail = fs::read_to_string("../out/Embedded.hex")?;
        Ok((trace, code + tail.trim().len() / 2))
    }

    fn fits_monolith(&self, size: usize) -> Result<()> {
        self.fits(size)?;
        if !self.allow_oversize && self.deposit(size) > facets::limit() {
            return Err(format!("the code exceeds the split limit of {} B", facets::limit()).into());
        }
        Ok(())
    }

    /// The build that `lay` makes for the goal. The searches for the two goals
    /// see different layouts, so one for size can end over the limit of a
    /// deployed code, or with no layout, where the one for gas shares its way
    /// under it: then that one is the build.
    fn within(&self, asked: Asked, lay: impl Fn(Asked) -> Result<(String, usize)>) -> Result<(String, usize)> {
        let first = lay(asked);
        let (before, why) = match &first {
            _ if asked.goal == Goal::Gas => return first,
            // Try splitting first. A refused split reopens both searches.
            Ok((trace, _)) if scouted(trace) => return first,
            Ok((trace, size)) => match self.fits_monolith(*size) {
                Ok(()) => return first,
                Err(why) => (trace.rsplit_once("blocks ").map_or(trace.as_str(), |(trace, _)| trace), why.to_string()),
            },
            Err(why) if no_layout(&**why) => ("", why.to_string()),
            Err(_) => return first,
        };
        eprintln!("The build for size is not deployable: {why}\nBuilding for gas, which shares code until it fits.");
        match lay(Asked { goal: Goal::Gas, ..asked }) {
            Ok((trace, size)) if self.fits_monolith(size).is_ok() => Ok((format!("{before}  [size] {why}: this is the build for gas\n{trace}"), size)),
            // The gas attempt wrote the prices for splitting. Keep its estimate
            // and its scout signal together so a refused split reopens it.
            Ok((trace, size)) if skipped_search(&trace) => Ok((format!("{before}  [size] {why}: tried gas before splitting\n{trace}"), size)),
            // Of two completed searches that do not fit the first says more.
            Ok(_) => first,
            Err(why) if no_layout(&*why) => first,
            // A search that ended otherwise says nothing of what there is.
            Err(why) => Err(why),
        }
    }

    fn build(&self, asked: Asked) -> Result<()> {
        self.remove_export(Path::new("."))?;
        // Invalidate the old mode before replacing any bytes, including
        // when a proof or audit has to build missing artifacts.
        write_new(MODE, if self.fast { FAST } else { "" })?;
        if Path::new(TURN_PLAN).try_exists()? { fs::remove_file(TURN_PLAN)?; }
        renew(Path::new(".lake"), TURNS, "", "Main")?;
        let started = std::time::Instant::now();
        self.compile(asked)?;
        memory::search(started);
        if !self.fast { Self::artifacts()?.save(Path::new(MODE))?; }
        Ok(())
    }

    /// Use the same workload as the runtime scorer. Explicit method weights
    /// take precedence. A fallback call supplies no evidence about the table.
    fn method_weights(&self, methods: &[(String, u32)]) -> Result<Vec<(u32, u32)>> {
        if !self.weights.is_empty() { return weighted(&self.weights, methods); }
        if methods.is_empty() { return Ok(Vec::new()); }
        let mut counts: BTreeMap<_, u64> = methods.iter().map(|(_, id)| (*id, 0)).collect();
        for case in self.selected() {
            if let Some(count) = case.method(methods)?.and_then(|id| counts.get_mut(&id)) {
                *count += case.weight();
            }
        }
        let peak = counts.values().copied().max().unwrap_or(0);
        if peak == 0 { return Ok(Vec::new()); }
        // Case weights are u64. Preserve nonzero weights on the u32 wire.
        let scale = peak.div_ceil(u64::from(u32::MAX));
        Ok(counts.into_iter().map(|(id, n)| (id, n.div_ceil(scale) as u32)).collect())
    }

    /// A clean proof build must read the same entry as the layout. Lake
    /// tracks Main's Lean inputs but does not track this compiler decision.
    fn set_turns(&self, bytes: usize) -> Result<bool> {
        let key = if bytes == 0 { String::new() } else { bytes.to_string() };
        renew(Path::new(".lake"), TURNS, &key, "Main")?;
        let log = progress::lake_build(&["+Main"])?;
        Ok(log.contains("[turns] linked"))
    }

    /// The export still has two files at this point. Profiles supply no
    /// constructor arguments, so use the same zero words for both layouts.
    fn turn_runtime(&self, out: &str) -> Result<Vec<u8>> {
        let mut code = audit::input(&format!("{out}/Witness.hex"))?;
        code.extend(audit::input(&format!("{out}/Embedded.hex"))?);
        code.resize(self.deposit(code.len()), 0);
        Ok(code)
    }

    /// Finish every comparison before rejecting a layout on gas. Even a
    /// zero-weight case can expose a difference between completed calls.
    fn turns_pay(&self, price: &tarn::codegen::Objective, allowance: usize,
        methods: &[(String, u32)], first: &[u8], next: &[u8]) -> Result<bool> {
        let mut calls = 0u64;
        let mut gas = [0u128; 2];
        let mut regressed = false;
        let mut exhausted = [false; 2];
        for case in &self.profiled {
            let (weight, value, data) = case.heat_input(methods)?;
            let value = value.parse()?;
            let data = evmrun::from_hex(&data);
            let name = &case.name;
            let run = |layout: &str, code: &[u8]| -> Result<Option<evmrun::Outcome>> {
                let out = evmrun::World::new(code).sending(value).call(&data);
                if let Some(reason) = out.error.as_deref().filter(|_| !out.reverted) {
                    if !reason.starts_with("OutOfGas") {
                        return Err(diag::Failure::new(diag::Class::Internal,
                            format!("[turns] profile {name}: {layout} execution halted: {reason}")).into());
                    }
                    eprintln!("  [turns] profile {name}: {layout} execution ran out of gas");
                    return Ok(None);
                }
                Ok(Some(out))
            };
            let before = run("counted", first)?;
            let after = run("unrolled", next)?;
            exhausted[0] |= before.is_none();
            exhausted[1] |= after.is_none();
            let completed = match (before, after) {
                (Some(before), Some(after)) => {
                    if before.reverted != after.reverted || before.output != after.output {
                        let answer = |out: &evmrun::Outcome| format!("{} 0x{}",
                            if out.reverted { "revert" } else { "return" }, evmrun::to_hex(&out.output));
                        return Err(diag::Failure::new(diag::Class::Internal, format!(
                            "[turns] miscompile on profile {name}: counted loops {}, unrolled loops {}",
                            answer(&before), answer(&after))).into());
                    }
                    regressed |= after.gas > before.gas;
                    calls += weight;
                    gas[0] += u128::from(weight) * u128::from(before.gas);
                    gas[1] += u128::from(weight) * u128::from(after.gas);
                    before
                }
                (Some(out), None) | (None, Some(out)) => out,
                (None, None) => continue,
            };
            if let Some(mismatch) = case.expect(&completed)? {
                return Err(diag::Failure::new(diag::Class::Workload,
                    format!("[turns] profile {name} in Tarn.toml: {mismatch}")).into());
            }
        }
        match exhausted {
            [true, true] => return Err(diag::Failure::new(diag::Class::Workload,
                "[turns] neither layout completes all profiles within the gas limit").into()),
            [true, false] => return Ok(true),
            [false, true] => return Ok(false),
            _ => {}
        }
        // With no measured calls, bound final growth by the same allowance
        // that the reader used to estimate the cost of copying a turn.
        let better = if calls == 0 {
            next.len().saturating_sub(first.len()) <= allowance
        } else {
            price.total(next.len(), calls, gas[1]) < price.total(first.len(), calls, gas[0])
        };
        Ok(first != next && !regressed && better)
    }

    /// Trial and original are independently linked to the same source.
    /// Compare only explicit profiles. Test data is never executed here.
    fn specialized(&self, asked: Asked, weights: &[(u32, u32)], methods: &[(String, u32)],
        original: (String, usize), lay: impl Fn() -> Result<(String, usize)>) -> Result<(String, usize)> {
        use tarn::codegen::{Objective, Options};
        let price = Objective::gas(&Options { runs: asked.runs, byte_gas: self.fork.byte_gas(), ..Options::default() });
        let bytes = price.turn_bytes(weights);
        if self.fast || self.raw || asked.goal != Goal::Gas || bytes == 0 || self.fits_monolith(original.1).is_err()
            || self.immutables > CODE_LIMIT / 32 || scouted(&original.0) || fs::metadata("../out/Witness.lean")?.len() > TURN_WITNESS
            || !fs::read_to_string("../out/Witness.graph")?.contains("effect Head ") {
            return Ok(original);
        }
        let first = self.turn_runtime("../out")?;
        if !self.set_turns(bytes)? {
            self.set_turns(0)?;
            return Ok(original);
        }
        match lay() {
            Ok(done) if !scouted(&done.0) && self.deposit(done.1) <= facets::limit().min(CODE_LIMIT)
                && fs::metadata("../out/Witness.lean")?.len() <= TURN_WITNESS
                && self.turns_pay(&price, bytes, methods, &first, &self.turn_runtime("../out")?)? => {
                write_new(TURN_PLAN, bytes.to_string())?;
                return Ok(done);
            }
            Ok(_) => {}
            Err(e) if !self.strict_trials && no_layout(&*e) => eprintln!("  [turns] kept counted loops: {e}"),
            Err(e) => return Err(e),
        }
        self.set_turns(0)?;
        lay()
    }

    fn compile(&self, asked: Asked) -> Result<()> {
        let log = progress::lake_build(&["+Main", "+Tarn.Tx.Generate", "+Tarn.Tx.Segments"])?;
        facets::remove(&self.module("Bundled"))?;
        parts::remove(&self.module("Witness"))?;
        if Path::new(PLACED).try_exists()? { fs::remove_file(PLACED)?; }
        let staged = staged::prepare_source(&log, &self.module("Witness"), &self.entry)?;
        let workload = !self.raw && (!self.test.is_empty() || !self.profiled.is_empty());
        let mut methods = if workload || !self.weights.is_empty() { self.methods()? } else { Vec::new() };
        let weights = self.method_weights(&methods)?;
        let closed = self.raw && self.constructor.is_none() && self.immutables == 0 && self.namespace.is_none();
        let pack = !self.allow_oversize && (remote::Region::Frame { closed }).transfer() == remote::Transfer::StaticCall;
        let script = include_str!("TxExport.lean")
            .replace("@PACK@", if pack { "true" } else { "false" })
            .replace("@IMMUTABLE_BYTES@", &self.deposit(0).to_string())
            .replace("@ENTRY@", &self.entry)
            .replace("@NAMESPACE@", &self.inside("Witness", "Verified"));
        let script = script.replacen("import Main\n", &format!("import {}\n", staged.as_deref().unwrap_or("Main")), 1);
        write_changed(".lake/TxExport.lean", &script)?;
        // Pass only explicit profiles to the optimizer. Test cases can
        // weight methods but must never cause execution during a build.
        let file = if self.profiled.is_empty() { None } else {
            let cases = self.profiled.iter().map(|case| case.heat_input(&methods)).collect::<Result<Vec<_>>>()?;
            let file = tempfile::NamedTempFile::new_in(".lake")?;
            serde_json::to_writer(file.as_file(), &cases)?;
            Some(file)
        };
        let profile = file.as_ref().map(|f| f.path());
        let native = large_entry(Path::new(".lake/build/lib/lean/Main.olean"), staged.is_some());
        let lay = |search| self.within(asked, |asked| self.lay_out(asked, &weights, search, profile, native));
        let mut layout = if self.fast {
            match self.lay_out(asked, &weights, Search::Fast, profile, native) {
                Ok(done) if self.fits_monolith(done.1).is_ok() => done,
                Err(why) if !retry_fast(&*why) => return Err(why),
                _ => {
                    println!("  [fast] no fitting first layout. Searching all layouts before splitting.");
                    lay(Search::Scout)?
                }
            }
        } else { lay(Search::Scout)? };
        let mut search = Search::Scout;
        let (trace, size) = loop {
            let (trace, size) = self.specialized(asked, &weights, &methods, layout, || lay(search))?;
            write_new("../out/Witness.trace", &trace)?;
            if self.allow_oversize || self.deposit(size) <= facets::limit() { break (trace, size); }
            if methods.is_empty() { methods = self.methods().unwrap_or_default(); }
            let Cut::Refused(why) = self.cut(asked, &weights, &methods, &trace, size, search)? else { return Ok(()) };
            if search == Search::Full || !skipped_search(&trace) { return Err(why.into()); }
            // TxSplit overwrote Witness.graph and its prices. Regenerate both
            // from Main before trying the monolith or planning another split.
            eprintln!("  [split] {why}\n  [split] retrying the full search without scouting");
            search = Search::Full;
            layout = lay(search)?;
        };
        let (trace, blocks) = trace.trim_end().rsplit_once("\nblocks ").ok_or("the export gave no number of blocks")?;
        if methods.is_empty() && trace.contains("\n  [fit]   0x") {
            // The names are for the reader alone, and asking takes a second.
            methods = self.methods().unwrap_or_default();
        }
        println!("{}", with_names(trace, &methods));
        if let Err(e) = self.fits(size) {
            // No later step may take it for the last build.
            fs::remove_file("../out/Witness.hex")?;
            return Err(e);
        }
        let tail = fs::read_to_string("../out/Embedded.hex")?;
        if packed::built() {
            let layout = packed::Layout::read()?;
            layout.install(&self.name, &self.entry, staged.is_some())?;
            fs::remove_file("../out/Embedded.hex")?;
            println!("{} built out/Witness.hex and {} packed accounts", self.name, layout.count()-1);
            return Ok(());
        }
        if Path::new(SATELLITES).try_exists()? {
            install_procedures(&self.name)?;
        }
        parts::Parts::install(&self.module("Witness"), &self.inside("Witness", "Verified"), &self.entry, &fs::read_to_string("../out/Witness.lean")?, staged.is_some())?;
        if tail.is_empty() {
            fs::remove_file("../out/Embedded.hex")?;
        } else {
            let code = fs::read_to_string("../out/Witness.hex")?;
            write_changed("../out/Witness.hex", &format!("{}{tail}", code.trim()))?;
        }
        write_changed("Witness.hex", &fs::read_to_string("../out/Witness.hex")?)?;
        println!("{} built out/Witness.hex", self.name);
        write_new(Path::new(".lake").join(BUILT), self.join_key())?;
        if let Some(name) = &self.constructor {
            self.create(name, "Main")?;
        }
        // Last, below the traces, since it asks for an edit.
        let statements = fs::read_to_string("Statements.lean").unwrap_or_default();
        if let Some(said) = block_names(&statements, &self.entry, blocks.parse()?) {
            println!("{said}");
        }
        Ok(())
    }

    /// The router and the facets of a code that is over the limit however much
    /// it shares. `trace` is of that code, which has `size` bytes.
    /// Return the reason for a layout refusal before installing any modules.
    fn cut(&self, asked: Asked, weights: &[(u32, u32)], methods: &[(String, u32)], trace: &str, size: usize, search: Search) -> Result<Cut> {
        println!("{}", with_names(trace.trim_end().rsplit_once("\nblocks ").map_or(trace, |(trace, _)| trace), methods));
        let tail = fs::read_to_string("../out/Embedded.hex")?;
        let image = tail.trim().len() / 2;
        // No later step may take it for the last build. Where the scout said how
        // many bytes there are, it is of a build before.
        if Path::new("../out/Witness.hex").exists() { fs::remove_file("../out/Witness.hex")?; }
        let limit = facets::limit();
        let room = limit.saturating_sub(self.deposit(image));
        if room == 0 {
            // Each router ends in them, whatever leaves it.
            let why = format!("the {} B of immutable words and embedded initcode after the code leave no room for a router", self.deposit(image));
            return Err(facets::no_split(self.deposit(size), limit, &why).into());
        }
        let bundled = self.module("Bundled");
        progress::lake_build(&["+Tarn.Tx.Splitting"])?;
        let script = include_str!("TxSplit.lean")
            .replace("@ENTRY@", &self.entry)
            .replace("@NAMESPACE@", &self.inside("Witness", "Verified"))
            .replace("@WITNESS@", &self.module("Witness"))
            .replace("@SPACE@", &bundled)
            .replace("@FACET_ROOM@", &remote::room(limit, remote::Transfer::DelegateCall).to_string())
            .replace("@CREATE@", self.constructor.as_deref().unwrap_or_default());
        write_changed(".lake/TxSplit.lean", &script)?;
        let mut command = lake_command();
        if search == Search::Full { command.env(crate::scout::FULL_SEARCH, "1"); }
        cache::configure(&mut command, self.cache.as_ref());
        command.args(["env", "lean", "--run", ".lake/TxSplit.lean"])
            .arg(own_exe()?)
            .args([size - image, room, limit, tarn::codegen::Analysis::workers().min(4)].map(|n| n.to_string()))
            .args(self.objective(asked, weights, false));
        // TxSplit redraws the router from Main but reads the monolith's prices
        // before overwriting them. A scouted monolith gets a fresh export instead.
        let price = "../out/Witness.price";
        let identity = format!("{:?}", (&self.entry, &self.namespace, self.objective(asked, weights, false),
            self.max_regress, limit, self.immutables, self.constructor.is_some(), image != 0, methods));
        let mut warm = self.cache.as_ref().and_then(|cache| facets::Warm::start(cache, &identity, &mut command));
        let mut saved = warm.as_ref().is_some_and(facets::Warm::trying).then(|| fs::read(price)).transpose()?;
        let mut original = (search == Search::Scout && !skipped_search(trace)).then(|| fs::read(price)).transpose()?;
        let said = loop {
            let result = optimized(&mut command, self.strict_trials);
            if let Some(prices) = saved.take() {
                let attempt = warm.as_mut().expect("prices saved for a kept partition");
                let retry = match &result {
                    Ok(said) => !attempt.matches(&facets::Facet::read(std::str::from_utf8(said)?)?.1),
                    Err(why) => split_refused(&**why),
                };
                if retry {
                    attempt.retry(&mut command);
                    write_new(price, prices)?;
                    if Path::new("../out/Witness.hex").try_exists()? { fs::remove_file("../out/Witness.hex")?; }
                    facets::discard_attempt(Path::new("../out"))?;
                    continue;
                }
            }
            let why = match result {
                Ok(said) => break said,
                Err(why) => why,
            };
            // What it tried last is no build either.
            if Path::new("../out/Witness.hex").try_exists()? { fs::remove_file("../out/Witness.hex")?; }
            if !split_refused(&*why) { return Err(why); }
            let why = why.to_string();
            let router_scouted = why.lines().any(|line| line.starts_with("  [split] router scout "));
            let Some(prices) = original.take().filter(|_| router_scouted) else {
                return Ok(Cut::Refused(facets::no_split(self.deposit(size), limit, &why)));
            };
            eprintln!("  [split] retrying the split without router scouting");
            write_new(price, prices)?;
            command.env(crate::scout::FULL_SEARCH, "1");
        };
        let said = String::from_utf8(said)?;
        let (trace, facets) = facets::Facet::read(&said)?;
        println!("{}", with_names(&trace, methods));
        for name in ["Witness", "Bundled"] {
            self.install(name, &format!("../out/{name}.lean"))?;
        }
        for name in ["Router", "RouterRuns", "Theorem"].into_iter().chain(self.constructor.as_ref().map(|_| "Constructor")) {
            self.install(&format!("Bundled.{name}"), &format!("../out/{name}.lean"))?;
        }
        for i in 0..facets.len() {
            for part in ["Code", "Runs", ""] {
                self.install(&format!("Bundled.Facet{i}{part}"), &format!("../out/Facet{i}{part}.lean"))?;
            }
        }
        if tail.is_empty() {
            fs::remove_file("../out/Embedded.hex")?;
        } else {
            let code = fs::read_to_string("../out/Witness.hex")?;
            write_changed("../out/Witness.hex", &format!("{}{tail}", code.trim()))?;
        }
        write_changed("Witness.hex", &fs::read_to_string("../out/Witness.hex")?)?;
        write_new(facets::BUILT, serde_json::to_string_pretty(&facets)?)?;
        println!("{} built out/Witness.hex and {} facets", self.name, facets.len());
        write_new(Path::new(".lake").join(BUILT), self.join_key())?;
        if self.constructor.is_some() {
            let module = format!("{bundled}.Constructor");
            progress::lake_build(&[&format!("+{module}")])?;
            self.create(&format!("{bundled}.create"), &module)?;
        }
        if !fs::read_to_string("Statements.lean").unwrap_or_default().contains("Bundled") {
            println!("The code is a router and facets now. src/Statements.lean has to import {bundled} and state {bundled}.bytecode, and the library of src/lakefile.toml needs the root {bundled}. With a constructor, tx_deploys takes {bundled}.create, which looks for the facets first.");
        }
        if let Some(warm) = warm { warm.finish(&facets); }
        Ok(Cut::Installed)
    }

    /// Lay out the prologue for the runtime just built. It runs once and no
    /// byte of it is deposited, so size decides. Creation.hex is what a
    /// creation transaction carries before the ABI words of the arguments.
    /// `module` has the constructor `name`.
    fn create(&self, name: &str, module: &str) -> Result<()> {
        let runtime = audit::input("../out/Witness.hex")?;
        let script = include_str!("TxCreate.lean")
            .replace("@CREATE@", name)
            .replace("@MODULE@", module)
            .replace("@NAMESPACE@", &self.inside("Creation", "Created"));
        write_changed(".lake/TxCreate.lean", &script)?;
        let mut command = lake_command();
        cache::configure(&mut command, self.cache.as_ref());
        let trace = optimized(
            command.args(["env", "lean", "--run", ".lake/TxCreate.lean", &runtime.len().to_string()])
                .arg(own_exe()?)
                .args(["lean", "../out/Prologue.graph", "../out", "Prologue"])
                .args(["--verify-ir", "--runs", "1", "--image", &runtime.len().to_string()])
                .args(if self.fast { &["--fast", "1"][..] } else { &[] }),
            self.strict_trials,
        )?;
        write_new("../out/Prologue.trace", &trace)?;
        print!("{}", String::from_utf8(trace)?);
        self.install("Creation", "../out/Prologue.lean")?;
        let initcode = [audit::input("../out/Prologue.hex")?, runtime].concat();
        write_changed("../out/Creation.hex", &evmrun::to_hex(&initcode))?;
        println!("{} built out/Creation.hex", self.name);
        Ok(())
    }

    fn creation(&self, runtime: &[u8]) -> Result<Option<audit::Creation>> {
        let Some(name) = &self.constructor else { return Ok(None) };
        let initcode = audit::input("../out/Creation.hex")?;
        let prologue = initcode.strip_suffix(runtime).ok_or("Creation.hex does not end in the runtime")?;
        Ok(Some(audit::Creation { entry: name.clone(), prologue: prologue.to_vec() }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_large_or_staged_entries_pay_for_the_native_link() {
        let file = tempfile::NamedTempFile::new().unwrap();
        file.as_file().set_len(8 << 20).unwrap();
        assert!(!large_entry(file.path(), false));
        assert!(large_entry(file.path(), true));
        file.as_file().set_len(56 << 20).unwrap();
        assert!(large_entry(file.path(), false));
        let command = export_command(false).unwrap();
        let args: Vec<_> = command.get_args().collect();
        assert_eq!(args, ["--keep-toolchain", "env", "lean", "--run", ".lake/TxExport.lean"]);
    }

    #[test]
    #[ignore = "requires Lean"]
    fn exporter_restores_the_original_graph_after_a_refused_or_costlier_redraw() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let dir = tmp.path().join("driver");
        fs::create_dir_all(tmp.path().join("out"))?;
        write_new(dir.join("lean-toolchain"), include_str!("../../formal/lean-toolchain"))?;
        let template = include_str!("TxExport.lean");
        let source = &template[template.find("/-- That the optimizer").unwrap()..template.find("/-- What a build starts").unwrap()];
        let run = r#"
def check (ok : Bool) (msg : String) : IO Unit := unless ok do throw (.userError msg)

def main : IO Unit := do
  let attempts ← IO.mkRef 0
  try
    let _ ← bestDrawing (α := Unit) true fun dir _ _ => do
      attempts.modify (·+1)
      IO.FS.writeFile s!"{dir}/Witness.under" "64"
      throw (IO.userError noLayout)
    throw (IO.userError "accepted two refused drawings")
  catch err =>
    let .userError reason := err | throw err
    unless reason == noLayout && (← attempts.get) == 3 do throw err
  for scenario in ["fast refusal","fast success","refusal","costlier","tie","cheaper",
      "sensitive","original refusal","both refused","original crash","raised crash",
      "original price","raised price","last retry"] do
    let fast := scenario.startsWith "fast"
    let retry := scenario == "last retry"
    let refused := scenario == "refusal" || scenario == "fast refusal"
    let raised ← IO.mkRef 0
    let original ← IO.mkRef 0
    let run := fun (dir : String) (under : List Nat) (last : Bool) => do
      let path := fun ext => s!"{dir}/Witness.{ext}"
      if under.isEmpty && !last then
        IO.FS.writeFile (path "under") "64"
        IO.FS.writeFile (path "hex") "before"
        IO.FS.writeFile (path "packed") "stale"
        throw (.userError noLayout)
      let old := under.isEmpty
      (if old then original else raised).modify (·+1)
      if !fast then
        check (dir != "../out") "shared comparison outputs"
        -- Both candidates must start before either finishes.
        let mark := fun b => s!"started-{scenario}-{b}"
        IO.FS.writeFile (mark old) dir
        for _ in [:500] do
          if ← System.FilePath.pathExists (mark (!old)) then break
          IO.sleep 5
        check ((← IO.FS.readFile (mark (!old))) != dir) "same directory"
      let tag := if old then "old" else if last then "final" else "raised"
      let final := if last then "PROC FINAL\n" else ""
      IO.FS.writeFile (path "graph") (s!"{under}\n" ++ final ++ "PROC ARRAY 1 2\n")
      IO.FS.writeFile (path "hex") tag
      IO.FS.writeFile (path (if old then "sites" else "local")) tag
      if !old && refused then throw (.userError "cannot draw")
      if retry && !old && !last then
        IO.FS.writeFile (path "under") (toString (under.headD 0 + 32))
        throw (.userError noLayout)
      if scenario == "both refused" || old && scenario == "original refusal" then throw (.userError noLayout)
      let side := if old then "original" else "raised"
      if scenario == side ++ " crash" then throw (.otherError 42 "crash")
      let cost := if old || scenario == "tie" then 10 else if scenario == "costlier" then 20 else 5
      IO.FS.writeFile (path "price") (if scenario == side ++ " price" then "bad" else s!"rank {cost}\n")
      if !fast && !last && scenario != "sensitive" then IO.FS.writeFile (path "stable") "1"
      return tag
    let result ← (bestDrawing fast run).toBaseIO
    check (!(← System.FilePath.readDir "../out").any (·.fileName.startsWith ".draw-")) "leaked drawing"
    if scenario.endsWith "crash" || scenario.endsWith "price" || scenario == "both refused" then
      match result with
      | .error (.otherError 42 _) => check (scenario.endsWith "crash") "wrong crash"
      | .error (.protocolError ..) => check (scenario.endsWith "price") "wrong protocol error"
      | .error (.userError msg) => check (scenario == "both refused" && msg == noLayout) "wrong refusal"
      | _ => throw (.userError "swallowed crash or bad price")
      check ((← IO.FS.readFile "../out/Witness.hex") == "before") "published on failure"
      continue
    let .ok (under,tag) := result | throw (.userError s!"unexpected refusal {scenario}")
    let old := refused || scenario == "tie" || scenario == "costlier"
    let expected := if old then "old" else if retry || scenario == "sensitive" then "final" else "raised"
    let count := if retry then 4 else if scenario == "sensitive" then 2 else 1
    check ((← raised.get) == count) s!"redundant search {scenario}"
    check ((← original.get) == (if fast && !refused then 0 else 1)) "wrong fallback count"
    check (under == (if old then [] else if retry then [160] else [64]) && tag == expected) "wrong state"
    check ((← IO.FS.readFile "../out/Witness.hex") == expected) "wrong bytecode"
    if fast then continue
    check ((← IO.FS.readFile "../out/Witness.graph") == s!"{under}\nPROC FINAL\nPROC ARRAY 1 2\n") "wrong graph"
    for (ext,present) in [("local",!old),("sites",old),("packed",false),("stable",false)] do
      check ((← System.FilePath.pathExists s!"../out/Witness.{ext}") == present) s!"wrong {ext}"

  -- Optional outputs can be unrelated directories, even on a valid redraw.
  let cost := "../out/Witness.cost"
  -- Exercise a differently cased directory entry on case-insensitive volumes.
  IO.FS.createDir "../out/witness.cost"
  unless ← System.FilePath.pathExists cost do IO.FS.rename "../out/witness.cost" cost
  IO.FS.writeFile (cost ++ "/keep") "unrelated"
  let before ← IO.FS.readFile "../out/Witness.hex"
  let collision ← (compareDrawings (fun dir _ _ => do
    IO.FS.writeFile s!"{dir}/Witness.hex" "replacement"
    IO.FS.writeFile s!"{dir}/Witness.price" "rank 1\n") [64]).toBaseIO
  check (!collision.toBool) "accepted an output directory"
  check ((← IO.FS.readFile (cost ++ "/keep")) == "unrelated") "lost directory contents"
  check ((← IO.FS.readFile "../out/Witness.hex") == before) "changed runtime on collision"
  IO.FS.createDir "backup"
  IO.FS.writeFile "backup/Witness.cost" "saved"
  let rollback ← (restoreDrawing "backup" [] ["Witness.cost"]).toBaseIO
  check (!rollback.toBool) "replaced directory during rollback"
  check ((← IO.FS.readFile "backup/Witness.cost") == "saved") "lost unrestored backup"
"#;
        write_new(dir.join("Driver.lean"), &format!("import Lean\n{source}\n{run}"))?;
        run_command(std::process::Command::new("lean").current_dir(dir).args(["--run", "Driver.lean"]))?;
        Ok(())
    }

    #[test]
    #[ignore = "requires Lake and a native linker"]
    fn native_exporter_relinks_after_source_or_library_changes() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let dir = tmp.path();
        write_new(dir.join("lean-toolchain"), include_str!("../../formal/lean-toolchain"))?;
        write_new(dir.join("lakefile.toml"), "name = 'sample'\n[[require]]\nname = 'support'\npath = 'lib'\n[[lean_lib]]\nname = 'Main'\n")?;
        write_new(dir.join("lib/lakefile.toml"), "name = 'support'\n[[lean_lib]]\nname = 'Support'\n")?;
        let source = dir.join("Main.lean");
        let library = dir.join("lib/Support.lean");
        let driver = dir.join(".lake/TxExport.lean");
        write_new(&library, "def suffix := \"a\"\n")?;
        write_new(&source, "import Support\ndef answer := \"1\" ++ suffix\n")?;
        write_new(&driver, "import Main\ndef main : IO Unit := IO.println answer\n")?;
        let export = || -> Result<String> {
            build_tool(dir, "TxExport", false)?;
            Ok(String::from_utf8(run_command(lake_command().current_dir(dir).args(["env", ".lake/build/bin/TxExport"]))?)?)
        };
        // Same length and mtime, so only a content change can invalidate it.
        let replace = |file: &Path, from: &str, to: &str| -> Result<()> {
            let time = file.metadata()?.modified()?;
            fs::write(file, fs::read_to_string(file)?.replace(from, to))?;
            fs::File::options().write(true).open(file)?.set_modified(time)?;
            Ok(())
        };
        assert_eq!(export()?, "1a\n");
        replace(&source, "1", "2")?;
        assert_eq!(export()?, "2a\n");
        replace(&library, "\"a\"", "\"b\"")?;
        assert_eq!(export()?, "2b\n");
        Ok(())
    }

    #[test]
    fn a_byte_costs_what_it_does_under_glamsterdam_unless_the_manifest_names_osaka() {
        let price = |line: &str| {
            let manifest = format!("name = \"a\"\nentry = \"main\"\n{line}");
            toml::from_str::<Project>(&manifest).map(|p| p.fork.byte_gas()).ok()
        };
        assert_eq!(price(""), Some(1530));
        assert_eq!(price("fork = \"glamsterdam\""), Some(1530));
        assert_eq!(price("fork = \"osaka\""), Some(200));
        assert_eq!(price("fork = \"prague\""), None);
    }

    #[test]
    fn a_build_is_for_gas_unless_the_manifest_or_a_flag_says_size() {
        let asked = |line: &str, flags: &[&str]| {
            let manifest = format!("name = \"a\"\nentry = \"main\"\n{line}");
            let flags: Vec<_> = flags.iter().map(|flag| flag.to_string()).collect();
            let asked = toml::from_str::<Project>(&manifest).ok()?.asked(&cli::Options::parse("build", &flags).ok()?);
            Some((asked.runs, asked.goal))
        };

        assert_eq!(asked("", &[]), Some((200, Goal::Gas)));
        assert_eq!(asked("opt = \"size\"\noptimizer_runs = 500", &[]), Some((500, Goal::Size)));
        assert_eq!(asked("opt = \"size\"", &["--opt", "gas"]), Some((200, Goal::Gas)));
        assert_eq!(asked("", &["--opt", "size", "--runs", "7"]), Some((7, Goal::Size)));
        for flags in [&["--opt", "fast"][..], &["--opt"], &["--runs", "x"], &["--size", "1"], &["--opt", "gas", "--opt", "size"]] {
            assert_eq!(asked("", flags), None, "{flags:?}");
        }
        assert_eq!(asked("opt = \"bytes\"", &[]), None);
    }

    fn project(lines: &str) -> Project {
        toml::from_str(&format!("name = \"a\"\nentry = \"main\"\n{lines}")).unwrap()
    }

    fn compare_turns(lines: &str, first: &str, next: &str) -> Result<bool> {
        let mut p = project(lines);
        p.validate_cases()?;
        let price = tarn::codegen::Objective::gas(&Default::default());
        p.turns_pay(&price, 2, &[], &evmrun::from_hex(first), &evmrun::from_hex(next))
    }

    #[test]
    fn bounded_turns_check_answers_even_after_a_gas_regression() {
        let profile = "[[profile]]\nname='call'";
        let zero = "60205ff3";
        let one = "60015f5260205ff3";
        let revert = "5f5ffd";
        for (first, next, reason) in [
            (zero, one, "miscompile"),
            ("00", revert, "miscompile"),
            (revert, "60205ffd", "miscompile"),
            ("00", "fe", "execution halted"),
            ("fe", "00", "execution halted"),
        ] {
            let error = compare_turns(profile, first, next).unwrap_err();
            let (message, class) = diag::report(&*error);
            assert_eq!(class, Some(diag::Class::Internal));
            assert!(message.contains("profile call") && message.contains(reason), "{message}");
        }
        // The candidate returns CALLVALUE, spending more to return zero
        // on the first case. Its second answer differs even at zero weight.
        let both = format!("{profile}\n[[profile]]\nname='paid'\nvalue=1\nweight=0");
        let value = "345f5260205ff3";
        assert!(!compare_turns(profile, zero, value).unwrap());
        assert!(compare_turns(&both, zero, value).unwrap_err().to_string().contains("miscompile on profile paid"));
        assert!(compare_turns(profile, value, zero).unwrap());
    }

    #[test]
    fn bounded_turns_validate_the_profile_when_both_layouts_agree() {
        let profile = "[[profile]]\nname='call'";
        for (expected, code) in [("returns=[1]", "60205ff3"), ("revert='01'", "5f5ffd"), ("", "5f5ffd")] {
            let error = compare_turns(&format!("{profile}\n{expected}"), code, code).unwrap_err();
            let (message, class) = diag::report(&*error);
            assert_eq!(class, Some(diag::Class::Workload));
            assert!(message.contains("profile call") && message.contains("expected"), "{message}");
        }
        assert!(compare_turns(&format!("{profile}\nrevert=''"), "60006000fd", "5f5ffd").unwrap());
        // A memory expansion that exceeds the transaction gas limit rules
        // out just that layout.
        let expensive = "5f63ffffffff5200";
        assert!(!compare_turns(profile, "00", expensive).unwrap());
        assert!(compare_turns(profile, expensive, "00").unwrap());
        assert!(compare_turns(profile, expensive, expensive).is_err());
    }

    #[test]
    fn bounded_turns_profile_the_embedded_image_before_immutable_words() -> Result<()> {
        let mut p = project("immutables=1\n[[profile]]\nname='image'\nreturns=[42,0]");
        p.validate_cases()?;
        let dir = tempfile::tempdir()?;
        // Copy the byte at offset 11 into the end of the first word.
        // The second word comes from the immutable suffix.
        write_new(dir.path().join("Witness.hex"), "6021600b601f3960405ff3")?;
        write_new(dir.path().join("Embedded.hex"), "2a")?;
        let code = p.turn_runtime(dir.path().to_str().unwrap())?;
        assert_eq!(code.len(), 11 + 1 + 32);
        let price = tarn::codegen::Objective::gas(&Default::default());
        assert!(!p.turns_pay(&price, 2, &[], &code, &code)?);
        Ok(())
    }

    #[test]
    fn bounded_turns_limit_final_growth_without_measured_calls() {
        for lines in ["", "[[profile]]\nname='cold'\nweight=0"] {
            assert!(compare_turns(lines, "0000", "00").unwrap());
            assert!(!compare_turns(lines, "00", "00").unwrap());
            assert!(compare_turns(lines, "00", "000000").unwrap());
            assert!(!compare_turns(lines, "00", "00000000").unwrap());
        }
    }

    #[test]
    fn a_build_passes_the_limit_and_what_a_call_may_pay() {
        let args = |lines: &str, flags: &[&str], weights: &[(u32, u32)]| {
            let p = project(lines);
            let flags: Vec<_> = flags.iter().map(|flag| flag.to_string()).collect();
            let o = cli::Options::parse("build", &flags).unwrap();
            p.objective(p.asked(&o), weights, o.fast).join(" ")
        };

        assert_eq!(args("", &[], &[]), "--runs 200 --byte-gas 1530 --fit 24576");
        assert_eq!(args("immutables = 2\nfork = \"osaka\"\nmax_regress = 100", &["--runs", "7"], &[(0xa9059cbb, 90), (1, 0)]),
            "--runs 7 --byte-gas 200 --fit 24512 --max-regress 100 --weight 0xa9059cbb=90 --weight 0x00000001=0");
        assert_eq!(args("immutables = 2\nopt = \"size\"", &["--fast"], &[]), "--runs 200 --byte-gas 1530 --fast 1 --fit 24512");
        // A build for size shares all it can, and has its own regress.
        assert_eq!(args("opt = \"size\"", &[], &[]), "--runs 200 --byte-gas 1530 --small 1");
        assert_eq!(args("max_regress = 100", &["--opt", "size"], &[]), "--runs 200 --byte-gas 1530 --small 1");
    }

    #[test]
    fn a_build_for_size_over_the_limit_gives_way_to_one_for_gas_that_fits() {
        // What each of the two searches ends with: bytes, or no code.
        type Search = std::result::Result<usize, &'static str>;
        let both = |lines: &str, size: Search, gas: Search| {
            let p = project(lines);
            let lay = |asked: Asked| {
                let (trace, ended) = if asked.goal == Goal::Gas { ("gas\nblocks 2", gas) } else { ("size\nblocks 1", size) };
                ended.map(|size| (trace.to_string(), size)).map_err(Into::into)
            };
            p.within(p.asked(&Default::default()), lay).map(|(trace, size)| (trace.lines().last().unwrap().to_owned(), size)).map_err(|e| e.to_string())
        };
        let built = |lines: &str, size: Search, gas: usize| both(lines, size, Ok(gas));
        let (one, two) = ("blocks 1".to_string(), "blocks 2".to_string());
        let none = "uncaught exception: the optimizer exited with 1";

        // The words after the code count: 24,352 B of code are the most here.
        let seven = "opt = \"size\"\nimmutables = 7";
        assert_eq!(built(seven, Ok(24352), 24000), Ok((one.clone(), 24352)));
        assert_eq!(built(seven, Ok(24353), 24352), Ok((two.clone(), 24352)));
        assert_eq!(built(seven, Ok(26257), 24353), Ok((one.clone(), 26257)), "neither fits, and `build` refuses it");
        assert_eq!(built(seven, Err(none), 24352), Ok((two, 24352)));
        assert_eq!(built(seven, Err("error: Main.lean:7:0: unknown identifier"), 24352), Err("error: Main.lean:7:0: unknown identifier".into()));
        // A bug of the optimizer stays an error, also beside a missing layout.
        for why in [
            "uncaught exception: the optimizer exited with 101 (error code: 101)",
            "uncaught exception: the optimizer exited with 10\n",
            "uncaught exception: the optimizer exited with 134",
            // The trace has a layout that was refused, and the checker the last.
            "  [dispatch] in the order of the source, the other one was not followed: the optimizer exited with 1\nuncaught exception: jump at PC 7",
        ] {
            assert_eq!(built(seven, Err(why), 24352), Err(why.into()));
            assert_eq!(both(seven, Ok(24353), Err(why)), Err(why.into()), "a search for gas that failed is not one that found less");
            assert_eq!(both(seven, Err(none), Err(why)), Err(why.into()));
        }
        // Where the search for gas has no layout either, the first counts.
        assert_eq!(both(seven, Ok(24353), Err(none)), Ok((one, 24353)));
        assert_eq!(both(seven, Err(none), Err(none)), Err(none.into()));
        // A build for gas is never made for size.
        assert_eq!(built("", Ok(1), 30000).map(|b| b.1), Ok(30000));
    }

    #[test]
    fn fast_does_not_repeat_an_exhausted_array_split() {
        let retry = |reason: &str| {
            let error: Box<dyn std::error::Error> = format!("{reason}\n{EXITED}1\n").into();
            retry_fast(&*error)
        };
        let over = "[array] caller 43939 B over the limit after all cuts (9 candidates)";
        assert!(retry(over), "an estimate is not a final refusal");
        assert!(!retry(&format!("{over} [measured]")));
        assert!(retry("[array] caller: array region needs more scratch"));
        assert!(retry("no layout"));
        assert!(retry(&format!("{over} [measured]\nother layout refused")));
    }

    #[test]
    fn a_gas_scout_after_an_oversize_build_for_size_keeps_its_estimate_and_signal() {
        let p = project("opt = \"size\"");
        for scout in ["  [split] scout 40000 B over 30720 B", "  [region] not kept: scout 40000 B over 30720 B"] {
            let (trace, size) = p.within(p.asked(&Default::default()), |asked| match asked.goal {
                Goal::Size => Ok(("size layout\nblocks 1".into(), 26000)),
                Goal::Gas => Ok((scout.into(), 42000)),
            }).unwrap();

            assert_eq!(size, 42000);
            assert!(trace.contains("size layout") && trace.contains(scout) && skipped_search(&trace), "{trace}");
        }
    }

    #[test]
    fn a_scouted_size_build_goes_to_the_split_before_another_search() {
        // Arrange
        let p = project("opt = \"size\"");
        let trace = "  [dispatch] by selector\n  [split] scout 40000 B over 30720 B\n";
        let goals = std::cell::RefCell::new(Vec::new());
        let lay = |asked: Asked| { goals.borrow_mut().push(asked.goal); Ok((trace.to_owned(), 40000)) };

        // Act
        let (said, size) = p.within(p.asked(&Default::default()), lay).unwrap();

        // Assert
        assert_eq!((said.as_str(), size), (trace, 40000));
        assert!(*goals.borrow() == [Goal::Size]);
        assert!(!scouted("  [size] the runtime has 30000 B\nblocks 1"));
    }

    #[test]
    fn keys_about_gas_and_bytes_that_do_not_go_together_are_refused() {
        for (lines, said) in [
            ("opt = \"size\"\nmax_regress = 1", Some("max_regress is for opt = \"gas\"")),
            ("max_regress = 1\n[weights]\nswap = 2", None),
            ("opt = \"size\"\n[weights]\nswap = 2", None),
        ] {
            let error = project(lines).check_objective().err().map(|e| e.to_string());
            assert_eq!(error.is_some(), said.is_some(), "{lines}");
            assert!(said.is_none_or(|said| error.unwrap().contains(said)), "{lines}");
        }
        for lines in ["max_regress = -1", "[weights]\nswap = -1", "[weights]\nswap = 1.5", "[weights]\nswap = \"2\""] {
            assert!(toml::from_str::<Project>(&format!("name = \"a\"\nentry = \"main\"\n{lines}")).is_err(), "{lines}");
        }
    }

    #[test]
    fn only_facet_layout_and_constructor_refusals_reopen_the_search() {
        let refused = |message: &str| {
            let error: Box<dyn std::error::Error> = message.to_owned().into();
            split_refused(&*error)
        };
        assert!(refused("uncaught exception: the optimizer exited with 1, asked for Facet0: no layout"));
        assert!(refused(".lake/TxSplit.lean:401:14: error: the constructor create of a contract with facets has to come from tx_constructor"));
        assert!(!refused("uncaught exception: the optimizer exited with 1, asked for the order of the methods"));
        assert!(!refused(".lake/TxSplit.lean:401:14: error: unknown identifier"));
        assert!(!refused("uncaught exception: jump at PC 7"));
    }

    #[test]
    fn an_export_says_whose_error_ended_it() {
        let run = |script: &str, strict| optimized(Command::new("sh").args(["-c", script]), strict);
        let ended = |code: u32| run(&format!("echo '[region] not used: the optimizer exited with 1'; echo 'uncaught exception: the optimizer exited with {code}' >&2; exit 1"), false).unwrap_err();

        // A refusal, and a file that the disk had no room for.
        assert!(no_layout(&*ended(1)) && !no_layout(&*ended(2)));
        for code in [1, 2] {
            assert!(!ended(code).is::<diag::Failure>() && !ended(code).is::<Unfinished>(), "{code}");
        }
        for code in [101, 134, 139] {
            let (text, class) = diag::report(&*ended(code));
            assert!(class == Some(diag::Class::Internal) && text.contains("This is a bug of Tarn") && !no_layout(&*ended(code)), "{text}");
        }
        for code in [130, 137, 143] {
            assert!(ended(code).is::<Unfinished>() && !no_layout(&*ended(code)), "{code}");
        }
        // The checker, after a layout that another stood in for.
        let checker = run("echo 'the optimizer exited with 1'; echo 'uncaught exception: jump at PC 7'; exit 1", false).unwrap_err();
        assert!(!checker.is::<diag::Failure>() && !no_layout(&*checker));
        // What the scripts are told.
        let told = |strict| String::from_utf8(run("echo $LEAN_ABORT_ON_PANIC $TARN_STRICT_TRIALS", strict).unwrap()).unwrap();
        assert_eq!(told(true), "1 1\n");
        assert!(told(false).starts_with('1'));
    }

    #[test]
    fn dispatch_counts_the_selected_workload() {
        let methods = [("a()".to_owned(), 1), ("b()".to_owned(), 2)];
        let cases = r#"
[[test]]
name = "one"
fn = "a"
returns = []
[[test]]
name = "two"
selector = "00000001"
returns = []
[[test]]
name = "bad"
fn = "b"
revert = ""
"#;
        assert_eq!(project(cases).method_weights(&methods).unwrap(), [(1, 2), (2, 0)]);
        let profile = format!("{cases}\n[[profile]]\nname='hot'\nfn='b'\nweight=7");
        assert_eq!(project(&profile).method_weights(&methods).unwrap(), [(1, 0), (2, 7)]);
        let call = project(&format!("{profile}\nvalue=42\nargs=[5]"));
        assert_eq!(call.profiled[0].heat_input(&methods).unwrap(),
            (7, "42".into(), format!("00000002{:064x}", 5)));
        let explicit = format!("{profile}\n[weights]\na=9");
        assert_eq!(project(&explicit).method_weights(&methods).unwrap(), [(1, 9)]);
    }

    #[test]
    fn a_weight_is_of_one_method_by_its_name_or_signature() {
        let methods = [("swap(uint256)", 1), ("swap(uint256,address)", 2), ("setFee(uint256)", 3), ("setFee(uint256)", 3)]
            .map(|(sig, id)| (sig.to_string(), id));
        let of = |lines: &str| weighted(&project(&format!("[weights]\n{lines}")).weights, &methods).map_err(|e| e.to_string());

        assert_eq!(of("setFee = 0\n\"swap(uint256)\" = 100"), Ok(vec![(1, 100), (3, 0)]));
        assert_eq!(of(""), Ok(vec![]));
        for (lines, said) in [
            ("swap = 2", "several methods. Name one by its signature: \"swap(uint256)\", \"swap(uint256,address)\""),
            ("fee = 2", "names fee, which is no method. There are: swap(uint256), "),
            ("setFee = 2\n\"setFee(uint256)\" = 3", "two weights for one method"),
        ] {
            let error = of(lines).unwrap_err();
            assert!(error.contains(said), "{error}");
        }
    }

    #[test]
    fn a_trace_names_the_methods_that_pay() {
        let methods = [("setFee(uint256)".to_string(), 0x69fe0e2d)];
        let trace = "  [outline] 0x69fe0e2d\n  [fit]   0x69fe0e2d: 30 gas, in 1 places\n  [fit]   0x00000001: 3 gas, in 1 places\n  [fit]   2 other methods: nothing";

        let said = with_names(trace, &methods);

        assert_eq!(said, trace.replace("[fit]   0x69fe0e2d", "[fit]   setFee(uint256)"));
        assert_eq!(with_names(trace, &[]), trace);

        let trace = "  [region] calls in 0x69fe0e2d, 0x00000001, 0x69fe0e2d";
        assert_eq!(with_names(trace, &methods), "  [region] calls in setFee(uint256), 0x00000001, setFee(uint256)");
    }

    #[test]
    fn a_failed_proof_of_shared_code_names_the_build_to_try() {
        let hint = "tarn build --opt gas";
        let said = |text: &str, sites| shared(text.into(), sites).to_string();

        assert!(said("error: Statements.lean:9:0: maximum recursion depth", true).contains(hint));
        assert!(!said("error: Statements.lean:9:0: maximum recursion depth", false).contains(hint));
        assert!(!said("cannot run lake", true).contains(hint));
    }

    #[test]
    fn main_is_elaborated_again_after_a_change_of_join_after() {
        let tmp = tempfile::tempdir().unwrap();
        let built = tmp.path().join("build/lib/lean");
        fs::create_dir_all(&built).unwrap();
        // The first project has no key and no stamp, like one of an older tarn.
        for (key, again) in [("", false), ("0", true), ("0", false), ("256", true), ("", true), ("", false)] {
            for file in ["Main.olean", "Main.trace", "Witness.olean"] {
                fs::write(built.join(file), "").unwrap();
            }

            renew(tmp.path(), READ, key, "Main").unwrap();

            let kept = ["Main.olean", "Main.trace", "Witness.olean"].map(|file| built.join(file).exists());
            assert_eq!(kept, [!again, !again, true], "{key:?}");
        }
    }

    #[test]
    fn statements_is_compiled_again_after_a_change_of_the_lock() {
        let tmp = tempfile::tempdir().unwrap();
        let built = tmp.path().join("build/lib/lean");
        fs::create_dir_all(&built).unwrap();
        // Without a stamp nobody knows which lock the object has.
        for (lock, again) in [("{}\n", true), ("{}\n", false), ("{ }\n", true), ("", true)] {
            for file in ["Statements.olean", "Statements.trace", "Main.olean"] {
                fs::write(built.join(file), "").unwrap();
            }

            renew(tmp.path(), LOCKED, lock, "Statements").unwrap();

            let kept = ["Statements.olean", "Statements.trace", "Main.olean"].map(|file| built.join(file).exists());
            assert_eq!(kept, [!again, !again, true], "{lock:?}");
        }
    }

    #[test]
    fn a_failed_proof_names_the_key_only_after_a_change_of_it() {
        let tmp = tempfile::tempdir().unwrap();
        let said = |key: &str| moved(tmp.path(), key).is_some();

        // A checkout with a witness from elsewhere has no stamp.
        let unknown = said("0");
        fs::write(tmp.path().join(BUILT), "").unwrap();
        let (same, changed) = (said(""), said("0"));

        assert_eq!((unknown, same, changed), (false, false, true));
        assert!(moved(tmp.path(), "0").unwrap().contains("Run `tarn build` again"));
    }

    const FILES: [&str; 8] = [
        "Tarn.toml", "src/lakefile.toml", "src/lean-toolchain", "src/Main.lean", "src/Statements.lean",
        "src/Spec.lean", "foundry.toml", "test/Contract.t.sol",
    ];

    #[test]
    fn a_new_project_names_the_library_once() {
        let checkout = InitLibrary::Path(env!("CARGO_MANIFEST_DIR").into());
        let release = InitLibrary::Git { git: "https://example.org/tarn.git".into(), rev: "deadbeef".into() };
        for library in [checkout, release] {
            let tmp = tempfile::tempdir().unwrap();
            let dir = tmp.path().join("mycounter");
            init(&dir, &library).unwrap();

            let read = |file: &str| fs::read_to_string(dir.join(file)).unwrap();
            let project: Project = toml::from_str(&read("Tarn.toml")).unwrap();
            assert_eq!(project.name, "mycounter");
            assert_eq!((project.entry.as_str(), project.constructor.as_deref()), ("dispatch", Some("create")));
            assert_eq!(read("src/lean-toolchain"), include_str!("../../formal/lean-toolchain"));

            let lakefile = read("src/lakefile.toml");
            let package: toml::Table = lakefile.parse().unwrap();
            let [require] = package["require"].as_array().unwrap().as_slice() else { panic!("{lakefile}") };
            assert_eq!(require["name"].as_str(), Some("tarn"));
            match &library {
                InitLibrary::Path(root) => {
                    assert_eq!(require["path"].as_str(), Some(format!("{root}/formal").as_str()));
                    assert!(lakefile.contains("# A path of this machine."), "{lakefile}");
                }
                InitLibrary::Git { git, rev } => {
                    let expected = [("git", git.as_str()), ("rev", rev.as_str()), ("subDir", "formal")];
                    assert!(expected.iter().all(|(key, value)| require[*key].as_str() == Some(value)), "{lakefile}");
                }
            }
        }
    }

    #[test]
    fn a_new_project_says_whether_the_library_is_built() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("library");
        fs::create_dir_all(root.join("formal")).unwrap();
        fs::write(root.join("formal/lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        let (dir, formal) = (tmp.path().join("mycounter"), tmp.path().join("mycounter/src"));
        init(&dir, &InitLibrary::Path(root.display().to_string())).unwrap();
        assert!(library_note(&formal).contains("may take a few minutes"));

        let built = root.join("formal/.lake/build/lib/lean/Tarn/Tx");
        fs::create_dir_all(&built).unwrap();
        fs::write(built.join("Constructor.olean"), "").unwrap();
        assert!(library_note(&formal).contains("may take a few minutes"));
        fs::write(built.join("Generate.olean"), "").unwrap();
        assert!(library_note(&formal).contains("ready to run"));
    }

    #[test]
    fn a_new_project_overwrites_nothing() {
        for file in FILES {
            let tmp = tempfile::tempdir().unwrap();
            let dir = tmp.path().join("contract");
            fs::create_dir_all(dir.join(file).parent().unwrap()).unwrap();
            fs::write(dir.join(file), "mine").unwrap();

            let error = init(&dir, &InitLibrary::git(None, None)).unwrap_err().to_string();

            assert_eq!(error, format!("{file} already exists"));
            assert_eq!(fs::read_to_string(dir.join(file)).unwrap(), "mine");
            let written = FILES.iter().filter(|f| dir.join(f).exists()).count();
            assert_eq!(written, 1, "{file}");
        }
    }

    #[test]
    fn foundry_has_directories_of_its_own() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().join("my-counter");
        fs::create_dir(&dir).unwrap();
        init(&dir, &InitLibrary::git(None, None)).unwrap();

        let config: toml::Table = fs::read_to_string(dir.join("foundry.toml")).unwrap().parse().unwrap();
        let profile = &config["profile"]["default"];
        for (key, value) in [("src", "out"), ("test", "test"), ("out", "forge-out"), ("cache_path", "forge-cache")] {
            assert_eq!(profile[key].as_str(), Some(value));
        }
        let ignored = fs::read_to_string(dir.join(".gitignore")).unwrap();
        for line in ["src/.lake/", "src/Witness.lean", "src/Witness/", "src/Witness.hex", "src/Creation.lean", "out/", "forge-out/", "forge-cache/"] {
            assert!(ignored.lines().any(|l| l == line), "{line}");
        }
        // The names are those that an export gives its files.
        let test = fs::read_to_string(dir.join("test/My_counter.t.sol")).unwrap();
        assert!(test.contains("import {IMy_counter, My_counterDeploy} from \"../out/My_counterDeploy.sol\";"), "{test}");
        assert_eq!(foundry::tx_files("my-counter")[2], "My_counterDeploy.sol");
        assert!(!test.contains('@'), "{test}");
    }

    #[test]
    fn a_gitignore_is_kept() {
        let tmp = tempfile::tempdir().unwrap();
        fs::write(tmp.path().join(".gitignore"), "mine\n").unwrap();
        init(tmp.path(), &InitLibrary::git(None, None)).unwrap();
        assert_eq!(fs::read_to_string(tmp.path().join(".gitignore")).unwrap(), "mine\n");
    }

    #[test]
    fn a_directory_without_a_usable_name_is_called_contract() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().join("my counter");
        init(&dir, &InitLibrary::git(None, None)).unwrap();
        assert!(fs::read_to_string(dir.join("Tarn.toml")).unwrap().contains("name = \"contract\""));
        assert!(dir.join("test/Contract.t.sol").is_file());
    }

    #[test]
    fn a_build_asks_for_names_only_where_a_list_has_another_number() {
        let named = "/- tx_segments -/\ntx_segments dispatch code witness cuts states [got, pay,\n  payDone]\n";
        let without = "\ntx_segments dispatch code witness cuts states\n\ntx_segments other code witness cuts states [a]\n";

        let said = block_names(named, "dispatch", 4).unwrap();

        assert!(said.contains("has 4 blocks") && said.contains("names 3") && said.contains("Leave the list out"), "{said}");
        for (statements, blocks) in [(named, 3), (without, 4), ("", 2)] {
            assert_eq!(block_names(statements, "dispatch", blocks), None);
        }
    }

    #[test]
    fn a_package_is_not_named_as_the_library() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().join("tarn");
        init(&dir, &InitLibrary::git(None, None)).unwrap();
        let lakefile = fs::read_to_string(dir.join("src/lakefile.toml")).unwrap();
        assert!(lakefile.starts_with("name = \"contract\""), "{lakefile}");
    }
}
