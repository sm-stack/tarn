//! A Tx project uses an ordinary Lake package in formal/. Main defines the
//! entry, Witness is generated and Statements composes the checked segments.
use super::*;
use std::collections::BTreeSet;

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

/// What a build takes: the runs a byte is spread over and the goal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Asked {
    runs: u64,
    goal: Goal,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct TxProject {
    kind: String,
    name: String,
    entry: String,
    constructor: Option<String>,
    /// How many words of the constructor follow the code in the account.
    #[serde(default)]
    immutables: usize,
    optimizer_runs: Option<u64>,
    #[serde(default)]
    opt: Goal,
    /// The fork whose price of a deployed byte layouts are compared by.
    #[serde(default)]
    fork: Fork,
    /// Where paths meet, how many steps may be written twice in a method
    /// before what follows is compiled once. `tx_dispatch` reads the key.
    join_after: Option<u32>,
    #[serde(default)]
    raw_entry: bool,
    /// Generate `<namespace>/Witness.lean` and `<namespace>/Creation.lean`, so
    /// that one module can import the witnesses of several projects.
    namespace: Option<String>,
    /// Whether a runtime over the EIP-170 limit is built and proved. Only
    /// `build` sets it.
    #[serde(skip)]
    allow_oversize: bool,
}

pub(super) fn manifest() -> Result<Option<TxProject>> {
    let Some(path) = ["Tarn.toml", "tarn.toml"]
        .into_iter()
        .find(|p| Path::new(p).is_file())
    else {
        return Ok(None);
    };
    let config = fs::read_to_string(path)?;
    if !config.contains("kind") || !config.parse::<toml::Table>()?.contains_key("kind") {
        return Ok(None);
    }
    let p: TxProject = toml::from_str(&config)?;
    if p.kind != "tx"
        || !valid_name(&p.name)
        || ![Some(&p.entry), p.constructor.as_ref(), p.namespace.as_ref()]
            .into_iter()
            .flatten()
            .flat_map(|name| name.split('.'))
            .all(|s| valid_name(s) && !s.contains('-') && !s.as_bytes()[0].is_ascii_digit())
    {
        return Err("expected kind = \"tx\", a project name and Lean names of the entry and any constructor and namespace".into());
    }
    Ok(Some(p))
}

/// The `[[require]]` of a new Lake package. It is the one place that names
/// the library: a Tx manifest has no key for it.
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

/// Where Lake has the library of the package in `formal`, or will put it.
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
    let own = ["Tarn.toml", "formal/lakefile.toml", "formal/lean-toolchain", "formal/Main.lean", "formal/Statements.lean", "foundry.toml"];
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
        "kind = \"tx\"\nname = \"{name}\"\nentry = \"dispatch\"\nconstructor = \"create\"\noptimizer_runs = 200\n"
    );
    let lakefile = format!(
        "name = \"{package}\"\ndefaultTargets = [\"Statements\"]\n\n{}
[[lean_lib]]\nname = \"Statements\"\nroots = [\"Main\", \"Statements\", \"Witness\", \"Creation\"]\n",
        requirement(library)
    );
    let solidity = include_str!("tx-init/Test.sol").replace("@NAME@", &contract);
    fs::create_dir_all(dir.join("formal"))?;
    fs::create_dir_all(dir.join("test"))?;
    let texts = [
        &manifest, &lakefile, &toolchain, include_str!("tx-init/Main.lean"), include_str!("tx-init/Statements.lean"),
        include_str!("tx-init/foundry.toml"),
    ];
    for (file, text) in own.iter().zip(texts).chain([(&test.as_str(), solidity.as_str())]) {
        write_new(dir.join(file), text)?;
    }
    let ignored = include_str!("tx-init/gitignore");
    println!("Created {name} in {}", dir.display());
    // A repository often has one already, and its lines are not ours to change.
    if dir.join(".gitignore").exists() {
        let lines: Vec<_> = ignored.lines().filter(|l| !l.is_empty() && !l.starts_with('#')).collect();
        println!("Your .gitignore is as it was. Add to it: {}", lines.join(" "));
    } else {
        write_new(dir.join(".gitignore"), ignored)?;
    }
    println!("\nNext:\n  cd {}\n  tarn check\n  tarn build\n  tarn test\n  tarn audit\n", shell_quote(dir));
    println!("{}", library_note(&dir.join("formal")));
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

/// What to say where Statements names the blocks of the code and has another
/// number of names. The library names them after the methods without a list.
fn block_names(statements: &str, entry: &str, blocks: usize) -> Option<String> {
    let (_, rest) = statements.split_once(&format!("\ntx_segments {entry} "))?;
    // The list ends the command, and is not one of a command below.
    let (list, _) = rest.split("\ntx_").next()?.split_once("states [")?.1.split_once(']')?;
    let had = list.split(',').filter(|n| !n.trim().is_empty()).count();
    (had != blocks).then(|| format!("The code has {blocks} blocks to name, and formal/Statements.lean names {had} after `states`. Leave the list out, and each is called after its method, or give one name for each."))
}

/// From how many methods on a build says that a table can be `hybrid`. With
/// fewer the comparisons cost about what they save.
const MANY_METHODS: usize = 16;

/// What to say of a table that asks for `methods` one after another.
fn order_hint(methods: usize) -> Option<String> {
    (methods >= MANY_METHODS).then(|| format!("The table asks for its {methods} methods one after another, at 22 gas each. With `hybrid 4` after the list in tx_dispatch only the first 4 are, and the others are found by halves of their selectors. The last ones then cost less, and those just after the first 4 somewhat more."))
}

/// Build `modules` and run one step of TxProbe.lean on them, in one Lean
/// process that imports nothing of the project itself.
pub(super) fn probe(modules: &[&str], step: &str) -> Result<String> {
    let lib = include_str!("TxProbe.lean").replace("-- @INSTANCES@\n", include_str!("Instances.lean"));
    script("TxProbe.lean", &lib, &[&["+Tarn.Tx.Dispatch"], modules].concat(), step)
}

/// Builds `modules`, then runs `step` after the Lean source `lib`.
pub(super) fn script(name: &str, lib: &str, modules: &[&str], step: &str) -> Result<String> {
    progress::lake_build(modules)?;
    let path = format!(".lake/{name}");
    write_changed(&path, &format!("{lib}\n#eval ({step} : IO Unit)\n"))?;
    let out = run_command(Command::new("lake").args(["env", "lean", &path]))?;
    Ok(String::from_utf8(out)?)
}

/// An error of the proof of a code that shares parts, and the build to try.
fn shared(e: Box<dyn std::error::Error>, sites: bool) -> Box<dyn std::error::Error> {
    let said = e.to_string();
    if !sites || e.is::<diag::Failure>() || !said.contains("Statements.lean") { return e; }
    format!("{said}\nThe code has shared parts (opt = \"size\"). If its own proof fails and not yours, 'tarn build --opt gas' makes a code without them.").into()
}

/// Under `.lake`: the `join_after` that Main was last elaborated with, and
/// that of the last build.
const READ: &str = "join_after";
const BUILT: &str = "join_after.built";
/// There too: the digest of the source and the files of the last export.
const EXPORTED: &str = ".lake/exported";

/// Lake does not know that Main reads `join_after`: after a change of the
/// key Main is built again.
fn renew(lake: &Path, key: &str) -> Result<()> {
    let stamp = lake.join(READ);
    if fs::read_to_string(&stamp).unwrap_or_default() == key {
        return Ok(());
    }
    for file in ["Main.olean", "Main.trace"] {
        let path = lake.join("build/lib/lean").join(file);
        if path.exists() {
            fs::remove_file(path)?;
        }
    }
    write_new(stamp, key)
}

/// What to say below a proof that failed, if the witness was built here with
/// another `join_after`. One that still holds needs no build.
fn moved(lake: &Path, key: &str) -> Option<String> {
    let built = fs::read_to_string(lake.join(BUILT)).ok()?;
    (built != key).then(|| "Tarn.toml has another `join_after` than at the last build. Run `tarn build` again.".into())
}

/// Those of `sources` that Main and Statements can import, directly or not. A
/// module whose name stands in a comment as a word of its own counts too, and
/// so does one whose name is no plain identifier: at worst a build is repeated.
fn needed(sources: &[(PathBuf, String)]) -> Vec<&PathBuf> {
    let module = |path: &Path| -> String {
        let parts: Vec<_> = path.with_extension("").iter().map(|p| p.to_string_lossy().into_owned()).filter(|p| p != ".").collect();
        parts.join(".")
    };
    let plain = |name: &str| name.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '.' | '\''));
    let names: Vec<_> = sources.iter().map(|s| module(&s.0)).collect();
    let mut found: Vec<_> = names.iter().map(|name| matches!(name.as_str(), "Main" | "Statements") || !plain(name)).collect();
    let mut work: Vec<_> = (0..names.len()).filter(|&i| found[i]).collect();
    while let Some(i) = work.pop() {
        let text = ["--", "/-", "-/", "«", "»"].iter().fold(sources[i].1.clone(), |text, mark| {
            text.replace(mark, if mark.is_ascii() { " " } else { "" })
        });
        let words: BTreeSet<_> = text.split_whitespace().collect();
        for (j, name) in names.iter().enumerate() {
            if !found[j] && words.contains(name.as_str()) {
                found[j] = true;
                work.push(j);
            }
        }
    }
    sources.iter().zip(found).filter(|(_, found)| *found).map(|(s, _)| &s.0).collect()
}

impl TxProject {
    pub(super) fn execute(mut self, cmd: &str, args: &[String], look: Option<cli::Look>) -> Result<()> {
        let (target, args) = if cmd == "audit" { ethlib::Target::take(args).map_err(|e| usage(e.to_string()))? } else { (None, args.to_vec()) };
        // What follows `--` is for Forge.
        let split = args.iter().position(|a| a == "--").filter(|_| matches!(cmd, "test" | "deploy"));
        let (args, own) = split.map_or((&args[..], &[][..]), |at| (&args[..at], &args[at + 1..]));
        let o = match cmd {
            "build" | "audit" | "test" if look.is_none() => cli::Options::parse(cmd, args)?,
            _ => Default::default(),
        };
        if o.profile {
            return Err(cli::misuse(cmd, "--profile is for stateless projects. For the gas of a stateful one run tarn test -- --gas-report"));
        }
        let deployment = if cmd == "deploy" { Some(forge::Deployment::parse(args)?) } else { None };
        if o.jobs.is_some() || o.opt_jobs.is_some() || o.no_cache || o.strict_trials || o.keep_failed || o.checker.is_some() || o.reuse_lib {
            return Err(cli::misuse(cmd, "a stateful (kind = \"tx\") project has no -j, --opt-jobs, --no-cache, --strict-trials, --keep-failed or --checker. LEAN_NUM_THREADS bounds its proofs"));
        }
        if o.words.len() > 1 {
            return Err(cli::misuse(cmd, "a stateful project has one runtime and no ROM"));
        }
        let supplied = o.words.first().map(|path| audit::input(path)).transpose()?;
        self.allow_oversize = o.allow_oversize;
        env::set_current_dir("formal").map_err(|e| format!("cannot enter formal/, the Lake package of the project: {e}"))?;
        renew(Path::new(".lake"), &self.join_key())?;
        progress::announce(Path::new("."));
        let done = match (cmd, look, target) {
            ("check", ..) => self.check(),
            ("build", ..) => self.make(&o),
            ("test", ..) => self.test(&o, own),
            ("deploy", ..) => self.deploy(&deployment.expect("parsed above"), own),
            ("audit", Some(cli::Look::Summary(module)), _) => inspect::tx(module.as_deref().unwrap_or("Main")),
            ("audit", Some(cli::Look::Expanded(name)), _) => inspect::tx_expanded(name.as_ref().unwrap_or(&self.entry)),
            ("audit", _, Some(target)) => self.refine(supplied, target),
            ("audit", ..) => self.prove(supplied, true, false).map(drop),
            _ => Err(usage(cli::HELP)),
        };
        if done.is_ok() && cmd == "audit" {
            liveness::warn();
        }
        let done = done.map_err(|e| if matches!(cmd, "build" | "audit") { shared(e, Path::new(ethlib::SITES).exists()) } else { e });
        match (done, moved(Path::new(".lake"), &self.join_key())) {
            (Err(e), Some(said)) if matches!(cmd, "build" | "audit") && !e.is::<diag::Failure>() => Err(format!("{e}\n{said}").into()),
            (done, _) => done,
        }
    }

    /// The flags of a build over what the manifest says.
    fn asked(&self, o: &cli::Options) -> Asked {
        Asked { runs: o.runs.or(self.optimizer_runs).unwrap_or(DEFAULT_RUNS), goal: o.opt.unwrap_or(self.opt) }
    }

    /// The key as a stamp has it. Without the key it is empty.
    fn join_key(&self) -> String {
        self.join_after.map(|n| n.to_string()).unwrap_or_default()
    }

    /// Elaborate Main, where `tx_dispatch` and `tx_constructor` read the
    /// source. No code and no proof of any.
    fn check(&self) -> Result<()> {
        let log = progress::lake_build(&["+Main"])?;
        println!("Checked {}", self.name);
        if let Some(note) = progress::sorry_note(&log) {
            eprintln!("{note}");
        }
        Ok(())
    }

    /// Compile, then check the proof of the bytes and export them. The first
    /// step alone is `unproved`, and `proof_only` the others.
    fn make(&self, o: &cli::Options) -> Result<()> {
        // Of the bytes before. After a refusal there is none.
        self.remove_export()?;
        // The source may be edited while Lean reads it.
        let source = self.source()?;
        if !o.proof_only {
            self.build(self.asked(o))?;
        }
        if o.unproved() {
            println!("{UNPROVED}");
            return Ok(());
        }
        self.export()?;
        self.exported(source)?.save(Path::new(EXPORTED))
    }

    /// The manifest and the Lean files that a build reads, without those that
    /// it writes. A Spec that Main and Statements do not import is not read.
    fn source(&self) -> Result<cache::Key> {
        let mut key = cache::Key::compiler()?;
        key.file(cache::manifest())?;
        for file in ["lakefile.toml", "lean-toolchain"] {
            key.file(file)?;
        }
        let made = ["Witness", "Creation"].map(|name| Path::new(".").join(audit::module_path(&self.module(name))));
        let texts = lean_sources(Path::new("."))?.into_iter()
            .map(|path| fs::read_to_string(&path).map(|text| (path, text)))
            .collect::<std::io::Result<Vec<_>>>()?;
        for path in needed(&texts) {
            if !made.contains(path) {
                key.file(path)?;
            }
        }
        Ok(key)
    }

    /// `source` with the library and the files of the export.
    fn exported(&self, mut source: cache::Key) -> Result<cache::Key> {
        if let Some(library) = library(Path::new(".")) {
            for path in lean_sources(&library.join("Tarn"))? {
                source.file(path)?;
            }
        }
        let out = Path::new("../out");
        for file in ["Witness.hex", "Creation.hex"].map(String::from).iter().chain(&foundry::tx_files(&self.name)) {
            let path = out.join(file);
            source.add(file);
            source.add(if path.exists() { fs::read(path)? } else { vec![] });
        }
        Ok(source)
    }

    /// Whether the export is of a build that passed on the present source.
    fn current(&self) -> Result<bool> {
        Ok(self.exported(self.source()?)?.matches(EXPORTED))
    }

    /// Build unless the export is of this source, then run Forge's tests.
    fn test(&self, o: &cli::Options, own: &[String]) -> Result<()> {
        forge::ready()?;
        if !self.current()? {
            println!("Building {} first: out/ is not what this tarn built from the present source.", self.name);
            self.make(&Default::default())?;
        }
        self.sized(&audit::input("../out/Witness.hex")?)?;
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
        if !self.current()? {
            return Err("out/ is not what this tarn built from the present source. Run 'tarn build', and deploy what it made".into());
        }
        self.sized(&audit::input("../out/Witness.hex")?)?;
        self.export()?;
        forge::deploy(&foundry::contract_name(&self.name), deployment, own)
    }

    /// The audit, then its theorem on frames of EthLib.
    fn refine(&self, supplied: Option<Vec<u8>>, target: ethlib::Target) -> Result<()> {
        // What needs no proof is refused before one, which takes longer.
        let built = Path::new("../out/Witness.hex").exists().then(|| audit::input("../out/Witness.hex")).transpose()?;
        built.as_ref().map_or(Ok(()), |bytes| self.sized(bytes))?;
        let sources = ethlib::Sources::find()?;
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
        let creation = self.creation(&bytes)?;
        let (code, tail) = self.parts(&bytes)?;
        let files = [self.module("Witness"), self.module("Creation")];
        let claim = audit::Claim { code, embedded: &tail, immutables: self.immutables, creation: creation.as_ref(), files: &files, export: false };
        ethlib::audit(&sources, target, &self.name, &self.entry, &claim, &report)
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

    /// Check the proof of the bytes under `out/`, building them if there are
    /// none. Returns the probe's report and the bytes that it speaks of: the
    /// runtime and, with a constructor, the creation code before arguments.
    fn prove(&self, supplied: Option<Vec<u8>>, fresh: bool, export: bool) -> Result<(String, Vec<u8>, Option<Vec<u8>>)> {
        let created = self.constructor.is_some() && !Path::new("../out/Creation.hex").exists();
        if created || !Path::new("../out/Witness.hex").exists() {
            audit::tx_main(&self.entry, self.raw_entry)?;
            self.build(self.asked(&Default::default()))?;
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
        let claim = audit::Claim { code, embedded: &tail, immutables: self.immutables, creation: creation.as_ref(), files: &files, export };
        let report = audit::tx(&self.entry, self.raw_entry, claim, fresh)?;
        let init = creation.map(|c| [&c.prologue[..], &bytes].concat());
        Ok((report, bytes, init))
    }

    /// Whether a chain deploys the runtime with its immutable words.
    fn sized(&self, runtime: &[u8]) -> Result<()> {
        if self.allow_oversize { Ok(()) } else { deployable(runtime.len() + 32 * self.immutables) }
    }

    /// Check the proof, then write the ABI, the interface and the deployment
    /// library for the bytes that were just checked, never for what a file
    /// holds afterwards.
    fn export(&self) -> Result<()> {
        let without = if self.raw_entry {
            Some("a raw_entry has no ABI")
        } else if self.immutables > 0 && self.constructor.is_none() {
            Some("no constructor in Tarn.toml writes the immutable words")
        } else {
            None
        };
        let (report, runtime, init) = self.prove(None, false, without.is_none())?;
        println!("Verified {}", self.name);
        if let Some(why) = without {
            println!("No Solidity export: {why}");
            return Ok(());
        }
        let (abi, arguments) = interface::abi(&report, init.is_some())?;
        let words = match &arguments { interface::Arguments::Typed(args) => args.len(), interface::Arguments::Raw => 0 };
        let long = |init: &[u8]| init.len() + 32 * words > 2 * CODE_LIMIT;
        let init = if deployable(runtime.len() + 32 * self.immutables).is_err() {
            None
        } else {
            Some(init.map_or_else(|| deploy::creation(&runtime, &[]), Ok)?)
        };
        if init.as_deref().is_some_and(long) && !self.allow_oversize {
            return Err(format!("the creation code exceeds the EIP-3860 limit of {} B", 2 * CODE_LIMIT).into());
        }
        let init = init.filter(|init| !long(init));
        let files = foundry::tx_emit(&self.name, Path::new("../out"), &abi, init.as_deref(), &arguments)?;
        println!("Exported out/{}", files.join(", out/"));
        if init.is_none() {
            println!("{}", foundry::OVERSIZE);
        }
        Ok(())
    }

    fn remove_export(&self) -> Result<()> {
        foundry::tx_remove(&self.name, Path::new("../out"))
    }

    /// The generated module `name` as a Lean name.
    fn module(&self, name: &str) -> String {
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

    fn build(&self, asked: Asked) -> Result<()> {
        fs::create_dir_all("../out")?;
        // An export of the bytes that this build replaces.
        self.remove_export()?;
        progress::lake_build(&["+Main", "+Tarn.Tx.Generate", "+Tarn.Tx.Segments"])?;
        let script = include_str!("TxExport.lean")
            .replace("@ENTRY@", &self.entry)
            .replace("@NAMESPACE@", &self.inside("Witness", "Verified"));
        write_changed(".lake/TxExport.lean", &script)?;
        // Lean runs the optimizer between the graph and the certificate.
        let trace = run_command(
            Command::new("lake")
                .args(["env", "lean", "--run", ".lake/TxExport.lean"])
                .arg(own_exe()?)
                .args(["lean", "../out/Witness.graph", "../out", "Witness"])
                .args(["--verify-ir", "--runs", &asked.runs.to_string()])
                .args(["--byte-gas", &self.fork.byte_gas().to_string()])
                .args(if asked.goal == Goal::Size { &["--small", "1"][..] } else { &[] }),
        )?;
        write_new("../out/Witness.trace", &trace)?;
        let trace = String::from_utf8(trace)?;
        let (trace, counts) = trace.trim_end().rsplit_once("\nblocks ").ok_or("the export gave no number of blocks")?;
        let (blocks, linear) = counts.split_once(' ').ok_or("the export gave no number of methods")?;
        println!("{trace}");
        let tail = fs::read_to_string("../out/Embedded.hex")?;
        let size = audit::input("../out/Witness.hex")?.len() + tail.trim().len() / 2;
        if let (false, Err(e)) = (self.allow_oversize, deployable(size + 32 * self.immutables)) {
            // No later step may take it for the last build.
            fs::remove_file("../out/Witness.hex")?;
            return Err(e);
        }
        self.install("Witness", "../out/Witness.lean")?;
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
            self.create(name)?;
        }
        // Last, below the traces, since it asks for an edit.
        let statements = fs::read_to_string("Statements.lean").unwrap_or_default();
        if let Some(said) = block_names(&statements, &self.entry, blocks.parse()?) {
            println!("{said}");
        }
        if let Some(said) = order_hint(linear.parse()?) {
            println!("{said}");
        }
        Ok(())
    }

    /// Lay out the prologue for the runtime just built. It runs once and no
    /// byte of it is deposited, so size decides. Creation.hex is what a
    /// creation transaction carries before the ABI words of the arguments.
    fn create(&self, name: &str) -> Result<()> {
        let runtime = audit::input("../out/Witness.hex")?;
        let script = include_str!("TxCreate.lean")
            .replace("@CREATE@", name)
            .replace("@NAMESPACE@", &self.inside("Creation", "Created"));
        write_changed(".lake/TxCreate.lean", &script)?;
        let trace = run_command(
            Command::new("lake")
                .args(["env", "lean", "--run", ".lake/TxCreate.lean", &runtime.len().to_string()])
                .arg(own_exe()?)
                .args(["lean", "../out/Prologue.graph", "../out", "Prologue"])
                .args(["--verify-ir", "--runs", "1", "--image", &runtime.len().to_string()]),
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
    fn a_byte_costs_what_it_does_under_glamsterdam_unless_the_manifest_names_osaka() {
        let price = |line: &str| {
            let manifest = format!("kind = \"tx\"\nname = \"a\"\nentry = \"main\"\n{line}");
            toml::from_str::<TxProject>(&manifest).map(|p| p.fork.byte_gas()).ok()
        };
        assert_eq!(price(""), Some(1530));
        assert_eq!(price("fork = \"glamsterdam\""), Some(1530));
        assert_eq!(price("fork = \"osaka\""), Some(200));
        assert_eq!(price("fork = \"prague\""), None);
    }

    #[test]
    fn a_build_is_for_gas_unless_the_manifest_or_a_flag_says_size() {
        let asked = |line: &str, flags: &[&str]| {
            let manifest = format!("kind = \"tx\"\nname = \"a\"\nentry = \"main\"\n{line}");
            let flags: Vec<_> = flags.iter().map(|flag| flag.to_string()).collect();
            let asked = toml::from_str::<TxProject>(&manifest).ok()?.asked(&cli::Options::parse("build", &flags).ok()?);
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

            renew(tmp.path(), key).unwrap();

            let kept = ["Main.olean", "Main.trace", "Witness.olean"].map(|file| built.join(file).exists());
            assert_eq!(kept, [!again, !again, true], "{key:?}");
        }
    }

    #[test]
    fn a_build_needs_what_main_and_statements_import_and_no_spec() {
        let files = [
            ("./Main.lean", "/- What is proved is in Spec.lean, -/\nimport Lib.Bank--x\n"),
            ("./Statements.lean", "import Main\nimport Safe.Witness\npublic import\n  «Late»\n"),
            ("./Spec.lean", "import Statements\nimport SpecLemmas\n"),
            ("./SpecLemmas.lean", ""),
            ("./Lib/Bank.lean", "import Lib.Deep\n"),
            ("./Lib/Deep.lean", ""),
            ("./Late.lean", ""),
            ("./Odd-name.lean", ""),
            ("./Safe/Witness.lean", ""),
        ];
        let of = |files: &[(&str, &str)]| -> Vec<String> {
            let sources: Vec<_> = files.iter().map(|(path, text)| (PathBuf::from(path), text.to_string())).collect();
            needed(&sources).iter().map(|path| path.display().to_string()).collect()
        };
        let mut imported = files;
        imported[5].1 = "import Spec\n";

        assert_eq!(of(&files), ["./Main.lean", "./Statements.lean", "./Lib/Bank.lean", "./Lib/Deep.lean", "./Late.lean", "./Odd-name.lean", "./Safe/Witness.lean"]);
        assert_eq!(of(&imported).len(), files.len());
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

    const FILES: [&str; 7] = [
        "Tarn.toml", "formal/lakefile.toml", "formal/lean-toolchain", "formal/Main.lean", "formal/Statements.lean",
        "foundry.toml", "test/Contract.t.sol",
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
            let project: TxProject = toml::from_str(&read("Tarn.toml")).unwrap();
            assert_eq!((project.kind.as_str(), project.name.as_str()), ("tx", "mycounter"));
            assert_eq!((project.entry.as_str(), project.constructor.as_deref()), ("dispatch", Some("create")));
            assert_eq!(read("formal/lean-toolchain"), include_str!("../../formal/lean-toolchain"));

            let lakefile = read("formal/lakefile.toml");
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
        let (dir, formal) = (tmp.path().join("mycounter"), tmp.path().join("mycounter/formal"));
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
        for line in ["formal/.lake/", "formal/Witness.lean", "formal/Witness.hex", "formal/Creation.lean", "out/", "forge-out/", "forge-cache/"] {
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
    fn a_build_speaks_of_halves_only_for_a_long_table() {
        // 0 is a table that is hybrid already or has a fallback.
        for methods in [0, 1, 15] {
            assert_eq!(order_hint(methods), None);
        }
        let said = order_hint(32).unwrap();
        assert!(said.contains("its 32 methods") && said.contains("`hybrid 4`"), "{said}");
    }

    #[test]
    fn a_package_is_not_named_as_the_library() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().join("tarn");
        init(&dir, &InitLibrary::git(None, None)).unwrap();
        let lakefile = fs::read_to_string(dir.join("formal/lakefile.toml")).unwrap();
        assert!(lakefile.starts_with("name = \"contract\""), "{lakefile}");
    }
}
