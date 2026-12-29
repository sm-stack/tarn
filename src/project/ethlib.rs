//! `tarn audit --ethlib`: carry the bytecode theorem of a stateful project to
//! frames of EthLib, in a Lake package written to `out/ethlib`. `--fork`
//! picks Osaka or Glamsterdam, whose package is `out/ethlib-glamsterdam`. An
//! audit without the flag needs no EthLib. `tarn ethlib fetch` gets the pinned
//! sources, and nothing else here uses the network. `--invariant` also carries
//! an invariant of the source (`invariant.rs`).
//!
//! Not trusted: the generated module is checked by Lean and replayed. The
//! scan of the bytes only picks which test the kernel then decides.
use super::*;
use super::tx::Fork;
use sha2::{Digest, Sha256};
use std::fmt::Write;

mod invariant;
mod labels;
pub(super) use invariant::Invariant;
use labels::{Labels, MOST};

/// The commit whose sources the bridge is proved against, where they are and
/// the script that fetches them.
const PIN: &str = include_str!("../../bridges/ethlib/ethlib.pin");
const UPSTREAM: &str = "https://github.com/ethereum/EthLib";
const FETCH: &str = include_str!("../../bridges/ethlib/fetch.sh");

/// Modules of the bridge, and those written here.
const RESERVED: [&str; 7] = ["Bridge", "EthLib", "SolidityABI", "AxiomsCheck", "AxiomsCheckGlamsterdam", "EthlibAudit", invariant::MODULE];

/// The address that Glamsterdam logs a transfer of ether under.
const SYSTEM_ADDRESS: &str = "0xfffffffffffffffffffffffffffffffffffffffe";

/// The premise `apart` as the instance that `Started.settles` takes.
const APART: &str = "
  have : _root_.Osaka.Tx.Apart _root_.EthLib.Base.Fork.glamsterdam msg.currentTarget := ⟨fun _ => apart⟩";

const AXIOMS: &str = "[propext, Classical.choice, Quot.sound]";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Mode {
    /// What the bridge asks of closed calls and copies comes from the code.
    Scanned,
    /// It stays a premise of the theorems.
    Assumed,
}

/// What `--ethlib` and `--fork` ask for. The fork of `Tarn.toml` is another
/// matter: it says what a deployed byte costs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Target {
    mode: Mode,
    fork: Fork,
}

impl Target {
    /// Take the two flags out of the arguments of `audit`.
    pub(super) fn take(args: &[String]) -> Result<(Option<Self>, Vec<String>)> {
        let (mut mode, mut fork, mut rest) = (None, None, vec![]);
        let mut args = args.iter();
        while let Some(arg) = args.next() {
            if arg.starts_with("--ethlib") {
                let found = match arg.as_str() {
                    "--ethlib" => Mode::Scanned,
                    "--ethlib=assume" => Mode::Assumed,
                    _ => return Err("audit expects --ethlib or --ethlib=assume, and the fork as --fork osaka or --fork glamsterdam".into()),
                };
                if mode.replace(found).is_some() {
                    return Err("duplicate --ethlib".into());
                }
            } else if arg == "--fork" || arg.starts_with("--fork=") {
                let name = arg.strip_prefix("--fork=").or_else(|| args.next().map(String::as_str));
                let found = match name {
                    Some("osaka" | "fusaka") => Fork::Osaka,
                    Some("glamsterdam") => Fork::Glamsterdam,
                    _ => return Err("--fork expects osaka (or fusaka) or glamsterdam".into()),
                };
                if fork.replace(found).is_some() {
                    return Err("duplicate --fork".into());
                }
            } else {
                rest.push(arg.clone());
            }
        }
        match (mode, fork) {
            (None, Some(_)) => Err("--fork is for audit --ethlib".into()),
            (mode, fork) => Ok((mode.map(|mode| Self { mode, fork: fork.unwrap_or(Fork::Osaka) }), rest)),
        }
    }

    /// One line for a project that is priced for the other fork.
    pub(super) fn note(self, project: Fork) -> Option<String> {
        let (title, other) = (self.fork.names().title, project.names().title);
        (self.fork != project).then(|| format!(
            "note: --ethlib audits at {title}, and the project is built for {other} (fork in Tarn.toml, which only prices a deployed byte). To audit at {other}, add --fork {}",
            other.to_lowercase()))
    }
}

/// How the bridge names what differs between its forks.
struct Names {
    /// Where `Msg` and `Frame` are.
    space: &'static str,
    /// The fork after a test of the scan, whose default is Osaka.
    argument: &'static str,
    refines: &'static str,
    succeeds: &'static str,
    /// The directory of the package under `out/`.
    dir: &'static str,
    title: &'static str,
}

impl Fork {
    fn names(self) -> Names {
        match self {
            Fork::Osaka => Names {
                space: "_root_.Osaka",
                argument: "",
                refines: "_root_.Osaka.Tx.runs_refines_ethlib_fusaka",
                succeeds: "_root_.Osaka.Tx.no_oog_forgery_under_arbitrary_gas",
                dir: "ethlib",
                title: "Osaka",
            },
            Fork::Glamsterdam => Names {
                space: "_root_.Osaka.Glamsterdam",
                argument: " _root_.EthLib.Base.Fork.glamsterdam",
                refines: "_root_.Osaka.Tx.runs_refines_ethlib_glamsterdam",
                succeeds: "_root_.Osaka.Tx.no_oog_forgery_under_arbitrary_gas_glamsterdam",
                dir: "ethlib-glamsterdam",
                title: "Glamsterdam",
            },
        }
    }
}

/// What a run of the code can reach, read as `Bridge/Scan.lean` reads it.
#[derive(Debug, Default, PartialEq)]
struct Reach {
    /// Each STATICCALL whose gas is 2^256 - 1, or is not pushed right before.
    closed: Vec<(usize, bool)>,
    copies: Vec<usize>,
    /// Each CREATE and CREATE2.
    makes: Vec<usize>,
    /// Each jump to no known place inside.
    loose: Vec<usize>,
    /// Each byte that Glamsterdam makes DUPN, SWAPN or EXCHANGE (EIP-8024).
    deep: Vec<usize>,
    /// The last instruction falls through, or its data is cut.
    falls: bool,
}

impl Reach {
    fn of(code: &[u8]) -> Self {
        let mut found = Self::default();
        let (mut at, mut dead) = (0, false);
        let mut top: Option<&[u8]> = None;
        while let Some(&op) = code.get(at) {
            dead &= op != 0x5b;
            let len = if (0x5f..=0x7f).contains(&op) { usize::from(op - 0x5f) } else { 0 };
            let next = at + 1 + len;
            if !dead {
                match op {
                    0xfa if top.is_none_or(|word| word.len() == 32 && word.iter().all(|&b| b == 0xff)) => {
                        found.closed.push((at, top.is_some()));
                    }
                    0x3c => found.copies.push(at),
                    0xf0 | 0xf5 => found.makes.push(at),
                    0xe6..=0xe8 => found.deep.push(at),
                    0x56 | 0x57 if !top.is_some_and(|word| below(word, code.len())) => found.loose.push(at),
                    _ => {}
                }
                dead = matches!(op, 0 | 0x56 | 0xf3 | 0xfd | 0xfe | 0xff);
            }
            top = (0x5f..=0x7f).contains(&op).then(|| &code[(at + 1).min(code.len())..next.min(code.len())]);
            found.falls = !dead || next > code.len();
            at = next;
        }
        found.falls |= code.is_empty();
        found
    }
}

fn below(word: &[u8], n: usize) -> bool {
    let start = word.iter().position(|&b| b != 0).unwrap_or(word.len());
    let word = &word[start..];
    word.len() <= 4 && word.iter().fold(0, |n, &b| n << 8 | usize::from(b)) < n
}

/// The test of `Bridge/Scan.lean` that the kernel is to decide.
#[derive(Debug, PartialEq)]
pub(super) struct Test {
    name: &'static str,
    copies: Vec<usize>,
    makes: Vec<usize>,
    /// The table of `flowCode`. The other tests have none.
    labels: Option<Labels>,
}

impl Test {
    /// `tail` says that bytes follow `code` in the account, and `shared` that
    /// the code was built for size and returns from what it shares.
    fn choose(fork: Fork, code: &[u8], tail: bool, immutables: usize, shared: bool) -> Result<Self> {
        let Reach { closed, copies, makes, loose, deep, falls } = Reach::of(code);
        if fork == Fork::Glamsterdam && !deep.is_empty() {
            return Err(format!(
                "the code can reach DUPN, SWAPN or EXCHANGE of EIP-8024 at {}. Glamsterdam runs them, the model has no rule for them and Tarn emits none",
                places(&deep)).into());
        }
        let words = |copies: &[usize]| match copies {
            [_, ..] if immutables > 0 => Err(format!(
                "the code copies another account's code at {} and has immutable words. The scan asks for a chain function without code, and the theorem for one with the account's own. Run 'tarn audit --ethlib=assume'",
                places(copies))),
            _ => Ok(()),
        };
        if closed.is_empty() {
            words(&copies)?;
            if loose.is_empty() && !falls {
                return Ok(Self { name: "tightCode", copies, makes, labels: None });
            }
            if !tail {
                return Ok(Self { name: "plainCode", copies, makes, labels: None });
            }
        }
        // A closed call of ecrecover, or a jump that returns.
        let (at, stops) = match Labels::of(code) {
            Ok(labels) => {
                words(&labels.copies)?;
                return Ok(Self { name: "flowCode", copies: labels.copies.clone(), makes: labels.makes.clone(), labels: Some(labels) });
            }
            Err(stop) => stop,
        };
        if !closed.is_empty() {
            let places = closed.iter().map(|&(pc, known)| format!("pc {pc} ({})",
                if known { "gas 2^256 - 1" } else { "its gas is not pushed right before it" }));
            return Err(format!(
                "the code can reach a closed STATICCALL, or one that the scan cannot tell from it, at {}. The label pass takes such a call of ecrecover alone, where a failure of it ends in a revert without data. It stops at pc {at}: {stops}. What another closed call answers is an assumption about the chain. If the source makes the call with Tx.static or Query.static, pass W - 2 as the gas: that forwards all of it too, and the answer is then EthLib's. Otherwise run 'tarn audit --ethlib=assume' to keep the assumption as a premise",
                places.collect::<Vec<_>>().join(", ")).into());
        }
        if shared && !loose.is_empty() {
            return Err(format!(
                "out/Witness.hex has shared parts, as a build with opt = \"size\" makes them, and one for gas with max_regress or over the EIP-170 limit. They return by the jumps at {}, which the scan could not follow to their ends (pc {at}: {stops}), and bytes follow the code in the account ({}). 'tarn build' and 'tarn audit' without --ethlib hold for this build too. For EthLib build without shared parts: 'tarn build --opt gas' with no max_regress in Tarn.toml, if the code is within the limit. Then audit again. 'tarn audit --ethlib=assume' keeps the premise instead",
                few(&loose), if immutables > 0 { "immutable words" } else { "an embedded contract" }).into());
        }
        let why = if loose.is_empty() { "its last instruction falls through".into() }
            else { format!("the scan knows no place inside for the jump at {}", few(&loose)) };
        Err(format!(
            "bytes follow the checked code in the account, and the scan cannot rule out that a run reaches them: {why}. The label pass stops at pc {at}: {stops}. Run 'tarn audit --ethlib=assume'").into())
    }

    /// Whether the code calls ecrecover through a closed call. Only then do the
    /// theorems have premises about such calls.
    fn calls(&self) -> bool {
        self.labels.as_ref().is_some_and(|labels| !labels.closed.is_empty())
    }

    /// Whether the kernel is to decide that no run makes a contract, which
    /// proves the premise `small` of Glamsterdam. Osaka has no such premise.
    fn small(&self, fork: Fork) -> bool {
        fork == Fork::Glamsterdam && self.makes.is_empty()
    }
}

/// What a build writes beside code with shared parts, and one without them
/// removes.
pub(super) const SITES: &str = "../out/Witness.sites";

/// The test for a code, or why there is none. With `Assumed` none is needed.
pub(super) fn scan(target: Target, code: &[u8], embedded: &[u8], immutables: usize) -> Result<Option<Test>> {
    let tail = !embedded.is_empty() || immutables > 0;
    match target.mode {
        Mode::Scanned => Test::choose(target.fork, code, tail, immutables, Path::new(SITES).exists()).map(Some),
        Mode::Assumed => Ok(None),
    }
}

/// The first of many places, and how many there are.
fn few(pcs: &[usize]) -> String {
    match pcs.get(..8) {
        Some(first) if pcs.len() > 8 => format!("{}, ... ({} total)", places(first), pcs.len()),
        _ => places(pcs),
    }
}

fn places(pcs: &[usize]) -> String {
    let list: Vec<_> = pcs.iter().map(usize::to_string).collect();
    format!("pc {}", list.join(", "))
}

/// What `TxProbe.claim` says of the type of `Verified.bytecode`.
#[derive(Deserialize)]
struct Statement {
    /// The definition whose bytes follow `Verified.code`.
    image: Option<String>,
    immutables: usize,
}

/// The library that the project uses, with the bridge and its sources.
pub(super) struct Sources {
    library: PathBuf,
    package: String,
}

/// A child that must not reach the network, even through a partial clone.
fn offline(mut cmd: Command) -> Command {
    cmd.env("GIT_ALLOW_PROTOCOL", "none").env("GIT_NO_LAZY_FETCH", "1");
    cmd
}

fn git(dir: &Path, args: &[&str]) -> Result<String> {
    Ok(String::from_utf8(run_command(offline(Command::new("git")).arg("-C").arg(dir).args(args))?)?.trim().to_owned())
}

fn bridge(library: &Path) -> PathBuf {
    library.join("../bridges/ethlib")
}

impl Sources {
    /// Refuse what the package could not be built from. Called in `formal/`,
    /// before the proof, which takes longer.
    pub(super) fn find() -> Result<Self> {
        let library = tx::library(Path::new(".")).ok_or("--ethlib needs formal/lakefile.toml with a [[require]] of tarn")?;
        let library = library.canonicalize().map_err(|e| format!("cannot find the Tarn library {}: {e}. Run tarn check to fetch it", library.display()))?;
        let toolchain = |dir: &Path| fs::read_to_string(dir.join("lean-toolchain"))
            .map(|text| text.trim().to_owned())
            .map_err(|e| format!("cannot read {}: {e}", dir.join("lean-toolchain").display()));
        let (own, theirs) = (toolchain(Path::new("."))?, toolchain(&library)?);
        if own != theirs {
            return Err(format!("formal/lean-toolchain is {own}, and the bridge to EthLib is proved with {theirs}").into());
        }
        for path in lean_sources(Path::new("."))? {
            let top = path.strip_prefix(".")?.components().next().ok_or("empty source path")?;
            let name = top.as_os_str().to_string_lossy();
            let name = name.strip_suffix(".lean").unwrap_or(&name);
            if RESERVED.contains(&name) {
                return Err(format!("{}: a module of the bridge to EthLib is named {name} too. Rename yours", path.display()).into());
            }
        }
        let lakefile = fs::read_to_string("lakefile.toml")?.parse::<toml::Table>()?;
        let package = lakefile.get("name").and_then(|n| n.as_str()).ok_or("formal/lakefile.toml has no name")?;
        checked(&library)?;
        Ok(Self { library, package: package.into() })
    }
}

fn checked(library: &Path) -> Result<()> {
    let pin = PIN.trim();
    let bridge = bridge(library);
    let fetch = "Run 'tarn ethlib fetch' in the project";
    let found = fs::read_to_string(bridge.join("ethlib.pin"))
        .map_err(|_| format!("the Tarn library at {} has no bridges/ethlib beside it", library.display()))?;
    if found.trim() != pin {
        return Err(format!("the library pins EthLib {}, and this tarn was built for {pin}. Use the tarn of that checkout", found.trim()).into());
    }
    // Its definitions say what the theorems mean.
    if bridge_digest::of(&bridge.join("../.."))? != env!("TARN_BRIDGE_SHA256") {
        return Err(format!("the bridge in {} is not the one this tarn was built with", bridge.canonicalize()?.display()).into());
    }
    let upstream = bridge.join(".upstream");
    if !upstream.join(".git").exists() {
        return Err(format!("missing the EthLib sources. {fetch}, which downloads commit {pin}").into());
    }
    clone::quiet(&upstream, UPSTREAM)?;
    let head = git(&upstream, &["rev-parse", "HEAD"])?;
    if head != pin {
        return Err(format!("the EthLib sources are at {head}, not at the pinned {pin}. {fetch}").into());
    }
    if let Some(file) = clone::foreign(&upstream, pin)? {
        return Err(format!("the EthLib sources differ from commit {pin}: {file}. Remove {} and {}", upstream.canonicalize()?.display(), fetch.replacen("Run", "run", 1)).into());
    }
    if fs::read(upstream.join("lean-toolchain"))? != fs::read(library.join("lean-toolchain"))? {
        return Err(format!("EthLib and the Tarn library name different Lean toolchains. {fetch}").into());
    }
    Ok(())
}

/// The one command that downloads EthLib.
pub(super) fn fetch() -> Result<()> {
    let library = match tx::manifest()? {
        Some(_) => tx::library(Path::new("formal")).ok_or("formal/lakefile.toml has no [[require]] of tarn")?,
        None => Path::new(env!("CARGO_MANIFEST_DIR")).join("formal"),
    };
    let bridge = bridge(&library);
    let script = bridge.join("fetch.sh");
    if !script.is_file() {
        return Err(format!("missing {}. In a project, run tarn check first to fetch the Tarn library", script.display()).into());
    }
    // The library may have come with the project.
    for (file, own) in [("fetch.sh", FETCH), ("ethlib.pin", PIN)] {
        let path = bridge.join(file);
        if fs::read_to_string(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))? != own {
            return Err(format!("{} is not the one this tarn was built with. Use the tarn of that checkout", path.display()).into());
        }
    }
    let upstream = bridge.join(".upstream");
    if upstream.symlink_metadata().is_ok() {
        clone::quiet(&upstream, UPSTREAM)?;
    }
    let status = Command::new("sh").arg(script.canonicalize()?).status()?;
    if !status.success() {
        return Err(format!("{} failed ({status})", script.display()).into());
    }
    Ok(())
}

fn lakefile(sources: &Sources, project: &Path) -> String {
    let mut text = "# Generated by tarn audit --ethlib. Do not edit.
name = \"ethlibAudit\"
defaultTargets = [\"EthlibAudit\"]
# Evaluating EthLib in the kernel can take all memory. Fail at 4 GB instead.
weakLeanArgs = [\"-M4096\"]
".to_owned();
    let bridge = bridge(&sources.library);
    for (name, path) in [("tarn", &*sources.library), ("osakaBridge", &*bridge), (&*sources.package, project)] {
        let quoted = |s: &str| toml::Value::String(s.into());
        let path = path.canonicalize().unwrap_or_else(|_| path.into());
        write!(text, "\n[[require]]\nname = {}\npath = {}\n", quoted(name), quoted(&path.to_string_lossy())).unwrap();
    }
    text + &format!("\n[[lean_lib]]\nname = \"EthlibAudit\"\n\n[[lean_lib]]\nname = \"{}\"\n", invariant::MODULE)
}

/// Whether the generated module may write a name of the project. Lean takes
/// any text between «», so such a name could close a premise and add another.
/// A hyphen is no letter of a name in Lean, and two begin a comment.
fn writable(name: &str) -> bool {
    name.split('.').all(|part| {
        valid_name(part) && !part.contains('-') && !part.starts_with(|c: char| c.is_ascii_digit())
    })
}

/// The module that carries `Verified.bytecode` to EthLib. Its names are
/// absolute, so nothing that the project opens or declares can stand in.
fn module(fork: Fork, entry: &str, statement: &Statement, test: Option<&Test>) -> Result<String> {
    let Names { space, argument, refines, succeeds, title, .. } = fork.names();
    for (what, name) in [("entry", Some(entry)), ("embedded initcode", statement.image.as_deref())] {
        if let Some(name) = name.filter(|name| !writable(name)) {
            return Err(format!("the {what} is named {name:?}. For --ethlib each part of its name has to be ASCII letters, digits and _, and it cannot be private").into());
        }
    }
    let mut runtime = "_root_.Verified.code".to_owned();
    if let Some(image) = &statement.image {
        write!(runtime, " ++ _root_.{image}").unwrap();
    }
    let front = runtime.contains("++") || statement.immutables > 0;
    let mut binders = "{cd : _root_.Tarn.Tx.TxCall} {s : _root_.Tarn.Tx.Own}".to_owned();
    let mut proof = "(_root_.Verified.bytecode cd s)".to_owned();
    if statement.immutables > 0 {
        // The binders of Verified.bytecode, as the probe checked them.
        binders = format!("{{data : _root_.List _root_.Nat}} (size : data.length = 32*{})\n    {binders}\n    (own : cd.chain.codeAt (cd.self % 2^160) = {runtime} ++ data)", statement.immutables);
        proof = "(_root_.Verified.bytecode data size cd s own)".into();
        runtime += " ++ data";
    }
    let runtime = if front { format!("({runtime})") } else { runtime };
    let root = "(_root_.Osaka.start msg t u g)";
    let small = test.is_some_and(|test| test.small(fork));
    let labels = test.and_then(|test| test.labels.as_ref());
    let calls = test.is_some_and(Test::calls);
    let native = format!("\n    (native : _root_.Osaka.Tx.Native {root} z)");
    // What Glamsterdam adds: the premises, and where the proofs take them.
    let (mut premises, mut ran, mut began) = (String::new(), String::new(), String::new());
    if fork == Fork::Glamsterdam {
        premises += "\n    (apart : msg.currentTarget ≠ _root_.EthLib.Execution.Evm.SYSTEM_ADDRESS)";
        if small {
            let given = if calls { " (fun _ => native)" } else { "" };
            premises += if calls { &native } else { "" };
            write!(ran, " apart (_root_.Osaka.Tx.Execution.small whole ex{given})").unwrap();
            write!(began, " apart (_root_.Osaka.Tx.Started.small whole h{given})").unwrap();
        } else {
            write!(premises, "\n    (small : _root_.Osaka.Tx.SmallInit {root} z)").unwrap();
            ran += " apart small";
            began += " apart small";
        }
    }
    // What stands behind the code that a test reads, and how both join.
    let behind = match (&statement.image, statement.immutables > 0) {
        (None, false) => ("[]".to_owned(), "(_root_.List.append_nil _).symm"),
        (None, true) => ("data".into(), "rfl"),
        (Some(image), false) => (format!("_root_.{image}"), "rfl"),
        (Some(image), true) => (format!("_root_.{image} ++ data"), "(_root_.List.append_assoc ..)"),
    };
    let agree = format!("_root_.Osaka.Tx.Agree {root} z (_root_.{entry} cd s)");
    let mut text = format!("/- Generated by tarn audit --ethlib. Do not edit.
   `Verified.bytecode` of this project for frames of EthLib at {title}.
   What each premise means: bridges/ethlib/README.md of the Tarn library. -/
import Statements
import Bridge.Scan

namespace EthlibAudit

variable {{msg : {space}.Msg}} {{t : _root_.EthLib.Execution.State.TransactionState}}
  {{u : _root_.EthLib.Execution.Evm.Substate}} {{g : _root_.Nat}} {{z : {space}.Frame}}
");
    if let Some(test) = test {
        let copies = !test.copies.is_empty();
        let mut says = vec![if calls { "a closed STATICCALL of another address than 1" } else { "a closed STATICCALL" }];
        says.extend((!copies).then_some("an EXTCODECOPY"));
        says.extend(small.then_some("a CREATE or CREATE2"));
        let without = if small { " (makes := false)" } else { "" };
        // `flowCode` takes closed calls unless told not to, `Scanned` does not.
        let closed = if labels.is_some() && !calls { " (calls := false)" } else { "" };
        let able = if calls { " (calls := true)" } else { "" };
        let scan = match test.name {
            "plainCode" => ".inl scanned".to_owned(),
            "tightCode" => format!(".inr (.inl ⟨_,{},{},scanned⟩)", behind.0, behind.1),
            _ => format!(".inr (.inr ⟨labels,_,{},{},scanned⟩)", behind.0, behind.1),
        };
        let mut more = if copies { " It copies code of accounts." } else { "" }.to_owned();
        if calls {
            more += "\n    Where such a call of address 1 answers zero, the code reverts without data.";
        }
        let (table, fork) = match labels {
            None => (String::new(), argument),
            Some(labels) => (format!("
/-- What a run that gets to a JUMPDEST is known to have on its stack. The pass
    checks it, so how it was found does not matter. -/
def labels : _root_.Osaka.Tx.Labels :=
{}
", labels.term()), ""),
        };
        let table_name = if labels.is_some() { "labels " } else { "" };
        let data = if statement.immutables > 0 { " {data : _root_.List _root_.Nat}" } else { "" };
        write!(text, "{table}
/-- No run of the code reaches {}.{more} -/
theorem scanned : _root_.Osaka.Tx.{} {table_name}{copies} _root_.Verified.code{fork}{without}{closed} = true := by decide +kernel

/-- The same of all the bytes of the account. -/
theorem whole{data} : _root_.Osaka.Tx.Scanned {copies} {runtime}{argument}{without}{able} :=
  {scan}
", says.join(" or "), test.name).unwrap();
    }
    write!(text, "
/-- A frame with enough gas ends as the source does, reverts included. -/
theorem refines {binders}
    (ex : _root_.Osaka.Tx.Execution cd s {runtime} msg t u g z true){premises}
    (paid : _root_.Osaka.Tx.Funded {root} z) :
    {agree} :=
  {refines} ex {proof}{ran} paid

/-- With any gas, a frame that succeeds does what the source does. -/
theorem succeeds {binders}
    (ex : _root_.Osaka.Tx.Execution cd s {runtime} msg t u g z false){premises}
    (guarded : _root_.Osaka.Discipline {root} z) (success : z.error = _root_.Option.none) :
    {agree} :=
  {succeeds} ex {proof}{ran} guarded success
").unwrap();
    let mut names = vec!["refines", "succeeds"];
    if let Some(test) = test {
        let copies = !test.copies.is_empty();
        let blank = if copies { "\n    (blank : ∀ a, cd.chain.codeAt a = [])" } else { "" };
        let given = if copies { "(fun _ => blank)" } else { "(fun no => nomatch no)" };
        let ok = if small { "whole.any" } else { "whole" };
        let (asks, gives, served, funded, takes) = if calls {
            (format!("{}\n    (signs : _root_.Osaka.Tx.Signs cd.chain)", if premises.contains(&native) { "" } else { &native }),
                " (fun _ => native) (fun _ => signs)", " (fun _ _ => served)",
                format!("_root_.Osaka.Tx.Served {root} z → "), " (fun _ => native)")
        } else {
            (String::new(), "", "", String::new(), "")
        };
        write!(text, "
/-- So a frame that starts with this code needs neither `Matches` nor
    `Discipline`. -/
theorem started {binders}{blank}
    (h : _root_.Osaka.Tx.Started cd s {runtime} msg t u g z){premises}{asks} :
    ({funded}_root_.Osaka.Tx.Funded {root} z → {agree}) ∧
    (z.error = _root_.Option.none → {agree}) :=
  ⟨fun {}paid => {refines} (h.execution {ok} {given}{gives}{served}) {proof}{began} paid,
    fun good => {succeeds} (h.execution {ok} {given}{gives})
      {proof}{began} (h.guarded {ok}{takes}) good⟩
", if calls { "served " } else { "" }).unwrap();
        names.push("started");
        if calls {
            let (apart, small) = match (fork, small) {
                (Fork::Osaka, _) => ("", "_root_.Osaka.Tx.SmallInit.osaka".to_owned()),
                (_, true) => (APART, "(_root_.Osaka.Tx.Started.small whole h (fun _ => native))".into()),
                (_, false) => (APART, "small".into()),
            };
            write!(text, "
/-- Without `Served` a frame with enough gas has one more end: it reverts
    without data, because a closed call did not run or failed. -/
theorem settles {binders}{blank}
    (h : _root_.Osaka.Tx.Started cd s {runtime} msg t u g z){premises}{asks}
    (paid : _root_.Osaka.Tx.Fuelled {root} z) :
    {agree} ∨
    _root_.Osaka.SameOutcome (.reverts []) z :={apart}
  h.settles (tail := {}) {} scanned {given} {proof} {small} native signs paid
", behind.0, behind.1).unwrap();
            names.push("settles");
        }
    }
    for name in names {
        write!(text, "
/-- info: 'EthlibAudit.{name}' depends on axioms: {AXIOMS} -/
#guard_msgs in #print axioms _root_.EthlibAudit.{name}
").unwrap();
    }
    Ok(text + "\nend EthlibAudit\n")
}

/// The packages of the modules that no project has. Those of the bridge are
/// built from the sources that `checked` compares, EthLib among them.
fn packages(bridge: &Path) -> Result<Vec<audit::Other>> {
    let package = bridge.canonicalize()?;
    [("Bridge", "."), ("EthLib", ".upstream"), ("SolidityABI", "../abi")].into_iter()
        .map(|(first, dir)| Ok(audit::Other { first, package: package.clone(), sources: package.join(dir).canonicalize()? }))
        .collect()
}

/// Write the package, build it and replay it. Called in `formal/` after the
/// audit of the project, whose probe wrote `report`.
pub(super) fn audit(sources: &Sources, target: Target, invariant: Option<&Invariant>, name: &str, entry: &str, claim: &audit::Claim, report: &str) -> Result<()> {
    let statement: Statement = inspect::tx_report(report, "Tx statement ")?;
    let test = scan(target, claim.code, claim.embedded, statement.immutables)?;
    let text = module(target.fork, entry, &statement, test.as_ref())?;
    let found = invariant.map(|given| given.find(Path::new("."))).transpose()?;
    let kept = found.as_ref().zip(test.as_ref())
        .map(|(found, test)| invariant::module(target.fork, entry, &statement, test, found));
    let mut others = packages(&bridge(&sources.library))?;
    if let Some(found) = &found {
        audit::spec_imports(&found.module, &sources.library, &others)?;
    }
    let dir = &Path::new("../out").join(target.fork.names().dir);
    fs::create_dir_all(dir)?;
    let write = |file: &str, text: &str| write_changed(&dir.join(file).to_string_lossy(), text);
    write("lean-toolchain", &fs::read_to_string(sources.library.join("lean-toolchain"))?)?;
    write("lakefile.toml", &lakefile(sources, Path::new(".")))?;
    // It may name other packages than this lakefile. Lake writes it again.
    if dir.join("lake-manifest.json").exists() {
        fs::remove_file(dir.join("lake-manifest.json"))?;
    }
    let configured = || lakefile::bridged(dir, &sources.library, &bridge(&sources.library));
    configured()?;
    // An object of these modules says what the source says only if it was
    // compiled from it.
    objects::clear(dir, &[])?;
    write("EthlibAudit.lean", &text)?;
    let beside = format!("{}.lean", invariant::MODULE);
    match &kept {
        Some(kept) => drop(write(&beside, kept)?),
        // An earlier audit may have named one.
        None if dir.join(&beside).exists() => fs::remove_file(dir.join(&beside))?,
        None => {}
    }
    eprintln!("Building the bridge to EthLib. The first run also compiles EthLib, which takes minutes.");
    let root = if kept.is_some() { invariant::MODULE } else { "EthlibAudit" };
    // Another package that the project requires is on the path here as well, and
    // it could have a module with a name of the bridge.
    let own = dir.canonicalize()?;
    others.extend(["EthlibAudit", invariant::MODULE].map(|first| audit::Other { first, package: own.clone(), sources: own.clone() }));
    imports::check(&[root], &sources.library, &others, dir)?;
    // Lake has written the lock file for that, and writes it again for the build.
    configured()?;
    run_command(offline(lake_command()).current_dir(dir).args(["build", root]))?;
    configured()?;
    write(".lake/Imports.lean", &tx::probing(&audit::reach(root)))?;
    let report = run_command(offline(lake_command()).current_dir(dir).args(["env", "lean", ".lake/Imports.lean"]))?;
    audit::reached(root, &String::from_utf8(report)?, &sources.library, &others, dir)?;
    eprintln!("Replaying every proof of the bridge in a fresh kernel.");
    run_command(offline(lake_command()).current_dir(dir).args(["env", "leanchecker", "--fresh", "EthlibAudit"]))?;
    if let Some(found) = &found {
        // One replay of both would hold EthLib and the Spec at once. What is
        // below the last two modules was replayed by the first two runs.
        eprintln!("Replaying every proof of {} and then the invariant for EthLib.", found.module);
        run_command(offline(lake_command()).current_dir(dir).args(["env", "leanchecker", "--fresh", &found.module]))?;
        // One module at a time: given two, leanchecker of Lean 4.36 crashes.
        for module in ["Bridge.Upheld", invariant::MODULE] {
            run_command(offline(lake_command()).current_dir(dir).args(["env", "leanchecker", module]))?;
        }
    }
    checked(&sources.library)?;
    if let Some(found) = &found {
        // What `ok` and `I` are is the project's to say and the reader's to judge.
        write(".lake/Said.lean", &invariant::shown(found))?;
        let said = run_command(offline(lake_command()).current_dir(dir).args(["env", "lean", ".lake/Said.lean"]))?;
        println!("\n{}", String::from_utf8(said)?.trim_end());
    }
    print!("{}", summary(target.fork, name, &statement, test.as_ref(), found.as_ref(), claim));
    Ok(())
}

fn summary(fork: Fork, name: &str, statement: &Statement, test: Option<&Test>, found: Option<&invariant::Found>, claim: &audit::Claim) -> String {
    let mut said = format!("\n  EthLib refinement of {name}, out/{}/EthlibAudit.lean\n", fork.names().dir);
    let mut line = |head: &str, text: &str| writeln!(said, "  {head:<12}{text}").unwrap();
    line("EthLib", &format!("commit {}, fork {}", PIN.trim(), match fork {
        Fork::Osaka => "fusaka (Osaka)",
        Fork::Glamsterdam => "glamsterdam",
    }));
    if fork == Fork::Glamsterdam {
        line("Gas", "StateGasMeter: new state costs state gas (EIP-8037), which is paid from the");
        line("", "reservoir first and from execution gas once that is empty");
    }
    line("Runtime", &format!("SHA-256 {:x}", Sha256::digest([claim.code, claim.embedded].concat())));
    match test {
        Some(test) => {
            match &test.labels {
                None => line("Scan", &format!("{} holds: no run reaches a closed STATICCALL", test.name)),
                Some(labels) => {
                    let (count, dests) = labels.size();
                    line("Scan", &format!("{} holds, with {count} labels at {dests} JUMPDESTs", test.name));
                    line("", &format!("the walk took {} words of at most {MOST}", labels.walked));
                    if labels.closed.is_empty() {
                        line("", "no run reaches a closed STATICCALL");
                    } else {
                        line("", &format!("closed STATICCALLs only of ecrecover, at {}", few(&labels.closed)));
                        line("", "where one answers 0 the frame reverts without data");
                    }
                }
            }
            if test.copies.is_empty() {
                line("", "no run reaches an EXTCODECOPY");
            } else {
                line("", &format!("EXTCODECOPY at {}, whose answer is EthLib's", places(&test.copies)));
            }
            if test.small(fork) {
                line("", "no run reaches a CREATE or CREATE2, which proves the premise small");
            }
            if fork == Fork::Glamsterdam {
                line("", "no run reaches DUPN, SWAPN or EXCHANGE (0xe6 to 0xe8, EIP-8024)");
            }
        }
        None => line("Scan", "not asked for (--ethlib=assume)"),
    }
    line("Proved", "refines: with enough gas (Funded) a frame ends as the source does");
    line("", "succeeds: with any gas, a frame that succeeds does what the source does");
    if test.is_some() {
        line("", "started: both, for a frame that starts with this code (Started)");
    }
    let calls = test.is_some_and(Test::calls);
    if calls {
        line("", "settles: where only the gas of the frame itself lasts (Fuelled), it ends as the");
        line("", "source does or reverts without data, because a closed call was not served");
    }
    for (head, text) in found.zip(test).map(|(found, test)| invariant::said(found, test, fork)).unwrap_or_default() {
        line(head, &text);
    }
    line("Assumed", "the frame starts with this runtime, and the call, the account's storage,");
    line("", "balance and logs, the block and the hash function are those of the model");
    if fork == Fork::Glamsterdam {
        line("", &format!("apart: the account is not SYSTEM_ADDRESS, {SYSTEM_ADDRESS}."));
        line("", "True of every ordinary deployment. Logs of ether transfers (EIP-7708) carry it");
        if !test.is_some_and(|test| test.small(fork)) {
            line("", "small: each CREATE and CREATE2 of the frame has at most 49152 bytes of initcode.");
            line("", "The model halts above that, and Glamsterdam only above 131072. Code without");
            line("", "CREATE and CREATE2 needs no such premise: the scan of --ethlib proves it");
        }
        line("Example", "bridges/ethlib/audit/glamsterdam/Erc20.lean states these theorems in full");
    }
    if calls {
        line("", "Native: at each closed call address 1 has no delegation, and the precompile map of");
        line("", "the transaction sends address 1 to itself");
        line("", "Served (refines, started): each closed call runs its callee, which ends with status");
        line("", "1. It fails out of gas, and beyond a depth of 1024. succeeds and settles do not ask it");
        line("", "Signs: the chain function answers ecrecover as EthLib computes it, as ethChain does");
    }
    if statement.immutables > 0 {
        line("", &format!("{} immutable words follow the code, and codeAt has both", statement.immutables));
    }
    match test {
        Some(test) if !test.copies.is_empty() => line("", "blank: the model's chain function has no code, so each copy is a question"),
        Some(_) => {}
        None => {
            line("", "Matches: closed STATICCALLs and copies answer what the chain function says");
            line("", "Discipline (succeeds): a closed STATICCALL that fails ends in a failure");
        }
    }
    line("Not covered", &format!("the transaction around the frame, how much gas is enough, and {}", match fork {
        Fork::Osaka => "Glamsterdam",
        Fork::Glamsterdam => "Osaka",
    }));
    line("", "ether that others send to the account");
    if claim.creation.is_some() {
        line("", "the constructor: these theorems are of the runtime only");
    }
    if !claim.embedded.is_empty() {
        line("", "what the code of a created child does");
    }
    line("Axioms", &format!("EthlibAudit {AXIOMS}"));
    line("", "Classical.choice comes with EthLib. Verified.bytecode stays on [propext, Quot.sound]");
    line("Replay", "every proof below EthlibAudit, in a fresh kernel");
    if let Some(found) = found {
        line("", &format!("every proof below {}, in another", found.module));
        line("", &format!("Bridge.Upheld and {}, over what those two replayed", invariant::MODULE));
    }
    said
}

#[cfg(test)]
mod tests {
    use super::*;

    fn statement(image: Option<&str>, immutables: usize) -> Statement {
        Statement { image: image.map(Into::into), immutables }
    }

    fn refusal(code: &[u8], tail: bool, immutables: usize) -> String {
        Test::choose(Fork::Osaka, code, tail, immutables, false).unwrap_err().to_string()
    }

    /// The examples that the kernel decides in Bridge/Scan.lean, but for those
    /// with a pushed 2^256 - 1 or 2^256 - 2, which follow.
    #[test]
    fn the_scan_agrees_with_the_one_that_the_kernel_runs() {
        let source = include_str!("../../bridges/ethlib/Bridge/Scan.lean");
        let mut seen = 0;
        for line in source.lines().filter(|line| !line.contains("bytesOf")) {
            let Some(rest) = line.strip_prefix("example : ") else { continue };
            let (test, rest) = rest.split_once(" [").unwrap();
            let (list, rest) = rest.split_once(']').unwrap();
            let (rest, creates) = match rest.replace(" (makes := false)", "") {
                less if less != rest => (less, false),
                same => (same, true),
            };
            let (fork, rest) = rest.split_once(" = ").unwrap();
            let code: Vec<u8> = list.split(',').map(|n| match n.strip_prefix("0x") {
                Some(hex) => u8::from_str_radix(hex, 16).unwrap(),
                None => n.parse().unwrap(),
            }).collect();

            let Reach { closed, copies, makes, loose, deep, falls } = Reach::of(&code);

            let known = deep.is_empty() || fork != " .glamsterdam";
            let plain = known && (creates || makes.is_empty()) && closed.is_empty() && (copies.is_empty() || test.ends_with("true"));
            let holds = if test.starts_with("tight") { plain && loose.is_empty() && !falls } else { plain };
            assert_eq!(holds, rest.starts_with("true"), "{line}");
            seen += 1;
        }
        assert!(seen >= 30, "{seen}");
        let call = |low: u8| [&[0x7f][..], &[0xff; 31], &[low, 0xfa]].concat();
        assert_eq!(Reach::of(&call(0xff)).closed, [(33, true)]);
        assert!(Reach::of(&call(0xfe)).closed.is_empty());
    }

    #[test]
    fn the_test_follows_from_the_code_and_what_stands_behind_it() {
        let jump = [0x60, 3, 0x56, 0x5b, 0];
        let deep = [0x60, 5, 0x60, 0, 0x01, 0x56, 0, 0x5b, 0];

        assert_eq!(Test::choose(Fork::Osaka, &jump, true, 3, false).unwrap(), Test { name: "tightCode", copies: vec![], makes: vec![], labels: None });
        assert_eq!(Test::choose(Fork::Osaka, &deep, false, 0, false).unwrap(), Test { name: "plainCode", copies: vec![], makes: vec![], labels: None });
        assert!(refusal(&deep, true, 0).contains("the scan knows no place inside for the jump at pc 5."));
        assert!(refusal(&[0x5f], true, 1).contains("falls through"));
        assert_eq!(Test::choose(Fork::Osaka, &[0x5f, 0x3c, 0], false, 0, false).unwrap(), Test { name: "tightCode", copies: vec![1], makes: vec![], labels: None });
        assert!(refusal(&[0x5f, 0x3c, 0], true, 1).contains("copies another account's code at pc 1"));
        assert!(refusal(&[0x5a, 0xfa, 0], false, 0).contains("pc 1 (its gas is not pushed right before it)"));
        for op in [0xf0, 0xf5] {
            let made = Test::choose(Fork::Glamsterdam, &[0x5f, op, 0, op], false, 0, false).unwrap();
            assert_eq!(made.makes, [1]);
            assert!(!made.small(Fork::Glamsterdam));
        }
        for op in [0xe6, 0xe7, 0xe8] {
            let choose = |fork| Test::choose(fork, &[0x5f, op, 0, 0], false, 0, false);
            assert_eq!(choose(Fork::Osaka).unwrap().name, "tightCode");
            assert!(choose(Fork::Glamsterdam).unwrap_err().to_string().contains("EIP-8024 at pc 1"));
        }
    }

    #[test]
    fn shared_code_with_bytes_behind_it_takes_the_label_pass() {
        // PUSH1 5, PUSH1 7, JUMP, JUMPDEST(5) STOP, and at 7 a body that
        // returns by what lies below its word.
        let mut code = [0x60, 5, 0x60, 7, 0x56, 0x5b, 0x00, 0x5b, 0x5f, 0x50, 0x56];
        let choose = |code: &[u8], tail, immutables| Test::choose(Fork::Glamsterdam, code, tail, immutables, true);

        let alone = choose(&code, false, 0).unwrap();
        let front = choose(&code, true, 2).unwrap();
        code[9] = 0x01;
        let words = choose(&code, true, 2).unwrap_err().to_string();
        let child = choose(&code, true, 0).unwrap_err().to_string();

        assert_eq!((alone.name, front.name), ("plainCode", "flowCode"));
        assert!(front.small(Fork::Glamsterdam) && front.labels.unwrap().closed.is_empty());
        for (said, what) in [(words, "(immutable words)"), (child, "(an embedded contract)")] {
            for part in ["opt = \"size\"", "at pc 10,", "(pc 10: a jump", what, "'tarn build' and 'tarn audit' without --ethlib hold", "tarn build --opt gas"] {
                assert!(said.contains(part), "{part}: {said}");
            }
        }
    }

    /// A closed call of address 1 with the gas `NOT 0`, and
    /// REVERT without data where it answers zero.
    const SIGNED: [u8; 17] = [0x5f, 0x5f, 0x5f, 0x5f, 0x60, 1, 0x5f, 0x19, 0xfa, 0x60, 15, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0];

    #[test]
    fn a_closed_call_needs_ecrecover_and_the_revert_behind_it() {
        let choose = |at: usize, byte| {
            let mut code = SIGNED;
            code[at] = byte;
            Test::choose(Fork::Osaka, &code, true, 1, false)
        };

        assert_eq!(choose(0, 0x5f).unwrap().labels.unwrap().closed, [8]);
        for (at, byte, says) in [(5, 2, "pc 8: a closed STATICCALL of another address"), (6, 0x5a, "pc 8: a STATICCALL whose gas"),
            (14, 0xf3, "pc 14: with the status 0"), (10, 17, "pc 11: a jump")] {
            let said = choose(at, byte).unwrap_err().to_string();
            assert!(said.contains(says) && said.contains("closed STATICCALL, or one that the scan cannot tell"), "{said}");
        }
    }

    #[test]
    fn the_module_of_closed_calls_says_what_it_asks() {
        let of = |fork, immutables| {
            let test = Test::choose(fork, &SIGNED, immutables > 0, immutables, false).unwrap();
            module(fork, "dispatch", &statement(None, immutables), Some(&test)).unwrap()
        };
        let count = |text: &str, part: &str| text.matches(part).count();

        let osaka = of(Fork::Osaka, 1);
        let glamsterdam = of(Fork::Glamsterdam, 0);

        assert!(osaka.contains("flowCode labels false _root_.Verified.code = true := by decide +kernel"));
        assert!(osaka.contains(".inr (.inr ⟨labels,_,data,rfl,scanned⟩)") && osaka.contains("(calls := true)"));
        assert!(glamsterdam.contains("flowCode labels false _root_.Verified.code (makes := false) = true"));
        // Where the scan proves `small`, it is for a run with `native`.
        assert_eq!((count(&osaka, "(native :"), count(&glamsterdam, "(native :")), (2, 4));
        for text in [&osaka, &glamsterdam] {
            assert_eq!((count(text, "(signs :"), count(text, "Served (_root_"), count(text, "Fuelled (_root_")), (2, 1, 1));
            assert_eq!((count(text, "decide"), count(text, "#print axioms"), count(text, "SameOutcome (.reverts [])")), (1, 4, 1));
        }
        assert!(!osaka.contains("apart") && count(&glamsterdam, "(apart :") == 4 && !glamsterdam.contains("(small :"));
    }

    /// Shared code with immutable words behind it needs the labels, and makes
    /// no closed call.
    #[test]
    fn the_module_of_labels_without_a_closed_call_asks_nothing_of_one() {
        let code = [0x60, 5, 0x60, 7, 0x56, 0x5b, 0x00, 0x5b, 0x5f, 0x50, 0x56];
        let claim = audit::Claim { code: &code, embedded: &[], immutables: 2, creation: None, files: &Default::default(), parts: None, bundle: None, export: false };
        for (fork, without) in [(Fork::Osaka, ""), (Fork::Glamsterdam, " (makes := false)")] {
            let test = Test::choose(fork, &code, true, 2, true).unwrap();

            let text = module(fork, "dispatch", &statement(None, 2), Some(&test)).unwrap();
            let said = summary(fork, "p", &statement(None, 2), Some(&test), None, &claim);

            assert!(text.contains(&format!("flowCode labels false _root_.Verified.code{without} (calls := false) = true := by decide +kernel")), "{text}");
            assert!(text.contains("No run of the code reaches a closed STATICCALL or an EXTCODECOPY"));
            assert_eq!(text.matches("#print axioms").count(), 3);
            for part in ["Native", "native", "Signs", "signs", "Served", "served", "Fuelled", "settles", "calls := true", "address 1"] {
                assert!(!text.contains(part) && !said.contains(part), "{part}: {text}{said}");
            }
            assert!(said.contains("no run reaches a closed STATICCALL"));
        }
    }

    #[test]
    fn a_long_list_of_places_is_cut() {
        let pcs: Vec<usize> = (1..=30).collect();

        assert_eq!(few(&pcs[..8]), "pc 1, 2, 3, 4, 5, 6, 7, 8");
        assert_eq!(few(&pcs), "pc 1, 2, 3, 4, 5, 6, 7, 8, ... (30 total)");
    }

    #[test]
    fn the_module_states_the_theorem_that_the_probe_saw() {
        let test = |copies| Test { name: "tightCode", copies, makes: vec![], labels: None };

        let plain = module(Fork::Osaka, "dispatch", &statement(None, 0), Some(&test(vec![]))).unwrap();
        let both = module(Fork::Osaka, "Pool.dispatch", &statement(Some("Pool.child"), 3), Some(&test(vec![]))).unwrap();
        let copies = module(Fork::Osaka, "dispatch", &statement(Some("Wallet.initcode"), 0), Some(&test(vec![7]))).unwrap();
        let assumed = module(Fork::Osaka, "dispatch", &statement(None, 0), None).unwrap();

        assert!(plain.contains("(ex : _root_.Osaka.Tx.Execution cd s _root_.Verified.code msg t u g z true)"));
        assert!(plain.contains("tightCode false _root_.Verified.code = true := by decide +kernel"));
        assert!(!plain.contains("blank") && !plain.contains("own :"));
        assert!(both.contains("(size : data.length = 32*3)"));
        assert!(both.contains("(own : cd.chain.codeAt (cd.self % 2^160) = _root_.Verified.code ++ _root_.Pool.child ++ data)"));
        assert!(both.contains("(_root_.Verified.bytecode data size cd s own)"));
        assert!(copies.contains("(blank : ∀ a, cd.chain.codeAt a = [])") && copies.contains("tightCode true"));
        assert!(!assumed.contains("scanned") && !assumed.contains("started"));
        for text in [&plain, &both, &copies, &assumed] {
            assert_eq!(text.matches("decide").count(), usize::from(text.contains("scanned")));
        }
    }

    /// The two forks differ in what the theorems ask, and in nothing else
    /// that a reader has to compare. The scan proves `small` where it can.
    #[test]
    fn the_module_of_glamsterdam_adds_its_two_premises() {
        let test = |makes| Test { name: "tightCode", copies: vec![], makes, labels: None };
        let of = |fork, test: Option<&Test>| module(fork, "dispatch", &statement(Some("Child.code"), 1), test).unwrap();
        let apart = "\n    (apart : msg.currentTarget ≠ _root_.EthLib.Execution.Evm.SYSTEM_ADDRESS)";
        let small = "\n    (small : _root_.Osaka.Tx.SmallInit (_root_.Osaka.start msg t u g) z)";
        let asks = |text: &str| (text.matches(apart).count(), text.matches(small).count());

        let osaka = of(Fork::Osaka, Some(&test(vec![7])));
        let makes = of(Fork::Glamsterdam, Some(&test(vec![7])));
        let plain = of(Fork::Glamsterdam, Some(&test(vec![])));
        let assumed = of(Fork::Glamsterdam, None);

        assert_eq!((asks(&makes), asks(&plain), asks(&assumed)), ((3, 3), (3, 0), (2, 2)));
        assert_eq!(osaka, of(Fork::Osaka, Some(&test(vec![]))));
        assert!(!osaka.contains("apart") && !osaka.contains("small") && !osaka.contains("makes") && !osaka.contains("lamsterdam"));
        assert!(!makes.contains("fusaka") && !makes.contains("under_arbitrary_gas ex"));
        assert!(makes.contains("tightCode false _root_.Verified.code _root_.EthLib.Base.Fork.glamsterdam = true"));
        assert!(plain.contains("tightCode false _root_.Verified.code _root_.EthLib.Base.Fork.glamsterdam (makes := false) = true"));
        assert!(plain.contains("reaches a closed STATICCALL or an EXTCODECOPY or a CREATE or CREATE2."));
        let same = |text: &str| text.replace(apart, "").replace(small, "").replace(" apart small", "")
            .replace(" _root_.EthLib.Base.Fork.glamsterdam", "").replace("Osaka.Glamsterdam.", "Osaka.")
            .replace("ethlib_glamsterdam", "ethlib_fusaka").replace("gas_glamsterdam", "gas")
            .replace("at Glamsterdam.", "at Osaka.");
        assert_eq!(same(&makes), osaka);
        let proved = plain.replace(" apart (_root_.Osaka.Tx.Execution.small whole ex)", "")
            .replace(" apart (_root_.Osaka.Tx.Started.small whole h)", "")
            .replace(" (makes := false)", "").replace(" or a CREATE or CREATE2", "").replace("whole.any", "whole");
        assert_eq!(same(&proved), osaka);
    }

    #[test]
    fn the_summary_says_where_each_premise_comes_from() {
        let claim = audit::Claim { code: &[0], embedded: &[], immutables: 0, creation: None, files: &Default::default(), parts: None, bundle: None, export: false };
        let test = |makes| Test { name: "tightCode", copies: vec![], makes, labels: None };
        let of = |fork, test: Option<&Test>| summary(fork, "p", &statement(None, 0), test, None, &claim);
        let assumes = |text: &str| text.contains("small: each CREATE and CREATE2");
        let proves = |text: &str| text.contains("which proves the premise small");

        let plain = of(Fork::Glamsterdam, Some(&test(vec![])));
        let makes = of(Fork::Glamsterdam, Some(&test(vec![7])));
        let assumed = of(Fork::Glamsterdam, None);
        let osaka = of(Fork::Osaka, Some(&test(vec![])));

        assert!(proves(&plain) && !assumes(&plain));
        assert!(!proves(&makes) && assumes(&makes) && !proves(&assumed) && assumes(&assumed));
        for text in [&plain, &makes, &assumed] {
            assert!(text.contains(SYSTEM_ADDRESS) && text.contains("audit/glamsterdam/Erc20.lean"));
        }
        assert!(!proves(&osaka) && !assumes(&osaka) && !osaka.contains("SYSTEM_ADDRESS"));
    }

    #[test]
    fn one_line_tells_the_two_forks_apart() {
        let note = |project, fork| Target { mode: Mode::Scanned, fork }.note(project);

        let osaka = note(Fork::Glamsterdam, Fork::Osaka).unwrap();
        let glamsterdam = note(Fork::Osaka, Fork::Glamsterdam).unwrap();

        assert!(osaka.contains("audits at Osaka") && osaka.ends_with("add --fork glamsterdam"), "{osaka}");
        assert!(glamsterdam.contains("audits at Glamsterdam") && glamsterdam.ends_with("add --fork osaka"), "{glamsterdam}");
        assert_eq!(osaka.lines().count(), 1);
        for fork in [Fork::Osaka, Fork::Glamsterdam] {
            assert_eq!(note(fork, fork), None);
        }
    }

    #[test]
    fn no_name_of_the_project_adds_a_premise() {
        let forged = "x) msg t u g z true) (no : False) (ex : _root_.Osaka.Tx.Execution cd s (_root_.Verified.code ++ _root_.x";
        let refused = |entry: &str, image: Option<&str>| module(Fork::Osaka, entry, &statement(image, 0), None).unwrap_err().to_string();

        for name in [forged, "a b", "«a»", "a\nb", "a--", "a-b", "a..b", "", "1a", "_private.Main.0.a", "a✝", "é"] {
            assert!(refused("dispatch", Some(name)).contains("the embedded initcode is named"), "{name}");
            assert!(refused(name, None).contains("the entry is named"), "{name}");
        }
        for name in ["Child.code", "_a1.b_2"] {
            assert!(module(Fork::Osaka, name, &statement(Some(name), 1), None).is_ok(), "{name}");
        }
    }

    #[test]
    fn the_flags_stand_anywhere_and_once() {
        let take = |args: &[&str]| Target::take(&args.iter().map(|a| a.to_string()).collect::<Vec<_>>());
        let target = |mode, fork| Some(Target { mode, fork });

        assert_eq!(take(&["0x00"]).unwrap(), (None, vec!["0x00".into()]));
        assert_eq!(take(&["--ethlib", "0x00"]).unwrap(), (target(Mode::Scanned, Fork::Osaka), vec!["0x00".into()]));
        assert_eq!(take(&["0x00", "--ethlib=assume"]).unwrap(), (target(Mode::Assumed, Fork::Osaka), vec!["0x00".into()]));
        assert_eq!(take(&["--fork", "glamsterdam", "0x00", "--ethlib"]).unwrap(), (target(Mode::Scanned, Fork::Glamsterdam), vec!["0x00".into()]));
        assert_eq!(take(&["--ethlib", "--fork=glamsterdam"]).unwrap(), (target(Mode::Scanned, Fork::Glamsterdam), vec![]));
        for name in ["osaka", "fusaka"] {
            assert_eq!(take(&["--ethlib", "--fork", name]).unwrap(), (target(Mode::Scanned, Fork::Osaka), vec![]));
        }
        for bad in [&["--ethlib=all"][..], &["--ethlib", "--ethlib"], &["--fork", "osaka"], &["--ethlib", "--fork"],
            &["--ethlib", "--fork", "prague"], &["--ethlib", "--fork", "osaka", "--fork", "osaka"]] {
            assert!(take(bad).is_err(), "{bad:?}");
        }
    }
}
