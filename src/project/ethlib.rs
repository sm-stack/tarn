//! `tarn audit --ethlib`: carry the bytecode theorem of a stateful project to
//! frames of EthLib at Osaka, in a Lake package written to `out/ethlib`. An
//! audit without the flag needs no EthLib. `tarn ethlib fetch` gets the pinned
//! sources, and nothing else here uses the network.
//!
//! Not trusted: the generated module is checked by Lean and replayed. The
//! scan of the bytes only picks which test the kernel then decides.
use super::*;
use sha2::{Digest, Sha256};
use std::fmt::Write;

/// The commit whose sources the bridge is proved against.
const PIN: &str = include_str!("../../bridges/ethlib/ethlib.pin");

/// Modules of the bridge, and the one written here.
const RESERVED: [&str; 5] = ["Bridge", "EthLib", "SolidityABI", "AxiomsCheck", "EthlibAudit"];

const AXIOMS: &str = "[propext, Classical.choice, Quot.sound]";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Mode {
    /// What the bridge asks of closed calls and copies comes from the code.
    Scanned,
    /// It stays a premise of the theorems.
    Assumed,
}

impl Mode {
    /// Take the flag out of the arguments of `audit`.
    pub(super) fn take(args: &[String]) -> Result<(Option<Self>, Vec<String>)> {
        let (flags, rest): (Vec<_>, Vec<_>) = args.iter().cloned().partition(|a| a.starts_with("--ethlib"));
        let mode = match &flags[..] {
            [] => None,
            [flag] if flag == "--ethlib" => Some(Self::Scanned),
            [flag] if flag == "--ethlib=assume" => Some(Self::Assumed),
            [_] => return Err("audit expects --ethlib or --ethlib=assume".into()),
            _ => return Err("duplicate --ethlib".into()),
        };
        Ok((mode, rest))
    }
}

/// What a run of the code can reach, read as `Bridge/Scan.lean` reads it.
#[derive(Debug, Default, PartialEq)]
struct Reach {
    /// Each STATICCALL whose gas is 2^256 - 1, or is not pushed right before.
    closed: Vec<(usize, bool)>,
    copies: Vec<usize>,
    /// Each jump to no known place inside.
    loose: Vec<usize>,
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
}

impl Test {
    /// `tail` says that bytes follow `code` in the account.
    fn choose(code: &[u8], tail: bool, immutables: usize) -> Result<Self> {
        let Reach { closed, copies, loose, falls } = Reach::of(code);
        if !closed.is_empty() {
            let places = closed.iter().map(|&(pc, known)| format!("pc {pc} ({})",
                if known { "gas 2^256 - 1" } else { "its gas is not pushed right before it" }));
            return Err(format!(
                "the code can reach a closed STATICCALL, or one that the scan cannot tell from it, at {}. What it answers is an assumption about the chain. If the source makes the call with Tx.static or Query.static, pass W - 2 as the gas: that forwards all of it too, and the answer is then EthLib's. Otherwise run 'tarn audit --ethlib=assume' to keep the assumption as a premise",
                places.collect::<Vec<_>>().join(", ")).into());
        }
        if !copies.is_empty() && immutables > 0 {
            return Err(format!(
                "the code copies another account's code at {} and has immutable words. The scan asks for a chain function without code, and the theorem for one with the account's own. Run 'tarn audit --ethlib=assume'",
                places(&copies)).into());
        }
        if loose.is_empty() && !falls {
            return Ok(Self { name: "tightCode", copies });
        }
        if !tail {
            return Ok(Self { name: "plainCode", copies });
        }
        let why = if loose.is_empty() { "its last instruction falls through".into() }
            else { format!("the jump at {} has no pushed destination inside", places(&loose)) };
        Err(format!(
            "bytes follow the checked code in the account, and the scan cannot rule out that a run reaches them: {why}. Run 'tarn audit --ethlib=assume'").into())
    }
}

/// The test for a code, or why there is none. With `Assumed` none is needed.
pub(super) fn scan(mode: Mode, code: &[u8], embedded: &[u8], immutables: usize) -> Result<Option<Test>> {
    let tail = !embedded.is_empty() || immutables > 0;
    match mode {
        Mode::Scanned => Test::choose(code, tail, immutables).map(Some),
        Mode::Assumed => Ok(None),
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
fn offline(program: &str) -> Command {
    let mut cmd = Command::new(program);
    cmd.env("GIT_ALLOW_PROTOCOL", "none").env("GIT_NO_LAZY_FETCH", "1");
    cmd
}

fn git(dir: &Path, args: &[&str]) -> Result<String> {
    Ok(String::from_utf8(run_command(offline("git").arg("-C").arg(dir).args(args))?)?.trim().to_owned())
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
    let head = git(&upstream, &["rev-parse", "HEAD"])?;
    if head != pin {
        return Err(format!("the EthLib sources are at {head}, not at the pinned {pin}. {fetch}").into());
    }
    let changed = git(&upstream, &["status", "--porcelain", "--untracked-files=all"])?;
    if let Some(line) = changed.lines().next() {
        return Err(format!("the EthLib sources differ from commit {pin}: {line}. Remove {} and {}", upstream.canonicalize()?.display(), fetch.replacen("Run", "run", 1)).into());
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
    let script = bridge(&library).join("fetch.sh");
    if !script.is_file() {
        return Err(format!("missing {}. In a project, run tarn check first to fetch the Tarn library", script.display()).into());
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
    text + "\n[[lean_lib]]\nname = \"EthlibAudit\"\n"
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
fn module(entry: &str, statement: &Statement, test: Option<&Test>) -> Result<String> {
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
    let agree = format!("_root_.Osaka.Tx.Agree {root} z (_root_.{entry} cd s)");
    let mut text = format!("/- Generated by tarn audit --ethlib. Do not edit.
   `Verified.bytecode` of this project for frames of EthLib at Osaka.
   What each premise means: bridges/ethlib/README.md of the Tarn library. -/
import Statements
import Bridge.Scan

namespace EthlibAudit

variable {{msg : _root_.Osaka.Msg}} {{t : _root_.EthLib.Execution.State.TransactionState}}
  {{u : _root_.EthLib.Execution.Evm.Substate}} {{g : _root_.Nat}} {{z : _root_.Osaka.Frame}}

/-- A frame with enough gas ends as the source does, reverts included. -/
theorem refines {binders}
    (ex : _root_.Osaka.Tx.Execution cd s {runtime} msg t u g z true)
    (paid : _root_.Osaka.Tx.Funded {root} z) :
    {agree} :=
  _root_.Osaka.Tx.runs_refines_ethlib_fusaka ex {proof} paid

/-- With any gas, a frame that succeeds does what the source does. -/
theorem succeeds {binders}
    (ex : _root_.Osaka.Tx.Execution cd s {runtime} msg t u g z false)
    (guarded : _root_.Osaka.Discipline {root} z) (success : z.error = _root_.Option.none) :
    {agree} :=
  _root_.Osaka.Tx.no_oog_forgery_under_arbitrary_gas ex {proof} guarded success
");
    let mut names = vec!["refines", "succeeds"];
    if let Some(test) = test {
        let copies = !test.copies.is_empty();
        let blank = if copies { "\n    (blank : ∀ a, cd.chain.codeAt a = [])" } else { "" };
        let given = if copies { "(fun _ => blank)" } else { "(fun no => nomatch no)" };
        // `Scanned` of a front takes what stands behind it and how both join.
        let scan = match (test.name, &statement.image, statement.immutables > 0) {
            ("plainCode", ..) => "(.inl scanned)".to_owned(),
            (_, None, false) => "(.inr ⟨_,[],(_root_.List.append_nil _).symm,scanned⟩)".into(),
            (_, None, true) => "(.inr ⟨_,data,rfl,scanned⟩)".into(),
            (_, Some(image), false) => format!("(.inr ⟨_,_root_.{image},rfl,scanned⟩)"),
            (_, Some(image), true) => format!("(.inr ⟨_,_root_.{image} ++ data,_root_.List.append_assoc ..,scanned⟩)"),
        };
        write!(text, "
/-- No run of the code reaches a closed STATICCALL{}. -/
theorem scanned : _root_.Osaka.Tx.{} {copies} _root_.Verified.code = true := by decide +kernel

/-- So a frame that starts with this code needs neither `Matches` nor
    `Discipline`. -/
theorem started {binders}{blank}
    (h : _root_.Osaka.Tx.Started cd s {runtime} msg t u g z) :
    (_root_.Osaka.Tx.Funded {root} z → {agree}) ∧
    (z.error = _root_.Option.none → {agree}) :=
  have ok : _root_.Osaka.Tx.Scanned {copies} {runtime} := {scan}
  ⟨fun paid => _root_.Osaka.Tx.runs_refines_ethlib_fusaka (h.execution ok {given}) {proof} paid,
    fun good => _root_.Osaka.Tx.no_oog_forgery_under_arbitrary_gas (h.execution ok {given})
      {proof} (h.guarded ok) good⟩
", if copies { ". It copies code of accounts" } else { " or an EXTCODECOPY" }, test.name).unwrap();
        names.push("started");
    }
    for name in names {
        write!(text, "
/-- info: 'EthlibAudit.{name}' depends on axioms: {AXIOMS} -/
#guard_msgs in #print axioms _root_.EthlibAudit.{name}
").unwrap();
    }
    Ok(text + "\nend EthlibAudit\n")
}

/// Write the package, build it and replay it. Called in `formal/` after the
/// audit of the project, whose probe wrote `report`.
pub(super) fn audit(sources: &Sources, mode: Mode, name: &str, entry: &str, claim: &audit::Claim, report: &str) -> Result<()> {
    let statement: Statement = inspect::tx_report(report, "Tx statement ")?;
    let test = scan(mode, claim.code, claim.embedded, statement.immutables)?;
    let text = module(entry, &statement, test.as_ref())?;
    let dir = Path::new("../out/ethlib");
    fs::create_dir_all(dir)?;
    let write = |file: &str, text: &str| write_changed(&dir.join(file).to_string_lossy(), text);
    write("lean-toolchain", &fs::read_to_string(sources.library.join("lean-toolchain"))?)?;
    if write("lakefile.toml", &lakefile(sources, Path::new(".")))? && dir.join("lake-manifest.json").exists() {
        // It names the packages of another lakefile.
        fs::remove_file(dir.join("lake-manifest.json"))?;
    }
    write("EthlibAudit.lean", &text)?;
    eprintln!("Building the bridge to EthLib. The first run also compiles EthLib, which takes minutes.");
    run_command(offline("lake").current_dir(dir).args(["build", "EthlibAudit"]))?;
    eprintln!("Replaying every proof of the bridge in a fresh kernel.");
    run_command(offline("lake").current_dir(dir).args(["env", "leanchecker", "--fresh", "EthlibAudit"]))?;
    checked(&sources.library)?;
    print!("{}", summary(name, &statement, test.as_ref(), claim));
    Ok(())
}

fn summary(name: &str, statement: &Statement, test: Option<&Test>, claim: &audit::Claim) -> String {
    let mut said = format!("\n  EthLib refinement of {name}, out/ethlib/EthlibAudit.lean\n");
    let mut line = |head: &str, text: &str| writeln!(said, "  {head:<12}{text}").unwrap();
    line("EthLib", &format!("commit {}, fork fusaka (Osaka)", PIN.trim()));
    line("Runtime", &format!("SHA-256 {:x}", Sha256::digest([claim.code, claim.embedded].concat())));
    match test {
        Some(test) => {
            line("Scan", &format!("{} holds: no run reaches a closed STATICCALL", test.name));
            if test.copies.is_empty() {
                line("", "no run reaches an EXTCODECOPY");
            } else {
                line("", &format!("EXTCODECOPY at {}, whose answer is EthLib's", places(&test.copies)));
            }
        }
        None => line("Scan", "not asked for (--ethlib=assume)"),
    }
    line("Proved", "refines: with enough gas (Funded) a frame ends as the source does");
    line("", "succeeds: with any gas, a frame that succeeds does what the source does");
    if test.is_some() {
        line("", "started: both, for a frame that starts with this code (Started)");
    }
    line("Assumed", "the frame starts with this runtime, and the call, the account's storage,");
    line("", "balance and logs, the block and the hash function are those of the model");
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
    line("Not covered", "the transaction around the frame, how much gas is enough, and Glamsterdam");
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
    said
}

#[cfg(test)]
mod tests {
    use super::*;

    fn statement(image: Option<&str>, immutables: usize) -> Statement {
        Statement { image: image.map(Into::into), immutables }
    }

    fn refusal(code: &[u8], tail: bool, immutables: usize) -> String {
        Test::choose(code, tail, immutables).unwrap_err().to_string()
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
            let (list, rest) = rest.split_once("] = ").unwrap();
            let code: Vec<u8> = list.split(',').map(|n| match n.strip_prefix("0x") {
                Some(hex) => u8::from_str_radix(hex, 16).unwrap(),
                None => n.parse().unwrap(),
            }).collect();

            let Reach { closed, copies, loose, falls } = Reach::of(&code);

            let plain = closed.is_empty() && (copies.is_empty() || test.ends_with("true"));
            let holds = if test.starts_with("tight") { plain && loose.is_empty() && !falls } else { plain };
            assert_eq!(holds, rest.starts_with("true"), "{line}");
            seen += 1;
        }
        assert!(seen >= 17, "{seen}");
        let call = |low: u8| [&[0x7f][..], &[0xff; 31], &[low, 0xfa]].concat();
        assert_eq!(Reach::of(&call(0xff)).closed, [(33, true)]);
        assert!(Reach::of(&call(0xfe)).closed.is_empty());
    }

    #[test]
    fn the_test_follows_from_the_code_and_what_stands_behind_it() {
        let jump = [0x60, 3, 0x56, 0x5b, 0];
        let deep = [0x60, 5, 0x80, 0x56, 0, 0x5b, 0];

        assert_eq!(Test::choose(&jump, true, 3).unwrap(), Test { name: "tightCode", copies: vec![] });
        assert_eq!(Test::choose(&deep, false, 0).unwrap(), Test { name: "plainCode", copies: vec![] });
        assert!(refusal(&deep, true, 0).contains("the jump at pc 3 has no pushed destination"));
        assert!(refusal(&[0x5f], true, 1).contains("falls through"));
        assert_eq!(Test::choose(&[0x5f, 0x3c, 0], false, 0).unwrap(), Test { name: "tightCode", copies: vec![1] });
        assert!(refusal(&[0x5f, 0x3c, 0], true, 1).contains("copies another account's code at pc 1"));
        assert!(refusal(&[0x5a, 0xfa, 0], false, 0).contains("pc 1 (its gas is not pushed right before it)"));
    }

    #[test]
    fn the_module_states_the_theorem_that_the_probe_saw() {
        let test = |copies| Test { name: "tightCode", copies };

        let plain = module("dispatch", &statement(None, 0), Some(&test(vec![]))).unwrap();
        let both = module("Pool.dispatch", &statement(Some("Pool.child"), 3), Some(&test(vec![]))).unwrap();
        let copies = module("dispatch", &statement(Some("Wallet.initcode"), 0), Some(&test(vec![7]))).unwrap();
        let assumed = module("dispatch", &statement(None, 0), None).unwrap();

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

    #[test]
    fn no_name_of_the_project_adds_a_premise() {
        let forged = "x) msg t u g z true) (no : False) (ex : _root_.Osaka.Tx.Execution cd s (_root_.Verified.code ++ _root_.x";
        let refused = |entry: &str, image: Option<&str>| module(entry, &statement(image, 0), None).unwrap_err().to_string();

        for name in [forged, "a b", "«a»", "a\nb", "a--", "a-b", "a..b", "", "1a", "_private.Main.0.a", "a✝", "é"] {
            assert!(refused("dispatch", Some(name)).contains("the embedded initcode is named"), "{name}");
            assert!(refused(name, None).contains("the entry is named"), "{name}");
        }
        for name in ["Child.code", "_a1.b_2"] {
            assert!(module(name, &statement(Some(name), 1), None).is_ok(), "{name}");
        }
    }

    #[test]
    fn the_flag_stands_anywhere_and_once() {
        let take = |args: &[&str]| Mode::take(&args.iter().map(|a| a.to_string()).collect::<Vec<_>>());

        assert_eq!(take(&["0x00"]).unwrap(), (None, vec!["0x00".into()]));
        assert_eq!(take(&["--ethlib", "0x00"]).unwrap(), (Some(Mode::Scanned), vec!["0x00".into()]));
        assert_eq!(take(&["0x00", "--ethlib=assume"]).unwrap(), (Some(Mode::Assumed), vec!["0x00".into()]));
        assert!(take(&["--ethlib=all"]).is_err() && take(&["--ethlib", "--ethlib"]).is_err());
    }
}
