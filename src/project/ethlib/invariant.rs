//! `tarn audit --ethlib --invariant <Module.theorem>`: carry an invariant that
//! a Spec proves of the source to frames and messages of EthLib. The theorem
//! ends in `Tarn.Tx.Upholds ok I <entry>`. The module written here takes it
//! through `Bridge/Upheld.lean`.
//!
//! Not trusted, as the module of `--ethlib` itself: Lean checks what is written
//! and the kernel replays it.
use super::*;

const USAGE: &str = "--invariant expects <Module.theorem>, as audit --claim does";

/// Its imports, whose proofs `audit` replays on their own.
pub(super) const MODULE: &str = "EthlibInvariant";

/// The theorem that `--invariant` names.
#[derive(Debug, PartialEq)]
pub(crate) struct Invariant {
    given: String,
}

/// The same with its module, which is a file of the project.
#[derive(Debug, PartialEq)]
pub(super) struct Found {
    pub(super) module: String,
    /// What the theorem may be called there: with or without the module's name.
    /// A constant of another module that is called so is not it.
    names: [String; 2],
}

impl Invariant {
    /// Take the flag out of the arguments of `audit`, before `Target` does.
    pub(crate) fn take(args: &[String]) -> Result<(Option<Self>, Vec<String>)> {
        let (mut found, mut rest) = (None, vec![]);
        let mut args = args.iter();
        while let Some(arg) = args.next() {
            if arg != "--invariant" && !arg.starts_with("--invariant=") {
                rest.push(arg.clone());
                continue;
            }
            let given = arg.strip_prefix("--invariant=").or_else(|| args.next().map(String::as_str)).ok_or(USAGE)?;
            if !given.contains('.') || !writable(given) {
                return Err(USAGE.into());
            }
            if found.replace(Self { given: given.into() }).is_some() {
                return Err("duplicate --invariant. Two invariants of one source are one theorem about both".into());
            }
        }
        match (&found, rest.iter().find(|arg| arg.starts_with("--ethlib")).map(String::as_str)) {
            (Some(_), None) => Err("--invariant is for audit --ethlib".into()),
            (Some(_), Some("--ethlib=assume")) => Err("--invariant needs the scan: with --ethlib=assume the premises about closed calls and copies would be asked of every frame of the contract. Run 'tarn audit --ethlib --invariant'".into()),
            _ => Ok((found, rest)),
        }
    }

    /// Refuse a name without a module, before the proof.
    pub(crate) fn exists(&self) -> Result<()> {
        self.find(Path::new(".")).map(drop)
    }

    /// The longest part of the name that is a source file of the project.
    pub(super) fn find(&self, root: &Path) -> Result<Found> {
        let parts: Vec<_> = self.given.split('.').collect();
        let at = (1..parts.len()).rev().find(|&at| root.join(format!("{}.lean", parts[..at].join("/"))).is_file())
            .ok_or_else(|| format!("no module of this package begins {}. {USAGE}", self.given))?;
        Ok(Found { module: parts[..at].join("."), names: [parts[at..].join("."), self.given.clone()] })
    }
}

/// The two theorems for any invariant, and both again for the one named.
pub(super) fn module(fork: Fork, entry: &str, statement: &Statement, test: &Test, found: &Found) -> String {
    let Names { space, title, .. } = fork.names();
    let (copies, calls) = (!test.copies.is_empty(), test.calls());
    let mut runtime = "_root_.Verified.code".to_owned();
    if let Some(image) = &statement.image {
        write!(runtime, " ++ _root_.{image}").unwrap();
    }
    let words = statement.immutables > 0;
    if words {
        runtime += " ++ data";
    }
    let runtime = if runtime.contains("++") { format!("({runtime})") } else { runtime };
    let at = |cd: &str| format!("{cd}.chain.codeAt ({cd}.self % 2^160) = {runtime}");
    let own = at("cd");
    let data = if words { format!("\n    {{data : _root_.List _root_.Nat}} (size : data.length = 32*{})", statement.immutables) } else { String::new() };
    // The condition of the bytecode theorem on a call, and why a message has it.
    let (fits, runs, fit, covered) = if words {
        (format!("fun cd => {own}"), "fun cd s own => _root_.Verified.bytecode data size cd s own", "fun _ own => own rfl", "own")
    } else {
        ("fun _ => _root_.True".into(), "fun cd s _ => _root_.Verified.bytecode cd s", "fun _ _ => _root_.True.intro", "_root_.True.intro")
    };
    let scan = if test.small(fork) { "_root_.EthlibAudit.whole.any" } else { "_root_.EthlibAudit.whole" };
    let (mut modest, mut tiny) = (String::new(), "_root_.Osaka.Tx.Tiny.osaka");
    if fork == Fork::Glamsterdam {
        tiny = "(_root_.Osaka.Tx.Tiny.scanned _root_.EthlibAudit.whole)";
        if !test.small(fork) {
            modest = format!("\n    (modest : _root_.Osaka.Tx.Modest _root_.EthLib.Base.Fork.glamsterdam _root_.EthLib.Execution.Evm.StateGasMeter {runtime})");
            tiny = "(_root_.Osaka.Tx.Tiny.modest (m := modest))";
        }
    }
    let apart = |of: &str| match fork {
        Fork::Osaka => (String::new(), String::new()),
        Fork::Glamsterdam => (
            format!("\n    (apart : {of} ≠ _root_.EthLib.Execution.Evm.SYSTEM_ADDRESS)"),
            format!("\n  have : _root_.Osaka.Tx.Apart _root_.EthLib.Base.Fork.glamsterdam {of} := ⟨fun _ => apart⟩"),
        ),
    };
    let picked = format!("_root_.Osaka.Tx.Picked ok {copies} {calls} {runtime} c' msg'");
    let root = "(_root_.Osaka.start msg t u g)";
    let ((far, distant), (near, close)) = (apart("b"), apart("msg.currentTarget"));
    let blank = if copies { "\n    (blank : ∀ a, cd.chain.codeAt a = [])" } else { "" };
    let given = if copies { "(fun _ => blank)" } else { "(fun no => nomatch no)" };
    let mine = if words { format!("\n    (own : {own})") } else { String::new() };
    let (asks, native, signs) = if calls {
        (format!("\n    (native : _root_.Osaka.Tx.Native {root} z) (signs : _root_.Osaka.Tx.Signs cd.chain)"), "(fun _ => native)", "(fun _ => signs)")
    } else {
        (String::new(), "(fun no => nomatch no)", "(fun no => nomatch no)")
    };
    let entry = format!("_root_.{entry}");
    let head = format!("{{ok : _root_.Tarn.Tx.TxCall → Prop}} {{I : _root_.Tarn.Tx.Own → Prop}}
    (upheld : _root_.Tarn.Tx.Upholds ok I {entry}){data}");
    let Found { module, names } = found;
    let given_names = names.iter().map(|name| format!("`{name}")).collect::<Vec<_>>().join(", ");
    let mut text = format!("/- Generated by tarn audit --ethlib --invariant. Do not edit.
   An invariant of this project's source for EthLib at {title}, by
   `Bridge/Upheld.lean`. The two theorems at the end are of {module}.
   What each premise means: bridges/ethlib/README.md of the Tarn library. -/
import EthlibAudit
import Bridge.Upheld
import {module}

namespace {MODULE}

/-- What `ok` and `I` say of the source holds of every message in EthLib,
    whoever sends it: it leaves `I` true of the storage at `b` if it finds it
    so. Each message to `b` inside of it has to be one that `ok` picks. -/
theorem message {head}
    {{b : _root_.EthLib.Base.Address}} {{c child : {space}.Frame}} {{msg : {space}.Msg}}{far}{modest}
    (run : _root_.Osaka.ChildRun c msg child)
    (aim : _root_.Osaka.Tx.Aimed b c msg ∨ msg.currentTarget ≠ b) (spares : _root_.Osaka.Tx.Spares b msg c.state)
    (picked : ∀ {{c' : {space}.Frame}} {{msg' : {space}.Msg}}, _root_.Osaka.Tx.Inner c msg c' msg' →
      _root_.Osaka.Tx.Aimed b c' msg' → {picked})
    (before : I (_root_.Osaka.Tx.seen b c.state)) : I (_root_.Osaka.Tx.seen b child.state) :={distant}
  _root_.Osaka.Tx.upheld_message (fits := {fits}) upheld
    ({runs}) ({fit})
    {scan} {tiny} run aim spares picked before

/-- The same of a frame of the contract that succeeds. -/
theorem frame {head}
    {{cd : _root_.Tarn.Tx.TxCall}} {{s : _root_.Tarn.Tx.Own}} {{msg : {space}.Msg}}
    {{t : _root_.EthLib.Execution.State.TransactionState}} {{u : _root_.EthLib.Execution.Evm.Substate}}
    {{g : _root_.Nat}} {{z : {space}.Frame}}{mine}{blank}
    (h : _root_.Osaka.Tx.Started cd s {runtime} msg t u g z){near}{modest}{asks}
    (good : z.error = _root_.Option.none) (mine : ok cd)
    (picked : ∀ {{c : {space}.Frame}} {{m : {space}.Msg}} {{c' : {space}.Frame}} {{msg' : {space}.Msg}},
      _root_.Osaka.Tx.Sent {root} c m → _root_.Osaka.Tx.Inner c m c' msg' →
      _root_.Osaka.Tx.Aimed msg.currentTarget c' msg' → {picked})
    (before : I s) : I (_root_.Osaka.Tx.seen msg.currentTarget z.state) :={close}
  _root_.Osaka.Tx.upheld_frame (fits := {fits}) upheld
    ({runs}) ({fit})
    {scan} {tiny} {given} {covered} h good mine {native} {signs} picked before

/- `invariant_message` and `invariant_frame`: the two theorems of the invariant
   that was named, after the parameters that it has. The kernel checks both. -/
open _root_.Lean _root_.Lean.Meta _root_.Lean.Elab.Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some name := [{given_names}].find? fun name => (env.getModuleIdxFor? name).any fun i => env.header.moduleNames[i.toNat]! == `{module}
    | throwError \"{module} has no theorem {}\"
  let given ← mkConstWithLevelParams name
  for (to, rule) in [(`{MODULE}.invariant_message, `{MODULE}.message), (`{MODULE}.invariant_frame, `{MODULE}.frame)] do
    let value ← forallTelescope (← inferType given) fun xs says => do
      unless says.isAppOfArity `Tarn.Tx.Upholds 3 && (← isDefEq says.appArg! (mkConst `{})) do
        throwError \"{{name}} has to end in Tarn.Tx.Upholds ok I {}, and says{{indentExpr says}}\"
      mkLambdaFVars xs (← mkAppM rule #[mkAppN given xs])
    let type ← inferType value
    addDecl (.thmDecl {{ name := to, levelParams := [], type, value }})
", names[0], &entry["_root_.".len()..], &entry["_root_.".len()..]);
    for name in ["message", "frame", "invariant_message", "invariant_frame"] {
        write!(text, "
/-- info: '{MODULE}.{name}' depends on axioms: {AXIOMS} -/
#guard_msgs in #print axioms _root_.{MODULE}.{name}
").unwrap();
    }
    text + &format!("\nend {MODULE}\n")
}

/// Prints the invariant's own theorem and what follows of it for any message.
pub(super) fn shown(found: &Found) -> String {
    let Found { module, names } = found;
    format!("import {MODULE}
open Tarn.Tx Osaka.Tx EthLib.Execution.Evm
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some name := [`{}, `{}].find? fun name => (env.getModuleIdxFor? name).any fun i => env.header.moduleNames[i.toNat]! == `{module}
    | throwError \"{module} has no such theorem\"
  elabCommand (← `(#check $(mkCIdent name)))
#check {MODULE}.invariant_message
", names[0], names[1])
}

/// What the summary says of it, a line each.
pub(super) fn said(found: &Found, test: &Test, fork: Fork) -> Vec<(&'static str, String)> {
    let mut lines = vec![
        ("Invariant", format!("{}, a theorem of {}", found.names[0], found.module)),
        ("", "invariant_message: a message leaves it true if it finds it so and those inside are Picked".into()),
        ("", "invariant_frame: so does a frame of the contract that succeeds".into()),
        ("", "Picked: each message to the contract, at any depth, runs its code, and the predicate".into()),
        ("", "of the theorem holds of the call that it is. One that is not leaves the run outside.".into()),
        ("", "A predicate that holds of no call makes the theorem empty: read it above".into()),
        ("", "Spares: the contract is there, and no message creates one at its address".into()),
    ];
    if test.calls() {
        lines.push(("", "Natives (in Picked): Native of each frame of the contract".into()));
    }
    if fork == Fork::Glamsterdam && !test.small(fork) {
        lines.push(("", "modest: small of every frame of the contract".into()));
    }
    lines.push(("", format!("What it says: tarn audit --claim {}.{}", found.module, found.names[0])));
    lines
}

#[cfg(test)]
mod tests {
    use super::*;

    fn take(args: &[&str]) -> Result<(Option<Invariant>, Vec<String>)> {
        Invariant::take(&args.iter().map(|a| a.to_string()).collect::<Vec<_>>())
    }

    fn of(fork: Fork, immutables: usize, test: &Test) -> String {
        let found = Found { module: "Spec".into(), names: ["Main.kept".into(), "Spec.Main.kept".into()] };
        let statement = Statement { image: None, immutables };
        module(fork, "dispatch", &statement, test, &found)
    }

    fn plain(copies: Vec<usize>, makes: Vec<usize>) -> Test {
        Test { name: "tightCode", copies, makes, labels: None }
    }

    #[test]
    fn the_flag_leaves_the_others_and_needs_the_scan() {
        let given = |name: &str| Some(Invariant { given: name.into() });

        assert_eq!(take(&["--ethlib", "--invariant", "Spec.f", "0x00"]).unwrap(), (given("Spec.f"), vec!["--ethlib".into(), "0x00".into()]));
        assert_eq!(take(&["--invariant=Spec.A.f", "--ethlib"]).unwrap(), (given("Spec.A.f"), vec!["--ethlib".into()]));
        assert_eq!(take(&["--summary"]).unwrap(), (None, vec!["--summary".into()]));
        for (bad, says) in [
            (&["--ethlib", "--invariant"][..], USAGE),
            (&["--ethlib", "--invariant", "f"], USAGE),
            (&["--ethlib", "--invariant", "Spec.f]; axiom no : False --"], USAGE),
            (&["--ethlib", "--invariant", "Spec.f", "--invariant", "Spec.g"], "duplicate --invariant"),
            (&["--invariant", "Spec.f"], "--invariant is for audit --ethlib"),
            (&["--ethlib=assume", "--invariant", "Spec.f"], "--invariant needs the scan"),
        ] {
            let said = take(bad).unwrap_err().to_string();
            assert!(said.starts_with(says), "{bad:?}: {said}");
        }
    }

    #[test]
    fn the_longest_module_that_is_a_file_has_the_theorem() {
        let tmp = tempfile::tempdir().unwrap();
        fs::create_dir(tmp.path().join("Spec")).unwrap();
        for file in ["Spec.lean", "Spec/Books.lean"] {
            fs::write(tmp.path().join(file), "").unwrap();
        }
        let find = |given: &str| Invariant { given: given.into() }.find(tmp.path());

        let deep = find("Spec.Books.Main.kept").unwrap();
        let flat = find("Spec.Main.kept").unwrap();

        assert_eq!((deep.module.as_str(), deep.names[0].as_str()), ("Spec.Books", "Main.kept"));
        assert_eq!((flat.module.as_str(), flat.names[1].as_str()), ("Spec", "Spec.Main.kept"));
        assert!(find("Other.kept").unwrap_err().to_string().starts_with("no module of this package begins Other.kept"));
    }

    /// Every premise that the bridge asks for stands in the theorem, and the
    /// forks differ in those of Glamsterdam alone.
    #[test]
    fn the_module_states_each_premise() {
        let count = |text: &str, part: &str| text.matches(part).count();

        let osaka = of(Fork::Osaka, 0, &plain(vec![], vec![]));
        let words = of(Fork::Osaka, 2, &plain(vec![], vec![]));
        let glamsterdam = of(Fork::Glamsterdam, 0, &plain(vec![], vec![]));
        let makes = of(Fork::Glamsterdam, 0, &plain(vec![], vec![9]));
        let copies = of(Fork::Osaka, 0, &plain(vec![9], vec![]));

        for text in [&osaka, &words, &glamsterdam, &makes, &copies] {
            assert_eq!((count(text, "(picked :"), count(text, "(spares :"), count(text, "(mine : ok cd)"), count(text, "(good :")), (2, 1, 1, 1));
            assert_eq!((count(text, "#guard_msgs in #print axioms"), count(text, "sorry"), count(text, "\naxiom")), (4, 0, 0));
            assert!(text.contains("import EthlibAudit\nimport Bridge.Upheld\nimport Spec\n"));
            assert!(text.contains("[`Main.kept, `Spec.Main.kept].find? fun name => (env.getModuleIdxFor? name).any fun i => env.header.moduleNames[i.toNat]! == `Spec\n") && text.contains("isDefEq says.appArg! (mkConst `dispatch)"));
        }
        assert_eq!((count(&osaka, "(apart :"), count(&glamsterdam, "(apart :"), count(&makes, "(apart :")), (0, 2, 2));
        assert_eq!((count(&osaka, "(modest :"), count(&glamsterdam, "(modest :"), count(&makes, "(modest :")), (0, 0, 2));
        assert_eq!((count(&osaka, "(own :"), count(&words, "(own :"), count(&words, "(size : data.length = 32*2)")), (0, 1, 2));
        assert_eq!((count(&osaka, "(blank :"), count(&copies, "(blank :"), count(&copies, "Picked ok true false")), (0, 1, 2));
        assert!(glamsterdam.contains("whole.any") && !makes.contains("whole.any"));
        assert!(!osaka.contains("native :") && !osaka.contains("signs :"));
    }

    /// The last replay covers its own modules alone. So these imports are what
    /// the two fresh ones have to have replayed.
    #[test]
    fn the_bridge_of_invariants_imports_what_was_replayed() {
        let source = include_str!("../../../bridges/ethlib/Bridge/Upheld.lean");
        let imports: Vec<_> = source.lines().filter(|line| line.starts_with("import ")).collect();
        assert_eq!(imports, ["import Bridge.Scan", "import Tarn.Tx.Spec.Upholds"]);
    }
}
