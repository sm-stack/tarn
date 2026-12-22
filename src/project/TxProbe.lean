/- Probe the compiled modules of a Tx project from one Lean process.
   Only the pinned dispatch frontend is imported here. The project's root,
   Statements where there is a claim to check, is loaded once, as data, into
   an environment of its own. None of its syntax, elaborators or initializers
   can act on this file. What concerns Main is read from the modules Main
   itself reaches. The Rust caller checks what is printed. -/
import Tarn.Tx.Dispatch

open Lean Elab Command Meta

namespace TxProbe

def load (module : Name) : IO Environment := do
  importModules #[{ module }] {}

/-- The modules `root` reaches through the imports each one was compiled
    with, `root` among them, in the import order of `env`. -/
def closure (env : Environment) (root : Name) : CoreM (Array ModuleIdx) := do
  let names := env.header.moduleNames
  let mut seen := Array.replicate names.size false
  let mut pending := [root]
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    let some i := env.getModuleIdx? n | throwError "{n} is not imported"
    if seen[i.toNat]! then continue
    seen := seen.set! i.toNat true
    pending := (env.header.moduleData[i.toNat]!.imports.map (·.module)).toList ++ pending
  return (Array.range names.size).filter (seen[·]!)

/-- What `modules` exported to a table of the frontend. The state an
    import of them would give the table is this concatenation. -/
def rows {α σ : Type} [Inhabited σ] (ext : SimplePersistentEnvExtension α σ)
    (env : Environment) (modules : Array ModuleIdx) : Array α :=
  modules.flatMap (PersistentEnvExtension.getModuleEntries ext env ·)

/-- The definition of `n` as the module that holds it was compiled, one of
    `modules`. A later module cannot stand in for it, as it could for an
    axiom of the same type. -/
def definition? (env : Environment) (modules : Array ModuleIdx) (n : Name) :
    Option DefinitionVal := do
  let i ← env.getModuleIdxFor? n
  guard (modules.contains i)
  let data := env.header.moduleData[i.toNat]!
  let .defnInfo d := data.constants[← data.constNames.idxOf? n]! | none
  return d

def imports (env : Environment) (root : Name) (within : Array ModuleIdx) : CoreM Unit := do
  -- Check core provenance here and let Rust match every other import to
  -- a scanned project file or to the same Tarn checkout as the pins.
  let lib ← getLibDir (← getBuildDir)
  let mut modules : Array (String × String) := #[]
  for i in within do
    let n := env.header.moduleNames[i.toNat]!
    let path ← IO.FS.realPath (← findOLean n)
    if [`Init, `Std, `Lean].contains n.getRoot then
      unless path == modToFilePath lib n "olean" do
        throwError "unexpected core module path for {n}: {path}"
    else
      modules := modules.push (n.toString, path.toString)
  IO.println s!"Tx imports {root} {(toJson modules).compress}"

/-- The routes, dispatch tables, events and errors of `modules`, and whether `target`
    is a registered table or reaches an ABI interpreter without one. -/
def abi (env : Environment) (modules : Array ModuleIdx) (target : Name) : MetaM Unit := do
  let routes := rows Tarn.ABI.routes env modules
  let mut selectors : Array (String × Nat) := #[]
  for (_, sig) in routes do
    let .ok (sel, _, _) := Tarn.ABI.route sig | throwError "invalid signature {sig}"
    selectors := selectors.push (sig, sel)
  -- Read the selector from each table literal, independently of route inference.
  let mut registered := false
  let mut doors : Array String := #[]
  for (entry, handlers) in rows Tarn.Tx.External.tables env modules do
    -- A route names the entries for calldata that no method takes.
    let mut here : Array String := #[]
    if let some d := definition? env modules entry then
      if d.value.isAppOfArity ``Tarn.Tx.External.route 3 then
        if (d.value.getArg! 1).isAppOf ``Option.some then here := here.push "receive()"
        unless d.value.appArg!.isAppOf ``throw do here := here.push "fallback()"
    doors := doors ++ here
    if entry == target then
      if handlers.isEmpty && here.isEmpty then throwError "empty tx_dispatch table for {entry}"
      registered := true
    let some d := definition? env modules (entry ++ `methods) | throwError "missing table {entry}"
    let mut ms := d.value
    for handler in handlers do
      let some (_, sig) := routes.find? (·.1 == handler) | throwError "missing route {handler}"
      unless ms.isAppOfArity ``List.cons 3 do throwError "missing method {handler}"
      let m := ms.getArg! 1
      unless m.isAppOfArity ``Tarn.Tx.External.method 4 do throwError "invalid method {handler}"
      let sel := m.getArg! 0
      unless sel.isAppOfArity ``OfNat.ofNat 3 do throwError "invalid selector {handler}"
      let some n ← getNatValue? (sel.getArg! 1)
        | throwError "nonliteral selector {handler}"
      unless selectors.contains (sig,n) do selectors := selectors.push (sig,n)
      ms := ms.appArg!
    unless ms.isAppOf ``List.nil do throwError "extra method in {entry}"
  let mut topics : Array (String × String) := #[]
  for (signature, name) in rows Tarn.Tx.events env modules do
    let some d := definition? env modules name | throwError "unknown event topic {name}"
    let some n ← getNatValue? d.value | throwError "invalid event topic {name}"
    let hex := (String.ofList (Nat.toDigits 16 n)).toLower
    topics := topics.push (signature, String.ofList (List.replicate (64 - hex.length) '0') ++ hex)
  -- The bytes of an error have to begin with the selector that is reported.
  let mut errors : Array (String × Nat) := #[]
  for (signature, name, selector) in rows Tarn.Tx.errors env modules do
    let some d := definition? env modules name | throwError "unknown error {name}"
    let bytes := d.value.getLambdaBody
    unless bytes.isAppOfArity ``Tarn.Tx.callData 2 && (bytes.getArg! 0).isConstOf selector do
      throwError "invalid error {name}"
    let some s := definition? env modules selector | throwError "unknown error selector {selector}"
    let some n ← getNatValue? s.value | throwError "invalid error selector {selector}"
    errors := errors.push (signature,n)
  -- Raw entries can wrap other definitions. Follow the compiled constants,
  -- including aliases, so raw_entry cannot opt an ABI interpreter out.
  let mut pending := if registered || target.isAnonymous then [] else [target]
  let mut seen : NameSet := {}
  let mut usesABI := false
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if n == ``Tarn.Tx.External.dispatch || n == ``Tarn.Tx.External.route || n == ``Tarn.ABI.dispatch then
      usesABI := true
      break
    if let some (.defnInfo d) := env.find? n then
      pending := d.value.getUsedConstants.toList ++ pending
  let report := Json.mkObj [("selectors", toJson selectors), ("doors", toJson doors), ("events", toJson topics), ("errors", toJson errors),
    ("registered", toJson registered), ("uses_abi", toJson usesABI)]
  IO.println s!"Tx ABI {report.compress}"

/-- The definition of the initcode that the equation of `entry` with its
    graph puts after the code. -/
def imageOf (env : Environment) (entry : Name) : Option Expr := do
  let .thmInfo thm ← env.find? (entry ++ `stdCore) | none
  let (_,_,rhs) ← thm.type.eq?
  guard (rhs.isAppOfArity `Tarn.Tx.DAG.Entry.runWith 3 || rhs.isAppOfArity `Tarn.Tx.DAG.Entry.runBoth 3)
  return rhs.getArg! 1

/-- Check the compiled claim against `entry` of Main and the supplied bytes.
    `embedded` is the length and the bytes of what follows the checked code. -/
def claim (compiled : Environment) (main : Array ModuleIdx) (entry : Name)
    (length bytes immutables : Nat) (embedded : Nat × Nat) (creation : Option (Name × Nat × Nat)) : MetaM Unit := do
  let some fn := definition? compiled main entry
    | throwError "expected a Tx definition from Main"
  let txType := mkApp (mkConst `Tarn.Tx.Tx) (mkApp (mkConst `List [0]) (mkConst `Nat))
  unless fn.levelParams.isEmpty && Lean.Kernel.isDefEqGuarded compiled {} fn.type txType do
    throwError "expected a single Tx entry returning a list of words"
  let some (.thmInfo thm) := compiled.find? `Verified.bytecode
    | throwError "missing compiled Verified.bytecode"
  let equal := Lean.Kernel.isDefEqGuarded compiled {}
  let code := mkApp2 (mkConst `Tarn.bytesOf) (mkRawNatLit length) (mkRawNatLit bytes)
  unless equal (mkConst `Verified.code) code do throwError "different compiled Tx runtime"
  let words := mkApp (mkConst `List [0]) (mkConst `Nat)
  let append (xs ys : Expr) := mkApp3 (mkConst `List.append [0]) (mkConst `Nat) xs ys
  let image := imageOf compiled entry
  unless image.isSome == (embedded.1 != 0) do throwError "the entry and the runtime disagree on embedded initcode"
  let runtime ← match image with
    | none => pure code
    | some e => do
      let tail := mkApp2 (mkConst `Tarn.bytesOf) (mkRawNatLit embedded.1) (mkRawNatLit embedded.2)
      unless equal e tail do throwError "different embedded initcode"
      pure (append code e)
  let equation (type x y : Expr) := mkApp3 (mkConst `Eq [1]) type x y
  let expected ← withLocalDeclD `cd (mkConst `Tarn.Tx.TxCall) fun cd =>
    withLocalDeclD `pre (mkConst `Tarn.Tx.Own) fun pre => do
      let run := mkApp2 (mkConst entry) cd pre
      if immutables == 0 then
        return ← mkForallFVars #[cd, pre] (mkApp4 (mkConst `Tarn.Tx.Runs) cd pre runtime run)
      -- The account's own code is the checked bytes, any image and its words.
      let self := mkApp2 (mkConst `Nat.mod) (mkApp (mkConst `Tarn.Tx.TxCall.self) cd) (mkRawNatLit (2^160))
      let chain := mkApp (mkConst `Tarn.Call.chain) (mkApp (mkConst `Tarn.Tx.TxCall.toCall) cd)
      withLocalDeclD `data words fun data => do
        let size := equation (mkConst `Nat) (mkApp2 (mkConst `List.length [0]) (mkConst `Nat) data)
          (mkRawNatLit (32*immutables))
        let own := equation words (mkApp2 (mkConst `Tarn.Chain.codeAt) chain self) (append runtime data)
        withLocalDeclD `size size fun size => withLocalDeclD `own own fun own =>
          mkForallFVars #[data, size, cd, pre, own]
            (mkApp4 (mkConst `Tarn.Tx.Runs) cd pre (append runtime data) run)
  unless thm.levelParams.isEmpty && equal thm.type expected do
    throwError "compiled Tx theorem has the wrong kernel type"
  let deps ← withEnv compiled (collectAxioms `Verified.bytecode)
  unless deps.all (fun n => n == `propext || n == `Quot.sound) do
    throwError "unexpected Tx proof dependencies {deps}"
  IO.println s!"Verified.bytecode Tx kernel type checked {deps.toList}"
  let some (create,size,prologue) := creation | return
  -- The runtime's own bytes stand between the prologue and any arguments.
  let some fn := definition? compiled main create
    | throwError "expected a constructor from Main"
  let createType ← mkArrow words (← mkArrow words txType)
  unless fn.levelParams.isEmpty && equal fn.type createType do
    throwError "expected a constructor over its image and arguments"
  let some (.thmInfo thm) := compiled.find? `Created.bytecode
    | throwError "missing compiled Created.bytecode"
  let init := mkApp2 (mkConst `Tarn.bytesOf) (mkRawNatLit size) (mkRawNatLit prologue)
  unless equal (mkConst `Created.code) init do throwError "different compiled Tx constructor"
  let expected ← withLocalDeclD `args words fun args =>
    withLocalDeclD `cd (mkConst `Tarn.Tx.TxCall) fun cd =>
    withLocalDeclD `pre (mkConst `Tarn.Tx.Own) fun pre =>
      mkForallFVars #[args, cd, pre] (mkApp4 (mkConst `Tarn.Tx.Runs) cd pre
        (append init (append runtime args)) (mkApp4 (mkConst create) runtime args cd pre))
  unless thm.levelParams.isEmpty && equal thm.type expected do
    throwError "compiled Tx constructor theorem has the wrong kernel type"
  let deps ← withEnv compiled (collectAxioms `Created.bytecode)
  unless deps.all (fun n => n == `propext || n == `Quot.sound) do
    throwError "unexpected constructor proof dependencies {deps}"
  IO.println s!"Created.bytecode Tx kernel type checked {deps.toList}"

/-- Report on `target` as Main gives it, reading Main from `root`. -/
def main (root target : Name) (claimed : Option (Nat × Nat × Nat × (Nat × Nat) × Option (Name × Nat × Nat))) : MetaM Unit := do
  let own ← getEnv
  imports own `Tarn.Tx.Dispatch (← closure own `Tarn.Tx.Dispatch)
  let env ← load root
  -- Kernel expressions refer to declarations by name. Require the actual
  -- entry and model imports before interpreting those names in Statements.
  if claimed.isSome then
    for n in [`Main, `Tarn.Tx.Run, `Tarn.Lang, `Tarn.Tx.Machine, `Tarn.Machine] do
      unless (env.getModuleIdx? n).isSome do throwError "Statements must import {n}"
  let modules ← closure env `Main
  imports env `Main modules
  abi env modules target
  if let some (length,bytes,immutables,embedded,creation) := claimed then
    imports env root (← closure env root)
    claim env modules target length bytes immutables embedded creation

/-- Report on the tables of any one module. -/
def inspect (root : Name) : MetaM Unit := do
  let env ← load root
  abi env (← closure env root) .anonymous

end TxProbe
