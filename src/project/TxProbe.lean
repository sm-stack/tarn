/- Probe the compiled modules of a Tx project from one Lean process.
   Of Tarn only the pinned tables of the frontend are imported here. The
   project's root, Statements where there is a claim to check, is loaded once,
   as data, into an environment of its own. None of its syntax, elaborators or
   initializers can act on this file. What concerns Main is read from the modules Main
   itself reaches. The Rust caller checks what is printed.

   A module that both environments hold is mapped into memory for the first
   and copied for the second, so this file imports no more of Lean than it
   uses. It names what it does not import by plain names. -/
import Tarn.Tx.Tables
import Lean.Data.Json
import Lean.Util.CollectAxioms
import Lean.Class
import Lean.DeclarationRange

open Lean

-- @INSTANCES@
-- @APART@

namespace TxProbe

/-- What the checks below look for in the terms of a project. -/
def known : List Name := [`Tarn.Tx.External.route, `Tarn.Tx.External.dispatch, `Tarn.Tx.External.method,
  `Tarn.Tx.External.unpaid, `Tarn.ABI.dispatch, `Tarn.Tx.callData, `Tarn.Tx.logWords, `Tarn.Tx.logBytes, `Tarn.Tx.encoded,
  `Tarn.Tx.Arg.word, `Tarn.Tx.Arg.ofBytes, `Tarn.Tx.Arg.tail, `Tarn.CallArray.bytes, `Tarn.Tx.View, `Tarn.Tx.Query,
  `Tarn.Address, `Tarn.U256, `Tarn.Bytes32, `Tarn.IntN, `Tarn.Core.req]

def stop {α : Type} (why : String) : IO α := throw (.userError why)


def literal? (e : Expr) : Option Nat := e.rawNatLit? <|> e.nat?

/-- `∀ x : type, body x`, where `body` is given a name for `x` that nothing
    else has. -/
def all (x : Name) (type : Expr) (body : Expr → Expr) : Expr :=
  let v := mkFVar ⟨`TxProbe ++ x⟩
  mkForall x .default type ((body v).abstract #[v])

def load (module : Name) : IO Environment := do
  importModules #[{ module }] {}

/-- The modules that `root` reaches in the order of their import. Those that
    `loaded` does not have are read from their files. -/
partial def order (root : Name) (loaded : Name → Option (Array Import) := fun _ => none) : IO (Array Name) := do
  return (← (visit root).run ({},#[])).2.2
where
  visit (n : Name) : StateT (NameSet × Array Name) IO Unit := do
    if (← get).1.contains n then return
    modify fun (seen,order) => (seen.insert n,order)
    let direct ← match loaded n with
      | some direct => pure direct
      | none => pure (← readModuleData (← findOLean n)).1.imports
    for i in direct do visit i.module
    modify fun (seen,order) => (seen,order.push n)

/-- The modules of the frontend in the order of their import. A raw entry may
    not import them all. Of one that `env` does not have the imports are read
    from its file: an environment of its own would double the memory, and in
    that of the project a name of the project could stand against the
    library's before its imports are checked. -/
def frontend (env : Environment) : IO (Array Name) := do
  if (env.getModuleIdx? `Tarn.Tx.Dispatch).isSome then
    for n in known do
      unless env.contains n do stop s!"the frontend has no {n}"
  order `Tarn.Tx.Dispatch fun n => (env.getModuleIdx? n).map (env.header.moduleData[·.toNat]!.imports)

/-- The modules `root` reaches through the imports each one was compiled
    with, `root` among them, in the import order of `env`. -/
def closure (env : Environment) (root : Name) : IO (Array ModuleIdx) := do
  let names := env.header.moduleNames
  let mut seen := Array.replicate names.size false
  let mut pending := [root]
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    let some i := env.getModuleIdx? n | stop s!"{n} is not imported"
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

def imports (root : Name) (within : Array Name) : IO Unit := do
  -- Check core provenance here and let Rust match every other import to
  -- a scanned project file or to the same Tarn checkout as the pins.
  let lib ← getLibDir (← getBuildDir)
  let mut modules : Array (String × String) := #[]
  for n in within do
    let path ← IO.FS.realPath (← findOLean n)
    if [`Init, `Std, `Lean].contains n.getRoot then
      unless path == modToFilePath lib n "olean" do
        stop s!"unexpected core module path for {n}: {path}"
    else
      modules := modules.push (n.toString, path.toString)
  IO.println s!"Tx imports {root} {(toJson modules).compress}"

/-- Report where the modules are that `root` reaches, and load none of them. -/
def reach (root : Name) : IO Unit := do imports root (← order root)

/-- The modules to replay after Main, each with its object: those with a proof
    that this leaves out, and those that `root` reaches and Main does not, in
    the order of their import. Or why they have to be replayed as one. -/
def replays (env : Environment) (root : Name) (within main : Array ModuleIdx) : IO Unit := do
  if let some why := Apart.misnamed env within then
    stop s!"{why}. The compiler writes no such file: remove the .lake/build that it is in and run this again"
  -- A merged replay cannot check a rejected copy. Check for these
  -- first, even when a different condition would require one process.
  let owners ← match Apart.twice env `Main root with
    | .ok owners => pure owners
    | .error why => stop s!"duplicate integrity failure: {why}"
  let names := owners.map fun i => env.header.moduleNames[i.toNat]!.toString
  IO.println s!"Tx copies {(toJson names).compress}"
  if let some why := Apart.why env root then
    unless owners.isEmpty do stop s!"cannot replay independent theorem copies: {why}"
    IO.println s!"Tx replay as one: {why}"
    return
  let mut rest : Array (String × String) := #[]
  for i in within do
    if main.contains i && !owners.contains i then continue
    if env.header.moduleNames[i.toNat]! == `Main then continue
    let n := env.header.moduleNames[i.toNat]!
    -- The replay driver requires the root last, even when Statements
    -- only imports the final claim and checks its dependencies.
    if n != root && env.header.moduleData[i.toNat]!.constants.isEmpty then continue
    rest := rest.push (n.toString, (← IO.FS.realPath (← findOLean n)).toString)
  IO.println s!"Tx replay {(toJson rest).compress}"

/-- The input of a call, as a source may build it: what the name of a method
    of another contract, or of a payload, puts its selector into. -/
def payload (e : Expr) : Option Expr :=
  if e.isAppOfArity `Tarn.Tx.callData 2 || e.isAppOfArity `Tarn.Tx.forward 3 then some (e.getArg! 0) else none

/-- Each definition `f` of the project or of `Tarn.Tx.Std` that says of itself
    `f.signature` and `f.selector`, as `interface!` writes them. Every input
    that `f` builds has to begin with that selector, and so has `f.tryCall`. -/
def stubs (env : Environment) (modules : Array ModuleIdx) : IO (Array (String × String × Nat)) := do
  let mut found := #[]
  for i in modules do
    let module := env.header.moduleNames[i.toNat]!
    if [`Init, `Std, `Lean, `Tarn].contains module.getRoot && !(`Tarn.Tx.Std).isPrefixOf module then continue
    for c in env.header.moduleData[i.toNat]!.constants do
      let .defnInfo d := c | continue
      let .str f "signature" := d.name | continue
      unless d.type.isConstOf ``String do continue
      let selector := f ++ `selector
      let some s := definition? env modules selector | continue
      let .lit (.strVal signature) := d.value | stop s!"the signature of {f} is not a literal"
      let some n ← pure (literal? s.value) | stop s!"nonliteral selector {selector}"
      for g in [f, f ++ `tryCall] do
        let some b := definition? env modules g | if g == f then stop s!"no definition {f} has the selector {selector}" else continue
        unless b.value.getUsedConstants.contains selector do stop s!"{g} does not use {selector}"
        if (b.value.find? fun e => (payload e).any (!·.isConstOf selector)).isSome then
          stop s!"{g} sends another selector than {selector}"
      found := found.push (f.toString,signature,n)
  return found.qsort fun a b => a.1 < b.1

/-- The routes, dispatch tables, events and errors of `modules`, how many
    methods the table of `target` has, and whether `target` is a registered
    table or reaches an ABI interpreter without one. -/
def abi (env : Environment) (modules : Array ModuleIdx) (target : Name) : IO Unit := do
  -- Data-only imports do not run the extension's import hook.
  let routes ← Tarn.ABI.mergeRoutes #[rows Tarn.ABI.routes env modules]
  let mut selectors : Array (String × Nat) := #[]
  if target.isAnonymous then
    for (_, sig) in routes do
      let .ok (sel, _, _) := Tarn.ABI.route sig | stop s!"invalid signature {sig}"
      selectors := selectors.push (sig, sel)
  -- Read the selector from each table literal, independently of route inference.
  let mut registered := false
  let mut methods := 0
  let mut doors : Array String := #[]
  let mut raw : Array String := #[]
  for (entry, handlers) in rows Tarn.Tx.External.tables env modules do
    if !target.isAnonymous && entry != target then continue
    -- A route names the entries for calldata that no method takes.
    let mut here : Array String := #[]
    if let some d := definition? env modules entry then
      if d.value.isAppOfArity `Tarn.Tx.External.route 3 then
        if (d.value.getArg! 1).isAppOf ``Option.some then here := here.push "receive()"
        unless d.value.appArg!.isAppOf ``throw do here := here.push "fallback()"
    doors := doors ++ here
    if entry == target then
      if handlers.isEmpty && here.isEmpty then stop s!"empty contract table for {entry}"
      registered := true
      methods := handlers.size
    let some d := definition? env modules (entry ++ `methods) | stop s!"missing table {entry}"
    let mut ms := Instances.written d.value
    for handler in handlers do
      let some (_, sig) := routes.find? (·.1 == handler) | stop s!"missing route {handler}"
      unless ms.isAppOfArity ``List.cons 3 do stop s!"missing method {handler}"
      let m := ms.getArg! 1
      unless m.isAppOfArity `Tarn.Tx.External.method 4 do stop s!"invalid method {handler}"
      let sel := m.getArg! 0
      unless sel.isAppOfArity ``OfNat.ofNat 3 do stop s!"invalid selector {handler}"
      let some n ← pure (literal? (sel.getArg! 1))
        | stop s!"nonliteral selector {handler}"
      unless selectors.contains (sig,n) do selectors := selectors.push (sig,n)
      -- The table decodes nothing of what the signature has.
      let .ok (inputs,_) := Tarn.ABI.types sig | stop s!"invalid signature {sig}"
      if (m.getArg! 2).isAppOf ``List.nil && !inputs.isEmpty && !raw.contains sig then raw := raw.push sig
      ms := Instances.written ms.appArg!
    unless ms.isAppOf ``List.nil do stop s!"extra method in {entry}"
  let mut topics : Array (String × String) := #[]
  for (signature, name) in rows Tarn.Tx.events env modules do
    let some d := definition? env modules name | stop s!"unknown event topic {name}"
    let some n ← pure (literal? d.value) | stop s!"invalid event topic {name}"
    let hex := (String.ofList (Nat.toDigits 16 n)).toLower
    topics := topics.push (signature, String.ofList (List.replicate (64 - hex.length) '0') ++ hex)
  -- The bytes of an error have to begin with the selector that is reported.
  let mut errors : Array (String × Nat) := #[]
  for (signature, name, selector) in rows Tarn.Tx.errors env modules do
    let some d := definition? env modules name | stop s!"unknown error {name}"
    let bytes := d.value.getLambdaBody
    unless bytes.isAppOfArity `Tarn.errorPayload 2 && (bytes.getArg! 0).isConstOf selector do
      stop s!"invalid error {name}"
    let some s := definition? env modules selector | stop s!"unknown error selector {selector}"
    let some n ← pure (literal? s.value) | stop s!"invalid error selector {selector}"
    errors := errors.push (signature,n)
  let calls ← stubs env modules
  -- Raw entries can wrap other definitions. Follow the compiled constants,
  -- including aliases, so a direct entry cannot opt an ABI interpreter out.
  let mut pending := if registered || target.isAnonymous then [] else [target]
  let mut seen : NameSet := {}
  let mut usesABI := false
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if n == `Tarn.Tx.External.dispatch || n == `Tarn.Tx.External.route || n == `Tarn.ABI.dispatch then
      usesABI := true
      break
    if let some (.defnInfo d) := env.find? n then
      pending := d.value.getUsedConstants.toList ++ pending
  let report := Json.mkObj [("selectors", toJson selectors), ("raw", toJson raw), ("doors", toJson doors), ("events", toJson topics), ("errors", toJson errors),
    ("calls", toJson calls), ("methods", toJson methods), ("registered", toJson registered), ("uses_abi", toJson usesABI)]
  IO.println s!"Tx ABI {report.compress}"

/-- `name` as a source writes it, if that takes no «». Lean never escapes some
    names, such as one with a dagger, so the letters are checked too. -/
def plain? (name : Name) : Option String :=
  let text := name.toString (escape := false)
  if name.toString == text && text.all (fun c => isIdRest c || c == '.') then some text else none

/-- The definition of the initcode that the equation of `entry` with its
    graph puts after the code. -/
def imageOf (env : Environment) (entry : Name) : Option Expr := do
  let .thmInfo thm ← env.find? (entry ++ `stdCore) | none
  guard (thm.type.isAppOfArity ``Eq 3)
  let rhs := thm.type.appArg!
  guard (rhs.isAppOfArity `Tarn.Tx.DAG.Entry.runWith 3 || rhs.isAppOfArity `Tarn.Tx.DAG.Entry.runBoth 3)
  return rhs.getArg! 1

/-- The codes that a router calls: the namespace of their theorem and, for each
    facet, its address, the hash of its code, and the length and bytes of it. -/
-- Only closed packed calls have a prefix. Rust derives the maximum
-- from the deployed transfer sites, independently of the certificate.
abbrev Bundle := Name × List (Nat × Nat × Nat × Nat) × Option Nat

/-- The body of a constructor and the types and the names of its arguments,
    where `create` is what `tx_constructor` writes: it refuses value, takes the
    words in order, passes them to one function and deploys the image. Nothing
    for any other. -/
def shape? (env : Environment) (create : DefinitionVal) : Option (Name × Array (String × String)) := do
  let .lam _ _ (.lam _ _ body _) _ := create.value | none
  guard (body.isAppOfArity `Tarn.Tx.Constructor.unpaid 1)
  let mut e := body.appArg!
  let mut types := #[]
  repeat
    let some type := [(`Tarn.Tx.Constructor.word, "uint256"), (`Tarn.Tx.Constructor.addr, "address"),
      (`Tarn.Tx.Constructor.flag, "bool")].lookup e.getAppFn.constName | break
    guard (e.getAppNumArgs == 3 && e.getArg! 0 == .bvar types.size && (e.getArg! 1).nat? == some types.size)
    let .lam _ _ rest _ := e.appArg! | none
    types := types.push type
    e := rest
  let n := types.size
  guard (e.isAppOfArity ``Bind.bind 6)
  let call := e.getArg! 4
  let .const construct _ := call.getAppFn | none
  guard (call.getAppArgs == (Array.range n).map fun i => .bvar (n-1-i))
  -- The continuation is `deploy image`, or `fun _ => deploy image []`.
  let image (e : Expr) (i : Nat) := e.getAppFn.isConstOf `Tarn.Tx.deploy && e.getArg! 0 == .bvar i
  match e.appArg! with
  | .lam _ _ b _ => guard (b.getAppNumArgs == 2 && image b (n+2) && b.appArg!.isAppOf ``List.nil)
  | f => guard (f.getAppNumArgs == 1 && image f (n+1))
  let mut type := (← env.find? construct).type
  let mut names := #[]
  while type.isForall do
    names := names.push (match type.bindingName!.eraseMacroScopes with | .str _ s => s | _ => "")
    type := type.bindingBody!
  guard (names.size == n)
  return (construct, types.zip names)

def arguments? (env : Environment) (create : DefinitionVal) : Option (Array (String × String)) :=
  (shape? env create).map (·.2)

/-- The constructor `create` of Main, which `tx_constructor` wrote, with a test
    before its body for each of `pins`, an address and the hash of its code:
    EXTCODEHASH of the address is that hash, or it reverts with no data. -/
def guarded (env : Environment) (create : DefinitionVal) (pins : List (Nat × Nat)) : Option Expr := do
  let (construct, _) ← shape? env create
  -- `callValue >>= fun v => req (decide (v = 0)) [] >>= fun _ => k`: the
  -- monad and the test as the library has them.
  let .defnInfo unpaid ← env.find? `Tarn.Tx.Constructor.unpaid | none
  let first := unpaid.value.getLambdaBody
  guard (first.isAppOfArity ``Bind.bind 6 && first.appArg!.isLambda)
  let second := first.appArg!.bindingBody!
  guard (second.isAppOfArity ``Bind.bind 6)
  let req := second.getArg! 4
  guard (req.isAppOf `Tarn.Core.req)
  let at_ ← req.getAppArgs.findIdx? (·.isAppOfArity ``Decidable.decide 2)
  let nat := mkConst ``Nat
  let bind (α β x f : Expr) := mkAppN first.getAppFn #[first.getArg! 0, first.getArg! 1, α, β, x, f]
  let test (β : Expr) (rest : Expr) : Nat × Nat → Expr := fun (address, hash) =>
    let is := mkApp3 (mkConst ``Eq [1]) nat (.bvar 0) (mkRawNatLit hash)
    let is := mkApp2 (mkConst ``Decidable.decide) is (mkApp2 (mkConst ``instDecidableEqNat) (.bvar 0) (mkRawNatLit hash))
    let checked := mkAppN req.getAppFn (req.getAppArgs.set! at_ is)
    bind nat β (mkApp (mkConst `Tarn.Tx.codeHash) (mkRawNatLit address)) <|
      .lam `h nat (bind (mkConst ``Unit) β checked (.lam `u (mkConst ``Unit) (rest.liftLooseBVars 0 2) .default)) .default
  let rec body (type : Expr) (n : Nat) : Option Expr := do
    if let .forallE x t b i := type then return .lam x t (← body b (n+1)) i
    guard (type.isAppOfArity `Tarn.Tx.Tx 1)
    let call := mkAppN (mkConst construct) ((Array.range n).map fun i => .bvar (n-1-i))
    return pins.foldr (fun pin rest => test type.appArg! rest pin) call
  let guarded ← body (← env.find? construct).type 0
  return create.value.replace fun e => if e.isConstOf construct then some guarded else none

/-- Check the compiled claim against `entry` of Main and the supplied bytes.
    `embedded` is the length and the bytes of what follows the checked code. Of
    a `bundle` the code is the router's, and the claim says what it does with
    its facets. -/
def claim (compiled : Environment) (main : Array ModuleIdx) (entry : Name)
    (length bytes immutables : Nat) (embedded : Nat × Nat) (creation : Option (Name × Nat × Nat)) (bundle : Option Bundle) : IO Unit := do
  let some fn := definition? compiled main entry
    | stop "expected a Tx definition from Main"
  let txType := mkApp (mkConst `Tarn.Tx.Tx) (mkApp (mkConst `List [0]) (mkConst `Nat))
  unless fn.levelParams.isEmpty && Lean.Kernel.isDefEqGuarded compiled {} fn.type txType do
    stop "expected a single Tx entry returning a list of words"
  if let some (space, _, some _) := bundle then
    unless space == `Verified && immutables == 0 && embedded.1 == 0 && creation.isNone do
      stop "expected a raw packed runtime without creation or embedded data"
  let claimed := (bundle.map (·.1 ++ `bytecode)).getD `Verified.bytecode
  let some (.thmInfo thm) := compiled.find? claimed
    | stop s!"missing compiled {claimed}"
  let equal := Lean.Kernel.isDefEqGuarded compiled {}
  let code := mkApp2 (mkConst `Tarn.bytesOf) (mkRawNatLit length) (mkRawNatLit bytes)
  -- The type below has the bytes of a router, whatever its module calls them.
  let router := bundle.any (·.2.2.isNone)
  unless router || equal (mkConst `Verified.code) code do stop "different compiled Tx runtime"
  let words := mkApp (mkConst `List [0]) (mkConst `Nat)
  let append (xs ys : Expr) := mkApp3 (mkConst `List.append [0]) (mkConst `Nat) xs ys
  let image := imageOf compiled entry
  unless image.isSome == (embedded.1 != 0) do stop "the entry and the runtime disagree on embedded initcode"
  let runtime ← match image with
    | none => pure code
    | some e => do
      let tail := mkApp2 (mkConst `Tarn.bytesOf) (mkRawNatLit embedded.1) (mkRawNatLit embedded.2)
      unless equal e tail do stop "different embedded initcode"
      pure (append code e)
  let tail ← image.mapM fun e => do
    let some name := e.constName? | stop "the embedded initcode is not a definition"
    let some text := plain? name
      | stop s!"the embedded initcode {name} needs a name that Lean reads without «»"
    pure text
  let equation (type x y : Expr) := mkApp3 (mkConst `Eq [1]) type x y
  let runs (cd pre codes run : Expr) := mkApp4 (mkConst `Tarn.Tx.Runs) cd pre codes run
  let call := mkConst `Tarn.Tx.TxCall
  let own := mkConst `Tarn.Tx.Own
  let codeIs (cd at_ code : Expr) :=
    let chain := mkApp (mkConst `Tarn.Call.chain) (mkApp (mkConst `Tarn.Tx.TxCall.toCall) cd)
    equation words (mkApp2 (mkConst `Tarn.Chain.codeAt) chain at_) code
  -- Calldata as a real call has it, the router with its words, and each facet.
  let split (facets : List (Nat × Nat × Nat × Nat)) (data : Option Expr) := all `cd call fun cd => all `pre own fun pre =>
    all `real (mkApp (mkConst `Tarn.Tx.TxCall.Padded) cd) fun _ =>
      let installed := (data.map (append runtime)).getD runtime
      let result := mkApp4 (mkConst `Tarn.EVM.RunsBundle) cd pre installed (mkApp2 (mkConst entry) cd pre)
      let known := facets.zipIdx.foldr (init := result) fun ((at_, _, length, bytes), i) rest =>
        all (.mkSimple s!"at{i}") (codeIs cd (mkRawNatLit at_) (mkApp2 (mkConst `Tarn.bytesOf) (mkRawNatLit length) (mkRawNatLit bytes))) fun _ => rest
      if data.isNone then known else
        all `own (codeIs cd (mkApp2 (mkConst `Nat.mod) (mkApp (mkConst `Tarn.Tx.TxCall.self) cd) (mkRawNatLit (2^160))) installed) fun _ => known
  let sized (data : Expr) := equation (mkConst `Nat) (mkApp2 (mkConst `List.length [0]) (mkConst `Nat) data) (mkRawNatLit (32*immutables))
  let expected := if let some (_, accounts, some largest) := bundle then
      all `cd call fun cd => all `pre own fun pre =>
      all `real (mkApp (mkConst `Tarn.Tx.TxCall.Padded) cd) fun _ =>
        let size := mkApp (mkConst `Tarn.Call.size) (mkApp (mkConst `Tarn.Tx.TxCall.toCall) cd)
        let total := mkApp2 (mkConst `Nat.add) size (mkRawNatLit largest)
        all `room (mkApp2 (mkConst `Nat.lt) total (mkRawNatLit (2^256))) fun _ =>
          let result := runs cd pre runtime (mkApp2 (mkConst entry) cd pre)
          accounts.zipIdx.foldr (init := result) fun ((at_, _, length, bytes), i) rest =>
            let data := mkApp2 (mkConst `Tarn.bytesOf) (mkRawNatLit length) (mkRawNatLit bytes)
            all (.mkSimple s!"at{i}") (codeIs cd (mkRawNatLit at_) data) fun _ => rest
    else if let some (_, facets, none) := bundle then
      if immutables == 0 then split facets none else all `data words fun data => all `size (sized data) fun _ => split facets data
    else if immutables == 0 then
      all `cd call fun cd => all `pre own fun pre => runs cd pre runtime (mkApp2 (mkConst entry) cd pre)
    else
      -- The account's own code is the checked bytes, any image and its words.
      all `data words fun data =>
      all `size (sized data) fun _ =>
      all `cd call fun cd => all `pre own fun pre =>
        let self := mkApp2 (mkConst `Nat.mod) (mkApp (mkConst `Tarn.Tx.TxCall.self) cd) (mkRawNatLit (2^160))
        let installed := append runtime data
        all `own (codeIs cd self installed) fun _ =>
          runs cd pre installed (mkApp2 (mkConst entry) cd pre)
  unless thm.levelParams.isEmpty && equal thm.type expected do
    let what := match bundle with
      | some (_,_,some _) => "packed Tx theorem"
      | some _ => "theorem of the router and its facets"
      | none => "Tx theorem"
    stop s!"compiled {what} has the wrong kernel type"
  let deps := Apart.axiomsOf compiled claimed
  unless deps.all (fun n => n == `propext || n == `Quot.sound) do
    stop s!"unexpected Tx proof dependencies {deps}"
  IO.println s!"{claimed} Tx kernel type checked {deps.toList}"
  IO.println s!"Tx statement {(Json.mkObj [("image", toJson tail), ("immutables", toJson immutables)]).compress}"
  let some (create,size,prologue) := creation | return
  -- The runtime's own bytes stand between the prologue and any arguments.
  let some fn := definition? compiled main create
    | stop "expected a constructor from Main"
  let createType := all `image words fun _ => all `args words fun _ => txType
  unless fn.levelParams.isEmpty && equal fn.type createType do
    stop "expected a constructor over its image and arguments"
  let create ← match bundle with
    | none => pure create
    | some (space, facets, _) => do
      let some guarded := guarded compiled fn (facets.map fun (at_, hash, _) => (at_, hash))
        | stop "the constructor of a router has to come from tx_constructor"
      unless (compiled.find? (space ++ `create)).any (·.levelParams.isEmpty) && equal (mkConst (space ++ `create)) guarded do
        stop s!"{space ++ `create} is not the constructor of Main after a test of each facet"
      pure (space ++ `create)
  let some (.thmInfo thm) := compiled.find? `Created.bytecode
    | stop "missing compiled Created.bytecode"
  let init := mkApp2 (mkConst `Tarn.bytesOf) (mkRawNatLit size) (mkRawNatLit prologue)
  unless equal (mkConst `Created.code) init do stop "different compiled Tx constructor"
  let expected := all `args words fun args => all `cd call fun cd => all `pre own fun pre =>
    runs cd pre (append init (append runtime args)) (mkApp4 (mkConst create) runtime args cd pre)
  unless thm.levelParams.isEmpty && equal thm.type expected do
    stop "compiled Tx constructor theorem has the wrong kernel type"
  let deps := Apart.axiomsOf compiled `Created.bytecode
  unless deps.all (fun n => n == `propext || n == `Quot.sound) do
    stop s!"unexpected constructor proof dependencies {deps}"
  IO.println s!"Created.bytecode Tx kernel type checked {deps.toList}"

/-- Where the project declares each `X.layout` that is a text, as `storage!`
    does: the name, the module and the first line and column. -/
def layouts (env : Environment) (modules : Array ModuleIdx) : IO (Array Json) := do
  let mut found := #[]
  for i in modules do
    let module := env.header.moduleNames[i.toNat]!
    if [`Init, `Std, `Lean, `Tarn].contains module.getRoot then continue
    let ranges := PersistentEnvExtension.getModuleEntries declRangeExt.toPersistentEnvExtension env i
    for c in env.header.moduleData[i.toNat]!.constants do
      let .defnInfo d := c | continue
      unless d.name matches .str _ "layout" && d.type.isConstOf ``String do continue
      let some (_,at_) := ranges.find? (·.1 == d.name) | stop s!"{d.name} has no place in a source"
      found := found.push <| Json.mkObj [("name", toJson d.name.toString), ("module", toJson module.toString),
        ("line", toJson at_.range.pos.line), ("column", toJson at_.range.pos.column)]
  return found

/-- What `layoutLocked` of Statements says of the storage of a contract: the
    name of the layout and its text, with every layout that Main and what it
    imports declare. Those modules were compiled from the sources that were
    scanned. The caller compares the text with the file and reads the
    declarations. -/
def lock (env : Environment) (main : Array ModuleIdx) : IO Unit := do
  let some i := env.getModuleIdx? `Statements | stop "Statements is not imported"
  -- In any namespace, and once: the source reads one file.
  let found := env.header.moduleData[i.toNat]!.constants.filterMap fun
    | .thmInfo thm => if thm.name matches .str _ "layoutLocked" then some thm else none
    | _ => none
  let #[thm] := found | stop s!"the compiled Statements has {found.size} theorems layoutLocked, not one"
  let wrong := "layoutLocked does not say that a layout is a text"
  unless thm.levelParams.isEmpty && thm.type.isAppOfArity ``Eq 3 && (thm.type.getArg! 0).isConstOf ``String do stop wrong
  let .const name [] := thm.type.getArg! 1 | stop wrong
  let .lit (.strVal text) := thm.type.appArg! | stop wrong
  let some d := definition? env main name | stop s!"{name} is not declared in Main or what it imports"
  unless d.type.isConstOf ``String && d.value == .lit (.strVal text) do stop s!"layoutLocked has another text than {name}"
  let report := Json.mkObj [("name", toJson name.toString), ("text", toJson text), ("declared", Json.arr (← layouts env main))]
  IO.println s!"Tx layout {report.compress}"

/-- The constants that the definitions of `roots` use, directly or not. A
    definition of Lean or of Tarn uses none of a project. -/
def reached (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut pending := roots
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdxFor? n | continue
    if [`Init, `Std, `Lean, `Tarn].contains env.header.moduleNames[i.toNat]!.getRoot then continue
    if let some (.defnInfo d) := env.find? n then
      pending := d.value.getUsedConstants.toList ++ pending
  return seen

partial def elements (list : Expr) : List Expr :=
  match Instances.written list with
  | .app (.app (.app (.const ``List.cons _) _) x) rest => x :: elements rest
  | _ => []

/-- The names of the parameters of `f`, a function or its type. One that is
    written `_` has none. -/
def parameters (f : Expr) : List String :=
  match f with
  | .lam x _ b _ | .forallE x _ b _ =>
    (match x with | .str _ s => if x.hasMacroScopes then "" else s | _ => "") :: parameters b
  | _ => []

/-- A struct of an argument: its name, and the name and ABI type of each
    member. They come from its constructor and from no table of the frontend. -/
abbrev Struct := String × List (String × String)

/-- The struct that `type` is, if all its members are words of the ABI. -/
def struct? (env : Environment) (type : Expr) : Option Struct := do
  let .const name [] := type | none
  let some (.inductInfo info) := env.find? name | none
  let [make] := info.ctors | none
  let word (t : Expr) : Option String := do
    if t.isAppOfArity `Tarn.IntN 1 then return s!"int{← t.appArg!.nat?}"
    [(`Tarn.Address,"address"),(``Bool,"bool"),(`Tarn.U256,"uint256"),(`Tarn.Bytes32,"bytes32")].lookup (← t.constName?)
  let rec members : Expr → Option (List (String × String))
    | .forallE x t b _ => do
      let ty ← word t
      return ((match x.eraseMacroScopes with | .str _ s => s | _ => ""),ty) :: (← members b)
    | _ => some []
  let found ← members (← env.find? make).type
  guard !found.isEmpty
  return (match name with | .str _ s => s | _ => "",found)

/-- The types of the parameters of `f`. -/
def types : Expr → List Expr
  | .lam _ t b _ | .forallE _ t b _ => t :: types b
  | _ => []

/-- The struct of each parameter of `f` that has one. -/
def structs (env : Environment) (f : Expr) : List (Option Struct) := (types f).map (struct? env)

/-- The struct whose members are the tuple `ty` of `AbiType`, with `[]` for an
    array of them. -/
def tuple? (ty : Expr) : Option (Name × String) := do
  let list := ty.isAppOfArity `SolidityABI.AbiType.dynArray 1
  let ty := if list then ty.appArg! else ty
  guard (ty.isAppOfArity `SolidityABI.AbiType.tuple 1)
  let .str name "abi" ← ty.appArg!.constName? | none
  return (name,if list then "[]" else "")

/-- The same for the type of a parameter that is a place. -/
def place? (env : Environment) (type : Expr) : Option (Name × String) := do
  let type := match type.constName?.bind env.find? with | some (.defnInfo d) => d.value | _ => type
  if type.isAppOfArity `Tarn.Tx.Places 1 then
    let .str name "abi" ← type.appArg!.constName? | none
    return (name,"[]")
  guard (type.isAppOfArity `Tarn.Tx.Place 1)
  tuple? type.appArg!

/-- A type of a member as a signature has it. That of a struct is `struct` and
    its name in Lean. -/
partial def typeText? (ty : Expr) : Option String := do
  if let some (of, suffix) := tuple? ty then return s!"struct {of}{suffix}"
  let .const (.str `SolidityABI.AbiType kind) _ := ty.getAppFn | none
  match kind with
  | "dynArray" => return s!"{← typeText? ty.appArg!}[]"
  | "uint" | "int" => return s!"{kind}{← literal? ty.appArg!}"
  | "fixedBytes" => return s!"bytes{← literal? ty.appArg!}"
  | _ => guard ty.isConst; return kind

/-- The struct called `name`, and those that its members are of. The name of
    member `k` is that of the first definition under `name` that reads the
    place of member `k` and nothing else. -/
partial def placed (env : Environment) (modules : Array ModuleIdx) (name : Name) : Option (List (Name × Struct)) := do
  let types := elements (← definition? env modules (name ++ `abi)).value
  let at_ ← env.getModuleIdxFor? (name ++ `abi)
  let ranges := PersistentEnvExtension.getModuleEntries declRangeExt.toPersistentEnvExtension env at_
  let reads : List (Nat × Nat × String) := env.header.moduleData[at_.toNat]!.constants.toList.filterMap fun c => do
    let .defnInfo d := c | none
    let .str of member := (match d.name with | .str n "getAt" => n | n => n) | none
    guard (of == name)
    let .lam _ _ body _ := d.value | none
    let read := if body.isAppOfArity ``Bind.bind 6 then body.getArg! 4 else body
    guard (read.isAppOfArity `Tarn.Tx.Place.member 3 && (read.getArg! 1).isBVar)
    return (← literal? read.appArg!, (← ranges.find? (·.1 == d.name)).2.range.pos.line, member)
  let mut inner := []
  let mut found := []
  for ty in types, k in [0:types.length] do
    let all := reads.filter (·.1 == k)
    let first ← (all.map (·.2.1)).min?
    let (_, _, member) ← all.find? (·.2.1 == first)
    if let some (of, _) := tuple? ty then inner := inner ++ (← placed env modules of)
    found := found ++ [(member, ← typeText? ty)]
  return (name, (match name with | .str _ s => s | _ => "", found)) :: inner

/-- What an `emit` writes, after the tests that a narrow number, the length of
    an array and its elements fit. What is read of an argument stands there as
    the term that reads it, and its bytes as the argument that they are of. -/
partial def logs (e : Expr) : Expr :=
  if e.isAppOfArity ``Bind.bind 6 && e.appArg!.isLambda then
    let first := e.getArg! 4
    let rest := e.appArg!.bindingBody!
    if first.isAppOf `Tarn.Core.req || first.isAppOf ``ForIn.forIn then logs (rest.instantiate1 (mkConst ``Unit.unit))
    else if first.isAppOf ``liftM then
      let read := first.appArg!
      logs (rest.instantiate1 (if read.isAppOfArity `Tarn.CallArray.bytes 1 then read.appArg! else read))
    else e
  else e

/-- Which parameters of an `emit` are topics: those under the topic list and
    not under the data. Each has to have one word or one tail, or a word for
    each member of its struct, in the order declared. -/
def indexed? (emit : Expr) (tuples : List (Option Struct)) : Option (List Bool) := do
  let n := emit.getNumHeadLambdas
  let body := logs emit.getLambdaBody
  guard (body.isAppOfArity `Tarn.Tx.logWords 2 || body.isAppOfArity `Tarn.Tx.logBytes 2)
  let written ← if body.isAppOf `Tarn.Tx.logWords then some (elements body.appArg!) else do
    guard (body.appArg!.isAppOfArity `Tarn.Tx.encoded 1)
    let args := elements body.appArg!.appArg!
    guard (args.all fun a => (`Tarn.Tx.Arg).isPrefixOf (a.getAppFn.constName?.getD .anonymous))
    pure args
  let position (e : Expr) := match (List.range n).filter fun i => e.hasLooseBVar (n-1-i) with
    | [i] => some i
    | _ => none
  let topics ← (elements (body.getArg! 0)).tail.mapM position
  -- The member is the one projection of the parameter itself.
  let member (e : Expr) : Option String := do
    let some (.str _ field) := (← e.find? fun t => t.getAppNumArgs == 1 && t.appArg!.isBVar).getAppFn.constName? | none
    return field
  let data ← written.mapM fun e => do
    let i ← position e
    let field ← if (tuples[i]?.bind id).isSome then some <$> member e else some none
    return (i,field)
  let flags := (List.range n).map topics.contains
  guard (topics == (List.range n).filter topics.contains)
  guard (topics.all fun i => (tuples[i]?.bind id).isNone)
  guard (data == ((List.range n).filter fun i => !topics.contains i).flatMap fun i => match tuples[i]?.bind id with
    | some (_,members) => members.map fun m => (i,some m.1)
    | none => [(i,none)])
  return flags


/-- What a Solidity interface of `entry` declares beyond the report of `abi`:
    the methods of its own table with their mutability, the events and errors
    that it or `create` can reach, and the arguments of `create`. -/
def solidity (env : Environment) (modules : Array ModuleIdx) (entry : Name) (create : Option Name) : IO Unit := do
  let some (_, handlers) := (rows Tarn.Tx.External.tables env modules).find? (·.1 == entry)
    | stop s!"entry {entry} has no contract table to export"
  let some d := definition? env modules entry | stop s!"unknown entry {entry}"
  let some table := definition? env modules (entry ++ `methods) | stop s!"missing table {entry}"
  let mut functions : Array (String × Nat × String × List (String × Option Struct)) := #[]
  let mut places : List (Name × Struct) := []
  -- The struct of each parameter of `f`, also of one that is a place, with the
  -- structs that places are of.
  let inputs (f : Expr) (of : Name) : IO (List (Option Struct) × List (Name × Struct)) := do
    let mut (tuples, inner) := ([], [])
    for type in types f, word in structs env f do
      let some (name, suffix) := place? env type | tuples := tuples ++ [word]
      let some all := placed env modules name | stop s!"cannot tell the members of {name} in {of}"
      inner := inner ++ all
      tuples := tuples ++ [all.head?.map fun (_, short, members) => (short ++ suffix, members)]
    return (tuples, inner)
  let join (places more : List (Name × Struct)) := more.foldl (fun all p => if all.any (·.1 == p.1) then all else all ++ [p]) places
  for handler in handlers, m in elements table.value do
    let some (_, sig) := (rows Tarn.ABI.routes env modules).find? (·.1 == handler) | stop s!"missing route {handler}"
    let some sel ← pure (literal? ((m.getArg! 0).getArg! 1)) | stop s!"nonliteral selector {handler}"
    let some h := env.find? handler | stop s!"unknown handler {handler}"
    let result := h.type.getForallBody
    -- The table says what the code does with value. A payable View has to
    -- be payable: Solidity sends no value to a view function.
    let mutability ← match (m.getArg! 1).constName with
      | ``true => pure "payable"
      | ``false => pure (if result.isAppOf `Tarn.Surface.Pure then "pure" else if result.isAppOf `Tarn.Tx.View || result.isAppOf `Tarn.Tx.Query then "view" else "nonpayable")
      | _ => stop s!"invalid method {handler}"
    let (tuples, inner) ← inputs h.type handler
    places := join places inner
    functions := functions.push (sig, sel, mutability, (parameters h.type).zip tuples)
  let mut doors : Array (String × String) := #[]
  if d.value.isAppOfArity `Tarn.Tx.External.route 3 then
    if (d.value.getArg! 1).isAppOf ``Option.some then doors := doors.push ("receive", "payable")
    let miss := d.value.appArg!
    unless miss.isAppOf ``throw do
      doors := doors.push ("fallback", if miss.isAppOf `Tarn.Tx.External.unpaid then "nonpayable" else "payable")
  let used := reached env (entry :: create.toList)
  let mut events : Array (String × List (String × Bool × Option Struct)) := #[]
  for (sig, topic) in rows Tarn.Tx.events env modules do
    unless used.contains topic do continue
    let some emit := definition? env modules (topic.getPrefix ++ `emit) | stop s!"missing emit of {topic}"
    let (tuples, inner) ← inputs emit.value topic.getPrefix
    places := join places inner
    let some flags := indexed? emit.value (structs env emit.value) | stop s!"cannot tell the indexed parameters of {topic.getPrefix}"
    events := events.push (sig, (parameters emit.value).zip (flags.zip tuples))
  let errors ← (rows Tarn.Tx.errors env modules).filterMapM fun (sig, name, _) => do
    unless used.contains name do return none
    let some d := definition? env modules name | stop s!"unknown error {name}"
    return some (sig, (parameters d.value).zip (structs env d.value))
  let constructor := do arguments? env (← definition? env modules (← create))
  let report := Json.mkObj [("functions", toJson functions), ("doors", toJson doors), ("events", toJson events),
    ("places", toJson (places.map fun (name, of) => (name.toString, of))),
    ("errors", toJson errors), ("arguments", toJson constructor)]
  IO.println s!"Tx interface {report.compress}"

/-- Report on `target` as Main gives it, reading Main from `root`. An export
    also needs what `solidity` says, and with `locked` what `lock` does. -/
def main (root target : Name) (claimed : Option (Nat × Nat × Nat × (Nat × Nat) × Option (Name × Nat × Nat) × Option Bundle))
    (exported locked returning := false) : IO Unit := do
  let env ← load root
  let names (modules : Array ModuleIdx) := modules.map (env.header.moduleNames[·.toNat]!)
  imports `Tarn.Tx.Dispatch (← frontend env)
  let within ← closure env root
  for i in within do
    if (env.header.moduleData[i.toNat]!.constNames.any fun n => Name.isPrefixOf `Verified.Tarn n) then
      stop "reserved Verified.Tarn namespace shadows the audit claim"
  -- Kernel expressions refer to declarations by name. Require the actual
  -- entry and model imports before interpreting those names in Statements.
  if let some (_,_,_,_,creation,bundle) := claimed then
    -- `guarded` names what the constructor of a router is made of.
    let more := match bundle with
      | none => []
      | some (_,_,some _) => if returning then [`Tarn.Tx.Procedure, `Tarn.Tx.Segments] else [`Tarn.Tx.PageSegments]
      | some _ => `Tarn.Tx.Bundle :: if creation.isSome then [`Tarn.Tx.Constructor] else []
    for n in [`Main, `Tarn.Tx.Run, `Tarn.Tx.Tree, `Tarn.Lang, `Tarn.Machine] ++ more do
      unless (env.getModuleIdx? n).any within.contains do stop s!"Statements must import {n}"
  let modules ← closure env `Main
  imports `Main (names modules)
  abi env modules target
  if let some (length,bytes,immutables,embedded,creation,bundle) := claimed then
    imports root (names within)
    replays env root within modules
    claim env modules target length bytes immutables embedded creation bundle
    if exported then solidity env modules target (creation.map (·.1))
    if locked then lock env modules
  -- Last, since nothing above may depend on an instance of the project.
  Instances.check env

/-- Report on the selected entry, or all tables for an explicit module query. -/
def inspect (root : Name) (target := Name.anonymous) : IO Unit := do
  let env ← load root
  abi env (← closure env root) target

def «interface» (target : Name) (create : Option Name) : IO Unit := do
  let env ← load `Main
  let modules ← closure env `Main
  abi env modules target
  solidity env modules target create

end TxProbe
