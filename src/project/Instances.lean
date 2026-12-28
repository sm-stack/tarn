/-! ### Instances over types of a library

`a + b` over `U256` means what the instance that the elaborator found says.
A project may declare instances for its own types and for its own classes.
One of a class of Lean or Tarn over their types alone could change what the
same source means, so none is taken. The compiled constants are asked, not the
source, so `local`, `scoped`, an alias of the type and a value that a term
builds for itself count too.

An instance that is a proof, or decides a proposition, cannot lie and may stand.
So may a `CallCtx` or `ChainCtx` that holds the call of the audited entry. The
dispatcher makes one for each method that asks for it: see `Doors`. -/
namespace Instances
open Lean

/-- What the project declares: its modules, inductive types and classes. -/
structure Project where
  env : Environment
  modules : Array Nat
  types : NameSet
  classes : NameSet

def library (n : Name) : Bool := [`Init, `Std, `Lean, `Tarn].contains n.getRoot

def Project.of (env : Environment) : Project := Id.run do
  let names := env.header.moduleNames
  let modules := (Array.range names.size).filter fun i => !library names[i]!
  let mut types := {}
  for i in modules do
    for c in env.header.moduleData[i]!.constants do
      if let .inductInfo d := c then types := types.insert d.name
  let mut classes := {}
  for i in [:names.size] do
    for entry in PersistentEnvExtension.getModuleEntries classExtension env i do
      classes := classes.insert entry.name
  return ⟨env,modules,types,classes⟩

/-- Stands for every bound variable of a term that is looked into. -/
def any : FVarId := ⟨`Instances.any⟩

/-- Stands for what a constructor holds in a value that is not known. -/
def field : FVarId := ⟨`Instances.field⟩

def Project.whnf (p : Project) (e : Expr) : Option Expr :=
  let closed := e.instantiate (Array.replicate e.looseBVarRange (mkFVar any))
  let ctx := (LocalContext.empty.mkLocalDecl any `any (mkSort .zero)).mkLocalDecl field `field (mkSort .zero)
  (Kernel.whnf p.env ctx closed).toOption

/-- What `e` is for each constructor of the value that a `match` in it waits
    for: `ite`, `casesOn` and matchers are all recursors to the kernel. -/
partial def Project.branches? (p : Project) (e : Expr) : Option (List Expr) := do
  if let .proj s i of := e.getAppFn then
    return (← p.branches? (← p.whnf of)).map fun b => mkAppN (.proj s i b) e.getAppArgs
  let .recInfo r ← p.env.find? (← e.getAppFn.constName?) | none
  let args := e.getAppArgs
  let first := r.numParams + r.numMotives
  guard (r.getMajorIdx < args.size)
  -- Which binder of the recursor, the `i`-th on, the result of `t` is made by.
  let motive (i : Nat) (t : Expr) := i + t.getNumHeadForalls - 1 - t.getForallBody.getAppFn.bvarIdx!
  let mut type := r.type
  let mut found := []
  for i in [:first + r.numMinors] do
    let .forallE _ t b _ := type | none
    type := b
    if i ≥ first && motive i t == motive 0 r.type then
      let one := mkAppN args[i]! (Array.replicate t.getNumHeadForalls (mkFVar field))
      found := mkAppN one (args.extract (r.getMajorIdx + 1) args.size) :: found
  return found.reverse

def Project.inductive? (p : Project) (e : Expr) : Bool :=
  e.getAppFn.constName?.any fun n => p.env.find? n matches some (.inductInfo _)

/-- Whether `type` is built from a type of the project, whatever name it is
    written by. One that does not reduce to a type former is not. -/
partial def Project.mine (p : Project) (type : Expr) : Bool :=
  match p.whnf type with
  | none => false
  | some (.forallE _ t b _) => p.mine t || p.mine b
  | some e => p.inductive? e && (e.getAppFn.constName?.any p.types.contains || e.getAppArgs.any p.mine)

/-- Whether `args` are those of a class `c` of a library with no type of the
    project among them. What the class computes from the others does not count. -/
def Project.foreign (p : Project) (c : Name) (args : Array Expr) : Bool := Id.run do
  if p.types.contains c || !p.classes.contains c || c == ``Decidable then return false
  let some info := p.env.find? c | return false
  let mut type := info.type
  let mut own := false
  for a in args do
    let .forallE _ t b _ := type | break
    unless t.isAppOf ``outParam do own := own || p.mine a
    type := b
  return !own && !info.type.getForallBody.isProp

def gives (c : Name) : String :=
  s!"gives an instance of {c} for types that the project does not declare, which can change what its source means. \
    Wrap the value in a structure of the project"

/-- Why no value of `type` may stand: for some arguments it is an instance of
    a class of a library. Each branch of a `match` is asked. A type that does
    not reduce far enough to tell could be one, so it is refused too. One that
    is a bound variable, as that of a `match` is its motive, says nothing by
    itself. -/
partial def Project.instance? (p : Project) (type : Expr) : Option String :=
  let unknown := "has a type that depends on an argument, or that Lean does not reduce. It could be an instance of a class of \
    a library, so give it one type"
  match p.whnf type with
  | none => some unknown
  | some (.forallE _ _ b _) => p.instance? b
  | some (.sort _) => none
  | some e =>
    let head := e.getAppFn
    -- A function is no type, and a type takes no argument. Either is what a
    -- cast that no value reaches leaves.
    if head == mkFVar any || head.isLambda || head.isForall || head.isSort then none
    else if !p.inductive? e then match p.branches? e with
      | some types => types.findSome? p.instance?
      | none => some unknown
    else do
      let c ← e.getAppFn.constName?
      guard (p.foreign c e.getAppArgs)
      return gives c

/-- The class whose constructor `value` applies to types of a library. -/
def Project.built? (p : Project) (value : Expr) : Option Name := do
  let class? (n : Name) : Option (Name × Nat) := do
    let .ctorInfo d ← p.env.find? n | none
    guard (p.classes.contains d.induct)
    return (d.induct,d.numParams)
  let e ← value.find? fun e => match e.getAppFn with
    | .const n _ => match class? n with
      | some (c,k) => e.getAppNumArgs == k && p.foreign c e.getAppArgs
      | none => false
    | _ => false
  return (← class? (← e.getAppFn.constName?)).1

/-- Where the call of the claim is known by name. The theorem applies `entry`
    to the call, and `Tarn.ABI.dispatch` in it hands that call to each handler
    of `table`. No other definition is here: one that takes a call as an
    argument could be given another. -/
structure Doors where
  entry : Name := .anonymous
  table : Name := .anonymous
  /-- What the entry is made of, itself too. -/
  reached : NameSet := {}

/-- What `n` is made of, among the definitions of the project. -/
partial def Project.reached (p : Project) (n : Name) (seen : NameSet := {}) : NameSet :=
  if seen.contains n || (p.env.getModuleIdxFor? n).all (!p.modules.contains ·) then seen else
  match p.env.find? n with
  | some (.defnInfo d) => (d.value.getUsedConstants ++ d.type.getUsedConstants).foldl (fun seen n => p.reached n seen) (seen.insert n)
  | some (.opaqueInfo d) => (d.value.getUsedConstants ++ d.type.getUsedConstants).foldl (fun seen n => p.reached n seen) (seen.insert n)
  | _ => seen

/-- The table counts only in `fun cd => dispatch table cd policy`, and where
    nothing else that the entry is made of could take a handler out of it. -/
def Project.doors (p : Project) (entry : Name) : Doors := Id.run do
  let some (.defnInfo d) := p.env.find? entry | return {}
  let reached := p.reached entry
  let .lam _ _ e _ := d.value | return { entry, reached }
  let #[_,.const table _,.bvar 0,policy] := e.getAppArgs | return { entry, reached }
  let uses (e : Expr) := e.getUsedConstants.contains table
  let elsewhere := reached.toList.any fun n => n != entry && ((p.env.find? n).bind (·.value?)).any uses
  if !e.isAppOf `Tarn.ABI.dispatch || uses policy || elsewhere then return { entry, reached }
  return { entry, table, reached }

/-- `f` for `fun cd => f`, without the contexts that hold this very `cd`. One
    of any other call stays, that of a `let` or of an inner function too. -/
def ofCall (f : Expr) : Expr :=
  match f with
  | .lam _ (.const `Tarn.Call _) body _ =>
    let cd := mkFVar ⟨`Instances.call⟩
    (body.instantiate1 cd).replace fun e =>
      if e == mkApp (mkConst `Tarn.CallCtx.mk) cd || e == mkApp (mkConst `Tarn.ChainCtx.mk) (mkApp (mkConst `Tarn.Call.chain) cd)
      then some (mkFVar field) else none
  | _ => f

/-- A list as it was written. In a literal of more than 32 elements Lean names
    the later ones by `have` first. -/
partial def written : Expr → Expr
  | e@(.letE _ _ v b _) => if b.hasLooseBVar 0 then written (b.instantiate1 v) else e
  | e => e

/-- The same for the handler of each method that a table lists. -/
partial def ofTable (e : Expr) : Expr :=
  let e := written e
  match e.getAppFnArgs with
  | (`List.cons,#[type,method,rest]) =>
    let method := match method.getAppFnArgs with
      | (`Tarn.ABI.MethodOf.mk,#[a,selector,params,handler,payable]) =>
        mkAppN method.getAppFn #[a,selector,params,ofCall handler,payable]
      | _ => method
    mkAppN e.getAppFn #[type,method,ofTable rest]
  | _ => e

/-- What `n.same` proves `n` equal to: `n = m`, `m = n` or, for a helper `m`
    with a context, `∀ cd, m ⟨cd⟩ = n cd`. -/
def Project.same? (p : Project) (n : Name) : Option Name := do
  let .thmInfo t ← p.env.find? (n ++ `same) | none
  let sides (e : Expr) : Option (Expr × Expr) := match e.getAppFnArgs with
    | (`Eq,#[_,a,b]) => some (a,b)
    | _ => none
  let m ← match t.type with
    | .forallE _ (.const `Tarn.Call _) e _ => do
      let (a,b) ← sides e
      guard (b == mkApp (mkConst n) (.bvar 0))
      let .app m c := a | none
      guard (c == mkApp (mkConst `Tarn.CallCtx.mk) (.bvar 0) ||
        c == mkApp (mkConst `Tarn.ChainCtx.mk) (mkApp (mkConst `Tarn.Call.chain) (.bvar 0)))
      some m
    | e => do
      let (a,b) ← sides e
      if a == mkConst n then some b else if b == mkConst n then some a else none
  m.constName?

/-- The class of which `n` builds an instance that may not stand. The reader
    leaves copies of the entry and of helpers, and one more of the entry under
    the name of its own. One may stand if it is proved equal, in some steps, to
    a definition without any and the entry is not made of it: the call of a
    copy of a helper is an argument, for which the entry could give any. -/
partial def Project.builds? (p : Project) (doors : Doors) (n : Name) (value : Expr) (seen : List Name := []) : Option Name := do
  let own := if n.isAnonymous then value else if n == doors.table then ofTable value else if n == doors.entry then ofCall value else value
  let found ← p.built? own
  let plain (m : Name) : Bool := !(n :: seen).contains m && match p.env.find? m with
    | some (.defnInfo d) => (p.builds? doors m d.value (n :: seen)).isNone
    | _ => false
  let twin := n.getPrefix ++ `abiReads ++ `lowered
  let copy := !doors.entry.isAnonymous && !doors.reached.contains n && ((p.same? n).any plain || (p.env.find? twin).any (·.value? == some value) && plain twin)
  if copy then none else some found

/-- `entry` is the one of the claim, where it takes a call. -/
def check (env : Environment) (entry : Name := .anonymous) : IO Unit := do
  let p := Project.of env
  let doors := p.doors entry
  for i in p.modules do
    for c in env.header.moduleData[i]!.constants do
      let value ← match c with
        | .defnInfo d => pure d.value
        | .opaqueInfo d => pure d.value
        | _ => continue
      if let some why := p.instance? c.type <|> (p.builds? doors c.name value).map gives then
        throw <| .userError s!"{c.name} in {env.header.moduleNames[i]!} {why}"

end Instances
