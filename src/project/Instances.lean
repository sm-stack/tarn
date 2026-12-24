/-! ### Instances over types of a library

`a + b` over `U256` means what the instance that the elaborator found says.
A project may declare instances for its own types and for its own classes.
One of a class of Lean or Tarn over their types alone could change what the
same source means, so none is taken. The compiled constants are asked, not the
source, so `local`, `scoped`, an alias of the type and a value that a term
builds for itself count too.

An instance that is a proof, or decides a proposition, cannot lie and may stand. -/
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

def Project.whnf (p : Project) (e : Expr) : Option Expr :=
  let closed := e.instantiate (Array.replicate e.looseBVarRange (mkFVar any))
  (Kernel.whnf p.env (LocalContext.empty.mkLocalDecl any `any (mkSort .zero)) closed).toOption

/-- Whether `type` is built from a type of the project, whatever name it is
    written by. -/
partial def Project.mine (p : Project) (type : Expr) : Bool :=
  match p.whnf type with
  | none => false
  | some (.forallE _ t b _) => p.mine t || p.mine b
  | some e => match e.getAppFn with
    | .const n _ => p.types.contains n || e.getAppArgs.any p.mine
    | _ => false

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

/-- The class that a value of `type` is an instance of, for any arguments. -/
partial def Project.instance? (p : Project) (type : Expr) : Option Name := do
  let e ← p.whnf type
  if let .forallE _ _ b _ := e then return ← p.instance? b
  let c ← e.getAppFn.constName?
  guard (p.foreign c e.getAppArgs)
  return c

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

def check (env : Environment) : IO Unit := do
  let p := Project.of env
  for i in p.modules do
    for c in env.header.moduleData[i]!.constants do
      if let .defnInfo d := c then
        if let some k := p.instance? d.type <|> p.built? d.value then
          throw <| .userError s!"{d.name} in {env.header.moduleNames[i]!} gives an instance of {k} for types that the \
            project does not declare, which can change what its source means. Wrap the value in a structure of the project"

end Instances
