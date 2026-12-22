/- Print what the statement of a theorem is made of and which axioms its
   proof rests on, as JSON for the Rust caller, which judges both.

   The theorem's module is loaded as data, so none of its syntax, elaborators
   or initializers can act here. This replays no proof: `tarn audit` does. -/
import Lean.Elab.Command
import Lean.Meta.Instances

open Lean Elab Command Meta

namespace Closure

/-- What a reader of a statement follows. A definition is entered and so is
    an instance, which is one. A theorem met on the way gives its type alone:
    its proof cannot change what the statement says. -/
def reads : ConstantInfo → Array Name
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.all ++ v.ctors ++ v.all.map mkRecName
  | .ctorInfo v => v.type.getUsedConstants.push v.induct
  | .recInfo v => v.rules.foldl (· ++ ·.rhs.getUsedConstants) (v.type.getUsedConstants ++ v.all)
  | .thmInfo v => v.type.getUsedConstants
  | .axiomInfo v => v.type.getUsedConstants
  | .quotInfo v => v.type.getUsedConstants

/-- What a proof rests on. `Lean.collectAxioms` answers for an imported
    constant from a list that the module's object file carries. Here every
    proof is entered instead. -/
def rests : ConstantInfo → Array Name
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | c => reads c

/-- Everything `next` leads to from `start`, each with the constant that led
    to it, nearest first. -/
def walk (env : Environment) (next : ConstantInfo → Array Name) (root : Name) (start : Array Name) :
    CoreM (Array (ConstantInfo × Name)) := do
  let mut seen : NameSet := {}
  let mut found := #[]
  let mut pending := start.map (·, root)
  let mut i := 0
  while h : i < pending.size do
    let (n, by_) := pending[i]
    i := i + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "{by_} uses the unknown constant {n}"
    found := found.push (c, by_)
    pending := pending ++ (next c).map (·, n)
  return found

def classes (env : Environment) : NameSet := Id.run do
  let mut all : NameSet := {}
  for i in [0:env.header.moduleNames.size] do
    for c in PersistentEnvExtension.getModuleEntries classExtension env i do
      all := all.insert c.name
  return all

def kind (env : Environment) (classes : NameSet) : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .thmInfo _ => "theorem"
  | .quotInfo _ => "quotient"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .inductInfo v =>
    if classes.contains v.name then "class"
    else if v.ctors.length == 1 && v.numIndices == 0 && !v.isRec then "structure" else "inductive"
  | .defnInfo v =>
    if (env.getProjectionFnInfo? v.name).isSome then "projection"
    else if v.type.getForallBody.getAppFn.constName?.any classes.contains then "instance"
    else if v.hints.isAbbrev then "abbrev" else "def"

/-- The lines a constant stands on. What Lean or an elaborator made without
    a place of its own has none. -/
def lines (env : Environment) (n : Name) : Option (Nat × Nat) :=
  (declRangeExt.find? (level := .server) env n).map fun r => (r.range.pos.line, r.range.endPos.line)

/-- A private name as its file writes it. The mark keeps it apart from a
    public one. -/
def shown (n : Name) : String :=
  if isPrivateName n then s!"{privateToUserName n} (private)" else n.toString

def row (env : Environment) (classes : NameSet) (c : ConstantInfo) (by_ : Name) : CoreM Json := do
  let some i := env.getModuleIdxFor? c.name | throwError "{c.name} is of no module"
  let at_ := (lines env c.name).map fun (a, b) => #[a, b]
  return Json.mkObj [("name", toJson (shown c.name)), ("kind", kind env classes c), ("via", toJson (shown by_)),
    ("lines", toJson at_), ("module", toJson i.toNat)]

/-- The theorem that one of `claims`, a module with the names to look for in
    it, stands for. A module that holds the theorem goes before one that
    imports it. Each is loaded once: a second copy does not share memory. -/
def resolve (claims : List (Name × List Name)) : CoreM (Environment × TheoremVal) := do
  let mut hits := #[]
  for (m, names) in claims do
    let env ← importModules #[{ module := m }] {}
    for n in names ++ names.map (mkPrivateNameCore m) do
      if let some c := env.find? n then hits := hits.push (env, m, c)
  let held := hits.filter fun (env, m, c) => env.getModuleIdxFor? c.name == env.getModuleIdx? m
  match (if held.isEmpty then hits else held).toList with
  | [(env, _, .thmInfo v)] => return (env, v)
  | [(_, m, c)] => throwError "{shown c.name} of {m} is not a theorem"
  | [] => throwError "no theorem of that name in {claims.map (·.1)}"
  | many => throwError "the name can stand for each of {many.map fun (_, m, c) => (m, c.name)}"

def run (claims : List (Name × List Name)) : MetaM Unit := do
  let (env, thm) ← resolve claims
  let classes := classes env
  let closure ← walk env reads thm.name thm.type.getUsedConstants
  let proof ← walk env rests thm.name #[thm.name]
  let lib ← getLibDir (← getBuildDir)
  let mut modules := #[]
  for m in env.header.moduleNames do
    let path ← IO.FS.realPath (← findOLean m)
    let core := [`Init, `Std, `Lean].contains m.getRoot && path == modToFilePath lib m "olean"
    modules := modules.push (Json.mkObj [("name", toJson m.toString), ("olean", toJson path.toString), ("core", toJson core)])
  let statement ← withEnv env <| withOptions (Std.Format.format.width.set · 100) do return toString (← ppExpr thm.type)
  let rows (cs : Array (ConstantInfo × Name)) := cs.mapM fun (c, by_) => row env classes c by_
  let report := Json.mkObj [("claim", ← row env classes (.thmInfo thm) .anonymous), ("statement", toJson statement),
    ("modules", toJson modules), ("closure", toJson (← rows closure)),
    ("axioms", toJson (← rows (proof.filter (·.1 matches .axiomInfo _))))]
  IO.println s!"Claim {report.compress}"

end Closure
