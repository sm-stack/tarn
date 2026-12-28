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

/-- What Lean's notation makes of a number, of `++` of lists and of `%` and `^`
    of numbers. -/
inductive Notation where
  | number (n : Nat)
  | append (l r : Expr)
  | mod (l r : Expr)
  | pow (l r : Expr)

/-- `e` as such a notation, if its instance is the very one that Lean has for
    it. Any other, a variable included, may mean something else. -/
def notation? (e : Expr) : Option Notation :=
  let of (i : Expr) (f : Name) (arity : Nat) := i.isAppOfArity f arity
  match e.consumeMData.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, i]) => do
    guard (of i ``instOfNatNat 1 && i.appArg! == n)
    return .number (← n.rawNatLit?)
  | (``HAppend.hAppend, #[_, _, _, i, l, r]) => do
    guard (of i ``instHAppendOfAppend 2 && of i.appArg! ``List.instAppend 1)
    return .append l r
  | (``HMod.hMod, #[_, _, _, i, l, r]) => do
    guard (of i ``instHMod 2 && i.appArg!.isConstOf ``Nat.instMod)
    return .mod l r
  | (``HPow.hPow, #[_, _, _, i, l, r]) => do
    guard (of i ``instHPow 3 && of i.appArg! ``instPowNat 2 && i.appArg!.appArg!.isConstOf ``instNatPowNat)
    return .pow l r
  | _ => none

/-- `e` as Lean prints it. With one of these four at another instance in it,
    every argument is printed: the short form would leave the instance out. -/
def term (e : Expr) : MetaM String := do
  let other (s : Expr) := match s.getAppFnArgs with
    | (``OfNat.ofNat, #[_, _, _]) | (``HAppend.hAppend, #[_, _, _, _, _, _])
    | (``HMod.hMod, #[_, _, _, _, _, _]) | (``HPow.hPow, #[_, _, _, _, _, _]) => (notation? s).isNone
    | _ => false
  let whole := (e.find? other).isSome
  withOptions (fun o => if whole then o.setBool `pp.explicit true else o) do return toString (← ppExpr e)

def number? (e : Expr) : Option Nat :=
  e.rawNatLit? <|> match notation? e with
    | some (.number n) => some n
    | _ => none

/-- The bytes that `e` stands for, if it is `Tarn.bytesOf` of two literals or a
    constant defined as that. An irreducible one is opened too. -/
partial def bytes? (env : Environment) (e : Expr) : Option (Nat × Nat) :=
  match e.consumeMData with
  | .const n _ => (env.find? n).bind (·.value?) |>.bind (bytes? env)
  | e => if e.isAppOfArity `Tarn.bytesOf 2 then
      return (← number? e.appFn!.appArg!, ← number? e.appArg!) else none

/-- The terms that `++` puts one after another. -/
partial def pieces (e : Expr) : List Expr :=
  match notation? e with
  | some (.append l r) => pieces l ++ pieces r
  | _ => [e]

/-- An address as its source writes it. The notation of the package is not
    loaded, and `%` and `^` are what an address is made with. -/
partial def address (e : Expr) : MetaM String := do
  match notation? e with
  | some (.mod l r) => return s!"{← address l} % {← address r}"
  | some (.pow l r) => return s!"{← address l} ^ {← address r}"
  | _ => term e

/-- `chain.codeAt addr = code`, as the address and the pieces of the code. -/
def codeOf (env : Environment) (type : Expr) : MetaM (Option Json) := do
  let some (_, l, r) := type.consumeMData.eq? | return none
  unless l.isAppOfArity `Tarn.Chain.codeAt 2 do return none
  let parts ← (pieces r).mapM fun e => do
    let known := (bytes? env e).map fun (len, n) =>
      Json.mkObj [("length", toJson len), ("number", toJson (String.ofList (Nat.toDigits 16 n)))]
    let text ← if e.isConst || known.isNone then term e else pure "bytesOf"
    return Json.mkObj [("text", toJson text), ("bytes", toJson known)]
  let addr := l.appArg!
  let hex := (number? addr).map fun n => String.ofList (Nat.toDigits 16 n)
  return Json.mkObj [("hex", toJson hex), ("at", toJson (← address addr)), ("parts", toJson parts)]

/-- What stands before the last arrow of the statement, one entry a binder.
    `names` is whether a premise says `codeAt` itself, and `opens` the constant
    that does where only a definition under the premise says it. -/
def binders (env : Environment) (classes : NameSet) (type : Expr) : MetaM Json :=
  forallTelescope type fun xs body => do
    let says (e : Expr) := e.getUsedConstants.contains `Tarn.Chain.codeAt
    let mut out := #[]
    for x in xs do
      let decl ← x.fvarId!.getDecl
      let premise ← isProp decl.type
      let names := says decl.type
      let mut opens := none
      if premise && !names then
        let under ← walk env reads decl.userName decl.type.getUsedConstants
        opens := (under.find? fun (c, _) => c.name == `Tarn.Chain.codeAt).map fun (_, by_) => shown by_
      let code ← if premise then codeOf env decl.type else pure none
      out := out.push (Json.mkObj [("name", toJson (toString (← ppExpr x))), ("type", toJson (toString (← ppExpr decl.type))),
        ("premise", toJson premise), ("names", toJson names), ("opens", toJson opens), ("code", toJson code)])
    let head := (body.consumeMData.getAppFn.constName?.bind env.find?).map fun c => #[shown c.name, kind env classes c]
    return Json.mkObj [("binders", toJson out), ("head", toJson head), ("names", toJson (says body))]

/-- The forks of EthLib that the statement names: what it, or a definition
    outside of EthLib under it, gives a parameter of type `Fork`. A comparison
    of two forks is a constant of the file that defines them and does not
    count. Each comes with where it was found first, the statement before all
    others. -/
partial def forks (env : Environment) (root : Name) (type : Expr) : MetaM (Array (String × String)) := do
  let fork := `EthLib.Base.Fork
  unless env.contains fork do return #[]
  let outside (n : Name) := match env.getModuleIdxFor? n with
    | some i => ![`EthLib, `Init, `Std, `Lean].contains env.header.moduleNames[i.toNat]!.getRoot
    | none => false
  let next (c : ConstantInfo) := if outside c.name then reads c else #[]
  let under ← walk env next root type.getUsedConstants
  let mut found := #[]
  let exprs := under.foldl (init := #[(root, type)]) fun all (c, _) =>
    if outside c.name then
      let value := match c with | .thmInfo _ => none | c => c.value? (allowOpaque := true)
      (all.push (c.name, c.type)) ++ (value.map ((c.name, ·))).toArray
    else all
  for (at_, e) in exprs do
    let ((_, args), _) ← (go fork e).run #[] |>.run {}
    for a in args do
      let a ← whnf a
      let text := match a.constName? with
        | some n => if n.getPrefix == fork then n.getString! else n.toString
        | none => toString a
      unless found.any (·.1 == text) do found := found.push (text, shown at_)
  return found
where
  /-- The closed arguments of type `fork` in `e`, each subterm looked at once. -/
  go (fork : Name) (e : Expr) : StateT (Array Expr) (StateT ExprSet MetaM) Unit := do
    if (← getThe ExprSet).contains e then return
    modifyThe ExprSet (·.insert e)
    match e with
    | .app .. =>
      let env ← getEnv
      let c? := e.getAppFn.constName?.bind env.find?
      if let some c := c?.filter fun c => env.getModuleIdxFor? c.name != env.getModuleIdxFor? fork then
        let mut type := c.type
        for a in e.getAppArgs do
          let .forallE _ d b _ := type | break
          if d.consumeTypeAnnotations.isConstOf fork && !a.hasLooseBVars then modify (·.push a)
          type := b
      go fork e.getAppFn
      for a in e.getAppArgs do go fork a
    | .lam _ d b _ | .forallE _ d b _ => go fork d; go fork b
    | .letE _ t v b _ => go fork t; go fork v; go fork b
    | .mdata _ e | .proj _ _ e => go fork e
    | _ => return

unsafe def routesOf (env : Environment) : Array (Name × String) :=
  env.header.moduleData.flatMap fun m => match m.entries.find? (·.1 == `Tarn.ABI.routes) with
    | some (_, entries) => unsafeCast entries
    | none => #[]

/-- Each `@[external]` function with its signature, as the modules carry them.
    An import of the table that holds them would run an initializer of the
    package here, so the entries are read as data. -/
@[implemented_by routesOf] opaque routes (env : Environment) : Array (Name × String)

/-- The selectors of the methods in a list that decode no argument though the
    signature of the handler has some, as `tarn audit --summary` says it. Only
    a list written out in a definition is looked at, as `tx_dispatch` leaves
    it: a `Method` that a source defines by hand outside of one is not. In a
    list of more than 32 Lean names the later ones by `have` first. -/
partial def undecoded (routes : Array (Name × String)) : Expr → List String
  | .letE _ _ v b _ => undecoded routes (b.instantiate1 v)
  | .app (.app (.app (.const ``List.cons _) _) m) rest =>
    let own := do
      guard (m.isAppOfArity `Tarn.Tx.External.method 4 && (m.getArg! 2).isAppOf ``List.nil)
      let handlers := (m.getArg! 3).getUsedConstants
      let signature := (← routes.find? fun (r : Name × String) => handlers.contains r.1).2
      let given := (signature.toList.dropWhile (· != '(')).drop 1
      guard (given.find? (fun (c : Char) => !c.isWhitespace) != some ')')
      guard ((m.getArg! 0).isAppOfArity ``OfNat.ofNat 3)
      return String.ofList (Nat.toDigits 16 (← ((m.getArg! 0).getArg! 1).rawNatLit?))
    own.toList ++ undecoded routes rest
  | _ => []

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
  let (said, at_) ← withEnv env <| withOptions (Std.Format.format.width.set · 100) do
    return (← binders env classes thm.type, ← forks env thm.name thm.type)
  let rows (cs : Array (ConstantInfo × Name)) := cs.mapM fun (c, by_) => row env classes c by_
  let routes := routes env
  let report := Json.mkObj [("claim", ← row env classes (.thmInfo thm) .anonymous), ("statement", toJson statement),
    ("said", said), ("forks", toJson (at_.map fun (fork, by_) => #[fork, by_])),
    ("undecoded", toJson (closure.toList.flatMap fun (c, _) => match c with | .defnInfo v => undecoded routes v.value | _ => [])),
    ("modules", toJson modules), ("closure", toJson (← rows closure)),
    ("axioms", toJson (← rows (proof.filter (·.1 matches .axiomInfo _))))]
  IO.println s!"Claim {report.compress}"

end Closure
