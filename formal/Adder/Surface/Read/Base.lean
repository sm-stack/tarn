/-
Reader state, slot notation, source diagnostics and shared reification primitives.
-/
import Lean
import Adder.Surface.Expr
import Adder.Surface.Do
import Adder.Surface.For
import Adder.Surface.PlainProps
import Adder.Surface.ArrPlain
import Adder.Proof.Lower
import Adder.Surface.Forward
import Adder.Precompiles

namespace Adder.Read

open Lean Meta Elab Term Command

def headForm (x : Expr) := limited .default (whnf x)
def headFormAll (x : Expr) := limited .all (whnf x)
def sameTerm (x y : Expr) := limited .default (isDefEq x y)

-- Native kernel reductions have fixed transparency. Check the budget on
-- return. A single reduction of the 36-endpoint SPHINCS program takes
-- about 238,000 heartbeats on Lean 4.36. Respect tighter caller limits.
def kernelHead (e : Expr) := limited .all (budget := 300000) do
  return Lean.Kernel.whnf (← getEnv) (← getLCtx) e

def kernelSame (x y : Expr) := limited .all (budget := 300000) do
  return Lean.Kernel.isDefEqGuarded (← getEnv) (← getLCtx) x y

/-- The operations on words, each with the instruction it is. -/
def words : List (Name × Name) := [
  (``wadd, ``Op.add), (``wmul, ``Op.mul), (``wsub, ``Op.sub), (``wdiv, ``Op.div), (``wmod, ``Op.mod),
  (``waddmod, ``Op.addmod), (``wmulmod, ``Op.mulmod), (``wexp, ``Op.exp), (``wlt, ``Op.lt), (``weq, ``Op.eq),
  (``wiszero, ``Op.iszero), (``wand, ``Op.and), (``wor, ``Op.or), (``wxor, ``Op.xor), (``wnot, ``Op.not), (``wclz, ``Op.clz),
  (``wshl, ``Op.shl), (``wshr, ``Op.shr), (``wbyte, ``Op.byte),
  -- The signed ones are `Lang.lean`'s own definitions, in arithmetic.
  (``sdivW, ``Op.sdiv), (``smodW, ``Op.smod), (``sltW, ``Op.slt), (``sarW, ``Op.sar)]

/-- The operations modulo a number they name first, each with the one of the
    same meaning modulo p. -/
def modular : List (Name × Name) :=
  [(``Mod.add, ``fadd), (``Mod.mul, ``fmul), (``Mod.neg, ``fneg), (``Mod.of, ``felt), (``Mod.entry, ``entryAt)]

/-- An operation of `Plain.lean` that becomes a node. -/
def isOperation (name : Name) : Bool :=
  name == ``choose || name == ``fadd || name == ``fmul || name == ``fneg || name == ``felt || name == ``entryAt
    || name == ``Call.word || name == ``dataSize || name == ``callValue || name == ``keccak
    || name == ``keccakOf
    || words.any (·.1 == name) || modular.any (·.1 == name)
/-- Project exports select one kernel. Allow the same verified loop
    grouping as `plain_kernel f unrolled 4` for a scalar entry. -/
register_option adder.unroll : Nat := {
  defValue := 1
  descr := "group independent iterate turns in scalar plain_kernel entries (power of two)"
}

register_option adder.checkOnly : Bool := {
  defValue := false
  descr := "stop plain_kernel after reading and checking the program"
}

register_option adder.projectSites : Bool := {
  defValue := false
  descr := "attach operation keys for PreludeSpans"
}

register_option adder.provenance : Bool := {
  defValue := true
  descr := "locate reader refusals at user declarations"
}

/-- Keep scalar calls independent of the caller's array environment.
    The backend separately checks whether it can park live values across
    the call. Leave the explicit pass-through convention available for
    existing array function certificates. -/
register_option adder.scalarFrames : Bool := {
  defValue := false
  descr := "omit array pass-through parameters on scalar plain_fn calls"
}

/-- Optional placement plan for scalar frames. A name alone expands every
    call. A suffix @d expands only calls at loop nesting depth d and
    deeper. A suffix @caller expands inside that array frame only.
    The resulting graph still has to link to the original source. -/
register_option adder.inlineFrames : String := {
  defValue := ""
  descr := "comma-separated scalar frame names, optionally qualified by @minimumLoopDepth or @caller"
}

def expandAt (opts : Options) (c : Name) (depth : Option Nat) (caller : Name := .anonymous) : Bool :=
  adder.scalarFrames.get opts && ((adder.inlineFrames.get opts).splitOn ",").any fun entry =>
    match entry.splitOn "@" with
    | [n] => n == c.toString
    | [n,d] => n == c.toString && (match d.toNat? with
      | some minDepth => depth.all (minDepth ≤ ·)
      | none => !caller.isAnonymous && d == caller.toString)
    | _ => false

/-- One step of a body. -/
inductive Item where
  /-- A binding of this `E`. -/
  | bind (value : Expr)
  /-- A requirement of this `E`, with the bytes to revert with. -/
  | req (cond : Expr) (data : List Nat)
  /-- A loop: its count, an `E`, where it starts, which components of its
      state are kept as words, what its body takes from outside, as words
      and as residues, and the body, a `Prog`. It binds its state. -/
  | loop (count : Expr) (init : Array Expr) (words : Array Bool) (cw cr : Array Expr) (body : Expr)
  /-- A call of the function that is body `idx` of the kernel, on these
      `E`s. It binds its results, this many. -/
  | call (idx : Nat) (args : Array Expr) (results : Nat)
  /-- Nat's own `+`, `*` or `-` of two `E`s, in a `do` function: a binding.
      `exact` where a requirement before it said the second is no larger. -/
  | nat (op : Name) (exact : Bool) (a b : Expr)
  /-- `if c then throw data` of a `do` function, `c` a `Cnd`; with
      `orElse`, `if c then ... else throw data`, which `unless` makes. -/
  | throwIf (cnd : Expr) (data : List Nat × List Expr) (orElse : Bool := false)
  /-- An `if` of a `do` function whose sides go on with the same rest: the
      `Cnd`, each side a `Dp`, and how many numbers each gives. It binds
      its test, what the sides bind, and those numbers. -/
  | join (cnd : Expr) (a b : Expr) (results : Nat)
  /-- A `for` over a range, of a `do` function: as `loop`, its body a `Dp`. -/
  | forl (count : Expr) (init : Array Expr) (words : Array Bool) (cw cr : Array Expr) (body : Expr)
  /-- A `for` that may break or raise: as `forl`, all of its state words.
      The body gives, before the next state, 1 where it breaks and 0 where
      it goes on. -/
  | fore (count : Expr) (init : Array Expr) (cw cr : Array Expr) (body : Expr)
  /-- Of a function that keeps arrays (`DoArr.lean`), a word's binding
      that is no `E`: a `WOp`. -/
  | wop (value : Expr)
  /-- An array's binding, an `AOp`. -/
  | aop (value : Expr)
  /-- An `if` whose sides go on with the same rest: the `Cnd`, each side
      an `Ap`, the kinds of what they give, and the first variable those
      are bound to. -/
  | ajoin (cnd a b : Expr) (kinds : Array Bool) (at_ : Nat)
  /-- A `for`: its count, the kinds of its state, where it starts, the
      words its body takes from outside, whether the count is one more of
      them, the arrays it takes, the body, an `Ap`, and the first variable
      its state is bound to. -/
  | afor (count : Expr) (kinds : Array Bool) (init cw : Array Expr) (wc : Bool) (ca : Array Expr) (body : Expr)
      (at_ : Nat)
  /-- A call of function `f` of those kept, on these, each a `Val`: the
      kinds of its results and the first variable they are bound to. -/
  | acall (f : Nat) (args : Array Expr) (kinds : Array Bool) (at_ : Nat)

/-- The turns left, where a loop's body is read: a word. -/
def turnsLeft : Expr := mkConst ``E.turns


/-- In a loop's body, what is taken from outside is first numbered from
    here: the body's own variables are numbered once it is read. -/
def carriedFrom : Nat := 2 ^ 40

/-- The number of the variable an `E` is, if it is one. -/
def var? : Expr → Option Nat
  | .app (.const ``E.var _) (.lit (.natVal n)) => some n
  | _ => none

/-- The number an `E` is, if it is one. -/
def num? : Expr → Option Nat
  | .app (.const ``E.num _) (.lit (.natVal n)) => some n
  | _ => none

def isCarried (e : Expr) : Bool := (var? e).any (· ≥ carriedFrom)

/-- The arrays a loop's body takes from outside, numbered from here. -/
def acarriedFrom : Nat := 2 ^ 41

/-- The number of a variable where an `Ap` has it as a number: marked, so
    that a loop's body is renumbered as its `E`s are, until the whole
    function is read. -/
def varNo (n : Nat) : Expr := mkApp (mkConst `Adder.Read.varNo) (mkRawNatLit n)

def varNo? : Expr → Option Nat
  | .app (.const `Adder.Read.varNo _) (.lit (.natVal n)) => some n
  | _ => none

/-- Whether a type is that of an array of numbers. -/
def uintLimb (type : Expr) : Bool :=
  type.isConstOf ``U256 || type.isConstOf ``Surface.Word ||
    type.isAppOfArity ``Word256 1 && (type.appArg!.isConstOf ``Domain.uint || type.appArg!.isConstOf ``Domain.word)

def limbArray (type : Expr) : Bool :=
  type.isAppOfArity ``Array 1 && uintLimb type.appArg!

def isArr (type : Expr) : Bool :=
  type.isAppOfArity ``Array 1 && type.appArg!.isConstOf ``Nat || limbArray type

/-- What a function does with an array it keeps: read as it stands. -/
def isArrayOp (name : Name) : Bool :=
  name == ``Array.replicate || name == ``Array.set! || name == ``GetElem?.getElem! || name == ``Array.size
    || name == ``arrBytes || name == ``keccakBytes

def valW (e : Expr) : Expr := mkApp (mkConst ``Val.w) e
def valA (j : Expr) : Expr := mkApp (mkConst ``Val.a) j

/-- The variables an `E` reads as the words they are: anywhere but as an
    operand of field arithmetic, which reads a residue. -/
partial def wordUses (e : Expr) (acc : Array Nat) : Array Nat :=
  let operand (acc : Array Nat) (a : Expr) : Array Nat := if (var? a).isSome then acc else wordUses a acc
  let args := e.getAppArgs
  if let some n := var? e then acc.push n
  else if e.isAppOfArity ``E.fadd 4 || e.isAppOfArity ``E.fmul 4 then operand (operand acc args[2]!) args[3]!
  else if e.isAppOfArity ``E.fneg 2 then operand acc args[1]!
  else if e.isAppOfArity ``E.felt 1 then operand acc args[0]!
  else if e.getAppFn.isConst then args.foldl (fun acc a => wordUses a acc) acc
  else acc

/-- The same `E`, with each operand of field arithmetic that is a variable
    `word` says is a word marked as one, to be read as its residue. -/
partial def reflag (word : Nat → Bool) (e : Expr) : Expr :=
  if !e.isApp then e else
  let args := e.getAppArgs.map (reflag word)
  let flag (old a : Expr) : Expr :=
    match var? a with
    | some n => if word n then mkConst ``Bool.true else old
    | none => old
  let args :=
    if e.isAppOfArity ``E.fadd 4 || e.isAppOfArity ``E.fmul 4 then
      #[flag args[0]! args[2]!, flag args[1]! args[3]!, args[2]!, args[3]!]
    else if e.isAppOfArity ``E.fneg 2 then #[flag args[0]! args[1]!, args[1]!]
    else args
  mkAppN e.getAppFn args

structure Reading where
  /-- The body so far. -/
  items : Array Item := #[]
  /-- A repeated pure scalar fold denotes one result within a frame.
      Branches can reuse earlier bindings but cannot leak their own. -/
  pureLoops : Std.HashMap Expr Expr := {}
  /-- How many of the items are bindings: the number of the next one. -/
  depth : Nat := 0
  /-- 1 where a loop's body is being read, 0 outside. -/
  level : Nat := 0
  /-- A side of a choice between outcomes is being read: a requirement
      is the side's, and no item of the body. -/
  side : Bool := false
  /-- The modulus of the field arithmetic read so far, once some was. -/
  modulus : Option Nat := none
  /-- The numbers written where a loop's state must be a residue: checked
      against the modulus once the whole function is read. -/
  residues : Array Nat := #[]
  /-- What the body being read takes from outside, each as it is there. -/
  carried : Array Expr := #[]
  /-- What stands for the call, where the function takes it: not known as
      the function is read, like a number that is not. -/
  call : Option Expr := none
  /-- The variables bound to a choice: no node of field arithmetic. -/
  chosen : Array Expr := #[]
  /-- The numbers not known as the function is read. Each is a metavariable
      in the terms the reader handles; here is the `E` it stands for,
      whether that is a field element, and the level it was made at. -/
  atoms : Std.HashMap MVarId (Expr × Bool × Nat) := {}
  /-- What is read only when it is used: a function, or the rest of a body
      that may revert. Each is a metavariable too; here is the term and
      what the variables around it are. -/
  later : Std.HashMap MVarId (Array Expr × Expr) := {}
  /-- The functions kept as functions, in the order their bodies were
      read, which puts one after those it calls: the name, the number of
      its body in the kernel, how many numbers it takes and gives, and its
      body, a `Prog`. -/
  fns : Array (Name × Nat × Nat × Nat × Expr) := #[]
  /-- How many bodies of the kernel those functions take, with their loops. -/
  bodies : Nat := 0
  /-- Every function is written out where it is called: the kernel with
      no function, which the optimizer lays out beside the one with. -/
  placed : Bool := false
  /-- The functions written out where they are called though marked
      `plain_fn`, each other one kept: a kernel between the two. -/
  place : Array Name := #[]
  /-- The function returns `May`: its body is a `Dp` (`Do.lean`). -/
  may : Bool := false
  /-- Where a side of an `if` of a `do` function is read: what was kept
      for later before the side began. The side stops where it calls one. -/
  stops : Option (Array MVarId) := none
  /-- What the requirements passed so far say, outside every `if`: of two
      atoms, that the first is not above the second. -/
  facts : Array (Expr × Expr) := #[]
  /-- Nat's operations read: the number of each one's binding, and how it
      was written. -/
  natural : Array (Nat × String × Array Name × Name) := #[]
  /-- Source calls currently being unfolded. A returned head may be
      inspected later, after its defining call has already returned. -/
  path : Array Name := #[]
  origin : Option (Expr × Array Name) := none
  /-- The name a number not known was bound under, for a refusal. -/
  names : Std.HashMap MVarId Name := {}
  /-- Where a turn of a `for` is read: its count, an atom outside it. -/
  counts : Option Expr := none
  /-- Entry arguments remain calldata words inside a range. -/
  inputs : Array Expr := #[]
  /-- A turn of a `for` that may break or raise is read: its end says
      which, before the next state. -/
  exits : Bool := false
  /-- The function keeps arrays: its body is an `Ap` (`DoArr.lean`). -/
  arr : Bool := false
  /-- The arrays not known as the function is read, each a metavariable:
      the variable it is, and the level it was made at. -/
  aatoms : Std.HashMap MVarId (Nat × Nat) := {}
  /-- The arrays the body being read takes from outside, each the
      variable it is there. -/
  acarried : Array Nat := #[]
  /-- The arrays that stand as they last were, here: each is taken along
      by a loop and through a function that is not given it, so that
      what follows finds it where it lies. -/
  live : Array Nat := #[]
  -- Literal bindings are local to a unit. An outer alias can be read
  -- again in a turn without carrying a mutable region through the loop.
  tables : Array (List Nat × Expr) := #[]
  literals : Std.HashMap MVarId (List Nat) := {}
  /-- The turn being read reads its `for`'s `i`. -/
  indexed : Bool := false
  /-- Enclosing kept array frame, including its nested loop bodies. -/
  caller : Name := .anonymous
  /-- The functions kept, of a function that keeps arrays, in the order
      their bodies were read: the name, the kinds of its parameters and
      of its results, and its body, an `Ap`. -/
  afns : Array (Name × Array Bool × Array Bool × Expr) := #[]

abbrev ReadM := StateRefT Reading MetaM

/-- Only primitives whose Call argument supplies an oracle may use this
    weaker test. Calldata inputs are independently checked against cd. -/
def sameChain (arg : Expr) : ReadM Bool := do
  let some cd := (← get).call | return false
  let chain ← headFormAll (mkApp (mkConst ``Call.chain) arg)
  -- whnf can leave currentCall behind a stuck projection on the reader's
  -- opaque call variable. Normalize its receiver before comparing.
  let .proj ``Call 3 receiver := chain | return false
  return (← headForm receiver) == cd

def isContext (t : Expr) := t.isConstOf ``CallCtx || t.isConstOf ``ChainCtx

def sourceName (n : Name) : Name :=
  match n with
  | .str p "asWords" => if p.isAnonymous then n else sourceName p
  | _ => n

/-- Preserve the innermost user frame even across generated commands.
    A local reference belongs to this file map. Imported ranges do not. -/
def located (path : Array Name) (ex : Exception) : CoreM Exception := do
  let .error ref msg := ex | return ex
  if msg.hasTag (· == `adderReader) || !adder.provenance.get (← getOptions) then return ex
  let env ← getEnv
  for name in path.reverse do
    let some r ← findDeclarationRanges? name | continue
    let pos := r.selectionRange.pos
    let (file,site) ← match env.getModuleIdxFor? name with
      | some i => pure ("src/" ++ (env.header.moduleNames[i.toNat]!.toString.replace "." "/") ++ ".lean",ref)
      | none => do
        let map ← getFileMap
        pure (← getFileName, Syntax.atom (.synthetic (map.ofPosition pos) (map.ofPosition r.selectionRange.endPos) true) "")
    let calls := String.intercalate " → " (path.toList.map toString)
    let at_ := s!"{file}:{pos.line}:{pos.column}"
    return .error site (.tagged `adderReader m!"While reading {calls} at {at_}\n{msg}")
  return ex

-- A deferred arithmetic check knows the operator and the declaration,
-- but no longer has syntax. Let the driver resolve only a unique site.
def arithmeticSite (path : Array Name) (op : Name) : ReadM String := do
  unless adder.projectSites.get (← getOptions) do return ""
  let some name := path.back? | return ""
  let kind := if op == ``NOp.add then "wadd" else if op == ``NOp.mul then "wmul" else "wsub"
  return s!"[adder-site {name} {kind} unique] "

def inSource {α} (path : Array Name) (action : ReadM α) : ReadM α := do
  let old := (← get).path
  modify fun s => {s with path}
  try action
  catch e => throw (← located path e)
  finally modify fun s => {s with path := old}

def inCall (n : Name) (action : ReadM Expr) : ReadM Expr := do
  if !adder.provenance.get (← getOptions) then return ← action
  let env ← getEnv
  let name := sourceName n
  if let some i := env.getModuleIdxFor? name then
    if [`Init, `Std, `Lean, `Adder].contains env.header.moduleNames[i.toNat]!.getRoot then return ← action
  let path := (← get).path
  if path.back? == some name || name.isInternal then return ← action
  let path := path.push name
  let v ← inSource path action
  let st ← get
  if !st.origin.any (fun (e,p) => e == v && p.size > path.size) then
    set {st with origin := some (v,path)}
  return v

def atHead {α} (v : Expr) (action : ReadM α) : ReadM α := do
  let some (e,path) := (← get).origin | return ← action
  modify fun s => {s with origin := none}
  if e == v then inSource path action else action

def bool (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)

/-- Refuses `e`, shown with `_` for what is not known as the function is read. -/
def refuse {α : Type} (e : Expr) (why : String := "") : ReadM α :=
  withLocalDeclD `_ (mkConst ``Nat) fun blank => withOptions (pp.fieldNotation.set · false) do
    let shown := e.replace fun x => if x.isMVar then some blank else none
    throwError "the reader cannot read {shown}{if why.isEmpty then "" else ": " ++ why}"

/-- A number standing for the expression `e`. -/
def newAtom (e : Expr) (field : Bool) : ReadM Expr := do
  let m ← mkFreshExprMVar (mkConst ``Nat) .syntheticOpaque
  modify fun s => { s with atoms := s.atoms.insert m.mvarId! (e, field, s.level) }
  return m

/-- An array standing for variable `j`. -/
def newArr (j : Nat) : ReadM Expr := do
  let m ← mkFreshExprMVar (mkApp (mkConst ``Array [0]) (mkConst ``Nat)) .syntheticOpaque
  modify fun s => { s with aatoms := s.aatoms.insert m.mvarId! (j, s.level),
                           live := if s.live.contains j then s.live else s.live.push j }
  return m

/-- The term `e`, with `env` for its variables, to be read where it is used. -/
def keep (env : Array Expr) (type e : Expr) : ReadM Expr := do
  if let .bvar i := e then
    if let some v := env[env.size - 1 - i]? then return v
  let m ← mkFreshExprMVar type .syntheticOpaque
  modify fun s => { s with later := s.later.insert m.mvarId! (env, e) }
  return m

/-- A term with nothing in it that is not known as the function is read. -/
def known (e : Expr) : Bool := !e.hasLooseBVars && !e.hasExprMVar

/-- Follow inlined helpers, stopping at library operations. -/
def usesOp (env : Environment) (step : Expr) (test : Name → Bool) : Bool := Id.run do
  let mut todo := step.getUsedConstants
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if test n then return true
    if seen.contains n then continue
    seen := seen.insert n
    if let some i := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[i.toNat]!
      if mod != `Adder.Precompiles && [`Lean, `Std, `Init, `Adder].contains mod.getRoot then continue
    if let some (.defnInfo f) := env.find? n then todo := todo ++ f.value.getUsedConstants
  return false

def raises (env : Environment) (step : Expr) (breaks := false) : Bool :=
  usesOp env step fun n => [``Except.error, ``MonadExcept.throw, ``throwThe, ``throw].contains n ||
    (breaks && (n == ``ForInStep.done || n == ``stepOf))

partial def mayLeave (step : Expr) : ReadM Bool := do
  if raises (← getEnv) step true then return true
  -- A local step can itself close over another delayed definition.
  for m in ← getMVars step do
    if let some (env, e) := (← get).later[m]? then
      if ← mayLeave (e.instantiateRev env) then return true
  return false

-- Reduce closed data with the kernel, then read constructors using Lean's
-- typed decoders. In particular a failed check cannot be read as success.
def closed (α : Type) [ConfigEval.EvalExpr α] (e : Expr) : MetaM α := do
  let .ok v := ← kernelHead (← instantiateMVars e)
    | throwError "could not reduce closed expression"
  withTransparency .all <| ConfigEval.EvalExpr.evalExpr v

/-- The value of a number that is known. It must be a word. -/
def number (e : Expr) : ReadM Nat := do
  let n ← match e, e.nat? with
    | .lit (.natVal n), _ => pure n
    | _, some n => pure n
    | _, none =>
      try closed Nat e
      catch _ =>
        let v ← headFormAll e
        match v.rawNatLit? with
        | some n => pure n
        | none => refuse e "it is not a number Lean can compute"
  unless n < 2 ^ 256 do
    throwError "the reader cannot read the number {n}: a word is below 2^256"
  return n

/-- Keep the first scalar field for residue optimizations. Other fields
    produce words, so no residue bound leaks from one field to another. -/
def wordModulus (m : Nat) : ReadM (Option Nat) := do
  if m == 0 then throwError "the reader cannot read arithmetic modulo 0"
  if (← get).arr then return some m
  match (← get).modulus with
  | none => modify fun s => { s with modulus := some m }; return none
  | some other => return if m == other then none else some m

/-- A number under a name: the expression itself if it is a variable, an
    argument or a number, and else a new binding of it. -/
def named (v : Expr × Bool) : ReadM Expr := do
  let (e, field) := v
  if let some n := num? e then return mkRawNatLit n
  if e.isAppOf ``E.var || e.isAppOf ``E.arg || e == turnsLeft then return ← newAtom e field
  let d := (← get).depth
  let x := mkApp (mkConst ``E.var) (mkRawNatLit d)
  modify fun s => { s with items := s.items.push (.bind e), depth := d + 1,
                           chosen := if e.isAppOf ``E.ite then s.chosen.push x else s.chosen }
  newAtom x field

/-- Numbers as the tuple of them. -/
def tuple (xs : Array Expr) : Expr := Id.run do
  if xs.isEmpty then return mkConst ``PUnit.unit [1]
  let nat := Lean.mkConst ``Nat
  let mut (value, type) := (xs.back!, nat)
  for x in xs.pop.reverse do
    value := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) nat type x value
    type := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) nat type
  return value

/-- How many numbers a value of this type is: a number, or a tuple of them. -/
partial def numbersIn (type : Expr) : MetaM (Option Nat) := do
  let type ← headForm type
  if type.isConstOf ``Nat then return some 1
  if let .app (.app (.const ``Prod _) first) rest := type then
    if (← headForm first).isConstOf ``Nat then return (← numbersIn rest).map (· + 1)
  return none

/-- A body from its items, in order, and what it ends in: the `Prog`. -/
def assembleOnto (items : Array Item) (last : Expr) : MetaM Expr := do
  let mut prog := last
  for item in items.reverse do
    prog ← match item with
      | .bind value => pure (mkApp2 (mkConst ``Prog.let_) value prog)
      | .req cond data =>
        pure (mkApp3 (mkConst ``Prog.req) cond (← mkListLit (mkConst ``Nat) (data.map mkRawNatLit)) prog)
      | .loop count init words cw cr body =>
        pure (mkAppN (mkConst ``Prog.loop) #[count, ← mkListLit (mkConst ``E) init.toList,
          ← mkListLit (mkConst ``Bool) (words.toList.map bool), ← mkListLit (mkConst ``E) cw.toList,
          ← mkListLit (mkConst ``E) cr.toList, body, prog])
      | .call idx args results =>
        pure (mkApp4 (mkConst ``Prog.call) (mkRawNatLit idx) (← mkListLit (mkConst ``E) args.toList)
          (mkRawNatLit results) prog)
      | _ => throwError "the reader met an item of a `do` function in a body that is none"
  return prog

/-- A body from its items, in order, and what it returns. -/
def assemble (items : Array Item) (outs : List Expr) : MetaM Expr := do
  assembleOnto items (mkApp (mkConst ``Prog.ret) (← mkListLit (mkConst ``E) outs))

/-- The body of a `do` function from its items, in order, and what it
    gives at its end: the `Dp`. -/
def assembleDp (items : Array Item) (outs : List Expr) : MetaM Expr := do
  let mut body := mkApp (mkConst ``Dp.ret) (← mkListLit (mkConst ``E) outs)
  let nats (l : List Nat) : MetaM Expr := mkListLit (mkConst ``Nat) (l.map mkRawNatLit)
  for item in items.reverse do
    body ← match item with
      | .bind value => pure (mkApp2 (mkConst ``Dp.let_) value body)
      | .nat op exact a b => pure (mkApp5 (mkConst ``Dp.nat) (mkConst op) (bool exact) a b body)
      | .throwIf cnd data orElse =>
        pure (mkApp3 (mkConst (if orElse then ``Dp.need else ``Dp.req)) cnd (← nats data.1) body)
      | .join cnd a b results => pure (mkApp5 (mkConst ``Dp.join) cnd a b (mkRawNatLit results) body)
      | .loop count init words cw cr step =>
        pure (mkAppN (mkConst ``Dp.loop) #[count, ← mkListLit (mkConst ``E) init.toList,
          ← mkListLit (mkConst ``Bool) (words.toList.map bool), ← mkListLit (mkConst ``E) cw.toList,
          ← mkListLit (mkConst ``E) cr.toList, step, body])
      | .forl count init words cw cr step =>
        pure (mkAppN (mkConst ``Dp.forl) #[count, ← mkListLit (mkConst ``E) init.toList,
          ← mkListLit (mkConst ``Bool) (words.toList.map bool), ← mkListLit (mkConst ``E) cw.toList,
          ← mkListLit (mkConst ``E) cr.toList, step, body])
      | .fore count init cw cr step =>
        pure (mkAppN (mkConst ``Dp.fore) #[count, ← mkListLit (mkConst ``E) init.toList,
          ← mkListLit (mkConst ``E) cw.toList, ← mkListLit (mkConst ``E) cr.toList, step, body])
      | .call idx args results =>
        pure (mkApp4 (mkConst ``Dp.call) (mkRawNatLit idx) (← mkListLit (mkConst ``E) args.toList)
          (mkRawNatLit results) body)
      | .req .. => throwError "A May function cannot use Outcome.require. How to fix: open Adder.Prelude and use `require! flag`, or `if flag = 0 then throw []`."
      | _ => throwError "the reader met an item of a function that keeps arrays in one that keeps none"
  return body

-- A flat record uses the same slots as its fields in constructor order.
-- Only closed, nondependent fields have a fixed layout.
def recordType (env : Environment) (c : Name) : Bool :=
  isStructure env c && c != ``Call && c != ``PUnit &&
    (env.getModuleIdxFor? c).all fun i =>
      ![`Lean, `Std, `Init, `Adder].contains env.header.moduleNames[i.toNat]!.getRoot

-- Nominal words have one scalar slot, but their constructors and
-- bounds must be exposed when proving a closed helper against that slot.
def frameRecord (env : Environment) (t : Name) : Bool :=
  recordType env t || t == ``U256 || t == ``Word256

def recordFields? (t : Expr) : MetaM (Option (Name × Array Expr)) := do
  if t.isAppOf ``CallArray || t.isConstOf `Adder.Prelude.BytesSlice || t.isConstOf `Adder.Surface.BytesSlice then
    return some (t.getAppFn.constName! ++ `mk, #[mkConst ``Nat, mkConst ``Nat])
  let .const c [] := t | return none
  unless recordType (← getEnv) c do return none
  let ctor := (← getConstInfoInduct c).ctors.head!
  let mut ty := (← getConstInfoCtor ctor).type
  let mut fields := #[]
  while ty.isForall do
    if ty.bindingDomain!.hasLooseBVars then throwError "dependent fields in {c} have no fixed layout"
    fields := fields.push ty.bindingDomain!
    ty := ty.bindingBody!
  return some (ctor, fields)

-- A for-step transfers control to its surrounding loop.
def inlineHelper (env : Environment) (c : Name) : Bool := Id.run do
  let some (.defnInfo f) := env.find? c | return false
  return f.type.getUsedConstants.contains ``ForInStep

/-- The kinds of what a function that keeps arrays passes on: a number,
    an array of numbers, or a tuple of them. -/
partial def kindsOf (type : Expr) : MetaM (Array Bool) := do
  let type ← headForm type
  if type.isConstOf ``Nat || type.isConstOf ``Bool || nominal type then return #[false]
  if isArr type then return #[true]
  if type.isConstOf ``PUnit then return #[]
  if let .app (.app (.const ``Prod _) first) rest := type then
    return (← kindsOf first) ++ (← kindsOf rest)
  if type.isAppOf ``Option then
    let payload ← kindsOf type.appArg!
    if payload.contains true then throwError "an optional loop result cannot own an array"
    return #[false] ++ payload
  if let some (_, fields) ← recordFields? type then
    return (← fields.mapM kindsOf).flatten
  throwError "the reader cannot read {type}: what a function that keeps arrays passes on is a number, {""
    }an array of numbers, or a tuple of them"

/-- Symbolic option after a loop or a join. The flag precedes the payload. -/
def tagged {α : Type} (flag : Nat) (value : α) : Option α :=
  if flag = 0 then none else some value

/-- Reconstruct the source product shape from consecutive slots. -/
partial def stateValue (type : Expr) (xs : Array Expr) : MetaM Expr := do
  let t ← headForm type
  if nominal t then
    -- As with the value atoms, this is symbolic input to the reader only.
    -- The source link is proved for the actual bounded state by loopExc_link.
    let ctor := mkApp (mkAppN (mkConst (t.getAppFn.constName! ++ `mk)) t.getAppArgs) xs[0]!
    return mkApp ctor (← mkFreshExprMVar (← inferType ctor).bindingDomain!)
  if t.isConstOf ``PUnit then return mkConst ``PUnit.unit [1]
  if t.isAppOf ``Prod then
    let (a,b) := (t.getArg! 0, t.appArg!)
    let n := (← kindsOf a).size
    return mkApp4 (mkConst ``Prod.mk [0,0]) a b (← stateValue a xs[:n].toArray) (← stateValue b xs[n:].toArray)
  if t.isAppOf ``Option then
    return mkApp3 (mkConst ``tagged) t.appArg! xs[0]! (← stateValue t.appArg! xs[1:].toArray)
  if let some (ctor, fields) ← recordFields? t then
    let mut args := #[]
    let mut i := 0
    for field in fields do
      let j := i + (← kindsOf field).size
      args := args.push (← stateValue field xs[i:j].toArray)
      i := j
    return mkAppN (mkConst ctor) (t.getAppArgs ++ args)
  return xs[0]!

/-- Numbers and arrays as the tuple of them. -/
def mixed (ks : Array Bool) (xs : Array Expr) : Expr := Id.run do
  let nat := Lean.mkConst ``Nat
  if ks.isEmpty then return mkConst ``PUnit.unit [1]
  let ty (k : Bool) : Expr := if k then mkApp (Lean.mkConst ``Array [.zero]) nat else nat
  let mut (value, type) := (xs.back!, ty ks.back!)
  for i in (List.range (xs.size - 1)).reverse do
    value := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) (ty ks[i]!) type xs[i]! value
    type := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) (ty ks[i]!) type
  return value

def kindsLit (ks : Array Bool) : MetaM Expr := mkListLit (mkConst ``Bool) (ks.toList.map bool)

/-- What a body gives, as an `Ap`. -/
def apRet (vals : Array Expr) : MetaM Expr := do
  return mkApp (mkConst ``Ap.ret) (← mkListLit (mkConst ``Val) vals.toList)

/-- The body of a function that keeps arrays from its items, in order,
    the first variable they bind being `start`, and what it ends in: the
    `Ap`. A variable's number is marked (`varNo`). -/
def assembleAp (items : Array Item) (start : Nat) (last : Expr) : MetaM Expr := do
  let mut d := start
  let mut binds := #[]
  for item in items do
    binds := binds.push d
    d := match item with
      | .bind _ | .wop _ | .aop _ => d + 1
      | .ajoin _ _ _ ks a | .afor _ ks _ _ _ _ _ a | .acall _ _ ks a => a + ks.size
      | _ => d
  let mut body := last
  for i in (List.range items.size).reverse do
    let at_ := varNo binds[i]!
    let some item := items[i]? | continue
    body ← match item with
      | .bind value => pure (mkApp3 (mkConst ``Ap.word) at_ (mkApp (mkConst ``WOp.of) value) body)
      | .wop value => pure (mkApp3 (mkConst ``Ap.word) at_ value body)
      | .aop value => pure (mkApp3 (mkConst ``Ap.arr) at_ value body)
      | .throwIf cnd data orElse =>
        pure (mkApp5 (mkConst ``Ap.req) (bool orElse) cnd (← mkListLit (mkConst ``Nat) (data.1.map mkRawNatLit)) (← mkListLit (mkConst ``E) data.2) body)
      | .ajoin cnd a b ks a_ => pure (mkAppN (mkConst ``Ap.join) #[cnd, a, b, ← kindsLit ks, varNo a_, body])
      | .afor count ks init cw wc ca step a_ =>
        pure (mkAppN (mkConst ``Ap.loop) #[count, ← kindsLit ks, ← mkListLit (mkConst ``Val) init.toList,
          ← mkListLit (mkConst ``E) cw.toList, bool wc, ← mkListLit (mkConst ``Nat) ca.toList, step, varNo a_, body])
      | .acall f args ks a_ =>
        pure (mkAppN (mkConst ``Ap.call) #[mkRawNatLit f, ← mkListLit (mkConst ``Val) args.toList, ← kindsLit ks,
          varNo a_, body])
      | .nat .. => throwError "This array operation needs word arithmetic. How to fix: import Adder.Prelude and open Adder.Prelude for wrapping +, * and -, or write wadd, wmul and wsub."
      | _ => throwError "the reader met an item it does not read in a function that keeps arrays"
  return body

/-- Nat's own operation a term is, on numbers: `+`, `*` or `-`. -/
def naturalOp (v : Expr) : Option Name :=
  let nat (i : Nat) : Bool := (v.getArg! i).isConstOf ``Nat
  if v.getAppNumArgs == 6 && nat 0 && nat 1 && nat 2 then
    if v.isAppOf ``HAdd.hAdd then some ``NOp.add
    else if v.isAppOf ``HMul.hMul then some ``NOp.mul
    else if v.isAppOf ``HSub.hSub then some ``NOp.sub
    else none
  else none

/-- Whether an `E` is a variable, an argument or a number. -/
def isAtom (e : Expr) : Bool := e.isAppOf ``E.var || e.isAppOf ``E.arg || e.isAppOf ``E.num

/-- What a `Cnd` that did not hold says of two `E`s: the first is not
    above the second (`Cnd.fails`). -/
def failed (cnd : Expr) : Option (Expr × Expr) :=
  let two (c : Expr) : Option (Expr × Expr) :=
    if c.isAppOfArity ``Cnd.lt 2 || c.isAppOfArity ``Cnd.le 2 then some (c.appFn!.appArg!, c.appArg!) else none
  if cnd.isAppOfArity ``Cnd.not 1 then two cnd.appArg!
  else (two cnd).map fun (a, b) => (b, a)

/-- Whether what is kept for later under this type gives a `May`: the
    rest of a `do` function. -/
def givesMay (type : Expr) : Bool :=
  let result := type.getForallBody
  result.isAppOf ``May || result.isAppOf ``Except

/-- How many numbers a side of a choice returns: on its first way through,
    the others having been held to as many. -/
partial def returned (side : Expr) : Nat :=
  if side.isAppOfArity ``Prog.ret 1 then (side.appArg!.listLit?.map (·.2.length)).getD 0
  else if side.isAppOfArity ``Prog.req 3 then returned side.appArg!
  else if side.isAppOfArity ``Prog.choice 4 then returned side.appFn!.appArg!
  else 0

/-- The constructor a value is built with, and the value. A known value is
    worked out by Lean first. -/
def constructed (v : Expr) : ReadM (ConstructorVal × Expr) := do
  let v ← if v.hasExprMVar then pure v else headForm v
  if let .const c _ := v.getAppFn then
    if let some (.ctorInfo info) := (← getEnv).find? c then
      if v.getAppNumArgs == info.numParams + info.numFields then return (info, v)
  refuse v "it is not built from what is known as the function is read"

/-- The same equality written as a proposition or as a Boolean test. -/
def natEq? (p : Expr) : MetaM (Option (Expr × Expr)) := do
  unless p.isAppOfArity ``Eq 3 do return none
  let a := p.getArg! 1
  if (← headForm (p.getArg! 0)).isConstOf ``Nat then return some (a, p.appArg!)
  if p.appArg!.isConstOf ``Bool.true &&
      (a.isAppOfArity ``Nat.beq 2 || (a.isAppOfArity ``BEq.beq 4 && (a.getArg! 0).isConstOf ``Nat)) then
    return some (a.appFn!.appArg!, a.appArg!)
  return none

/-- A nested step owns its slots. Only the arguments and continuation
    of its loop are in the enclosing frame. -/
partial def renumberFrame (to : Nat → Nat) (e : Expr) : Expr :=
  e.replace fun x =>
    if x.isAppOfArity ``Ap.loop 9 then
      some (mkAppN x.getAppFn (x.getAppArgs.mapIdx fun i a => if i == 6 then a else renumberFrame to a))
    else match var? x, varNo? x with
    | some n, _ => some (mkApp (mkConst ``E.var) (mkRawNatLit (to n)))
    | _, some n => some (varNo (to n))
    | _, _ => none

def isLane (n : Name) : Bool := n == ``Kernel.preAt || n == ``Precompiles.preWordAt

def isPrecompileCall (n : Name) : Bool :=
  isLane n || n == ``precompileWord || n == ``modexpWord || n == ``Precompiles.tryWord

/-- Source projection for each slot in the flattened state. The default
    values of Nat, Bool, products and options all encode as zero. -/
partial def encodeFields (s : Expr) : MetaM (Array Expr) := do
  let t ← headForm (← inferType s)
  if t.isConstOf ``PUnit then return #[]
  if limbArray t then
    let val ← withLocalDeclD `x t.appArg! fun x => do
      mkLambdaFVars #[x] (← mkAppM ``Word256.val #[x])
    return #[← mkAppM ``Array.map #[val.eta, s]]
  if nominal t then return #[mkApp (mkAppN (mkConst (t.getAppFn.constName! ++ `val)) t.getAppArgs) s]
  if t.isConstOf ``Bool then return #[← mkAppM ``Bool.toNat #[s]]
  if t.isAppOf ``Prod then
    return (← encodeFields (mkProj ``Prod 0 s)) ++ (← encodeFields (mkProj ``Prod 1 s))
  if t.isAppOf ``Option then
    let flag ← mkAppM ``Bool.toNat #[← mkAppM ``Option.isSome #[s]]
    let zero ← mkAppOptM ``default #[some t.appArg!, none]
    return #[flag] ++ (← encodeFields (← mkAppM ``Option.getD #[s, zero]))
  if let some (_, fields) ← recordFields? t then
    return (← (Array.range fields.size).mapM fun i => encodeFields (mkProj t.getAppFn.constName! i s)).flatten
  return #[s]

/-- What kind of function the reader is given. -/
inductive Kind where
  | number | list | outcome | may
  deriving DecidableEq

/-- Whether the function `name` takes the call first, how many numbers it
    takes, which its other parameters must be, and what it returns. -/
def signature (name : Name) : MetaM (Bool × Nat × Kind) := do
  forallTelescope (← getConstInfo name).type fun xs result => do
    let call ← match xs[0]? with
      | some x => pure ((← headForm (← inferType x)).isConstOf ``Call)
      | none => pure false
    let numbers := if call then xs.extract 1 xs.size else xs
    for x in numbers do
      unless (← headForm (← inferType x)).isConstOf ``Nat do
        throwError "the reader cannot read {name}: its parameter {x} is not a number"
    let result ← headForm result
    if result.isConstOf ``Nat then return (call, numbers.size, .number)
    if result.isConstOf ``Outcome then return (call, numbers.size, .outcome)
    if result.isAppOfArity ``Except 2 then
      let words (t : Expr) : MetaM Bool := do
        let t ← headForm t
        return t.isAppOfArity ``List 1 && (← headForm t.appArg!).isConstOf ``Nat
      if (← words result.appFn!.appArg!) && (← words result.appArg!) then return (call, numbers.size, .may)
    if result.isAppOfArity ``List 1 && (← headForm result.appArg!).isConstOf ``Nat then return (call, numbers.size, .list)
    throwError "the reader cannot read {name}: it returns neither a number, a list of numbers, an Outcome nor a `May (List Nat)`"

/-- The definitions `name` reaches that are no part of Lean or of this
    library, itself first. -/
partial def reached (name : Name) : CoreM (Array Name) := do
  let env ← getEnv
  let ours (c : Name) : Bool := plainFn.hasTag env c || match env.getModuleIdxFor? c with
    | some i => ![`Init, `Std, `Lean, `Adder].contains env.header.moduleNames[i.toNat]!.getRoot
    | none => true
  let rec go (c : Name) (met : Array Name) : Array Name := Id.run do
    let mut met := met
    let some (.defnInfo info) := env.find? c | return met
    for used in info.value.getUsedConstants do
      if met.contains used || !ours used then continue
      met := go used (met.push used)
    return met
  return go name #[name]

def checkControl (name : Name) : MetaM Unit := do
  let env ← getEnv
  let defs ← reached name
  for n in defs do
    let some (.defnInfo d) := env.find? n | continue
    let used := d.value.getUsedConstants
    if [``ForIn.forIn, ``ForIn'.forIn', ``loopExc, ``loopId].any used.contains then
      throwError "legacy do-loop/ForIn is unsupported in '{n}', use adder_do"

    -- Hand-written Core terms bypass adder_do's operand elaborator.
    -- Check scalar helpers before lowerValue can expand their definitions.
    if used.any (fun op => op.getPrefix == `Adder.Core && op != ``Core.rangeMay && op != ``Core.rangePure) then
      for c in used do
        unless defs.contains c do continue
        let some (.defnInfo helper) := env.find? c | continue
        let t := helper.type.getForallBody
        if t.isConstOf ``Nat || t.isConstOf ``Bool then
          Surface.Forward.checkHelper env c 12

def eqRhs (pf : Expr) : MetaM Expr := do
  let e := (← inferType pf).appArg!
  if e.isLet then return e.letBody!.instantiate1 e.letValue!
  return e.headBeta

end Adder.Read
