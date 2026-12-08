/-
Reads an ordinary Lean function as a kernel.

`plain_kernel f`, for a function `f` of numbers that returns a number, a
list of numbers or an `Outcome`, declares

    f.read     the modulus and the body, as the reader found them
    f.expr     the body as bindings, requirements and what it returns
               (`Expr.lean`), its parameters the calldata words at 4, 36, …,
               after the call itself if the function takes it first
    f.link     that body is the function, by unfolding alone, with the
               modulus the function's field arithmetic names
    f.kernel   the kernel its nodes are
    f.ordered  those nodes read only earlier nodes
    f.denote   `denote f.kernel cd = f (cd 4) (cd 36) …`, or for a function
               that returns an `Outcome`,
    f.outcome  `outcome f.kernel cd = f (cd 4) (cd 36) …`

so that a theorem about `f.kernel`'s bytecode becomes one about `f`.

A function marked `@[plain_fn]`, of numbers, that returns a number or a
tuple of numbers, is kept a function of the kernel where `f` or another
such function calls it: its body is read once, on its own, and each use is
a call. Its arguments and its results are words. `f` then gets a second
kernel, `f.placed.kernel` with `f.placed.denote` or `f.placed.outcome`,
where every function is written out where it is called, as with no mark:
both theorems state `f`, so which kernel the bytes were laid out from does
not show in what is proved of them. The optimizer lays out both and keeps
the cheaper. `plain_kernel f called` declares the first alone, for a
function whose second kernel is not wanted: reading that one costs what a
kernel of its size costs, which may be many times the first. A loop inside
a loop is written as a loop in a function that
the outer loop's body calls.

The function is written with the operations of `Plain.lean`, `let`, and
anything Lean can work out while the function is read: other functions,
pairs and structures of numbers and `match` on them, lists of constants
and what walks them (`List.foldl`). The reader follows the function as
Lean would evaluate it, with the numbers it does not know (the parameters,
and what an operation leaves from them) standing for themselves. Each
number that gets a name (a `let`, an argument of a function, a component
of a pair) becomes one binding of the body, in the order it is met. A
`match` or a recursion on a number that is not known then is refused, as is
a number of 2^256 or more: a word cannot hold it. A kernel has one modulus:
`fadd` and the like are modulo p, `Mod.add m` and the like modulo the `m`
they name, and a function that names two is refused.

`iterate n init step` on a number `n` not known as the function is read is
a loop of the kernel. Its step is read once, as a body of its own, and what
the step takes from outside the loop is listed for the kernel to carry in
its state. The kernel keeps a component of the state as a residue where it
is field arithmetic from the start and after each turn, and as the word it
is anywhere else; what is taken from outside it keeps as a residue where
the step gives it to field arithmetic alone, and else as a word. On a
number of turns that is known, `iterate` is written out like any recursion.

A function may take the call first, `cd : Call`: then `cd o` is a calldata
word at an offset that may be computed, `dataSize cd` and `callValue cd`
are the call's two numbers, `keccakOf cd [(a, start, len), ...]` is the hash
of bytes of words, and `keccak cd [a, b]` is the hash of two words
(or of one).

Nothing here is trusted: what it declares, Lean's kernel checks. It enters a
`let`, a function and the arm of a `match` without substituting into them,
and keeps an argument that is a function, or the rest of a body that may
revert, as it is written until it is used. So its work grows with what it
reads and not with its square.
-/
import Lean
import Adder.Expr
import Adder.PlainProps

namespace Adder.Read

open Lean Meta Elab Term Command

/-- The operations on words, each with the instruction it is. -/
def words : List (Name × Name) := [
  (``wadd, ``Op.add), (``wmul, ``Op.mul), (``wsub, ``Op.sub), (``wdiv, ``Op.div), (``wmod, ``Op.mod),
  (``waddmod, ``Op.addmod), (``wmulmod, ``Op.mulmod), (``wexp, ``Op.exp), (``wlt, ``Op.lt), (``weq, ``Op.eq),
  (``wiszero, ``Op.iszero), (``wand, ``Op.and), (``wor, ``Op.or), (``wxor, ``Op.xor), (``wnot, ``Op.not),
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

/-- `@[plain_fn]` on a function of numbers that returns a number or a tuple
    of numbers: where another function calls it, the reader keeps it a
    function of the kernel, read once and called, and does not write it out
    where it is called. Nothing else changes: what the kernel's theorem
    says is the function that calls it, as written. -/
initialize plainFn : TagAttribute ←
  registerTagAttribute `plain_fn "a function the reader keeps as a function of the kernel"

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

abbrev ReadM := StateRefT Reading MetaM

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

/-- The term `e`, with `env` for its variables, to be read where it is used. -/
def keep (env : Array Expr) (type e : Expr) : ReadM Expr := do
  if let .bvar i := e then
    if let some v := env[env.size - 1 - i]? then return v
  let m ← mkFreshExprMVar type .syntheticOpaque
  modify fun s => { s with later := s.later.insert m.mvarId! (env, e) }
  return m

/-- A term with nothing in it that is not known as the function is read. -/
def known (e : Expr) : Bool := !e.hasLooseBVars && !e.hasExprMVar

/-- The value of a number that is known. It must be a word. -/
def number (e : Expr) : ReadM Nat := do
  let n ← match e, e.nat? with
    | .lit (.natVal n), _ => pure n
    | _, some n => pure n
    | _, none =>
      try unsafe evalExpr Nat (mkConst ``Nat) e
      catch _ => refuse e "it is not a number Lean can compute"
  unless n < 2 ^ 256 do
    throwError "the reader cannot read the number {n}: a word is below 2^256"
  return n

/-- Field arithmetic modulo `m` was read: a function has one modulus. -/
def modulo (m : Nat) : ReadM Unit := do
  if m == 0 then throwError "the reader cannot read arithmetic modulo 0"
  match (← get).modulus with
  | none => modify fun s => { s with modulus := some m }
  | some other =>
    unless other == m do
      throwError "the reader cannot read a function with two moduli, {other} and {m}: a kernel has one, {""
        }and `waddmod` and `wmulmod` take any"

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
  let nat := Lean.mkConst ``Nat
  let mut (value, type) := (xs.back!, nat)
  for x in xs.pop.reverse do
    value := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) nat type x value
    type := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) nat type
  return value

/-- How many numbers a value of this type is: a number, or a tuple of them. -/
partial def numbersIn (type : Expr) : MetaM (Option Nat) := do
  let type ← whnf type
  if type.isConstOf ``Nat then return some 1
  if let .app (.app (.const ``Prod _) first) rest := type then
    if (← whnf first).isConstOf ``Nat then return (← numbersIn rest).map (· + 1)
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
  return prog

/-- A body from its items, in order, and what it returns. -/
def assemble (items : Array Item) (outs : List Expr) : MetaM Expr := do
  assembleOnto items (mkApp (mkConst ``Prog.ret) (← mkListLit (mkConst ``E) outs))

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
  let v ← if v.hasExprMVar then pure v else whnf v
  if let .const c _ := v.getAppFn then
    if let some (.ctorInfo info) := (← getEnv).find? c then
      if v.getAppNumArgs == info.numParams + info.numFields then return (info, v)
  refuse v "it is not built from what is known as the function is read"

mutual

/-- What `e` is, once nothing more can be done at its head: a term that is
    known, a number not known, an operation of `Plain.lean`, a constructor
    with what it holds, or a function. `env` is what the variables bound
    around `e` are, the innermost last. Bindings and requirements met on the
    way join the body. -/
partial def head (env : Array Expr) (e : Expr) : ReadM Expr := do
  match e with
  | .mdata _ b => head env b
  | .bvar i =>
    let some v := env[env.size - 1 - i]? | refuse e "a variable is not bound"
    if v.isMVar then head #[] v else return v
  | .letE _ type value body _ =>
    let x ← bind env (type.instantiateRev env) value
    head (env.push x) body
  | .lam .. | .forallE .. | .sort .. | .lit .. => return e.instantiateRev env
  | .proj _ i s =>
    let (info, v) ← constructed (← head env s)
    head #[] v.getAppArgs[info.numParams + i]!
  | .fvar .. => refuse e
  | .mvar .. | .const .. | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .lam .. => enter env fn env args 0
    | .const name us =>
      if isOperation name then return e.instantiateRev env
      -- A loop, unless the number of turns is known: then it is written out.
      if name == ``iterate && args.size == 4 && !known (args[1]!.instantiateRev env) then return ← loop env args
      if name == ``Outcome.require && args.size == 3 then
        let (cond, _) ← nat env args[0]!
        let bytes := args[1]!.instantiateRev env
        unless known bytes do refuse bytes "the bytes of a revert are fixed"
        let data ←
          try unsafe evalExpr (List Nat) (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)) bytes
          catch _ => refuse bytes
        if (← get).side then
          return mkApp3 (mkConst ``Prog.req) cond (← mkListLit (mkConst ``Nat) (data.map mkRawNatLit))
            (← side env args[2]!)
        modify fun s => { s with items := s.items.push (.req cond data) }
        return ← head env args[2]!
      -- A choice between outcomes by what is not known: one by what is
      -- known is Lean's to take, below, whatever it is written with.
      if name == ``_root_.ite && args.size == 5 && !known (args[1]!.instantiateRev env) then
        if (← whnf (args[0]!.instantiateRev env)).isConstOf ``Outcome then return ← choice env args
      if (← getEnv).find? name matches some (.ctorInfo _) then return e.instantiateRev env
      if let some info ← getMatcherInfo? name then return ← arm env name us info args
      if known e then return e
      let args := args.map (·.instantiateRev env)
      if args.all (!·.hasExprMVar) then return mkAppN fn args
      -- A function kept as one: a call, unless every function is written out.
      if !(← get).placed && plainFn.hasTag (← getEnv) name then
        if let some v ← call name us args then return v
      match ← getConstInfo name with
      | .defnInfo info =>
        if hasSmartUnfoldingDecl (← getEnv) name then
          -- A recursive function: Lean unfolds it one step, on arguments
          -- named first so that nothing is computed twice.
          let app := mkAppN fn (← bindAll (← inferType fn) args)
          let some next ← unfoldDefinition? app | refuse app "it recurses on what is not known"
          head #[] next
        else enter #[] (info.value.instantiateLevelParams info.levelParams us) #[] args 0
      | .recInfo _ =>
        let app := mkAppN fn args
        let next ← whnfCore app
        if next == app then refuse app "it takes apart what is not known"
        head #[] next
      | _ => refuse (mkAppN fn args)
    | .mvar m =>
      if let some (kept, term) := (← get).later[m]? then return ← enter kept term env args 0
      if args.isEmpty then return e else refuse (mkAppN fn (args.map (·.instantiateRev env)))
    | _ =>
      -- The function is itself to be worked out: a variable, a projection.
      let f ← if let .bvar i := fn then pure (env[env.size - 1 - i]?.getD fn) else head env fn
      if args.isEmpty then return f
      if let .mvar m := f then
        if let some (kept, term) := (← get).later[m]? then return ← enter kept term env args 0
      unless f.isLambda || f.getAppFn.isConst do refuse (mkAppN f (args.map (·.instantiateRev env)))
      head #[] (mkAppN f (args.map (·.instantiateRev env)))

/-- A side of a choice between outcomes, as a `Prog`: its requirements,
    then what it returns, or a choice again. -/
partial def side (env : Array Expr) (e : Expr) : ReadM Expr := do
  let v ← head env e
  if v.isAppOf ``Prog.req || v.isAppOf ``Prog.choice then return v
  unless v.isAppOfArity ``Outcome.returns 1 do
    refuse v "a function that returns an Outcome ends in `.returns`"
  return mkApp (mkConst ``Prog.ret) (← mkListLit (mkConst ``E) (← items (← head #[] v.appArg!)))

/-- A choice between outcomes by whether a number not known is zero,
    `args` being those of the `ite`. Each side is read as one, the side
    where the number is not zero first, and what is bound on the way
    joins the body before the choice: a binding cannot fail. -/
partial def choice (env : Array Expr) (args : Array Expr) : ReadM Expr := do
  let prop := args[1]!.instantiateRev env
  let how := "a choice between outcomes is by a number: `if t = 0` or `if t ≠ 0`"
  let equation (p : Expr) : Option (Expr × Expr) :=
    if p.isAppOfArity ``Eq 3 then some (p.appFn!.appArg!, p.appArg!) else none
  let (ne, sides) :=
    if prop.isAppOfArity ``Ne 3 then (true, some (prop.appFn!.appArg!, prop.appArg!))
    else if prop.isAppOfArity ``Not 1 then (true, equation prop.appArg!)
    else (false, equation prop)
  let some (t, zero) := sides | refuse prop how
  unless (← whnf (← inferType t)).isConstOf ``Nat && known zero do refuse prop how
  unless (← number zero) == 0 do refuse prop how
  let (c, _) ← nat #[] t
  -- The test under a name: each requirement of a side reads it.
  let c ← if c.isAppOf ``E.var || c.isAppOf ``E.arg then pure c else do
    let d := (← get).depth
    modify fun s => { s with items := s.items.push (.bind c), depth := d + 1 }
    pure (mkApp (mkConst ``E.var) (mkRawNatLit d))
  let was := (← get).side
  modify fun s => { s with side := true }
  let a ← side env (if ne then args[3]! else args[4]!)
  let b ← side env (if ne then args[4]! else args[3]!)
  modify fun s => { s with side := was }
  unless returned a == returned b do
    throwError "the reader cannot read a choice between outcomes: one side returns {returned a} numbers {""
      }and the other {returned b}"
  return mkApp4 (mkConst ``Prog.choice) (bool ne) c a b

/-- The body of the function `f` (bound in `fenv`), its parameters bound to
    the arguments from number `i` on (bound in `aenv`). -/
partial def enter (fenv : Array Expr) (f : Expr) (aenv : Array Expr) (args : Array Expr) (i : Nat) :
    ReadM Expr := do
  if i == args.size then return ← head fenv f
  match f with
  | .mdata _ b => enter fenv b aenv args i
  | .lam _ type body _ =>
    let x ← bind aenv (type.instantiateRev fenv) args[i]!
    enter (fenv.push x) body aenv args (i + 1)
  | _ =>
    let g ← head fenv f
    unless g.isLambda || g.getAppFn.isConst do refuse g "it is not a function"
    head #[] (mkAppN g (args[i:].toArray.map (·.instantiateRev aenv)))

/-- A call of the function `name`, kept as a function of the kernel. Its
    body is read once, where it is first called, on arguments that stand
    for themselves, as a body of its own: it sees nothing but them and the
    call, where it takes one, which must be the call the kernel's function
    is given. The arguments and the results are words. Nothing where the
    function is given only some of its arguments: then it is written out. -/
partial def call (name : Name) (us : List Level) (args : Array Expr) : ReadM (Option Expr) := do
  let fail {α : Type} (why : String) : ReadM α :=
    throwError "the reader cannot read a call of {name}, a function kept as one (`plain_fn`): {why}"
  let .defnInfo info ← getConstInfo name | fail "it is no definition"
  -- Which parameters are the call, the others being numbers.
  let (takes, results) ← forallTelescope info.type fun xs result => do
    let mut takes := #[]
    for x in xs do
      let type ← whnf (← inferType x)
      unless type.isConstOf ``Nat || type.isConstOf ``Call do fail "its parameters are not all numbers, or the call"
      takes := takes.push (type.isConstOf ``Call)
    let some results ← numbersIn result | fail "it returns neither a number nor a tuple of numbers"
    return (takes, results)
  if args.size < takes.size then return none
  if args.size > takes.size then fail "it is given more than it takes"
  if hasSmartUnfoldingDecl (← getEnv) name then fail "it is defined by recursion"
  for i in [:takes.size] do
    if takes[i]! then
      unless some args[i]! == (← get).call do fail "it is given a call that is not the one the function is given"
  let numbers := (args.zip takes).filterMap fun (arg, call) => if call then none else some arg
  let k := numbers.size
  let given ← numbers.mapM fun arg => do return (← nat #[] arg).1
  let idx ← match (← get).fns.find? (·.1 == name) with
    | some (_, idx, _, _, _) => pure idx
    | none =>
      -- The body, read on its own from parameters that are its first variables.
      let outer ← get
      set { outer with items := #[], depth := k, level := 0, side := false, carried := #[], chosen := #[] }
      let mut params := #[]
      for i in [:takes.size] do
        if takes[i]! then params := params.push args[i]!
        else params := params.push (← newAtom (mkApp (mkConst ``E.var) (mkRawNatLit (params.size - (takes.extract 0 i).count true))) false)
      let outs ← parts results #[] (mkAppN (info.value.instantiateLevelParams info.levelParams us) params)
      let inner ← get
      for item in inner.items do
        if item matches .req .. then fail "it requires"
      let body ← assemble inner.items (outs.toList.map (·.1))
      -- Its body comes after those of its own loops, which come after the
      -- functions read so far, those it calls among them.
      let loops := (inner.items.filter (· matches .loop ..)).size
      let idx := inner.bodies + loops
      set { outer with atoms := inner.atoms, later := inner.later, modulus := inner.modulus, residues := inner.residues,
                       fns := inner.fns.push (name, idx, k, results, body), bodies := idx + 1 }
      pure idx
  let d := (← get).depth
  modify fun s => { s with items := s.items.push (.call idx given results), depth := d + results }
  let mut out := #[]
  for j in [:results] do out := out.push (← newAtom (mkApp (mkConst ``E.var) (mkRawNatLit (d + j))) false)
  return some (tuple out)

/-- A `match`: Lean finds the arm from what the discriminants are built
    with, and the reader enters that arm with what they hold. -/
partial def arm (env : Array Expr) (name : Name) (us : List Level) (info : MatcherInfo)
    (args : Array Expr) : ReadM Expr := do
  let first := info.numParams + 1 + info.numDiscrs
  let alts := info.altInfos.size
  if args.size < first + alts then return (mkAppN (mkConst name us) args).instantiateRev env
  let mut front := args[:info.numParams + 1].toArray.map (·.instantiateRev env)
  for discr in args[info.numParams + 1:first] do
    let discr := discr.instantiateRev env
    front := front.push (← if known discr then pure discr else do bind #[] (← inferType discr) discr)
  let matcher ← instantiateValueLevelParams (← getConstInfo name) us
  let partly := mkAppN matcher front
  let (taken, held) ← forallBoundedTelescope (← inferType partly) (some alts) fun hs _ => do
    let chosen ← whnf (mkAppN partly hs)
    let some taken := hs.findIdx? (· == chosen.getAppFn)
      | refuse front[info.numParams + 1]! "which arm of a match it takes is not known as the function is read"
    return (taken, chosen.getAppArgs)
  -- The arm takes what the pattern binds; anything after the arms is an
  -- argument of what the `match` gives.
  enter env args[first + taken]! #[] (held ++ args[first + alts:].toArray.map (·.instantiateRev env)) 0

/-- What a variable of this type is bound to, from `e`: a number under a
    name; a function, or the rest of a body that may revert, kept to be
    read where it is used; and anything else taken apart as far as it is
    built, each number in it under a name. -/
partial def bind (env : Array Expr) (type : Expr) (e : Expr) : ReadM Expr := do
  let type ← whnf type
  if type.isConstOf ``Nat then return ← named (← nat env e)
  if known e then return e
  if type.isForall || type.isConstOf ``Outcome then return ← keep env type e
  if type.isSort || (← isProp type) then return e.instantiateRev env
  apart (← head env e)

/-- A value with each number in it under a name. -/
partial def apart (v : Expr) : ReadM Expr := do
  unless v.hasExprMVar do return v
  let .const c us := v.getAppFn | return v
  let some (.ctorInfo info) := (← getEnv).find? c | return v
  let args := v.getAppArgs
  unless args.size == info.numParams + info.numFields do return v
  let params := args[:info.numParams].toArray
  let type ← instantiateForall (info.type.instantiateLevelParams info.levelParams us) params
  return mkAppN (mkAppN v.getAppFn params) (← bindAll type args[info.numParams:].toArray)

/-- The arguments of a function of this type, each bound as its type says. -/
partial def bindAll (type : Expr) (args : Array Expr) : ReadM (Array Expr) := do
  let mut type := type
  let mut bound := #[]
  for arg in args do
    unless type.isForall do type ← whnf type
    let .forallE _ domain rest _ := type | refuse type "it takes no argument"
    let x ← bind #[] domain arg
    bound := bound.push x
    type := rest.instantiate1 x
  return bound

/-- A number as an `E`, and whether it is a field element. -/
partial def nat (env : Array Expr) (e : Expr) : ReadM (Expr × Bool) := do
  let v ← head env e
  -- What is read of the call the function is given.
  if v.isAppOfArity ``Call.word 2 then
    unless some v.appFn!.appArg! == (← get).call do refuse v "it is not the call the function is given"
    let (o, _) ← nat #[] v.appArg!
    -- At an offset that is known, a calldata word like an argument.
    if let some c := num? o then return (mkApp (mkConst ``E.arg) (mkRawNatLit c), false)
    return (mkApp (mkConst ``E.read) o, false)
  if v.isAppOfArity ``dataSize 1 || v.isAppOfArity ``callValue 1 then
    unless some v.appArg! == (← get).call do refuse v "it is not the call the function is given"
    return (mkConst (if v.isAppOfArity ``dataSize 1 then ``E.size else ``E.value), false)
  if v.isAppOfArity ``keccak 2 then
    unless some v.appFn!.appArg! == (← get).call do refuse v "it is not the call the function is given"
    match ← items (← head #[] v.appArg!) with
    | [a] => return (mkApp (mkConst ``E.hash1) a, false)
    | [a, b] => return (mkApp2 (mkConst ``E.hash2) a b, false)
    | _ => refuse v "a hash is of one word or of two"
  if v.isAppOfArity ``keccakOf 2 then
    unless some v.appFn!.appArg! == (← get).call do refuse v "it is not the call the function is given"
    let given ← hashParts (← head #[] v.appArg!)
    let pair := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
    let cuts := given.foldr (fun (_, start, len) rest =>
        mkApp3 (mkConst ``List.cons [0]) pair
          (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkRawNatLit start) (mkRawNatLit len)) rest)
      (mkApp (mkConst ``List.nil [0]) pair)
    let words : Expr := given.foldr (fun part rest => mkApp2 (mkConst ``E.more) part.1 rest) (Lean.mkConst ``E.last)
    return (mkApp2 (mkConst ``E.hashOf) words cuts, false)
  unless v.hasExprMVar do
    -- A number known as the function is read: Lean computes it. Where it
    -- is an operation, what the operation takes must be words too.
    if let .const name _ := v.getAppFn then
      if isOperation name && name != ``entryAt && name != ``Mod.entry then
        for arg in v.getAppArgs do discard <| number arg
    return (mkApp (mkConst ``E.num) (mkRawNatLit (← number v)), false)
  if let .mvar m := v then
    let some (x, field, level) := (← get).atoms[m]? | refuse v
    if level == (← get).level then return (x, field)
    -- From outside the loop whose body this is: the body takes it along.
    -- Whether as a residue or as the word it is, is settled once the body
    -- is read; until then it counts as a field element.
    let at_ ← match (← get).carried.idxOf? x with
      | some i => pure i
      | none => modifyGet fun s => (s.carried.size, { s with carried := s.carried.push x })
    return (mkApp (mkConst ``E.var) (mkRawNatLit (carriedFrom + at_)), true)
  let .const name _ := v.getAppFn | refuse v "it is not a number written with the operations of Plain.lean"
  -- Field arithmetic names its modulus first, or is modulo p.
  let (name, operands) ← match modular.lookup name with
    | some same =>
      let some m := v.getAppArgs[0]? | refuse v
      unless known m do refuse m "a modulus is a number known as the function is read"
      modulo (← number m)
      pure (same, v.getAppArgs.extract 1 v.getAppNumArgs)
    | none =>
      if name == ``fadd || name == ``fmul || name == ``fneg || name == ``felt || name == ``entryAt then modulo P
      pure (name, v.getAppArgs)
  if name == ``entryAt then
    let #[table, turn] := operands | refuse v
    unless known table do refuse table "a table is constants"
    let entries ←
      try unsafe evalExpr (List Nat) (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)) table
      catch _ => refuse table
    for entry in entries do
      unless entry < 2 ^ 256 do throwError "the reader cannot read the number {entry}: a word is below 2^256"
    unless (← nat #[] turn).1 == turnsLeft do refuse v "a table is read by the turns a loop has left"
    return (mkApp (mkConst ``E.pick) (← mkListLit (mkConst ``Nat) (entries.map mkRawNatLit)), true)
  let args ← operands.mapM (nat #[])
  -- A field operation takes a word as an operand to read as a field element.
  match name, args with
  | ``felt, #[(a, _)] => return (mkApp (mkConst ``E.felt) a, true)
  | ``choose, #[(c, _), (x, kx), (y, ky)] => return (mkApp3 (mkConst ``E.ite) c x y, kx && ky)
  | ``fadd, #[(a, ka), (b, kb)] => return (mkApp4 (mkConst ``E.fadd) (bool !ka) (bool !kb) a b, true)
  | ``fmul, #[(a, ka), (b, kb)] => return (mkApp4 (mkConst ``E.fmul) (bool !ka) (bool !kb) a b, true)
  | ``fneg, #[(a, ka)] => return (mkApp2 (mkConst ``E.fneg) (bool !ka) a, true)
  | _, _ =>
    let some (_, op) := words.find? (·.1 == name)
      | refuse v "it is not a number written with the operations of Plain.lean"
    match args with
    | #[(a, _)] => return (mkApp2 (mkConst ``E.op1) (mkConst op) a, false)
    | #[(a, _), (b, _)] => return (mkApp3 (mkConst ``E.op2) (mkConst op) a b, false)
    | #[(a, _), (b, _), (c, _)] => return (mkApp4 (mkConst ``E.op3) (mkConst op) a b c, false)
    | _ => refuse v

/-- The `k` numbers of a loop's state: a number, or a tuple of them. -/
partial def parts (k : Nat) (env : Array Expr) (e : Expr) : ReadM (Array (Expr × Bool)) := do
  if k == 1 then return #[← nat env e]
  let (info, v) ← constructed (← head env e)
  unless info.name == ``Prod.mk do refuse v "it is not a tuple of numbers"
  return #[← nat #[] v.appFn!.appArg!] ++ (← parts (k - 1) #[] v.appArg!)

/-- `iterate n init step`: a loop of the body. `step` is read once, on a
    state and a number of turns left that stand for themselves, as a body
    of its own; what it takes from outside the loop is listed. -/
partial def loop (env : Array Expr) (args : Array Expr) : ReadM Expr := do
  let fail {α : Type} (why : String) : ReadM α := throwError "the reader cannot read a loop: {why}"
  if (← get).level > 0 then fail "it is inside a loop's body: put it in a function the body calls (`plain_fn`)"
  let count := (← nat env args[1]!).1
  -- The state: a number or a tuple of them.
  let k ← size (← whnf (args[0]!.instantiateRev env)) fail
  -- Whether a number is field arithmetic the kernel has a node of.
  let arithmetic (v : Expr × Bool) : ReadM Bool := do
    return v.2 && !isCarried v.1 && !v.1.isAppOf ``E.ite && !(← get).chosen.contains v.1 && v.1 != turnsLeft
  let starts ← parts k env args[2]!
  let startField ← starts.mapM arithmetic
  -- The body, read on its own: the state is its first variables.
  let outer ← get
  set { outer with items := #[], depth := k, level := 1, side := false, carried := #[], chosen := #[] }
  let mut state := #[]
  for i in [:k] do state := state.push (← newAtom (mkApp (mkConst ``E.var) (mkRawNatLit i)) true)
  let step := mkApp2 (args[3]!.instantiateRev env) (← newAtom turnsLeft false) (tuple state)
  let nexts ← parts k #[] step
  let nextField ← nexts.mapM arithmetic
  let inner ← get
  -- A component is kept as a residue where it starts as one and each turn
  -- leaves one: field arithmetic, or a number below the modulus. A turn
  -- that leaves another component as it is leaves what that one is.
  let m := inner.modulus.getD P
  let small (v : Expr × Bool) : Bool := (num? v.1).any (· < m)
  -- And the body reads it only as an operand of field arithmetic: an
  -- argument of a call is a word.
  let read := (inner.items.foldl (fun acc item => match item with
      | .bind value => wordUses value acc
      | .call _ args _ => args.foldl (fun acc a => wordUses a acc) acc
      | _ => acc) #[])
  let read := nexts.foldl (fun acc v => if (var? v.1).isSome then acc else wordUses v.1 acc) read
  let mut residue := (Array.range k).map fun i =>
    (startField[i]! || small starts[i]!) && (nextField[i]! || small nexts[i]!) && !read.contains i
  for _ in [:k] do
    residue := (Array.range k).map fun i =>
      residue[i]! && ((var? nexts[i]!.1).all fun j => j ≥ k || residue[j]!)
  let kept (v : Expr × Bool) (i : Nat) : ReadM Expr := do
    match num? v.1, residue[i]! with
    | some c, true =>
      modify fun s => { s with residues := s.residues.push c }
      return mkApp (mkConst ``E.felt) v.1
    | _, _ => return v.1
  let mut init := #[]
  let mut next := #[]
  for i in [:k] do
    init := init.push (← kept starts[i]! i)
    next := next.push (← kept nexts[i]! i)
  let inner ← get
  set { outer with atoms := inner.atoms, later := inner.later, modulus := inner.modulus, residues := inner.residues,
                   fns := inner.fns, bodies := inner.bodies }
  -- What the body takes from outside it knows by its residue, unless it
  -- reads it anywhere but as an operand of field arithmetic: then the
  -- kernel carries the word. Those come first.
  let values := next ++ inner.items.flatMap fun
    | .bind value => #[value]
    | .call _ args _ => args
    | _ => #[]
  let uses := values.foldl (fun acc e => wordUses e acc) #[]
  let asWord (i : Nat) : Bool := uses.contains (carriedFrom + i)
  let order := ((List.range inner.carried.size).filter asWord ++ (List.range inner.carried.size).filter (!asWord ·)).toArray
  let words := (order.filter asWord).size
  -- The body's own variables come after what it takes from outside.
  let renumber (e : Expr) : Expr := e.replace fun x =>
    match var? x with
    | some n =>
      let n := if n ≥ carriedFrom then k + (order.idxOf? (n - carriedFrom)).getD 0
        else if n ≥ k then n + inner.carried.size else n
      some (mkApp (mkConst ``E.var) (mkRawNatLit n))
    | none => none
  -- A variable the kernel keeps as a word is read as a residue where field arithmetic takes it.
  let isWord (n : Nat) : Bool := if n < k then !residue[n]! else n < k + words
  let final (e : Expr) : Expr := reflag isWord (renumber e)
  let mut body := mkApp (mkConst ``Prog.ret) (← mkListLit (mkConst ``E) (next.toList.map final))
  for item in inner.items.reverse do
    match item with
    | .bind value => body := mkApp2 (mkConst ``Prog.let_) (final value) body
    | .call idx args results =>
      body := mkApp4 (mkConst ``Prog.call) (mkRawNatLit idx) (← mkListLit (mkConst ``E) (args.toList.map final))
        (mkRawNatLit results) body
    | _ => fail "its body requires, or holds a loop: a loop inside a loop is one in a function the body calls"
  let carried := order.map (inner.carried[·]!)
  modify fun s => { s with
    items := s.items.push (.loop count init (residue.map (!·)) (carried.extract 0 words) (carried.extract words carried.size) body),
    depth := s.depth + k }
  let mut ended := #[]
  for i in [:k] do
    ended := ended.push (← newAtom (mkApp (mkConst ``E.var) (mkRawNatLit (outer.depth + i))) residue[i]!)
  return tuple ended
where
  /-- How many numbers a state of this type is. -/
  size (type : Expr) (fail : String → ReadM Nat) : ReadM Nat := do
    if type.isConstOf ``Nat then return 1
    if let .app (.app (.const ``Prod _) first) rest := type then
      if (← whnf first).isConstOf ``Nat then return 1 + (← size (← whnf rest) fail)
    fail "its state is neither a number nor a tuple of numbers"

/-- The parts of a hash: of each, the word as an `E`, and its first byte
    and how many, which are numbers known as the function is read. -/
partial def hashParts (v : Expr) : ReadM (List (Expr × Nat × Nat)) := do
  let (info, v) ← constructed v
  if info.name == ``List.nil then return []
  unless info.name == ``List.cons do refuse v "it is not a list of the parts of a hash"
  let (_, part) ← constructed (← head #[] v.appFn!.appArg!)
  let (word, _) ← nat #[] part.appFn!.appArg!
  let (_, cut) ← constructed (← head #[] part.appArg!)
  let (start, _) ← nat #[] cut.appFn!.appArg!
  let (len, _) ← nat #[] cut.appArg!
  let (some start, some len) := (num? start, num? len)
    | refuse part "which bytes of a word a hash takes is not known as the function is read"
  if start + len > 32 then refuse part "a word has 32 bytes"
  return (word, start, len) :: (← hashParts (← head #[] v.appArg!))

/-- The numbers of a list, each as an `E`. -/
partial def items (v : Expr) : ReadM (List Expr) := do
  let (info, v) ← constructed v
  if info.name == ``List.nil then return []
  unless info.name == ``List.cons do refuse v "it is not a list of numbers"
  let (item, _) ← nat #[] v.appFn!.appArg!
  return item :: (← items (← head #[] v.appArg!))

end

/-- What kind of function the reader is given. -/
inductive Kind where
  | number | list | outcome
  deriving DecidableEq

/-- Whether the function `name` takes the call first, how many numbers it
    takes, which its other parameters must be, and what it returns. -/
def signature (name : Name) : MetaM (Bool × Nat × Kind) := do
  forallTelescope (← getConstInfo name).type fun xs result => do
    let call ← match xs[0]? with
      | some x => pure ((← whnf (← inferType x)).isConstOf ``Call)
      | none => pure false
    let numbers := if call then xs.extract 1 xs.size else xs
    for x in numbers do
      unless (← whnf (← inferType x)).isConstOf ``Nat do
        throwError "the reader cannot read {name}: its parameter {x} is not a number"
    let result ← whnf result
    if result.isConstOf ``Nat then return (call, numbers.size, .number)
    if result.isConstOf ``Outcome then return (call, numbers.size, .outcome)
    if result.isAppOfArity ``List 1 && (← whnf result.appArg!).isConstOf ``Nat then return (call, numbers.size, .list)
    throwError "the reader cannot read {name}: it returns neither a number, a list of numbers nor an Outcome"

/-- The function `name` as its modulus and a `Prog`, its parameters the
    calldata words. A function with no field arithmetic has p for a modulus. -/
def readFunction (name : Name) (placed : Bool := false) : MetaM Expr := do
  let (call, arity, kind) ← signature name
  let read : ReadM Expr := do
    modify fun s => { s with placed := placed }
    let mut params := #[]
    if call then
      let given ← mkFreshExprMVar (mkConst ``Call) .syntheticOpaque
      modify fun s => { s with call := some given }
      params := #[given]
    for i in [:arity] do
      params := params.push (← newAtom (mkApp (mkConst ``E.arg) (mkRawNatLit (4 + 32 * i))) false)
    let call := mkAppN (mkConst name) params
    let last ← match kind with
      | .number => pure (mkApp (mkConst ``Prog.ret) (← mkListLit (mkConst ``E) [(← nat #[] call).1]))
      | .list => pure (mkApp (mkConst ``Prog.ret) (← mkListLit (mkConst ``E) (← items (← head #[] call))))
      | .outcome => side #[] call
    let mut prog ← assembleOnto (← get).items last
    -- The functions first, each after those it calls.
    for (_, idx, k, _, body) in (← get).fns.reverse do
      prog := mkApp4 (mkConst ``Prog.fn) (mkRawNatLit idx) (mkRawNatLit k) body prog
    let m := (← get).modulus.getD P
    for c in (← get).residues do
      unless c < m do
        throwError "the reader cannot read a loop: its state holds the number {c}, which is not below the modulus {m}"
    return mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Nat) (mkConst ``Prog) (mkRawNatLit m) prog
  read.run' {}

elab "reify% " f:ident : term => do
  readFunction (← realizeGlobalConstNoOverloadWithInfo f)

/-- The same with every function written out where it is called. -/
elab "reify_placed% " f:ident : term => do
  readFunction (← realizeGlobalConstNoOverloadWithInfo f) true

register_option adder.kernelSeconds : Nat := {
  defValue := 120
  descr := "how long Lean's kernel may take over one equation of `kernel_rfl` before it is given up"
}

/-- Adds a declaration for Lean's kernel to check, and gives up after
    `adder.kernelSeconds`. The kernel, comparing two terms whose heads
    differ, unfolds the taller definition first, and arithmetic is tall: a
    sum `a + c` with a literal `c` second, under a `%`, it takes apart one
    successor of `c` at a time. So the check that a function is the body
    read from it does not end where the function is a fold whose step adds a
    large constant second, or where a choice Lean has taken stands around a
    requirement on such a sum (`docs/design/language.md`: `wadd`). That
    cannot be told from the function: what can be done is to stop and say
    so. -/
def addWithin (decl : Declaration) : CoreM Unit := do
  let seconds := adder.kernelSeconds.get (← getOptions)
  let late ← IO.CancelToken.new
  let watch ← IO.asTask (prio := .dedicated) do
    for _ in [0:10 * seconds] do
      if ← IO.checkCanceled then return
      IO.sleep 100
    late.set
  let check : CoreM Unit :=
    withOptions (Elab.async.set · false) <| withReader (fun ctx => { ctx with cancelTk? := some late }) <| addDecl decl
  try
    -- An interruption is no error `try` catches in `CoreM`: it is caught one monad down.
    let caught : CoreM (Option Exception) := fun ctx state =>
      tryCatch (check ctx state *> pure none) (fun e => pure (some e))
    if let some e ← caught then
        unless ← late.isSet do throw e
        throwError "Lean's kernel did not finish an equation in {seconds} s {""
          }(`set_option adder.kernelSeconds`). Where a function is a fold or a recursion the kernel has {""
          }to unfold, or takes a choice around a requirement, a sum whose second operand is a large {""
          }constant makes it count the constant down one at a time: write the constant first, as in `Mod.add m c x`, `fadd c x` or `wadd c x`."
  finally
    IO.cancel watch

/-- `kernel_rfl name : ∀ xs, lhs = rhs`: the theorem, proved by `Eq.refl`
    and checked by Lean's kernel alone. The elaborator's own check of the
    same equation unfolds without sharing and does not end on a long body. -/
elab "kernel_rfl " n:ident " : " t:term : command => do
  let (type, value) ← liftTermElabM do
    let type ← instantiateMVars (← elabType t)
    forallTelescope type fun xs body => do
      let some (α, lhs, _) := body.eq? | throwError "not an equation: {body}"
      return (type, ← mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α lhs))
  liftCoreM <| addWithin (.thmDecl { name := (← getCurrNamespace) ++ n.getId, levelParams := [], type, value })

/-- Whether a constant is of Lean's own modules: nothing there loops with
    `iterate`. -/
def ofLean (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx =>
    let root := (env.header.moduleNames[idx.toNat]!).getRoot
    root == `Init || root == `Lean || root == `Std
  | none => false

/-- The name of `c` unrolled `k` turns at a time. -/
def unrolledName (c : Name) (k : Nat) : Name := c ++ Name.mkSimple s!"by{k}"

/-- `c` with each loop whose step does not read the turns left taken `2 ^ e`
    turns at a time: the definition `c.by<k>`, which is `c` with
    `iterateBy e` in the place of `iterate` at each such loop and each
    definition it names in the place of its own unrolled one; and the
    theorem `c.by<k>.same : @c.by<k> = @c`, by `iterateBy_eq`. None where
    `c` and what it names have no such loop. A function marked `plain_fn`
    stays marked. `seen` is what was found of each definition so far. -/
partial def unroll (e : Nat) (c : Name) : StateT (NameMap (Option Name)) CommandElabM (Option Name) := do
  if let some found := (← get).find? c then return found
  -- A definition that names itself is found once.
  modify (·.insert c none)
  let env ← getEnv
  let .defnInfo info := env.find? c |>.getD (.axiomInfo default) | return none
  if ofLean env c || c == ``iterate || c == ``iterateBy then return none
  let mut subs : NameMap Name := {}
  for used in info.value.getUsedConstants do
    if let some by_ ← unroll e used then subs := subs.insert used by_
  let iterateBy := fun (us : List Level) (args : Array Expr) =>
    mkAppN (mkConst ``iterateBy us) #[args[0]!, mkRawNatLit e, args[1]!, args[2]!, args[3]!]
  let value ← liftCoreM <| Core.transform info.value (post := fun x => do
    if let .const name us := x then
      if let some by_ := subs.find? name then return .done (mkConst by_ us)
    -- A step that is a function of the turns left which does not read them.
    if x.isAppOfArity ``iterate 4 then
      let step := x.appArg!
      if step.isLambda && !step.bindingBody!.hasLooseBVar 0 && !(x.getArg! 1).isRawNatLit then
        return .done (iterateBy x.getAppFn.constLevels! x.getAppArgs)
    return .continue)
  if value == info.value then return none
  let k := 2 ^ e
  let name := unrolledName c k
  unless env.contains name do
    liftCoreM <| addDecl (.defnDecl { info with name, value })
    if plainFn.hasTag env c then
      elabCommand (← `(attribute [plain_fn] $(mkIdent (`_root_ ++ name))))
    let lemmas ← subs.toList.toArray.mapM fun (_, by_) =>
      `(Lean.Parser.Tactic.simpLemma| $(mkIdent (`_root_ ++ by_ ++ `same)):term)
    let (new, old) := (mkIdent (`_root_ ++ name), mkIdent (`_root_ ++ c))
    elabCommand (← `(set_option linter.unusedSimpArgs false in
      theorem $(mkIdent (`_root_ ++ name ++ `same)) : @$new = @$old := by
        delta $new $old
        simp only [Adder.iterateBy_eq $(quote e) (by decide), $lemmas,*]))
  modify (·.insert c (some name))
  return some name

/-- Declares what the module's header lists for the function `name`, under
    `name` itself or, with `placed`, under `name.placed`: there every
    function is written out where it is called. Says whether the body has
    a function of its own. With `say`, a function that `name` is and the
    theorem that it is (`@name = @say`): the theorems then state that
    function, of the kernel read from `name`. -/
def declare (name : Name) (placed : Bool) (say : Option (Name × Name) := none) : CommandElabM Bool := do
  let (takesCall, arity, kind) ← liftTermElabM <| signature name
  let under := if placed then name ++ `placed else name
  let part (suffix : Name) : Ident := mkIdent (`_root_ ++ under ++ suffix)
  let (fn, cd) := (mkIdent (`_root_ ++ name), mkIdent `cd)
  let args ← (Array.range arity).mapM fun i => `(($cd $(quote (4 + 32 * i))))
  let args := if takesCall then #[(cd : Term)] ++ args else args
  let valueOf (fn : Term) : CommandElabM Term := do
    let call ← `($fn $args*)
    if kind == .number then `([$call]) else pure call
  let value ← valueOf fn
  let (read, expr, link, kernel, checked) := (part `read, part `expr, part `link, part `kernel, part `checked)
  if placed then
    elabCommand (← `(set_option maxRecDepth 1000000 in def $read : Nat × Adder.Prog := reify_placed% $fn))
  else
    elabCommand (← `(set_option maxRecDepth 1000000 in def $read : Nat × Adder.Prog := reify% $fn))
  -- What the reader refuses is said once.
  if (← get).messages.hasErrors then return false
  elabCommand (← `(def $expr : Adder.Prog := ($read).2))
  -- The modulus the reader found, written out from here on.
  let modulus ← liftTermElabM do
    unsafe evalExpr Nat (mkConst ``Nat) (mkProj ``Prod 0 (mkConst (under ++ `read)))
  let m := Syntax.mkNumLit (toString modulus)
  -- The reader refuses what the check would; this says so if it did not.
  let passes ← liftTermElabM do
    unsafe evalExpr Bool (mkConst ``Bool)
      (mkApp2 (mkConst ``Adder.Prog.checked) (mkRawNatLit modulus) (mkConst (under ++ `expr)))
  unless passes do
    throwError "the reader read {name} as a body that does not pass `Prog.checked` (Expr.lean)"
  let meaning ← if kind == .outcome then `(Adder.Prog.out) else `(Adder.Prog.den)
  elabCommand (← `(set_option maxRecDepth 1000000 in
    kernel_rfl $link : ∀ $cd : Adder.Call, $meaning $m $cd $expr Adder.noFns Adder.Trie.nil 0 0 = $value))
  -- Where the kernel did not finish, that is said once.
  if (← get).messages.hasErrors then return false
  elabCommand (← `(def $kernel : Adder.K (List Adder.V) := Adder.Prog.kernel $m $expr))
  elabCommand (← `(set_option maxRecDepth 1000000 in
    theorem $checked : Adder.Prog.checked $m $expr = true := by decide +kernel))
  let (meant, proved, what) ← if kind == .outcome then pure (← `(Adder.outcome), ← `(Adder.outcome_plain), part `outcome)
    else pure (← `(Adder.denote), ← `(Adder.denote_plain), part `denote)
  match say with
  | none =>
    elabCommand (← `(theorem $what ($cd : Adder.Call) : $meant $kernel $cd = $value :=
      ($proved $m $cd $expr $checked).trans ($link $cd)))
  | some (stated, same) =>
    -- The same of the function it is.
    let g := mkIdent `g
    let (said, as_) := (← valueOf (mkIdent (`_root_ ++ stated)), ← valueOf g)
    elabCommand (← `(theorem $what ($cd : Adder.Call) : $meant $kernel $cd = $said :=
      Eq.mp (congrArg (fun $g => $meant $kernel $cd = $as_) $(mkIdent (`_root_ ++ same)))
        (($proved $m $cd $expr $checked).trans ($link $cd))))
  -- A body with a function of its own starts with one.
  liftTermElabM do
    let body ← whnf (mkProj ``Prod 1 (← whnf (mkConst (under ++ `read))))
    return body.isAppOf ``Adder.Prog.fn

/-- Declares what the module's header lists, for the function `f`; and
    where the function calls one kept as a function (`plain_fn`), the same
    under `f.placed` for the kernel with every function written out where
    it is called: both state `f`, and the optimizer keeps the cheaper. -/
elab "plain_kernel " f:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  if ← declare name false then
    -- Where the body cannot be read with its functions written out, a loop
    -- then lying inside a loop, there is the one kernel.
    let saved ← get
    try discard <| declare name true catch _ => set saved
    if (← get).messages.hasErrors then set saved

/-- `plain_kernel f called`: as `plain_kernel f`, with nothing under
    `f.placed`. For a function that calls functions so often that the
    kernel with each written out where it is called is many times its
    size and would not be laid out: that kernel is then not read. -/
elab "plain_kernel " f:ident &" called" : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  discard <| declare name false

/-- `plain_kernel f unrolled 4 8`: as `plain_kernel f`, and for each number
    given, a power of two, the same once more under `f.by4`, `f.by8`: the
    kernel read from `f` with each loop whose step does not read the turns
    left taken that many turns at a time, and after them the turns that
    remain. Each states `f` as it is written; which is laid out is the
    optimizer's to choose. A loop whose step reads the turns left, a
    table's entry among them, stays as it is. -/
elab "plain_kernel " f:ident " unrolled " ks:num+ : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  -- The kernel as written, unless `plain_kernel f` declared it already.
  if !(← getEnv).contains (name ++ `read) then
    if ← declare name false then
      let saved ← get
      try discard <| declare name true catch _ => set saved
      if (← get).messages.hasErrors then set saved
  for k in ks do
    let k := k.getNat
    let e := k.log2
    unless 2 ≤ k && 2 ^ e == k && e < 256 do
      throwError "a loop is unrolled 2, 4, 8, ... turns at a time: {k} is no such number"
    let some by_ ← (unroll e name).run' {}
      | throwError "{name} has no loop to unroll: none whose count is not written and whose step does not read the turns left"
    let say := some (name, by_ ++ `same)
    if ← declare by_ false say then
      let saved ← get
      try discard <| declare by_ true say catch _ => set saved
      if (← get).messages.hasErrors then set saved

end Adder.Read
