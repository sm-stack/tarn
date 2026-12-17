/-
Reads an ordinary Lean function as a kernel.

`plain_kernel f`, for a function `f` of numbers that returns a number, a
list of numbers or an `Outcome`, declares

    f.read     the modulus and the body, as the reader found them
    f.expr     the body as bindings, requirements and what it returns
               (`Expr.lean`), its parameters the calldata words at 4, 36, …,
               after the call itself if the function takes it first
    f.link     that body is the function, with the
               modulus the function's field arithmetic names
    f.kernel   the kernel its nodes are, of `Kernel.lean`
    f.ordered  those nodes read only earlier nodes
    f.denote   `f.kernel.denote cd = f (cd 4) (cd 36) …`, or for a function
               that returns an `Outcome`,
    f.outcome  `f.kernel.outcome cd = f (cd 4) (cd 36) …`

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
they name. Other moduli use word operations, as does array arithmetic.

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

A function that returns `May (List Nat)` is written with `do`: `throw`
raises the bytes of a revert, and its theorem is `f.outcome`, of
`Outcome.of (f (cd 4) …)`. It is read as a `Dp` (`Do.lean`: `f.body`, with
`f.fits`, that it passes, and `f.expr` the body made of it): `if c then
throw data` and `unless c do throw data` are requirements, an `if` that
assigns or raises on a side is joined before what follows it, which is
read once, and Nat's `+`, `*` and `-` on numbers not known are the word's
operations where the requirements before them bound what they take; where
none does the reader refuses, with the operation. A test is `<`, `≤`, `>`,
`≥`, `=` or `≠` of two numbers, and `¬`, `∨`, `∧` of tests. A helper
may return a word or a tuple by cases. A pure choice of words by comparison
is `choose` of `weq` or `wlt`. The link is by unfolding or, where a helper leaves
a bind around a loop or choice, by the equations in `inlineLink`.

A function of that kind that keeps an `Array Nat` is read as an `Ap`
(`DoArr.lean`: `f.body` with `f.fns`, its functions, and `f.checked`),
and its theorem is `f.outcome` by `arr_plain` (`ArrPlain.lean`). An array
is made by `Array.replicate n 0`, which the code's checker follows only
after `if n ≥ 2 ^ 32 then throw []`, read by `a[i]!` and `a.size`,
written by `a := a.set! i v`, and hashed by
`keccakBytes cd (arrBytes a 0 a.size 32)`; it may be a state of a `for`,
and an argument and a result of a `@[plain_fn]` function. A closed
literal array is read by value and shared within its scope. It has
no mutable state to carry. A literal with runtime fields is built by
writes to a fresh array. A call to `Array.replicate` remains a fresh
allocation even at constant arguments. Every other array that stands is
carried by each loop and through each call, since
the checker of the code forgets one that a loop or a call does not take.
A `for` over `[0:8]`, its count written out, is read like one over
`[0:n]`. A range `[a:n]` takes `n - a` turns (truncated subtraction).
An early return carries an option tag and a fixed number of payload words.
A branch or turn may allocate. For one-sided loops and temporary rows
the reader can give the kernel a different schedule, with a separate
proof relating its run to the direct reading. A failing loop must
be unconditional after scheduling.
Not read of such a function: field arithmetic,
Nat arithmetic without a word bound, a `throw` in a kept function,
a call in a side of an `if`, an array a function takes and does not return, and
`plain_kernel f called`. A `throw` in a turn of a `for`, under its
`if`s or not, is a requirement of the turn's body, asked under the
tests around it, and the kernel asks that the loop ran (`DoArr.lean`).
An array loop with no assignments has state `PUnit`. It gives no results,
so a projection of a carried word names the loop for that requirement.

`for i in [0:n]` in such a function is a loop of the kernel: `counted`
writes each range as `loopExc` for May or `loopId` for Id
(`f.counted`, and `f.counted.same` by `forIn_turns` of `For.lean`), that
one is read, and the theorems state `f`. The state is what the body
assigns; an `if` in the body joins; `i` is the count less the turns left,
and `n - i` the turns left. A body with `break` or `throw` is read as a
`fore` (`Do.lean`): each is an end of the turn under the `if`s around it,
and where one side of an `if` ends the turn and the other goes on, what
follows the `if` is read as that side's. An `if` with a call on each side
is two calls and a choice of what they give. Nested ranges use separate
frames. A pure loop's Boolean fields become words by `loopId_link`.

A function marked `plain_fn` that loops a count given it, where every
place it is called gives a count with a bound the reader knows (a mask, a
remainder, a number written less such a one; at most `uptoMost`), is
declared once more by cases of the count, each case the loop written out
(`g.upto<n>`, and `g.upto<n>.same` by `upto_eq` while the count is within
the bound), and what calls it once more with that one in its place
(`f.upto`, the condition discharged at each call by `plain_bound`):
`plain_kernel f placing` declares the kernel read from it, stating `f`.
Not so read: a loop in the function's own body whose count has a bound,
and a function that returns more than a number.

Nothing here is trusted: what it declares, Lean's kernel checks. It enters a
`let`, a function and the arm of a `match` without substituting into them,
and keeps an argument that is a function, or the rest of a body that may
revert, as it is written until it is used. So its work grows with what it
reads and not with its square.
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

private def headForm (x : Expr) := limited .default (whnf x)
private def headFormAll (x : Expr) := limited .all (whnf x)
private def sameTerm (x y : Expr) := limited .default (isDefEq x y)

-- Native kernel reductions have fixed transparency. Check the budget on
-- return. A single reduction of the 36-endpoint SPHINCS program takes
-- about 238,000 heartbeats on Lean 4.36. Respect tighter caller limits.
private def kernelHead (e : Expr) := limited .all (budget := 300000) do
  return Lean.Kernel.whnf (← getEnv) (← getLCtx) e

private def kernelSame (x y : Expr) := limited .all (budget := 300000) do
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

private def expandAt (opts : Options) (c : Name) (depth : Option Nat) (caller : Name := .anonymous) : Bool :=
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
private def sameChain (arg : Expr) : ReadM Bool := do
  let some cd := (← get).call | return false
  let chain ← headFormAll (mkApp (mkConst ``Call.chain) arg)
  -- whnf can leave currentCall behind a stuck projection on the reader's
  -- opaque call variable. Normalize its receiver before comparing.
  let .proj ``Call 3 receiver := chain | return false
  return (← headForm receiver) == cd

private def isContext (t : Expr) := t.isConstOf ``CallCtx || t.isConstOf ``ChainCtx

private def sourceName (n : Name) : Name :=
  match n with
  | .str p "counted" | .str p "asWords" => if p.isAnonymous then n else sourceName p
  | _ => n

/-- Preserve the innermost user frame even across generated commands.
    A local reference belongs to this file map. Imported ranges do not. -/
private def located (path : Array Name) (ex : Exception) : CoreM Exception := do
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
private def arithmeticSite (path : Array Name) (op : Name) : ReadM String := do
  unless adder.projectSites.get (← getOptions) do return ""
  let some name := path.back? | return ""
  let kind := if op == ``NOp.add then "wadd" else if op == ``NOp.mul then "wmul" else "wsub"
  return s!"[adder-site {name} {kind} unique] "

private def inSource {α} (path : Array Name) (action : ReadM α) : ReadM α := do
  let old := (← get).path
  modify fun s => {s with path}
  try action
  catch e => throw (← located path e)
  finally modify fun s => {s with path := old}

private def inCall (n : Name) (action : ReadM Expr) : ReadM Expr := do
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

private def atHead {α} (v : Expr) (action : ReadM α) : ReadM α := do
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
private def usesOp (env : Environment) (step : Expr) (test : Name → Bool) : Bool := Id.run do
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

private def raises (env : Environment) (step : Expr) (breaks := false) : Bool :=
  usesOp env step fun n => [``Except.error, ``MonadExcept.throw, ``throwThe, ``throw].contains n ||
    (breaks && (n == ``ForInStep.done || n == ``stepOf))

private partial def mayLeave (step : Expr) : ReadM Bool := do
  if raises (← getEnv) step true then return true
  -- A local step can itself close over another delayed definition.
  for m in ← getMVars step do
    if let some (env, e) := (← get).later[m]? then
      if ← mayLeave (e.instantiateRev env) then return true
  return false

-- Reduce closed data with the kernel, then read constructors using Lean's
-- typed decoders. In particular a failed check cannot be read as success.
private def closed (α : Type) [ConfigEval.EvalExpr α] (e : Expr) : MetaM α := do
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
private def recordType (env : Environment) (c : Name) : Bool :=
  isStructure env c && c != ``Call && c != ``PUnit &&
    (env.getModuleIdxFor? c).all fun i =>
      ![`Lean, `Std, `Init, `Adder].contains env.header.moduleNames[i.toNat]!.getRoot

private def recordFields? (t : Expr) : MetaM (Option (Name × Array Expr)) := do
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
private def inlineHelper (env : Environment) (c : Name) : Bool := Id.run do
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

/-- A pure turn has no error alternative. -/
def turnResult (v : Expr) : Expr :=
  if v.isAppOf ``Except.ok && (v.appArg!.isAppOf ``Core.LoopStep.cont || v.appArg!.isAppOf ``Core.LoopStep.brk) then
    let st := v.appArg!
    let ctor := if st.isAppOf ``Core.LoopStep.cont then ``ForInStep.yield else ``ForInStep.done
    mkApp3 v.getAppFn (v.getArg! 0) (mkApp (mkConst ``ForInStep [0]) (st.getArg! 0))
      (mkApp2 (mkConst ctor [0]) (st.getArg! 0) st.appArg!)
  else if v.isAppOf ``ForInStep.done || v.isAppOf ``ForInStep.yield || v.isAppOf ``stepOf then
    mkApp3 (mkConst ``Except.ok [0,0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
      (mkApp (mkConst ``ForInStep [0]) (v.getArg! 0)) v
  else v

theorem chooseFlag (flag a b : Nat) :
    (if flag ≠ 0 then a else b) = choose flag a b := by
  by_cases h : flag = 0 <;> simp [choose, h]

theorem choosePair (flag : Nat) (cd : Call) (a b : Nat) :
    (if flag ≠ 0 then keccak cd [a,b] else keccak cd [b,a]) =
      keccak cd [choose flag a b, choose flag b a] := by
  by_cases h : flag = 0 <;> simp [choose, h]

-- Prelude comparisons already produce a word flag. In the swapped-pair
-- idiom share both the flag and the hash. Keep other hashes in their arms.
private def wordChoice? (e : Expr) : Option Expr := do
  _root_.guard (e.isAppOfArity ``_root_.ite 5 && (e.getArg! 0).isConstOf ``Nat)
  let p := (e.getArg! 1).consumeMData
  _root_.guard (p.isAppOfArity ``Ne 3 && (p.getArg! 0).isConstOf ``Nat && p.appArg!.nat? == some 0)
  let flag := p.getArg! 1
  let x := (e.getArg! 3).consumeMData
  let y := e.appArg!.consumeMData
  if x.isAppOfArity ``keccak 2 && y.isAppOfArity ``keccak 2 && x.getArg! 0 == y.getArg! 0 then
    if let some (_, [a,b]) := x.appArg!.listLit? then
      if let some (_, [c,d]) := y.appArg!.listLit? then
        if a == d && b == c then
          return mkApp4 (mkConst ``choosePair) flag (x.getArg! 0) a b
  return mkApp3 (mkConst ``chooseFlag) flag x y

register_option adder.closedFrames : Bool := {
  defValue := false
  descr := "Order closed array frames first for satellites and check each source equation separately"
}

register_option adder.projectArrays : Bool := {
  defValue := false
  descr := "Expose a word-only satellite cut for independent reads and length-preserving stores"
}

/-- Factor a straight-line transform into a gather, a closed word frame
    and a scatter. All reads must access the incoming versions and their
    indices must depend only on parameters. Keeping the actual updates in
    the caller preserves out-of-range and alias semantics. The resulting
    pair of Ap bodies is checked against the original helper by the same
    source equation as an unfactored frame. -/
private def projectArrays (f : Nat) (pk : Array Bool) (items : Array Item) (outs : Array Expr) :
    MetaM (Option (Array Bool × Array Bool × Expr × Expr)) := do
  if (pk.filter id).size < 2 then return none
  let word (j : Nat) := mkApp (mkConst ``E.var) (mkRawNatLit j)
  let mut reads := #[]
  let mut inputs := (Array.range pk.size).filter (!pk[·]!)
  let mut words := #[]
  let mut stores := #[]
  let mut data := #[]
  for h : i in [:items.size] do
    let d := pk.size+i
    match items[i] with
    | .wop op =>
      unless op.isAppOf ``WOp.aget || op.isAppOf ``WOp.alen do return none
      if (op.find? fun x => (var? x).any (· ≥ pk.size) || (varNo? x).any (· ≥ pk.size)).isSome then
        return none
      reads := reads.push (d,op)
      inputs := inputs.push d
    | .bind e => words := words.push (d,e)
    | .aop op =>
      unless op.isAppOf ``AOp.aset do return none
      let some a := varNo? (op.getArg! 0) | return none
      stores := stores.push (d,a,op.getArg! 1,op.appArg!)
      data := data ++ #[op.getArg! 1,op.appArg!]
    | _ => return none
  for v in outs do
    if v.isAppOf ``Val.w then data := data.push v.appArg!
  let payload := data.toList.eraseDups.toArray
  if payload.isEmpty || payload.size > 16 || inputs.isEmpty || inputs.size > 15 then return none
  let order := inputs ++ words.map Prod.fst
  let remap := renumberFrame (order.idxOf ·)
  let remote ← assembleAp (words.map fun (_,e) => .bind (remap e)) inputs.size
    (← apRet (payload.map fun e => valW (remap e)))
  let mut before : Array Item := reads.map fun (_,op) => .wop op
  let atCall := pk.size + reads.size
  let results := Array.replicate payload.size false
  let args := inputs.map fun k => valW (word (if k < pk.size then k else pk.size + (reads.map Prod.fst).idxOf k))
  before := before.push (.acall f args results atCall)
  let result (e : Expr) := word (atCall + payload.idxOf e)
  let dst (k : Nat) := varNo (if k < pk.size then k else atCall + payload.size + (stores.map Prod.fst).idxOf k)
  for (_,a,i,v) in stores do
    before := before.push (.aop (mkApp3 (mkConst ``AOp.aset) (dst a) (result i) (result v)))
  let returns ← outs.mapM fun v => do
    if v.isAppOf ``Val.w then return valW (result v.appArg!)
    return valA (dst (varNo? v.appArg!).get!)
  let wrapper ← assembleAp before pk.size (← apRet returns)
  return some (Array.replicate inputs.size false, results, remote, wrapper)

private def isLane (n : Name) : Bool := n == ``Kernel.preAt || n == ``Precompiles.preWordAt

private def isPrecompileCall (n : Name) : Bool :=
  isLane n || n == ``precompileWord || n == ``modexpWord || n == ``Precompiles.tryWord

private def precompileFailure :=
  "precompile failure (none) must revert with throw []. EIP-150 forwards at most 63/64 " ++
  "of available gas, so a caller can force subcall OOG. To accept this risk, match Precompiles.tryWord explicitly."

-- A wrapper has already turned status zero into a May error. Catching it
-- would discard that guard. Report it here before the proof link fails.
private def checkPrecompileCatch (action : Expr) : ReadM Unit := do
  if usesOp (← getEnv) action isPrecompileCall then
    refuse action precompileFailure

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
    called x e.letName!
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
    | .letE .. =>
      -- Keep the Call on a let-bound View so its Core action is saturated.
      if args.size == 1 && (← get).call == some (args[0]!.instantiateRev env) then
        return ← head #[] (applyCall (fn.instantiateRev env) (args[0]!.instantiateRev env))
      enter env fn env args 0
    | .lam .. => enter env fn env args 0
    | .const name us =>
      if adder.coreOnly.get (← getOptions) &&
          [``Bind.bind, ``ForIn.forIn, ``loopExc, ``loopId].contains name then
        throwError "adder.coreOnly: forbidden legacy operation {name}"
      if name.getPrefix == `Adder.Core then
        return ← readCore name (args.map (·.instantiateRev env))
      -- A Bool returned by a Core branch is already a word slot. The
      -- ABI encoder projects it with Bool.toNat after joining the arms.
      if name == ``Bool.toNat && args.size == 1 && (← get).arr then
        let flag := args[0]!.instantiateRev env
        if flag.isMVar && (← get).atoms.contains flag.mvarId! then return flag
      if name == ``tagged || name == ``stepOf || isOperation name then return e.instantiateRev env
      if isPrecompileCall name || name == ``precompileBytes ||
          (name == ``Option.getD && args.size == 3 &&
            args[1]!.getAppFn.constName?.any isPrecompileCall) then
        refuse e ("match the precompile directly. " ++ precompileFailure)
      if (name == ``MonadExcept.tryCatch || name == ``MonadExceptOf.tryCatch) && args.size ≥ 6 then
        checkPrecompileCatch (args[4]!.instantiateRev env)
      if (name == ``Except.tryCatch || name == ``Except.toOption) && args.size ≥ 3 then
        checkPrecompileCatch (args[2]!.instantiateRev env)
      -- What a function that keeps arrays does with one: `nat` and `arrv` read it.
      if (← get).arr && isArrayOp name then return e.instantiateRev env
      -- Nat's own arithmetic on what is not known: `nat` makes it a binding.
      if (name == ``Nat.pow || (name == ``HPow.hPow && args.size == 6 && args[0]!.isConstOf ``Nat)) &&
          !known (e.instantiateRev env) then
        throwError "the reader cannot compile Nat.pow on runtime values. Use wexp for wrapping exponentiation"
      if (naturalOp e).isSome && !known (e.instantiateRev env) then return e.instantiateRev env
      -- A loop, unless the number of turns is known: then it is written out.
      if name == ``iterate && args.size == 4 && !known (args[1]!.instantiateRev env) then return ← loop env args
      -- The turns left as `counted` writes them: no more than the count.
      if name == ``Min.min && args.size == 4 && ((← get).counts.isSome || (← get).arr) then return e.instantiateRev env
      -- A `for` over a range, which `counted` wrote as `loopExc`.
      if name == ``loopId && args.size == 4 && (← get).arr then
        let st ← get
        let key := (e.instantiateRev env).replace fun x => do
          if !x.isMVar then none else
            let (v,_,l) ← st.atoms[x.mvarId!]?
            return mkApp2 (mkConst `Adder.Read.atomKey) (mkRawNatLit l) v
        if let some v := (← get).pureLoops[key]? then return v
        let out := (← aloop env #[args[0]!, args[2]!, args[3]!, args[1]!] (mkApp (mkConst ``List [0]) (mkConst ``Nat))).appArg!
        if args[0]!.isConstOf ``Nat then modify fun s => {s with pureLoops := s.pureLoops.insert key out}
        return out
      if name == ``loopExc && args.size == 5 && (← get).arr then
        return ← aloop env #[args[1]!, args[3]!, args[4]!, args[2]!] args[0]!
      -- One that may break or raise is a loop whatever its count.
      if name == ``loopExc && args.size == 5 then
        if !known (args[3]!.instantiateRev env) || (← mayLeave (args[2]!.instantiateRev env)) then
          return ← loop env #[args[1]!, args[3]!, args[4]!, args[2]!] (some args[0]!)
      if name == ``Outcome.require && args.size == 3 then
        let (cond, _) ← nat env args[0]!
        let bytes := args[1]!.instantiateRev env
        unless known bytes do refuse bytes "the bytes of a revert are fixed"
        let data ←
          try closed (List Nat) bytes
          catch _ => refuse bytes
        if (← get).side then
          return mkApp3 (mkConst ``Prog.req) cond (← mkListLit (mkConst ``Nat) (data.map mkRawNatLit))
            (← side env args[2]!)
        modify fun s => { s with items := s.items.push (.req cond data) }
        return ← head env args[2]!
      -- A choice between outcomes by what is not known: one by what is
      -- known is Lean's to take, below, whatever it is written with.
      if name == ``_root_.ite && args.size == 5 && known (args[1]!.instantiateRev env) && !known (e.instantiateRev env) then
        -- Unfolding ite as an ordinary function would bind both arms,
        -- including loops that the constant test discards.
        let dec := mkApp2 (mkConst ``Decidable.decide) (args[1]!.instantiateRev env) (args[2]!.instantiateRev env)
        let yes ← closed Bool dec
        return ← head env (if yes then args[3]! else args[4]!)
      if name == ``Array.map && args.size == 4 && uintLimb args[0]! &&
          args[2]!.eta.isAppOf ``Word256.val && (← get).arr then
        return ← arrv env args[3]!
      if name == ``_root_.ite && args.size == 5 && !known (args[1]!.instantiateRev env) then
        let type ← headForm (args[0]!.instantiateRev env)
        if type.isConstOf ``Outcome then return ← choice env args
        if type.isAppOf ``Except then return ← mayIf env args
        if type.isAppOf ``ForInStep then return (← mayIf env args).appArg!
        if (← get).arr && isArr type then
          let err := mkApp (mkConst ``List [0]) (mkConst ``Nat)
          let ok := mkApp2 (mkConst ``Except.ok [0,0]) err type
          let ty := mkApp2 (mkConst ``Except [0,0]) err type
          return (← mayIf env #[ty,args[1]!,args[2]!,mkApp ok args[3]!,mkApp ok args[4]!]).appArg!
        -- Keep comparisons intact before Nat.decLt unfolds to a successor.
        if type.isConstOf ``Nat then
          if let some proof := wordChoice? (e.instantiateRev env) then
            let flag := proof.getArg! 0
            if proof.isAppOf ``choosePair then
              let select := mkApp (mkConst ``choose) (← bind #[] (mkConst ``Nat) flag)
              let (a,b) := (proof.getArg! 2, proof.appArg!)
              let pair ← mkListLit (mkConst ``Nat) [mkApp2 select a b, mkApp2 select b a]
              return mkApp2 (mkConst ``keccak) (proof.getArg! 1) pair
            return mkApp3 (mkConst ``choose) flag (proof.getArg! 1) proof.appArg!
          if let some (a, b) ← natEq? (args[1]!.instantiateRev env) then
            let c := mkApp2 (mkConst ``weq) a b
            -- `chooseEq` turns the source's side into this choice where the
            -- test is decided by Nat's instance on the two numbers as they
            -- stand. A typed word's `.val` leaves an instance that only
            -- unfolds to it: the source then stays as written, and the flag
            -- of an equality is `weq` by unfolding, which a choice of 1 and
            -- 0 by `weq` is not, for the kernel.
            let p := args[1]!.instantiateRev env
            let inst := args[2]!.instantiateRev env
            let rewritten := (inst.isAppOfArity ``instDecidableEqNat 2 || inst.isAppOfArity ``Nat.decEq 2) &&
              inst.appFn!.appArg! == a && inst.appArg! == b
            if !rewritten && p.isAppOfArity ``Eq 3 && (p.getArg! 0).isConstOf ``Nat &&
                (args[3]!.instantiateRev env).nat? == some 1 && (args[4]!.instantiateRev env).nat? == some 0 then
              return c
            return mkApp3 (mkConst ``choose) c (args[3]!.instantiateRev env) (args[4]!.instantiateRev env)
          let p := args[1]!.instantiateRev env
          if p.isAppOfArity ``Eq 3 && (p.getArg! 0).isConstOf ``Bool &&
              p.appArg!.isConstOf ``Bool.true && (p.getArg! 1).isMVar then
            return mkApp3 (mkConst ``choose) (p.getArg! 1) (args[3]!.instantiateRev env) (args[4]!.instantiateRev env)
          if p.isAppOfArity ``Ne 3 && (← headForm (p.getArg! 0)).isConstOf ``Nat then
            let c := mkApp2 (mkConst ``weq) (p.getArg! 1) p.appArg!
            return mkApp3 (mkConst ``choose) c (args[4]!.instantiateRev env) (args[3]!.instantiateRev env)
          if [``LT.lt, ``LE.le, ``GT.gt, ``GE.ge].contains (p.getAppFn.constName?.getD .anonymous) && p.getAppNumArgs == 4 &&
              (← headForm (p.getArg! 0)).isConstOf ``Nat then
            let (x,y) := (p.getArg! 2, p.getArg! 3)
            let rev := p.isAppOf ``GT.gt || p.isAppOf ``LE.le
            let c := mkApp2 (mkConst ``wlt) (if rev then y else x) (if rev then x else y)
            let (a,b) := (args[3]!.instantiateRev env, args[4]!.instantiateRev env)
            let neg := p.isAppOf ``LE.le || p.isAppOf ``GE.ge
            return mkApp3 (mkConst ``choose) c (if neg then b else a) (if neg then a else b)
      if (← getEnv).find? name matches some (.ctorInfo _) then return e.instantiateRev env
      if let some info ← getMatcherInfo? name then return ← arm env name us info args
      if known e then return e
      let args := args.map (·.instantiateRev env)
      if args.all (!·.hasExprMVar) then return mkAppN fn args
      -- A function kept as one, of a function that keeps arrays: a call.
      let localEnv ← getEnv
      let st ← get
      -- The array schedule guards an entire throwing call, including nested calls.
      let shared := plainFn.hasTag localEnv name && !inlineHelper localEnv name &&
        !expandAt (← getOptions) name (some st.level) st.caller &&
        !(!st.arr && (localEnv.find? name).any fun info =>
          (info.value?).any (raises localEnv ·))
      inCall name do
        if (← get).arr && shared then
          if let some v ← acall name us args then return v
        -- A function kept as one: a call, unless every function is written out.
        if !(← get).placed && !(← get).place.contains name && shared then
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
          let next ← limited .default (whnfCore app)
          if next == app then refuse app "it takes apart what is not known"
          head #[] next
        | _ => refuse (mkAppN fn args)
    | .mvar m =>
      if let some (kept, term) := (← get).later[m]? then
        if ← stopsAt m then return ← stopped env fn args
        return ← enter kept term env args 0
      if args.isEmpty then return e else refuse (mkAppN fn (args.map (·.instantiateRev env)))
    | _ =>
      -- The function is itself to be worked out: a variable, a projection.
      let f ← if let .bvar i := fn then pure (env[env.size - 1 - i]?.getD fn) else head env fn
      if args.isEmpty then return f
      if let .mvar m := f then
        if let some (kept, term) := (← get).later[m]? then
          if ← stopsAt m then return ← stopped env f args
          return ← enter kept term env args 0
      unless f.isLambda || f.getAppFn.isConst do refuse (mkAppN f (args.map (·.instantiateRev env)))
      head #[] (mkAppN f (args.map (·.instantiateRev env)))

/-- Read a saturated Core action. No action is reduced by delta or passed
    to the do reader. Only the operands enter the shared expression reader.
    The result is symbolic, with emitted Ap bindings in Reading.items. -/
partial def readCore (name : Name) (a : Array Expr) : ReadM Expr := do
  let cd := a.back!
  unless some cd == (← get).call && (← get).arr do
    throwError "Core action {name} requires the current Call and Ap reader"
  let err := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let ok (ty v : Expr) := mkApp3 (mkConst ``Except.ok [0,0]) err ty v
  let fail (ty e : Expr) := mkApp3 (mkConst ``Except.error [0,0]) err ty e
  let arg (i : Nat) := a[a.size - i - 2]!
  let word (v : Expr) : ReadM Expr := do return ok (mkConst ``Nat) (← named (← nat #[] v))
  let guardFail (c data : Expr) (rev := false) : ReadM Unit := do
    let some payload ← thrown (fail (mkConst ``Unit) data) | refuse data
    modify fun s => {s with items := s.items.push (.throwIf c payload rev)}
  let load (arr i : Expr) (v : Option Expr) : ReadM Expr := do
    let t ← headForm (← inferType arr)
    let base ← arrv #[] arr
    let i ← named (← nat #[] i)
    let slot ← arrNo #[] base
    let len ← wbind (mkApp (mkConst ``WOp.alen) slot)
    let index := (← nat #[] i).1
    let c := mkApp2 (mkConst ``Cnd.lt) index len
    guardFail c (mkApp (mkConst ``Surface.panicPayload) (mkRawNatLit 0x32)) true
    if let some x := v then
      let out ← arrvHead (mkApp4 (mkConst ``Array.set! [0]) t.appArg! base i x)
      return ok t out
    let out ← newAtom (← wbind (mkApp2 (mkConst ``WOp.aget) slot index)) false
    if name == ``Core.tableGet then
      if let some (bound, _) ← tableCertificate? arr then
        return ← word (mkApp2 (mkConst ``wmod) out bound)
    return ok t.appArg! (← stateValue t.appArg! #[out])
  let pre (p input lane : Expr) : ReadM Expr := do
    let t := mkApp (mkConst ``Option [0]) (mkConst ``Nat)
    let x := if lane.rawNatLit? == some 0 || lane.nat? == some 0 then
        mkApp3 (mkConst ``precompileWord) cd p input
      else mkApp4 (mkConst ``Kernel.preAt) cd p input lane
    return ok t (← preProjections x)
  match name with
  | ``Core.ret => return ok a[2]! (arg 0)
  | ``Core.fail => return fail a[2]! (arg 0)
  | ``Core.seq =>
    -- A seqStep may carry a local only until this turn ends. Distribute
    -- the final projection while each arm still has a concrete constructor.
    let action := (arg 1).consumeMData
    if action.isAppOf ``Core.seqStep && (action.getArg! 3).isAppOf ``Core.branch then
      let b := (action.getArg! 3).getAppArgs
      let side := fun arm =>
        let turn := mkAppN action.getAppFn (action.getAppArgs.set! 3 arm)
        mkAppN (mkConst ``Core.seq) (a.pop.set! 4 turn)
      let choice := ((b.set! 1 a[3]!).set! 4 (side b[4]!)).set! 5 (side b[5]!)
      return ← readCore ``Core.branch (choice.push cd)
    let x ← head #[] (applyCall (arg 1) cd)
    let x ← if x.isAppOf ``Except.ok || x.isAppOf ``Except.error then pure x else headForm x
    if x.isAppOf ``Except.error then return fail a[3]! x.appArg!
    unless x.isAppOf ``Except.ok do refuse x "expected a Core action"
    let v ← bind #[] a[2]! x.appArg!
    head #[] (applyCall ((arg 0).beta #[v]) cd)
  | ``Core.seqStep =>
    let x := (arg 1).consumeMData
    if x.isAppOf ``Core.seqStep || x.isAppOf ``Core.seq then
      -- Reassociate the remainder before joining, so the break flag
      -- never has to be decoded back into a source constructor.
      let k := x.appArg!
      let ty := if x.isAppOf ``Core.seqStep then a[2]! else x.getArg! 2
      let rest ← withLocalDeclD `s ty fun v => do
        let next := mkAppN (mkConst ``Core.seqStep) (a.pop.set! 3 (k.beta #[v]))
        mkLambdaFVars #[v] next
      return ← head #[] (applyCall (mkApp x.appFn! rest) cd)
    if x.isAppOf ``Core.branch then
      -- Push just the remaining turn through this split. A break never
      -- executes it and a local introduced in an arm cannot escape.
      let side := fun arm => mkAppN (mkConst ``Core.seqStep) (a.pop.set! 3 arm)
      let b := x.getAppArgs
      return ← readCore ``Core.branch ((b.set! 4 (side b[4]!)).set! 5 (side b[5]!) |>.push cd)
    let v ← head #[] (applyCall x cd)
    if v.isAppOf ``Except.error then return v
    let t := v.appArg!
    if t.isAppOf ``Core.LoopStep.brk then return v
    unless t.isAppOf ``Core.LoopStep.cont do refuse t "expected a Core turn"
    head #[] (applyCall ((arg 0).beta #[t.appArg!]) cd)
  | ``Core.req =>
    let b := arg 1
    let c ← if b.isAppOf ``coreFlag then do
        pure (mkApp2 (mkConst ``Cnd.eq) (← nat #[] b.appArg!).1 (literal 0))
      else test (← mkEq (mkApp (mkConst ``Bool.not) b) (mkConst ``Bool.true))
    guardFail c (arg 0)
    return ok (mkConst ``Unit) (mkConst ``Unit.unit)
  | ``Core.branch =>
    let t := mkApp2 (mkConst ``Except [0,0]) err a[1]!
    if known (arg 3) then
      let yes ← closed Bool (mkApp2 (mkConst ``Decidable.decide) (arg 3) (arg 2))
      return ← head #[] (applyCall (arg (if yes then 1 else 0)) cd)
    mayIf #[] #[t,arg 3,arg 2,applyCall (arg 1) cd,applyCall (arg 0) cd] true
  | ``Core.forLoop =>
    aloop #[] #[a[2]!,arg 2,arg 1,arg 0] err (some cd)
  | ``Core.call =>
    let v ← head #[] (arg 0)
    if v.isAppOf ``Except.ok || v.isAppOf ``Except.error then return v
    headForm v
  | ``Core.arrNew =>
    let t := mkApp (mkConst ``Array [0]) a[2]!
    return ok t (← arrvHead (mkApp3 (mkConst ``Array.replicate [0]) a[2]! (arg 1) (arg 0)))
  | ``Core.arrGet | ``Core.tableGet => load (arg 1) (arg 0) none
  | ``Core.arrSet => load (arg 2) (arg 1) (some (arg 0))
  | ``Core.callWord => word (mkApp2 (mkConst ``Call.word) cd (arg 0))
  | ``Core.callSize => word (mkApp (mkConst ``dataSize) cd)
  | ``Core.callValue => word (mkApp (mkConst ``callValue) cd)
  | ``Core.hash => word (mkApp2 (mkConst ``keccak) cd (arg 0))
  | ``Core.hashPrefix =>
    let input ← mkAppM ``HAppend.hAppend #[mkApp (mkConst ``wordBytes) (arg 2),
      mkApp3 (mkConst ``dataBytes) cd (arg 1) (arg 0)]
    word (mkApp2 (mkConst ``keccakBytes) cd input)
  | ``Core.hashPacked => word (mkApp2 (mkConst ``keccakOf) cd (arg 0))
  | ``Core.hashData => word (mkApp2 (mkConst ``keccakBytes) cd (mkApp3 (mkConst ``dataBytes) cd (arg 1) (arg 0)))
  | ``Core.hashArray => word (mkApp2 (mkConst ``keccakBytes) cd
      (mkApp4 (mkConst ``arrBytes) (arg 3) (arg 2) (arg 1) (arg 0)))
  | ``Core.precompile => pre (arg 1) (arg 0) (mkRawNatLit 0)
  | ``Core.preData => pre (arg 3) (mkApp3 (mkConst ``dataBytes) cd (arg 2) (arg 1)) (arg 0)
  | ``Core.preArray => pre (arg 4) (mkApp4 (mkConst ``arrBytes) (arg 3) (arg 2) (arg 1) (mkRawNatLit 32)) (arg 0)
  | ``Core.prePrefix => pre (arg 3) (mkApp2 (mkConst ``prefixBytes) (arg 2) (arg 1)) (arg 0)
  | ``Core.caseOption =>
    let x ← head #[] (arg 2)
    let no := applyCall (arg 1) cd
    if x.isAppOf ``Option.none then return ← head #[] no
    unless x.isAppOf ``Option.some || x.isAppOf ``tagged do refuse x "expected an optional result"
    let yes := applyCall ((arg 0).beta #[x.appArg!]) cd
    if x.isAppOf ``Option.some then return ← head #[] yes
    let p ← mkEq (x.getArg! 1) (mkRawNatLit 0)
    mayIf #[] #[← inferType no, p, ← mkDecide p, no, yes] true
  | ``Core.expect =>
    let x ← head #[] (arg 1)
    if x.isAppOf ``Option.none then return fail a[2]! (arg 0)
    if x.isAppOf ``tagged then
      guardFail (mkApp2 (mkConst ``Cnd.eq) (← nat #[] (x.getArg! 1)).1 (literal 0)) (arg 0)
    else unless x.isAppOf ``Option.some do refuse x "expected an optional result"
    return ok a[2]! x.appArg!
  | _ => throwError "unsupported Core action {name}"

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
  unless (← headForm (← inferType t)).isConstOf ``Nat && known zero do refuse prop how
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

/-- Notes the name `x`, a number not known, was bound under. -/
partial def called (x : Expr) (n : Name) : ReadM Unit := do
  if let .mvar m := x then
    unless n.hasMacroScopes || (← get).names.contains m do
      modify fun s => { s with names := s.names.insert m n }

/-- A term as its function wrote it, as far as that is known: each number
    not known under the name it was bound with. -/
partial def written (e : Expr) : ReadM String := do
  let names := (← get).names
  let shown := e.replace fun x =>
    if x.isMVar then some (mkConst ((names[x.mvarId!]?).getD `_)) else none
  return toString (← withOptions (pp.fieldNotation.set · false) (ppExpr shown))

/-- Whether a side of an `if` being read stops at what was kept under `m`. -/
partial def stopsAt (m : MVarId) : ReadM Bool := do
  match (← get).stops with
  | some kept => return kept.contains m && givesMay (← m.getType)
  | none => return false

/-- A side of an `if` of a `do` function has come to the rest of the
    function, kept under `fn`: the call of it, each number it is given
    under a name, for the `if` to join. -/
partial def stopped (env : Array Expr) (fn : Expr) (args : Array Expr) : ReadM Expr := do
  let mut given := #[]
  for arg in args do
    let arg := arg.instantiateRev env
    if (← headForm (← inferType arg)).isConstOf ``Nat then given := given.push (← atomOf (← nat #[] arg))
    else if (← get).arr && isArr (← headForm (← inferType arg)) then given := given.push (← arrv #[] arg)
    else given := given.push arg
  return mkAppN fn given

/-- A number as an atom not known: a variable, an argument or a number
    as it is, and anything else under a new binding. -/
partial def atomOf (v : Expr × Bool) : ReadM Expr := do
  let (e, field) := v
  if isAtom e then return ← newAtom e field
  let d := (← get).depth
  modify fun s => { s with items := s.items.push (.bind e), depth := d + 1 }
  newAtom (mkApp (mkConst ``E.var) (mkRawNatLit d)) field

/-- The test of an `if` of a `do` function as a `Cnd`: `<`, `≤`, `=` and
    `≠` of two numbers, the same turned round, and `¬`, `∨` and `∧` of tests. -/
partial def test (p : Expr) : ReadM Expr := do
  let how := "a `do` function tests two numbers with `<`, `≤`, `>`, `≥`, `=` or `≠`, and such tests with `¬`, `∨` or `∧`"
  let two (ctor : Name) (a b : Expr) : ReadM Expr := do
    unless (← headForm (← inferType a)).isConstOf ``Nat do refuse p how
    return mkApp2 (mkConst ctor) (← nat #[] a).1 (← nat #[] b).1
  let args := p.getAppArgs
  if p.isAppOfArity ``Eq 3 && args[0]!.isConstOf ``Bool && args[2]!.isConstOf ``Bool.true then
    let neg := args[1]!.isAppOf ``Bool.not
    let x := if neg then args[1]!.appArg! else args[1]!
    let d ← withCanUnfoldPred (fun _ c => pure (c.name != ``Decidable.decide)) (headForm x)
    if d.isAppOfArity ``Decidable.decide 2 then
      let c ← test (d.getArg! 0)
      return if neg then mkApp (mkConst ``Cnd.not) c else c
  if p.isAppOfArity ``Eq 3 && args[0]!.isConstOf ``Bool && args[2]!.isConstOf ``Bool.true &&
      (args[1]!.isMVar || args[1]!.isAppOf ``Bool.not) then
    let neg := args[1]!.isAppOf ``Bool.not
    return mkApp2 (mkConst ``Cnd.eq) (← nat #[] (if neg then args[1]!.appArg! else args[1]!)).1
      (mkApp (mkConst ``E.num) (mkRawNatLit (if neg then 0 else 1)))
  if p.isAppOfArity ``Not 1 then return mkApp (mkConst ``Cnd.not) (← test p.appArg!)
  if p.isAppOfArity ``Or 2 then return mkApp2 (mkConst ``Cnd.or) (← test args[0]!) (← test args[1]!)
  if p.isAppOfArity ``And 2 then return mkApp2 (mkConst ``Cnd.and) (← test args[0]!) (← test args[1]!)
  if p.isAppOfArity ``Ne 3 then return mkApp (mkConst ``Cnd.not) (← two ``Cnd.eq args[1]! args[2]!)
  if let some (a, b) ← natEq? p then return ← two ``Cnd.eq a b
  if p.isAppOfArity ``LT.lt 4 then return ← two ``Cnd.lt args[2]! args[3]!
  if p.isAppOfArity ``LE.le 4 then return ← two ``Cnd.le args[2]! args[3]!
  if p.isAppOfArity ``GT.gt 4 then return ← two ``Cnd.lt args[3]! args[2]!
  if p.isAppOfArity ``GE.ge 4 then return ← two ``Cnd.le args[3]! args[2]!
  refuse p how

/-- The bytes a `throw` raises, where a side of an `if` is nothing else. -/
partial def thrown (v : Expr) : ReadM (Option (List Nat × List Expr)) := do
  unless v.isAppOfArity ``Except.error 3 do return none
  let bytes := v.appArg!
  -- Turn and call witnesses carry fixed revert bytes. Preserve the compact
  -- selector/operand encoding at the entry and for runtime operands.
  let st ← get
  -- Keep constant Panic bytes on the failing edge. Materializing the
  -- code as a variable here would force the array operation into a join.
  let panic := bytes.isAppOfArity ``errorPayload 2 && bytes.appFn!.appArg!.nat? == some 0x4e487b71
  if bytes.isAppOfArity ``errorPayload 2 && !(known bytes && (panic || st.level > 0 || !st.caller.isAnonymous)) then
    let code ← closed Nat bytes.appFn!.appArg!
    let args ← items (← head #[] bytes.appArg!)
    let vars ← args.mapM fun x => if x.isAppOf ``E.var then pure x else wbind (mkApp (mkConst ``WOp.of) x)
    return some (selectorBytes code, vars)
  unless known bytes do refuse bytes "the bytes of a revert are fixed"
  try return some (← closed (List Nat) bytes, [])
  catch _ => refuse bytes

/-- A side of an `if` of a `do` function, read as a body of its own after
    the bindings before it: its items, and how it ends. It ends in bytes
    raised; or at the rest of the function, with the call of it; or in
    the numbers the function returns. Each number given is an atom. -/
partial def sideOf (env : Array Expr) (e : Expr) (through : Bool := false) :
    ReadM (Array Item × Option (List Nat × List Expr) × Option Expr × Array Expr × Option (Expr × Expr)) := do
  let outer ← get
  -- A terminal arm must join with a terminal arm, even inside another join.
  let stops := if through then #[] else outer.later.toArray.map fun kept => kept.1
  set { outer with items := #[], side := true, stops := some stops }
  let v ← head env e
  -- A side with nothing not known in it is Lean's to work out.
  let v ← if v.hasExprMVar then pure v else headForm v
  let v := turnResult v
  let mut (raised, rest, outs, turn) := (none, none, #[], none)
  if let some data ← thrown v then raised := some data
  else if !through && v.getAppFn.isMVar && (← get).later.contains v.getAppFn.mvarId! then
    rest := some v
    for arg in v.getAppArgs do
      if arg.isMVar && (← get).atoms.contains arg.mvarId! then
        let x := (← nat #[] arg).1
        outs := outs.push (if (← get).arr then valW x else x)
      else if arg.isMVar && (← get).aatoms.contains arg.mvarId! then outs := outs.push (valA (← arrNo #[] arg))
  else if (← get).arr && v.isAppOfArity ``Except.ok 3 then
    -- Of a function that keeps arrays: each thing given is a `Val`, and
    -- the end of a turn says first whether it breaks.
    if v.appArg!.isAppOfArity ``stepOf 3 then
      let x := v.appArg!
      turn := some (v.appFn!, x.getArg! 0)
      outs := #[valW (← nat #[] (x.getArg! 1)).1] ++ (← vals (x.getArg! 0) #[] (x.getArg! 2))
    else
      let x ← head #[] v.appArg!
      let broke := x.isAppOfArity ``ForInStep.done 2
      if x.isAppOfArity ``ForInStep.yield 2 || broke then
        turn := some (v.appFn!, x.appFn!.appArg!)
        outs := #[valW (mkApp (mkConst ``E.num) (mkRawNatLit (if broke then 1 else 0)))] ++
          (← vals x.appFn!.appArg! #[] x.appArg!)
      else
        let result ← headForm v.appFn!.appArg!
        if result.isAppOf ``List then outs := (← items x).toArray.map valW
        else outs ← vals result #[] x
  else if v.isAppOfArity ``Except.ok 3 then
    -- The end of a turn of a `for`, or of the function.
    let x ← head #[] v.appArg!
    let broke := x.isAppOfArity ``ForInStep.done 2
    let given ← if x.isAppOfArity ``stepOf 3 then do
        turn := some (v.appFn!, x.getArg! 0)
        pure ((← nat #[] (x.getArg! 1)).1 :: (← leaves x.appArg!))
      else if x.isAppOfArity ``ForInStep.yield 2 || broke then do
        turn := some (v.appFn!, x.appFn!.appArg!)
        let state ← leaves x.appArg!
        -- Where the turn may break or raise, it says first whether it breaks.
        if (← get).exits then pure (mkApp (mkConst ``E.num) (mkRawNatLit (if broke then 1 else 0)) :: state)
        else if broke then throwError "unexpected break in a non-exiting loop layout"
        else pure state
      else if (← headForm v.appFn!.appArg!).isAppOf ``List then items x
      else leaves x
    for item in given do
      let atom ← if isAtom item then pure item else do
        let d := (← get).depth
        modify fun s => { s with items := s.items.push (.bind item), depth := d + 1 }
        pure (mkApp (mkConst ``E.var) (mkRawNatLit d))
      outs := outs.push atom
  else refuse v "a side of an `if` of a `do` function raises, returns, or goes on with the rest of the function"
  let inner ← get
  -- Only the arm is guarded. A continuation after the join can share
  -- fallible helpers again unless the join itself is inside another arm.
  set { inner with items := outer.items, side := outer.side, stops := outer.stops,
                   tables := outer.tables, pureLoops := outer.pureLoops }
  return (inner.items, raised, rest, outs, turn)

/-- An `if` of a `do` function by a test not known, `args` being those of
    the `ite`. A side that only raises makes it a requirement, and the
    other side is read on. Else the two sides are joined: each is a body
    of its own, what they give is chosen by the test, and the rest of the
    function is read once, with those numbers. -/
partial def mayIf (env : Array Expr) (args : Array Expr) (direct := false) : ReadM Expr := do
  let cnd ← test (args[1]!.instantiateRev env)
  let before ← get
  let d := before.depth
  let top := before.stops.isNone && before.level == 0
  -- What a requirement that passed says, outside every `if`.
  let learn (c : Expr) : ReadM Unit := do
    if let some (s, g) := failed c then
      if top && isAtom s && isAtom g then modify fun st => { st with facts := st.facts.push (s, g) }
  let require (orElse : Bool) (data : List Nat × List Expr) (other : Expr) : ReadM Expr := do
    modify fun s => { s with items := s.items.push (.throwIf cnd data orElse) }
    learn (if orElse then mkApp (mkConst ``Cnd.not) cnd else cnd)
    head env other
  -- The test is a variable of the join; a requirement has none.
  modify fun s => { s with depth := d + 1 }
  let (ia, ra, ka, oa, ta) ← sideOf env args[3]! direct
  if let (some data, true) := (ra, ia.isEmpty) then
    modify fun s => { s with depth := d, live := before.live }
    return ← require false data args[4]!
  let sb := (← get).depth
  modify fun s => { s with live := before.live }
  let (ib, rb, kb, ob, tb) ← sideOf env args[4]! direct
  if let (some data, true) := (rb, ib.isEmpty) then
    -- `if c then ... else throw`: the first side is read again, as the rest.
    let after ← get
    set { before with atoms := after.atoms, later := after.later, names := after.names }
    return ← require true data args[3]!
  -- One side ends and the other goes on: the rest is read as that side's.
  let (ia, ra, ka, oa, ta, ib, rb, kb, ob, tb, sb) ←
    if ka.map Expr.getAppFn != kb.map Expr.getAppFn then do
      let after ← get
      set { before with atoms := after.atoms, aatoms := after.aatoms, later := after.later, names := after.names,
                        depth := d + 1 }
      let (ia, ra, ka, oa, ta) ← sideOf env args[3]! true
      let sb := (← get).depth
      modify fun s => { s with live := before.live }
      let (ib, rb, kb, ob, tb) ← sideOf env args[4]! true
      pure (ia, ra, ka, oa, ta, ib, rb, kb, ob, tb, sb)
    else pure (ia, ra, ka, oa, ta, ib, rb, kb, ob, tb, sb)
  let result ← headForm (← headForm (args[0]!.instantiateRev env)).appArg!
  if (← get).arr then
    -- An array a side gives stands no longer: the one chosen does.
    let given := (oa ++ ob).filterMap fun v => if v.isAppOf ``Val.a then varNo? v.appArg! else none
    modify fun s => { s with live := before.live.filter (!given.contains ·) }
    return ← ajoin result cnd (d + 1) sb ia ra ka oa ta ib rb kb ob tb
  -- A side that raises after bindings gives numbers no one reads.
  let never := mkApp2 (mkConst ``Cnd.eq) (mkApp (mkConst ``E.num) (mkRawNatLit 0)) (mkApp (mkConst ``E.num) (mkRawNatLit 0))
  let m := if ra.isSome then ob.size else oa.size
  let zeros := (Array.replicate m (mkApp (mkConst ``E.num) (mkRawNatLit 0))).toList
  let body (items : Array Item) (raised : Option (List Nat × List Expr)) (outs : Array Expr) : ReadM Expr :=
    match raised with
    | some data => assembleDp (items.push (.throwIf never data)) zeros
    | none => assembleDp items outs.toList
  unless ra.isSome || rb.isSome || oa.size == ob.size do
    throwError "the reader cannot read an `if` of a `do` function: one side gives {oa.size} numbers {""
      }to what follows and the other {ob.size}"
  let a ← body ia ra oa
  let b ← body ib rb ob
  let db := (← get).depth
  let mut chosen := #[]
  for j in [:m] do chosen := chosen.push (← newAtom (mkApp (mkConst ``E.var) (mkRawNatLit (db + j))) false)
  modify fun s => { s with items := s.items.push (.join cnd a b m), depth := db + m }
  if let (some data, some _) := (ra, rb) then
    -- Both paths have already failed. Tell the enclosing side that no
    -- result shape is available here.
    return mkApp3 (mkConst ``Except.error [0,0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) result
      (← mkListLit (mkConst ``Nat) (data.1.map mkRawNatLit))
  match ka.orElse fun _ => kb with
  | some call =>
    -- The rest, once: each number a side gave is the one chosen.
    let mut j := 0
    let mut given := #[]
    for arg in call.getAppArgs do
      if arg.isMVar && (← get).atoms.contains arg.mvarId! then
        given := given.push chosen[j]!
        j := j + 1
      else given := given.push arg
    head #[] (mkAppN call.getAppFn given)
  | none =>
    -- Both sides end a turn of a `for`: the next state is what is chosen.
    if let some (ok, σ) := ta.orElse fun _ => tb then
      if chosen.isEmpty then refuse ok "a turn of a `for` leaves a state"
      -- Whether it breaks is the first number chosen.
      if (← get).exits then
        return mkApp ok (mkApp3 (mkConst ``stepOf) σ chosen[0]! (tuple (chosen.extract 1 chosen.size)))
      return mkApp ok (mkApp2 (mkConst ``ForInStep.yield [0]) σ (tuple chosen))
    -- Both sides return: the function returns what is chosen.
    let x ← if result.isAppOf ``List then mkListLit (mkConst ``Nat) chosen.toList
      else if nominal result then stateValue result chosen else pure (tuple chosen)
    return mkApp3 (mkConst ``Except.ok [0, 0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) result x

/-- The body of the function `f` (bound in `fenv`), its parameters bound to
    the arguments from number `i` on (bound in `aenv`). -/
partial def enter (fenv : Array Expr) (f : Expr) (aenv : Array Expr) (args : Array Expr) (i : Nat) :
    ReadM Expr := do
  if i == args.size then return ← head fenv f
  match f with
  | .mdata _ b => enter fenv b aenv args i
  | .lam _ type body _ =>
    let x ← bind aenv (type.instantiateRev fenv) args[i]!
    called x f.bindingName!
    enter (fenv.push x) body aenv args (i + 1)
  | _ =>
    if i + 1 == args.size then
      let x := args[i]!.instantiateRev aenv
      if (← get).call == some x && (f.getAppFn.constName?.any (·.getPrefix == `Adder.Core) ||
          (adder.coreOnly.get (← getOptions) && f.isLet)) then
        return ← head #[] (applyCall (f.instantiateRev fenv) x)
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
      let type ← headForm (← inferType x)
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

/-- Check the failure arm before exposing status and data to the kernel program. -/
partial def preResult (discr failure : Expr) : ReadM Expr := do
  let name := discr.getAppFn.constName?.get!
  unless name == ``Precompiles.tryWord || (← headForm failure).isAppOf ``Except.error do
    refuse discr precompileFailure
  preProjections discr

partial def preProjections (discr : Expr) : ReadM Expr := do
  let name := discr.getAppFn.constName?.get!
  let a := discr.getAppArgs
  unless a.size == (if name == ``precompileWord || name == ``Precompiles.tryWord then 3 else 4) && (← sameChain a[0]!) do
    refuse discr "expected the call passed to this function"
  let p ← if name == ``modexpWord then pure (Lean.mkConst ``Precompile.modexp) else headForm a[1]!
  unless p.isConst && known p do refuse p "expected a fixed precompile"
  let lane ← if isLane name then number a[3]! else pure 0
  if isLane name && (lane == 0 || lane > 8) then
    throwError "precompile output lane {lane} is outside the supported range 1 to 8"
  if name != ``modexpWord && a[2]!.isAppOfArity ``arrBytes 4 then
    let bs := a[2]!
    unless known bs.appArg! && (← number bs.appArg!) == 32 do refuse bs "expected full array words"
    let arr ← arrNo #[] (bs.getArg! 0)
    let start := (← nat #[] (bs.getArg! 1)).1
    let count := (← nat #[] (bs.getArg! 2)).1
    let projection (status : Bool) : ReadM Expr := do
      newAtom (← wbind (mkApp6 (mkConst ``WOp.apre) p (toExpr status) arr start count (mkRawNatLit (if status then 0 else lane)))) false
    let flag ← projection true
    return mkApp3 (mkConst ``tagged) (mkConst ``Nat) flag (← projection false)
  if name != ``modexpWord && a[2]!.isAppOfArity ``prefixBytes 2 then
    let arr ← arrNo #[] (a[2]!.getArg! 0)
    let len := (← nat #[] a[2]!.appArg!).1
    let projection (status : Bool) : ReadM Expr := do
      newAtom (← wbind (mkApp5 (mkConst ``WOp.bpre) p (toExpr status) arr len (mkRawNatLit (if status then 0 else lane)))) false
    let flag ← projection true
    return mkApp3 (mkConst ``tagged) (mkConst ``Nat) flag (← projection false)
  let (data, xs) ← preInput (← get).call.get! (if name == ``modexpWord then none else some a[2]!) a
  if lane > 0 && !data then refuse discr "wide results require a word array or calldata slice"
  let terms := xs.foldr (fun x rest => mkApp2 (mkConst ``E.more) x rest) (mkConst ``E.last)
  let projection (status : Bool) : ReadM Expr := do
    newAtom (← wbind (mkApp5 (mkConst ``WOp.pre) p (toExpr status) (toExpr data) terms (mkRawNatLit (if status then 0 else lane)))) false
  let flag ← projection true
  pure <| mkApp3 (mkConst ``tagged) (mkConst ``Nat) flag (← projection false)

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
    if (← get).arr && info.numDiscrs == 1 && discr.getAppFn.constName?.any isPrecompileCall then
      let failure := mkAppN (mkConst name us) ((args.map (·.instantiateRev env)).set! (first - 1)
        (mkApp (mkConst ``Option.none [0]) (mkConst ``Nat)))
      let result ← preResult discr failure
      front := front.push result
    else
      if !known discr && (← headForm (← inferType discr)).isAppOf ``Except then
        checkPrecompileCatch discr
      front := front.push (← if known discr then pure discr else do bind #[] (← inferType discr) discr)
  if info.numDiscrs == 1 && front.back!.isAppOf ``tagged then
    let x := front.back!
    let branch := fun v => mkAppN (mkConst name us)
      ((args.map (·.instantiateRev env)).set! (first - 1) v)
    let no := branch (mkApp (mkConst ``Option.none [0]) (x.getArg! 0))
    let yes := branch (mkApp2 (mkConst ``Option.some [0]) (x.getArg! 0) x.appArg!)
    let p := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (x.getArg! 1) (mkRawNatLit 0)
    if (← headForm (← inferType no)).isConstOf ``Nat then
      let c := mkApp2 (mkConst ``weq) (x.getArg! 1) (mkRawNatLit 0)
      return mkApp3 (mkConst ``choose) c no yes
    return ← mayIf #[] #[← inferType no, p, mkConst ``True.intro, no, yes]
  let matcher ← instantiateValueLevelParams (← getConstInfo name) us
  let partly := mkAppN matcher front
  let (taken, held) ← forallBoundedTelescope (← inferType partly) (some alts) fun hs _ => do
    let chosen ← headForm (mkAppN partly hs)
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
  let type ← headForm type
  -- Keep the oracle projection opaque until a primitive checks its origin.
  if type.isConstOf ``Chain || type.isConstOf ``ChainCtx then return e.instantiateRev env
  if type.isConstOf ``Nat then return ← named (← nat env e)
  if (← get).arr && isArr type then return ← arrv env e
  -- Byte slices are consumed by the hash. Binding their list elements
  -- here would expand the division in wordBytes or project Call.data.
  if (← get).arr && type.isAppOf ``List then
    let bytes := e.instantiateRev env
    if bytes.isAppOf ``errorPayload || bytes.isAppOf ``lowBytes || bytes.isAppOf ``dataBytes || bytes.isAppOf ``bytesAt then return bytes
  if type.isForall && givesMay type then return ← keep env type e
  if known e then return e
  if type.isForall || type.isConstOf ``Outcome then return ← keep env type e
  if type.isConstOf ``Bool then return e.instantiateRev env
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
    unless type.isForall do type ← headForm type
    let .forallE _ domain rest _ := type | refuse type "it takes no argument"
    let x ← bind #[] domain arg
    bound := bound.push x
    type := rest.instantiate1 x
  return bound

/-- A number as an `E`, and whether it is a field element. -/
partial def nat (env : Array Expr) (e : Expr) : ReadM (Expr × Bool) := do
  let v ← head env e
  atHead v (natHead v)

partial def natHead (v : Expr) : ReadM (Expr × Bool) := do
  if v.isConstOf ``Bool.true || v.isConstOf ``Bool.false then
    return (mkApp (mkConst ``E.num) (mkRawNatLit (if v.isConstOf ``Bool.true then 1 else 0)), false)
  -- Nat's own `+`, `*` or `-`: a binding of a `do` function, which `Dp.fits`
  -- holds to the word's operation by a bound.
  if let some op := naturalOp v then
    if v.hasExprMVar then
      let shown ← written v
      unless (← get).may do
        throwError "{← arithmeticSite (← get).path op}the reader cannot read {shown}: Nat's own arithmetic is read in a function that returns {""
          }`May`. In any other write `wadd`, `wmul` or `wsub`"
      let (a, _) ← nat #[] (v.getArg! 4)
      let (b, _) ← nat #[] (v.getArg! 5)
      -- In a turn of a `for`, its `i`: the count less the turns left.
      -- A literal range with a helper exit is a real loop too. Carry the
      -- count so the same exact subtraction fact applies in either layout.
      let st ← get
      let a ← if op == ``NOp.sub && b == turnsLeft && st.counts == some a && (num? a).isSome then do
          let slot := (st.carried.idxOf? a).getD st.carried.size
          if slot == st.carried.size then modify fun s => { s with carried := s.carried.push a }
          pure (mkApp (mkConst ``E.var) (mkRawNatLit (carriedFrom + slot)))
        else pure a
      let st ← get
      let index := op == ``NOp.sub && b == turnsLeft && st.counts.isSome &&
        (var? a).any fun n => n ≥ carriedFrom && st.carried[n - carriedFrom]? == st.counts
      -- In an Ap, distinguish the range index from bounded Nat operations.
      if st.arr then
        unless index do
          -- For [lo:hi], the subtraction uses hi rather than the count.
          -- A calldata argument retains its word bound inside a turn.
          let a := if op == ``NOp.sub && isCarried a then
              let slot := (var? a).getD 0 - carriedFrom
              let input := do
                let v ← st.carried[slot]?
                let x ← if st.level == 1 then some v else do
                  let .mvar id := v | none
                  let (x, _, 0) ← st.atoms[id]? | none
                  some x
                st.inputs[← var? x]?
              input.getD a
            else a
          return (← wbind (mkApp3 (mkConst ``WOp.nat) (mkConst op) a b), false)
        modify fun s => { s with indexed := true }
        return (← wbind (mkApp (mkConst ``WOp.idx) (varNo ((var? a).getD 0))), false)
      if (← get).level > 0 && !index then
        throwError "{← arithmeticSite (← get).path op}the reader cannot read {shown} in a loop's body: Nat's own arithmetic is read outside loops, {""
          }but for the `i` of a `for i in [0:n]` and `n - i`"
      let exact := index || op == ``NOp.sub && (← get).facts.contains (b, a)
      let d := (← get).depth
      modify fun s => { s with items := s.items.push (.nat op exact a b), depth := d + 1,
                               natural := s.natural.push (d, shown, s.path, op) }
      return (mkApp (mkConst ``E.var) (mkRawNatLit d), false)
  -- What is read of an array the function keeps: a word under a name.
  if (← get).arr then
    if v.isAppOfArity ``GetElem?.getElem! 8 then
      unless isArr (← headForm (v.getArg! 0)) do refuse v "what is indexed is an array of numbers"
      let a ← arrNo #[] (v.getArg! 6)
      let i := (← nat #[] (v.getArg! 7)).1
      return (← wbind (mkApp2 (mkConst ``WOp.aget) a i), false)
    if v.isAppOfArity ``Array.size 2 then
      return (← wbind (mkApp (mkConst ``WOp.alen) (← arrNo #[] v.appArg!)), false)
    if v.isAppOfArity ``keccakBytes 2 then
      unless some (← headForm v.appFn!.appArg!) == (← get).call do refuse v "it is not the call the function is given"
      let raw := v.appArg!
      let pref := raw.isAppOfArity ``HAppend.hAppend 6 && (raw.getArg! 4).isAppOfArity ``wordBytes 1
      let slice := if pref then raw.appArg! else raw
      if slice.isAppOfArity ``dataBytes 3 || slice.isAppOfArity ``bytesAt 3 then
        let src := slice.getArg! 0
        let expected := if slice.isAppOf ``dataBytes then v.getArg! 0 else mkApp (mkConst ``Call.data) (v.getArg! 0)
        unless src == expected do refuse slice "it is not the data of the call the function is given"
        let x ← if pref then do
            let x := (← nat #[] (raw.getArg! 4).appArg!).1
            pure (mkApp2 (mkConst ``Option.some [0]) (mkConst ``E) x)
          else pure (mkApp (mkConst ``Option.none [0]) (mkConst ``E))
        let o := (← nat #[] (slice.getArg! 1)).1
        let n := (← nat #[] slice.appArg!).1
        return (← wbind (mkApp3 (mkConst ``WOp.dhash) o n x), false)
      if pref then
        let tail := raw.appArg!
        unless tail.isAppOfArity ``lowBytes 2 && known (tail.getArg! 0) do
          refuse tail "a word prefix can be followed by a fixed lowBytes slice"
        let n ← number (tail.getArg! 0)
        let part (x : Expr) (k : Nat) := do
          let cut ← mkAppM ``Prod.mk #[mkRawNatLit (32 - k), mkRawNatLit k]
          mkAppM ``Prod.mk #[x, cut]
        let first ← part (raw.getArg! 4).appArg! 32
        let last ← part tail.appArg! (min 32 n)
        let parts ← mkListLit (← inferType first) [first, last]
        return ← nat #[] (mkApp2 (mkConst ``keccakOf) (v.getArg! 0) parts)
      let bytes ← head #[] raw
      unless bytes.isAppOfArity ``arrBytes 4 do refuse v "the bytes hashed are `arrBytes` of an array"
      let a ← arrNo #[] (bytes.getArg! 0)
      let start := (← nat #[] (bytes.getArg! 1)).1
      let count := (← nat #[] (bytes.getArg! 2)).1
      unless known (bytes.getArg! 3) do refuse bytes "how many bytes of an entry are hashed is a number known"
      let width ← number (bytes.getArg! 3)
      return (← wbind (mkApp4 (mkConst ``WOp.ahash) a start count (mkRawNatLit width)), false)
  -- The turns left of a `for`, which are no more than its count.
  if v.isAppOfArity ``Min.min 4 then
    -- Neither is read as a number here: the body does not take the count
    -- along for this.
    let st ← get
    -- A count that is written out is that number.
    let standsFor (e : Expr) : ReadM (Option Expr) := do
      match ← head #[] e with
      | .mvar m => return st.atoms[m]?.map (·.1)
      | h => return (h.rawNatLit?.orElse fun _ => h.nat?).map fun c => mkApp (mkConst ``E.num) (mkRawNatLit c)
    if st.counts.isSome && (← standsFor (v.getArg! 2)) == some turnsLeft && (← standsFor (v.getArg! 3)) == st.counts then
      return (turnsLeft, false)
    unless st.arr do refuse v "`min` is read of the turns a `for` has left and its count"
    let a := (← nat #[] (v.getArg! 2)).1
    let b := (← nat #[] (v.getArg! 3)).1
    return (← wbind (mkApp2 (mkConst ``WOp.least) a b), false)
  -- What is read of the call the function is given.
  if v.isAppOfArity ``Call.word 2 then
    unless some (← headForm v.appFn!.appArg!) == (← get).call do refuse v "it is not the call the function is given"
    let (o, _) ← nat #[] v.appArg!
    -- At an offset that is known, a calldata word like an argument.
    if let some c := num? o then return (mkApp (mkConst ``E.arg) (mkRawNatLit c), false)
    return (mkApp (mkConst ``E.read) o, false)
  if v.isAppOfArity ``dataSize 1 || v.isAppOfArity ``callValue 1 then
    unless some (← headForm v.appArg!) == (← get).call do refuse v "it is not the call the function is given"
    return (mkConst (if v.isAppOfArity ``dataSize 1 then ``E.size else ``E.value), false)
  if v.isAppOfArity ``keccak 2 then
    unless ← sameChain (v.getArg! 0) do refuse v "it is not the call the function is given"
    match ← items (← head #[] v.appArg!) with
    | [a] => return (mkApp (mkConst ``E.hash1) a, false)
    | [a, b] => return (mkApp2 (mkConst ``E.hash2) a b, false)
    | _ => refuse v "a hash is of one word or of two"
  if v.isAppOfArity ``keccakOf 2 then
    unless ← sameChain (v.getArg! 0) do refuse v "it is not the call the function is given"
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
    -- A grandparent slot is named by its origin until the parent
    -- captures it. Local slot numbers coincide across frames.
    let x := if level + 1 < (← get).level then v else x
    let at_ ← match (← get).carried.idxOf? x with
      | some i => pure i
      | none => modifyGet fun s => (s.carried.size, { s with carried := s.carried.push x })
    return (mkApp (mkConst ``E.var) (mkRawNatLit (carriedFrom + at_)), true)
  let .const name _ := v.getAppFn | refuse v "it is not a number written with the operations of Plain.lean"
  -- Field arithmetic names its modulus first, or is modulo p.
  let (name, operands, secondary) ← match modular.lookup name with
    | some same =>
      let some m := v.getAppArgs[0]? | refuse v
      unless known m do refuse m "a modulus is a number known as the function is read"
      pure (same, v.getAppArgs.extract 1 v.getAppNumArgs, ← wordModulus (← number m))
    | none =>
      let field := name == ``fadd || name == ``fmul || name == ``fneg || name == ``felt || name == ``entryAt
      pure (name, v.getAppArgs, ← if field then wordModulus P else pure none)
  if let some m := secondary then
    if name == ``entryAt then refuse v "a turn table needs the kernel's primary scalar modulus"
    let n := mkApp (mkConst ``E.num) (mkRawNatLit m)
    let reduce (x : Expr) := mkApp3 (mkConst ``E.op2) (mkConst ``Op.mod) x n
    match name, ← operands.mapM (nat #[]) with
    | ``felt, #[(a, _)] => return (reduce a, false)
    | ``fneg, #[(a, _)] =>
      return (reduce (mkApp3 (mkConst ``E.op2) (mkConst ``Op.sub) n (reduce a)), false)
    | _, #[(a, _), (b, _)] =>
      let op := if name == ``fadd then ``Op.addmod else ``Op.mulmod
      return (mkApp4 (mkConst ``E.op3) (mkConst op) a b n, false)
    | _, _ => refuse v
  if name == ``entryAt then
    let #[table, turn] := operands | refuse v
    unless known table do refuse table "a table is constants"
    let entries ←
      try closed (List Nat) table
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

/-- A word of a function that keeps arrays, bound to a `WOp`: the `E` it is. -/
partial def wbind (o : Expr) : ReadM Expr := do
  let d := (← get).depth
  modify fun s => { s with items := s.items.push (.wop o), depth := d + 1 }
  return mkApp (mkConst ``E.var) (mkRawNatLit d)

/-- An array the function keeps, as what stands for it: one bound before,
    a new one (`Array.replicate`), or one with an entry set (`set!`),
    under a new binding. A loop takes an outer array along, except
    for a literal, which gets a local binding by value. -/
partial def arrv (env : Array Expr) (e : Expr) : ReadM Expr := do
  let v ← head env e
  atHead v (arrvHead v)

partial def arrvHead (v : Expr) : ReadM Expr := do
  -- A closed application can still allocate mutable storage. Stop at
  -- the allocator before considering evaluation as a constant table.
  let v ← if known v && !isArrayOp (v.getAppFn.constName?.getD .anonymous) then
    withCanUnfoldPred (fun _ c => pure (!isArrayOp c.name)) (headForm v)
    else pure v
  let literal (xs : List Nat) : ReadM Expr := do
    if let some (_, a) := (← get).tables.find? (fun t => t.1 == xs) then return a
    unless xs.length < 2^32 && xs.all (· < 2^256) do
      refuse v "a literal array has fewer than 2^32 entries, each below 2^256"
    let o := mkApp (mkConst ``AOp.alit) (← mkListLit (mkConst ``Nat) (xs.map mkRawNatLit))
    let d := (← get).depth
    let a ← newArr d
    modify fun s => { s with items := s.items.push (.aop o), depth := d + 1,
                             live := s.live.erase d, tables := s.tables.push (xs, a), literals := s.literals.insert a.mvarId! xs }
    return a
  if let .mvar m := v then
    if let some xs := (← get).literals[m]? then return ← literal xs
    let some (j, level) := (← get).aatoms[m]? | refuse v "it is not an array the function keeps"
    if level == (← get).level then return v
    let at_ ← match (← get).acarried.idxOf? j with
      | some i => pure i
      | none => modifyGet fun s => (s.acarried.size, { s with acarried := s.acarried.push j })
    return ← newArr (acarriedFrom + at_)
  let bound (o : Expr) : ReadM Expr := do
    let d := (← get).depth
    modify fun s => { s with items := s.items.push (.aop o), depth := d + 1 }
    newArr d
  let element (x : Expr) : ReadM Expr := do
    let x ← if uintLimb (v.getArg! 0) then mkAppM ``Word256.val #[x] else pure x
    return (← nat #[] x).1
  if v.isAppOfArity ``Array.replicate 3 then
    let n := (← nat #[] (v.getArg! 1)).1
    let x ← element (v.getArg! 2)
    return ← bound (mkApp2 (mkConst ``AOp.anew) n x)
  if v.isAppOfArity ``Array.set! 4 then
    let base ← arrv #[] (v.getArg! 1)
    if base.isMVar && (← get).literals.contains base.mvarId! then
      refuse v "a literal array is read-only"
    let a ← arrNo #[] base
    let i := (← nat #[] (v.getArg! 2)).1
    let x ← element (v.getArg! 3)
    modify fun s => { s with live := s.live.filter fun j => some j != varNo? a }
    return ← bound (mkApp3 (mkConst ``AOp.aset) a i x)
  if known v then
    let xs ←
      try closed (Array Nat) v
      catch _ => refuse v "it is not a constant array of words"
    return ← literal xs.toList
  if v.isAppOfArity ``Array.mk 2 then
    let xs ← items v.appArg!
    let num := fun i => mkApp (mkConst ``E.num) (mkRawNatLit i)
    let mut a ← bound (mkApp2 (mkConst ``AOp.anew) (num xs.length) (num 0))
    for x in xs, i in [:xs.length] do
      let j ← arrNo #[] a
      modify fun s => { s with live := s.live.filter fun n => some n != varNo? j }
      a ← bound (mkApp3 (mkConst ``AOp.aset) j (num i) x)
    return a
  refuse v "an array is a literal, `Array.replicate n v`, `a.set! i v`, or one bound before"

/-- The variable an array is, marked. -/
partial def arrNo (env : Array Expr) (e : Expr) : ReadM Expr := do
  let .mvar m ← arrv env e | refuse e "it is not an array the function keeps"
  let some (j, _) := (← get).aatoms[m]? | refuse e "it is not an array the function keeps"
  return varNo j

/-- Flatten products in projection order. Absent payloads are all zero. -/
partial def vals (type : Expr) (env : Array Expr) (e : Expr) : ReadM (Array Expr) := do
  let t ← headForm type
  if nominal t then
    let val := mkAppN (mkConst (t.getAppFn.constName! ++ `val)) t.getAppArgs
    return #[valW (← nat #[] (mkApp val (e.instantiateRev env))).1]
  if t.isConstOf ``PUnit then return #[]
  if isArr t then return #[valA (← arrNo env e)]
  if t.isAppOf ``Prod then
    let (info, v) ← constructed (← head env e)
    unless info.name == ``Prod.mk do refuse v "expected a tuple"
    return (← vals (t.getArg! 0) #[] v.appFn!.appArg!) ++ (← vals t.appArg! #[] v.appArg!)
  if t.isAppOf ``Option then
    let v ← head env e
    let num := fun n => valW (mkApp (mkConst ``E.num) (mkRawNatLit n))
    if v.isAppOf ``Option.none then return Array.replicate (← kindsOf t).size (num 0)
    unless v.isAppOf ``Option.some || v.isAppOf ``tagged do refuse v "expected an option"
    let flag ← if v.isAppOf ``tagged then do pure (valW (← nat #[] (v.getArg! 1)).1) else pure (num 1)
    return #[flag] ++ (← vals t.appArg! #[] v.appArg!)
  if let some (ctor, fields) ← recordFields? t then
    let (info, v) ← constructed (← head env e)
    unless info.name == ctor do refuse v "expected a record"
    let mut out := #[]
    for field in fields, arg in v.getAppArgs[info.numParams:] do
      out := out ++ (← vals field #[] arg)
    return out
  return #[valW (← nat env e).1]

/-- A `for` of a function that keeps arrays, `args` being the type of its
    state, its count, where it starts and its step as `loopExc` has them:
    a loop whose state is numbers and arrays. The turn is read once, as a
    body of its own that ends in whether it breaks and the next state;
    the words and the arrays it takes from outside are listed, the count
    last of the words where the turn reads its `i`. -/
partial def aloop (env : Array Expr) (args : Array Expr) (raised : Expr) (coreCall : Option Expr := none) : ReadM Expr := do
  let fail {α : Type} (why : String) : ReadM α := throwError "the reader cannot read a loop: {why}"
  let count := (← nat env args[1]!).1
  let stateType ← headForm (args[0]!.instantiateRev env)
  let ks ← kindsOf stateType
  let k := ks.size
  let starts ← vals stateType env args[2]!
  let outer ← get
  -- Every array that stands is taken along, read by the turn or not:
  -- the code keeps what it knows of a region through a loop only so.
  let kept := outer.live.filter fun j => !starts.any fun v => v.isAppOf ``Val.a && varNo? v.appArg! == some j
  -- Translate inherited array slots through the immediate parent.
  let aatoms := outer.aatoms.fold (fun m id (j,l) =>
    if l < outer.level then m.insert id (acarriedFrom + outer.acarried.idxOf j, outer.level)
    else m) outer.aatoms
  set { outer with items := #[], depth := k, pureLoops := {}, level := outer.level + 1, side := false, carried := #[], aatoms, acarried := kept, chosen := #[],
                   stops := none, counts := some count, exits := true, indexed := false, live := #[], tables := #[] }
  let mut state := #[]
  for i in [:k] do
    state := state.push (← if ks[i]! then newArr i else newAtom (mkApp (mkConst ``E.var) (mkRawNatLit i)) false)
  modify fun s => { s with live := s.live ++ (Array.range kept.size).map (acarriedFrom + ·) }
  let step := args[3]!.instantiateRev env
  let input ← stateValue stateType state
  let v ← match coreCall with
    | none => head #[] (mkApp2 step (← newAtom turnsLeft false) input)
    | some cd => do
      let mut i := mkRawNatLit 0
      if !step.isLambda || step.bindingBody!.hasLooseBVar 0 then
        modify fun s => {s with indexed := true, carried := #[count]}
        i ← newAtom (← wbind (mkApp (mkConst ``WOp.idx) (varNo carriedFrom))) false
      head #[] (applyCall (step.beta #[i,input]) cd)
  -- After the last check, `pure (.yield ())` can be entirely known.
  let v ← if v.hasExprMVar then pure v else headForm v
  let v := turnResult v
  unless v.isAppOfArity ``Except.ok 3 do
    fail "a turn of a `for` ends in the next state or in `break`: this one raises wherever it goes"
  let mut mark := mkApp (mkConst ``E.num) (mkRawNatLit 0)
  let nexts ← if v.appArg!.isAppOfArity ``stepOf 3 then do
      mark := (← nat #[] (v.appArg!.getArg! 1)).1
      vals stateType #[] (v.appArg!.getArg! 2)
    else do
      let (info, next) ← constructed (← head #[] v.appArg!)
      if info.name == ``ForInStep.done then mark := mkApp (mkConst ``E.num) (mkRawNatLit 1)
      else unless info.name == ``ForInStep.yield do fail "a turn of a `for` ends in the next state or in `break`"
      vals stateType #[] next.appArg!
  let inner ← get
  -- The words taken from outside, the count last where the turn reads its `i`.
  let wc := inner.indexed
  let all := (List.range inner.carried.size).toArray
  let order := match wc, inner.carried.idxOf? count with
    | true, some c => (all.filter (· != c)).push c
    | _, _ => all
  -- With no state, ran projects the first carried word. Keep the count
  -- when even the turn itself takes no words.
  let witness := k == 0 && inner.carried.isEmpty
  let (nw, na) := (if witness then 1 else inner.carried.size, inner.acarried.size)
  -- The state first, then what is taken, words and arrays, then the turn's own.
  let to (n : Nat) : Nat :=
    if n ≥ acarriedFrom then k + nw + (n - acarriedFrom)
    else if n ≥ carriedFrom then k + (order.idxOf? (n - carriedFrom)).getD 0
    else if n ≥ k then n + nw + na else n
  let body := renumberFrame to (← assembleAp inner.items k (← apRet (#[valW mark] ++ nexts)))
  let at_ := outer.depth
  let cw := if witness then #[count] else (if wc then order.pop else order).map (inner.carried[·]!)
  set { outer with atoms := inner.atoms, aatoms := outer.aatoms.fold (fun all m v => all.insert m v) inner.aatoms,
                   later := inner.later, afns := inner.afns, natural := inner.natural, names := inner.names }
  let cw ← cw.mapM fun x => if x.isMVar then do pure (← nat #[] x).1 else pure x
  modify fun s => { s with items := outer.items.push (.afor count ks starts cw wc (inner.acarried.map varNo) body at_),
                           depth := at_ + k, live := kept }
  let mut ended := #[]
  for i in [:k] do
    ended := ended.push (← if ks[i]! then newArr (at_ + i)
      else newAtom (mkApp (mkConst ``E.var) (mkRawNatLit (at_ + i))) false)
  return mkApp3 (mkConst ``Except.ok [0, 0]) raised stateType (← stateValue stateType ended)

/-- The sides of an `if` of a function that keeps arrays, joined: each an
    `Ap` from the variable it starts at, what they give chosen by the
    test, and the rest read once with what is chosen. -/
partial def ajoin (result cnd : Expr) (sa sb : Nat) (ia : Array Item) (ra : Option (List Nat × List Expr)) (ka : Option Expr)
    (oa : Array Expr) (ta : Option (Expr × Expr)) (ib : Array Item) (rb : Option (List Nat × List Expr)) (kb : Option Expr)
    (ob : Array Expr) (tb : Option (Expr × Expr)) : ReadM Expr := do
  let fail {α : Type} (why : String) : ReadM α :=
    throwError "the reader cannot read an `if` of a function that keeps arrays: {why}"
  let ks := (if ra.isSome then ob else oa).map (·.isAppOf ``Val.a)
  unless rb.isSome || ks == ob.map (·.isAppOf ``Val.a) do
    fail "its sides do not give the same numbers and arrays to what follows"
  let db := (← get).depth
  -- Ap.req ends the selected arm after any earlier requirements. The
  -- unreachable return must still typecheck, without using sibling slots.
  let body (items : Array Item) (start stop : Nat) (raised : Option (List Nat × List Expr)) (outs : Array Expr) :
      ReadM Expr := do
    let some data := raised | assembleAp items start (← apRet outs)
    let zero := mkApp (mkConst ``E.num) (mkRawNatLit 0)
    let mut tail ← apRet (ks.map fun isArray => if isArray then valA (varNo stop) else valW zero)
    if ks.contains true then
      let empty := mkApp (mkConst ``AOp.alit) (← mkListLit (mkConst ``Nat) [])
      tail := mkApp3 (mkConst ``Ap.arr) (varNo stop) empty tail
    assembleAp (items.push (.throwIf (mkApp2 (mkConst ``Cnd.eq) zero zero) data)) start tail
  let a ← body ia sa sb ra oa
  let b ← body ib sb db rb ob
  let mut chosen := #[]
  for j in [:ks.size] do
    -- A number both sides give is that number: whether a turn breaks,
    -- where neither side does, stays the 0 that says no turn may.
    let same := ra.isNone && rb.isNone && (num? oa[j]!.appArg!).isSome &&
      num? oa[j]!.appArg! == num? ob[j]!.appArg!
    chosen := chosen.push (← if ks[j]! then newArr (db + j)
      else newAtom (if same then oa[j]!.appArg! else mkApp (mkConst ``E.var) (mkRawNatLit (db + j))) false)
  modify fun s => { s with items := s.items.push (.ajoin cnd a b ks db), depth := db + ks.size }
  if let (some data, some _) := (ra, rb) then
    -- Both paths have already failed. Tell the enclosing side that no
    -- result shape is available here.
    return mkApp3 (mkConst ``Except.error [0,0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) result
      (← mkListLit (mkConst ``Nat) (data.1.map mkRawNatLit))
  match ka.orElse fun _ => kb with
  | some call =>
    let mut j := 0
    let mut given := #[]
    for arg in call.getAppArgs do
      if arg.isMVar && ((← get).atoms.contains arg.mvarId! || (← get).aatoms.contains arg.mvarId!) then
        given := given.push chosen[j]!
        j := j + 1
      else given := given.push arg
    head #[] (mkAppN call.getAppFn given)
  | none =>
    if let some (ok, σ) := ta.orElse fun _ => tb then
      if chosen.isEmpty then refuse ok "a turn of a `for` leaves a state"
      return mkApp ok (mkApp3 (mkConst ``stepOf) σ chosen[0]! (← stateValue σ (chosen.extract 1 chosen.size)))
    let x ← if result.isAppOf ``List then mkListLit (mkConst ``Nat) chosen.toList else stateValue result chosen
    return mkApp3 (mkConst ``Except.ok [0, 0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) result x

/-- Flatten the parameters and results of a shared helper in the array
    kernel. Read each body once per frame shape, including its checks. -/
partial def acall (name : Name) (us : List Level) (args : Array Expr) : ReadM (Option Expr) := do
  let fail {α : Type} (why : String) : ReadM α :=
    throwError "the reader cannot read a call of {name}, a function kept as one (`plain_fn`): {why}"
  let .defnInfo info ← getConstInfo name | fail "it is no definition"
  let (takes, result) ← forallTelescope info.type fun xs result => do
    let mut takes : Array (Option Expr) := #[]
    for x in xs do
      let type ← headForm (← inferType x)
      if type.isConstOf ``Call then takes := takes.push none
      else takes := takes.push (some type)
    return (takes, ← headForm result)
  let may := result.isAppOfArity ``Except 2
  let resultType ← if may then headForm result.appArg! else pure result
  let rks ← kindsOf resultType
  if args.size < takes.size then return none
  if args.size > takes.size then fail "it is given more than it takes"
  if hasSmartUnfoldingDecl (← getEnv) name then fail "it is defined by recursion"
  let mut given := #[]
  let mut handed : Array Nat := #[]
  for i in [:takes.size] do
    match takes[i]! with
    | none => unless some args[i]! == (← get).call do fail "it is given a call that is not the one the function is given"
    | some type =>
      let fields ← vals type #[] args[i]!
      for v in fields do
        if v.isAppOf ``Val.a then handed := handed.push ((varNo? v.appArg!).getD 0)
      given := given ++ fields
  -- An array that stands and is not given goes through the function all
  -- the same, and comes back as it was: the code keeps what it knows of
  -- a region through a call only so.
  let live := (← get).live
  let omitArrays := adder.scalarFrames.get (← getOptions) || (← get).side || live.any (· ≥ acarriedFrom)
  let through := if omitArrays then #[] else live.filter (!handed.contains ·)
  given := given ++ through.map fun j => valA (varNo j)
  let pks := (← (takes.filterMap id).mapM (fun t => do kindsOf t)).flatten ++ Array.replicate through.size true
  let own := rks
  let rks := rks ++ Array.replicate through.size true
  let f ← match (← get).afns.findIdx? (fun fn => fn.1 == name && fn.2.1.size == pks.size) with
    | some f => pure f
    | none =>
      let outer ← get
      set { outer with caller := name, inputs := #[], items := #[], depth := pks.size, level := 0, side := false, carried := #[], acarried := #[],
                       chosen := #[], stops := none, counts := none, exits := false, indexed := false, live := #[], tables := #[] }
      let mut params := #[]
      let mut j := 0
      for i in [:takes.size] do
        match takes[i]! with
        | none => params := params.push args[i]!
        | some type =>
          let mut fields := #[]
          for array in ← kindsOf type do
            fields := fields.push (← if array then newArr j else newAtom (mkApp (mkConst ``E.var) (mkRawNatLit j)) false)
            j := j + 1
          params := params.push (← stateValue type fields)
      let mut more := #[]
      for _ in [:through.size] do
        more := more.push (← newArr j)
        j := j + 1
      let v ← head #[] (mkAppN (info.value.instantiateLevelParams info.levelParams us) params)
      let v ← if v.hasExprMVar then pure v else headForm v
      if may && !v.isAppOfArity ``Except.ok 3 then fail "its body ends in what it returns: it does not raise"
      let mut outs ← vals resultType #[] (if may then v.appArg! else v)
      for a in more do outs := outs.push (valA (← arrNo #[] a))
      let inner ← get
      let cut ← if adder.projectArrays.get (← getOptions) && !adder.closedFrames.get (← getOptions) then
          projectArrays inner.afns.size pks inner.items outs
        else pure none
      let (fs,body) ← match cut with
        | some (inputs,results,remote,wrapper) =>
          pure (inner.afns.push (name ++ `payload, inputs, results, remote), wrapper)
        | none => pure (inner.afns, ← assembleAp inner.items pks.size (← apRet outs))
      set { outer with atoms := inner.atoms, aatoms := outer.aatoms.fold (fun all m v => all.insert m v) inner.aatoms,
                       later := inner.later, natural := inner.natural,
                       names := inner.names, afns := fs.push (name, pks, rks, body) }
      pure fs.size
  let d := (← get).depth
  modify fun s => { s with items := s.items.push (.acall f given rks d), depth := d + rks.size,
                           live := s.live.filter fun j => !handed.contains j && !through.contains j }
  let mut out := #[]
  for j in [:own.size] do
    out := out.push (← if own[j]! then newArr (d + j) else newAtom (mkApp (mkConst ``E.var) (mkRawNatLit (d + j))) false)
  -- What went through is from here on what came back.
  for i in [:through.size] do
    let (was, now) := (through[i]!, d + own.size + i)
    modify fun s => { s with
      aatoms := s.aatoms.fold (fun all m v => if v == (was, s.level) then all.insert m (now, s.level) else all) s.aatoms,
      live := s.live.push now }
  let resultValue ← stateValue resultType out
  if !may then return some resultValue
  return some (mkApp3 (mkConst ``Except.ok [0, 0]) result.appFn!.appArg! resultType resultValue)

/-- The numbers of a tuple, however many. -/
partial def leaves (e : Expr) : ReadM (List Expr) := do
  let t ← headForm (← inferType e)
  if t.isConstOf ``PUnit then return []
  if t.isConstOf ``Nat then return [(← nat #[] e).1]
  -- A typed word is the number it holds, as `vals` has it.
  if nominal t then
    return [(← nat #[] (mkApp (mkAppN (mkConst (t.getAppFn.constName! ++ `val)) t.getAppArgs) e)).1]
  let (info, v) ← constructed (← head #[] e)
  unless info.name == ``Prod.mk do refuse v "it is not a tuple of numbers"
  return (← nat #[] v.appFn!.appArg!).1 :: (← leaves v.appArg!)

/-- The `k` numbers of a loop's state: a number, or a tuple of them. -/
partial def parts (k : Nat) (env : Array Expr) (e : Expr) : ReadM (Array (Expr × Bool)) := do
  if k == 1 then return #[← nat env e]
  let (info, v) ← constructed (← head env e)
  unless info.name == ``Prod.mk do refuse v "it is not a tuple of numbers"
  return #[← nat #[] v.appFn!.appArg!] ++ (← parts (k - 1) #[] v.appArg!)

/-- `iterate n init step`: a loop of the body. `step` is read once, on a
    state and a number of turns left that stand for themselves, as a body
    of its own; what it takes from outside the loop is listed. With
    `raises`, the type of what a `do` function raises, the loop is a `for`
    over a range as `loopExc` has it: the step ends in `ForInStep.yield`
    of the next state, an `if` in it is a join, and the body is a `Dp`. -/
partial def loop (env : Array Expr) (args : Array Expr) (raises : Option Expr := none) : ReadM Expr := do
  let fail {α : Type} (why : String) : ReadM α := throwError "the reader cannot read a loop: {why}"
  if (← get).level > 0 then fail "it is inside a loop's body: put it in a function the body calls (`plain_fn`)"
  let count := (← nat env args[1]!).1
  -- The state: a number or a tuple of them.
  let k ← size (← headForm (args[0]!.instantiateRev env)) fail
  -- Whether a number is field arithmetic the kernel has a node of.
  let arithmetic (v : Expr × Bool) : ReadM Bool := do
    return v.2 && !isCarried v.1 && !v.1.isAppOf ``E.ite && !(← get).chosen.contains v.1 && v.1 != turnsLeft
  let starts ← parts k env args[2]!
  let startField ← starts.mapM arithmetic
  -- A turn that may break or raise says first whether it breaks.
  let exits := raises.isSome && (← mayLeave (args[3]!.instantiateRev env))
  -- The body, read on its own: the state is its first variables.
  let outer ← get
  set { outer with items := #[], depth := k, level := 1, side := false, carried := #[], chosen := #[], stops := none,
                   counts := if raises.isSome then some count else none, exits := exits }
  let mut state := #[]
  for i in [:k] do state := state.push (← newAtom (mkApp (mkConst ``E.var) (mkRawNatLit i)) true)
  let step := mkApp2 (args[3]!.instantiateRev env) (← newAtom turnsLeft false) (tuple state)
  let mut mark := mkApp (mkConst ``E.num) (mkRawNatLit 0)
  let nexts ← if raises.isSome then do
      -- A turn of a `for` goes on with the next state, or breaks with it.
      let v ← head #[] step
      unless v.isAppOfArity ``Except.ok 3 do
        fail "a turn of a `for` ends in the next state or in `break`: this one raises wherever it goes"
      if v.appArg!.isAppOfArity ``stepOf 3 then
        -- What an `if` whose sides end the turn chose.
        mark := (← nat #[] (v.appArg!.getArg! 1)).1
        parts k #[] (v.appArg!.getArg! 2)
      else
        let (info, next) ← constructed (← head #[] v.appArg!)
        if info.name == ``ForInStep.done then
          unless exits do fail "unexpected break in a non-exiting loop layout"
          mark := mkApp (mkConst ``E.num) (mkRawNatLit 1)
        else unless info.name == ``ForInStep.yield do fail "a turn of a `for` ends in the next state or in `break`"
        parts k #[] next.appArg!
    else parts k #[] step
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
      | .join cnd a b _ => wordUses b (wordUses a (wordUses cnd acc))
      | .nat _ _ a b => wordUses b (wordUses a acc)
      | .throwIf cnd data _ => data.2.foldl (fun a x => wordUses x a) (wordUses cnd acc)
      | _ => acc) #[])
  let read := nexts.foldl (fun acc v => if (var? v.1).isSome then acc else wordUses v.1 acc) read
  -- A state the kernel chooses between, turn by turn, is words.
  let mut residue := (Array.range k).map fun i =>
    !exits && (startField[i]! || small starts[i]!) && (nextField[i]! || small nexts[i]!) && !read.contains i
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
                   fns := inner.fns, bodies := inner.bodies, natural := inner.natural }
  -- What the body takes from outside it knows by its residue, unless it
  -- reads it anywhere but as an operand of field arithmetic: then the
  -- kernel carries the word. Those come first.
  let values := next ++ inner.items.flatMap fun
    | .bind value => #[value]
    | .call _ args _ => args
    | .join cnd a b _ => #[cnd, a, b]
    | .nat _ _ a b => #[a, b]
    | .throwIf cnd data _ => #[cnd] ++ data.2.toArray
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
  let isWord (n : Nat) : Bool :=
    if n < k then !residue[n]! else n < k + words
  let final (e : Expr) : Expr := reflag isWord (renumber e)
  let mut body := mkApp (mkConst ``Prog.ret) (← mkListLit (mkConst ``E) (next.toList.map final))
  if raises.isSome then
    for item in inner.items do
      if exits && item matches .throwIf .. then continue
      unless item matches .bind _ | .call .. | .join .. | .nat .. do
        fail "a turn of a `for` binds, calls, raises and joins the sides of an `if`: a loop inside it is one in a function it calls, and so is what a function it calls raises"
    body := final (← assembleDp inner.items (if exits then mark :: next.toList else next.toList))
  else for item in inner.items.reverse do
    match item with
    | .bind value => body := mkApp2 (mkConst ``Prog.let_) (final value) body
    | .call idx args results =>
      body := mkApp4 (mkConst ``Prog.call) (mkRawNatLit idx) (← mkListLit (mkConst ``E) (args.toList.map final))
        (mkRawNatLit results) body
    | _ => fail "its body requires, or holds a loop: a loop inside a loop is one in a function the body calls"
  let carried := order.map (inner.carried[·]!)
  let (cw, cr) := (carried.extract 0 words, carried.extract words carried.size)
  modify fun s => { s with
    items := s.items.push (if exits then .fore count init cw cr body
      else if raises.isSome then .forl count init (residue.map (!·)) cw cr body
      else .loop count init (residue.map (!·)) cw cr body),
    depth := s.depth + k }
  let mut ended := #[]
  for i in [:k] do
    ended := ended.push (← newAtom (mkApp (mkConst ``E.var) (mkRawNatLit (outer.depth + i))) residue[i]!)
  -- A `for` gives its state to what follows, as a `do` function does.
  if let some raised := raises then
    return mkApp3 (mkConst ``Except.ok [0, 0]) raised (← headForm (args[0]!.instantiateRev env)) (tuple ended)
  return tuple ended
where
  /-- How many numbers a state of this type is. -/
  size (type : Expr) (fail : String → ReadM Nat) : ReadM Nat := do
    if type.isConstOf ``Nat then return 1
    if let .app (.app (.const ``Prod _) first) rest := type then
      if (← headForm first).isConstOf ``Nat then return 1 + (← size (← headForm rest) fail)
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

partial def preInput (cd : Expr) (raw : Option Expr) (a : Array Expr) : ReadM (Bool × List Expr) := do
  let some bs := raw | do
    let size := mkApp (mkConst ``E.num) (mkRawNatLit 32)
    return (false, [size,size,size,(← nat #[] a[1]!).1,(← nat #[] a[2]!).1,(← nat #[] a[3]!).1])
  if bs.isAppOfArity ``dataBytes 3 || bs.isAppOfArity ``bytesAt 3 then
    let src := if bs.isAppOf ``dataBytes then cd else mkApp (mkConst ``Call.data) cd
    unless ← sameTerm (bs.getArg! 0) src do refuse bs "expected this call's data"
    return (true, [(← nat #[] (bs.getArg! 1)).1,(← nat #[] bs.appArg!).1])
  if bs.isAppOfArity ``wordBytes 1 then return (false, [(← nat #[] bs.appArg!).1])
  if bs.isAppOfArity ``List.flatMap 4 && (bs.getArg! 2).isConstOf ``wordBytes then
    return (false, ← items bs.appArg!)
  refuse bs "expected calldata, wordBytes, or a list of words flatMapped with wordBytes"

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

-- A call may hide an allocation or a failing turn several frames deep.
-- The reader emits callees first, so this table needs just one pass.
private def guardedCall (effects : Array Bool) (p : Expr) : Bool :=
  (p.find? fun x => x.isAppOfArity ``Ap.call 5 &&
    effects[(x.getArg! 0).rawNatLit?.getD effects.size]?.getD true).isSome

register_option adder.directJoins : Bool := {
  defValue := false
  descr := "Keep native array joins instead of lowering conditional effects to guarded loops"
}

private def breakJoin (p : Expr) : Bool :=
  -- A native break already guards the remaining straight-line stores.
  -- Keep its exit edge instead of copying the full state into a new loop.
  let exits (side : Expr) := side.isAppOf ``Ap.ret && side.appArg!.isAppOf ``List.cons &&
    side.appArg!.appFn!.appArg! == valW (mkApp (mkConst ``E.num) (mkRawNatLit 1))
  let rest := p.appArg!
  rest.isAppOf ``Ap.ret && rest.appArg!.isAppOf ``List.cons &&
    var? rest.appArg!.appFn!.appArg!.appArg! == varNo? (p.getArg! 4) &&
    (exits (p.getArg! 1) || exits (p.getArg! 2))

private def guardedJoin (effects : Array Bool) (p : Expr) : Bool := Id.run do
  if !p.isAppOf ``Ap.join then return false
  let arrays := (p.getArg! 3).listLit?.get!.2.any (·.isConstOf ``Bool.true)
  let early := breakJoin p
  for side in [p.getArg! 1, p.getArg! 2] do
    let used := side.getUsedConstants
    if guardedCall effects side || (arrays && ((!early && used.contains ``Ap.arr) || used.contains ``Ap.loop ||
        used.contains ``Ap.call)) || (side.find? fun x => x.isAppOfArity ``Ap.loop 9 &&
          (x.getArg! 6).getUsedConstants.contains ``Ap.req).isSome then return true
  return false

private def slotWord (i : Nat) := mkApp (mkConst ``E.var) (mkRawNatLit i)
private def literalWord (n : Nat) := mkApp (mkConst ``E.num) (mkRawNatLit n)

-- For a read-only hash choice or two fresh allocations consumed only by
-- final word reads, return those words from each arm. No fresh region
-- crosses the back edge. Calls and loops stay in the shared continuation.
private def consumerJoin? (p : Expr) : MetaM (Option Expr) := do
  let a := p.getArg! 1
  let b := p.getArg! 2
  let rest := p.appArg!
  unless p.getArg! 3 == (← kindsLit #[true]) do return none
  let hash := a.isAppOf ``Ap.ret && b.isAppOf ``Ap.ret && a != b &&
    rest.getUsedConstants.contains ``WOp.ahash
  let fresh (x : Expr) := x.isAppOf ``Ap.arr && (x.getArg! 1).isAppOf ``AOp.anew &&
    x.appArg!.isAppOf ``Ap.ret && x.appArg!.appArg!.listLit?.map Prod.snd == some [valA (x.getArg! 0)]
  unless hash || (fresh a && fresh b) do return none
  let mut q := rest
  while q.isAppOf ``Ap.word do q := q.appArg!
  unless q.isAppOf ``Ap.ret do return none
  let vs := q.appArg!.listLit?.get!.2
  unless vs.all (·.isAppOf ``Val.w) do return none
  let d := p.getArg! 4
  let use := fun x => if !hash then mkApp3 (mkConst ``Ap.arr) d (x.getArg! 1) rest else
    renumberFrame (fun i =>
      if some i == varNo? d then (varNo? x.appArg!.appFn!.appArg!.appArg!).get! else i) rest
  let slot := (varNo? d <|> d.rawNatLit?).get!
  return some (mkAppN p.getAppFn #[p.getArg! 0, use a, use b,
    ← kindsLit (Array.replicate vs.length false), d,
    ← apRet ((Array.range vs.length).map fun i => valW (slotWord (slot+i)))])

/-- Lift a loop-invariant local zero buffer to an additional loop slot. The stores
    at the back edge make the next iteration see a fresh array. We only
    schedule a straight chain here; the equation below checks the actual
    reset, all variable numbers and the continuation. -/
def localBuffer (p : Expr) : Option (Expr × Expr) := Id.run do
  unless p.isAppOfArity ``Ap.loop 9 && (p.getArg! 1).isAppOf ``List.cons do return none
  let mut b := p.getArg! 6
  while b.isAppOf ``Ap.word || b.isAppOf ``Ap.arr do
    if b.isAppOf ``Ap.arr && (b.getArg! 1).isAppOf ``AOp.anew then
      let mut rest := b.appArg!
      while rest.isAppOf ``Ap.word || rest.isAppOf ``Ap.arr do
        if rest.isAppOf ``Ap.arr && (rest.getArg! 1).isAppOf ``AOp.anew then return none
        rest := rest.appArg!
      unless rest.isAppOf ``Ap.ret do return none
      let o := b.getArg! 1
      unless num? o.appArg! == some 0 do return none
      let len := o.getArg! 0
      if (num? len).isSome then return some (b,len)
      if let some i := var? len then
        let some (_,ks) := (p.getArg! 1).listLit? | return none
        let some (_,cw) := (p.getArg! 3).listLit? | return none
        if i ≥ ks.length then
          if let some v := cw[i-ks.length]? then return some (b,v)
          if i == ks.length + cw.length && (p.getArg! 4).isConstOf ``Bool.true then
            return some (b,p.getArg! 0)
      return none
    b := b.appArg!
  return none

private def consLit (ty : Name) (h t : Expr) := mkApp3 (mkConst ``List.cons [0]) (mkConst ty) h t

def liftBuffer (p alloc len : Expr) : MetaM Expr := do
  let a := p.getAppArgs
  let d := (varNo? a[7]!).get!
  let localId := (varNo? (alloc.getArg! 0)).get!
  let move := renumberFrame fun i => if i == localId then 0 else i+1
  let mut b := a[6]!
  let mut ops := #[]
  let mut fresh := localId+2
  let mut cur := localId
  let mut writes := #[]
  while b.isAppOf ``Ap.word || b.isAppOf ``Ap.arr do
    if b != alloc then
      let j := (varNo? (b.getArg! 0)).get!
      fresh := max fresh (j+2)
      if b.isAppOf ``Ap.arr && (b.getArg! 1).isAppOf ``AOp.aset &&
          varNo? ((b.getArg! 1).getArg! 0) == some cur then
        writes := writes.push (move ((b.getArg! 1).getArg! 1))
        cur := j
      ops := ops.push (move b.appFn!)
    b := b.appArg!
  unless b.isAppOf ``Ap.ret do throwError "expected a straight buffer turn"
  let mut slot := if cur == localId then 0 else cur+1
  let num := fun i => mkApp (mkConst ``E.num) (mkRawNatLit i)
  for index in writes.reverse, i in [:writes.size] do
    let set := mkApp3 (mkConst ``AOp.aset) (varNo slot) index (num 0)
    ops := ops.push (mkApp2 (mkConst ``Ap.arr) (varNo (fresh+i)) set)
    slot := fresh+i
  let vs := move b.appArg!
  let vals := mkApp vs.appFn! (consLit ``Val (valA (varNo slot)) vs.appArg!)
  let body := ops.foldr (fun o x => mkApp o x) (mkApp (mkConst ``Ap.ret) vals)
  let ks := consLit ``Bool (mkConst ``Bool.true) a[1]!
  let init := consLit ``Val (valA a[7]!) a[2]!
  let rest := renumberFrame (fun i => if i < d then i else i+1) a[8]!
  let loop := mkAppN p.getAppFn ((((a.set! 1 ks).set! 2 init).set! 6 body).set! 8 rest)
  return mkApp3 (mkConst ``Ap.arr) a[7]! (mkApp2 (mkConst ``AOp.anew) len (num 0)) loop

/-- References to slots in this frame. A nested body has its own numbering. -/
private partial def mentions (j : Nat) (x : Expr) (word := false) : Bool := Id.run do
  if (if word then var? x else varNo? x) == some j then return true
  if !x.isApp then return false
  if x.isAppOfArity ``Ap.loop 9 then
    return (x.getAppArgs.set! 6 (mkRawNatLit 0)).any (mentions j · word)
  return mentions j x.appArg! word || mentions j x.appFn! word

-- Walk backwards from each result to the incoming array it updates. This
-- only chooses a layout. The one-turn proofs check the actual slot mapping.
private def roots (p : Expr) (base : Nat) : Array (Option Nat) := Id.run do
  let mut path := #[]
  let mut q := p
  while !q.isAppOf ``Ap.ret do
    path := path.push q
    q := q.appArg!
  let mut ids := q.appArg!.listLit?.get!.2.toArray.map fun v => varNo? v.appArg!
  for op in path.reverse do
    if op.isAppOf ``Ap.arr && (op.getArg! 1).isAppOf ``AOp.aset then
      ids := ids.map fun j => if j == varNo? (op.getArg! 0) then varNo? ((op.getArg! 1).getArg! 0) else j
    if op.isAppOf ``Ap.loop || op.isAppOf ``Ap.call then
      let loop := op.isAppOf ``Ap.loop
      let d := (varNo? (op.getArg! (if loop then 7 else 3))).get!
      let args := (op.getArg! (if loop then 2 else 1)).listLit?.get!.2
      let ks := (op.getArg! (if loop then 1 else 2)).listLit?.get!.2
      let arrays := args.filterMap fun v => varNo? v.appArg!
      ids := ids.map fun j => do
        let i ← j
        if i < d || i ≥ d + ks.length then return i
        arrays[((ks.take (i-d)).filter (·.isConstOf ``Bool.true)).length]?
  return ids.map fun i => i.filter (· < base)

/-- A guarded arm is a fresh frame. Only free variables are captured.
    Array roots occupy state slots, so an in-place update does not also
    pass a second, read-only alias of the same region. -/
private def armLoop (p count ks init : Expr) (slots : Array (Option Nat)) (base d : Nat)
    (rest : Expr) : MetaM Expr := do
  let k := slots.size
  let mut ws := #[]
  let mut ars := #[]
  for i in [:base] do
    if mentions i p && !slots.contains (some i) then ars := ars.push i
    if mentions i p true then ws := ws.push i
  let mut cw := ws.map slotWord
  if k == 0 && cw.isEmpty then cw := #[count]
  let start := k + cw.size + ars.size
  let move (i : Nat) :=
    if i ≥ base then start + (i - base)
    else if let some j := slots.idxOf? (some i) then j
    else if let some j := ars.idxOf? i then k + cw.size + j
    else k + ws.idxOf i
  let mut q := renumberFrame move p
  let mut ops := #[]
  while !q.isAppOf ``Ap.ret do
    ops := ops.push q.appFn!
    q := q.appArg!
  let values := consLit ``Val (valW (literalWord 0)) q.appArg!
  let body := ops.foldr (fun op t => mkApp op t) (mkApp q.appFn! values)
  return mkAppN (mkConst ``Ap.loop) #[count,ks,init,← mkListLit (mkConst ``E) cw.toList,
    bool false,← mkListLit (mkConst ``Nat) (ars.map varNo).toList,body,varNo d,rest]

private def guardArms (p : Expr) (base : Nat) : MetaM Expr := do
  let a := p.getArg! 1
  let b := p.getArg! 2
  let ks := p.getArg! 3
  let kinds := ks.listLit?.get!.2.toArray
  let d := (varNo? (p.getArg! 4)).get!
  let flag := mkApp (mkConst ``Cnd.word) (p.getArg! 0)
  let zero := literalWord 0
  let isZero := mkApp (mkConst ``E.op1) (mkConst ``Op.iszero)
  let neg := mkApp isZero flag
  let pos := mkApp isZero neg
  if a.isAppOf ``Ap.ret || b.isAppOf ``Ap.ret then
    let (skip,arm,n) := if a.isAppOf ``Ap.ret then (a,b,neg) else (b,a,pos)
    return ← armLoop arm n ks skip.appArg! (roots skip base) base d p.appArg!
  -- Save the Boolean before either arm. The first result becomes the
  -- second loop's initial state, passed through unchanged on a zero count.
  let left := roots a base
  let right := roots b base
  let slots := left.zipWith (fun x y => x <|> y) right
  let mut seed := #[]
  let mut fresh := #[]
  for isArray in kinds, j in [:kinds.size] do
    if isArray.isConstOf ``Bool.true then
      let i := slots[j]!.getD (d + fresh.size)
      if slots[j]!.isNone then fresh := fresh.push i
      seed := seed.push (valA (varNo i))
    else seed := seed.push (valW zero)
  let saved := d + fresh.size
  let mid := saved + 1
  let last := mid + kinds.size
  let pass := kinds.mapIdx fun i ty => if ty.isConstOf ``Bool.true then valA (varNo (mid+i)) else valW (slotWord (mid+i))
  let rest := renumberFrame (fun i => if i < d then i else last + (i-d)) p.appArg!
  let second ← armLoop b (mkApp isZero (slotWord saved)) ks
    (← mkListLit (mkConst ``Val) pass.toList) slots base last rest
  let first ← armLoop a (slotWord saved) ks (← mkListLit (mkConst ``Val) seed.toList) slots base mid second
  let snap := mkApp (mkConst ``WOp.of) pos
  let empty := mkApp (mkConst ``AOp.alit) (← mkListLit (mkConst ``Nat) [])
  return fresh.foldr (fun i q => mkApp3 (mkConst ``Ap.arr) (varNo i) empty q)
    (mkApp3 (mkConst ``Ap.word) (varNo saved) snap first)

partial def schedule (p : Expr) (base : Nat := 0) (effects : Array Bool := #[]) : MetaM Expr := do
  if p.isAppOf ``Ap.ret then return p
  let a := p.getAppArgs
  let len := fun i => a[i]!.listLit?.get!.2.length
  let slot := fun i => (varNo? a[i]!).get!
  let next := if p.isAppOf ``Ap.loop then slot 7 + len 1
    else if p.isAppOf ``Ap.join then slot 4 + len 3
    else if p.isAppOf ``Ap.call then slot 3 + len 2
    else if p.isAppOf ``Ap.req then base else slot 0 + 1
  let tail ← schedule p.appArg! next effects
  let q := mkApp p.appFn! tail
  if p.isAppOf ``Ap.loop then
    if let some (alloc,n) := localBuffer p then return ← liftBuffer q alloc n
    let start := len 1 + len 3 + len 5 + (if a[4]!.isConstOf ``Bool.true then 1 else 0)
    return mkAppN p.getAppFn (q.getAppArgs.set! 6 (← schedule a[6]! start effects))
  if p.isAppOf ``Ap.join then
    -- Decide before scheduling nested stores. Turning a store into a loop
    -- would itself force the enclosing break into another guarded loop.
    if adder.directJoins.get (← getOptions) || (breakJoin q && !guardedJoin effects q) then return q
    if let some h ← consumerJoin? q then
      if (h.getArg! 1).isAppOf ``Ap.arr then return ← guardArms h base
      return h
    let x ← schedule a[1]! base effects
    let y ← schedule a[2]! base effects
    let j := mkAppN p.getAppFn ((q.getAppArgs.set! 1 x).set! 2 y)
    if guardedJoin effects j then return ← guardArms j base
    return j
  return q

/-- A wide frame need not carry a region that is dead both in the
    turn and in its continuation. Keep enclosing turns conservative. -/
private partial def thin (p : Expr) (after : List Expr := []) : MetaM Expr := do
  if p.isAppOf ``Ap.ret then return p
  let tail ← thin p.appArg! after
  let q := mkApp p.appFn! tail
  if p.isAppOf ``Ap.join then
    let a ← thin (p.getArg! 1) (tail :: after)
    let b ← thin (p.getArg! 2) (tail :: after)
    return mkAppN p.getAppFn ((q.getAppArgs.set! 1 a).set! 2 b)
  unless p.isAppOf ``Ap.loop do return q
  let a := q.getAppArgs
  let ca := a[5]!.listLit?.get!.2.toArray
  let base := a[1]!.listLit?.get!.2.length + a[3]!.listLit?.get!.2.length +
    (if a[4]!.isConstOf ``Bool.true then 1 else 0)
  if ca.size < 2 || tail.getUsedConstants.contains ``AOp.anew then return q
  let inner ← thin a[6]!
  let keep := (Array.range ca.size).filter fun i =>
    mentions (base+i) inner || (tail :: after).any (mentions (varNo? ca[i]!).get! ·)
  if keep.size == ca.size then return q
  let inner ← thin a[6]! (keep.toList.map fun i => varNo (base+i))
  let to (j : Nat) := if j < base then j else if j < base + ca.size then
    base + keep.idxOf (j-base) else j - (ca.size - keep.size)
  let cs ← mkListLit (mkConst ``Nat) (keep.map (ca[·]!)).toList
  return mkAppN q.getAppFn ((a.set! 5 cs).set! 6 (renumberFrame to inner))

/-- Keep calldata-independent functions ahead of functions which inspect
    the transaction. A non-leaf satellite requires a closed prefix. Both
    groups retain the dependency order established by the reader. -/
private def orderClosed (body : Expr) : ReadM Expr := do
  let fs := (← get).afns
  let mut localOnly : Array Bool := #[]
  for (_,_,_,e) in fs do
    let needs := localOnly
    let hit := e.find? fun x =>
      x.isConstOf ``E.read || x.isConstOf ``E.arg || x.isConstOf ``E.size ||
      x.isConstOf ``E.value || x.isConstOf ``WOp.dhash || x.isConstOf ``WOp.bpre || x.isConstOf ``WOp.pre || x.isConstOf ``WOp.apre ||
      (x.isAppOfArity ``Ap.call 5 && needs[(x.getArg! 0).rawNatLit?.getD fs.size]?.getD true)
    localOnly := localOnly.push hit.isSome
  let ids := Array.range fs.size
  let order := ids.filter (!localOnly[·]!) ++ ids.filter (localOnly[·]!)
  if order == ids then return body
  let rename (e : Expr) := e.replace fun x => do
    _root_.guard (x.isAppOfArity ``Ap.call 1)
    return mkApp x.getAppFn (mkRawNatLit (order.idxOf (← x.appArg!.rawNatLit?)))
  let reordered := order.map fun i =>
    let (c,pk,rk,e) := fs[i]!
    (c,pk,rk,rename e)
  modify fun s => {s with afns := reordered}
  return rename body

/-- The body of a function that returns `May`, read from the call of it:
    its modulus, the functions it calls and its `Dp`. Where `Dp.fits`
    refuses one of Nat's operations, that is said here, with the operation. -/
def readMay (name : Name) (call : Expr) (lower : Bool) : ReadM Expr := do
  let v ← head #[] call
  let v ← if v.hasExprMVar then pure v else headForm v
  let v ← if (← get).arr && v.isAppOfArity ``Except.error 3 then do
    let some data ← thrown v | refuse v "expected a revert payload"
    let zero := mkApp (mkConst ``E.num) (mkRawNatLit 0)
    let always := mkApp2 (mkConst ``Cnd.eq) zero zero
    modify fun s => { s with items := s.items.push (.throwIf always data) }
    -- The unconditional requirement makes this return unreachable.
    pure (mkApp3 (mkConst ``Except.ok [0,0]) (v.getArg! 0) (v.getArg! 1)
      (← mkListLit (mkConst ``Nat) []))
  else pure v
  unless v.isAppOfArity ``Except.ok 3 do
    refuse v "a function that returns `May` ends in the numbers it returns"
  if (← get).arr then
    -- Of a function that keeps arrays: its modulus, the functions it
    -- calls, each the kinds of its parameters and its body, and its `Ap`.
    let outs := (← items (← head #[] v.appArg!)).toArray.map valW
    let body ← assembleAp (← get).items 0 (← apRet outs)
    let body ← thin body
    let body ← if adder.closedFrames.get (← getOptions) then orderClosed body else pure body
    let mut effects := #[]
    let kinds := mkApp (mkConst ``List [0]) (mkConst ``Bool)
    let fnType := mkApp2 (mkConst ``Prod [0, 0]) kinds (mkConst ``Ap)
    let mut fns := #[]
    for (_, pks, _, fnBody) in (← get).afns do
      let fn ← if lower then schedule fnBody pks.size effects else pure fnBody
      let used := fn.getUsedConstants
      effects := effects.push (used.contains ``Ap.req || used.contains ``AOp.anew || guardedCall effects fn)
      fns := fns.push (mkApp4 (mkConst ``Prod.mk [0, 0]) kinds (mkConst ``Ap) (← kindsLit pks) fn)
    let body ← if lower then schedule body 0 effects else pure body
    let fnList ← mkListLit fnType fns.toList
    let listType := mkApp (mkConst ``List [0]) fnType
    let plain (e : Expr) : Expr := e.replace fun x => (varNo? x).map mkRawNatLit
    return mkApp4 (mkConst ``Prod.mk [0, 0]) (Lean.mkConst ``Nat) (mkApp2 (mkConst ``Prod [0, 0]) listType (mkConst ``Ap))
      (mkRawNatLit ((← get).modulus.getD P))
      (mkApp4 (mkConst ``Prod.mk [0, 0]) listType (mkConst ``Ap) (plain fnList) (plain body))
  let body ← assembleDp (← get).items (← items (← head #[] v.appArg!))
  let m := (← get).modulus.getD P
  for c in (← get).residues do
    unless c < m do
      throwError "the reader cannot read a loop: its state holds the number {c}, which is not below the modulus {m}"
  let nat := Lean.mkConst ``Nat
  let fnType := mkApp2 (mkConst ``Prod [0, 0]) nat (mkApp2 (mkConst ``Prod [0, 0]) nat (mkConst ``Prog))
  let fns := (← get).fns.toList.map fun (_, idx, k, _, fnBody) =>
    mkApp4 (mkConst ``Prod.mk [0, 0]) nat (mkApp2 (mkConst ``Prod [0, 0]) nat (mkConst ``Prog)) (mkRawNatLit idx)
      (mkApp4 (mkConst ``Prod.mk [0, 0]) nat (mkConst ``Prog) (mkRawNatLit k) fnBody)
  let fns ← mkListLit fnType fns
  -- The first of Nat's operations no bound holds to a word.
  let unfit := mkAppN (mkConst ``Dp.unfit) #[mkConst ``Bool.true, body, mkApp (Lean.mkConst ``Trie.nil) nat,
    mkApp (mkConst ``List.nil [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``E) (mkConst ``E)), mkRawNatLit 0]
  let found ← try closed (Option Nat) unfit
    catch e => throwError "the reader could not run `Dp.unfit` on the body of {name}: {e.toMessageData}"
  if let some d := found then
    let (shown,path,op) := ((← get).natural.find? (·.1 == d)).map (·.2) |>.getD (s!"binding {d}",(← get).path,.anonymous)
    -- A function with a `for` is read from `counted`'s rewriting of it.
    let name := if name.isStr && name.getString! == "counted" then name.getPrefix else name
    let site ← arithmeticSite path op
    inSource path <| throwError "{site}the reader cannot read `{shown}` in {name}: no bound says it is the word's operation. {""
      }A sum or a product must be below 2^256 by what bounds its operands, and what is subtracted from must be: {""
      }bound them with a requirement before it (`if x ≥ 2 ^ 64 then throw ...`), or write `wadd`, `wmul`, `wsub`"
  let listType := mkApp (mkConst ``List [0]) fnType
  return mkApp4 (mkConst ``Prod.mk [0, 0]) nat (mkApp2 (mkConst ``Prod [0, 0]) listType (mkConst ``Dp)) (mkRawNatLit m)
    (mkApp4 (mkConst ``Prod.mk [0, 0]) listType (mkConst ``Dp) fns body)

/-- The function `name` as its modulus and a `Prog`, its parameters the
    calldata words. A function with no field arithmetic has p for a modulus. -/
private def readBody (name : Name) (placed : Bool := false) (place : Array Name := #[]) (arr : Bool := false) (lower : Bool := false) :
    MetaM (Expr × Array (Name × Array Bool × Array Bool × Expr) × Array (Name × Nat)) := do
  let (call, arity, kind) ← signature name
  let read : ReadM Expr := do
    modify fun s => { s with placed := placed, place := place, may := kind == .may, arr := arr }
    let mut params := #[]
    if call then
      let given ← mkFreshExprMVar (mkConst ``Call) .syntheticOpaque
      modify fun s => { s with call := some given }
      params := #[given]
    let binders ← forallTelescope (← getConstInfo name).type fun xs _ => xs.mapM fun x => x.fvarId!.getUserName
    for i in [:arity] do
      let arg := mkApp (mkConst ``E.arg) (mkRawNatLit (4 + 32 * i))
      -- In a `do` function an argument is a variable: a requirement bounds one.
      let x ← if kind == .may then do
          let d := (← get).depth
          modify fun s => { s with items := s.items.push (.bind arg), depth := d + 1 }
          newAtom (mkApp (mkConst ``E.var) (mkRawNatLit d)) false
        else newAtom arg false
      if arr then modify fun s => { s with inputs := s.inputs.push arg }
      called x binders[params.size]!
      params := params.push x
    let call := mkAppN (mkConst name) params
    if kind == .may then return ← readMay name call lower
    let last ← match kind with
      | .number => pure (mkApp (mkConst ``Prog.ret) (← mkListLit (mkConst ``E) [(← nat #[] call).1]))
      | .list => pure (mkApp (mkConst ``Prog.ret) (← mkListLit (mkConst ``E) (← items (← head #[] call))))
      | .outcome | .may => side #[] call
    let mut prog ← assembleOnto (← get).items last
    -- The functions first, each after those it calls.
    for (_, idx, k, _, body) in (← get).fns.reverse do
      prog := mkApp4 (mkConst ``Prog.fn) (mkRawNatLit idx) (mkRawNatLit k) body prog
    let m := (← get).modulus.getD P
    for c in (← get).residues do
      unless c < m do
        throwError "the reader cannot read a loop: its state holds the number {c}, which is not below the modulus {m}"
    return mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Nat) (mkConst ``Prog) (mkRawNatLit m) prog
  let (prog, st) ← read.run {path := #[sourceName name]}
  return (prog, st.afns, st.fns.map fun (n,i,_,_,_) => (n,i))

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

def checkCoreOnly (name : Name) : MetaM Unit := do
  unless adder.coreOnly.get (← getOptions) do return
  let env ← getEnv
  let defs ← reached name
  for n in defs do
    let some (.defnInfo d) := env.find? n | continue
    let used := d.value.getUsedConstants
    if [``ForIn.forIn, ``Bind.bind, ``loopExc, ``loopId].any used.contains ||
        (d.type.getForallBody.isAppOf ``Surface.View &&
          [``Pure.pure, ``MonadExcept.throw, ``MonadExceptOf.throw].any used.contains) then
      throwError "adder.coreOnly: legacy control flow in '{n}', use adder_do or Adder.Core"

    -- Hand-written Core terms bypass adder_do's operand elaborator.
    -- Check scalar helpers before lowerValue can expand their definitions.
    if used.any (·.getPrefix == `Adder.Core) then
      for c in used do
        unless defs.contains c do continue
        let some (.defnInfo helper) := env.find? c | continue
        let t := helper.type.getForallBody
        if t.isConstOf ``Nat || t.isConstOf ``Bool then
          Surface.Forward.checkHelper env c 12

def usesCore (name : Name) : CoreM Bool := do
  let env ← getEnv
  return (← reached name).any fun c => (env.find? c).any fun
    | .defnInfo d => d.value.getUsedConstants.any (·.getPrefix == `Adder.Core)
    | _ => false

private def readWithFrames (name : Name) (placed := false) (place : Array Name := #[]) (arr := false) (lower := false) :
    MetaM (Expr × Array (Name × Array Bool × Array Bool × Expr) × Array (Name × Nat)) := do
  try readBody name placed place arr lower
  catch e => throw (← located #[sourceName name] e)

def readFunction (name : Name) (placed : Bool := false) (place : Array Name := #[]) (arr : Bool := false) (lower : Bool := false) :
    MetaM Expr := do
  checkCoreOnly name
  return (← readWithFrames name placed place arr lower).1

elab "reify% " f:ident : term => do
  readFunction (← realizeGlobalConstNoOverloadWithInfo f)

/-- The same for a function that returns `May`: its modulus, the functions
    it calls and its `Dp`. -/
elab "reify_may% " f:ident : term => do
  readFunction (← realizeGlobalConstNoOverloadWithInfo f)

elab "reify_may_placed% " f:ident : term => do
  readFunction (← realizeGlobalConstNoOverloadWithInfo f) true

/-- The same for a function that keeps arrays: its modulus, the functions
    it calls and its `Ap` (`DoArr.lean`). -/
elab "reify_arr% " f:ident : term => do
  readFunction (← realizeGlobalConstNoOverloadWithInfo f) (arr := true)

/-- Frame names in the same order as the initial array export. Use this
    on the counted function before applying a placement plan. -/
elab "frame_names% " f:ident : term => do
  let (_,frames,_) ← readWithFrames (← realizeGlobalConstNoOverloadWithInfo f) (arr := true)
  return mkStrLit (String.intercalate "\n" (frames.toList.map fun e => e.1.toString))

-- Scalar functions and their loops share a numbering space. Preserve
-- holes so a function's name stays aligned with the plan's FN number.
elab "scalar_frame_names% " f:ident : term => do
  let (_,_,frames) ← readWithFrames (← realizeGlobalConstNoOverloadWithInfo f)
  let mut names := #[]
  for (c, i) in frames do
    while names.size < i do names := names.push "-"
    names := names.push c.toString
  return mkStrLit (String.intercalate "\n" names.toList)

elab "scheduled% " f:ident : term => do
  let x ← readFunction (← realizeGlobalConstNoOverloadWithInfo f) (arr := true) (lower := true)
  return x.appArg!

/-- The same with every function written out where it is called. -/
elab "reify_placed% " f:ident : term => do
  readFunction (← realizeGlobalConstNoOverloadWithInfo f) true

/-- The same with the functions named written out where they are called,
    and each other one kept. -/
elab "reify_placing% " f:ident gs:ident* : term => do
  readFunction (← realizeGlobalConstNoOverloadWithInfo f) false
    (← gs.mapM fun g => realizeGlobalConstNoOverloadWithInfo g)

/-- Apply the frame numbers printed by `adder cascade-plan` to the
    original scalar export. Resolve all numbers before expanding any
    call, since expansion can change subsequent body numbers. -/
elab "reify_plan% " f:ident ids:num* : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let (_,_,frames) ← readWithFrames name
  let names ← ids.mapM fun id => do
    let some (n,_) := frames.find? (fun entry => some entry.2 == id.isNatLit?)
      | throwErrorAt id "no scalar frame with this number in the original export"
    pure n
  readFunction name false names

register_option adder.kernelSeconds : Nat := {
  defValue := 120
  descr := "how long Lean's kernel may take over one equation of `kernel_rfl` before it is given up"
}

/-- Bound the time for checking a single source equation, including user
    definitions whose reduction cost is unknown to the reader. -/
def addWithin (decl : Declaration) : CoreM (Option Exception) := do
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
        unless ← late.isSet do return some e
        throwError "Lean's kernel did not finish an equation in {seconds} s {""
          }(`set_option adder.kernelSeconds`). Try splitting the function into smaller `plain_fn` helpers."
    return none
  finally
    IO.cancel watch

theorem hashSuffix (cd : Call) (x n y : Nat) :
    keccakBytes cd (wordBytes x ++ lowBytes n y) =
      keccakOf cd [(x, 0, 32), (y, 32 - n, min 32 n)] := by
  unfold keccakBytes
  rw [bytes_mod]
  · have len (w : Nat) : (wordBytes w).length = 32 := by simp [wordBytes]
    have h : ((wordBytes y).drop (32 - n)).length ≤ min 32 n := by
      rw [List.length_drop, len]; omega
    simp [keccakOf, Call.hashParts, cutBytes, lowBytes, W,
      List.take_of_length_le h, List.take_of_length_le (Nat.le_of_eq (len x))]
  · intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact wordBytes_mod x b h
    · exact wordBytes_mod y b (List.mem_of_mem_drop h)

theorem arrayIf {α β : Type} (p : Prop) [Decidable p] (a b : Array β) (k : Array β → α) :
    k (if p then a else b) = (if p then k a else k b) := by
  split <;> rfl

theorem idBind {α β : Type} (x : Id α) (k : α → Id β) : x >>= k = k x := rfl

theorem pureStepIf {σ : Type} (p : Prop) [Decidable p] (a b : ForInStep σ) :
    (pure (if p then a else b) : May _) = (if p then pure a else pure b) := by
  split <;> rfl

theorem testNot (p : Prop) [Decidable p] {α : Type} (a b : α) :
    (if (!decide p) = true then a else b) = (if ¬p then a else b) := by
  by_cases h : p <;> simp [h]

theorem runId {α : Type} (x : Id α) : Id.run x = x := rfl
theorem pureId {α : Type} (x : α) : (pure x : Id α) = x := rfl

theorem matchCall {α : Type} (x : Option Nat) (f : Option Nat → α) :
    f x = if Kernel.projectCall true x = 0 then f none else f (some (Kernel.projectCall false x)) := by
  cases x <;> rfl

theorem preWordAt_eq (cd : Call) (p : Precompile) (input : List Nat) (lane : Nat)
    (h : 1 ≤ lane ∧ lane ≤ 8) :
    Precompiles.preWordAt cd p input lane = Kernel.preAt cd p input lane := by
  rw [Precompiles.preWordAt, ite_eq_left h]
  cases lane with
  | zero => omega
  | succ k => rfl

theorem matchLane {α : Type} (cd : Call) (p : Precompile) (input : List Nat) (lane : Nat)
    (f : Option Nat → α) :
    f (Kernel.preAt cd p input lane) = if Kernel.projectCall true (precompileWord cd p input) = 0
      then f none else f (some (Kernel.projectCall false (Kernel.preAt cd p input lane))) := by
  have eq : Kernel.projectCall true (Kernel.preAt cd p input lane) = Kernel.projectCall true (precompileWord cd p input) := by
    cases lane <;> simp only [Kernel.preAt, precompileWord] <;> cases precompileBytes cd p input <;> rfl
  rw [← eq]
  exact matchCall _ _

theorem inlineStep {α : Sort _} (a b : α) (h : a = b) : a = b := h

theorem negWord (m a : Nat) (h : 0 < m ∧ m < 2 ^ 256) :
    Mod.neg m a = wmod (wsub m (wmod a m)) m := by
  simp only [Mod.neg, wmod, ite_eq_right (Nat.ne_of_gt h.1), wsub]
  rw [Nat.add_sub_assoc (Nat.le_of_lt (Nat.mod_lt a h.1)), Nat.add_mod_left,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le m _) h.2)]

/-- A helper's bind is outside its choice or its loop. The body runs the
    continuation inside. Prove that reassociation on the source side only,
    leaving the body's (potentially large) unfolding to the kernel. -/
theorem frameBind {α β γ : Type} (x : May α) (f : α → May β) (g : β → May γ) :
    Except.bind (Except.bind x f) g = Except.bind x (fun a => Except.bind (f a) g) := by
  cases x <;> rfl

theorem frameChoice {α β : Type} (p : Prop) [Decidable p] (a b : May α) (k : α → May β) :
    Except.bind (if p then a else b) k = if p then Except.bind a k else Except.bind b k := by
  split <;> rfl

-- A legacy caller can bind a direct decoder result. Simplify those
-- constructors just as pure_bind and raiseBind do for pure and throw.
private theorem bindOk {α β : Type} (x : α) (k : α → May β) :
    ((Except.ok x : May α) >>= k) = k x := rfl

private theorem bindError {α β : Type} (e : List Nat) (k : α → May β) :
    ((Except.error e : May α) >>= k) = .error e := rfl

private theorem resumePure {α β : Type} (x : α) (k : α → May β) :
    Except.bind (pure x : May α) k = k x := rfl

private theorem resumeContext {β : Type} (x : Call) (k : Call → May β) :
    Except.bind (pure x : May Call) k = k x := rfl

def inlineLink (rhs primary : Expr) (caller : Name := .anonymous) : MetaM Expr := do
  let env ← getEnv
  let mut rules : SimpTheorems := {}
  unless adder.coreOnly.get (← getOptions) do
    rules ← rules.addConst ``bindOk
    rules ← rules.addConst ``bindError
  for lemma in [``hashSuffix, ``bind_assoc, ``pure_bind, ``idBind, ``bindIf, ``pureStepIf, ``Nat.beq_eq, ``Nat.beq_eq_true_eq, ``chooseEq,
      ``chooseNe, ``chooseLt, ``chooseLe, ``raiseBind, ``testNot, ``decide_eq_true_eq, ``Bool.not_eq_true, ``decide_eq_false_iff_not] do
    rules ← rules.addConst lemma
  if adder.coreOnly.get (← getOptions) || rhs.getUsedConstants.any (fun c => c.getPrefix == `Adder.Core || (env.find? c).any fun info =>
      info.value?.any fun v => v.getUsedConstants.any (·.getPrefix == `Adder.Core)) then
    -- Preserve sharing in the entry's large ABI continuation. Individual
    -- Core frame proofs need to expose pure results to align loop turns.
    let entry := caller.isAnonymous || !adder.coreOnly.get (← getOptions)
    let resume := if adder.closedFrames.get (← getOptions) && entry then ``resumeContext else ``resumePure
    for lemma in coreRules ++ [resume, ``flagOff, ``frameBind, ``frameChoice] do
      rules ← rules.addConst lemma
  let mut inline : NameSet := {}
  let mut todo := rhs.getUsedConstants
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some i := env.getModuleIdxFor? c then
      -- Prelude decoders are ordinary May helpers. Distribute their binds
      -- just like user-defined helpers while keeping Plain operations opaque.
      let mod := env.header.moduleNames[i.toNat]!
      if ![`Adder.Surface.PreludeSpec, `Adder.Prelude, `Adder.Precompiles].contains mod &&
          [`Init, `Std, `Lean, `Adder].contains mod.getRoot then continue
    let some (.defnInfo info) := env.find? c | continue
    if hasSmartUnfoldingDecl env c then continue
    -- The frame table keeps these calls. Their result encodings need
    -- the concrete source constructors in the proof of the caller.
    if info.type.isAppOf ``Array && env.contains (c.appendAfter "_lt") then continue
    let structured := info.type.getUsedConstants.any fun n => n == ``Array || n == ``Option
    -- A fallible record frame also needs its constructor exposed before
    -- the caller can match a loop over the unpacked slots.
    let record := adder.coreOnly.get (← getOptions) && givesMay info.type &&
      info.type.getUsedConstants.any (recordType env)
    if !record && adder.scalarFrames.get (← getOptions) && plainFn.hasTag env c &&
        !(structured && info.value.getUsedConstants.any (·.getPrefix == `Adder.Core)) &&
        !inlineHelper env c && !expandAt (← getOptions) c (some 0) caller then
      -- An array choice moves its continuation into each arm. Distribute
      -- it before unfolding the call can substitute the array at each use.
      unless givesMay info.type && !raises env info.value && (info.value.find? fun e => e.isLet && e.letType!.isAppOf ``Array &&
          e.letValue!.consumeMData.isAppOfArity ``_root_.ite 5).isSome do continue
    inline := inline.insert c
    todo := todo ++ info.value.getUsedConstants
  let ctx ← Simp.mkContext (config := {implicitDefEqProofs := false, maxSteps := 500000}) (simpTheorems := #[rules])
  let methods := Simp.mkDefaultMethodsCore #[]
  let post : Simp.Simproc := fun e => do
    let apply (pr : Expr) : Simp.SimpM Simp.Step := do
      let some (_, _, b) := (← inferType pr).eq? | return .continue
      return .visit { expr := b, proof? := some pr }
    if e.isAppOfArity ``Mod.neg 2 || e.isAppOfArity ``fneg 1 then
      let m := if e.isAppOf ``fneg then Lean.mkConst ``P else e.getArg! 0
      if !m.hasFVar && known m && !(← sameTerm m primary) then
        let neg := mkApp2 (mkConst ``negWord) m e.appArg!
        let ty ← inferType neg
        return ← apply (mkApp neg (← mkDecideProof ty.bindingDomain!))
    if e.isAppOfArity ``Id.run 2 then return ← apply (mkApp2 (mkConst ``runId) (e.getArg! 0) e.appArg!)
    if e.isAppOfArity ``Pure.pure 4 && (e.getArg! 0).isConstOf ``Id then
      return ← apply (mkApp2 (mkConst ``pureId) (e.getArg! 2) e.appArg!)
    if e.isAppOfArity ``Bind.bind 6 then
      let x := e.getArg! 4
      if x.isAppOfArity ``_root_.ite 5 then
        return ← apply (mkAppN (mkConst ``bindIf) #[e.getArg! 2, e.getArg! 3, e.getArg! 0, e.getArg! 1,
          x.getArg! 1, x.getArg! 2, x.getArg! 3, x.appArg!, e.appArg!])
    if e.isAppOfArity ``_root_.ite 5 then
      let p := e.getArg! 1
      let chooseArm (yes : Bool) : Simp.SimpM Simp.Step := do
        let d := e.getArg! 2
        let h := mkApp3 (mkConst (if yes then ``of_decide_eq_true else ``of_decide_eq_false)) p d (← mkEqRefl (toExpr yes))
        return ← apply (mkAppN (mkConst (if yes then ``ite_eq_left else ``ite_eq_right) [← getLevel (e.getArg! 0)])
          #[p,d,h,e.getArg! 0,e.getArg! 3,e.appArg!])
      if p.isAppOfArity ``Eq 3 && (p.getArg! 0).isConstOf ``Bool &&
          p.appArg!.isConstOf ``Bool.true then
        if (p.getArg! 1).isConstOf ``Bool.true then return ← chooseArm true
        if (p.getArg! 1).isConstOf ``Bool.false then return ← chooseArm false
      if p.isAppOfArity ``Eq 3 && (p.getArg! 0).isConstOf ``Nat then
        if let some x := (p.getArg! 1).nat? then
          if let some y := p.appArg!.nat? then
            return ← chooseArm (x == y)
      if p.isAppOfArity ``Eq 3 && p.appArg!.isConstOf ``Bool.true && (p.getArg! 1).isAppOf ``Bool.not then
        let d := (p.getArg! 1).appArg!
        if d.isAppOfArity ``Decidable.decide 2 then
          return ← apply (mkApp5 (mkConst ``testNot) (d.getArg! 0) d.appArg! (e.getArg! 0) (e.getArg! 3) e.appArg!)
    methods.post e
  let pre : Simp.Simproc := fun e => do
    let byDef (b : Expr) : Simp.SimpM Simp.Step := do
      let ty ← inferType e
      let pf := mkApp4 (mkConst ``inlineStep [← getLevel ty]) ty e b (← mkEqRefl b)
      return .visit {expr := b, proof? := some pf}
    if e.isAppOfArity ``Core.tableGet 5 then
      let a := e.getArg! 2
      if let some (b,h) ← tableCertificate? a then
        let pr := mkApp5 (mkConst ``Ap.coreTableBound) a b h (e.getArg! 3) e.appArg!
        return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
    if let some pr := wordChoice? e then
      let some (_,_,rhs) := (← inferType pr).eq? | return .continue
      return .visit {expr := rhs, proof? := some pr}
    if let .letE n ty val body _ := e then
      let val := val.consumeMData
      if val.isAppOfArity ``_root_.ite 5 && isArr (← headForm ty) then
        let k := mkLambda n .default ty body
        let pr := mkApp7 (mkConst ``arrayIf) (← inferType e) (← headForm ty).appArg! (val.getArg! 1) (val.getArg! 2)
          (val.getArg! 3) val.appArg! k
        -- Keep a let in each arm. Beta reduction of k would copy an
        -- entire nested choice into every use of the selected array.
        let arm (a : Expr) := Expr.letE n ty a body true
        let rhs := mkAppN val.getAppFn #[← inferType e, val.getArg! 1, val.getArg! 2,
          arm (val.getArg! 3), arm val.appArg!]
        return .visit {expr := rhs, proof? := some pr}
    if e.isLet then return ← byDef (e.letBody!.instantiate1 e.letValue!)
    if e.isHeadBetaTarget then return ← byDef e.headBeta
    if let some n := e.getAppFn.constName? then
      if let some info ← getMatcherInfo? n then
        let i := info.numParams + 1
        if info.numDiscrs == 1 && e.getAppNumArgs ≥ i + 1 + info.altInfos.size then
          let arg := e.getArg! i
          if arg.getAppFn.constName?.any isPrecompileCall then
            let f ← withLocalDeclD `result (← inferType arg) fun x =>
              mkLambdaFVars #[x] (mkAppN e.getAppFn (e.getAppArgs.set! i x))
            let pr ← if arg.isAppOf ``Precompiles.preWordAt then do
                let eq ← mkAppM ``preWordAt_eq arg.getAppArgs
                let valid ← mkDecideProof (← inferType eq).bindingDomain!
                mkEqTrans (← mkCongrArg f (mkApp eq valid)) (← mkAppM ``matchLane (arg.getAppArgs.push f))
              else if arg.isAppOf ``Kernel.preAt then mkAppM ``matchLane (arg.getAppArgs.push f)
              else mkAppM ``matchCall #[arg,f]
            let some (_,_,b) := (← inferType pr).eq? | return .continue
            return .visit {expr := b, proof? := some pr}
      if inline.contains n then
        if let some b ← withTransparency .all (unfoldDefinition? e) then
          return ← byDef b
    methods.pre e
  let (r, _) ← Simp.main rhs ctx {} { methods with pre, post }
  mkEqSymm (← r.getProof)

theorem encStepIf {σ τ : Type} (enc : σ → τ) (p : Prop) [Decidable p] (a b : ForInStep σ) :
    encStep enc (if p then a else b : Id (ForInStep σ)) = if p then encStep enc a else encStep enc b := by
  split <;> rfl

theorem bindEncoded {σ τ β : Type} (enc : σ → τ) (r : May τ) (x : σ) (k : τ → May β)
    (l : σ → May β) (eq : r = .ok (enc x)) (rest : ∀ y, k (enc y) = l y) :
    Except.bind r k = l x := by
  rw [eq]
  exact rest x

theorem encTurnIf {σ τ : Type} (enc : σ → τ) (p : Prop) [Decidable p] (a b : May (ForInStep σ)) :
    encTurn enc (if p then a else b) = if p then encTurn enc a else encTurn enc b := by
  split <;> rfl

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

def encoder (t : Expr) : MetaM Expr := withLocalDeclD `s t fun s => do
  mkLambdaFVars #[s] (mixed (← kindsOf t) (← encodeFields s))

theorem encTurnBind {α σ τ : Type} (enc : σ → τ) (r : May α) (k : α → May (ForInStep σ)) :
    encTurn enc (r >>= k) = r >>= fun x => encTurn enc (k x) := by
  cases r <;> rfl

theorem encTurnResume {α σ τ : Type} (enc : σ → τ) (r : May α) (k : α → May (ForInStep σ)) :
    encTurn enc (Except.bind r k) = Except.bind r (fun x => encTurn enc (k x)) := by
  cases r <;> rfl

theorem skipped {σ α : Type} (f : Nat → σ → May (ForInStep σ)) (k : σ → May α)
    (n : Nat) (s : σ) (h : n = 0) : Except.bind (loopExc f n s) k = k s := by rw [h]; rfl

theorem loopParams {σ α : Type} (f : Nat → σ → May (ForInStep σ)) (k : σ → May α)
    (n m : Nat) (s t : σ) (h : n = m) (e : s = t) :
    Except.bind (loopExc f n s) k = Except.bind (loopExc f m t) k := by rw [h,e]

private def containsLoop (e : Expr) : Bool :=
  (e.find? fun x => (x.isAppOfArity ``loopId 4 || x.isAppOfArity ``loopExc 5) && (x.hasFVar || x.hasLooseBVars)).isSome

/-- Inlining moves loops into projections and closures, so traversal
    order need not be the reader's binding order. Match a ready source
    loop against its frame, then abstract its result in the continuation. -/
private def sourceLoop (run src : Expr) : MetaM (Option Expr) := do
  let choices ← IO.mkRef #[]
  src.forEach fun e => do
    if e.isAppOfArity ``loopId 4 && !e.hasLooseBVars &&
        !containsLoop e.appArg! && !containsLoop (e.getArg! 2) then
      if ← kernelSame (run.getArg! 1) (← inferType (← encoder (e.getArg! 0))).bindingBody! then
        choices.modify (·.push e)
  let xs ← choices.get
  if xs.size < 2 then return xs[0]?
  let mut first := none
  for x in xs do
    unless ← kernelSame (run.getArg! 3) (x.getArg! 2) do continue
    let enc ← encoder (x.getArg! 0)
    unless ← kernelSame run.appArg! (mkApp enc x.appArg!) do continue
    if first.isNone then first := some x
    if !containsLoop (x.getArg! 1) then
      let ok ← withLocalDeclD `t (mkConst ``Nat) fun t =>
        withLocalDeclD `s (x.getArg! 0) fun s => do
          let rhs ← mkAppM ``encStep #[enc, mkApp2 (x.getArg! 1) t s]
          kernelSame (mkApp2 (run.getArg! 2) t (mkApp enc s)) rhs
      if ok then return some x
  return first <|> xs[0]?

theorem sameChoice {α : Type} (p q : Prop) [Decidable p] [Decidable q]
    (a b c d : α) (hp : p = q) (ha : a = c) (hb : b = d) :
    (if p then a else b) = (if q then c else d) := by
  subst q c d
  split <;> simp_all

theorem constBind {α β : Type} (x : May α) (v : α) (k : α → May β) (h : x = .ok v) :
    (x >>= k) = k v := by rw [h]; rfl

/-- Check an intermediate equation independently, generalizing the current
    telescope. The parent proof uses only its statement. -/
private def cutLink (ty pf : Expr) : MetaM Expr := do
  -- Inside frame_refl the local context includes the declaration
  -- being proved. Capturing it would make the proof look recursive.
  let ctx ← getLCtx
  let xs := ctx.getFVars.filter fun v => !(ctx.get! v.fvarId!).isAuxDecl
  let name ← mkAuxDeclName `turn
  if let some e ← liftM (addWithin (.thmDecl {name,levelParams := [],type := ← mkForallFVars xs ty,value := ← mkLambdaFVars xs pf})) then throw e
  return mkAppN (mkConst name) xs

theorem bindPure {α : Type} (x : May α) : Except.bind x Except.ok = x := by cases x <;> rfl

private def resolveFrame (run : Expr) : MetaM Expr := do
  -- Resolve the function table before supplying the word and array
  -- arguments. Reducing a fully applied table can evaluate a fixed loop.
  let mut call := run
  while call.isApp && call.getAppNumArgs >= 4 do
    let f := call.appFn!.appFn!.appFn!.appFn!
    let .ok fn := ← kernelHead f | break
    unless fn.isLambda do break
    let branch := fn.beta (call.getAppArgs.extract (call.getAppNumArgs - 4) call.getAppNumArgs)
    -- Closed source tables use propositional equality on the frame
    -- index, followed by a dependent cast on the result shape.
    if branch.isAppOfArity ``_root_.ite 5 then
      let p := branch.getArg! 1
      if p.hasFVar then break
      let .ok d := ← kernelHead (mkApp2 (mkConst ``decide) p (branch.getArg! 2)) | break
      if d.isConstOf ``Bool.true then
        call := branch.getArg! 3
        break
      unless d.isConstOf ``Bool.false do break
      call := branch.appArg!
      continue
    unless branch.isAppOfArity ``cond 4 do break
    let .ok d := ← kernelHead (branch.getArg! 1) | break
    if d.isConstOf ``Bool.true then
      call := branch.getArg! 2
      break
    unless d.isConstOf ``Bool.false do break
    call := branch.appArg!
  return call

private def selectSide (b : Expr) (yes : Bool) (h : Expr) : MetaM Expr := do
  let a := b.getAppArgs
  return mkAppN (mkConst (if yes then ``ite_eq_left else ``ite_eq_right) [1])
    #[a[1]!,a[2]!,h,a[0]!,a[3]!,a[4]!]

-- A loop-state case split can decide a tag even when its expression
-- mentions local variables. Reduce the Boolean projection of Decidable:
-- isTrue and isFalse are abbreviations, not constructor heads in Lean 4.36.
private def decidedSide? (b : Expr) : MetaM (Option (Expr × Expr)) := do
  let p := b.getArg! 1
  -- A dynamic guard can contain a large arithmetic DAG. Keep it symbolic.
  if p.hasFVar && !p.getUsedConstants.contains ``Option.isSome &&
      !p.getUsedConstants.contains ``Option.some then return none
  let d := b.getArg! 2
  let .ok v := ← kernelHead (mkApp2 (mkConst ``decide) p d)
    | return none
  let yes := v.isConstOf ``Bool.true
  unless yes || v.isConstOf ``Bool.false do return none
  let h := mkApp3 (mkConst (if yes then ``of_decide_eq_true else ``of_decide_eq_false)) p d (← mkEqRefl v)
  return some (← selectSide b yes h, if yes then b.getArg! 3 else b.appArg!)

theorem sameBind (σ α : Type) (a b : May σ) (k l : σ → May α)
    (ha : a = b) (hk : ∀ s, k s = l s) :
    Except.bind a k = Except.bind b l := by rw [ha, funext hk]

private def sameBindProof (l r h : Expr) (go : Expr → Expr → Expr → MetaM Expr) : MetaM Expr := do
  let hk ← withLocalDeclD `s (l.getArg! 1) fun s => do
    let e ← go s (l.appArg!.beta #[s]) (r.appArg!.beta #[s])
    mkLambdaFVars #[s] e
  return mkAppN (mkConst ``sameBind) #[l.getArg! 1,l.getArg! 2,l.appFn!.appArg!,r.appFn!.appArg!,
    l.appArg!,r.appArg!,h,hk]

-- The source simplifier distributes a bind over a throwing helper's
-- tests. Mirror that distribution on the interpreter side, preserving
-- the callee's result encoding in the success continuation.
private partial def linkTests (lhs src : Expr) : MetaM Expr := do
  let choice := src.isAppOfArity ``_root_.ite 5
  unless choice || src.getAppFn.isFVar || src.isAppOf ``Except.bind do return ← mkEqRefl src
  -- Use the interpreter equations before exposing a choice. Conversion
  -- across a join can otherwise unfold both copies of its continuation.
  let a := lhs.headBeta
  if a.isAppOfArity ``Ap.run 9 then
    let args := a.getAppArgs
    let op ← headForm args[3]!
    if op.isAppOf ``Ap.req then
      let name := if (op.getArg! 0).isConstOf ``Bool.true then ``Ap.run.eq_4 else ``Ap.run.eq_5
      let h := mkAppN (mkConst name) (args[:3].toArray ++ args[4:].toArray ++ op.getAppArgs[1:].toArray)
      return ← mkEqTrans h (← linkTests (← inferType h).appArg! src)
    let eqn := match op.getAppFn.constName? with
      | some ``Ap.ret => some ``Ap.run.eq_1
      | some ``Ap.call => some ``Ap.run.eq_8
      | some ``Ap.word => some ``Ap.run.eq_2
      | some ``Ap.arr => some ``Ap.run.eq_3
      | some ``Ap.join => some ``Ap.run.eq_6
      | _ => none
    if let some name := eqn then
      let h := mkAppN (mkConst name) (args[:3].toArray ++ args[4:].toArray ++ op.getAppArgs)
      return ← mkEqTrans h (← linkTests (← inferType h).appArg! src)
  let view (x : Expr) := withCanUnfoldPred (fun _ c => pure (![ ``Except.bind, ``_root_.ite, ``loopExc ].contains c.name)) (headForm x)
  let b ← view lhs
  if b.isAppOf ``Except.bind then
    -- Expose a retained callee's join under its bind by congruence.
    -- Conversion here can repeatedly reduce the callee's continuation.
    let run := b.getArg! 3
    if run.isAppOfArity ``Ap.run 9 then
      let args := run.getAppArgs
      let op ← headForm args[3]!
      if op.isAppOf ``Ap.join then
        let step := mkAppN (mkConst ``Ap.run.eq_6) (args[:3].toArray ++ args[4:].toArray ++ op.getAppArgs)
        let h ← mkCongrFun (← mkCongrArg b.appFn!.appFn! step) b.appArg!
        return ← mkEqTrans h (← linkTests (← inferType h).appArg! src)
    let t ← view (← resolveFrame b.appFn!.appArg!)
    -- A closed table can return a pure value before the retained call.
    -- Only test the identity continuation once that prefix is consumed.
    if t.isAppOf ``Except.ok then
      let h := mkAppN (mkConst ``constBind) #[b.getArg! 1,b.getArg! 2,run,t.appArg!,b.appArg!,← mkEqRefl t]
      return ← mkEqTrans h (← linkTests (b.appArg!.beta #[t.appArg!]) src)
    if !choice && !src.isAppOf ``Except.bind then
      -- Inspect the return on a fresh value, without comparing the entire
      -- bind against a source term that may contain the whole frame table.
      let identity ← withLocalDeclD `s (b.getArg! 1) fun s => do
        let body ← view (b.appArg!.beta #[s])
        unless body.isAppOfArity ``Except.ok 3 do return false
        return ← kernelSame body.appArg! s
      if identity then return mkApp2 (mkConst ``bindPure) (b.getArg! 1) (b.getArg! 3)
      return ← mkEqRefl src
    -- An intermediate stage can itself start by calling a fallible
    -- frame. Expose its first test before distributing the outer bind.
    if t.isAppOfArity ``Except.bind 5 then
      let h := mkAppN (mkConst ``frameBind) #[t.getArg! 1,t.getArg! 2,b.getArg! 2,
        t.getArg! 3,t.appArg!,b.appArg!]
      return ← mkEqTrans h (← linkTests (← inferType h).appArg! src)
    if t.isAppOfArity ``_root_.ite 5 then
      let h := mkAppN (mkConst ``frameChoice) #[b.getArg! 1,b.getArg! 2,t.getArg! 1,t.getArg! 2,
        t.getArg! 3,t.appArg!,b.appArg!]
      return ← mkEqTrans h (← linkTests (← inferType h).appArg! src)
    -- Match the retained call once, then link its success continuation.
    if src.isAppOfArity ``Except.bind 5 then
      return ← sameBindProof b src (← mkEqRefl t) (fun _ => linkTests)
  if choice && b.isAppOfArity ``_root_.ite 5 then
    if let some (sel, next) ← decidedSide? b then
      return ← mkEqTrans sel (← linkTests next src)
    unless ← kernelSame (b.getArg! 1) (src.getArg! 1) do
      return ← mkEqRefl src
    let yes ← linkTests (b.getArg! 3) (src.getArg! 3)
    let no ← linkTests b.appArg! src.appArg!
    let choice := mkAppN (mkConst ``sameChoice) #[b.getArg! 0,b.getArg! 1,src.getArg! 1,
      b.getArg! 2,src.getArg! 2,b.getArg! 3,b.appArg!,src.getArg! 3,src.appArg!,
      ← mkEqRefl (src.getArg! 1),yes,no]
    return ← cutLink (← mkEq lhs src) choice
  mkEqRefl src

theorem encYield {σ τ : Type} (enc : σ → τ) (s : σ) :
    encTurn enc (pure (.yield s)) = .ok (.yield (enc s)) := rfl

theorem encDone {σ τ : Type} (enc : σ → τ) (s : σ) :
    encTurn enc (pure (.done s)) = .ok (.done (enc s)) := rfl

private def limbRules : MetaM SimpTheorems := do
  let mut rules : SimpTheorems := {}
  for lemma in [``limbSet, ``limbReplicate, ``limbIf, ``limbLiteral, ``encYield, ``encDone] do
    rules ← rules.addConst lemma
  return rules

mutual

/-- Check a single turn, by cases on the Boolean fields of the source
    state. Push the encoding through the source's choices only. -/
partial def linkTurn (goal : MVarId) (fields : List Expr) (cont : Bool := false) : MetaM Unit := goal.withContext do
  if let x :: xs := fields then
    let t ← headForm (← inferType x)
    if t.isAppOf ``Prod || t.isConstOf ``Bool || t.isAppOf ``Option || (← recordFields? t).isSome then
      for sub in ← goal.cases x.fvarId! do
        linkTurn sub.mvarId (sub.fields.toList ++ xs.map sub.subst.apply) cont
    else linkTurn goal xs cont
  else
    let some (_, lhs, rhs) := (← goal.getType).eq? | throwError "expected a turn equation"
    if cont && (rhs.headBeta.isAppOf ``_root_.ite || rhs.headBeta.isAppOf ``Except.bind || (rhs.headBeta.isAppOfArity ``Bind.bind 6 && (rhs.headBeta.getArg! 4).isAppOf ``loopExc)) then
      -- Splitting the loop state can resolve an option match. Distribute
      -- its newly exposed tests before matching the continuation.
      let target := rhs.headBeta
      if target.isAppOfArity ``Except.bind 5 && adder.coreOnly.get (← getOptions) then
        if let some n := (target.getArg! 3).getAppFn.constName? then
          if (← getMatcherInfo? n).isSome then
            let mut rules : SimpTheorems := {}
            for lemma in [``frameChoice, ``frameBind, ``Ap.resumeOk, ``Ap.resumeFail, ``resumePure] do
              rules ← rules.addConst lemma
            let (r, _) ← Meta.simp target (← Simp.mkContext (simpTheorems := #[rules]))
            let pr ← mkEqTrans (← linkPure lhs r.expr) (← mkEqSymm (← r.getProof))
            goal.assign (← cutLink (← goal.getType) pr)
            return
      let pr ← linkPure lhs target
      goal.assign (← cutLink (← goal.getType) pr)
      return
    let post : Simp.Simproc := fun e => do
      if e.isAppOfArity ``encTurn 4 && (e.appArg!.isAppOfArity ``Pure.pure 4 || e.appArg!.isAppOfArity ``Except.ok 3) then
        let x := e.appArg!.appArg!
        if x.isAppOf ``ForInStep.yield || x.isAppOf ``ForInStep.done then
          let lemma := if x.isAppOf ``ForInStep.yield then ``encYield else ``encDone
          let pr := mkAppN (mkConst lemma) #[e.getArg! 0,e.getArg! 1,e.getArg! 2,x.appArg!]
          return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
      if e.isAppOfArity ``encTurn 4 && e.appArg!.isAppOfArity ``Except.bind 5 then
        let x := e.appArg!
        let pr := mkAppN (mkConst ``encTurnResume) #[x.getArg! 1,e.getArg! 0,e.getArg! 1,e.getArg! 2,x.getArg! 3,x.appArg!]
        return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
      if e.isAppOfArity ``encTurn 4 && e.appArg!.isAppOfArity ``Bind.bind 6 then
        let x := e.appArg!
        let pr := mkAppN (mkConst ``encTurnBind) #[x.getArg! 2,e.getArg! 0,e.getArg! 1,e.getArg! 2,x.getArg! 4,x.appArg!]
        return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
      if (e.isAppOfArity ``encStep 4 || e.isAppOfArity ``encTurn 4) && e.appArg!.isAppOfArity ``_root_.ite 5 then
        let x := e.appArg!
        let lemma := if e.isAppOf ``encStep then ``encStepIf else ``encTurnIf
        let pr := mkAppN (mkConst lemma) #[e.getArg! 0, e.getArg! 1, e.getArg! 2,
          x.getArg! 1, x.getArg! 2, x.getArg! 3, x.appArg!]
        return .visit {expr := (← inferType pr).appArg!, proof? := some pr}
      return .done {expr := e}
    let rules ← limbRules
    let ctx ← Simp.mkContext (config := {implicitDefEqProofs := false, maxSteps := 500000}) (simpTheorems := #[rules])
    let methods := Simp.mkDefaultMethodsCore #[]
    let rhs ← if rhs.isAppOf ``encTurn || rhs.isAppOf ``encStep then do
      -- A kept frame can leave lets around the turn’s final conditional.
      let step ← withCanUnfoldPred (fun _ c => pure (![ ``Bind.bind, ``Except.bind, ``_root_.ite, ``Pure.pure,
        ``Except.ok, ``loopExc, ``ForInStep.yield, ``ForInStep.done ].contains c.name)) (headForm rhs.appArg!)
      pure (mkApp rhs.appFn! step.consumeMData)
    else pure rhs
    let (r, _) ← Simp.main rhs ctx {} { methods with post := fun e => do
      let step ← post e
      if let .visit _ := step then return step
      methods.post e }
    let pr ← mkEqTrans (← linkPure lhs r.expr) (← mkEqSymm (← r.getProof))
    goal.assign (← if cont then cutLink (← goal.getType) pr else pure pr)

/-- Match the pure loop in the source to the exceptional loop in the
    interpreter. The kernel checks the initial state and continuation as
    well as the turn equation. -/
partial def linkPure (lhs src : Expr) : MetaM Expr := do
  let view (x : Expr) := withCanUnfoldPred (fun _ c => pure (c.name != ``Except.bind && c.name != ``_root_.ite &&
    c.name != ``loopExc)) (headForm x)
  -- A final loop has no explicit continuation. Give it the identity
  -- continuation so the same loopExc_link proof covers both positions.
  if src.isAppOfArity ``loopExc 5 then
    let h := mkApp2 (mkConst ``bindPure) (src.getArg! 1) src
    return ← mkEqTrans (← linkPure lhs (← inferType h).appFn!.appArg!) h
  if src.isAppOfArity ``Except.bind 5 then
    let x := src.getArg! 3
    if x.isAppOf ``Pure.pure || x.isAppOf ``Except.ok then
      return ← linkPure lhs (src.appArg!.beta #[x.appArg!])
  if !containsLoop src && !src.getUsedConstants.contains ``Bind.bind &&
      !src.getUsedConstants.contains ``loopId then return ← linkTests lhs src
  unless src.isAppOf ``Bind.bind || src.isAppOf ``Except.bind || src.isAppOf ``_root_.ite || src.isAppOf ``encStep || src.isAppOf ``encTurn do
    let v ← withCanUnfoldPred (fun _ c => pure (![ ``Bind.bind, ``_root_.ite, ``loopExc, ``loopId, ``Pure.pure, ``Except.ok ].contains c.name)) (headForm src)
    if v != src then return ← linkPure lhs v
  if src.isAppOfArity ``Bind.bind 6 && !(src.getArg! 4).isAppOf ``loopExc then
    let x := src.getArg! 4
    let v ← withCanUnfoldPred (fun _ c => pure (![ ``Bind.bind, ``_root_.ite, ``loopExc, ``loopId, ``Pure.pure, ``Except.ok ].contains c.name)) (headForm x)
    if v.isAppOfArity ``_root_.ite 5 then
      let h := mkAppN (mkConst ``bindIf) #[src.getArg! 2,src.getArg! 3,src.getArg! 0,src.getArg! 1,
        v.getArg! 1,v.getArg! 2,v.getArg! 3,v.appArg!,src.appArg!]
      return ← mkEqTrans (← linkPure lhs (← inferType h).appArg!) (← mkEqSymm h)
    if v != x then return ← linkPure lhs (mkApp2 src.appFn!.appFn! v src.appArg!)
    if v.isAppOfArity ``Bind.bind 6 then
      let h := mkAppN (mkConst ``frameBind) #[v.getArg! 2,v.getArg! 3,src.getArg! 3,
        v.getArg! 4,v.appArg!,src.appArg!]
      let a ← withLocalDeclD `a (v.getArg! 2) fun a => do
        let k := mkApp2 src.appFn!.appFn! (mkApp v.appArg! a).headBeta src.appArg!
        mkLambdaFVars #[a] k
      let next := mkAppN src.getAppFn #[src.getArg! 0,src.getArg! 1,v.getArg! 2,src.getArg! 3,v.getArg! 4,a]
      return ← mkEqTrans (← linkPure lhs next) (← mkEqSymm h)
  if src.isAppOfArity ``Bind.bind 6 && (src.getArg! 4).isAppOf ``loopExc && !(src.getArg! 4).hasFVar &&
      !lhs.getUsedConstants.contains ``Ap.loop then
    let a ← headForm (src.getArg! 4)
    if a.isAppOf ``Except.ok then
      let eq := mkAppN (mkConst ``constBind) #[src.getArg! 2,src.getArg! 3,src.getArg! 4,a.appArg!,src.appArg!,← mkEqRefl a]
      return ← mkEqTrans (← linkPure lhs (mkApp src.appArg! a.appArg!).headBeta) (← mkEqSymm eq)
  if src.isAppOfArity ``Bind.bind 6 && ((src.getArg! 4).isAppOf ``Pure.pure || (src.getArg! 4).isAppOf ``Except.ok) then
    let a := (src.getArg! 4).appArg!
    let pr ← linkPure lhs (mkApp src.appArg! a).headBeta
    if adder.scalarFrames.get (← getOptions) then
      let eq := mkAppN (mkConst ``constBind) #[src.getArg! 2,src.getArg! 3,src.getArg! 4,a,src.appArg!,← mkEqRefl (src.getArg! 4)]
      return ← mkEqTrans pr (← mkEqSymm eq)
    return pr
  if src.isAppOfArity ``_root_.ite 5 && !(src.getArg! 1).hasFVar then
    if let some (sel, next) ← decidedSide? src then
      return ← mkEqTrans (← linkPure lhs next) (← mkEqSymm sel)
  -- Across a bind, unfold the generated continuation by its equations.
  -- Asking the kernel to compare a nested join directly with its WHNF
  -- can force evaluation of the arithmetic in the preceding turn.
  let a := lhs.headBeta
  let a ← if a.isAppOfArity ``Ap.run 9 then pure (mkAppN a.getAppFn (a.getAppArgs.set! 3 (← headForm (a.getArg! 3)))) else pure a
  if a.isAppOfArity ``Ap.run 9 then
    let args := a.getAppArgs
    let op := args[3]!
    let frames := adder.scalarFrames.get (← getOptions)
    let eqn := match op.getAppFn.constName? with
      -- A return may immediately enter another frame. Expose the
      -- continuation before reducing its bind or the kernel can try
      -- to evaluate the entire suffix while comparing the two sides.
      | some ``Ap.ret => if frames then some ``Ap.run.eq_1 else none
      | some ``Ap.word => some ``Ap.run.eq_2
      | some ``Ap.arr => some ``Ap.run.eq_3
      | some ``Ap.join => some ``Ap.run.eq_6
      | some ``Ap.loop => some ``Ap.run.eq_7
      | some ``Ap.call => some ``Ap.run.eq_8
      | _ => none
    if let some name := eqn then
      let h := mkAppN (mkConst name) (args[:3].toArray ++ args[4:].toArray ++ op.getAppArgs)
      let next := (← inferType h).appArg!
      -- A retained straight-line helper can reduce to ok before the next
      -- source loop. Stop at loopExc so a recursive callee stays symbolic.
      if op.isAppOf ``Ap.call && next.isAppOf ``Except.bind then
        let call ← view (← resolveFrame next.appFn!.appArg!)
        if call.isAppOf ``Except.ok then
          let step := (mkApp next.appArg! call.appArg!).headBeta
          let rest ← linkPure step src
          if adder.scalarFrames.get (← getOptions) then
            let bind := mkAppN (mkConst ``constBind) #[next.getArg! 1,next.getArg! 2,next.appFn!.appArg!,call.appArg!,next.appArg!,← mkEqRefl call]
            return ← mkEqTrans h (← mkEqTrans bind rest)
          return ← mkEqTrans h rest
      return ← mkEqTrans h (← linkPure next src)
  let b ← view lhs
  if b.isAppOfArity ``_root_.ite 5 then
    if let some (sel, next) ← decidedSide? b then
      return ← mkEqTrans sel (← linkPure next src)
  if b.isAppOfArity ``_root_.ite 5 && src.isAppOfArity ``_root_.ite 5 then
    let h ← linkPure (b.getArg! 3) (src.getArg! 3)
    let k ← linkPure b.appArg! src.appArg!
    let hp ← mkEqRefl (src.getArg! 1)
    return mkAppN (mkConst ``sameChoice) #[b.getArg! 0,b.getArg! 1,src.getArg! 1,
      b.getArg! 2,src.getArg! 2,b.getArg! 3,b.appArg!,src.getArg! 3,src.appArg!,
      hp,h,k]
  unless b.isAppOf ``Except.bind do
    return ← mkEqRefl src
  let run := b.appFn!.appArg!
  if !run.isAppOfArity ``loopExc 5 && adder.scalarFrames.get (← getOptions) then
    -- Expose a shared helper's loop before matching its continuation.
    let call ← resolveFrame run
    let t ← view call
    if t.isAppOfArity ``Except.bind 5 then
      let h := mkAppN (mkConst ``frameBind) #[t.getArg! 1,t.getArg! 2,b.getArg! 2,
        t.getArg! 3,t.appArg!,b.appArg!]
      return ← mkEqTrans h (← linkPure (← inferType h).appArg! src)
    -- A reverting frame can precede a loop too. Distribute its bind
    -- just as in linkTests, then link the continuation with loop support.
    if src.isAppOfArity ``_root_.ite 5 then
      if t.isAppOfArity ``_root_.ite 5 then
        let h := mkAppN (mkConst ``frameChoice) #[b.getArg! 1,b.getArg! 2,t.getArg! 1,t.getArg! 2,
          t.getArg! 3,t.appArg!,b.appArg!]
        return ← mkEqTrans h (← linkPure (← inferType h).appArg! src)
    if t.isAppOf ``Except.ok then
      let bind := mkAppN (mkConst ``constBind) #[b.getArg! 1,b.getArg! 2,run,t.appArg!,b.appArg!,← mkEqRefl t]
      return ← mkEqTrans bind (← linkPure (b.appArg!.beta #[t.appArg!]) src)
  unless run.isAppOfArity ``loopExc 5 do return ← mkEqRefl src
  let matchArgs (n s : Expr) := do
    let init ← if s.getUsedConstants.contains ``Array.map then do
        let (r,_) ← Meta.simp s (← Simp.mkContext (simpTheorems := #[← limbRules]))
        mkEqSymm (← r.getProof)
      else mkEqRefl s
    pure <| mkAppN (mkConst ``loopParams) #[run.getArg! 1,b.getArg! 2,run.getArg! 2,b.appArg!,
      run.getArg! 3,n,run.appArg!,s,← mkEqRefl n,init]
  if (src.isAppOfArity ``Bind.bind 6 || src.isAppOfArity ``Except.bind 5) && src.appFn!.appArg!.isAppOfArity ``loopExc 5 then
    let loop := src.appFn!.appArg!
    let t := loop.getArg! 1
    let enc ← encoder t
    if (← kernelSame (run.getArg! 1) (← inferType enc).bindingBody!) &&
        !containsLoop loop.appArg! && !containsLoop (loop.getArg! 3) &&
        (← kernelSame (run.getArg! 3) (loop.getArg! 3)) then
      let lemma := mkAppN (mkConst ``loopExc_link) #[t, run.getArg! 1, src.appFn!.appFn!.appArg!, enc,
        loop.getArg! 2, run.getArg! 2]
      let prove (l : Expr) (n : Nat) : MetaM Expr := do
        let goal ← mkFreshExprSyntheticOpaqueMVar (← headForm (← inferType l)).bindingDomain!
        let (ids, sub) ← goal.mvarId!.introN n
        linkTurn sub [mkFVar ids.back!] (n == 1)
        return mkApp l (← instantiateMVars goal)
      let l := mkApp2 (← prove lemma 2) b.appArg! src.appArg!
      let h ← matchArgs (loop.getArg! 3) (mkApp enc loop.appArg!)
      return ← mkEqTrans h (mkApp2 (← prove l 1) (loop.getArg! 3) loop.appArg!)
  let some loop ← sourceLoop run src | return ← mkEqRefl src
  let f := loop.getArg! 1
  let g := run.getArg! 2
  let enc ← encoder (loop.getArg! 0)
  let lemma ← mkAppM ``loopId_link #[enc, f, g]
  let goal ← mkFreshExprSyntheticOpaqueMVar (← headForm (← inferType lemma)).bindingDomain!
  let (ids, turn) ← goal.mvarId!.introN 2
  linkTurn turn [mkFVar ids[1]!]
  let eq := mkApp3 lemma (← instantiateMVars goal) (loop.getArg! 2) loop.appArg!
  -- Check the continuation at a fresh result. Otherwise comparing a
  -- later branch can force kernel reduction of a closed loop count.
  let (l,cont) ← withLocalDeclD `result (loop.getArg! 0) fun x => do
    let rest := mkApp b.appArg! (mkApp enc x)
    -- Simp can leave the old spelling of a test in its instance.
    -- Rebuild it before abstracting a loop out of that test.
    let body ← Meta.transform src (post := fun e => do
      if e == loop then return .done x
      if e.isAppOfArity ``_root_.ite 5 && ((e.getArg! 1).find? (· == x)).isSome then
        let dec ← synthInstance (mkApp (mkConst ``Decidable) (e.getArg! 1))
        return .done (mkApp3 e.appFn!.appFn!.appFn! dec (e.getArg! 3) e.appArg!)
      return .done e)
    let pr ← linkPure rest body
    let pr ← if adder.scalarFrames.get (← getOptions) then cutLink (← mkEq rest body) pr else pure pr
    return (← mkLambdaFVars #[x] body, ← mkLambdaFVars #[x] pr)
  let h ← matchArgs (loop.getArg! 2) (mkApp enc loop.appArg!)
  let bind := (← inferType h).appArg!
  let pr ← mkEqTrans h (mkAppN (mkConst ``bindEncoded) #[loop.getArg! 0, run.getArg! 1, b.getArg! 2, enc,
    bind.appFn!.appArg!, loop, b.appArg!, l, eq, cont])
  return pr

end


theorem maskedCount (μ : Nat) (cd : Call) (c : Trie Nat) (r : Nat) (t : Cnd) (n : E) :
    E.den μ cd (.ite t.word (.num 0) n) c r =
      if t.holds μ cd c r then 0 else E.den μ cd n c r := by
  simp only [E.den, choose, (word_den μ cd c r t).1]
  split <;> simp [*]
theorem replaceCount (μ : Nat) (cd : Call) (F : AFns) (c : Trie Nat) (ac : Trie (Array Nat))
    (r : Nat) (α : Type) (K : List Val → Trie Nat → Trie (Array Nat) → May α)
    (x : E) (ks : List Bool) (init : List Val) (cw : List E) (wc : Bool) (ca : List Nat)
    (body : Ap) (at_ : Nat) (rest : Ap) (y : E) (h : x.den μ cd c r = y.den μ cd c r) :
    Ap.run μ cd F (.loop x ks init cw wc ca body at_ rest) c ac r α K =
    Ap.run μ cd F (.loop y ks init cw wc ca body at_ rest) c ac r α K := by
  have hw : denOuts μ cd (cwAll x cw wc) c r = denOuts μ cd (cwAll y cw wc) c r := by
    cases wc <;> simp [cwAll, denOuts_append, denOuts, h]
  have hl : (cwAll x cw wc).length = (cwAll y cw wc).length := by cases wc <;> simp [cwAll]
  rw [Ap.run.eq_7, Ap.run.eq_7, hw, hl, h]

private theorem afterRun (μ : Nat) (cd : Call) (F : AFns) (p : Ap) (c : Trie Nat) (ac : Trie (Array Nat))
    (r : Nat) (α β : Type) (K : List Val → Trie Nat → Trie (Array Nat) → May α) (k : α → May β) :
    Except.bind (p.run μ cd F c ac r α K) k =
      p.run μ cd F c ac r β (fun vs w a => Except.bind (K vs w a) k) := by
  induction p generalizing c ac K with
  | ret => rfl
  | word _ _ _ ih | arr _ _ _ ih => exact ih _ _ _
  | req alt _ _ _ _ ih => cases alt <;> rw [Ap.run, Ap.run] <;> split <;> first | rfl | exact ih _ _ _
  | join _ _ _ _ _ _ ia ib ir =>
    rw [Ap.run, Ap.run]
    split
    · rw [ia]; simp only [ir]
    · rw [ib]; simp only [ir]
  | loop _ _ _ _ _ _ _ _ _ _ ih | call _ _ _ _ _ ih =>
    rw [Ap.run, Ap.run, frameBind]
    simp only [ih]

theorem runJoined (μ : Nat) (cd : Call) (F : AFns) (c : Trie Nat) (ac : Trie (Array Nat))
    (r : Nat) (α : Type) (K : List Val → Trie Nat → Trie (Array Nat) → May α)
    (t : Cnd) (a b : Ap) (ks : List Bool) (d : Nat) (rest : Ap) :
    Ap.run μ cd F (.join t a b ks d rest) c ac r α K =
      Except.bind (if t.holds μ cd c r then
        a.run μ cd F c ac r (StK ks) (fun vs w ar => .ok (packV μ cd ks vs w ar r))
      else
        b.run μ cd F c ac r (StK ks) (fun vs w ar => .ok (packV μ cd ks vs w ar r)))
        fun s => rest.run μ cd F (bindS ks d s (c,ac)).1 (bindS ks d s (c,ac)).2 r α K := by
  rw [Ap.run]
  split <;> rw [afterRun] <;> rfl

private theorem onceBind {σ α : Type} (f : Nat → σ → May (ForInStep σ)) (s : σ) (k : σ → May α) :
    Except.bind (loopExc f 1 s) k =
    Except.bind (f 1 s) (fun x => match x with | .done y | .yield y => k y) := by
  rw [loopExc]
  cases f 1 s with
  | error => rfl
  | ok v => cases v <;> rfl

theorem runOnce (μ : Nat) (cd : Call) (F : AFns) (c : Trie Nat) (ac : Trie (Array Nat))
    (r : Nat) (α : Type) (K : List Val → Trie Nat → Trie (Array Nat) → May α)
    (ks : List Bool) (init : List Val) (cw : List E) (ca : List Nat) (body : Ap) (d : Nat) (rest : Ap) :
    Ap.run μ cd F (.loop (.num 1) ks init cw false ca body d rest) c ac r α K =
      let p := bindS ks 0 (packV μ cd ks init c ac r)
        (puts .nil ks.length (denOuts μ cd cw c r), aputs .nil (ks.length + cw.length) (ca.map (aval ac)))
      Except.bind (body.run μ cd F p.1 p.2 1 (StK ks) (fun vs w a => .ok (packV μ cd ks vs.tail w a 1)))
        fun s => rest.run μ cd F (bindS ks d s (c,ac)).1 (bindS ks d s (c,ac)).2 r α K := by
  rw [Ap.run]
  simp only [E.den, cwAll, Bool.cond_false]
  rw [onceBind, afterRun, afterRun]
  simp only [endA, Except.bind]
  congr 1
  funext vs w a
  cases (hdV vs).wd μ cd w (min 1 1) <;> rfl

theorem sameLoop (σ α : Type) (f g : Nat → σ → May (ForInStep σ)) (n m : Nat) (a b : σ)
    (k l : σ → May α) (hf : f = g) (hn : n = m) (ha : a = b) (hk : ∀ s, k s = l s) :
    Except.bind (loopExc f n a) k = Except.bind (loopExc g m b) l := by
  rw [hf,hn,ha,funext hk]
/-- Match loop closures by their captured values. Comparing their
    unfolded bodies can otherwise force an entire closed exponentiation. -/
theorem sameTurn (μ : Nat) (cd : Call) (F : AFns) (body : Ap) (ks : List Bool)
    (n m : Nat) (w w' : List Nat) (a a' : List (Array Nat)) (d : Nat)
    (hn : n = m) (hw : w = w') (ha : a = a') :
    (fun t s => Ap.run μ cd F body
      (bindS ks 0 s (puts .nil ks.length w, aputs .nil d a)).1
      (bindS ks 0 s (puts .nil ks.length w, aputs .nil d a)).2
      (min t n) (ForInStep (StK ks)) (fun vs c ac => endA μ cd ks vs c ac (min t n))) =
    (fun t s => Ap.run μ cd F body
      (bindS ks 0 s (puts .nil ks.length w', aputs .nil d a')).1
      (bindS ks 0 s (puts .nil ks.length w', aputs .nil d a')).2
      (min t m) (ForInStep (StK ks)) (fun vs c ac => endA μ cd ks vs c ac (min t m))) := by
  rw [hn,hw,ha]

private def unfoldRun (a : Expr) (name : Name) : Expr :=
  let args := a.getAppArgs
  mkAppN (mkConst name) (args[:3].toArray ++ args[4:].toArray ++ args[3]!.getAppArgs)


/-- Clear only the cells touched by this turn, including repeated or
    out-of-range indices. No allocation or length scan at the back edge. -/
def eraseWrites (a : Array Nat) : List Nat → Array Nat
  | [] => a
  | i :: is => eraseWrites (a.set! i 0) is

theorem eraseComm (i : Nat) (is : List Nat) (a : Array Nat) :
    eraseWrites (a.set! i 0) is = (eraseWrites a is).set! i 0 := by
  induction is generalizing a with
  | nil => rfl
  | cons j is ih =>
    have e : (a.set! i 0).set! j 0 = (a.set! j 0).set! i 0 := by
      by_cases he : i = j
      · rw [he]
      apply Array.toList_inj.mp
      simp only [toList_set, ← list_set_setAt]
      exact List.set_comm 0 0 he
    rw [eraseWrites, e, ih, eraseWrites]

theorem eraseStep (a : Array Nat) (n : Nat) (is : List Nat) (i v : Nat)
    (h : eraseWrites a is = Array.replicate n 0) :
    eraseWrites (a.set! i v) (i :: is) = Array.replicate n 0 := by
  have e : (a.set! i v).set! i 0 = a.set! i 0 := by
    apply Array.toList_inj.mp
    simp only [toList_set, ← list_set_setAt, List.set_set]
  rw [eraseWrites, e, eraseComm, h]
  apply Array.toList_inj.mp
  simp only [toList_set, ← list_set_setAt, Array.toList_replicate]
  clear h
  induction n generalizing i with
  | zero => simp
  | succ n ih => cases i <;> simp [List.replicate_succ]

theorem bufferTurn (σ : Type) (x : σ) (m : Nat) (a : Array Nat) (n : Nat) (is : List Nat)
    (h : eraseWrites a is = Array.replicate n 0) :
    Except.ok (stepOf m (eraseWrites a is, x)) =
      encTurn (fun s => (Array.replicate n 0,s)) (.ok (stepOf m x)) := by
  rw [h]
  cases m <;> rfl

private def bufferProof (len b c : Expr) (go : Expr → Expr → MetaM Expr) : MetaM Expr := do
  let run := b.appFn!.appArg!
  let loop := c.appFn!.appArg!
  let σ := loop.getArg! 1
  let init := mkApp3 (mkConst ``Array.replicate [0]) (mkConst ``Nat) len (mkRawNatLit 0)
  let ty ← inferType init
  let pair := fun x => mkApp4 (mkConst ``Prod.mk [0,0]) ty σ init x
  let enc ← withLocalDeclD `s σ fun s => mkLambdaFVars #[s] (pair s)
  let proof ← withLocalDeclD `t (mkConst ``Nat) fun t =>
    withLocalDeclD `s σ fun s => do
      let mut p := (mkApp2 (loop.getArg! 2) t s).headBeta
      let mut clear ← mkEqRefl init
      let mut writes ← mkListLit (mkConst ``Nat) []
      let mut cur := init
      let mut slot := none
      while p.isAppOf ``Ap.run && !(p.getArg! 3).isAppOf ``Ap.ret do
        let a := p.getAppArgs
        let op := a[3]!
        if op.isAppOf ``Ap.arr then
          let o := op.getArg! 1
          if o.isAppOf ``AOp.anew then slot := some (op.getArg! 0)
          if o.isAppOf ``AOp.aset && slot == some (o.getArg! 0) then
            let den := fun x => mkAppN (mkConst ``E.den) #[a[0]!,a[1]!,x,a[4]!,a[6]!]
            let i := den (o.getArg! 1)
            clear := mkAppN (mkConst ``eraseStep) #[cur,len,writes,i,den o.appArg!,clear]
            writes := consLit ``Nat i writes
            cur := (← inferType clear).appFn!.appArg!.appFn!.appArg!
            slot := some (op.getArg! 0)
        let lemma := if op.isAppOf ``Ap.arr then ``Ap.run.eq_3 else ``Ap.run.eq_2
        p := (← inferType (unfoldRun p lemma)).appArg!
      let a := p.getAppArgs
      let vs := a[3]!.appArg!
      let x := mkAppN (mkConst ``packV) #[a[0]!,a[1]!,σ.appArg!,vs.appArg!,a[4]!,a[5]!,a[6]!]
      let m := mkAppN (mkConst ``Val.wd) #[a[0]!,a[1]!,vs.appFn!.appArg!,a[4]!,a[6]!]
      mkLambdaFVars #[t,s] (mkAppN (mkConst ``bufferTurn) #[σ,x,m,cur,len,writes,clear])
  let cont ← withLocalDeclD `s σ fun s => do
    mkLambdaFVars #[s] (← go (b.appArg!.beta #[pair s]) (c.appArg!.beta #[s]))
  return mkAppN (mkConst ``loopExc_link) #[σ,run.getArg! 1,c.getArg! 2,enc,
    loop.getArg! 2,run.getArg! 2,proof,b.appArg!,c.appArg!,cont,loop.getArg! 3,loop.appArg!]

/-- Abstract the payloads but retain the trie shape so both insertion
    and lookup still reduce. The proof applies to the actual frame by
    specialization, with no evaluation of preceding arithmetic. -/
private partial def withFrame (x : Expr) (k : Expr → MetaM Expr) : MetaM Expr := do
  let t ← headForm x
  unless t.isAppOfArity ``Trie.node 4 do return ← k t
  let v := t.getArg! 1
  let build (a : Expr) := withFrame (t.getArg! 2) fun l => withFrame t.appArg! fun r =>
    k (mkApp4 t.getAppFn (t.getArg! 0) a l r)
  unless v.isAppOfArity ``Option.some 2 do return ← build v
  withLocalDeclD `slot (t.getArg! 0) fun y => do
    let pf ← build (mkApp v.appFn! y)
    return mkApp (← mkLambdaFVars #[y] pf) v.appArg!

theorem takeCount (μ : Nat) (cd : Call) (c : Trie Nat) (r : Nat) (t : Cnd) :
    E.den μ cd (.op1 .iszero (.op1 .iszero t.word)) c r =
      if t.holds μ cd c r then 1 else 0 := by
  simp only [E.den, un, wiszero, (word_den μ cd c r t).1]
  split <;> simp [*]

theorem flipCount (n : Nat) {b : Nat} (h : n = b) :
    choose n 0 1 = choose b 0 1 := by rw [h]

private def eqRhs (pf : Expr) : MetaM Expr := do
  let e := (← inferType pf).appArg!
  if e.isLet then return e.letBody!.instantiate1 e.letValue!
  return e.headBeta

private def skipRun (x h : Expr) : MetaM Expr := do
  let e := unfoldRun x ``Ap.run.eq_7
  let b ← eqRhs e
  let run := b.appFn!.appArg!
  return ← mkEqTrans e (mkAppN (mkConst ``skipped)
    #[run.getArg! 1,b.getArg! 2,run.getArg! 2,b.appArg!,run.getArg! 3,run.appArg!,h])

private def onceRun (x h : Expr) : MetaM Expr := do
  let e := mkApp2 (unfoldRun x ``replaceCount) (literalWord 1) h
  let a := x.getAppArgs
  let op := a[3]!.getAppArgs
  let u := mkAppN (mkConst ``runOnce) (a[:3].toArray ++ a[4:].toArray ++ op[1:4].toArray ++ op[5:].toArray)
  mkEqTrans e u

-- Separate the state-producing part from the common continuation. The
-- latter is compared once, even for several successive conditionals.
private def proveGuard (l r : Expr) (go : Expr → Expr → MetaM Expr) : MetaM Expr := do
  let joined := unfoldRun r ``runJoined
  let b ← eqRhs joined
  let choice := b.appFn!.appArg!
  let test := choice.getArg! 1
  let op := r.getArg! 3
  let mut init ← mkEqRefl l
  let mut first := l
  while (first.getArg! 3).isAppOf ``Ap.arr || (first.getArg! 3).isAppOf ``Ap.word do
    let step := unfoldRun first (if (first.getArg! 3).isAppOf ``Ap.arr then ``Ap.run.eq_3 else ``Ap.run.eq_2)
    init ← mkEqTrans init step
    first ← eqRhs step
  let both := first != l
  let flip := !both && (op.getArg! 1).isAppOf ``Ap.ret
  let a := r.getAppArgs
  let count := if flip then mkAppN (mkConst ``maskedCount) #[a[0]!,a[1]!,a[4]!,a[6]!,op.getArg! 0,literalWord 1]
    else mkAppN (mkConst ``takeCount) #[a[0]!,a[1]!,a[4]!,a[6]!,op.getArg! 0]
  let step ← eqRhs (unfoldRun first ``Ap.run.eq_7)
  let skip := fun (bind : Expr) => bind.appArg!.beta #[bind.appFn!.appArg!.appArg!]
  let finalBind ← if both then eqRhs (unfoldRun (skip step) ``Ap.run.eq_7) else pure step
  let mid := mkApp b.appFn! finalBind.appArg!
  let branch (yes : Bool) := withLocalDeclD `test (if yes then test else mkNot test) fun h => do
    let sel ← selectSide choice yes h
    let target := mkApp (mkApp b.appFn!.appFn! (← eqRhs sel)) mid.appArg!
    let n ← mkEqTrans count (← selectSide (← eqRhs count) yes h)
    let inv := mkApp3 (mkConst ``flipCount) (← inferType n).appFn!.appArg! (← eqRhs n) n
    let start ← if yes != flip then onceRun first n else skipRun first n
    let pf ← if !both && yes == flip then pure start else do
      let start ← if both && !yes then mkEqTrans start (← onceRun (← eqRhs start) inv) else pure start
      let run ← eqRhs start
      let arm ← go run.appFn!.appArg! target.appFn!.appArg!
      let k := fun s x y => do
        unless both && yes do return ← mkEqRefl x
        let h ← skipRun x inv
        -- Prove the repacked state equal before applying the continuation.
        -- Otherwise conversion can evaluate a whole chain of skipped loops.
        let b ← eqRhs (unfoldRun x ``Ap.run.eq_7)
        let init := b.appFn!.appArg!.appArg!
        let arg := b.appArg!
        let g ← mkEqRefl init
        let join := mkAppN (mkConst ``congrArg [1,1]) #[b.getArg! 1, ← inferType y, init, s, arg, g]
        let c ← go (arg.beta #[s]) y
        mkEqTrans h (← mkEqTrans join c)
      let he ← sameBindProof run target arm k
      mkEqTrans start he
    let back ← mkCongrFun (← mkCongrArg b.appFn!.appFn! sel) mid.appArg!
    mkLambdaFVars #[h] (← cutLink (← mkEq first mid) (← mkEqTrans pf (← mkEqSymm back)))
  let pf := mkAppN (mkConst ``Decidable.byCases [0]) #[test,← mkEq first mid,choice.getArg! 2,← branch true,← branch false]
  let pf ← mkEqTrans init pf
  return ← mkEqTrans pf (← mkEqTrans (← sameBindProof mid b (← mkEqRefl choice) (fun _ => go)) (← mkEqSymm joined))

-- Normalize the shape of scheduled inputs before comparing values read from
-- different frames. Direct conversion compares the entire pair of tries
-- for every lookup, even when only one captured slot is needed.
private partial def scheduleInput (e : Expr) : MetaM Expr := do
  let opaqueOps := [``bin, ``un, ``ter, ``stepOf, ``GetElem?.getElem!, ``Array.set!, ``Array.size,
    ``WOp.den, ``AOp.den]
  let v ← withCanUnfoldPred (fun _ c => pure (!opaqueOps.contains c.name)) (headForm e)
  if v.isAppOf ``GetElem?.getElem! || v.isAppOf ``Prod.mk || v.isAppOf ``List.cons || v.isAppOf ``bin || v.isAppOf ``stepOf then
    return mkApp2 v.appFn!.appFn! (← scheduleInput v.appFn!.appArg!) (← scheduleInput v.appArg!)
  if v.isAppOf ``un || v.isAppOf ``Except.ok then return mkApp v.appFn! (← scheduleInput v.appArg!)
  return v

/-- Compare runs in their actual frames. Renaming and packing reduce by
    conversion. Only changed turns, joins and continuations need proofs. -/
partial def scheduleProof (l r : Expr) : MetaM Expr := do
  if l == r then return ← mkEqRefl l
  let go := scheduleProof
  let x := l.getArg! 3
  let y := r.getArg! 3
  if y.isAppOf ``Ap.join && !x.isAppOf ``Ap.join then
    if (y.getArg! 1).isAppOf ``Ap.arr then
      if let some packed ← consumerJoin? y then
        let mid := mkAppN r.getAppFn (r.getAppArgs.set! 3 packed)
        return ← mkEqTrans (← proveGuard l mid go) (← go mid r)
    if l.getArg! 4 == r.getArg! 4 && l.getArg! 5 == r.getArg! 5 then
      return ← withFrame (r.getArg! 4) fun c => withFrame (r.getArg! 5) fun ac => do
        let frame (z : Expr) := mkAppN z.getAppFn ((z.getAppArgs.set! 4 c).set! 5 ac)
        cutLink (← mkEq (frame l) (frame r)) (← proveGuard (frame l) (frame r) go)
    return ← cutLink (← mkEq l r) (← proveGuard l r go)
  if x.isAppOf ``Ap.ret then
    let a := unfoldRun l ``Ap.run.eq_1
    let b := unfoldRun r ``Ap.run.eq_1
    let v ← scheduleInput (← eqRhs a)
    return mkAppN (mkConst ``Eq.trans [1]) #[← inferType l, l, v, r, a, ← mkEqSymm b]
  if x.isAppOf ``Ap.arr && y.isAppOf ``Ap.loop then
    let len := (x.getArg! 1).getArg! 0
    let n := mkAppN (mkConst ``E.den) #[l.getArg! 0,l.getArg! 1,len,l.getArg! 4,l.getArg! 6]
    let loop ← eqRhs (unfoldRun l ``Ap.run.eq_3)
    return ← bufferProof n (← eqRhs (unfoldRun loop ``Ap.run.eq_7)) (← eqRhs (unfoldRun r ``Ap.run.eq_7)) go
  let equation (z : Expr) := Id.run do
    let a := z.getAppArgs
    let op := a[3]!
    if op.isAppOf ``Ap.req then
      let name := if (op.getArg! 0).isConstOf ``Bool.true then ``Ap.run.eq_4 else ``Ap.run.eq_5
      return mkAppN (mkConst name) (a[:3].toArray ++ a[4:].toArray ++ op.getAppArgs[1:].toArray)
    return unfoldRun z (if op.isAppOf ``Ap.arr then ``Ap.run.eq_3 else if op.isAppOf ``Ap.word then ``Ap.run.eq_2
      else if op.isAppOf ``Ap.join then ``runJoined else if op.isAppOf ``Ap.call then ``Ap.run.eq_8 else ``Ap.run.eq_7)
  let e := equation l
  let f := equation r
  let b ← eqRhs e
  let c ← eqRhs f
  let finish := fun pf => do mkEqTrans e (← mkEqTrans pf (← mkEqSymm f))
  if b.isAppOf ``Ap.run then
    -- Compare each store once. Otherwise conversion of a later lookup
    -- retries equality of both complete tries at every nested word read.
    let slot := if x.isAppOf ``Ap.word then 4 else 5
    let put := c.getArg! slot
    let val := (b.getArg! slot).appArg!
    if val == put.appArg! then return ← finish (← go b c)
    let witness ← scheduleInput ((← unfoldDefinition? val).getD val)
    let update (v : Expr) := mkAppN c.getAppFn (c.getAppArgs.set! slot (mkApp put.appFn! v))
    let fn ← withLocalDeclD `v (← inferType val) fun v => mkLambdaFVars #[v] (update v)
    let h := mkAppN (mkConst ``congrArg [1,1]) #[← inferType val,← inferType c,val,put.appArg!,fn,← mkEqRefl witness]
    return ← finish (← mkEqTrans (← go b (update val)) h)
  if b.isAppOf ``_root_.ite then
    let branch := fun (u v : Expr) => if u.isAppOf ``Ap.run then go u v else mkEqRefl u
    return ← finish (← mkCongr (← mkCongrArg b.appFn!.appFn! (← branch (b.getArg! 3) (c.getArg! 3)))
      (← branch b.appArg! c.appArg!))
  let u := b.appFn!.appArg!
  let v := c.appFn!.appArg!
  if x.isAppOf ``Ap.loop then
    let h ← withLocalDeclD `s (b.getArg! 1) fun s => do
      mkLambdaFVars #[s] (← go (b.appArg!.beta #[s]) (c.appArg!.beta #[s]))
    let reflInput (e : Expr) := do mkEqRefl (← scheduleInput e)
    let hf ← if x.getArg! 6 == y.getArg! 6 then do
      let cap := fun (x : Expr) => (x.getArg! 2).bindingBody!.bindingBody!.getArg! 4
      let capt := fun x => (cap x).appArg!.appArg!
      let w := fun x => (capt x).appFn!.appArg!.appArg!
      let ar := fun x => (capt x).appArg!.appArg!
      let frame := (u.getArg! 2).bindingBody!.bindingBody!.getAppArgs
      pure (mkAppN (mkConst ``sameTurn) #[frame[0]!,frame[1]!,frame[2]!,frame[3]!, (cap u).appArg!.getArg! 0,
        u.getArg! 3,v.getArg! 3,w u,w v,ar u,ar v,(capt u).appArg!.appFn!.appArg!, ← reflInput (u.getArg! 3),
        ← reflInput (w u),← reflInput (ar u)])
    else
      withLocalDeclD `t (mkConst ``Nat) fun t => withLocalDeclD `s (b.getArg! 1) fun s => do
        let turn ← go ((u.getArg! 2).beta #[t,s]) ((v.getArg! 2).beta #[t,s])
        mkAppM ``funext #[← mkLambdaFVars #[t] (← mkAppM ``funext #[← mkLambdaFVars #[s] turn])]
    return ← finish (mkAppN (mkConst ``sameLoop) #[b.getArg! 1,b.getArg! 2,u.getArg! 2,v.getArg! 2,
      u.getArg! 3,v.getArg! 3,u.appArg!,v.appArg!,b.appArg!,c.appArg!,hf,
      ← reflInput (u.getArg! 3),← reflInput u.appArg!,h])
  if x.isAppOf ``Ap.join && x.getArg! 3 != y.getArg! 3 then
    -- Only a pure word consumer moves into the arms.
    let a ← eqRhs (unfoldRun l ``Ap.run.eq_6)
    let d ← eqRhs (unfoldRun r ``Ap.run.eq_6)
    return ← mkCongr (← mkCongrArg a.appFn!.appFn! (← mkEqRefl (d.getArg! 3))) (← mkEqRefl d.appArg!)
  let hu ← if x.isAppOf ``Ap.join then
      mkCongr (← mkCongrArg u.appFn!.appFn! (← go (u.getArg! 3) (v.getArg! 3))) (← go u.appArg! v.appArg!)
    else mkEqRefl (mkApp2 u.appFn!.appFn! (← scheduleInput u.appFn!.appArg!) (← scheduleInput u.appArg!))
  finish (← sameBindProof b c hu (fun _ => go))

private def expandRun (x : Expr) : MetaM (Expr × Expr) := do
  let y := mkAppN x.getAppFn (x.getAppArgs.set! 3 (← headForm (x.getArg! 3)))
  withLocalDeclD `body (mkConst ``Ap) fun p => do
    let f ← mkLambdaFVars #[p] (mkAppN x.getAppFn (x.getAppArgs.set! 3 p))
    return (y,mkAppN (mkConst ``congrArg [1,1]) #[mkConst ``Ap,← inferType x,x.getArg! 3,y.getArg! 3,f,← mkEqRefl (y.getArg! 3)])

elab "schedule_eq " n:ident " : " t:term : command => do
  let (type,value) ← liftTermElabM do
    let type ← instantiateMVars (← elabType t)
    forallTelescope type fun xs body => do
      let some (_,l,r) := body.eq? | throwError "expected equality"
      let (x,h) ← expandRun l
      let (y,g) ← expandRun r
      let pf ← mkEqTrans h (← mkEqTrans (← scheduleProof x y) (← mkEqSymm g))
      return (type,← mkLambdaFVars xs pf)
  if let some ex ← liftCoreM <| addWithin (.thmDecl { name := (← getCurrNamespace) ++ n.getId, levelParams := [], type, value }) then throw ex

/-- Match the word arguments of a retained helper, including the
    interpreter’s zero default for a missing argument. -/
def withArg (ws : List Nat) (k : Nat → List Nat → May Nat) : May Nat :=
  match ws with
  | [] => k 0 []
  | x :: xs => k x xs

def frame (F : AFns) (i : Nat) (f : List Nat → May Nat) : AFns :=
  fun j ks ws as_ =>
    if Nat.beq j i then
      match ks with
      | [false] => f ws
      | ks => F j ks ws as_
    else F j ks ws as_

private partial def expandFrame (e : Expr) : MetaM Expr := do
  if e.isAppOf ``afnsOf then return e
  let some x ← unfoldDefinition? e | return e
  unless x.isAppOfArity ``frame 3 do return e
  return mkApp3 x.getAppFn (← expandFrame (x.getArg! 0)) (x.getArg! 1) x.appArg!

/-- Check the caller with scalar implementations abstracted. Each
    replacement has its own proof against the actual function table.
    Reinstantiation happens only after the caller equation checks. -/
private def abstractFrames (x src : Expr) (caller : Name := .anonymous) : MetaM Expr := do
  if !(adder.scalarFrames.get (← getOptions)) then return ← linkPure x src
  let fs ← expandFrame (x.getArg! 2)
  let env ← getEnv
  let opts ← getOptions
  let cs := fs.getUsedConstants.filter fun c => plainFn.hasTag env c && !expandAt opts c none caller
  let params := cs.map fun c => (c,fun _ => return (← getConstInfo c).type)
  withLocalDeclsD params fun xs => do
    let sub := fun (e : Expr) => e.replace fun t => do
      let c ← t.constName?
      xs[cs.idxOf c]?
    let lhs := mkAppN x.getAppFn (x.getAppArgs.set! 2 (sub fs))
    let rhs := sub src
    let pr ← linkPure lhs rhs
    let th ← cutLink (← mkEq lhs rhs) pr
    return th.replaceFVars xs (cs.map (mkConst ·))

def linkId (lhs rhs : Expr) (caller : Name := .anonymous) : MetaM Expr := do
  let proof ← inlineLink rhs (mkRawNatLit 0) caller
  let proof ← cutLink (← inferType proof) proof
  let some (_, src, _) := (← inferType proof).eq? | return proof
  let hasTests := src.isAppOfArity ``_root_.ite 5
  let used := src.getUsedConstants
  unless hasTests || src.getAppFn.isFVar || used.contains ``Bind.bind || used.contains ``Except.bind ||
      used.contains ``loopId || used.contains ``loopExc || used.contains ``Option do return proof
  let x := mkAppN lhs.getAppFn (lhs.getAppArgs.set! 3 (← headForm (lhs.getArg! 3)))
  let pr ← abstractFrames x src caller

  let args := lhs.getAppArgs
  return mkAppN (mkConst ``Ap.linkCore)
    (args ++ #[x.getArg! 3, src, rhs, ← mkEqRefl (x.getArg! 3), pr, proof])

/-- Array programs need the helper equations up front. Trying reflexivity
    on two different loop interpreters can unroll a closed iteration
    count before ever reaching the first mismatched projection. Other
    source links keep their cheap reflexivity fast path. -/
elab "kernel_rfl " n:ident " : " t:term : command => do
  let (type, value, array, kept, supported) ← liftTermElabM do
    let type ← instantiateMVars (← elabType t)
    forallTelescope type fun xs body => do
      let some (α, lhs, _) := body.eq? | throwError "not an equation: {body}"
      let array := lhs.isAppOf ``Ap.run
      -- A retained helper (Ap.call) still has its source bind outside
      -- the call. Try conversion before distributing it into the callee.
      let kept ← if array && (lhs.getArg! 2).isAppOfArity ``afnsOf 5 then
        pure ((← headForm ((lhs.getArg! 2).getArg! 2)).isAppOf ``List.cons)
      else pure false
      return (type, ← mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α lhs),
        array, kept, array || lhs.isAppOf ``Dp.run || lhs.isAppOf ``Prog.den || lhs.isAppOf ``Prog.out)
  let name := (← getCurrNamespace) ++ n.getId
  if !array || (kept && !adder.scalarFrames.get (← getOptions)) then
    let saved ← get
    let some ex ← liftCoreM <| addWithin (.thmDecl { name, levelParams := [], type, value }) | return
    unless supported do throw ex
    set saved
  let proof ← liftTermElabM <| forallTelescope type fun xs body => do
    let some (_, lhs, rhs) := body.eq? | throwError "expected a source equation"
    mkLambdaFVars xs (← if array then linkId lhs rhs else inlineLink rhs (lhs.getArg! 0))
  if let some e ← liftCoreM <| addWithin (.thmDecl { name, levelParams := [], type, value := proof }) then throw e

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

/-- The name of `c` with each `for` as `loopExc`. -/
def countedName (c : Name) : Name := c ++ `counted

/-- `for i in [0:n]` in a function that raises, as `forIn` has it: what
    is raised, the state's type, the count, where it starts and the body. -/
def rangeFor? (x : Expr) : Option (Expr × Expr × Expr × Expr × Expr × Expr) := do
  _root_.guard (x.isAppOfArity ``ForIn.forIn 8)
  let args := x.getAppArgs
  -- What is raised: `May` is `Except (List Nat)`.
  let raised ← if args[0]!.isConstOf ``Id then some args[0]!
    else if args[0]!.isAppOfArity ``Except 1 then some args[0]!.appArg!
    else if args[0]!.isConstOf ``May then some (mkApp (mkConst ``List [0]) (mkConst ``Nat)) else none
  _root_.guard (args[5]!.isAppOfArity ``Std.Legacy.Range.mk 4)
  let range := args[5]!.getAppArgs
  let is (e : Expr) (c : Nat) : Bool := e.nat? == some c || e.rawNatLit? == some c
  _root_.guard (is range[2]! 1)
  return (raised, args[4]!, range[0]!, range[1]!, args[6]!, args[7]!)

/-- Stands for a `for`'s `i` while its body is rewritten. -/
def indexHere : Expr := mkConst `Adder.Read.indexHere

/-- A turn's body under the count's name, the turns left and the state
    (variables 2, 1 and 0 where `depth` is 0): `n - i` is `min r n`, the
    turns left, and any other `i` is `n - min r n`. `n` is the count as it
    is written outside all three. -/
partial def atTurn (n least : Expr) (e : Expr) (depth : Nat) : Expr :=
  let nat := Lean.mkConst ``Nat
  let turn := mkApp4 (mkConst ``Min.min [0]) nat least (.bvar (depth + 1)) (.bvar (depth + 2))
  if e == indexHere then
    mkApp6 (mkConst ``HSub.hSub [0, 0, 0]) nat nat nat (mkApp2 (mkConst ``instHSub [0]) nat (mkConst ``instSubNat))
      (.bvar (depth + 2)) turn
  else if e.isAppOfArity ``HSub.hSub 6 && e.appArg! == indexHere && e.appFn!.appArg! == n.liftLooseBVars 0 (depth + 3) then turn
  else match e with
    | .app f a => .app (atTurn n least f depth) (atTurn n least a depth)
    | .lam x t b bi => .lam x (atTurn n least t depth) (atTurn n least b (depth + 1)) bi
    | .forallE x t b bi => .forallE x (atTurn n least t depth) (atTurn n least b (depth + 1)) bi
    | .letE x t v b nd => .letE x (atTurn n least t depth) (atTurn n least v depth) (atTurn n least b (depth + 1)) nd
    | .mdata d b => .mdata d (atTurn n least b depth)
    | .proj s i b => .proj s i (atTurn n least b depth)
    | _ => e

private theorem wordAddComm (x y : Nat) : wadd x y = wadd y x := by
  unfold wadd
  rw [Nat.add_comm]

private theorem fieldAddComm (x y : Nat) : fadd x y = fadd y x := by
  unfold fadd
  rw [Nat.add_comm]

private theorem modAddComm (m x y : Nat) : Mod.add m x y = Mod.add m y x := by
  unfold Mod.add
  rw [Nat.add_comm]

private theorem wordModAddComm (x y m : Nat) : waddmod x y m = waddmod y x m := by
  unfold waddmod
  rw [Nat.add_comm]

-- Conversion can unfold Nat.add one successor at a time when comparing
-- different heads under a modulus. Orient the source before reification,
-- including inside loop closures. Keep the user's lets and small offsets.
private def addSwap? (e : Expr) (element : Option Expr := none) : Option Expr := do
  let (lemma, i) ←
    if e.isAppOfArity ``wadd 2 then some (``wordAddComm, 0)
    else if e.isAppOfArity ``fadd 2 then some (``fieldAddComm, 0)
    else if e.isAppOfArity ``Mod.add 3 then some (``modAddComm, 1)
    else if e.isAppOfArity ``waddmod 3 then some (``wordModAddComm, 0)
    else if naturalOp e == some ``NOp.add then some (``Nat.add_comm, 4)
    else none
  let x := e.getArg! i
  let y := e.getArg! (i+1)
  _root_.guard (x.hasFVar || x.hasLooseBVars)
  _root_.guard (element == some y || (!y.hasFVar && !y.hasLooseBVars))
  if i == 4 then return mkApp2 (mkConst lemma) x y
  return mkAppN (mkConst lemma) e.getAppArgs

private theorem foldStep {α β : Type} (f g : β → α → β) (init : β) (xs : List α)
    (same : ∀ a x, f a x = g a x) : xs.foldl f init = xs.foldl g init := by
  rw [show f = g from funext fun a => funext (same a)]

private def orientAdds (value : Expr) : MetaM (Expr × Option Expr) := do
  -- Commute the step once, without unrolling a literal fold or comparing
  -- its expanded accumulator against the original fold by conversion.
  let fold (e : Expr) := e.isAppOfArity ``List.foldl 5 && e.appArg!.isAppOf ``List.cons &&
    (e.getArg! 2).isLambda && (e.getArg! 2).bindingBody!.isLambda
  unless (value.find? fun e => (addSwap? e).isSome || fold e).isSome do return (value, none)
  let pre : Simp.Simproc := fun e => do
    unless fold e do return .continue
    let mut xs := e.appArg!
    let mut wide := false
    while xs.isAppOfArity ``List.cons 3 do
      let x := xs.getArg! 1
      if x.hasFVar then return .continue
      let .ok v := ← kernelHead x | return .continue
      let some n := v.rawNatLit? | return .continue
      wide := wide || n ≥ 65536
      xs := xs.appArg!
    unless wide && xs.isAppOf ``List.nil do return .continue
    let step := e.getArg! 2
    let proof? ← lambdaTelescope step fun ys body => do
      unless ys.size == 2 do return none
      let some pr := addSwap? body (some ys[1]!) | return none
      let g ← mkLambdaFVars ys (← inferType pr).appArg!
      return some (← mkAppM ``foldStep #[step, g, e.getArg! 3, e.appArg!, ← mkLambdaFVars ys pr])
    let some proof := proof? | return .continue
    return .done {expr := (← inferType proof).appArg!, proof? := some proof}
  let post : Simp.Simproc := fun e => do
    let some pr := addSwap? e | return .continue
    let y := e.getArg! (if e.isAppOf ``waddmod then 1 else e.getAppNumArgs - 1)
    let .ok v := ← kernelHead y | return .continue
    unless v.rawNatLit?.any (· ≥ 65536) do return .continue
    return .done {expr := (← inferType pr).appArg!, proof? := some pr}
  let ctx ← Simp.mkContext (config := { zeta := false, beta := false, iota := false, proj := false, implicitDefEqProofs := false, maxSteps := 500000 })
  let (r, _) ← Simp.main value ctx {} { pre, post }
  if r.expr == value then return (value, none)
  return (r.expr, some (← mkEqSymm (← r.getProof)))

/-- `c` with each `for` over a range `[0:n]` written as `loopExc` of its
    body (`forIn_range`), the body's `i` being `n` less the turns left:
    the definition `c.counted`, with each definition `c` names in the
    place of its own; and the theorem `c.counted.same : @c.counted = @c`.
    None where `c` and what it names have no such `for`. The reader reads
    `c.counted`, and what is stated is `c`. -/
partial def counted (c : Name) : StateT (NameMap (Option Name)) CommandElabM (Option Name) := do
  if let some found := (← get).find? c then return found
  modify (·.insert c none)
  let env ← getEnv
  let .defnInfo info := env.find? c |>.getD (.axiomInfo default) | return none
  if ofLean env c || c == ``iterate || c == ``iterateBy || c == ``loopExc then return none
  let mut subs : NameMap Name := {}
  for used in info.value.getUsedConstants do
    if let some by_ ← counted used then subs := subs.insert used by_
  let nat := Lean.mkConst ``Nat
  let least ← liftTermElabM <| Meta.synthInstance (mkApp (mkConst ``Min [0]) nat)
  let value ← liftCoreM <| Core.transform info.value (post := fun x => do
    if let .const name us := x then
      if let some by_ := subs.find? name then return .done (mkConst by_ us)
    if let some (raised, state, lo, hi, start, step) := rangeFor? x then
      let zero := lo.nat? == some 0 || lo.rawNatLit? == some 0
      let sub := mkApp4 (mkConst ``HSub.hSub [0,0,0]) nat nat nat (mkApp2 (mkConst ``instHSub [0]) nat (mkConst ``instSubNat))
      let n := if zero then hi else mkApp2 sub hi lo
      -- Under the count's name, the turns left and the state: the body
      -- with `min r n` for `n - i`, and `n - min r n` for any other `i`.
      let body := (mkApp2 (step.liftLooseBVars 0 3) indexHere (.bvar 0)).headBeta
      -- Bind the outer index before entering a nested frame. A deferred
      -- subtraction would otherwise use the inner turn counter.
      let used := body.getUsedConstants
      let body := if used.contains `Adder.Read.indexHere &&
          (!zero || (used.contains ``_root_.ite && (used.contains ``Array.set! || raises env body)) ||
            used.contains ``loopExc || used.contains ``loopId) then
        let idx := if zero then atTurn n least indexHere 0 else
          mkApp2 sub (hi.liftLooseBVars 0 3) (mkApp4 (mkConst ``Min.min [0]) nat least (.bvar 1) (.bvar 2))
        .letE `i nat idx
          (mkApp2 (step.liftLooseBVars 0 4) (.bvar 0) (.bvar 1)).headBeta true
        else atTurn n least body 0
      let turn := Expr.lam `r nat (.lam `s (state.liftLooseBVars 0 2) body .default) .default
      -- A helper returning May PUnit can be polymorphic in the state's
      -- universe. Keep the input universe of the ForIn monad here.
      let u := x.getAppFn.constLevels![2]!
      let loop := if raised.isConstOf ``Id then Lean.mkConst ``loopId [u]
        else mkApp (mkConst ``loopExc [u]) (raised.liftLooseBVars 0 1)
      return .done (.letE `n nat n
        (mkApp4 loop (state.liftLooseBVars 0 1) turn (.bvar 0) (start.liftLooseBVars 0 1)) true)
    return .continue)
  let (oriented, swap) ← liftTermElabM <| orientAdds value
  if oriented == info.value then return none
  let name := countedName c
  unless env.contains name do
    liftCoreM <| addDecl (.defnDecl { info with name, value := oriented })
    if plainFn.hasTag env c then
      elabCommand (← `(attribute [plain_fn] $(mkIdent (`_root_ ++ name))))
    -- Check the two transformations separately so the counting proof
    -- never has to compare a reversed sum by conversion.
    let base := if swap.isSome && value != info.value then name ++ `beforeSwap else name
    if value != info.value then
      if base != name then liftCoreM <| addDecl (.defnDecl { info with name := base, value })
      let lemmas ← subs.toList.toArray.mapM fun (_, by_) =>
        `(Lean.Parser.Tactic.simpLemma| $(mkIdent (`_root_ ++ by_ ++ `same)):term)
      let (new, old) := (mkIdent (`_root_ ++ base), mkIdent (`_root_ ++ c))
      elabCommand (← `(set_option linter.unusedSimpArgs false in
        theorem $(mkIdent (`_root_ ++ base ++ `same)) : @$new = @$old := by
          delta $new $old
          simp only [Adder.forIn_turns, Adder.forIn_id_turns, Adder.forIn_from, Adder.forIn_id_from, Nat.sub_zero, Adder.sub_turn, $lemmas,*]))
    if let some pr := swap then
      let us := info.levelParams.map mkLevelParam
      let ty ← liftTermElabM <| mkEq (mkConst name us) (mkConst c us)
      let proof ← if base == name then pure pr else liftTermElabM <| mkEqTrans pr (mkConst (base ++ `same) us)
      liftCoreM <| addDecl (.thmDecl { name := name ++ `same, levelParams := info.levelParams, type := ty, value := proof })
  modify (·.insert c (some name))
  return some name

register_option adder.deferKernel : Bool := {
  defValue := false
  descr := "In the Lean editor, defer plain_kernel declarations until a command-line build"
}

/-- Defer the whole command in the language server. Never produce a stub
    for a kernel or a source equation that has not been checked. -/
private def deferKernel : CommandElabM Bool := do
  let opts ← getOptions
  unless Elab.inServer.get opts && adder.deferKernel.get opts do return false
  logInfo "Deferred plain_kernel in the editor. Run adder build to check the source equation."
  return true

/-- Declares what the module's header lists for the function `name`, under
    `name` itself or, with `placed`, under `name.placed`: there every
    function is written out where it is called. Says whether the body has
    a function of its own. With `say`, a function that `name` is and the
    theorem that it is (`@name = @say`): the theorems then state that
    function, of the kernel read from `name`. -/
def declare (name : Name) (placed : Bool) (say : Option (Name × Name) := none) (as : Option Name := none)
    (place : Option Name := none) : CommandElabM Bool := do
  let (takesCall, arity, kind) ← liftTermElabM <| signature name
  -- With `place`, under `name.placing.g` for that function `g`, written
  -- out where it is called while each other one is kept.
  let under := match place with
    | some g => as.getD name ++ `placing ++ Name.mkSimple g.getString!
    | none => if placed then as.getD name ++ `placed else as.getD name
  let placing := (place.map fun g => #[mkIdent (`_root_ ++ g)]).getD #[]
  let part (suffix : Name) : Ident := mkIdent (`_root_ ++ under ++ suffix)
  let (fn, cd) := (mkIdent (`_root_ ++ name), mkIdent `cd)
  let args ← (Array.range arity).mapM fun i => `(($cd $(quote (4 + 32 * i))))
  let args := if takesCall then #[(cd : Term)] ++ args else args
  let valueOf (fn : Term) : CommandElabM Term := do
    let call ← `($fn $args*)
    if kind == .number then `([$call]) else pure call
  let value ← valueOf fn
  let (read, expr, link, kernel, checked) := (part `read, part `expr, part `link, part `kernel, part `checked)
  let (body, fns, fits) := (part `body, part `fns, part `fits)
  if kind == .may then
    if place.isSome then
      elabCommand (← `(set_option maxRecDepth 1000000 in
        def $read : Nat × List (Nat × Nat × Adder.Prog) × Adder.Dp := reify_placing% $fn $placing*))
    else if placed then
      elabCommand (← `(set_option maxRecDepth 1000000 in
        def $read : Nat × List (Nat × Nat × Adder.Prog) × Adder.Dp := reify_may_placed% $fn))
    else
      elabCommand (← `(set_option maxRecDepth 1000000 in
        def $read : Nat × List (Nat × Nat × Adder.Prog) × Adder.Dp := reify_may% $fn))
  else if place.isSome then
    elabCommand (← `(set_option maxRecDepth 1000000 in def $read : Nat × Adder.Prog := reify_placing% $fn $placing*))
  else if placed then
    elabCommand (← `(set_option maxRecDepth 1000000 in def $read : Nat × Adder.Prog := reify_placed% $fn))
  else
    elabCommand (← `(set_option maxRecDepth 1000000 in def $read : Nat × Adder.Prog := reify% $fn))
  -- What the reader refuses is said once.
  if (← get).messages.hasErrors then return false
  if kind == .may then
    elabCommand (← `(def $fns : List (Nat × Nat × Adder.Prog) := ($read).2.1))
    elabCommand (← `(def $body : Adder.Dp := ($read).2.2))
    elabCommand (← `(def $expr : Adder.Prog := Adder.Dp.whole $fns $body))
  else
    elabCommand (← `(def $expr : Adder.Prog := ($read).2))
  -- The modulus the reader found, written out from here on.
  let modulus ← liftTermElabM do
    closed Nat (mkProj ``Prod 0 (mkConst (under ++ `read)))
  let m := Syntax.mkNumLit (toString modulus)
  -- The reader refuses what the check would; this says so if it did not.
  let passes ← liftTermElabM do
    closed Bool
      (mkApp2 (mkConst ``Adder.Prog.checked) (mkRawNatLit modulus) (mkConst (under ++ `expr)))
  unless passes do
    throwError "the reader read {name} as a body that does not pass `Prog.checked` (Expr.lean)"
  if adder.checkOnly.get (← getOptions) then return false
  let meaning ← if kind == .outcome then `(Adder.Prog.out) else `(Adder.Prog.den)
  if kind == .may then
    -- The function is its `Dp`, by unfolding; the `Dp` passes; and so it is the body.
    elabCommand (← `(set_option maxRecDepth 1000000 in
      kernel_rfl $link : ∀ $cd : Adder.Call,
        Adder.Dp.run $m $cd $body (Adder.fnsOf $m $cd $fns Adder.noFns) Adder.Trie.nil 0 0 (List Nat)
          (fun outs c => Except.ok (Adder.denOuts $m $cd outs c 0)) = $value))
    if (← get).messages.hasErrors then return false
    elabCommand (← `(set_option maxRecDepth 1000000 in
      theorem $fits : Adder.Dp.fits true $body Adder.Trie.nil [] 0 = true := by decide +kernel))
  else
    elabCommand (← `(set_option maxRecDepth 1000000 in
      kernel_rfl $link : ∀ $cd : Adder.Call, $meaning $m $cd $expr Adder.noFns Adder.Trie.nil 0 0 = $value))
  -- Where the kernel did not finish, that is said once.
  if (← get).messages.hasErrors then return false
  elabCommand (← `(def $kernel : Adder.Kernel.Compiled := Adder.Prog.kernel $m $expr))
  elabCommand (← `(set_option maxRecDepth 1000000 in
    theorem $checked : Adder.Prog.checked $m $expr = true := by decide +kernel))
  let (meant, proved, what) ← if kind == .outcome || kind == .may then pure (← `(Adder.Kernel.Compiled.outcome), ← `(Adder.outcome_plain), part `outcome)
    else pure (← `(Adder.Kernel.Compiled.denote), ← `(Adder.denote_plain), part `denote)
  -- Of a `do` function the theorem says what a call of it does: `Outcome.of`.
  let tied ← if kind == .may then
      `(($proved $m $cd $expr $checked).trans
        ((Adder.run_whole $m $cd $fns $body $fits).symm.trans (congrArg Adder.Outcome.of ($link $cd))))
    else `(($proved $m $cd $expr $checked).trans ($link $cd))
  let outcomeOf (v : Term) : CommandElabM Term := if kind == .may then `(Adder.Outcome.of $v) else pure v
  let value ← outcomeOf value
  match say with
  | none =>
    elabCommand (← `(theorem $what ($cd : Adder.Call) : $meant $kernel $cd = $value :=
      $tied))
  | some (stated, same) =>
    -- The same of the function it is.
    let g := mkIdent `g
    let (said, as_) := (← outcomeOf (← valueOf (mkIdent (`_root_ ++ stated))), ← outcomeOf (← valueOf g))
    elabCommand (← `(theorem $what ($cd : Adder.Call) : $meant $kernel $cd = $said :=
      Eq.mp (congrArg (fun $g => $meant $kernel $cd = $as_) $(mkIdent (`_root_ ++ same)))
        $tied))
  -- A body with a function of its own starts with one.
  liftTermElabM do
    let body ← headForm (mkProj ``Prod 1 (← headForm (mkConst (under ++ `read))))
    if kind == .may then return (← headForm (mkProj ``Prod 0 body)).isAppOf ``List.cons
    return body.isAppOf ``Adder.Prog.fn

/-- Whether `name`, or a function of its user's that it reaches, keeps an
    array: the reader then reads it as an `Ap` (`DoArr.lean`). -/
partial def keepsArrays (name : Name) : CoreM Bool := do
  let env ← getEnv
  let ours (c : Name) : Bool := plainFn.hasTag env c || match env.getModuleIdxFor? c with
    | some i => env.header.moduleNames[i.toNat]! == `Adder.Precompiles || ![`Init, `Std, `Lean, `Adder].contains env.header.moduleNames[i.toNat]!.getRoot
    | none => true
  let rec go (c : Name) (met : Array Name) : Bool × Array Name := Id.run do
    let some (.defnInfo info) := env.find? c | return (false, met)
    let mut met := met
    if plainFn.hasTag env c then
      let mut ty := info.type
      while ty.isForall do
        if ty.bindingDomain!.isAppOf ``Prod then return (true, met)
        ty := ty.bindingBody!
      -- Even a non-throwing View frame returns May. The scalar reader
      -- only accepts pure word results from kept helpers.
      if (ty.isAppOf ``May || ty.isAppOf ``Except) || info.type.getUsedConstants.any (fun t =>
          recordType env t || t == ``Option || t == ``Bool) then return (true, met)
    let guarded := (info.value.find? fun x => x.isAppOfArity ``_root_.ite 5 &&
      (x.find? fun y => (rangeFor? y).isSome).isSome).isSome
    if (info.value.find? fun x => (rangeFor? x).any fun (m, state, lo, hi, _, step) =>
        -- Keep long literal ranges symbolic, including the proof of one turn.
        -- A scalar break still needs the counted reader when the body
        -- calls a kept iterate. Throwing turns select the array reader below.
        ((hi.nat? <|> hi.rawNatLit?).any (· ≥ 64) && !raises env step true) ||
        ((guarded || hi.nat?.isSome || hi.rawNatLit?.isSome) && raises env step) ||
        m.isConstOf ``Id || state.getUsedConstants.contains ``Option || state.getUsedConstants.any (recordType env) ||
        !(lo.nat? == some 0 || lo.rawNatLit? == some 0) || (step.find? fun y => (rangeFor? y).isSome).isSome).isSome then return (true, met)
    for used in info.value.getUsedConstants do
      if used.getPrefix == `Adder.Core || used == ``Prelude.checkedElements || used == ``Prelude.checkedSignedElements ||
          used == ``errorPayload || used == ``Array.replicate || used == ``Array.set! || used == ``Array.size || used == ``arrBytes ||
          used == ``keccakBytes || used == `Adder.Prelude.BytesSlice.keccak || used == `Adder.Prelude.keccakSlice || isPrecompileCall used ||
          used == ``List.toArray || used == ``Array.mk || used == ``Array.mkEmpty then
        return (true, met)
      if met.contains used || !ours used then continue
      met := met.push used
      let (found, more) := go used met
      if found then return (true, more)
      met := more
    return (false, met)
  return (go name #[name]).1

/-- Interpret just the next frame against the already checked prefix. -/
def extendTable (μ : Nat) (cd : Call) (F : AFns) (i : Nat) (entry : List Bool × Ap) : AFns :=
  afnsOf μ cd [entry] i F

theorem extendRun (μ : Nat) (cd : Call) (F : AFns) (i : Nat) (entry : List Bool × Ap)
    (ks : List Bool) (ws : List Nat) (as_ : List (Array Nat)) :
    extendTable μ cd F i entry i ks ws as_ =
      entry.2.run μ cd F (bindL entry.1 0 ws as_ (.nil, .nil)).1
        (bindL entry.1 0 ws as_ (.nil, .nil)).2 0 (StK ks)
        (fun vals c ac => .ok (packV μ cd ks vals c ac 0)) := by
  cases entry
  simp only [extendTable, afnsOf, Nat.beq_refl, Bool.cond_true]

def sourceTable (F : AFns) (i : Nat) (rk : List Bool)
    (f : List Nat → List (Array Nat) → May (StK rk)) : AFns :=
  fun j ks ws as_ =>
    if j = i then
      if h : rk = ks then h ▸ f ws as_ else F j ks ws as_
    else F j ks ws as_

theorem sourceTable_eq (F : AFns) (i : Nat) (rk : List Bool)
    (f : List Nat → List (Array Nat) → May (StK rk))
    (hf : ∀ ws as_, F i rk ws as_ = f ws as_) : sourceTable F i rk f = F := by
  funext j ks ws as_
  unfold sourceTable
  split
  · subst j
    split
    · subst ks
      exact (hf ws as_).symm
    · rfl
  · rfl

theorem nextFrame (μ : Nat) (cd : Call) (i : Nat) (F G H : AFns)
    (xs : List (List Bool × Ap)) (x : List Bool × Ap) (ys : List (List Bool × Ap))
    (he : xs = x :: ys) (hg : G = extendTable μ cd F i x)
    (hf : afnsOf μ cd xs i F = H) : afnsOf μ cd ys (i+1) G = H := by
  subst xs G
  cases x
  exact hf

def takeArg {α : Type} (ws : List Nat) (k : Nat → List Nat → α) : α :=
  match ws with
  | [] => k 0 []
  | x :: xs => k x xs

theorem takeArg_eq {α : Type} (ws : List Nat) (k : Nat → List Nat → α) :
    takeArg ws k = k (nth ws 0) ws.tail := by cases ws <;> rfl

def padArgs : List Bool → List Nat → List Nat
  | [], _ => []
  | true :: ks, ws => padArgs ks ws
  | false :: ks, ws => nth ws 0 :: padArgs ks ws.tail

theorem bindL_pad (pk : List Bool) (ws : List Nat) (as_ : List (Array Nat)) (i : Nat) (p : Trie Nat × Trie (Array Nat)) :
    bindL pk i (padArgs pk ws) as_ p = bindL pk i ws as_ p := by
  induction pk generalizing ws as_ i p with
  | nil => rfl
  | cons k ks ih =>
    cases k
    · rw [bindL_word, bindL_word ks i ws, padArgs]
      exact ih _ _ _ _
    · simp only [bindL,padArgs,ih]

-- A caller may request any result mask, even one unrelated to the frame's
-- signature. Compare both projections before unpacking that symbolic mask.
private def projectVals (μ : Nat) (cd : Call) (vs : List Val) (w : Trie Nat) (a : Trie (Array Nat)) :=
  vs.map fun v => (v.wd μ cd w 0, v.ad a)

private def unpackVals : (ks : List Bool) → List (Nat × Array Nat) → StK ks
  | [], _ => ()
  | [true], vs => (vs.headD (0,#[])).2
  | [false], vs => (vs.headD (0,#[])).1
  | true :: k :: ks, vs => ((vs.headD (0,#[])).2, unpackVals (k :: ks) vs.tail)
  | false :: k :: ks, vs => ((vs.headD (0,#[])).1, unpackVals (k :: ks) vs.tail)

private theorem unpack_project (μ : Nat) (cd : Call) (vs : List Val) (w : Trie Nat)
    (a : Trie (Array Nat)) (ks : List Bool) :
    unpackVals ks (projectVals μ cd vs w a) = packV μ cd ks vs w a 0 := by
  induction ks generalizing vs with
  | nil => rfl
  | cons k ks ih =>
    cases ks with
    | nil => cases k <;> cases vs <;> rfl
    | cons k' ks =>
      cases k <;> cases vs <;> first | exact congrArg (Prod.mk _) (ih []) | exact congrArg (Prod.mk _) (ih _)

/-- Frame equality is parametric in the preceding functions and the result
    kinds requested by a caller. Pad missing words so bindL reduces even
    for a symbolic argument list. -/
theorem scheduleCons (μ : Nat) (cd : Call) (pk : List Bool) (a b : Ap)
    (xs ys : List (List Bool × Ap))
    (head : ∀ (F : AFns) ws ars,
      a.run μ cd F (bindL pk 0 (padArgs pk ws) ars (.nil,.nil)).1
        (bindL pk 0 (padArgs pk ws) ars (.nil,.nil)).2 0 (List (Nat × Array Nat))
        (fun vs w ar => .ok (projectVals μ cd vs w ar)) =
      b.run μ cd F (bindL pk 0 (padArgs pk ws) ars (.nil,.nil)).1
        (bindL pk 0 (padArgs pk ws) ars (.nil,.nil)).2 0 (List (Nat × Array Nat))
        (fun vs w ar => .ok (projectVals μ cd vs w ar)))
    (tail : afnsOf μ cd xs = afnsOf μ cd ys) :
    afnsOf μ cd ((pk,a)::xs) = afnsOf μ cd ((pk,b)::ys) := by
  funext i F
  simp only [bindL_pad] at head
  rw [afnsOf, afnsOf, tail]
  congr 1
  funext j ks ws ars
  have h := congrArg (fun x => Except.bind x (fun vs => Except.ok (unpackVals ks vs))) (head F ws ars)
  rw [afterRun, afterRun] at h
  simp only [Except.bind, unpack_project] at h
  rw [h]

private partial def scheduleFrames (m cd xs ys : Expr) : MetaM Expr := do
  if xs == ys then return ← mkEqRefl (mkApp3 (mkConst ``afnsOf) m cd xs)
  let a := xs.getArg! 1
  let b := ys.getArg! 1
  let rule := mkAppN (mkConst ``scheduleCons) #[m,cd,a.getArg! 2,a.appArg!,b.appArg!,xs.appArg!,ys.appArg!]
  let head ← forallTelescope (← inferType rule).bindingDomain! fun vs eq => do
    let some (_,l,r) := eq.eq? | throwError "expected frame equation"
    mkLambdaFVars vs (← scheduleProof l r)
  return mkApp2 rule head (← scheduleFrames m cd xs.appArg! ys.appArg!)

elab "schedule_frames% " : term <= expected => do
  let some (_,l,r) := expected.eq? | throwError "expected function table equality"
  let h ← scheduleFrames (l.getArg! 0) (l.getArg! 1) (← headForm (l.getArg! 2)) (← headForm (r.getArg! 2))
  return h

theorem extend_eq (μ : Nat) (cd : Call) (i : Nat) (F : AFns) (entry : List Bool × Ap)
    (rk : List Bool) (f : List Nat → List (Array Nat) → May (StK rk))
    (pack : List Nat → List Nat) (he : pack = padArgs entry.1)
    (hf : ∀ ws as_, extendTable μ cd F i entry i rk (pack ws) as_ = f ws as_) :
    sourceTable (extendTable μ cd F i entry) i rk f = extendTable μ cd F i entry := by
  subst pack
  apply sourceTable_eq
  intro ws as_
  rw [← hf]
  cases entry
  simp only [extendTable,afnsOf,Nat.beq_refl,Bool.cond_true,bindL_pad]

private partial def expandSources (e : Expr) : MetaM (Expr × Array Name) := do
  if e.isConstOf ``noAFns then return (e, #[])
  let some x ← unfoldDefinition? e | return (e, #[])
  if x.isAppOfArity ``sourceTable 4 then
    let (prev,names) ← expandSources (x.getArg! 0)
    let env ← getEnv
    let helpers := x.appArg!.getUsedConstants.filter fun c => plainFn.hasTag env c
    return (mkAppN x.getAppFn (x.getAppArgs.set! 0 prev), names ++ helpers)
  if x.isAppOfArity ``extendTable 5 then
    let (prev,names) ← expandSources (x.getArg! 2)
    return (mkAppN x.getAppFn (x.getAppArgs.set! 2 prev), names)
  return (e,#[])

private partial def exposeHelpers (env : Environment) (cs : Array Name) (e : Expr) : Expr :=
  e.replace fun x => do
    let c ← x.constName?
    _root_.guard (!cs.contains c && !ofLean env c && !(`Adder).isPrefixOf c)
    let .defnInfo d ← env.find? c | none
    _root_.guard (d.levelParams.isEmpty && !d.value.getUsedConstants.contains c)
    let v := exposeHelpers env cs d.value
    _root_.guard (v.getUsedConstants.any cs.contains)
    some v

-- For a scalar table, check the lookup with the selected program
-- abstracted. Otherwise kernel conversion can evaluate its entire loop.
private def scalarLookup (lhs : Expr) : MetaM (Option Expr) := do
  let args := lhs.getAppArgs
  let fn ← expandFrame (mkAppN lhs.getAppFn (args.extract 0 (args.size - 4)))
  let some table := fn.find? (·.isAppOfArity ``afnsOf 5) | return none
  let fs := table.getArg! 2
  let some (ty, entries) := (← headForm fs).listLit? | return none
  let i ← closed Nat args[args.size - 4]!
  let some entry := entries[i]? | return none
  withLocalDeclD `program (mkConst ``Ap) fun p => do
    let xs ← mkListLit ty (entries.set i (mkApp entry.appFn! p))
    let table' := fn.replace fun e => if e == fs then some xs else none
    let call := mkAppN table' (args.extract (args.size - 4) args.size)
    let run ← withCanUnfoldPred (fun _ c => pure (c.name != ``Ap.run)) (headForm call)
    let h ← cutLink (← mkEq call run) (← mkEqRefl run)
    return some (h.replaceFVar p entry.appArg!)

-- Expose the selected table entry and the helper being proved. Keep
-- earlier helpers opaque and stop before evaluating a literal loop.
private def linkFrame (lhs src : Expr) (caller : Name := .anonymous) : MetaM Expr := do
  let env ← getEnv
  if (src.find? fun e => e.isApp && e.getAppFn.isFVar).isSome ||
      usesOp env src (fun n => n.getPrefix == `Adder.Core || [``loopExc, ``loopId, ``_root_.ite, ``Bind.bind, ``Except.bind].contains n) then
    -- Expose the table lookup by its equation. A direct comparison
    -- against Ap.run can evaluate the loop before unfolding the table.
    let lookup ← if lhs.isAppOfArity ``extendTable 9 then
        pure (some (mkAppN (mkConst ``extendRun) (lhs.getAppArgs.eraseIdx! 5)))
      else scalarLookup lhs
    let run ← match lookup with
      | some h => pure (← inferType h).appArg!
      | none => withCanUnfoldPred (fun _ c => pure (c.name != ``Ap.run)) (headForm lhs)
    if run.isAppOfArity ``Ap.run 9 then
      let ok := src.isAppOf ``Except.ok
      let fn := if ok then src.appArg! else src
      let body := (← unfoldDefinition? fn).getD fn
      let pr ← linkId run (if ok then mkApp src.appFn! body else body) caller
      if let some h := lookup then return ← mkEqTrans h pr
      return pr
  if usesOp env src isPrecompileCall then return ← inlineLink src (mkRawNatLit 0) caller
  mkEqRefl src

elab "frame_body " n:ident caller:str " : " t:term : command => do
  let (type, value) ← liftTermElabM do
    let type ← instantiateMVars (← elabType t)
    forallTelescope type fun ys eq => do
      let some (_,lhs,rhs) := eq.eq? | throwError "expected frame equation"
      let top := lhs.isAppOf ``Ap.run
      let (f,cs) ← expandSources (if top then lhs.getArg! 2 else mkApp lhs.getAppFn (lhs.getArg! 0))
      let l := if top then mkAppN lhs.getAppFn (lhs.getAppArgs.set! 2 f)
               else mkAppN f (lhs.getAppArgs.extract 1 lhs.getAppNumArgs)
      -- Leave selected leaves concrete on both sides of this equation.
      -- Their other callers may still use the shared source table entry.
      let opts ← getOptions
      let caller := caller.getString.toName
      let cs := cs.filter fun c => !expandAt opts c none caller
      let r := exposeHelpers (← getEnv) cs rhs
      let params := cs.map fun c => (c,fun _ => return (← getConstInfo c).type)
      withLocalDeclsD params fun xs => do
        let sub := fun (e : Expr) => e.replace fun t => do
          let c ← t.constName?
          xs[cs.idxOf c]?
        -- Precompile matches and binds around failures need the same
        -- conversion as kernel_rfl, after abstracting earlier frames.
        let src := sub r
        let pr ← if top then linkId (sub l) src caller else linkFrame (sub l) src caller
        let h ← cutLink (← mkEq (sub l) src) pr
        return (type, ← mkLambdaFVars ys (h.replaceFVars xs (cs.map (mkConst ·))))
  if let some e ← liftCoreM <| addWithin (.thmDecl { name := (← getCurrNamespace) ++ n.getId, levelParams := [], type, value }) then throw e

theorem frame_eq (F : AFns) (i : Nat) (f : List Nat → May Nat)
    (hf : ∀ ws as_, F i [false] ws as_ = f ws) : frame F i f = F := by
  funext j ks ws as_
  unfold frame
  split
  · rename_i he
    cases Nat.eq_of_beq_eq_true he
    cases ks with
    | nil => rfl
    | cons k ks =>
      cases k <;> cases ks <;> first | rfl | exact (hf ws as_).symm
  · rfl

private def finishFrame (g : MVarId) : MetaM Unit := g.withContext do
  let some (_,lhs,rhs) := (← g.getType).eq? | throwError "expected frame equation"
  g.assign (← linkFrame lhs (← headForm rhs))

private def closeFrame (g : MVarId) (ws : FVarId) : Nat → MetaM Unit
  | 0 => finishFrame g
  | k+1 => g.withContext do
    for sub in ← g.cases ws do
      if sub.fields.isEmpty then finishFrame sub.mvarId
      else closeFrame sub.mvarId sub.fields.back!.fvarId! k

elab "frame_refl " arity:num : tactic => do
  let (xs,g) ← (← Tactic.getMainGoal).introN 2
  closeFrame g xs[0]! arity.getNat
  Tactic.replaceMainGoal []

-- Diagnostic replay only. Count source operations in execution order so
-- the project driver can attach the original spelling and location even
-- when no graph was emitted. The kernel still checks Ap.checked itself.
private def boundName : E → String
  | .var i => s!"variable #{i}"
  | .num n => toString n
  | .arg i => s!"argument #{i}"
  | _ => "computed expression"

private def explainBody (scope : String) (masks : Array (List Bool)) (p : Ap) (top : Bool)
    (B : Trie Nat) (tp : Nat) : StateT (Nat × Nat) (Except String) (List Bool × Bool) := do
  match p with
  | .ret vs => return (fitMask B vs, false)
  | .word d o rest =>
    if let .nat op x y := o then
      unless natOk op false x y B [] do
        let kind := match op with | .add => "wadd" | .mul => "wmul" | .sub => "wsub"
        throw s!"[adder-site {scope} {kind} local] {scope}: unbounded Nat arithmetic at variable #{d}. How to fix: use wrapping word arithmetic (open Adder.Prelude) or bound the operands first."
    explainBody scope masks rest top (bput B d (o.hi B)) (d+1)
  | .arr _ op rest =>
    if let .anew len _ := op then
      let i ← modifyGet fun (a,l) => (a, (a+1,l))
      unless hiBelow B len do
        throw s!"[adder-site {scope} anew {i}] anew length ({boundName len}) is not known below 2^256. How to fix: bind the length as n and write `require! n < 4096` before `let mut a := zeros n` outside branches."
    explainBody scope masks rest top B tp
  | .req alt c _ _ rest =>
    let B := if top then learnB (if alt then .not c else c) B tp else B
    let (m, _) ← explainBody scope masks rest top B tp
    return (m, true)
  | .join _ a b ks d rest =>
    let (ma, fa) ← explainBody scope masks a false B tp
    let (mb, fb) ← explainBody scope masks b false B tp
    let (m, f) ← explainBody scope masks rest top (withFit (List.zipWith (· && ·) ma mb) ks d B) (d + ks.length)
    return (m, fa || fb || f)
  | .loop count ks init cw wc ca body d rest =>
    let i ← modifyGet fun (a,l) => (l, (a,l+1))
    let site := s!"[adder-site {scope} loop {i}] for loop ({boundName count})"
    if wc && !hiBelow B count then
      throw s!"{site} needs a count below 2^256. How to fix: write `require! n < 4096` before `for j in [0:n] do` outside branches."
    let cws := cwAll count cw wc
    let on := fitLoop ks init body B cws
    let (_, fails) ← explainBody scope masks body true (captureB B cws ks.length (withFit on ks 0 .nil))
      (ks.length + cws.length + ca.length)
    if fails && !top then
      throw s!"{site} still has a guarded failure after scheduling."
    let (m, f) ← explainBody scope masks rest top (withFit on ks d B) (d + ks.length)
    return (m, fails || f)
  | .call g _ ks d rest =>
    explainBody scope masks rest top (withFit (masks[g]?.getD []) ks d B) (d + ks.length)

/-- Explain a rejected body without changing the acceptance predicate. -/
def explainApFailure (fns : List (List Bool × Ap)) (p : Ap) : String := Id.run do
  let mut masks := #[]
  for (pk, body) in fns do
    match (explainBody s!"frame{masks.size}" masks body true (fitBind pk 0 .nil (List.replicate (nF pk) true)) pk.length).run' (0,0) with
    | .error msg => return msg
    | .ok (m,_) => masks := masks.push m
  match (explainBody "entry" masks p true .nil 0).run' (0,0) with
  | .error msg => return msg
  | .ok _ => return "Unsupported array body. How to fix: use word operations in arrays and return only words."

private def failureChars (fns : List (List Bool × Ap)) (p : Ap) : List Nat :=
  (explainApFailure fns p).toList.map Char.toNat

/-- Rewrite the frame table before applying it. Unifying runs of two
    different tables can evaluate the entire entry during elaboration. -/
theorem linkScheduled (m : Nat) (cd : Call) (body : Ap) (fns rawFns : List (List Bool × Ap))
    (v : May (List Nat)) (h : afnsOf m cd fns = afnsOf m cd rawFns)
    (link : Ap.run m cd (afnsOf m cd rawFns 0 noAFns) body .nil .nil 0 (List Nat)
      (fun vals c _ => .ok (wds m cd vals c 0)) = v) :
    Ap.run m cd (afnsOf m cd fns 0 noAFns) body .nil .nil 0 (List Nat)
      (fun vals c _ => .ok (wds m cd vals c 0)) = v := by
  rw [h, link]

/-- Declares, for a function `name` that keeps arrays, what the module's
    header lists of one, under `as` where given: `read`, `fns`, `body`,
    `link`, `kernel`, `checked` and `outcome`. With `say`, a function
    that `name` is and the theorem that it is: `outcome` states that one. -/
def declareArr (name : Name) (say : Option (Name × Name) := none) (as : Option Name := none) : CommandElabM Unit := do
  let (takesCall, arity, kind) ← liftTermElabM <| signature name
  let shown := as.getD name
  unless kind == .may do
    throwError "the reader cannot read {shown}: a function that keeps arrays returns `May (List Nat)`"
  let part (suffix : Name) : Ident := mkIdent (`_root_ ++ shown ++ suffix)
  let (fn, cd) := (mkIdent (`_root_ ++ name), mkIdent `cd)
  let args ← (Array.range arity).mapM fun i => `(($cd $(quote (4 + 32 * i))))
  let args := if takesCall then #[(cd : Term)] ++ args else args
  let value ← `($fn $args*)
  let (read, link, kernel, checked, body, fns) :=
    (part `read, part `link, part `kernel, part `checked, part `body, part `fns)
  elabCommand (← `(set_option maxRecDepth 1000000 in
    def $read : Nat × List (List Bool × Adder.Ap) × Adder.Ap := reify_arr% $fn))
  if (← get).messages.hasErrors then return
  let rawFns := part `rawFns
  let raw := part `raw
  let plan := part `plan
  elabCommand (← `(def $rawFns : List (List Bool × Adder.Ap) := ($read).2.1))
  elabCommand (← `(def $raw : Adder.Ap := ($read).2.2))
  let candidate ← liftTermElabM do
    let x := (← getConstInfo (shown ++ `read)).value!.appArg!
    return (x.find? fun p => p.isAppOfArity ``Ap.join 6 || (localBuffer p).isSome).isSome
  if candidate then elabCommand (← `(set_option maxRecDepth 1000000 in
    def $plan : List (List Bool × Adder.Ap) × Adder.Ap := scheduled% $fn))
  if (← get).messages.hasErrors then return
  let (framesChanged,changed) ← liftTermElabM do
    unless candidate do return (false,false)
    let x := (← getConstInfo (shown ++ `read)).value!.appArg!
    let y := (← getConstInfo (shown ++ `plan)).value!
    return (x.getArg! 2 != y.getArg! 2, x.appArg! != y.appArg!)
  if framesChanged then elabCommand (← `(def $fns := ($plan).1))
  else elabCommand (← `(def $fns := $rawFns))
  if changed then elabCommand (← `(def $body := ($plan).2))
  else elabCommand (← `(def $body := $raw))
  let modulus ← liftTermElabM do
    closed Nat (mkProj ``Prod 0 (mkConst (shown ++ `read)))
  let m := Syntax.mkNumLit (toString modulus)
  let actual ← `((Adder.afnsOf $m $cd $rawFns 0 Adder.noAFns))
  let mut impl := actual
  let mut eqImpl ← `(rfl)
  if adder.scalarFrames.get (← getOptions) && !adder.checkOnly.get (← getOptions) then
    let (_,frames,_) ← liftTermElabM <| readWithFrames name (arr := true)
    if adder.closedFrames.get (← getOptions) then
      impl ← `(Adder.noAFns)
      for i in [:frames.size] do
        let (c,pk,rk,_) := frames[i]!
        let index := quote i
        let base := part (Name.mkSimple s!"prefix{i}")
        let sym := part (Name.mkSimple s!"source{i}")
        let lemma := part (Name.mkSimple s!"prefixEq{i}")
        elabCommand (← `(noncomputable def $base ($cd : Adder.Call) : Adder.AFns :=
          Adder.Read.extendTable $m $cd $impl $index (List.getD $rawFns $index ([], .ret []))))
        let prev := impl
        let next ← `(($base $cd))
        let (takes,may) ← liftTermElabM <| forallTelescope (← getConstInfo c).type fun xs t => do
          let kinds ← xs.mapM fun x => do pure ((← headForm (← inferType x)).isConstOf ``Call)
          return (kinds, (← headForm t).isAppOf ``Except)
        let mut eq ← `(rfl)
        impl := next
        let raw ← liftTermElabM do
          let ty := (← getConstInfo c).type
          let env ← getEnv
          return !ty.getUsedConstants.any (fun t => recordType env t || t == ``Option || t == ``Bool)
        if raw && (takes.filter (!·)).size == pk.size then
          let helper := mkIdent (`_root_ ++ c)
          let ws := mkIdent `ws
          let arrays := mkIdent `arrays
          let mut args := #[]
          let mut j := 0
          let mut ar ← `(($arrays : List (Array Nat)))
          let mut words := #[]
          let mut supplied := #[]
          let mut reads ← `(($ws : List Nat))
          let mut applied := #[]
          for isCall in takes do
            if isCall then
              args := args.push (cd : Term)
              applied := applied.push (cd : Term)
            else
              if pk[j]! then
                args := args.push (← `(Adder.ahd $ar))
                applied := applied.push (← `(Adder.ahd $ar))
                ar ← `(List.tail $ar)
              else
                let param := mkIdent (Name.mkSimple s!"arg{j}")
                words := words.push param
                let w ← `(Adder.nth $reads 0)
                applied := applied.push w
                supplied := supplied.push w
                reads ← `(List.tail $reads)
                args := args.push (param : Term)
              j := j+1
          let mut acc ← `(($helper $args*))
          unless may do acc ← `(Except.ok $acc)
          let mut val ← `(($helper $applied*))
          unless may do val ← `(Except.ok $val)
          let v ← `((fun $ws $arrays => $val))
          let mut matchArgs := acc
          for a in words.reverse do
            matchArgs ← `((Adder.Read.takeArg $ws (fun $a $ws => $matchArgs)))
          let matched ← `((fun $ws $arrays => $matchArgs))
          let result := quote rk.toList
          let entry ← `((List.getD $rawFns $index ([], .ret [])))
          elabCommand (← `(noncomputable def $sym ($cd : Adder.Call) : Adder.AFns :=
            Adder.Read.sourceTable $next $index $result $matched))
          let check := part (Name.mkSimple s!"bodyEq{i}")
          let mut packed ← `(([] : List Nat))
          for arg in words.reverse do packed ← `(($arg :: $packed))
          elabCommand (← `(frame_body $check $(quote c.toString) : ∀ ($cd : Adder.Call) $[($words : Nat)]* ($arrays : List (Array Nat)),
              $next $index $result $packed $arrays = $acc))
          if (← get).messages.hasErrors then return
          let mut norm ← `(([] : List Nat))
          for a in supplied.reverse do norm ← `(($a :: $norm))
          elabCommand (← `(theorem $lemma ($cd : Adder.Call) : $sym $cd = $next := by
            unfold $sym
            try simp only [Adder.StK, Adder.Ty, Adder.Read.takeArg_eq]
            exact Adder.Read.extend_eq $m $cd $index $prev $entry $result $v (fun $ws => $norm) rfl (fun $ws $arrays => $check $cd $supplied* $arrays)))
          if (← get).messages.hasErrors then return
          impl ← `(($sym $cd))
          eq ← `(($lemma $cd))
        let step := part (Name.mkSimple s!"step{i}")
        let tail := quote (i+1)
        elabCommand (← `(theorem $step ($cd : Adder.Call) :
            Adder.afnsOf $m $cd (List.drop $tail $rawFns) $tail $impl = $actual :=
          Adder.Read.nextFrame $m $cd $index $prev $impl $actual (List.drop $index $rawFns)
            (List.getD $rawFns $index ([], .ret [])) (List.drop $tail $rawFns) rfl $eq $eqImpl))
        if (← get).messages.hasErrors then return
        eqImpl ← `(($step $cd))
    else
      for i in [:frames.size] do
        let (c,pk,rk,_) := frames[i]!
        if pk.contains true || rk != #[false] || !(← getEnv).contains c then continue
        let ok ← liftTermElabM <| forallTelescope (← getConstInfo c).type fun xs t =>
          pure (xs.size == pk.size && t.isConstOf ``Nat)
        unless ok do continue
        let helper := mkIdent (`_root_ ++ c)
        let ws := mkIdent `ws
        let terms := (Array.range pk.size).map fun k => mkIdent (Name.mkSimple s!"arg{k}")
        let mut acc ← `((Except.ok ($helper $terms*)))
        for a in terms.reverse do
          acc ← `((Adder.Read.withArg $ws (fun $a $ws => $acc)))
        let v ← `((fun $ws : List Nat => $acc))
        let index := quote i
        let sym := part (Name.mkSimple s!"frame{i}")
        let lemma := part (Name.mkSimple s!"frameEq{i}")
        elabCommand (← `(noncomputable def $sym ($cd : Adder.Call) : Adder.AFns := Adder.Read.frame $impl $index $v))
        let arity := Syntax.mkNumLit (toString pk.size)
        elabCommand (← `(theorem $lemma ($cd : Adder.Call) : $sym $cd = $actual := by
          exact (Adder.Read.frame_eq $impl $index $v (by frame_refl $arity)).trans $eqImpl))
        if (← get).messages.hasErrors then return
        impl ← `(($sym $cd))
        eqImpl ← `(($lemma $cd))
  -- What the compiler of `DoArr.lean` refuses, said once.
  let passes ← liftTermElabM do
    closed Bool
      (mkApp2 (mkConst ``Adder.Ap.checked) (mkConst (shown ++ `fns)) (mkConst (shown ++ `body)))
  unless passes do
    let why ← liftTermElabM do
      let chars := mkApp2 (mkConst ``failureChars) (mkConst (shown ++ `fns)) (mkConst (shown ++ `body))
      -- A computed diagnostic can exceed the default depth while reducing UTF-8.
      let codes ← withAtLeastMaxRecDepth 65536 (closed (List Nat) chars)
      return String.ofList (codes.map Char.ofNat)
    -- Use the same frame order as reify_arr%. Only re-read on refusal.
    let (_, frames, _) ← liftTermElabM <| readWithFrames name (arr := true)
    let names := String.intercalate " " (frames.toList.map fun f => f.1.toString)
    let context := if names.isEmpty then "" else s!" [adder-frames {names}]"
    throwError "Ap.checked refused {shown}. {why}{context}"
  if adder.checkOnly.get (← getOptions) then return
  elabCommand (← `(def $kernel : Adder.Kernel.Compiled := Adder.Ap.kernel $m $fns $body))
  elabCommand (← `(set_option maxRecDepth 1000000 in
    theorem $checked : Adder.Ap.checked $fns $body = true := by decide +kernel))
  let budget := maxHeartbeats.get (← getOptions)
  let linkBudget := Syntax.mkNumLit (toString (max budget 5000000))
  if adder.closedFrames.get (← getOptions) then
    elabCommand (← `(set_option maxRecDepth 1000000 in
      set_option maxHeartbeats $linkBudget in frame_body $link "" : ∀ $cd : Adder.Call,
        Adder.Ap.run $m $cd $impl $raw Adder.Trie.nil Adder.Trie.nil 0 (List Nat)
          (fun vals c _ => Except.ok (Adder.wds $m $cd vals c 0)) = $value))
  else
    elabCommand (← `(set_option maxRecDepth 1000000 in
      set_option maxHeartbeats $linkBudget in kernel_rfl $link : ∀ $cd : Adder.Call,
        Adder.Ap.run $m $cd $impl $raw Adder.Trie.nil Adder.Trie.nil 0 (List Nat)
          (fun vals c _ => Except.ok (Adder.wds $m $cd vals c 0)) = $value))
  if (← get).messages.hasErrors then return
  let eq := part `scheduled
  if changed then
    let scheduleBudget := Syntax.mkNumLit (toString (max budget 20000000))
    elabCommand (← `(set_option maxHeartbeats $scheduleBudget in set_option maxRecDepth 1000000 in
      schedule_eq $eq : ∀ $cd : Adder.Call,
        Adder.Ap.run $m $cd (Adder.afnsOf $m $cd $rawFns 0 Adder.noAFns) $body Adder.Trie.nil Adder.Trie.nil 0 (List Nat)
          (fun vals c _ => Except.ok (Adder.wds $m $cd vals c 0)) =
        Adder.Ap.run $m $cd (Adder.afnsOf $m $cd $rawFns 0 Adder.noAFns) $raw Adder.Trie.nil Adder.Trie.nil 0 (List Nat)
          (fun vals c _ => Except.ok (Adder.wds $m $cd vals c 0))))
  if (← get).messages.hasErrors then return
  let linked ← if impl == actual then `(($link $cd)) else
    `((Eq.trans (congrArg (fun F => Adder.Ap.run $m $cd F $raw Adder.Trie.nil Adder.Trie.nil 0 (List Nat)
        (fun vals c _ => Except.ok (Adder.wds $m $cd vals c 0))) (Eq.symm $eqImpl)) ($link $cd)))
  let same ← if changed then `(($eq $cd).trans $linked) else pure linked
  let same ← if framesChanged then do
      let tables := part `scheduledFrames
      elabCommand (← `(set_option maxHeartbeats 20000000 in set_option maxRecDepth 1000000 in
        theorem $tables ($cd : Adder.Call) : Adder.afnsOf $m $cd $fns = Adder.afnsOf $m $cd $rawFns :=
          schedule_frames%))
      `((Adder.Read.linkScheduled $m $cd $body $fns $rawFns $value ($tables $cd) $same))
    else pure same
  if (← get).messages.hasErrors then return
  let tied ← `((Adder.arr_plain $m $cd $fns $body $checked).trans (congrArg Adder.Outcome.of $same))
  let what := part `outcome
  match say with
  | none =>
    elabCommand (← `(theorem $what ($cd : Adder.Call) :
      Adder.Kernel.Compiled.outcome $kernel $cd = Adder.Outcome.of $value := $tied))
  | some (stated, same) =>
    let g := mkIdent `g
    elabCommand (← `(theorem $what ($cd : Adder.Call) :
        Adder.Kernel.Compiled.outcome $kernel $cd = Adder.Outcome.of ($(mkIdent (`_root_ ++ stated)) $args*) :=
      Eq.mp (congrArg (fun $g => Adder.Kernel.Compiled.outcome $kernel $cd = Adder.Outcome.of ($g $args*))
        $(mkIdent (`_root_ ++ same))) $tied))

/-- `declareArr`, of the function with each `for` as `loopExc`: under
    `name` still, and stating `name`. -/
def declareArrFor (name : Name) : CommandElabM Unit := do
  match ← (counted name).run' {} with
  | some c => declareArr c (some (name, c ++ `same)) (some name)
  | none => declareArr name

/-- `declare`, of the function with each `for` as `loopExc` where it has
    one: under `name` still, and stating `name`. -/
def declareFor (name : Name) (placed : Bool) (place : Option Name := none) : CommandElabM Bool := do
  match ← (counted name).run' {} with
  | some c => declare c placed (some (name, c ++ `same)) (some name) place
  | none => declare name placed none none place

/-- The functions marked `plain_fn` that `name` reaches, in the order they
    are met: through the definitions it names that are no part of Lean or
    of this library, which the reader would follow. -/
partial def keptBelow (name : Name) : CoreM (Array Name) := do
  let env ← getEnv
  let ours (c : Name) : Bool := plainFn.hasTag env c || match env.getModuleIdxFor? c with
    | some i => ![`Init, `Std, `Lean, `Adder].contains env.header.moduleNames[i.toNat]!.getRoot
    | none => true
  let rec go (c : Name) (seen : Array Name × Array Name) : Array Name × Array Name := Id.run do
    let mut (met, kept) := seen
    let some (.defnInfo info) := env.find? c | return seen
    for used in info.value.getUsedConstants do
      if met.contains used || !ours used then continue
      met := met.push used
      if plainFn.hasTag env used then kept := kept.push used
      (met, kept) := go used (met, kept)
    return (met, kept)
  return (go name (#[name], #[])).2

/-- The name of `c` with each function whose count has a bound taken by
    cases of the count; and of such a function by cases to `n`, which is
    another for each bound. -/
def uptoName (c : Name) : Name := c ++ `upto
def uptoCasesName (g : Name) (n : Nat) : Name := g ++ Name.mkSimple s!"upto{n}"

/-- A count of more than this is not taken by cases. -/
def uptoMost : Nat := 8

/-- Closes `e ≤ N` where `bound` shows it: what discharges the condition
    of a function taken by cases, at each place it is called. -/
elab "plain_bound" : tactic => Lean.Elab.Tactic.withMainContext do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let type ← instantiateMVars (← goal.getType)
  unless type.isAppOfArity ``LE.le 4 do throwError "plain_bound: no bound to show"
  let (e, n) := (type.appFn!.appArg!, type.appArg!)
  let some (_, b, h) ← bound e | throwError "plain_bound: {e} has no bound the reader knows"
  let within ← mkAppM ``LE.le #[b, n]
  unless (← limited .default (whnfD (← mkDecide within))).isConstOf ``Bool.true do
    throwError "plain_bound: {e} is at most {b}, which is not shown to be at most {n}"
  goal.assign (← mkAppM ``Nat.le_trans #[h, ← mkDecideProof within])

-- Count distinct applications without counting each curried argument
-- as another call. Large literals are expensive even in a short body.
private structure FrameStats where
  size : Nat := 0
  calls : NameMap Nat := {}
  wide : Bool := false
  deriving Inhabited

private def frameStats (body : Expr) : CoreM FrameStats := do
  let stats ← IO.mkRef ({} : FrameStats)
  body.forEach fun e => do
    if let .lit (.natVal v) := e then
      if v ≥ 2^128 then stats.modify fun s => { s with wide := true }
    if e.isApp then
      if let .const c _ := e.appFn! then
        stats.modify fun s =>
          { s with size := s.size + 1
                   calls := s.calls.insert c ((s.calls.find? c).getD 0 + 1) }
  return ← stats.get

private def frameSignature (type : Expr) : MetaM Bool := do
  unless type.isForall || type.isAppOf ``Surface.View do return false
  forallTelescope type fun xs result => do
    try
      for x in xs do
        let t ← headForm (← inferType x)
        if t.isForall || t.hasFVar then return false
        unless t.isConstOf ``Call || isContext t do discard <| kindsOf t
      let result := if result.isAppOf ``Surface.View then result.appArg! else result
      let t ← headForm result
      if t.isForall || t.hasFVar then return false
      if t.isAppOfArity ``Except 2 then
        unless ← sameTerm (t.getArg! 0) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) do return false
      let fields ← kindsOf (if t.isAppOfArity ``Except 2 then t.appArg! else t)
      return !fields.isEmpty
    catch _ => return false

/-- Select project helpers before lowering, so generated context and counted
    definitions inherit the same labels as explicitly marked functions. -/
def discoverFrames (entry : Name) : CommandElabM Unit := do
  let env ← getEnv
  let all ← liftCoreM <| reached entry
  let mut callers : NameMap (Array Name) := {}
  let mut stats : NameMap FrameStats := {}
  for n in all do
    let some (.defnInfo d) := env.find? n | continue
    let info ← liftCoreM <| frameStats d.value
    stats := stats.insert n info
    for c in d.value.getUsedConstants do
      callers := callers.insert c (((callers.find? c).getD #[]).push n)
  for n in all do
    if n == entry || (ABI.routes.getState env).any (·.1 == n) || n.isInternal || isPrivateName n || plainFn.hasTag env n ||
        inlineHelper env n || hasSmartUnfoldingDecl env n then continue
    let some (.defnInfo d) := env.find? n | continue
    if !d.levelParams.isEmpty || (← getMatcherInfo? n).isSome then continue
    let some parents := callers.find? n | continue
    let some info := stats.find? n | continue
    let parentSize := fun c => ((stats.find? c).getD {}).size
    let shared := parents.size > 1 || parents.any fun c =>
      (((stats.find? c).getD {}).calls.find? n).getD 0 > 1
    let used := d.value.getUsedConstants
    let table := used.any fun c =>
      stats.contains c && (env.find? c).any (·.type.isAppOf ``Array)
    let helpers := used.filter fun c =>
      stats.contains c && (env.find? c).any (·.type.isForall)
    -- A wrapper that groups calls inside a large caller can reduce
    -- stack pressure even if it is only reached once.
    let indirect := helpers.size ≥ 2 && parents.any fun c => parentSize c ≥ 32
    let array := d.type.getUsedConstants.contains ``Array
    let tuple := d.type.getForallBody.isAppOf ``Prod
    let view := d.type.getForallBody.isAppOf ``Surface.View
    let projection := array && tuple
    -- Leave single-use, argument-free entry steps in Main. A table
    -- lookup or an array projection can move much more than its own
    -- expression size suggests. Tuple calls need extra return slots.
    if parents == #[entry] && !d.type.isForall && !table then continue
    if info.size < 17 && !view && !projection && !table then
      if array && !shared then continue
      if tuple && !indirect && info.size < 16 then continue
      if helpers.isEmpty && !(info.wide && info.size ≤ 8) then continue
      if info.size < 13 && !indirect && !shared && !info.wide then continue
      if !indirect && d.type.getUsedConstants.contains ``Call then continue
    -- Avoid outlining both a forwarding wrapper and its implementation.
    if !(info.wide && info.size < 6) && !table &&
        parents.all (fun c => c != entry && parentSize c < 6) then continue
    unless ← liftTermElabM <| frameSignature d.type do
      logInfo m!"auto frames: leaving {n} inline (unsupported frame signature)"
      continue
    elabCommand (← `(attribute [plain_fn] $(mkIdent (`_root_ ++ n))))

/-- Which argument of `c` is the count of a loop in its body, where `c`
    returns a number: a function that may be taken by cases of it. -/
def countOf (c : Name) : MetaM (Option Nat) := do
  let some (.defnInfo info) := (← getEnv).find? c | return none
  lambdaTelescope info.value fun xs body => do
    unless (← headForm (← inferType body)).isConstOf ``Nat do return none
    let some loop := body.find? fun x => x.isAppOfArity ``iterate 4 && xs.contains (x.getArg! 1)
      | return none
    return xs.findIdx? (· == loop.getArg! 1)

/-- For each function marked `plain_fn` that `name` reaches and that loops
    a count given it: which argument that is, and the most it is at every
    place the function is called, where each has a bound and none is past
    `limit`. -/
def countBounds (name : Name) (limit : Nat := uptoMost) : MetaM (NameMap (Nat × Nat)) := do
  let all ← reached name
  let mut counts : NameMap Nat := {}
  for c in all do
    if plainFn.hasTag (← getEnv) c then
      if let some i ← countOf c then counts := counts.insert c i
  if counts.isEmpty then return {}
  let found ← IO.mkRef ({} : NameMap (Option Nat))
  for c in all do
    let some (.defnInfo info) := (← getEnv).find? c | continue
    let at_ := counts
    Meta.forEachExpr info.value fun x => do
      let .const g _ := x.getAppFn | return
      let some i := at_.find? g | return
      -- A function met with fewer arguments is the head of a call met whole.
      unless i < x.getAppNumArgs do return
      let most := (← bound (x.getArg! i)).map (·.1)
      found.modify fun m => m.insert g (match m.find? g, most with
        | none, some v => some v
        | some (some w), some v => some (max v w)
        | _, _ => none)
  let mut out : NameMap (Nat × Nat) := {}
  for (g, most) in (← found.get).toList do
    if let (some n, some i) := (most, counts.find? g) then
      if 1 ≤ n && n ≤ limit then out := out.insert g (i, n)
  return out

/-- `g`, whose argument `i` is the count of a loop, by cases of it from 0
    to `n`, the last with no test: the definition `g.upto<n>`, each case
    the body with the count written, so that its loop is read written out;
    and `g.upto<n>.same`, that while the count is at most `n` it is `g`, by
    `upto_eq`. It stays a function kept as one. -/
def uptoCases (g : Name) (i n : Nat) : CommandElabM Unit := do
  let name := uptoCasesName g n
  if (← getEnv).contains name then return
  let some (.defnInfo info) := (← getEnv).find? g | return
  let us := info.levelParams.map mkLevelParam
  let (value, type, proof) ← liftTermElabM <| lambdaTelescope info.value fun xs body => do
    let count := xs[i]!
    let case (k : Nat) : Expr := body.replaceFVar count (mkNatLit k)
    let mut value := case n
    for j in [0:n] do
      let k := n - 1 - j
      value := mkApp3 (mkConst ``choose) (mkApp2 (mkConst ``weq) count (mkNatLit k)) (case k) value
    -- By hand: the function by cases is not yet declared.
    let eq := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkAppN (mkConst name us) xs) (mkAppN (mkConst g us) xs)
    withLocalDeclD `h (← mkAppM ``LE.le #[count, mkNatLit n]) fun h => do
      let by_ := mkApp4 (mkConst ``upto_eq) (mkNatLit n) count (← mkLambdaFVars #[count] body) h
      return (← mkLambdaFVars xs value, ← mkForallFVars (xs.push h) eq, ← mkLambdaFVars (xs.push h) by_)
  liftCoreM <| addDecl (.defnDecl { info with name, value })
  elabCommand (← `(attribute [plain_fn] $(mkIdent (`_root_ ++ name))))
  liftCoreM <| addDecl (.thmDecl { name := name ++ `same, levelParams := info.levelParams, type, value := proof })

/-- `c` with each function of `seen` in the place of the one it is by
    cases, and each definition it names in the place of its own such: the
    definition `c.upto` and `c.upto.same : @c.upto = @c`, each condition
    discharged where the function is called (`plain_bound`). None where
    `c` reaches no such function. -/
partial def upto (c : Name) : StateT (NameMap (Option Name)) CommandElabM (Option Name) := do
  if let some found := (← get).find? c then return found
  modify (·.insert c none)
  let env ← getEnv
  let .defnInfo info := env.find? c |>.getD (.axiomInfo default) | return none
  if ofLean env c then return none
  let mut subs : NameMap Name := {}
  for used in info.value.getUsedConstants do
    if let some by_ ← upto used then subs := subs.insert used by_
  if subs.isEmpty then return none
  let value ← liftCoreM <| Core.transform info.value (post := fun x => do
    if let .const name us := x then
      if let some by_ := subs.find? name then return .done (mkConst by_ us)
    return .continue)
  let name := uptoName c
  unless env.contains name do
    liftCoreM <| addDecl (.defnDecl { info with name, value })
    if plainFn.hasTag env c then
      elabCommand (← `(attribute [plain_fn] $(mkIdent (`_root_ ++ name))))
    let lemmas ← subs.toList.toArray.mapM fun (_, by_) =>
      `(Lean.Parser.Tactic.simpLemma| $(mkIdent (`_root_ ++ by_ ++ `same)):term)
    let (new, old) := (mkIdent (`_root_ ++ name), mkIdent (`_root_ ++ c))
    -- Not put off: a proof that fails is known here, and nothing is declared.
    elabCommand (← `(set_option linter.unusedSimpArgs false in set_option Elab.async false in
      theorem $(mkIdent (`_root_ ++ name ++ `same)) : @$new = @$old := by
        delta $new $old
        simp (disch := plain_bound) only [$lemmas,*]))
  modify (·.insert c (some name))
  return some name

/-- The kernel read from `name` with each function it reaches whose count
    of turns has a bound taken by cases of the count, under `name.upto`,
    stating `name`: whether there is one. Nothing where no function is
    such. `less` takes each bound that much smaller than it is found, to
    show that a bound too small is refused: the theorem that the function
    by cases is the function then has no proof. Raise `limit` explicitly for
    larger tables when the extra proof and layout work is worthwhile. -/
def uptoForm (name : Name) (less : Nat := 0) (limit : Nat := uptoMost) : CommandElabM Bool := do
  let base := (← (counted name).run' {}).getD name
  let bounds ← liftTermElabM <| countBounds base limit
  if bounds.isEmpty then return false
  let saved ← get
  for (g, i, n) in bounds.toList do uptoCases g i (n - less)
  let seen := bounds.foldl (fun m g (_, n) => m.insert g (some (uptoCasesName g (n - less))))
    ({} : NameMap (Option Name))
  let refuse (why : MessageData) : CommandElabM Unit := do
    set saved
    let names := bounds.toList.map fun (g, _, n) => m!"{g} at most {n - less}"
    throwError "{name}: a count is not shown to be within its bound ({MessageData.joinSep names ", "}): {why}"
  let top? ← try (upto base).run' seen catch e => refuse e.toMessageData; pure none
  let some top := top? | set saved; return false
  if (← get).messages.hasErrors then refuse "the proof that it is the function fails"
  let mut same := top ++ `same
  if base != name then
    same := top ++ `says
    let (t, f) := (mkIdent (`_root_ ++ top), mkIdent (`_root_ ++ name))
    elabCommand (← `(theorem $(mkIdent (`_root_ ++ same)) : @$t = @$f :=
      Eq.trans $(mkIdent (`_root_ ++ top ++ `same)) $(mkIdent (`_root_ ++ base ++ `same))))
  discard <| declare top false (some (name, same)) (some (uptoName name))
  return true

private def contextArg (ty cd : Expr) : Expr :=
  if ty.isConstOf ``ChainCtx then
    mkApp (mkConst ``ChainCtx.mk) (mkApp (mkConst ``Call.chain) cd)
  else mkApp (mkConst ``CallCtx.mk) cd

/-- Project entries may group static ABI words into records. Internal
    records may own arrays too, but a dynamic ABI needs explicit decoding. -/
def sourceEntry (name : Name) : MetaM Name := do
  let env ← getEnv
  let t := (← getConstInfo name).type
  if t.getForallBody.isAppOf ``Surface.View || t.getUsedConstants.any (recordType env) then return name ++ `asWords
  if ← forallTelescope t fun xs r => do
      for x in xs do
        let a ← headForm (← inferType x)
        if nominal a || isContext a || a.isAppOf ``Prod then return true
      let r ← headForm r
      if r.isAppOf ``Except then return !(← headForm r.appArg!).isAppOf ``List
      return nominal r || r.isConstOf ``Bool then
    return name ++ `asWords
  return name

/-- Encode a static result in constructor order. Each casesOn projects
    one word. Unused payload slots are zero, including for empty cases.
    Unlike the loop encoder, this needs no Inhabited payload instance. -/
partial def encodeStatic (s : Expr) : MetaM (Array Expr) := do
  let t ← headForm (← inferType s)
  if t.isConstOf ``Unit || t.isConstOf ``PUnit then return #[]
  if t.isConstOf ``Nat || t.isConstOf ``Bool || nominal t then return ← encodeFields s
  if t.isAppOf ``Prod then
    return (← encodeStatic (mkProj ``Prod 0 s)) ++ (← encodeStatic (mkProj ``Prod 1 s))
  if let some (_,fields) ← recordFields? t then
    return (← (Array.range fields.size).mapM fun i => encodeStatic (mkProj t.getAppFn.constName! i s)).flatten
  let some n := t.getAppFn.constName? | throwError "expected a static ABI type, got {t}"
  if n == `Adder.Prelude.BytesSlice || n == `Adder.Prelude.ArraySlice then
    return #[mkProj n 0 s, mkProj n 1 s]
  unless variant (← getEnv) n do
    throwError "a record at the ABI boundary needs Word fields. Decode arrays inside the entry from Call"
  let ctors := (← getConstInfoInduct n).ctors.toArray
  let us := t.getAppFn.constLevels!
  let mut width := 1
  let mut alts := #[]
  for i in [:ctors.size] do
    let ty ← instantiateForall (← inferType (mkConst ctors[i]! us)) t.getAppArgs
    let (values, zero) ← forallTelescope ty fun fields _ => do
      let mut values := #[mkRawNatLit i]
      for f in fields do
        if (← inferType f).hasAnyFVar (fun id => fields.any (·.fvarId! == id)) then
          throwError "dependent payload in {n} has no fixed layout"
        values := values ++ (← encodeStatic f)
      return (← values.mapM (mkLambdaFVars fields ·), ← mkLambdaFVars fields (mkRawNatLit 0))
    width := max width values.size
    alts := alts.push (values, zero)
  let motive := mkLambda `item .default t (mkConst ``Nat)
  let cases := mkAppN (mkConst (n ++ `casesOn) (1 :: us)) t.getAppArgs
  return (Array.range width).map fun j =>
    mkAppN (mkApp2 cases motive s) (alts.map fun (values,zero) => values[j]?.getD zero)

def staticWords (t : Expr) : MetaM Nat :=
  withLocalDeclD `result t fun x => do return (← encodeStatic x).size

-- Collect the bounds while traversing products and records. Even an unused
-- argument must be canonical before the handler can run.
private partial def decodeStatic (cd t : Expr) (offset : Nat) :
    StateT (Array (Expr × Expr)) MetaM Expr := do
  let t ← headForm t
  let word := mkApp2 (mkConst ``Call.word) cd (mkRawNatLit offset)
  if t.isConstOf ``Nat then return word
  if t.isAppOf ``Prod then
    let a := t.getArg! 0
    return mkApp4 (mkConst ``Prod.mk [0,0]) a t.appArg! (← decodeStatic cd a offset)
      (← decodeStatic cd t.appArg! (offset + 32 * (← staticWords a)))
  if t.isAppOf ``Word256 then return mkApp3 (mkConst ``Word256.read) t.appArg! cd (mkRawNatLit offset)
  if t.isAppOf ``IntN then
    let bits ← ABI.intWidth t
    if bits < 256 then
      let biased := mkApp2 (mkConst ``wadd) (mkRawNatLit (1 <<< (bits - 1))) word
      modify (·.push (biased, mkRawNatLit (1 <<< bits)))
    return mkApp3 (mkConst ``IntN.read) t.appArg! cd (mkRawNatLit offset)
  if t.isConstOf ``Address then
    modify (·.push (word, mkRawNatLit (2^160)))
    return mkApp (mkConst ``Address.ofWord) word
  if t.isAppOf ``Fp then
    modify (·.push (word, t.appArg!))
    return ← mkAppOptM ``Fp.ofWord #[some t.appArg!,none,some word]
  let some (ctor, fields) ← recordFields? t | throwError "unsupported static parameter {t}"
  let mut pos := offset
  let mut args := #[]
  for field in fields do
    args := args.push (← decodeStatic cd field pos)
    pos := pos + 32 * (← staticWords field)
  return mkAppN (mkConst ctor) args

private def wordEntry (name : Name) : TermElabM Expr :=
  withLocalDeclD `cd (Lean.mkConst ``Call) fun cd => do
    let mut app := Lean.mkConst name
    let mut ty := (← getConstInfo name).type
    let mut offset := 4
    let mut checks := #[]
    while ty.isForall do
      let t ← headForm ty.bindingDomain!
      let arg ← if t.isConstOf ``Call then pure cd
        else if isContext t then pure (contextArg t cd)
        else do
          let (arg, more) ← (decodeStatic cd t offset).run checks
          checks := more
          pure arg
      unless t.isConstOf ``Call || isContext t do offset := offset + 32 * (← staticWords t)
      app := mkApp app arg
      ty := ty.bindingBody!.instantiate1 arg
    if ty.isAppOf ``Surface.View then
      app := mkApp app cd
      ty ← inferType app
    let t ← headForm ty
    let may := t.isAppOfArity ``Except 2
    let result ← if may then headForm t.appArg! else pure t
    if !result.isAppOf ``List && !result.isConstOf ``Outcome then
      let words (x : Expr) := do mkListLit (Lean.mkConst ``Nat) (← encodeStatic x).toList
      if may then
        let m := t.appFn!
        let k ← withLocalDeclD `result result fun x => do
          let out ← mkAppOptM ``Pure.pure #[some m, none, none, some (← words x)]
          mkLambdaFVars #[x] out
        app ← if ← usesCore name then mkAppM ``Except.bind #[app,k]
          else mkAppOptM ``Bind.bind #[some m, none, none, none, some app, some k]
      else
        app ← withLetDecl `result result app fun x => do mkLetFVars #[x] (← words x)
    if !checks.isEmpty then
      let m := mkApp (mkConst ``Except [0,0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
      if !may && !result.isConstOf ``Outcome then
        app ← mkAppOptM ``Pure.pure #[some m, none, none, some app]
      for (word,bound) in checks.reverse do
        if result.isConstOf ``Outcome then
          let valid := mkApp2 (mkConst ``wlt) word bound
          app ← mkAppM ``Outcome.require #[valid, ← mkListLit (mkConst ``Nat) [], app]
        else
          let check := mkApp2 (mkConst ``Prelude.checkedWord) word bound
          let k := mkLambda `_ .default (mkConst ``Nat) app
          app ← if adder.coreOnly.get (← getOptions) then mkAppM ``Except.bind #[check,k]
            else mkAppOptM ``Bind.bind #[some m, none, none, none, some check, some k]
    mkLambdaFVars #[cd] app

elab "word_entry% " f:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  try wordEntry name
  catch e => throw (← located #[name] e)

private theorem selectNonzero (x a b : Nat) :
    choose (weq (weq x 0) 0) a b = choose x a b := by
  by_cases h : x = 0 <;> simp [choose, weq, h]

/-- A check-only frame needs one result for the kernel call witness.
    The caller discards it, preserving the exact exception. -/
private theorem unitWitness (x : May Unit) :
    x = (do let _ ← (do let _ ← x; pure (0 : Nat) : May Nat); pure ()) := by
  cases x <;> rfl

private def witnessFrame (n : Name) : CommandElabM (Option Name) := do
  let .defnInfo info ← getConstInfo n | return none
  let name := n ++ `witness
  let link := name ++ `same
  if (← getEnv).contains link then return some link
  let some (type,value,ty,pf) ← liftTermElabM (forallTelescope info.type fun xs result => do
    let result ← headForm result
    unless ← sameTerm result (mkApp (mkConst ``May [0]) (mkConst ``Unit)) do return none
    let lhs := mkAppN (mkConst n) xs
    let h := mkApp (mkConst ``unitWitness) lhs
    let rhs ← eqRhs h
    let call := rhs.getArg! 4
    let packed := call.replace fun x => if x == lhs then some (info.value.beta xs) else none
    let value ← mkLambdaFVars xs packed
    let rhs := mkApp2 rhs.appFn!.appFn! (mkAppN (mkConst name) xs) rhs.appArg!
    let ty ← mkForallFVars xs (mkApp3 (mkConst ``Eq [1]) result lhs rhs)
    return some (← inferType value, value, ty, ← mkLambdaFVars xs h)) | return none
  liftCoreM <| addDecl (.defnDecl {info with name,type,value})
  elabCommand (← `(attribute [plain_fn] $(mkIdent (`_root_ ++ name))))
  liftCoreM <| addDecl (.thmDecl {name := link,levelParams := [],type := ty,value := pf})
  return some link

/-- Proof-producing normalization precedes ordinary counting and unrolling.
    Skip the pass entirely for legacy entries. -/
def lowerEntry (source : Name) : CommandElabM (Option Name) := do
  let env ← getEnv
  let all ← liftCoreM <| reached source
  let mut inline : NameSet := {}
  let isView (t : Expr) := t.getForallBody.isAppOf ``Surface.View
  for n in all.reverse do
    let some (.defnInfo info) := env.find? n | continue
    let used := info.value.getUsedConstants
    let checkOnly := plainFn.hasTag env n && info.type.getForallBody.isAppOf ``May &&
      info.type.getForallBody.appArg!.isConstOf ``Unit
    if checkOnly || isView info.type || (used.contains ``Bool.not && raises env info.value &&
        (used.contains ``BEq.beq || used.contains ``bne || used.contains ``ForIn.forIn)) then
      inline := inline.insert n
      continue
    -- An explicit frame encodes Option.some during argument/return
    -- flattening. Leave other normalization triggers intact.
    let taggedFrame := plainFn.hasTag env n && adder.scalarFrames.get (← getOptions) &&
      info.type.getUsedConstants.contains ``Option
    -- Early returns use an internal Option carried by the array reader.
    if (used.contains ``ForIn.forIn && !info.type.getUsedConstants.any (fun c => c == ``CallCtx || c == ``ChainCtx)) || (← getMatcherInfo? n).isSome then continue
    if used.any fun c => inline.contains c || (needsLower env c && !(taggedFrame && c == ``Option.some)) then
      inline := inline.insert n
  -- A shared dependency can be visited before a second caller in the
  -- traversal. Propagate normalization to those callers as well.
  let mut changed := true
  while changed do
    changed := false
    for n in all.reverse do
      if inline.contains n then continue
      let some (.defnInfo info) := env.find? n | continue
      let used := info.value.getUsedConstants
      if used.any inline.contains && (!used.contains ``ForIn.forIn || usesOp env info.value (· == ``Bool.not)) && (← getMatcherInfo? n).isNone then
        inline := inline.insert n
        changed := true
  unless inline.contains source do return none
  -- Specialize implicit contexts to the single runtime call before frame
  -- discovery. Pure frames using Surface operators also need their own
  -- proof, or normalization inlines them into every caller.
  -- Prove each replacement once, in dependency order.
  let mut links : Array Name := #[]
  let mut pending := all.filter fun n => plainFn.hasTag env n &&
    (env.find? n).any fun info => isView info.type || (info.type.isForall &&
      (isContext info.type.bindingDomain! || inline.contains n))
  if !pending.isEmpty then
    links := #[``selectNonzero]
  let mut reachedNames : NameMap (Array Name) := {}
  for n in pending do reachedNames := reachedNames.insert n (← liftCoreM <| reached n)
  while !pending.isEmpty do
    let some n := pending.find? (fun n => ((reachedNames.find? n).getD #[]).all fun m =>
      m == n || !pending.contains m) | throwError "recursive context helper"
    pending := pending.erase n
    inline := inline.erase n
    let name := n ++ `withCall
    let link := name ++ `same
    if !(← getEnv).contains name then
      let .defnInfo helper ← getConstInfo n | unreachable!
      let ctx := helper.type.isForall && isContext helper.type.bindingDomain!
      let view := isView helper.type
      let coreView := view && adder.coreOnly.get (← getOptions)
      let (value,proof) ← liftTermElabM do
        -- Keep a Core View partially applied through simplification. An
        -- eta-expanded call can force conversion of a whole closed loop
        -- when checking the equality with the original helper.
        let rhs ← if coreView then pure helper.value else if view then
            forallTelescope helper.type fun xs _ => withLocalDeclD `cd (mkConst ``Call) fun cd => do
              if helper.value.getUsedConstants.any (·.getPrefix == `Adder.Core) then
                mkLambdaFVars (xs.push cd) (applyCall (helper.value.beta xs) cd)
              else
                let f ← preserveLets helper.value
                mkLambdaFVars (xs.push cd) (f.beta (xs.push cd))
          else if ctx then
            withLocalDeclD `cd (mkConst ``Call) fun cd =>
              mkLambdaFVars #[cd] (helper.value.beta #[contextArg helper.type.bindingDomain! cd])
          else pure helper.value
        lowerValue rhs inline links ((adder.coreOnly.get (← getOptions) || hasJoin rhs) || (!view && !helper.type.getUsedConstants.contains ``May))
      -- Frame discovery still needs the explicit Call → May signature.
      let type ← liftTermElabM do
        if coreView then
          forallTelescope helper.type fun xs t => do mkForallFVars xs (← headForm t)
        else inferType value
      liftCoreM <| addDecl (.defnDecl {helper with name, type, value})
      elabCommand (← `(attribute [plain_fn] $(mkIdent (`_root_ ++ name))))
      let (type,pr) ← liftTermElabM do
        unless ctx do
          let type ← mkEq (mkConst n) (mkConst name)
          return (type, ← mkEqSymm proof)
        withLocalDeclD `cd (mkConst ``Call) fun cd => do
          let lhs := mkApp (mkConst n) (contextArg helper.type.bindingDomain! cd)
          let type ← mkForallFVars #[cd] (← mkEq lhs (mkApp (mkConst name) cd))
          let pr ← mkLambdaFVars #[cd] (← mkCongrFun (← mkEqSymm proof) cd)
          return (type,pr)
      liftCoreM <| addDecl (.thmDecl {name := link, levelParams := [], type, value := pr})
    links := links.push link
    if let some witness ← witnessFrame name then links := links.push witness
  let .defnInfo info ← getConstInfo source | return none
  let share := (adder.coreOnly.get (← getOptions) || hasJoin info.value) || links.isEmpty && all.any fun n => (env.find? n).any fun
    | .defnInfo d => (isView d.type || d.type.getUsedConstants.any (fun c => c == ``CallCtx || c == ``ChainCtx)) && d.value.getUsedConstants.contains ``ForIn.forIn
    | _ => false
  let (value,proof) ← liftTermElabM <| lowerValue info.value inline links share
  if value == info.value then return none
  let name := source ++ `lowered
  liftCoreM <| addDecl (.defnDecl {info with name, value})
  let type ← liftTermElabM <| mkEq (mkConst name) (mkConst source)
  liftCoreM <| addDecl (.thmDecl {name := name ++ `same, levelParams := [], type, value := proof})
  return some name

def declareLowered (source name base : Name) (link : Option Name := none) : CommandElabM Unit := do
  let k := adder.unroll.get (← getOptions)
  let core ← liftCoreM <| usesCore source
  let next ← if core || adder.coreOnly.get (← getOptions) then pure none else if k == 1 then (counted base).run' {} else do
    unless 2 ≤ k && 2 ^ k.log2 == k && k.log2 < 256 do throwError "invalid adder.unroll"
    (unroll k.log2 base).run' {}
  let mut same := link.getD (base ++ `same)
  if let some n := next then
    let proof ← liftTermElabM <| mkEqTrans (mkConst (n ++ `same)) (mkConst same)
    let type ← liftTermElabM <| inferType proof
    same := n ++ `original
    liftCoreM <| addDecl (.thmDecl {name := same, levelParams := [], type, value := proof})
  let f := next.getD base
  if core || (← liftCoreM (keepsArrays base)) then declareArr f (some (source,same)) (some name)
  else discard <| declare f false (some (source,same)) (some name)

/-- Declares what the module's header lists, for the function `f`; and
    where the function calls one kept as a function (`plain_fn`), the same
    under `f.placed` for the kernel with every function written out where
    it is called: both state `f`, and the optimizer keeps the cheaper. -/
elab "plain_kernel " f:ident : command => do
  if ← deferKernel then return
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  liftTermElabM <| checkCoreOnly name
  try
    let source ← liftTermElabM <| sourceEntry name
    if source != name then
      elabCommand (← `(def $(mkIdent (`_root_ ++ source)) := word_entry% $f))
      if (← get).messages.hasErrors then return
    if let some base ← lowerEntry source then return ← declareLowered source name base
    if adder.coreOnly.get (← getOptions) || (← liftCoreM (usesCore source)) then
      return ← declareArr source none (some name)
    if source != name then
      let counted? ← (counted source).run' {}
      let same := counted?.map fun c => (source, c ++ `same)
      if ← liftCoreM (keepsArrays source) then
        declareArr (counted?.getD source) same (some name)
      else
        discard <| declare (counted?.getD source) false same (some name)
      return
    -- A function that keeps arrays has the one kernel.
    if ← liftCoreM (keepsArrays name) then return ← declareArrFor name
    let k := adder.unroll.get (← getOptions)
    if k != 1 then
      let e := k.log2
      unless 2 ≤ k && 2 ^ e == k && e < 256 do
        throwError "adder.unroll expects a power of two below 2^256"
      let some c ← (unroll e name).run' {}
        | throwError "adder.unroll needs an iterate step independent of the turns left"
      discard <| declare c false (some (name, c ++ `same)) (some name)
      return
    if ← declareFor name false then
      -- Where the body cannot be read with its functions written out, a loop
      -- then lying inside a loop, there is the one kernel.
      let saved ← get
      try discard <| declareFor name true catch _ => set saved
      if (← get).messages.hasErrors then set saved
  catch e => throw (← liftCoreM <| located #[name] e)

/-- `plain_kernel f called`: as `plain_kernel f`, with nothing under
    `f.placed`. For a function that calls functions so often that the
    kernel with each written out where it is called is many times its
    size and would not be laid out: that kernel is then not read. -/
elab "plain_kernel " f:ident &" called" : command => do
  if ← deferKernel then return
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  liftTermElabM <| checkCoreOnly name
  try discard <| declareFor name false
  catch e => throw (← liftCoreM <| located #[name] e)

/-- `plain_kernel f placing`: after `plain_kernel f called`, for each
    function `g` marked `plain_fn` that `f` reaches, the same once more
    under `f.placing.g`: the kernel read from `f` with `g` written out
    where it is called and each other function kept. Each states `f` as
    it is written; which is laid out is the optimizer's to choose, by
    what each costs. With functions named, for those alone. One that
    cannot be read so, a loop then lying inside a loop, is left out and
    said. With none named, also `f.upto` where a function `f` reaches
    loops a count that has a bound wherever it is called (`uptoForm`). -/
elab "plain_kernel " f:ident &" placing" gs:ident* : command => do
  if ← deferKernel then return
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  liftTermElabM <| checkCoreOnly name
  let given ← liftCoreM <| gs.mapM fun g => realizeGlobalConstNoOverloadWithInfo g
  let each ← if given.isEmpty then liftCoreM (keptBelow name) else pure given
  if each.isEmpty then throwErrorAt f "{name} reaches no function marked `plain_fn`"
  for g in each do
    let saved ← get
    -- What `declareFor` answers is whether a function is left, not this.
    let done ← try discard <| declareFor name false (some g); pure true catch _ => pure false
    if !done || (← get).messages.hasErrors then
      set saved
      logInfo m!"{name} with {g} written out where it is called is not read"
  -- And with each function whose count has a bound taken by cases of it.
  if given.isEmpty then
    let saved ← get
    try discard <| uptoForm name catch e =>
      set saved
      logInfo m!"{name} with a function by cases of its count is not read: {e.toMessageData}"
    if (← get).messages.hasErrors then set saved

/-- `plain_kernel f unrolled 4 8`: as `plain_kernel f`, and for each number
    given, a power of two, the same once more under `f.by4`, `f.by8`: the
    kernel read from `f` with each loop whose step does not read the turns
    left taken that many turns at a time, and after them the turns that
    remain. Each states `f` as it is written; which is laid out is the
    optimizer's to choose. A loop whose step reads the turns left, a
    table's entry among them, stays as it is. -/
elab "plain_kernel " f:ident " unrolled " ks:num+ : command => do
  if ← deferKernel then return
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  liftTermElabM <| checkCoreOnly name
  -- The kernel as written, unless `plain_kernel f` declared it already.
  if !(← getEnv).contains (name ++ `read) then
    if ← declareFor name false then
      let saved ← get
      try discard <| declareFor name true catch _ => set saved
      if (← get).messages.hasErrors then set saved
  for arg in ks do
    let k := arg.getNat
    let e := k.log2
    unless 2 ≤ k && 2 ^ e == k && e < 256 do
      throwErrorAt arg "a loop is unrolled 2, 4, 8, ... turns at a time: {k} is no such number"
    let some by_ ← (unroll e name).run' {}
      | throwErrorAt f "{name} has no loop to unroll: none whose count is not written and whose step does not read the turns left"
    let say := some (name, by_ ++ `same)
    if ← declare by_ false say then
      let saved ← get
      try discard <| declare by_ true say catch _ => set saved
      if (← get).messages.hasErrors then set saved

end Adder.Read
