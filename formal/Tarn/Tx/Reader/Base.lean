/- Ordered entries share the scalar reader with the Pure frontend. -/
import Tarn.Tx.Obligation
import Tarn.Tx.ProbeLift
import Tarn.Surface.Read
import Tarn.Tx.SignedLink
import Tarn.Tx.Immutable
import Tarn.Tx.Turns
import Tarn.Tx.Affine
import Tarn.Tx.Written
import Tarn.Tx.WordLoops
import Tarn.Tx.Place
import Tarn.Tx.Joining
import Tarn.Tx.Export
import Tarn.Tx.Parts

namespace Tarn.Read
open Lean Meta Elab Command Tx

register_option tarn.joins : Nat := {
  defValue := 256
  descr := "a method in which paths meet is compiled with one copy of what follows if two would repeat more steps than this"
}

/-- The key `join_after` of the project's `Tarn.toml`. Only `tarn` reads the
    manifest: before it starts Lake it leaves the number in `.lake/join_after`
    beside this file, or nothing where there is no key. The option goes before
    it. -/
def joinAfter : CommandElabM Nat := do
  let o ← getOptions
  if o.contains `tarn.joins then return tarn.joins.get o
  let path ← try IO.FS.realPath (← getFileName) catch _ => return tarn.joins.get o
  let file := path.parent.getD "." / ".lake" / "join_after"
  unless ← file.pathExists do return tarn.joins.get o
  let key := (← IO.FS.readFile file).trimAscii.toString
  if key.isEmpty then return tarn.joins.get o
  let some n := key.toNat? | throwError "{file} holds no number. Any command of tarn writes it again after you remove it"
  return n

/-- Run `x` with room to read and check a large entry, and with more where the
    file asks for more. A limit of 0 is none. The options of the file are as
    they were afterwards. `serial` checks one declaration after another:
    several of a large entry at once take several times the memory. -/
def withRoom {α : Type} (x : CommandElabM α) (serial := false) : CommandElabM α := do
  let atLeast (given least : Nat) := if given == 0 then 0 else max given least
  let room (o : Options) :=
    let o := maxRecDepth.set o (atLeast (maxRecDepth.get o) 16000)
    let o := maxHeartbeats.set o (atLeast (maxHeartbeats.get o) 4000000)
    if serial then Elab.async.set o false else o
  let depth := (← get).maxRecDepth
  modify fun s => {s with maxRecDepth := atLeast depth 16000}
  try withScope (fun s => {s with opts := room s.opts}) x
  finally modify fun s => {s with maxRecDepth := depth}

/-- Where `c` is declared, for an error. -/
def declared (c : Name) : MetaM MessageData := do
  let line ← match ← findDeclarationRanges? c with
    | some r => pure m!":{r.range.pos.line}"
    | none => pure m!""
  let env ← getEnv
  let some i := env.getModuleIdxFor? c | return m!" (this file{line})"
  let file := env.header.moduleNames[i.toNat]!
  if [`Tarn,`Init,`Std,`Lean].contains file.getRoot then return m!""
  return m!" ({file}{line})"

-- An atom carries the underlying Nat in Reading. Keep the U256 constructor
-- only until its projection or the next checked arithmetic action.
def taggedWord (x : Nat) : U256 := Word256.ofNat x

partial def scalarArg (e : Expr) : Expr :=
  -- A typed slot can feed a mask or comparison inside a mapping/event.
  -- Strip tags there too. The reader equation checks the recovered expression.
  let e := e.consumeMData.replace fun t =>
    if t.isAppOfArity ``Word256.val 2 && t.appArg!.consumeMData.isAppOfArity ``taggedWord 1 then
      some t.appArg!.consumeMData.appArg!
    else none
  let whole := e
  let e := if e.isAppOf ``Word256.val then e.appArg!.consumeMData else e
  -- A word that pure arithmetic made, with its bound.
  if e.isAppOfArity ``Word256.mk 3 then scalarArg (e.getArg! 1) else
  if e.isConstOf ``U256.max then mkRawNatLit U256.max.val
  else if e.isAppOfArity ``U256.field 3 then
    mkApp2 (mkConst ``wand) (mkApp2 (mkConst ``wshr) (e.getArg! 0) (scalarArg e.appArg!)) (e.getArg! 1)
  else if e.isAppOf ``taggedWord then e.appArg!
  -- A literal is its number, and a named word stays the number it names.
  else if e.isAppOfArity ``OfNat.ofNat 3 && whole.isAppOf ``Word256.val then
    match (e.getArg! 1).rawNatLit? with
    | some n => mkRawNatLit (n % 2^256)
    | none => whole
  else if e.isConst then whole
  else e

def taggedCont (k : Expr) : Expr :=
  .lam `x (mkConst ``Nat) (k.beta #[mkApp (mkConst ``taggedWord) (.bvar 0)]) .default

partial def txWords (e : Expr) : MetaM (Array Expr) := do
  let e := e.consumeMData
  if e.isAppOf ``List.nil then return #[]
  unless e.isAppOf ``List.cons do throwError "expected a literal list of symbolic words"
  return #[scalarArg e.appFn!.appArg!] ++ (← txWords e.appArg!)

-- Only expose wrappers that reduce in one step to a known primitive.
def primitive (a : Expr) : MetaM Expr := do
  if let some b ← unfoldDefinition? a then
    if b.isAppOf ``mappingSlot || b.isAppOf ``logWord then return b
  return a

-- The words of a loop's state, and a state of the words given.
partial def stateWords (type a : Expr) : MetaM (Array Expr) := do
  let type ← whnfR type
  if type.isAppOf ``PUnit then return #[]
  if ← isDefEq type (mkConst ``U256) then return #[scalarArg (mkApp2 (mkConst ``Word256.val) (type.getArg! 0) a)]
  unless type.isAppOfArity ``Prod 2 do
    throwError "a loop carries U256, Address, Bool, Bytes32 and signed values, not {type}"
  let part (i : Nat) := if a.isAppOfArity ``Prod.mk 4 then a.getArg! (2+i) else .proj ``Prod i a
  return (← stateWords (type.getArg! 0) (part 0)) ++ (← stateWords (type.getArg! 1) (part 1))

partial def stateSize (type : Expr) : MetaM Nat := do
  let type ← whnfR type
  if type.isAppOfArity ``Prod 2 then return (← stateSize (type.getArg! 0)) + (← stateSize type.appArg!)
  return if type.isAppOf ``PUnit then 0 else 1

partial def stateOf (type : Expr) (xs : List Expr) : MetaM Expr := do
  let type ← whnfR type
  if type.isAppOf ``PUnit then return mkConst ``PUnit.unit type.getAppFn.constLevels!
  if type.isAppOfArity ``Prod 2 then
    let n ← stateSize (type.getArg! 0)
    return mkAppN (mkConst ``Prod.mk type.getAppFn.constLevels!)
      #[type.getArg! 0,type.getArg! 1,← stateOf (type.getArg! 0) (xs.take n),← stateOf (type.getArg! 1) (xs.drop n)]
  let [x] := xs | throwError "expected one word of a loop state"
  return mkApp (mkConst ``taggedWord) x

/-- A state of U256 words. -/
partial def stateFrom (type : Expr) (xs : List Expr) : MetaM Expr := do
  let type ← whnfR type
  if type.isAppOf ``PUnit then return mkConst ``PUnit.unit type.getAppFn.constLevels!
  if type.isAppOfArity ``Prod 2 then
    let n ← stateSize (type.getArg! 0)
    return mkAppN (mkConst ``Prod.mk type.getAppFn.constLevels!)
      #[type.getArg! 0,type.getArg! 1,← stateFrom (type.getArg! 0) (xs.take n),← stateFrom (type.getArg! 1) (xs.drop n)]
  let [x] := xs | throwError "expected one word of a loop state"
  return x

/-- Resolve only the projection spine. Traversing the arguments of an
    opaque product at each failed projection repeats the same work at
    every use of a multi-result procedure. -/
private partial def pairField? (e : Expr) : Option Expr := do
  let (p,i) ← match e with
    | .proj ``Prod i p => some (p,i)
    | _ => if e.isAppOfArity ``Prod.fst 3 then some (e.appArg!,0)
           else if e.isAppOfArity ``Prod.snd 3 then some (e.appArg!,1) else none
  let mut p := p.consumeMData
  while !p.isAppOfArity ``Prod.mk 4 do
    p := (← pairField? p).consumeMData
  return p.getArg! (2+i)

/-- The parts of a pair that is written out. -/
partial def unpaired (e : Expr) : Expr :=
  e.replace fun t => (pairField? t).map unpaired

/-- `f` of a state that is written out, with its parts taken. -/
def onState (f : Expr) (args : Array Expr) : Expr :=
  unpaired (f.beta args)

/-! ### Conditions

`Core.req` takes a Bool and `if` a Prop. Both are read as tests of words. -/

/-- The proposition a flag decides, its instance and why. -/
partial def flagOf (b : Expr) : MetaM (Expr × Expr × Expr) := do
  let b := b.consumeMData
  if b.isAppOfArity ``Decidable.decide 2 && !(b.getArg! 0).getAppArgs.contains (mkConst ``Bool) then
    return (b.getArg! 0,b.appArg!,← mkEqRefl b)
  if b.isAppOfArity ``Bool.not 1 then
    let (p,i,h) ← flagOf b.appArg!
    return (mkNot p,mkApp2 (mkConst ``instDecidableNot) p i,mkApp4 (mkConst ``Link.flag_not) b.appArg! p i h)
  if b.isAppOfArity ``Bool.or 2 || b.isAppOfArity ``Bool.and 2 then
    let (p,i,h) ← flagOf (b.getArg! 0)
    let (q,j,g) ← flagOf b.appArg!
    let args := #[b.getArg! 0,b.appArg!,p,q,i,j,h,g]
    if b.isAppOf ``Bool.or then
      return (mkOr p q,mkApp4 (mkConst ``instDecidableOr) p q i j,mkAppN (mkConst ``Link.flag_or) args)
    return (mkAnd p q,mkApp4 (mkConst ``instDecidableAnd) p q i j,mkAppN (mkConst ``Link.flag_and) args)
  throwError "a condition compares words, or joins such tests with `!`, `||` and `&&`, not {b}"

/-- The flag in `b = true`. -/
def isFlag? (p : Expr) : Option Expr :=
  if p.isAppOfArity ``Eq 3 && (p.getArg! 0).isConstOf ``Bool && p.appArg!.isConstOf ``Bool.true then
    some (p.getArg! 1) else none

/-- A condition as the common reader takes it, without the tags of words. -/
partial def condition (p : Expr) : MetaM Expr := do
  let p := p.consumeMData
  if let some b := isFlag? p then return ← condition (← flagOf b).1
  if p.isAppOfArity ``Not 1 then return mkNot (← condition p.appArg!)
  if p.isAppOfArity ``Or 2 then return mkOr (← condition (p.getArg! 0)) (← condition p.appArg!)
  if p.isAppOfArity ``And 2 then return mkAnd (← condition (p.getArg! 0)) (← condition p.appArg!)
  if [``Eq,``Ne,``LT.lt,``LE.le,``GT.gt,``GE.ge].any p.isAppOf then
    return mkApp2 p.appFn!.appFn! (scalarArg p.appFn!.appArg!) (scalarArg p.appArg!)
  return p

/-- Whether `e` is a zero as it stands. A word that depends on the call is not
    unfolded to find out: that takes time in the size of its tree. -/
def isZero (e : Expr) : MetaM Bool := do
  if e.hasFVar || e.hasLooseBVars then return false
  isDefEq e (mkRawNatLit 0)

/-- The same condition as a `Link.Test`, which holds where it does by
    unfolding. -/
partial def testOf (p : Expr) : MetaM Expr := do
  let p := p.consumeMData
  let join (c : Name) (a b : Expr) := mkApp2 (mkConst c) a b
  let same : MetaM Expr := do
    if ← isZero p.appArg! then return mkApp (mkConst ``Link.Test.zero) p.appFn!.appArg!
    return join ``Link.Test.eq p.appFn!.appArg! p.appArg!
  if p.isAppOfArity ``Not 1 then return mkApp (mkConst ``Link.Test.not) (← testOf p.appArg!)
  if p.isAppOfArity ``Or 2 then return join ``Link.Test.or (← testOf (p.getArg! 0)) (← testOf p.appArg!)
  if p.isAppOfArity ``And 2 then return join ``Link.Test.and (← testOf (p.getArg! 0)) (← testOf p.appArg!)
  if p.isAppOfArity ``Eq 3 then return ← same
  if p.isAppOfArity ``Ne 3 then return mkApp (mkConst ``Link.Test.not) (← same)
  if p.isAppOfArity ``LT.lt 4 then return join ``Link.Test.lt (p.getArg! 2) p.appArg!
  if p.isAppOfArity ``LE.le 4 then return join ``Link.Test.le (p.getArg! 2) p.appArg!
  if p.isAppOfArity ``GT.gt 4 then return join ``Link.Test.lt p.appArg! (p.getArg! 2)
  if p.isAppOfArity ``GE.ge 4 then return join ``Link.Test.le p.appArg! (p.getArg! 2)
  throwError "no rule for the condition {p}"

def testProof (p t step : Expr) : MetaM Expr :=
  mkExpectedTypeHint step (mkApp2 (mkConst ``Iff) p (mkApp (mkConst ``Link.Test.holds) t))

-- A name for what the exporter knows and the pinned `Effect` does not.
def marked (n : Nat) (args : Array Expr) (k : Expr) : Option ActionHead :=
  some (.bind ``Effect.log (#[mkRawNatLit n] ++ args) k)

/-- The entries of a table of constants, a list that is written out or one that
    comes to that. -/
partial def entries (e : Expr) (found : Array Expr := #[]) : MetaM (Array Expr) := do
  let e ← withTransparency .all (whnf e)
  if e.isAppOf ``List.nil then return found
  unless e.isAppOf ``List.cons do throwError "a table of constants has its entries written out, as `table!` does"
  let x ← withTransparency .all (whnf e.appFn!.appArg!)
  let some n := x.rawNatLit? | throwError "a table of constants has an entry that is no number"
  entries e.appArg! (found.push (mkRawNatLit n))

partial def hashArgs (e : Expr) : MetaM (Array Expr) := do
  let e ← whnf e
  if e.isAppOf ``List.nil then return #[]
  unless e.isAppOf ``List.cons do throwError "expected a literal list of the parts of a hash"
  let part ← whnfR e.appFn!.appArg!
  let cut ← whnfR part.appArg!
  unless part.isAppOf ``Prod.mk && cut.isAppOf ``Prod.mk do throwError "expected (word, first byte, length)"
  let word := unpaired part.appFn!.appArg!
  let word ← if word.isAppOf ``Surface.BytesN.word then whnfR word else pure word
  return #[scalarArg word,cut.appFn!.appArg!,cut.appArg!] ++ (← hashArgs e.appArg!)

end Tarn.Read
