/- Checked Lean do expressions, reader integration and syntax diagnostics.
   The Curve loop and its specification live in NewtonSpecTest. -/
import Tarn.Prelude

open Tarn Tarn.Surface

namespace StdDoTest

set_option backward.do.legacy false

def literal : Nat := 17
unsafe def unsafeLiteral : Nat := 29

/-- error: tarn_do: unsupported pure helper 'StdDoTest.unsafeLiteral' -/
#guard_msgs in
run_meta do
  Forward.checkHelpers (← Lean.getEnv) #[``unsafeLiteral]

#guard_msgs in
run_meta do
  let folded ← Read.StdDo.normalize (Lean.mkConst ``literal)
  unless folded.expr.nat? == some 17 do throwError "expected a literal Nat"
  let unsafeResult ← Read.StdDo.normalize (Lean.mkConst ``unsafeLiteral)
  unless unsafeResult.expr.isConstOf ``unsafeLiteral do throwError "unexpected unsafe literal"
  let symbolic ← Read.StdDo.normalize (Lean.mkConst ``W)
  unless symbolic.expr.isConstOf ``W do throwError "unexpected expansion of W"

def addLiteral (n : Nat) := wadd n literal

def useLiteral (n : Nat) : Pure Nat := tarn_do
  return addLiteral n

plain_kernel useLiteral

/-- info: 'StdDoTest.useLiteral.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms useLiteral.outcome

def nested (x y den : U256) : Pure U256 := tarn_do
  let q ← (x * y) / den
  return q

plain_kernel nested

/-- info: 'StdDoTest.nested.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nested.outcome

example (cd : Call) : nested 6 7 3 cd = .ok 14 := by
  simp only [nested.stdCore, Ap.coreSeq, Ap.coreCall]
  rfl

example (cd : Call) : nested 6 7 0 cd = .error (panicPayload 0x12) := by
  simp only [nested.stdCore, Ap.coreSeq, Ap.coreCall]
  rfl

-- A failing multiplication takes precedence over a zero denominator.
example (cd : Call) : nested ⟨2^255, by decide⟩ 2 0 cd = .error (panicPayload 0x11) := by
  simp only [nested.stdCore, Ap.coreSeq, Ap.coreCall]
  rfl

set_option backward.do.legacy true in
def step (y coeff linear d : U256) : Pure U256 := tarn_do
  let next ← (y * y + coeff) / (y + y + linear - d)
  return next

plain_kernel step

-- Exercise all five operators with a checked left, right or both operands.
def mixed (x y : U256) : Pure U256 := tarn_do
  let a ← ((((x + y + x) - y) * x) / y) % x
  let b ← y + (x - (y * (x / (y % (x + y)))))
  return ← ((((a + x) + (b + y)) - (x * y)) * (x + y)) / (x + y) % (y + a)

plain_kernel mixed

-- Keep a checked helper as a separate frame and lift its result.
@[internal] def remainder (x y : U256) : Pure U256 := tarn_do
  return ← (x + y) % (x - y)

def caller (x y : U256) : Pure U256 := tarn_do
  let z ← remainder x y
  return ← z + (x * y)

plain_kernel caller

def wrap (x y : U256) : Pure U256 := tarn_do
  unchecked do
    return x + y

plain_kernel wrap

example (cd : Call) : wrap ⟨2^255, by decide⟩ ⟨2^255, by decide⟩ cd = .ok 0 := by
  simp only [wrap.stdCore, Ap.coreRet]
  rfl

def update (i j : Nat) : Pure Nat := tarn_do
  let mut xs : MemArray Nat := Array.replicate 4 0
  xs ← xs.set i 7
  return ← xs[j]

plain_kernel update

example (cd : Call) : update 1 1 cd = .ok 7 := by
  simp only [update.stdCore, Ap.coreSeq, Ap.coreSet, Ap.coreGet]
  rfl

example (cd : Call) : update 4 1 cd = .error (panicPayload 0x32) := by
  simp only [update.stdCore, Ap.coreSeq, Ap.coreSet, Ap.coreGet]
  rfl

example (cd : Call) : update 1 4 cd = .error (panicPayload 0x32) := by
  simp only [update.stdCore, Ap.coreSeq, Ap.coreSet, Ap.coreGet]
  rfl

-- Only the registered ranges have reader equations.
def arrayLoop (x : Nat) : Pure Nat := tarn_do
  let mut y := x
  for i in #[1, 2, 3] do y := wadd y i
  return y

/-- error: legacy do-loop/ForIn is unsupported in 'StdDoTest.arrayLoop', use tarn_do -/
#guard_msgs in
plain_kernel arrayLoop

/--
@ +2:2...7
error: Tarn: unbounded loops are unsupported, use a bounded for loop
-/
#guard_msgs (positions := true) in
example (n : Nat) : Pure Nat := tarn_do
  while n != 0 do
    break
  return n

/--
@ +2:9...15
error: Tarn: panicking indexing is unsupported, use let x ← xs[i]
-/
#guard_msgs (positions := true) in
example (xs : Array U256) (i : Nat) : Pure U256 := tarn_do
  return xs[i]!

-- Even a bounds proof cannot make an ordinary read pure.
/--
@ +2:9...14
error: Tarn: checked indexing requires an explicit bind, use let x ← xs[i]
-/
#guard_msgs (positions := true) in
example (xs : Array α) (i : Nat) (h : i < xs.size) : Pure α := tarn_do
  return xs[i]

/--
@ +2:15...30
error: Tarn: effects inside && or || can change evaluation order, use an explicit if
-/
#guard_msgs (positions := true) in
example (p : Bool) : Pure Bool := tarn_do
  return p && (← Core.fail [7])

-- An effectful left operand runs unconditionally before short-circuiting.
def shortLhsOr (x y : U256) (p : Nat) : Pure Bool := tarn_do
  return (← x + y) == 0 || p == 1
plain_kernel shortLhsOr

example (cd : Call) : shortLhsOr ⟨2^255, by decide⟩ ⟨2^255, by decide⟩ 1 cd = .error (panicPayload 0x11) := by
  simp only [shortLhsOr.stdCore, Ap.coreSeq, Ap.coreCall, Ap.coreRet]
  rfl

def shortLhsAnd (x y : U256) (p : Nat) : Pure Bool := tarn_do
  return (← x + y) == 0 && p == 1
plain_kernel shortLhsAnd

example (cd : Call) : shortLhsAnd ⟨2^255, by decide⟩ ⟨2^255, by decide⟩ 0 cd = .error (panicPayload 0x11) := by
  simp only [shortLhsAnd.stdCore, Ap.coreSeq, Ap.coreCall, Ap.coreRet]
  rfl

/--
@ +2:18...25
error: Tarn: effects inside && or || can change evaluation order, use an explicit if
-/
#guard_msgs (positions := true) in
example (x y : U256) : Pure Bool := tarn_do
  return true || (← x + y) == 0

/--
@ +2:16...23
error: Tarn: effects inside && or || can change evaluation order, use an explicit if
-/
#guard_msgs (positions := true) in
example (x y : U256) (p q : Bool) : Pure Bool := tarn_do
  return p && ((← x + y) == 0 && q)

/--
@ +2:18...23
error: Tarn: effects inside && or || can change evaluation order, use an explicit if
-/
#guard_msgs (positions := true) in
example (x y : U256) : Pure Bool := tarn_do
  return true && (x + y == 0)

/--
@ +2:10...15
error: Tarn: discarding an array element does not run its action, bind it first and run it explicitly
-/
#guard_msgs (positions := true) in
example (xs : Array (Pure Nat)) : Pure Nat := tarn_do
  let _ ← xs[0]
  return 7

/-- error: Tarn: discarding an array element does not run its action, bind it first and run it explicitly -/
#guard_msgs in
example (xs : Array (May Nat)) : Pure Nat := tarn_do
  let _action ← xs[0]
  return 7

/-- error: tarn_do: non-linear array alias, use indexing or update the original array -/
#guard_msgs in
example (xs : Array Nat) : Pure Nat := tarn_do
  unchecked do
    let ys := xs
    return ys[0]

-- Type abbreviations and transparent wrappers cannot hide an alias or action.
abbrev Pending := Pure Nat

/-- error: Tarn: discarding an array element does not run its action, bind it first and run it explicitly -/
#guard_msgs in
example (xs : Array Pending) : Pure Nat := tarn_do
  let _pending ← xs[0]
  return 7

/-- error: tarn_do: non-linear array alias, use indexing or update the original array -/
#guard_msgs in
example (xs : MemArray Nat) : Pure Nat := tarn_do
  let mut buf := xs
  buf[0] := 1
  return ← xs[0]

/-- error: tarn_do: non-linear array alias, use indexing or update the original array -/
#guard_msgs in
example (xs : Array Nat) : Pure Nat := tarn_do
  let ys := id xs
  return ← ys[0]

-- Pure arithmetic in a Boolean operand needs no explicit branch.
example (x : Nat) : Pure Bool := tarn_do
  return x == 0 || x + 1 == 2

/--
@ +2:10...12
error: Tarn: checked unary minus requires an explicit bind, use ← Checked.Arithmetic.sub 0 x
-/
#guard_msgs (positions := true) in
example (x : IntN 8) : Pure (IntN 8) := tarn_do
  let y ← -x
  return y

def write (i : Nat) : Pure Nat := tarn_do
  let mut xs := Array.replicate 4 1
  xs[i] := 0
  return ← xs[i]

plain_kernel write

/--
@ +2:2...8
error: Tarn: unbounded loops are unsupported, use a bounded for loop
-/
#guard_msgs (positions := true) in
example : Pure Nat := tarn_do
  repeat
    break
  return 0

/--
@ +2:2...5
error: Tarn: try is unsupported, reverts must propagate
-/
#guard_msgs (positions := true) in
example : Pure Nat := tarn_do
  try return 0 catch _ => return 1

-- Both elaborators must preserve a three-field state across a nested
-- break, including a nonzero offset and a stride.
set_option backward.do.legacy false in
def strides (n : Nat) : Pure Nat := tarn_do
  let mut z := n
  let mut a := 1
  let mut b := 2
  for i in [1:7:2] do
    for j in [1:3] do
      if i == n then break
      z := wadd z j
      a := wadd a i
      b := wadd b a
  return wadd z (wadd a b)
plain_kernel strides

set_option backward.do.legacy true in
def stridesOld (n : Nat) : Pure Nat := tarn_do
  let mut z := n
  let mut a := 1
  let mut b := 2
  for i in [1:7:2] do
    for j in [1:3] do
      if i == n then break
      z := wadd z j
      a := wadd a i
      b := wadd b a
  return wadd z (wadd a b)
plain_kernel stridesOld

example : strides = stridesOld := by rw [strides.stdCore, stridesOld.stdCore]

/-- info: 'StdDoTest.stridesOld.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stridesOld.outcome

def noState (n : Nat) : Pure Nat := tarn_do
  for i in [0:4] do
    require! i != n, [123]
  return n
plain_kernel noState

def memory (n : Nat) : Pure Nat := tarn_do
  let mut xs := Array.replicate 4 0
  for i in [0:4] do
    unchecked do
      xs[i] := wadd n i
      if i == n then break
  unchecked do
    return xs[1]
plain_kernel memory

example (cd : Call) : memory 0 cd = .ok 0 := by with_unfolding_all rfl
example (cd : Call) : memory 1 cd = .ok 2 := by with_unfolding_all rfl
example (cd : Call) : write 4 cd = .error (panicPayload 0x32) := by with_unfolding_all rfl

def tuple (n : Nat) : Pure Nat := tarn_do
  let (a, b) ← pure (n, wadd n 1)
  let some z ← pure (some b) | revert! [2]
  let _ ← Pure.loadWord 4
  if z == 3 then return a
  return z
plain_kernel tuple

def fallback (o : Option Nat) : Pure Nat := tarn_do
  let some x ← pure o | return 10
  match some x with
  | some y => return y
  | none => revert! [1]

open Lean Elab Command in
run_cmd do discard <| Tarn.Read.StdDo.equation ``fallback
example (cd : Call) : fallback none cd = .ok 10 := by with_unfolding_all rfl
example (cd : Call) : fallback (some 3) cd = .ok 3 := by with_unfolding_all rfl

set_option backward.do.legacy true in
def explicit (n : Nat) : May (List Nat) := kernel_do
  let mut z := n
  let mut a := 0
  let mut b := n
  for i in [0:4] do
    z := wadd z i
    a := wadd a z
    b := wadd b a
  return [z, a, b]
plain_kernel explicit

set_option backward.do.legacy true in
def sumId (n : Nat) : Nat := Id.run kernel_do
  let mut z := n
  let mut a := 0
  for i in [0:4] do
    z := wadd z i
    a := wadd a z
  return wadd z a

def runId (n : Nat) : May (List Nat) := kernel_do
  return [sumId n]
plain_kernel runId

/-- info: 'StdDoTest.runId.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runId.outcome

-- In legacy do a term-level unchecked block must have a local return.
set_option backward.do.legacy true in
def wrapTerm (x : U256) : Pure U256 := tarn_do
  let n ← unchecked do return x + 1
  return n
example (cd : Call) : wrapTerm U256.max cd = .ok 0 := by with_unfolding_all rfl

set_option backward.do.legacy true in
def lowStride (n : Nat) : May (List Nat) := kernel_do
  let mut z := n
  for i in [2:7:2] do
    z := wadd z i
  return [z]
plain_kernel lowStride
example : lowStride 1 = .ok [13] := by with_unfolding_all rfl

-- Refinement can inline a Pure into an entry with an explicit Call.
def appliedLoop (cd : Call) (n : Nat) : May (List Nat) :=
  (tarn_do
    let mut x := n
    for i in [0:4] do x := wadd x i
    return [x] : Pure (List Nat)) cd
plain_kernel appliedLoop
/-- info: 'StdDoTest.appliedLoop.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms appliedLoop.outcome

-- Range indices are natural numbers even beyond the largest word.
def offset (lo hi : Nat) : Pure Nat := tarn_do
  let mut v := 0
  for i in [lo:hi] do v := i
  return v

open Lean Elab Command in
run_cmd do discard <| Tarn.Read.StdDo.equation ``offset
example (cd : Call) : offset (2^256) (2^256 + 1) cd = .ok (2^256) := by
  rw [offset.stdCore]
  with_unfolding_all rfl

def matchProd (x : Nat) : Pure Nat := tarn_do
  match (x, x) with
  | (a, b) => return wadd a b
plain_kernel matchProd

-- Element type abbreviations such as Field384.Limb := Nat stay readable as arrays.
abbrev Limb := Nat
def limbArrayRead (x : Nat) : Pure Limb := tarn_do
  let mut table := Array.replicate 4 0
  let mut pos := 0
  unchecked do
    table[0] := x
    for _ in [0:1] do
      let v : Limb := table[0]
      pos := wadd pos v
    return pos
plain_kernel limbArrayRead

def sharedTable (x : Nat) : Pure Nat := tarn_do
  let table := #[x, 1, 2, 3]
  let mut acc := 0
  unchecked do
    for i in [0:2] do
      acc := wadd acc (wadd table[i] table[wadd i 1])
    return acc
plain_kernel sharedTable

def readLane (xs : Array Nat) (i : Nat) : Pure Nat := tarn_do
  let some w ← Tarn.Core.preArray .bls12G1Msm xs 0 xs.size i | revert! stringPayload "msm"
  return w

def fourLanes (xs : Array Nat) : Pure (Nat × Nat × Nat × Nat) := tarn_do
  return (← readLane xs 1, ← readLane xs 2, ← readLane xs 3, ← readLane xs 4)

def sharedInput (x : Nat) : Pure (Nat × Nat × Nat × Nat) := tarn_do
  return ← fourLanes #[x, 2, 3, 4, 5]
plain_kernel sharedInput

-- Both programs should allocate one input buffer outside any loop.
private def bufferLoopFlags : Ap → List Bool
  | .ret _ => []
  | .arr _ (.anew ..) k => false :: bufferLoopFlags k
  | .loop _ _ _ _ _ _ b _ k => (bufferLoopFlags b).map (fun _ => true) ++ bufferLoopFlags k
  | .join _ a b _ _ k => bufferLoopFlags a ++ bufferLoopFlags b ++ bufferLoopFlags k
  | .arr _ _ k | .word _ _ k | .req _ _ _ _ k | .call _ _ _ _ k => bufferLoopFlags k

#guard bufferLoopFlags sharedTable.raw == [false]
#guard bufferLoopFlags sharedInput.raw == [false]

-- A table of numerals is read where it is used. Named across a branch it would
-- be a second array in the state of the code below, which has no layout.
def branchTable (x : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut s := Array.replicate 2 (0 : Nat)
    let table := #[5, 11, 21]
    if x == 0 then s[0] := 1
    else s[1] := x
    s[0] := table[x]
    return wadd s[0] s[1]
plain_kernel branchTable

-- So is one of words.
def branchWords (x : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut s := Array.replicate 2 (0 : Nat)
    let table : Array U256 := #[5, 11, 21]
    if x == 0 then s[0] := 1
    else s[1] := x
    s[0] := table[x].val
    return wadd s[0] s[1]
plain_kernel branchWords

-- One entry that is computed keeps the array named: see sharedTable.
def branchComputed (x : Nat) : Pure Nat := tarn_do
  unchecked do
    let mut s := Array.replicate 2 (0 : Nat)
    let table := #[x, 11, 21]
    if x == 0 then s[0] := 1
    else s[1] := x
    s[0] := table[x]
    return wadd s[0] s[1]
plain_kernel branchComputed

-- The arrays bound above the first branch.
private def aboveBranch : Ap → Nat
  | .arr _ _ k => aboveBranch k + 1
  | .word _ _ k | .req _ _ _ _ k | .call _ _ _ _ k => aboveBranch k
  | .ret _ | .join .. | .loop .. => 0

#guard aboveBranch branchTable.raw == 1
#guard aboveBranch branchWords.raw == 1
-- The buffer of the table and its three writes.
#guard aboveBranch branchComputed.raw == 5

run_meta do
  let nat := Lean.mkConst ``Nat
  let listOf (ty : Lean.Expr) (xs : List Lean.Expr) := Lean.mkApp2 (.const ``List.toArray [0]) ty
    (xs.foldr (Lean.mkApp3 (.const ``List.cons [0]) ty) (.app (.const ``List.nil [0]) ty))
  let list := listOf nat
  let five := Lean.mkNatLit 5
  let computed := Lean.mkApp (Lean.mkConst ``Nat.succ) five
  for (xs, expected) in [([five, Lean.mkRawNatLit 7], true), ([], false), ([five, computed], false)] do
    unless Read.numeralArray (list xs) == expected do throwError "unexpected answer for {list xs}"
  -- A literal of another type is no numeral here, though `Expr.nat?` takes it.
  for (ty, expected) in [(``U256, true), (``Bytes32, true), (``Address, false)] do
    let ty := Lean.mkConst ty
    let inst ← Lean.Meta.synthInstance (Lean.mkApp2 (.const ``OfNat [0]) ty (Lean.mkRawNatLit 5))
    let x := Lean.mkApp3 (.const ``OfNat.ofNat [0]) ty (Lean.mkRawNatLit 5) inst
    unless x.nat?.isSome && Read.numeralArray (listOf ty [x]) == expected do
      throwError "unexpected answer for {listOf ty [x]}"
  -- Two uses, or one under a binder, keep any other array named.
  let array := Lean.mkApp (.const ``Array [0]) nat
  let twice := Lean.mkApp2 (.bvar 5) (.bvar 0) (.bvar 0)
  unless Read.inlineArray array (list [five]) twice && !Read.inlineArray array (list [computed]) twice do
    throwError "unexpected choice of the arrays to inline"

-- Nat comparisons returned as Bool stay in a Core branch before Bool.toNat reduces.
def natBeqReturn (x : Nat) : Pure Bool := tarn_do
  if x = 0 then return false
  else return x == 1
plain_kernel natBeqReturn

-- Pure := bindings must not silently capture checked actions as delayed thunks.
/--
@ +2:12...17
error: Tarn: '_z' binds a checked operation or action with ':=', use '←' instead
-/
#guard_msgs (positions := true) in
example (x y : U256) : Pure U256 := tarn_do
  let _z := x + y
  return x

/--
@ +2:12...17
error: Tarn: '_z' binds a checked operation or action with ':=', use '←' instead
-/
#guard_msgs (positions := true) in
example (x : U256) : Pure U256 := tarn_do
  let _z := x + 1
  return x

/--
@ +2:16...21
error: Tarn: '_z' binds a checked operation or action with ':=', use '←' instead
-/
#guard_msgs (positions := true) in
example (x y : U256) : Pure U256 := tarn_do
  let mut _z := x + y
  return x

-- Nested ← inside := executes the action, so the binding itself stays pure.
def nestedPureLet (x y : U256) : Pure Nat := tarn_do
  let z := wadd (← x + y).val 1
  return z
plain_kernel nestedPureLet

set_option backward.do.legacy true in
def nestedPureLetLegacy (x y : U256) : Pure Nat := tarn_do
  let z := wadd (← x + y).val 1
  return z
plain_kernel nestedPureLetLegacy

-- Reset synthInstanceCache across Pure's wrapping Nat (+) removal/restoration.
section NatCache
open Tarn.Surface.Pure

def wrappingBefore (a b : Nat) : Nat := a + b

def mathInside (a b : Nat) : Pure Nat := tarn_do
  let s := a + b
  return s

def wrappingAfter (a b : Nat) : Nat := a + b

example : wrappingBefore (2^255) (2^255) = 0 := by rfl
example (cd : Call) : mathInside (2^255) (2^255) cd = .ok (2^256) := by
  with_unfolding_all rfl
example : wrappingAfter (2^255) (2^255) = 0 := by rfl
end NatCache

-- Pin Pure / pure elaboration and wrong-type diagnostics.
section PureName
def pureRet (x : U256) : Pure U256 := tarn_do
  let y ← pure x
  return y
plain_kernel pureRet

/--
error: Type mismatch
  x
has type
  U256
but is expected to have type
  Surface.Pure U256
-/
#guard_msgs in
def pureMismatch (x : U256) : Pure U256 := x
end PureName

-- Check every normalization lemma, including both elaborators.
open Lean in
run_cmd do
  for (name, d) in (← getEnv).constants do
    if (`Tarn.Read.StdDo).isPrefixOf name && d.isTheorem then
      let deps ← collectAxioms name
      unless deps.all (#[``propext, ``Quot.sound].contains ·) do
        throwError "{name} depends on {deps}"

end StdDoTest
