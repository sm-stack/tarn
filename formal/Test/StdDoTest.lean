/- Checked Lean do expressions, reader integration and syntax diagnostics.
   The Curve loop and its specification live in NewtonSpecTest. -/
import Tarn.Prelude

open Tarn Tarn.Surface

namespace StdDoTest

set_option backward.do.legacy false

def nested (x y den : U256) : View U256 := tarn_do_std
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
def step (y coeff linear d : U256) : View U256 := tarn_do_std
  let next ← (y * y + coeff) / (y + y + linear - d)
  return next

plain_kernel step

-- Exercise all five operators with a checked left, right or both operands.
def mixed (x y : U256) : View U256 := tarn_do_std
  let a ← ((((x + y + x) - y) * x) / y) % x
  let b ← y + (x - (y * (x / (y % (x + y)))))
  return ← ((((a + x) + (b + y)) - (x * y)) * (x + y)) / (x + y) % (y + a)

plain_kernel mixed

-- Keep a checked helper as a separate frame and lift its result.
@[internal] def remainder (x y : U256) : View U256 := tarn_do_std
  return ← (x + y) % (x - y)

def caller (x y : U256) : View U256 := tarn_do_std
  let z ← remainder x y
  return ← z + (x * y)

plain_kernel caller

def wrap (x y : U256) : View U256 := tarn_do_std
  unchecked do
    return x + y

plain_kernel wrap

example (cd : Call) : wrap ⟨2^255, by decide⟩ ⟨2^255, by decide⟩ cd = .ok 0 := by
  simp only [wrap.stdCore, Ap.coreRet]
  rfl

def update (i j : Nat) : View Nat := tarn_do_std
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

-- Opting in must not authorize other ForIn instances.
def arrayLoop (x : Nat) : View Nat := tarn_do_std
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
example (n : Nat) : View Nat := tarn_do_std
  while n != 0 do
    break
  return n

/--
@ +2:9...15
error: Tarn: panicking indexing is unsupported, use let x ← xs[i]
-/
#guard_msgs (positions := true) in
example (xs : Array U256) (i : Nat) : View U256 := tarn_do_std
  return xs[i]!

-- Even a bounds proof cannot make an ordinary read pure.
/--
@ +2:9...14
error: Type mismatch
  xs[i]
has type
  May α
but is expected to have type
  α
-/
#guard_msgs (positions := true) in
example (xs : Array α) (i : Nat) (h : i < xs.size) : View α := tarn_do_std
  return xs[i]

def write (i : Nat) : View Nat := tarn_do_std
  let mut xs := Array.replicate 4 1
  xs[i] := 0
  return ← xs[i]

plain_kernel write

/--
@ +2:2...8
error: Tarn: unbounded loops are unsupported, use a bounded for loop
-/
#guard_msgs (positions := true) in
example : View Nat := tarn_do_std
  repeat
    break
  return 0

/--
@ +2:2...5
error: Tarn: try is unsupported, reverts must propagate
-/
#guard_msgs (positions := true) in
example : View Nat := tarn_do_std
  try return 0 catch _ => return 1

-- Both elaborators must preserve a three-field state across a nested
-- break, including a nonzero offset and a stride.
set_option backward.do.legacy false in
def strides (n : Nat) : View Nat := tarn_do_std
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
def stridesOld (n : Nat) : View Nat := tarn_do_std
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

def noState (n : Nat) : View Nat := tarn_do_std
  for i in [0:4] do
    require! i != n, [123]
  return n
plain_kernel noState

def memory (n : Nat) : View Nat := tarn_do_std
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

def tuple (n : Nat) : View Nat := tarn_do_std
  let (a, b) ← pure (n, wadd n 1)
  let some z ← pure (some b) | revert! [2]
  let _ ← View.loadWord 4
  if z == 3 then return a
  return z
plain_kernel tuple

def fallback (o : Option Nat) : View Nat := tarn_do_std
  let some x ← pure o | return 10
  match some x with
  | some y => return y
  | none => revert! [1]

open Lean Elab Command in
run_cmd do discard <| Tarn.Read.StdDo.equation ``fallback
example (cd : Call) : fallback none cd = .ok 10 := by with_unfolding_all rfl
example (cd : Call) : fallback (some 3) cd = .ok 3 := by with_unfolding_all rfl

set_option backward.do.legacy true in
def explicit (n : Nat) : May (List Nat) := kernel_do_std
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
def sumId (n : Nat) : Nat := Id.run kernel_do_std
  let mut z := n
  let mut a := 0
  for i in [0:4] do
    z := wadd z i
    a := wadd a z
  return wadd z a

def runId (n : Nat) : May (List Nat) := kernel_do_std
  return [sumId n]
plain_kernel runId

/-- info: 'StdDoTest.runId.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runId.outcome

-- In legacy do a term-level unchecked block must have a local return.
set_option backward.do.legacy true in
def wrapTerm (x : U256) : View U256 := tarn_do_std
  let n ← unchecked do return x + 1
  return n
example (cd : Call) : wrapTerm U256.max cd = .ok 0 := by with_unfolding_all rfl

set_option backward.do.legacy true in
def lowStride (n : Nat) : May (List Nat) := kernel_do_std
  let mut z := n
  for i in [2:7:2] do
    z := wadd z i
  return [z]
plain_kernel lowStride
example : lowStride 1 = .ok [13] := by with_unfolding_all rfl

set_option backward.do.legacy true in
def early (n : Nat) : View Nat := tarn_do_std
  let mut y := 1
  for i in [0:8] do
    if i == n then return y
    y := wadd y 2
  return 8
plain_kernel early
example (cd : Call) : early 3 cd = .ok 7 := by with_unfolding_all rfl

def matchProd (x : Nat) : View Nat := tarn_do_std
  match (x, x) with
  | (a, b) => return wadd a b
plain_kernel matchProd

-- Check all normalization lemmas, including those used only in differential mode.
open Lean in
run_cmd do
  for (name, d) in (← getEnv).constants do
    if (`Tarn.Read.StdDo).isPrefixOf name && d.isTheorem then
      let deps ← collectAxioms name
      unless deps.all (#[``propext, ``Quot.sound].contains ·) do
        throwError "{name} depends on {deps}"

end StdDoTest
