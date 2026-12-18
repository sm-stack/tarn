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

/--
@ +3:2...12
error: Tarn: use xs ← xs.set i v with a MemArray for a checked write
-/
#guard_msgs (positions := true) in
example (xs : Array U256) (i : Nat) : View U256 := tarn_do_std
  let mut xs := xs
  xs[i] := 0
  return ← xs[i]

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

end StdDoTest
