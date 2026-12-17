/-
Check the capture layout independently of code generation. The theorem
covers all runs, including malformed frames and arbitrary continuations.
-/
import Adder.Prelude

namespace Adder.ApPassTest

/-- info: 'Adder.Ap.thin_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Ap.thin_sound

private def loop (body : Ap) (rest : Ap := .ret []) : Ap :=
  .loop (.num 3) [false] [.w (.num 0)] [.num 2] true [10,11,12] body 13 rest

-- State, captured word and count precede the three arrays. A live
-- continuation keeps slot 10, and the read of slot 12 moves from 5 to 4.
example : (loop (.word 6 (.alen 5) (.ret [.w (.num 0), .w (.var 6)]))
    (.ret [.a 10])).thin =
    .loop (.num 3) [false] [.w (.num 0)] [.num 2] true [10,12]
      (.word 6 (.alen 4) (.ret [.w (.num 0), .w (.var 6)])) 13 (.ret [.a 10]) := by
  rfl

-- Only arguments to the nested turn refer to the enclosing frame.
private def nested (i : Nat) : Ap :=
  .loop (.num 1) [] [] [] false [i] (.ret [.a 0]) 6 (.ret [])

example : (loop (nested 5)).thin =
    .loop (.num 3) [false] [.w (.num 0)] [.num 2] true [12] (nested 3) 13 (.ret []) := by
  rfl

example : (loop (.ret [])).thin =
    .loop (.num 3) [false] [.w (.num 0)] [.num 2] true [] (.ret []) 13 (.ret []) := by
  rfl

-- Neither a clobbered capture nor a later allocation permits thinning.
example : (loop (.arr 4 (.alit []) (.ret [.a 5]))).thin =
    loop (.arr 4 (.alit []) (.ret [.a 5])) := by rfl

example : (loop (.ret []) (.arr 14 (.anew (.num 1) (.num 0)) (.ret []))).thin =
    loop (.ret []) (.arr 14 (.anew (.num 1) (.num 0)) (.ret [])) := by rfl

def total (x : Nat) : May (List Nat) := kernel_do
  let a := Array.replicate 4 x
  let b := Array.replicate 4 (wadd x 1)
  let mut acc := a[0]!
  for i in [0:4] do
    acc := wadd acc b[i]!
  return [acc]

plain_kernel total

private def captures : Ap → List Nat
  | .word _ _ p | .arr _ _ p => captures p
  | .loop _ _ _ _ _ ca _ _ _ => ca
  | _ => []

example : captures total.beforeThin = [1, 2] := rfl
example : captures total.body = [2] := rfl
example : total.body = total.beforeThin.thin := total.thinEq

/-- info: 'Adder.ApPassTest.total.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms total.outcome

end Adder.ApPassTest
