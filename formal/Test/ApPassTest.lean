/-
Check scheduling and capture layouts independently of code generation,
then exercise the reader and the kernel-checked literal equations.
-/
import Tarn.Prelude

namespace Tarn.ApPassTest

/-- info: 'Tarn.Ap.thin_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Tarn.Ap.thin_sound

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

/-- info: 'Tarn.ApPassTest.total.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms total.outcome

/-- info: 'Tarn.Ap.guardArms_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Ap.guardArms_sound
/-- info: 'Tarn.Ap.consumerJoin_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Ap.consumerJoin_sound
/-- info: 'Tarn.Ap.schedule_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Ap.schedule_sound
/-- info: 'Tarn.Ap.scheduleFns_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Ap.scheduleFns_sound

/-- info: 'Tarn.Ap.Schedule.Buffer.liftEq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Ap.Schedule.Buffer.liftEq
/-- info: 'Tarn.Ap.scheduleFrom_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Ap.scheduleFrom_sound
/-- info: 'Tarn.Read.scheduleRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Read.scheduleRun
/-- info: 'Tarn.Read.scheduleFnsRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Read.scheduleFnsRun

private def test : Cnd := .lt (.var 1) (.num 3)
private def update : Ap := .arr 2 (.aset 0 (.num 0) (.var 1)) (.ret [.a 2])
private def choice (a b : Ap) : Ap := .join test a b [true] 3 (.ret [.a 3])
private def storeLoop (n : E) : Ap :=
  .loop n [true] [.a 0] [.var 1] false []
    (.arr 2 (.aset 0 (.num 0) (.var 1)) (.ret [.w (.num 0), .a 2])) 3 (.ret [.a 3])

-- The seed supplies the array. Only the word is captured.
example : Ap.guardArms 2 (choice update (.ret [.a 0])) = storeLoop (Ap.Schedule.pos test) := rfl
example : Ap.guardArms 2 (choice (.ret [.a 0]) update) = storeLoop (Ap.Schedule.neg test) := rfl
example : Ap.schedule true [] 2 (choice update update) = choice update update := rfl
example : Ap.schedule false [] 2 (choice update update) =
    .word 3 (.of (Ap.Schedule.pos test))
      (.loop (.var 3) [true] [.a 0] [.var 1] false []
        (.arr 2 (.aset 0 (.num 0) (.var 1)) (.ret [.w (.num 0), .a 2])) 4
        (.loop (.op1 .iszero (.var 3)) [true] [.a 4] [.var 1] false []
          (.arr 2 (.aset 0 (.num 0) (.var 1)) (.ret [.w (.num 0), .a 2])) 5 (.ret [.a 5]))) := rfl

-- A word the arm starts from is read in the state. Only the other is captured.
private def grow : Ap := .word 2 (.of (.op2 .add (.var 0) (.var 1))) (.ret [.w (.var 2)])
example : Ap.guardArms 2 (.join test grow (.ret [.w (.var 0)]) [false] 3 (.ret [.w (.var 3)])) =
    .loop (Ap.Schedule.pos test) [false] [.w (.var 0)] [.var 1] false []
      (.word 2 (.of (.op2 .add (.var 0) (.var 1))) (.ret [.w (.num 0), .w (.var 2)])) 3 (.ret [.w (.var 3)]) := rfl

-- An arm that needs the enclosing countdown cannot run in a one-turn frame.
private def clockStore : Ap := .arr 2 (.aset 0 .turns (.num 0)) (.ret [.a 2])
example : Ap.guardArms 2 (choice clockStore (.ret [.a 0])) = choice clockStore (.ret [.a 0]) := rfl

-- The exit flag already guards this store. Do not add a loop around it.
private def stop : Ap :=
  .join test (.ret [.w (.num 1), .a 0])
    (.arr 2 (.aset 0 (.num 0) (.var 1)) (.ret [.w (.num 0), .a 2]))
    [false,true] 3 (.ret [.w (.var 3), .a 4])
example : Ap.schedule false [] 2 stop = stop := rfl

private def hash (i : Nat) : Ap := .word 4 (.ahash i (.num 0) (.num 1) 32) (.ret [.w (.var 4)])
example : Ap.consumerJoin (.join test (.ret [.a 0]) (.ret [.a 2]) [true] 3 (hash 3)) =
    .join test (hash 0) (hash 2) [false] 3 (.ret [.w (.var 3)]) := rfl

private def fresh (n : Nat) (p : Ap) : Ap := .arr 3 (.anew (.num n) (.num 0)) p
private def size : Ap := .word 4 (.alen 3) (.ret [.w (.var 4)])
example : Ap.consumerJoin (.join test (fresh 2 (.ret [.a 3])) (fresh 5 (.ret [.a 3])) [true] 3 size) =
    .join test (fresh 2 size) (fresh 5 size) [false] 3 (.ret [.w (.var 3)]) := rfl

-- Lift the captured length, reset the touched cell and shift the result.
example : Ap.schedule false [] 0
    (.loop (.num 4) [false] [.w (.num 0)] [.num 8] false []
      (.arr 2 (.anew (.var 1) (.num 0)) (.arr 3 (.aset 2 (.var 0) (.num 1))
        (.ret [.w (.num 0), .w (.var 0)]))) 0 (.ret [.w (.var 0)])) =
    .arr 0 (.anew (.num 8) (.num 0))
      (.loop (.num 4) [true,false] [.a 0,.w (.num 0)] [.num 8] false []
        (.arr 4 (.aset 0 (.var 1) (.num 1)) (.arr 5 (.aset 4 (.var 1) (.num 0))
          (.ret [.w (.num 0), .a 5, .w (.var 1)]))) 0 (.ret [.w (.var 1)])) := rfl

-- Reusing a word slot after the store would change the index at reset.
private def overwrite : Ap :=
  .loop (.num 4) [false] [.w (.num 0)] [] false []
    (.arr 1 (.anew (.num 8) (.num 0)) (.arr 2 (.aset 1 (.var 0) (.num 1))
      (.word 0 (.of (.num 3)) (.ret [.w (.num 0), .w (.var 0)])))) 0 (.ret [.w (.var 0)])
example : Ap.schedule false [] 0 overwrite = overwrite := rfl

private def checked : Ap := .req true test [] [] (.ret [.w (.var 1)])
private def call (i : Nat) : Ap := .call i [.a 0,.w (.var 1)] [false] 2 (.ret [.w (.var 2)])
private def conditional : Ap :=
  .join test (call 1) (.ret [.w (.num 0)]) [false] 3 (.ret [.w (.var 3)])

-- A requirement two calls away forces a guard even for a word result.
example : Ap.schedule false [true,false] 2 conditional = conditional := rfl
example : Ap.scheduleFns false [([true,false],checked),([true,false],call 0),([true,false],conditional)] =
    [([true,false],checked),([true,false],call 0),([true,false],
      .loop (Ap.Schedule.pos test) [false] [.w (.num 0)] [.var 1] false [0]
        (.call 1 [.a 2,.w (.var 1)] [false] 3 (.ret [.w (.num 0),.w (.var 3)]))
        3 (.ret [.w (.var 3)]))] := rfl

@[internal] def updateIf (a : Array Nat) (x : Nat) : May (Array Nat) := kernel_do
  let mut b := a
  if x < 3 then
    b := b.set! 0 x
  return b

def guarded (x : Nat) : May (List Nat) := kernel_do
  let mut a ← updateIf (Array.replicate 2 0) x
  if x = 9 then
    a := a.set! 1 x
  return [a[0]!, a[1]!]

plain_kernel guarded

example : (scheduled% guarded) = (guarded.fns, guarded.body) := rfl
example : guarded.fns = Ap.scheduleFns false guarded.rawFns := guarded.scheduleFnsEq
example : guarded.body = Ap.schedule false (Ap.effectsOf guarded.fns) 0 guarded.raw := guarded.scheduleEq

private def hasLoop := Ap.Schedule.any fun | .loop .. => true | _ => false
example : hasLoop guarded.raw = false := rfl
example : hasLoop guarded.body = true := rfl
example : guarded.fns.any (fun fn => hasLoop fn.2) = true := rfl

/-- info: 'Tarn.ApPassTest.guarded.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms guarded.outcome

end Tarn.ApPassTest
