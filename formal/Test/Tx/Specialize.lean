import Tarn.Tx.Unroll

namespace SpecializeTest
open Tarn Tarn.Tx Tarn.Tx.Link

private def accumulate (i x : Nat) (k : Nat → Entry) := k (wadd x i)
private def answer (x : Nat) : Entry := pure [x]

-- Each copy must see the state left by its predecessor.
example : loop 6 0 (fun i x next => accumulate i x (leave next)) answer =
    turnCopies accumulate answer 6 0 0 := by
  exact unroll 6 0 accumulate answer (fun _ _ => Local.send _)

-- Omitting the last copy changes the observable result.
example (cd : TxCall) (s : Own) :
    loop 6 0 (fun i x next => accumulate i x (leave next)) answer cd s ≠
    turnCopies accumulate answer 5 0 0 cd s := by
  intro h
  have bad : (RunWith.pure [15] s : Run) = .pure [10] s := h
  cases bad

private def writeTurn (i x : Nat) (k : Nat → Entry) : Entry :=
  sstore i x >>= fun _ => k (wadd x 1)

example : loop 7 1 (fun i x next => writeTurn i x (leave next)) answer =
    turnCopies writeTurn answer 7 0 1 :=
  unroll 7 1 writeTurn answer (fun i x =>
    Local.bind (sstore i x) (fun _ k => k (wadd x 1)) (fun _ => Local.send _))

example (x : Nat) : turnCopies accumulate answer (wand x 3) 0 0 =
    chooseCount (wand x 3) (fun n => turnCopies accumulate answer n 0 0) 3 0 :=
  masked x 3 (fun n => turnCopies accumulate answer n 0 0)

example (x : Nat) : turnCopies writeTurn answer (wand x 2) 0 1 =
    chooseCount (wand x 2) (fun n => turnCopies writeTurn answer n 0 1) 2 0 :=
  masked x 2 (fun n => turnCopies writeTurn answer n 0 1)

-- Dropping the highest case would turn a three-step call into two.
example (cd : TxCall) (s : Own) :
    turnCopies accumulate answer (wand 3 3) 0 0 cd s ≠
    chooseCount (wand 3 3) (fun n => turnCopies accumulate answer n 0 0) 2 0 cd s := by
  intro h
  have bad : (RunWith.pure [3] s : Run) = .pure [1] s := h
  cases bad

open Tarn.Tx.DAG

example : Linear (fun i => wadd 4 (wmul 20 i)) 4 20 := by
  exact Linear.plus (Linear.fixed 4) (Linear.scale 20 Linear.index)

example : ¬Linear (fun i => wadd 4 (wmul 20 i)) 4 21 := by
  intro h
  exact (by decide : (24 : Nat) ≠ 25) (h 1)

-- Negative deltas are modular. The cursor remains valid past zero.
example : Linear (fun i => wsub 254 (wmul 2 i)) 254 (W-2) :=
  Linear.minus (Linear.fixed 254) (Linear.scale 2 Linear.index)
    (fun i => Link.mul_lt 2 i) (by decide) (by decide)

/-- info: 'Tarn.Tx.Link.unroll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Link.unroll

/-- info: 'Tarn.Tx.Link.inductionBuffer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Link.inductionBuffer


private def plusSix : Link.Entry :=
  loop 6 0 (fun i x next => leave next (wadd x i)) answer

private def shiftWord : Link.Entry :=
  loop 32 (0 : U256) (fun i x next =>
    leave next (Word256.ofNat (wshr (wsub 254 (wmul 2 i)) x.val))) (fun x => answer x.val)

open Lean Meta Elab in
run_cmd Command.liftTermElabM do
  let term := (← getConstInfo ``plusSix).value!
  let empty ← IO.mkRef 0
  let room ← IO.mkRef 22000
  unless (← Specialize.expand term 500 empty).isNone do throwError "ignored the witness budget"
  unless (← Specialize.expand term 0 room).isNone do throwError "ignored the deployment price"
  let some r ← Specialize.expand term 500 room | throwError "no literal candidate"
  unless ← isDefEq r.expr (mkApp (mkConst ``answer) (mkNatLit 15)) do throwError "wrong fold"
  let word := (← getConstInfo ``shiftWord).value!
  let some r ← Specialize.carry word | throwError "no reverse stride"
  if ((r.expr.getArg! 3).find? (·.isAppOf ``wmul)).isSome then throwError "still multiplying"
  unless ← isDefEq (← inferType (← r.getProof)) (← mkEq word r.expr) do throwError "wrong word law"

end SpecializeTest
