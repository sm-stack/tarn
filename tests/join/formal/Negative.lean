/- Paths that meet with other words, in another order or at another place than
   the join says, and a state of the join that says other words than the code
   carries. Each change is of one place in the checked runtime or in what the
   witness says, and the check of the arm refuses it. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG Tarn.Kernel

set_option maxRecDepth 16000

namespace Verified

private def refused := refuses tidied.nodes witness cuts code
private def stood := stands tidied.nodes witness cuts code

/-- The joins of an arm: where the JUMPI is, and the state both sides leave. -/
private def meets (a : Arm) : List (Nat × CState) :=
  let rec go : Flow → Nat → List (Nat × CState)
    | _, 0 => []
    | p, n+1 => match cuts.joins.get n with
      | some j => if Nat.ble a.2.pc n && Nat.blt n (a.2.pc+46) then (n,j) :: go p n else go p n
      | none => go p n
  go a.1 code.length

/-! ### What an arm does last -/

-- The sum below its operand, PUSH1 panic, JUMPI, and the words change places.
private def swaps := [0x10,0x60,0xfe,0x57,0x90]
-- y at slot 3, and y in place of x.
private def takes := [0x60,0x03,0x55,0x90,0x50]
-- PUSH1 1, SSTORE, PUSH2 join, JUMP.
private def leaves := [0x60,0x01,0x55,0x61,0x03,0x2b,0x56]

theorem original : (stood pairArm swaps && stood mostArm takes && stood markArm leaves) = true := by decide +kernel

/-- The two words of an arm stay where they were. -/
theorem rejectOrder : refused pairArm swaps [0x10,0x60,0xfe,0x57,0x5b] = true := by decide +kernel
/-- The arm keeps the word that the other arm gives. -/
theorem rejectOther : refused mostArm takes [0x60,0x03,0x55,0x5b,0x50] = true := by decide +kernel
/-- An arm goes to the other arm, or to the join of another method. -/
theorem rejectTarget :
    (refused markArm leaves [0x60,0x01,0x55,0x61,0x03,0x26,0x56] &&
     refused markArm leaves [0x60,0x01,0x55,0x61,0x02,0xfd,0x56]) = true := by decide +kernel
/-- An arm stores its word at a key of the other. -/
theorem rejectKey : refused markArm leaves [0x60,0x00,0x55,0x61,0x03,0x2b,0x56] = true := by decide +kernel

/-! ### What the join says -/

/-- The code as it is, with another state where the paths of `a` meet. -/
private def refusedAt (a : Arm) (f : CState → CState) : Bool :=
  match meets a with
  | [(n,j)] => !check tidied.nodes witness {cuts with joins := cuts.joins.put (n+1) n (f j)} code a.1 a.2 none
  | _ => false

private def tags (f : List Tag → List Tag) (j : CState) : CState := {j with tags := f j.tags}

theorem originalStates : ([pairArm,mostArm,markArm].all fun a => (meets a).length == 1 && !refusedAt a id) = true := by
  decide +kernel

/-- The two words change places, or one of them is said to be an argument. -/
theorem rejectSwapped :
    (refusedAt pairArm (tags List.reverse) && refusedAt pairArm (tags (·.set 0 (.word 4))) &&
     refusedAt mostArm (tags (·.set 0 (.word 4))) && refusedAt mostArm (tags (·.set 0 (.word 36)))) = true := by decide +kernel
/-- One word more or less. -/
theorem rejectLength :
    ([pairArm,mostArm,markArm].all fun a => refusedAt a (tags List.tail) && refusedAt a (tags (.lit 0 :: ·))) = true := by
  decide +kernel
/-- Memory is said to hold a word there. Every cut forgets it. -/
theorem rejectMemory :
    ([pairArm,mostArm,markArm].all fun a => refusedAt a fun j => {j with mem := [.word 0 (.lit 0)]}) = true := by decide +kernel

end Verified
