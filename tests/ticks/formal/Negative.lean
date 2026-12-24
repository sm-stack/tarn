/- A loop over ticks that takes a turn too many, leaves too late or compares
   without the sign, and a head that says other words than the code carries.
   Each change is of one place in the checked runtime or in what the witness
   says of the loop's head, and the check of the arm refuses it. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG Tarn.Kernel

set_option maxRecDepth 16000

namespace Verified

private def refused := refuses tidied.nodes witness cuts code infos
private def stood := stands tidied.nodes witness cuts code infos

/-! ### Where a turn starts and ends -/

-- PUSH1 16, the index, LT.
private def test := [0x60,0x10,0x85,0x10]
-- The rest against the cost, and the jump out.
private def leave := [0x89,0x84,0x12,0x61,0x04,0xe4,0x57]
-- The liquidity and what is carried of it, PUSH2 head, JUMP.
private def back_ := [0x57,0x93,0x61,0x03,0x07,0x56]

theorem original : (stood swapBlock swapInfo test && stood swapBlock swapInfo leave && stood swapBlock swapInfo back_) = true := by decide +kernel

/-- One turn more, or a test that holds past the last. -/
theorem rejectTurns :
    (refused swapBlock swapInfo test [0x60,0x11,0x85,0x10] && refused swapBlock swapInfo test [0x60,0x10,0x85,0x11]) = true := by decide +kernel
/-- The rest and the cost are compared without a sign, or the other way. -/
theorem rejectLeave :
    (refused swapBlock swapInfo leave [0x89,0x84,0x10,0x61,0x04,0xe4,0x57] &&
     refused swapBlock swapInfo leave [0x89,0x84,0x13,0x61,0x04,0xe4,0x57]) = true := by decide +kernel
/-- The turn that changed the liquidity goes on with another word of it. -/
theorem rejectStaleWord : refused swapBlock swapInfo back_ [0x57,0x92,0x61,0x03,0x07,0x56] = true := by decide +kernel
/-- Past the test of the index. -/
theorem rejectUntested : refused swapBlock swapInfo back_ [0x57,0x93,0x61,0x03,0xca,0x56] = true := by decide +kernel

/-! ### What a turn does -/

/-- A step of 61, or one that is extended with zeros. -/
theorem rejectStep :
    (refused swapBlock swapInfo [0x60,0x3c,0x18] [0x60,0x3d,0x18] &&
     refused swapBlock swapInfo [0x01,0x60,0xe8,0x1b,0x60,0xe8,0x1d] [0x01,0x60,0xe8,0x1b,0x60,0xe8,0x1c]) = true := by decide +kernel
/-- `liquidityNet` is read without its sign. -/
theorem rejectNet : refused swapBlock swapInfo [0x60,0x80,0x1d,0x5f,0x81,0x12] [0x60,0x80,0x1c,0x5f,0x81,0x12] = true := by
  decide +kernel
/-- The way down adds what the way up adds. -/
theorem rejectWay : refused swapBlock swapInfo [0x54,0x85,0x61,0x04,0x89] [0x54,0x5f,0x61,0x04,0x89] = true := by decide +kernel

/-! ### What the witness says of the head -/

private def tags : List Tag := ((cuts.joins.get 775).map CState.tags).getD []

/-- The code as it is, with other words at the head. -/
private def refusedAt (tags : List Tag) : Bool :=
  let mem := ((cuts.joins.get 775).map CState.mem).getD []
  !blockHolds tidied.nodes witness {cuts with joins := cuts.joins.put 776 775 ⟨775,tags,mem⟩} code infos swapBlock swapInfo

private def swap (ts : List Tag) (i j : Nat) : List Tag :=
  match ts[i]?, ts[j]? with
  | some a, some b => (ts.set i b).set j a
  | _, _ => []

-- The tick, the rest and the index are at 2 to 4, and the liquidity at 9.
theorem originalHead : tags.length = 11 ∧ refusedAt tags = false := by decide +kernel

/-- Two words of the state change places. -/
theorem rejectSwapped : (refusedAt (swap tags 2 3) && refusedAt (swap tags 3 9) && refusedAt (swap tags 2 4)) = true := by
  decide +kernel
/-- The rest is said to be the amount that the call gave. -/
theorem rejectFirstTurn : refusedAt (tags.set 3 (.word 36)) = true := by decide +kernel
/-- A word is forgotten, or there is one more. -/
theorem rejectLength : (refusedAt tags.tail && refusedAt (.lit 0 :: tags)) = true := by decide +kernel

/-! ### An address and a flag that a loop carries -/

/-- The flag is set to another word, and `most` is compared without a sign. -/
theorem rejectFlag :
    (refused richestBlock richestInfo [0x50,0x60,0x01,0x61,0x01,0x2e] [0x50,0x60,0x02,0x61,0x01,0x2e] &&
     refused richestBlock richestInfo [0x80,0x84,0x12] [0x80,0x84,0x10]) = true := by decide +kernel
/-- An element that is no address goes on. -/
theorem rejectElement : refused richestBlock richestInfo [0x80,0x87,0x10] [0x80,0x87,0x11] = true := by decide +kernel

end Verified
