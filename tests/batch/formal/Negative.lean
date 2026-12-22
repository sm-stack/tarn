/- Loops that lose their place, their sum or their end, and arrays that are
   read where they are not. Each change is of one place in the checked
   runtime or in what the witness says of the loop's head, and the check of
   the arm refuses it. -/
import Spec
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG Tarn.Kernel

set_option maxRecDepth 16000

namespace Verified

private def nodes := tidied.nodes
private def refused := refuses nodes witness cuts code batchTransferArm

/-! ### The back edge -/

-- The words of a turn are in the places of the last. LOG3, PUSH2 head, JUMP.
private def back_ := [0xa3,0x61,0x00,0xbb,0x56]
private def head := [0x5b,0x84,0x84,0x10,0x61,0x00,0xe3,0x57]

theorem original : (stands nodes witness cuts code batchTransferArm back_ &&
    stands nodes witness cuts code batchTransferArm head) = true := by decide +kernel

/-- To another method, after one turn. -/
theorem rejectOneTurn : refused back_ [0xa3,0x61,0x01,0x66,0x56] = true := by decide +kernel
/-- To the start of the loop, where the words are set to zero again. -/
theorem rejectRestart : refused back_ [0xa3,0x61,0x00,0xb3,0x56] = true := by decide +kernel
/-- Past the test. -/
theorem rejectUntested : refused back_ [0xa3,0x61,0x00,0xe3,0x56] = true := by decide +kernel
/-- Into the bytes of an instruction. -/
theorem rejectNoDest : refused back_ [0xa3,0x61,0x00,0xbc,0x56] = true := by decide +kernel
/-- No jump at all. -/
theorem rejectFallThrough : refused back_ [0xa3,0x61,0x00,0xbb,0x50] = true := by decide +kernel
/-- A word of the last turn stays, at the same height of the stack. -/
theorem rejectStaleWord : refused [0x94,0x85,0x10,0x61] [0x85,0x90,0x10,0x61] = true := by decide +kernel
/-- The event lacks a topic, which stays on the stack. -/
theorem rejectHeight : refused back_ [0xa2,0x61,0x00,0xbb,0x56] = true := by decide +kernel

/-! ### The head -/

/-- The loop runs while the index is past the end. -/
theorem rejectTest : refused head [0x5b,0x84,0x84,0x11,0x61,0x00,0xe3,0x57] = true := by decide +kernel
/-- The index is compared with itself. -/
theorem rejectBound : refused head [0x5b,0x83,0x84,0x10,0x61,0x00,0xe3,0x57] = true := by decide +kernel
/-- The index grows by two, or not at all. -/
theorem rejectStep :
    (refused [0x5b,0x60,0x01,0x84,0x01] [0x5b,0x60,0x02,0x84,0x01] &&
     refused [0x5b,0x60,0x01,0x84,0x01] [0x5b,0x60,0x00,0x84,0x01]) = true := by decide +kernel
/-- The first index, or the first sum, is the size of the calldata. -/
theorem rejectStart :
    (refused [0x5b,0x33,0x5f,0x5f] [0x5b,0x33,0x36,0x5f] &&
     refused [0x5b,0x33,0x5f,0x5f] [0x5b,0x33,0x5f,0x36]) = true := by decide +kernel

/-! ### What the witness says of the head -/

/-- The code as it is, with another state at the head. -/
private def refusedAt (tags : List Tag) : Bool :=
  !check nodes witness {cuts with joins := cuts.joins.put 188 187 (cut 187 tags)} code
    batchTransferArm.1 batchTransferArm.2 none

/-- Swap entries `i` and `j`. -/
private def swap (ts : List Tag) (i j : Nat) : List Tag :=
  match ts[i]?, ts[j]? with
  | some a, some b => (ts.set i b).set j a
  | _, _ => []

private def tags : List Tag := ((cuts.joins.get 187).map CState.tags).getD []

theorem originalHead : tags.length = 6 ∧ refusedAt tags = false := by decide +kernel

/-- The index and the sum change places. -/
theorem rejectSwapped : refusedAt (swap tags 2 3) = true := by decide +kernel
/-- A word that a turn changes is said to be the zero it starts from. -/
theorem rejectConstant :
    (refusedAt (tags.set 2 (.lit 0)) && refusedAt (tags.set 3 (.lit 0))) = true := by decide +kernel
/-- A word is forgotten, or there is one more. -/
theorem rejectLength : (refusedAt tags.tail && refusedAt (.lit 0 :: tags)) = true := by decide +kernel
/-- There is no state at the head. -/
theorem rejectNoHead :
    check nodes witness {cuts with joins := .nil} code batchTransferArm.1 batchTransferArm.2 none = false := by
  decide +kernel

/-! ### The turn and what follows it -/

/-- An amount is read one word on. -/
theorem rejectElement : refused [0x90,0x60,0x24,0x84,0x01] [0x90,0x60,0x44,0x84,0x01] = true := by
  decide +kernel
/-- The two lengths may differ. -/
theorem rejectLengths : refused [0x50,0x84,0x14,0x61,0x00,0xb3] [0x50,0x80,0x14,0x61,0x00,0xb3] = true := by
  decide +kernel
/-- One of the conditions on an array is dropped. -/
theorem rejectDecoder : refused [0x11,0x34,0x17,0x17] [0x11,0x34,0x17,0x50] = true := by decide +kernel
/-- The debit is of nothing. -/
theorem rejectFree : refused [0x83,0x90,0x03,0x91,0x50,0x55] [0x5f,0x90,0x03,0x91,0x50,0x55] = true := by
  decide +kernel

end Verified
