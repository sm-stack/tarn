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
private def refused := refuses nodes witness cuts code infos batchTransferBlock batchTransferInfo

/-! ### The back edge -/

-- The words of a turn are in the places of the last. LOG3, PUSH1 head, JUMP.
private def back_ := [0xa3,0x60,0xfe,0x56]
private def head := [0x5b,0x83,0x81,0x10,0x61,0x01,0x21,0x57]

theorem original : (stands nodes witness cuts code infos batchTransferBlock batchTransferInfo back_ &&
    stands nodes witness cuts code infos batchTransferBlock batchTransferInfo head) = true := by decide +kernel

/-- To another method, after one turn. -/
theorem rejectOneTurn : refused back_ [0xa3,0x60,0xae,0x56] = true := by decide +kernel
/-- To the code that reverts, after one turn. -/
theorem rejectRevert : refused back_ [0xa3,0x60,0xd7,0x56] = true := by decide +kernel
/-- Into the turn without the test. -/
theorem rejectUntested : refused head [0x5b,0x5b,0x5b,0x5b,0x61,0x01,0x21,0x56] = true := by decide +kernel
/-- Into the bytes of an instruction. -/
theorem rejectNoDest : refused back_ [0xa3,0x60,0xff,0x56] = true := by decide +kernel
/-- No jump at all. -/
theorem rejectFallThrough : refused back_ [0xa3,0x60,0xfe,0x50] = true := by decide +kernel
/-- A word of the last turn stays, at the same height of the stack. -/
theorem rejectStaleWord : refused [0x96,0x87,0x10,0x60] [0x87,0x90,0x10,0x60] = true := by decide +kernel
/-- The event lacks a topic, which stays on the stack. -/
theorem rejectHeight : refused back_ [0xa2,0x60,0xfe,0x56] = true := by decide +kernel

/-! ### The head -/

/-- The loop runs while the index is past the end. -/
theorem rejectTest : refused head [0x5b,0x83,0x81,0x11,0x61,0x01,0x21,0x57] = true := by decide +kernel
/-- The index is compared with itself. -/
theorem rejectBound : refused head [0x5b,0x80,0x81,0x10,0x61,0x01,0x21,0x57] = true := by decide +kernel
/-- The index grows by two, or not at all. -/
theorem rejectStep :
    (refused [0x5b,0x60,0x01,0x81,0x01] [0x5b,0x60,0x02,0x81,0x01] &&
     refused [0x5b,0x60,0x01,0x81,0x01] [0x5b,0x60,0x00,0x81,0x01]) = true := by decide +kernel
/-- The first index, or the first sum, is the size of the calldata. -/
theorem rejectStart :
    (refused [0x57,0x33,0x5f,0x5f] [0x57,0x33,0x36,0x5f] &&
     refused [0x57,0x33,0x5f,0x5f] [0x57,0x33,0x5f,0x36]) = true := by decide +kernel

/-! ### What the witness says of the head -/

private def memory : List Seg := ((cuts.joins.get 254).map CState.mem).getD []

/-- The code as it is, with another state at the head. -/
private def refusedAt (tags : List Tag) (mem := memory) : Bool :=
  !blockHolds nodes witness {cuts with joins := cuts.joins.put 255 254 ⟨254,tags,mem⟩} code infos batchTransferBlock batchTransferInfo

/-- Swap entries `i` and `j`. -/
private def swap (ts : List Tag) (i j : Nat) : List Tag :=
  match ts[i]?, ts[j]? with
  | some a, some b => (ts.set i b).set j a
  | _, _ => []

private def nodeIs (r : Nat) (p : Node → Bool) : Bool := (nodeAt witness.low r).any p

private def tags : List Tag := ((cuts.joins.get 254).map CState.tags).getD []

theorem originalHead : tags.length = 6 ∧ refusedAt tags = false := by decide +kernel

/-- The index and the sum change places. -/
theorem rejectSwapped : refusedAt (swap tags 0 4) = true := by decide +kernel
/-- A word that a turn changes is said to be the zero it starts from. -/
theorem rejectConstant :
    (refusedAt (tags.set 0 (.lit 0)) && refusedAt (tags.set 4 (.lit 0))) = true := by decide +kernel
/-- What a turn computes from the index, the address of its amount, is said
    to be what every turn starts with, in place of the address of the first. -/
theorem rejectHoistedAddress :
    nodeIs 96 (fun | .op .add [50,95] => true | _ => false) = true ∧ nodeIs 95 (fun | .op .shl [94,89] => true | _ => false) = true ∧
      tags[2]? = some (.is 50) ∧ refusedAt (tags.set 2 (.is 96)) = true := by decide +kernel
/-- A word is forgotten, or there is one more. -/
theorem rejectLength : (refusedAt tags.tail && refusedAt (.lit 0 :: tags)) = true := by decide +kernel
/-- There is no state at the head. -/
theorem rejectNoHead :
    blockHolds nodes witness {cuts with joins := .nil} code infos batchTransferBlock batchTransferInfo = false := by
  decide +kernel

/-! ### Memory at the head

Word 32 is the slot of `balances`. It is stored once, before the loop, and
each turn stores the address before it. -/

theorem originalMemory : memory = [.word 32 (.lit 1)] := by decide +kernel
/-- Nothing is said of it, or something else. -/
theorem rejectMemory : (refusedAt tags [] && refusedAt tags [.word 32 (.lit 2)]) = true := by decide +kernel
/-- Word 0 is said to last. A turn writes over it. -/
theorem rejectStaleMemory : refusedAt tags (.word 0 (.lit 1) :: memory) = true := by decide +kernel
/-- Another slot is stored, or none. -/
theorem rejectBaseSlot :
    (refused [0x60,0x01,0x60,0x20,0x52] [0x60,0x00,0x60,0x20,0x52] &&
     refused [0x60,0x01,0x60,0x20,0x52] [0x5b,0x5b,0x5b,0x5b,0x5b]) = true := by decide +kernel

/-! ### The turn and what follows it -/

/-- The amounts are read from the array of those who get them. -/
theorem rejectElement : refused [0x57,0x90,0x87,0x01,0x35] [0x57,0x90,0x84,0x01,0x35] = true := by
  decide +kernel
/-- The two lengths may differ. -/
theorem rejectLengths : refused [0x5b,0x82,0x18,0x60,0xd7] [0x5b,0x80,0x18,0x60,0xd7] = true := by
  decide +kernel
/-- One of the conditions on an array is dropped. -/
theorem rejectDecoder : refused [0x10,0x34,0x17,0x17] [0x10,0x34,0x17,0x50] = true := by decide +kernel
/-- A length is compared with 2^256 - 1 and not with 2^64. -/
theorem rejectUnbounded :
    refused [0x68,1,0,0,0,0,0,0,0,0,0x83,0x10] [0x5f,0x19,0x5b,0x5b,0x5b,0x5b,0x5b,0x5b,0x5b,0x5b,0x83,0x10] = true := by
  decide +kernel
/-- The debit is of nothing. -/
theorem rejectFree : refused [0x84,0x90,0x03,0x90,0x55] [0x5f,0x90,0x03,0x90,0x55] = true := by
  decide +kernel

end Verified
