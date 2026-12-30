/- A piece, a reply, a way out of a loop or a length of the runtime that is
   another one. Each change is of one place in the checked code, and the check
   of the method refuses it. -/
import Statements
import Tarn.Tx.Patch
import Tarn.Tx.Tidying

open Tarn.Tx Tarn.Tx.DAG Tarn.Kernel

set_option maxRecDepth 16000

namespace Verified

private def refused := refuses tidied.nodes witness cuts code infos
private def stood := stands tidied.nodes witness cuts code infos

/-! ### Pieces shorter than a word -/

-- The first word of the two goes to where the two bytes end.
private def second := [0x60,0x04,0x35,0x60,0x42,0x52]
-- The length in front of them, and that of the hash, which starts at the 30th
-- byte.
private def length_ := [0x60,0x42,0x60,0x20,0x52]
private def hashed := [0x60,0x42,0x60,0x1e,0x20]
-- The caller, 12 bytes up, and the 20 bytes that this adds.
private def caller_ := [0x60,0x60,0x1b,0x85,0x52]
private def twenty := [0x60,0x14,0x01]

theorem originalPieces :
    ([second,length_].all (stood encodeBlock encodeInfo) && stood digestBlock digestInfo hashed &&
     [caller_,twenty].all (stood fallback1Block fallback1Info)) = true := by decide +kernel

/-- The word one byte early or late, or a whole word after the first. -/
theorem rejectPlace :
    (refused encodeBlock encodeInfo second [0x60,0x04,0x35,0x60,0x41,0x52] &&
     refused encodeBlock encodeInfo second [0x60,0x04,0x35,0x60,0x43,0x52] &&
     refused encodeBlock encodeInfo second [0x60,0x04,0x35,0x60,0x60,0x52]) = true := by decide +kernel
/-- 65 bytes or 96 in place of 66. -/
theorem rejectLength :
    (refused encodeBlock encodeInfo length_ [0x60,0x60,0x60,0x20,0x52] &&
     refused digestBlock digestInfo hashed [0x60,0x41,0x60,0x1e,0x20] &&
     refused digestBlock digestInfo hashed [0x60,0x60,0x60,0x1e,0x20]) = true := by decide +kernel
/-- Another part of the caller's word, and 19 bytes or 32 of it. -/
theorem rejectCaller :
    (refused fallback1Block fallback1Info caller_ [0x60,0x58,0x1b,0x85,0x52] &&
     refused fallback1Block fallback1Info twenty [0x60,0x13,0x01] &&
     refused fallback1Block fallback1Info twenty [0x60,0x20,0x01]) = true := by decide +kernel

/-! ### The bytes of a reply -/

-- The size of the reply below 2^64.
private def few := [0x3d,0x8b,0x81,0x10,0x61]
-- A zero where they end, and RETURNDATACOPY from 0 on to byte 0x60.
private def replied := [0x5f,0x60,0x60,0x5f,0x84,0x93,0x52,0x3e]
-- The same without a zero, to byte 0x40.
private def alone := [0x80,0x5f,0x60,0x40,0x3e]
private def reverts_ := [0x60,0x20,0x52,0x5f,0xfd]

theorem originalReplies :
    ([few,replied].all (stood executeBlock executeInfo) && [alone,reverts_].all (stood simulateBlock simulateInfo)) = true := by
  decide +kernel

/-- The test of the size the other way round. -/
theorem rejectFew : refused executeBlock executeInfo few [0x3d,0x8b,0x81,0x11,0x61] = true := by decide +kernel
/-- Bytes of the calldata, to another place, from another one of the reply. -/
theorem rejectReplied :
    (refused executeBlock executeInfo replied [0x5f,0x60,0x60,0x5f,0x84,0x93,0x52,0x37] &&
     refused executeBlock executeInfo replied [0x5f,0x60,0x40,0x5f,0x84,0x93,0x52,0x3e] &&
     refused executeBlock executeInfo replied [0x80,0x60,0x60,0x5f,0x84,0x93,0x52,0x3e]) = true := by decide +kernel
/-- The calldata again, more or fewer bytes, and a return in place of the
    revert. -/
theorem rejectAlone :
    (refused simulateBlock simulateInfo alone [0x80,0x5f,0x60,0x40,0x37] &&
     refused simulateBlock simulateInfo alone [0x81,0x5f,0x60,0x40,0x3e] &&
     refused simulateBlock simulateInfo reverts_ [0x60,0x20,0x52,0x5f,0xf3]) = true := by decide +kernel

-- The reply of the first call to 0, to be sent to the second.
private def passed := [0x81,0x5f,0x5f,0x3e]

theorem originalPassed : stood relayedBlock relayedInfo passed = true := by decide +kernel

/-- Another length, and the calldata. -/
theorem rejectPassed :
    (refused relayedBlock relayedInfo passed [0x80,0x5f,0x5f,0x3e] &&
     refused relayedBlock relayedInfo passed [0x81,0x5f,0x5f,0x37]) = true := by decide +kernel

/-! ### The way out of a loop -/

-- The next module and the last one take their places, and the turn leaves.
private def leaves := [0x92,0x85,0x16,0x92,0x91,0x60,0xfa,0x56]
-- Whether the next one is 1.
private def over := [0x60,0x01,0x81,0x14,0x61,0x02,0x2c,0x57]

theorem originalWayOut : [leaves,over].all (stood pageBlock pageInfo) = true := by decide +kernel

/-- The two in each other's place, back to the head of the loop, and to
    behind the JUMPDEST. -/
theorem rejectLeaves :
    (refused pageBlock pageInfo leaves [0x92,0x85,0x16,0x92,0x5b,0x60,0xfa,0x56] &&
     refused pageBlock pageInfo leaves [0x92,0x85,0x16,0x92,0x91,0x60,0xeb,0x56] &&
     refused pageBlock pageInfo leaves [0x92,0x85,0x16,0x92,0x91,0x60,0xfb,0x56]) = true := by decide +kernel
/-- The end of the list is 2, or anything else. -/
theorem rejectOver :
    (refused pageBlock pageInfo over [0x60,0x02,0x81,0x14,0x61,0x02,0x2c,0x57] &&
     refused pageBlock pageInfo over [0x60,0x01,0x81,0x18,0x61,0x02,0x2c,0x57]) = true := by decide +kernel

/-! ### What the state after a loop says of a turn

The code and the flow stay, and a node of the low graph gets another place. The
layout and the states name each node by its new one. Node 157 is the slot that
a turn reads. The index and the two words that the loop carries are 137, 142
and 143, and what follows the loop reads them. -/

private def moved (to r : Nat) : Nat := if r = 157 then to else if to ≤ r ∧ r < 157 then r+1 else r
private def tag (f : Nat → Nat) : Tag → Tag | .is r => .is (f r) | t => t
private def state (f : Nat → Nat) (s : CState) : CState :=
  {s with tags := s.tags.map (tag f), mem := s.mem.map fun m => {m with tag := tag f m.tag}}
private def each {α : Type} (f : α → α) : Tarn.Trie α → Tarn.Trie α
  | .nil => .nil
  | .node v l r => .node (v.map f) (each f l) (each f r)

private def list : Flow → Option (Head × Nat × Pace × Grow)
  | .require _ _ p | .read _ _ p => list p
  | .built _ _ (.loop h at_ pace body _) _ _ _ => some (h,at_,pace,body)
  | _ => none

/-- The first way out of a turn of `getModulesPaginated`, with node 157 at
    place `to`. `free` stands in for what `settles` says. -/
private def leavesAt (to : Nat) (free : Option Bool) : Bool :=
  let f := moved to
  let low := witness.low.take to ++ (witness.low.drop 157).take 1 ++ (witness.low.drop to).take (157-to) ++ witness.low.drop 158
  let w := {witness with low := low.map (Tidying.rename f), ids := witness.ids.map f}
  let l := {cuts with spans := each (fun s => {s with witness := s.witness.map f}) cuts.spans, joins := each (state f) cuts.joins}
  let g := tidied.nodes
  let o := l.way w code 96
  (list pageBlock.body).any fun (h,at_,pace,body) => (l.joins.get 235).any fun j =>
    (o.go j).any fun u => (fork g w code u h.test).any fun (a,b) =>
      match body with
      | .fork i out _ => (o.go a).any fun t => (fork g w code t i).any fun (x,_) =>
        out.check g w code 96 o (fun _ _ _ _ => false) {most := 2^170} [] at_ (2^170) x
          (some ⟨pace.last at_,2^170,turned w h j,at_,b,free.getD (settles w h.js body.binds b)⟩)
      | _ => false

/-- Where it was, and right behind the words that the loop carries. -/
theorem originalPast : (leavesAt 157 none && leavesAt 144 none) = true := by decide +kernel

/-- One place earlier a word that the loop carries comes after it, so the state
    after the loop may depend on what the last turn read. `settles` is false,
    and nothing else refuses it. -/
theorem rejectPast : (!leavesAt 143 none && leavesAt 143 (some true)) = true := by decide +kernel

/-! ### The words of a loop as bytes -/

-- 32 times the count is the length.
private def bytes_ := [0x83,0x60,0x05,0x1b,0x60,0x20,0x5f,0x52]

theorem originalWords : stood slotsBlock slotsInfo bytes_ = true := by decide +kernel

/-- The count itself, twice the bytes and another word for the count. -/
theorem rejectWords :
    (refused slotsBlock slotsInfo bytes_ [0x83,0x60,0x00,0x1b,0x60,0x20,0x5f,0x52] &&
     refused slotsBlock slotsInfo bytes_ [0x83,0x60,0x06,0x1b,0x60,0x20,0x5f,0x52] &&
     refused slotsBlock slotsInfo bytes_ [0x82,0x60,0x05,0x1b,0x60,0x20,0x5f,0x52]) = true := by decide +kernel

end Verified
