/- Where a list ends, where what lies on it starts and how much of either is
   handed over, each changed in one place of the runtime. The check of the
   method refuses it. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused := refuses tidied.nodes witness cuts code infos
private def stood := stands tidied.nodes witness cuts code infos

/-! ### The end that a loop carries -/

-- The zero goes to where the list starts, and the next word behind it.
private def anew := [0x5f,0x52,0x50,0x60,0x20]
-- The second word of a turn that leaves, and the end behind it.
private def leaves := [0x60,0x20,0x84,0x01,0x60,0x07,0x85,0x52,0x93,0x60,0x40,0x01]

theorem originalEnds : (stood sinceBlock sinceInfo anew && stood mixedBlock mixedInfo leaves) = true := by decide +kernel

/-- A word is left out between them, or the next one goes over the zero. -/
theorem rejectAnew :
    (refused sinceBlock sinceInfo anew [0x5f,0x52,0x50,0x60,0x40] &&
     refused sinceBlock sinceInfo anew [0x5f,0x52,0x50,0x60,0x00]) = true := by decide +kernel
/-- The end is where the second word starts. -/
theorem rejectLeaves : refused mixedBlock mixedInfo leaves [0x60,0x20,0x84,0x01,0x60,0x07,0x85,0x52,0x93,0x60,0x20,0x01] = true := by
  decide +kernel

/-! ### What lies on the list -/

-- Two words from the end of the list on, and how many bytes they are.
private def asks := [0x60,0x20,0x84,0x01,0x84,0x80,0x60,0x40,0x01,0x03]
-- The whole reply behind its length.
private def copied := [0x93,0x60,0x20,0x01,0x80,0x85,0x01,0x85,0x5f,0x83,0x3e]

theorem originalAbove : (stood askedBlock askedInfo asks && stood notedBlock notedInfo copied) = true := by decide +kernel

/-- The second word at the end of the list too, and one word in place of two. -/
theorem rejectAsks :
    (refused askedBlock askedInfo asks [0x60,0x00,0x84,0x01,0x84,0x80,0x60,0x40,0x01,0x03] &&
     refused askedBlock askedInfo asks [0x60,0x20,0x84,0x01,0x84,0x80,0x60,0x20,0x01,0x03]) = true := by decide +kernel
/-- The calldata, and the reply from the end of the list on. -/
theorem rejectCopied :
    (refused notedBlock notedInfo copied [0x93,0x60,0x20,0x01,0x80,0x85,0x01,0x85,0x5f,0x83,0x37] &&
     refused notedBlock notedInfo copied [0x93,0x60,0x00,0x01,0x80,0x85,0x01,0x85,0x5f,0x83,0x3e]) = true := by decide +kernel

/-! ### A list that is handed over again -/

-- The second call: no value, all from byte 0 on, and as many as the first had.
private def second := [0x5f,0x5f,0x83,0x5f,0x5f,0x85,0x89,0xf1]
-- The bytes from the selector to the end.
private def sized := [0x60,0x24,0x01,0x63,0x17]

theorem originalAgain : (stood eitherBlock eitherInfo second && stood twiceBlock twiceInfo sized) = true := by decide +kernel

/-- As many bytes as another word says, a CALLCODE, and four bytes more. -/
theorem rejectAgain :
    (refused eitherBlock eitherInfo second [0x5f,0x5f,0x84,0x5f,0x5f,0x85,0x89,0xf1] &&
     refused eitherBlock eitherInfo second [0x5f,0x5f,0x83,0x5f,0x5f,0x85,0x89,0xf2] &&
     refused twiceBlock twiceInfo sized [0x60,0x28,0x01,0x63,0x17]) = true := by decide +kernel

end Verified
