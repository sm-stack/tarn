/- How a count is made, and the tests that bound one, each changed in one place
   of the runtime. The check of the method refuses it. What no source gives, a
   count that may wrap, is in formal/Test/Tx/Bounds. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused := refuses tidied.nodes witness cuts code infos
private def stood := stands tidied.nodes witness cuts code infos

/-! ### The slots of a table -/

-- The product and the exponent of 1 << (256 - clz (2 * n)).
private def slots := [0x60,0x02,0x02,0x1e,0x61,0x01,0x00,0x03]

theorem originalSlots : stood twiceBlock twiceInfo slots = true := by decide +kernel

/-- Twice as many, half as many, and the power of two for another product. -/
theorem rejectSlots :
    (refused twiceBlock twiceInfo slots (slots.set 6 1) &&
     refused twiceBlock twiceInfo slots ((slots.set 5 0).set 6 0xff) &&
     refused twiceBlock twiceInfo slots (slots.set 1 4)) = true := by decide +kernel

/-! ### A quotient -/

private def third := [0x60,0x02,0x91,0x50,0x01,0x60,0x03,0x91,0x50,0x04]

theorem originalThird : stood groupsBlock groupsInfo third = true := by decide +kernel

/-- By two, and rounded down. -/
theorem rejectThird :
    (refused groupsBlock groupsInfo third (third.set 6 2) &&
     refused groupsBlock groupsInfo third (third.set 1 0)) = true := by decide +kernel

/-! ### Tests in the turn -/

-- Match the tests up to the comparison, before the jump destination.
-- The subtraction now stands at the head of the inner loop.
private def least := [0x60,0x02,0x84,0x10]
private def less := [0x5b,0x60,0x02,0x84,0x03,0x81,0x10]
private def upto := [0x35,0x80,0x84,0x10]

theorem originalPart :
    (stood partBlock partInfo least && stood partBlock partInfo less &&
     stood partBlock partInfo upto) = true := by decide +kernel

/-- A length of 1 passes, any length does, or the loop subtracts only 1. -/
theorem rejectLeast :
    (refused partBlock partInfo least (least.set 1 1) &&
     refused partBlock partInfo least (least.set 1 0) &&
     refused partBlock partInfo less (less.set 2 1)) = true := by decide +kernel
/-- The other way around, and whether the two are equal. -/
theorem rejectUpto :
    (refused partBlock partInfo upto (upto.set 3 0x11) &&
     refused partBlock partInfo upto (upto.set 3 0x14)) = true := by decide +kernel

/-! ### Tests before the list -/

-- That the count is no more than the low 32 bits of the other word.
private def low := [0x63,0xff,0xff,0xff,0xff,0x16,0x81,0x11]

theorem originalLow : (stood maskedBlock maskedInfo low && stood suppliedBlock suppliedInfo low) = true := by decide +kernel

/-- The other way around, whether the two are equal, and with other bits. -/
theorem rejectLow :
    (refused maskedBlock maskedInfo low (low.set 7 0x10) &&
     refused maskedBlock maskedInfo low (low.set 7 0x14) &&
     refused maskedBlock maskedInfo low (low.set 5 0x17) &&
     refused suppliedBlock suppliedInfo low (low.set 7 0x10) &&
     refused suppliedBlock suppliedInfo low (low.set 7 0x14) &&
     refused suppliedBlock suppliedInfo low (low.set 5 0x17)) = true := by decide +kernel

-- That the count is no more than the word between, and that one less than the
-- top 32 bits of the last.
private def middle := [0x60,0x24,0x35,0x81,0x81,0x10]
private def high := [0x60,0x44,0x35,0x60,0xe0,0x1c,0x11]

theorem originalChain :
    (stood betweenBlock betweenInfo middle && stood betweenBlock betweenInfo high) = true := by decide +kernel

/-- Either test the other way around, and the top 33 bits. -/
theorem rejectChain :
    (refused betweenBlock betweenInfo middle (middle.set 5 0x11) &&
     refused betweenBlock betweenInfo high (high.set 6 0x10) &&
     refused betweenBlock betweenInfo high (high.set 4 0xdf)) = true := by decide +kernel

end Verified
