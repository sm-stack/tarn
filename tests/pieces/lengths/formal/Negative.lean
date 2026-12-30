/- A test of another length than the one that is copied, and a copy of another
   one than was tested, each made by a change in one place of the runtime. The
   check refuses them. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused := refuses tidied.nodes witness cuts code infos
private def stood := stands tidied.nodes witness cuts code infos

-- The length, for the test and the copy, and its test: DUP5, DUP2, LT.
private def mask := [0x63,0xff,0xff,0xff,0xff,0x16,0x84,0x81,0x10]
private def shift := [0x60,0xe0,0x1c,0x84,0x81,0x10]
-- The length in the copy: DUP1, PUSH1 68, DUP4, CALLDATACOPY.
private def copied := [0x80,0x60,0x44,0x83,0x37]
-- The first of three copies, with the length two words down.
private def first_ := [0x81,0x60,0x44,0x85,0x37]

theorem originalLengths :
    ([mask,copied].all (stood maskedBlock maskedInfo) && [shift,copied].all (stood fieldBlock fieldInfo) &&
     stood twiceBlock twiceInfo first_) = true := by decide +kernel

/-- 31 bits of the word or 33, or the length has to be over 2^64. -/
theorem rejectTest :
    (refused maskedBlock maskedInfo mask [0x63,0x7f,0xff,0xff,0xff,0x16,0x84,0x81,0x10] &&
     refused maskedBlock maskedInfo mask [0x63,0xff,0xff,0xff,0xff,0x16,0x84,0x81,0x11] &&
     refused fieldBlock fieldInfo shift [0x60,0xdf,0x1c,0x84,0x81,0x10]) = true := by decide +kernel
/-- The test is of the word below the length. -/
theorem rejectOther :
    refused maskedBlock maskedInfo mask [0x63,0xff,0xff,0xff,0xff,0x16,0x84,0x82,0x10] = true := by decide +kernel
/-- As many bytes as another word on the stack says. -/
theorem rejectCopy :
    (refused maskedBlock maskedInfo copied [0x81,0x60,0x44,0x83,0x37] &&
     refused fieldBlock fieldInfo copied [0x81,0x60,0x44,0x83,0x37] &&
     refused twiceBlock twiceInfo first_ [0x80,0x60,0x44,0x85,0x37]) = true := by decide +kernel

end Verified
