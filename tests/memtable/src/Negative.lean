/- Where a word of the table is read and written, and the test of its index, each
   changed in one place of the runtime. The check of the method refuses it. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused := refuses tidied.nodes witness cuts code infos
private def stood := stands tidied.nodes witness cuts code infos

/-! ### The place of a word -/

-- The word of the turn, and where it goes in the end.
private def read := [0x60,0x05,0x1b,0x60,0x40,0x01,0x51,0x5f,0x83]
private def write := [0x60,0x05,0x1b,0x60,0x40,0x01,0x52,0x90,0x50]

theorem originalPlace : (stood sortBlock sortInfo read && stood sortBlock sortInfo write) = true := by decide +kernel

/-- The word behind it, and the one at half the distance. -/
theorem rejectRead :
    (refused sortBlock sortInfo read [0x60,0x05,0x1b,0x60,0x60,0x01,0x51,0x5f,0x83] &&
     refused sortBlock sortInfo read [0x60,0x04,0x1b,0x60,0x40,0x01,0x51,0x5f,0x83]) = true := by decide +kernel
/-- The word behind it, which can be past the end, and the one before it, which
    for index 0 is the length. -/
theorem rejectWrite :
    (refused sortBlock sortInfo write [0x60,0x05,0x1b,0x60,0x60,0x01,0x52,0x90,0x50] &&
     refused sortBlock sortInfo write [0x60,0x05,0x1b,0x60,0x20,0x01,0x52,0x90,0x50]) = true := by decide +kernel

/-! ### The test of an index -/

-- Match the exit of the inner loop and the bound check before the last
-- write. The jump destination moves when the dispatch table changes.
private def test := [0x5b,0x93,0x50,0x84,0x84,0x10,0x61]

theorem originalTest : stood sortBlock sortInfo test = true := by decide +kernel

/-- Whether it is above the size, and whether the size is not zero. -/
theorem rejectTest :
    (refused sortBlock sortInfo test [0x5b,0x93,0x50,0x84,0x84,0x11,0x61] &&
     refused sortBlock sortInfo test [0x5b,0x93,0x50,0x84,0x15,0x15,0x61]) = true := by decide +kernel

end Verified
