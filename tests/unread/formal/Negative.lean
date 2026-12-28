/- Codes that go another way or take another word to where the arms meet. The
   original passes each check that refuses the change. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused (old new : List Nat) : Bool :=
  stands tidied.nodes witness cuts code infos program.at0Block program.at0Info old &&
    refuses tidied.nodes witness cuts code infos program.at0Block program.at0Info old new

/-- The test of the `if` whose word nothing reads, the other way around. -/
theorem rejectTest : refused [0x5f,0x03,0x81,0x11] [0x5f,0x03,0x81,0x10] = true := by decide +kernel
/-- An arm hands the first argument to the join before, not the second. -/
theorem rejectMoved : refused [0x5b,0x80,0x5b,0x5b] [0x5b,0x81,0x5b,0x5b] = true := by decide +kernel

end Verified
