/- Codes that take another field than the source, or leave a neighbor of it.
   The original passes each check that refuses the change. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused (old new : List Nat) : Bool :=
  stands tidied.nodes witness cuts code infos program.at0Block program.at0Info old &&
    refuses tidied.nodes witness cuts code infos program.at0Block program.at0Info old new

/-- The second field without the mask that cuts the flag above it, and with
    one a bit wider. -/
theorem rejectUnmasked :
    (refused [0x63,0xff,0xff,0xff,0xff,0x16,0x60,0x44] [0x63,0xff,0xff,0xff,0xff,0x50,0x60,0x44] &&
     refused [0x63,0xff,0xff,0xff,0xff,0x16,0x60,0x44] [0x63,0x01,0xff,0xff,0xff,0x16,0x60,0x44]) = true := by
  decide +kernel
/-- The second field is read a byte too low. -/
theorem rejectShift : refused [0x60,0xd8,0x1c] [0x60,0xd0,0x1c] = true := by decide +kernel
/-- The write of the second field clears the flag. -/
theorem rejectFlag : refused [0x7f,0xff,0x00] [0x7f,0x00,0x00] = true := by decide +kernel

end Verified
