/- Codes that carry another field, or read the neighbor from another place.
   The original passes each check that refuses the change. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused (old new : List Nat) : Bool :=
  stands tidied.nodes witness cuts code infos program.at0Block program.at0Info old &&
    refuses tidied.nodes witness cuts code infos program.at0Block program.at0Info old new

/-- The field below the upper one comes with it. -/
theorem rejectLower : refused [0x60,0xc8,0x1c] [0x60,0xc0,0x1c] = true := by decide +kernel
/-- The neighbor is read a byte too low. -/
theorem rejectNeighbor : refused [0x60,0x38,0x1c] [0x60,0x30,0x1c] = true := by decide +kernel

end Verified
