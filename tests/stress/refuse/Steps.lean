import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG
namespace Verified
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

-- Check the changed bytes themselves. The checker decodes each instruction
-- from this list, so there is no second, unchanged opcode table.
private def reject (old new : List Nat) :=
  refuses tidied.nodes witness cuts code infos program.at0Block program.at0Info old new

theorem wrongDepth :
    let bad := { cuts with sites := cuts.sites.put 131 130 1 }
    (cuts.sites.get 130 == some 2 &&
      !blockHolds tidied.nodes witness bad code infos program.at0Block program.at0Info) = true := by
  decide +kernel

theorem differentMultiplier : reject [0x60,7,2] [0x60,8,2] = true := by decide +kernel

theorem anotherReturn :
    reject [0x61,0,28,0x61,0,127,0x56] [0x61,0,39,0x61,0,127,0x56] = true := by
  decide +kernel

-- Send the back edge to the first continuation outside the body.
theorem partialLoop : reject [0x61,0,130,0x56] [0x61,0,28,0x56] = true := by decide +kernel
end Verified
