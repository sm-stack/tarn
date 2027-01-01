import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG
namespace Verified
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

-- The inner buffer must be consumed before writing to the outer one.
-- ADD has the same stack effect as KECCAK256 and leaves it open.
theorem unclosedInner :
    refuses tidied.nodes witness cuts code infos program.at0Block program.at0Info
      [0x03,0x82,0x20,0x5f,0x52] [0x03,0x82,0x01,0x5f,0x52] = true := by
  decide +kernel
end Verified
