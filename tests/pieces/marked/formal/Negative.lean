/- What stops the loop and the pieces that are logged, each changed in one
   place of the runtime. The check refuses them. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused := refuses tidied.nodes witness cuts code infos program.at0Block program.at0Info
private def stood := stands tidied.nodes witness cuts code infos program.at0Block program.at0Info

-- What stops the loop, the last byte that is logged and how many there are.
private def five := [0x60,0x05,0x82,0x14]
private def byte := [0x60,0xf8,0x1b,0x81,0x52]
private def logged := [0x60,0x01,0x01,0x82,0x90,0x5f,0xa1]

theorem originalSides : [five,byte,logged].all stood = true := by decide +kernel

/-- 6 in place of 5, bits 8 to 15 of the word, and a byte more. -/
theorem rejectSides :
    (refused five [0x60,0x06,0x82,0x14] && refused byte [0x60,0xf0,0x1b,0x81,0x52] &&
     refused logged [0x60,0x02,0x01,0x82,0x90,0x5f,0xa1]) = true := by decide +kernel

end Verified
