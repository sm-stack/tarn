/- A word of a hash, how many bytes are hashed or a word that is kept beside
   them, each changed in one place of the runtime. The check refuses them. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused := refuses tidied.nodes witness cuts code infos
private def stood := stands tidied.nodes witness cuts code infos

-- The word of the storage goes third of the four.
private def third := [0x80,0x60,0x40,0x52]
private def four_ := [0x60,0x80,0x5f,0x20]
-- The last word of the order, and its twelve words.
private def last_ := [0x61,0x01,0x60,0x52]
private def twelve := [0x61,0x01,0x80,0x5f,0x20]
-- 66 bytes from the 30th on: 0x1901 and two words.
private def digest := [0x60,0x42,0x60,0x1e,0x20]
-- A word that is kept above those of the hash, and its load after it.
private def kept_ := [0x61,0x01,0xc0,0x52]
private def loaded := [0x61,0x01,0xc0,0x51]

theorem originalHashes :
    ([third,four_].all (stood fourBlock fourInfo) && [last_,twelve,digest].all (stood orderBlock orderInfo) &&
     [twelve,kept_,loaded].all (stood pressedBlock pressedInfo)) = true := by decide +kernel

/-- The word in another place, three words of four and five. -/
theorem rejectFour :
    (refused fourBlock fourInfo third [0x80,0x60,0x60,0x52] &&
     refused fourBlock fourInfo four_ [0x60,0x60,0x5f,0x20] &&
     refused fourBlock fourInfo four_ [0x60,0xa0,0x5f,0x20]) = true := by decide +kernel
/-- The last word where the one before it is, eleven words, and thirteen. -/
theorem rejectOrder :
    (refused orderBlock orderInfo last_ [0x61,0x01,0x40,0x52] &&
     refused orderBlock orderInfo twelve [0x61,0x01,0x60,0x5f,0x20] &&
     refused orderBlock orderInfo twelve [0x61,0x01,0xa0,0x5f,0x20]) = true := by decide +kernel
/-- 64 bytes, and 66 from one byte later. -/
theorem rejectDigest :
    (refused orderBlock orderInfo digest [0x60,0x40,0x60,0x1e,0x20] &&
     refused orderBlock orderInfo digest [0x60,0x42,0x60,0x1f,0x20]) = true := by decide +kernel
/-- The kept word where a word of the hash goes over it, and the load of
    another one. -/
theorem rejectKept :
    (refused pressedBlock pressedInfo kept_ [0x61,0x01,0x60,0x52] &&
     refused pressedBlock pressedInfo loaded [0x61,0x01,0xe0,0x51]) = true := by decide +kernel

end Verified
