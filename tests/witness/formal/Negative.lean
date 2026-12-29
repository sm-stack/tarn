/- A bound, a length, a word of a list and a word that waits in memory, each
   changed in one place of the runtime. The check of the method refuses it. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused := refuses tidied.nodes witness cuts code infos
private def stood := stands tidied.nodes witness cuts code infos

/-! ### The length that a mask bounds -/

-- The mask and the test that the length is below 2^64, and the copy of so many
-- bytes.
private def bound := [0x16,0x85,0x81,0x10]
private def copy := [0x82,0x82,0x60,0x80,0x37]

theorem originalAsked : (stood askedBlock askedInfo bound && stood askedBlock askedInfo copy) = true := by decide +kernel

/-- A comparison the other way, and with the word below. -/
theorem rejectBound :
    (refused askedBlock askedInfo bound [0x16,0x85,0x81,0x11] &&
     refused askedBlock askedInfo bound [0x16,0x85,0x82,0x10]) = true := by decide +kernel
/-- The bytes a word further on, and from the reply. -/
theorem rejectCopy :
    (refused askedBlock askedInfo copy [0x82,0x82,0x60,0xa0,0x37] &&
     refused askedBlock askedInfo copy [0x82,0x82,0x60,0x80,0x3e]) = true := by decide +kernel

/-! ### The lists -/

-- The second word of a turn, and the length that the other side stores.
private def second := [0x60,0x20,0x83,0x01,0x92,0x52]
private def stored := [0x60,0x01,0x55]

theorem originalLists : (stood pairsBlock pairsInfo second && stood eitherBlock eitherInfo stored) = true := by decide +kernel

/-- The second word over the first. -/
theorem rejectSecond : refused pairsBlock pairsInfo second [0x60,0x00,0x83,0x01,0x92,0x52] = true := by decide +kernel
/-- The length in another slot. -/
theorem rejectStored : refused eitherBlock eitherInfo stored [0x60,0x02,0x55] = true := by decide +kernel

/-! ### The words that a SWAP does not reach -/

-- Two of them come back from memory.
private def waited := [0x60,0xc0,0x51,0x94,0x60,0xa0,0x51,0x94]

theorem originalDeep : stood deepBlock deepInfo waited = true := by decide +kernel

/-- Each in the place of the other. -/
theorem rejectDeep : refused deepBlock deepInfo waited [0x60,0xa0,0x51,0x94,0x60,0xc0,0x51,0x94] = true := by decide +kernel

end Verified
