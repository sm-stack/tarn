/- Where the upper list starts, how much room each turn has under it, and where
   the words of either go, each changed in one place of the runtime. The check
   of the method refuses it. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused := refuses tidied.nodes witness cuts code infos
private def stood := stands tidied.nodes witness cuts code infos

/-! ### The room between the lists -/

-- A word for each turn, the start of the upper list and the word before it.
private def room := [0x60,0x20,0x81,0x02,0x5f,0x01,0x60,0x20,0x81,0x01,0x5f,0x5f,0x5b]

theorem originalRoom : stood bothBlock bothInfo room = true := by decide +kernel

/-- Half a word for each turn, and no room for the word before the list. -/
theorem rejectRoom :
    (refused bothBlock bothInfo room [0x60,0x10,0x81,0x02,0x5f,0x01,0x60,0x20,0x81,0x01,0x5f,0x5f,0x5b] &&
     refused bothBlock bothInfo room [0x60,0x20,0x81,0x02,0x5f,0x01,0x60,0x00,0x81,0x01,0x5f,0x5f,0x5b]) = true := by
  decide +kernel

/-! ### The words of a turn -/

-- The word for the lower list and the end behind it.
private def lower := [0x60,0x20,0x83,0x01,0x92,0x52]
-- The second word for the upper list and the end behind it.
private def higher := [0x60,0x20,0x85,0x01,0x81,0x86,0x52,0x60,0x20,0x81,0x01,0x94,0x90,0x52]

theorem originalWords : (stood bothBlock bothInfo lower && stood bothBlock bothInfo higher) = true := by decide +kernel

/-- The lower list goes on by two words, or by none. -/
theorem rejectLower :
    (refused bothBlock bothInfo lower [0x60,0x40,0x83,0x01,0x92,0x52] &&
     refused bothBlock bothInfo lower [0x60,0x00,0x83,0x01,0x92,0x52]) = true := by decide +kernel
/-- The second word over the first one, and an end that leaves it out. -/
theorem rejectHigher :
    (refused bothBlock bothInfo higher [0x60,0x00,0x85,0x01,0x81,0x86,0x52,0x60,0x20,0x81,0x01,0x94,0x90,0x52] &&
     refused bothBlock bothInfo higher [0x60,0x20,0x85,0x01,0x81,0x86,0x52,0x60,0x00,0x81,0x01,0x94,0x90,0x52]) = true := by
  decide +kernel

end Verified
