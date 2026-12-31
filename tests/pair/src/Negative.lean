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
private def room := [0x60,0x20,0x83,0x02,0x5f,0x01,0x60,0x20,0x81,0x01,0x5f,0x5b]

theorem originalRoom : stood bothBlock bothInfo room = true := by decide +kernel

/-- Half a word for each turn, and no room for the word before the list. -/
theorem rejectRoom :
    (refused bothBlock bothInfo room (room.set 1 0x10) &&
     refused bothBlock bothInfo room (room.set 7 0)) = true := by decide +kernel

/-! ### The words of a turn -/

-- The two ends advance together after the last store, the upper one first.
private def ends_ := [0x82,0x52,0x93,0x60,0x20,0x01,0x91,0x50,0x60,0x20,0x01]
-- The second word for the upper list goes one word after the first.
private def higher := [0x80,0x84,0x52,0x60,0x20,0x84,0x01,0x95,0x86,0x52]

theorem originalWords : (stood bothBlock bothInfo ends_ && stood bothBlock bothInfo higher) = true := by decide +kernel

/-- The lower list goes on by two words, or by none. -/
theorem rejectLower :
    (refused bothBlock bothInfo ends_ (ends_.set 9 0x40) &&
     refused bothBlock bothInfo ends_ (ends_.set 9 0)) = true := by decide +kernel
/-- The second word over the first one, and an end that leaves it out. -/
theorem rejectHigher :
    (refused bothBlock bothInfo higher (higher.set 4 0) &&
     refused bothBlock bothInfo ends_ (ends_.set 4 0)) = true := by decide +kernel

end Verified
