/- Where a list ends after a loop in the turn that writes it, how often that
   loop turns, and where a list starts that lies on another one, each changed in
   one place of the runtime. The check of the method refuses it. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused := refuses tidied.nodes witness cuts code infos
private def stood := stands tidied.nodes witness cuts code infos

/-! ### A loop in the turn that adds to the list -/

-- The end behind the word, which goes where it was, and the count of the loop.
private def step := [0x91,0x60,0x20,0x01,0x91,0x61]
private def four := [0x5b,0x60,0x04,0x81,0x10,0x61]

theorem originalChunks : (stood chunksBlock chunksInfo step && stood chunksBlock chunksInfo four) = true := by decide +kernel

/-- The list goes on by two words, or by none. -/
theorem rejectStep :
    (refused chunksBlock chunksInfo step [0x91,0x60,0x40,0x01,0x91,0x61] &&
     refused chunksBlock chunksInfo step [0x91,0x60,0x00,0x01,0x91,0x61]) = true := by decide +kernel
/-- One turn more, or one less. -/
theorem rejectFour :
    (refused chunksBlock chunksInfo four [0x5b,0x60,0x05,0x81,0x10,0x61] &&
     refused chunksBlock chunksInfo four [0x5b,0x60,0x03,0x81,0x10,0x61]) = true := by decide +kernel

/-! ### A loop in the turn that leaves the list alone -/

-- The end behind the word that the turn adds, now computed before the search.
private def found := [0x60,0x20,0x82,0x01,0x5f,0x5f,0x87]

theorem originalFound : stood observeBlock observeInfo found = true := by decide +kernel

theorem rejectFound :
    (refused observeBlock observeInfo found [0x60,0x40,0x82,0x01,0x5f,0x5f,0x87] &&
     refused observeBlock observeInfo found [0x60,0x00,0x82,0x01,0x5f,0x5f,0x87]) = true := by decide +kernel

/-! ### A list on one that lies open -/

-- The second list of a turn starts a word after the end of the list of all.
private def on := [0x60,0x20,0x85,0x01,0x80,0x5b]
-- The two words of a transfer, and the end behind them.
private def transfer := [0x60,0x03,0x82,0x52,0x90,0x60,0x20,0x01,0x93,0x84,0x52,0x92,0x60,0x20,0x01]

theorem originalOrders : (stood ordersBlock ordersInfo on && stood ordersBlock ordersInfo transfer) = true := by decide +kernel

/-- No room for the word before it. -/
theorem rejectOn : refused ordersBlock ordersInfo on [0x60,0x00,0x85,0x01,0x80,0x5b] = true := by decide +kernel
/-- The second word over the first one, and an end that leaves it out. -/
theorem rejectTransfer :
    (refused ordersBlock ordersInfo transfer [0x60,0x03,0x82,0x52,0x90,0x60,0x00,0x01,0x93,0x84,0x52,0x92,0x60,0x20,0x01] &&
     refused ordersBlock ordersInfo transfer [0x60,0x03,0x82,0x52,0x90,0x60,0x20,0x01,0x93,0x84,0x52,0x92,0x60,0x00,0x01]) = true := by
  decide +kernel

/-! ### Two lists -/

-- The bytes that each turn has for the lower list, and a word that the last
-- loop puts behind that.
private def room := [0x60,0x20,0x82,0x02,0x5f,0x01]
private def last := [0x84,0x81,0x52,0x60,0x20,0x01,0x93]

theorem originalTwo : (stood twoBlock twoInfo room && stood twoBlock twoInfo last) = true := by decide +kernel

/-- Half a word for each turn. -/
theorem rejectRoom : refused twoBlock twoInfo room [0x60,0x10,0x82,0x02,0x5f,0x01] = true := by decide +kernel
theorem rejectLast : refused twoBlock twoInfo last [0x84,0x81,0x52,0x60,0x00,0x01,0x93] = true := by decide +kernel

end Verified
