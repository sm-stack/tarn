/- Reads of a table that give another word than the source says: another byte in
   the table, another place, width or index. Each case replaces bytes of the
   checked runtime in one place, and the check of the method refuses it. -/
import Statements
import Tarn.Tx.Patch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused := refuses tidied.nodes witness cuts code infos
private def stood := stands tidied.nodes witness cuts code infos

/-! ### Where the tables are -/

-- The powers, the rates, the alphabet and the days, up to the end of the code.
private def daysAt := code.length - 2*12
private def alphabetAt := daysAt - 64
private def tensAt := alphabetAt - 2*5 - 32*78

/-- PUSH2 of a place, ADD, and CODECOPY to 0. -/
private def at_ (n : Nat) := 0x61 :: Tarn.bytesOf 2 n ++ [0x01,0x5f,0x39]

theorem originalPlaces : (stood letterBlock letterInfo (at_ alphabetAt) && stood powerBlock powerInfo (at_ tensAt) &&
    stood dayBlock dayInfo (at_ daysAt)) = true := by decide +kernel

/-- The byte before a table, the one after its first, and another table. -/
theorem rejectPlace : (refused letterBlock letterInfo (at_ alphabetAt) (at_ (alphabetAt - 1)) &&
    refused letterBlock letterInfo (at_ alphabetAt) (at_ (alphabetAt + 1)) &&
    refused powerBlock powerInfo (at_ tensAt) (at_ (tensAt + 32)) &&
    refused dayBlock dayInfo (at_ daysAt) (at_ alphabetAt)) = true := by decide +kernel

/-! ### What the tables have -/

private def letters := [0x41,0x42,0x43,0x44]
-- The last two months.
private def last := [0x01,0x30,0x01,0x4e]

theorem originalEntries : (stood letterBlock letterInfo letters && stood dayBlock dayInfo last) = true := by decide +kernel

theorem rejectEntry : (refused letterBlock letterInfo letters [0x41,0x42,0x44,0x44] &&
    refused dayBlock dayInfo last [0x01,0x30,0x01,0x4f] &&
    refused dayBlock dayInfo last [0x01,0x30,0x00,0x4e]) = true := by decide +kernel
/-- One method alone reads the powers, and another one the letters. -/
theorem othersStand : (stands tidied.nodes witness cuts code infos powerBlock powerInfo letters) = true := by decide +kernel

/-! ### Which entry -/

-- A word is 2^5 bytes, and two bytes are 2^1.
private def words := [0x60,0x05,0x1b]
private def pairs := [0x60,0x01,0x1b]
private def mask := [0x60,0x3f,0x16]
private def bound := [0x60,0x4e,0x81,0x10]

theorem originalIndex : (stood powerBlock powerInfo words && stood dayBlock dayInfo pairs && stood letterBlock letterInfo mask &&
    stood powerBlock powerInfo bound) = true := by decide +kernel

theorem rejectScale : (refused powerBlock powerInfo words [0x60,0x04,0x1b] && refused powerBlock powerInfo words [0x60,0x06,0x1b] &&
    refused dayBlock dayInfo pairs [0x60,0x00,0x1b]) = true := by decide +kernel
/-- An index of 64 letters or more, and one of 79 powers. -/
theorem rejectBound : (refused letterBlock letterInfo mask [0x60,0x7f,0x16] &&
    refused powerBlock powerInfo bound [0x60,0x4f,0x81,0x10]) = true := by decide +kernel

/-! ### How many bytes of it -/

private def byte := [0x5f,0x51,0x60,0xf8,0x1c]
private def pair := [0x5f,0x51,0x60,0xf0,0x1c]

theorem originalWidth : (stood letterBlock letterInfo byte && stood dayBlock dayInfo pair) = true := by decide +kernel

theorem rejectWidth : (refused letterBlock letterInfo byte [0x5f,0x51,0x60,0xf0,0x1c] &&
    refused dayBlock dayInfo pair [0x5f,0x51,0x60,0xf8,0x1c]) = true := by decide +kernel
/-- 31 bytes of a word, whose last one would be what memory had. -/
theorem rejectSize : refused letterBlock letterInfo [0x60,0x20,0x90] [0x60,0x1f,0x90] = true := by decide +kernel

end Verified
