/- A length, a sum, the choice between two numbers or a list of the runtime
   that is another one. Each change is of one place in the checked code, and
   the check of the method refuses it. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG Tarn.Kernel

set_option maxRecDepth 16000

namespace Verified

private def refused := refuses tidied.nodes witness cuts code infos
private def stood := stands tidied.nodes witness cuts code infos

/-! ### The bytes that each turn hashes -/

-- The length, the offset and 0, CALLDATACOPY.
private def copies := [0x83,0x85,0x5f,0x37,0x82]
-- The length again and 0, KECCAK256, and the key.
private def hashes := [0x82,0x5f,0x20,0x81,0x55]
-- The length below 2^64, once before the loop.
private def few := [0x93,0x81,0x10,0x61]

theorem originalStamp : [copies,hashes,few].all (stood stampBlock stampInfo) = true := by decide +kernel

/-- A turn copies from another offset, copies or hashes another length, or
    stores the hash elsewhere. -/
theorem rejectTurn :
    (refused stampBlock stampInfo copies (copies.set 0 0x84) &&
     refused stampBlock stampInfo copies (copies.set 1 0x84) &&
     refused stampBlock stampInfo hashes [0x83,0x5f,0x20,0x81,0x55] &&
     refused stampBlock stampInfo hashes [0x82,0x5f,0x20,0x82,0x55]) = true := by decide +kernel
/-- The test before the loop is another one. -/
theorem rejectFew : refused stampBlock stampInfo few [0x93,0x81,0x11,0x61] = true := by decide +kernel

/-! ### The payment -/

-- The gas price below `most`, and the lesser of the two without a branch.
private def least := [0x81,0x81,0x10,0x90,0x82,0x18,0x02,0x18]
-- The gas left is above the gas at the start: a panic. Then the difference.
private def spent := [0x5a,0x80,0x84,0x10]
private def used := [0x57,0x83,0x03,0x80,0x83,0x01]
-- 2,300 times whether the payment is 0.
private def gift := [0x5f,0x81,0x14,0x61,0x08,0xfc,0x02]

theorem originalRefund : [least,spent,used,gift].all (stood refundBlock refundInfo) = true := by decide +kernel

/-- The greater of the two, and the sum of both. -/
theorem rejectPrice :
    (refused refundBlock refundInfo least [0x81,0x81,0x11,0x90,0x82,0x18,0x02,0x18] &&
     refused refundBlock refundInfo least [0x81,0x81,0x10,0x90,0x82,0x01,0x02,0x18]) = true := by decide +kernel
/-- No panic, one for all else, and the gas that is left in place of the used. -/
theorem rejectSpent :
    (refused refundBlock refundInfo spent (spent.set 2 0x80) &&
     refused refundBlock refundInfo spent (spent.set 3 0x11) &&
     refused refundBlock refundInfo used (used.set 2 0x50)) = true := by decide +kernel
/-- One gas more, and the gas for whoever is paid. -/
theorem rejectGift :
    (refused refundBlock refundInfo gift [0x5f,0x81,0x14,0x61,0x08,0xfd,0x02] &&
     refused refundBlock refundInfo gift [0x5f,0x81,0x18,0x61,0x08,0xfc,0x02]) = true := by decide +kernel

/-! ### A word that leaves an `if` -/

private def rest := [0x5a,0x61,0x09,0xc4,0x90,0x03]
private def byte := [0x60,0xff,0x16]

theorem originalLeft : [rest,byte].all (stood leftBlock leftInfo) = true := by decide +kernel

/-- 2,501 in place of 2,500, the difference the other way round and one bit
    less. -/
theorem rejectLeft :
    (refused leftBlock leftInfo rest [0x5a,0x61,0x09,0xc5,0x90,0x03] && refused leftBlock leftInfo rest [0x5a,0x61,0x09,0xc4,0x5b,0x03] &&
     refused leftBlock leftInfo byte [0x60,0x7f,0x16]) = true := by decide +kernel

/-! ### The list of a side -/

-- Slot 5 below 100.
private def guard_ := [0x60,0x05,0x54,0x60,0x64,0x81,0x10]
-- The word in front of the list, the hash and the join.
private def ends_ := [0x5f,0x52,0x5f,0x20,0x92,0x50]
-- 7 and 0x40 in front of the list.
private def front := [0x60,0x07,0x5f,0x52,0x60,0x40,0x60,0x20,0x52]

theorem originalClose : [guard_,ends_,front].all (stood closeBlock closeInfo) = true := by decide +kernel

/-- Another slot, another limit or none after the loop. -/
theorem rejectGuard :
    (refused closeBlock closeInfo guard_ [0x60,0x06,0x54,0x60,0x64,0x81,0x10] &&
     refused closeBlock closeInfo guard_ [0x60,0x05,0x54,0x60,0x65,0x81,0x10] &&
     refused closeBlock closeInfo guard_ [0x60,0x05,0x54,0x60,0x64,0x81,0x11]) = true := by decide +kernel
/-- The word goes to a byte that it names itself, or the join gets another word
    than the hash. -/
theorem rejectList :
    (refused closeBlock closeInfo ends_ [0x80,0x52,0x5f,0x20,0x92,0x50] &&
     refused closeBlock closeInfo ends_ [0x5f,0x52,0x5f,0x20,0x50,0x5b]) = true := by decide +kernel
/-- The log says that the list starts elsewhere. -/
theorem rejectFront : refused closeBlock closeInfo front [0x60,0x07,0x5f,0x52,0x60,0x60,0x60,0x20,0x52] = true := by decide +kernel

end Verified
