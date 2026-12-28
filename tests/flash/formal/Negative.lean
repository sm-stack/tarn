/- Code that sends other bytes to the borrower than the source says. Each
   case replaces bytes of the checked artifact and is refused where the
   original passes. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused (old new : List Nat) : Bool := refuses tidied.nodes witness cuts code infos flashLoanBlock flashLoanInfo old new

-- PUSH1 0xe0, PUSH0, DUP15, MSTORE, CALLDATACOPY and CALL.
private def last : List Nat := [0x60,0xe0,0x5f,0x8e,0x52,0x37,0xf1]

example : stands tidied.nodes witness cuts code infos flashLoanBlock flashLoanInfo last = true := by decide +kernel

/-! ### The zeros after the bytes -/

-- No zero: MSTORE and what it takes become JUMPDESTs.
theorem rejectDirtyPadding : refused last [0x60,0xe0,0x5b,0x5b,0x5b,0x37,0xf1] = true := by decide +kernel
-- Another word than zero, here CALLDATASIZE.
theorem rejectPaddingWord : refused last [0x60,0xe0,0x36,0x8e,0x52,0x37,0xf1] = true := by decide +kernel
-- The zero where another word says.
theorem rejectPaddingPlace : refused last [0x60,0xe0,0x5f,0x8d,0x52,0x37,0xf1] = true := by decide +kernel
-- The two instructions change places, and each takes the other's operands.
theorem rejectSwapped : refused last [0x60,0xe0,0x5f,0x8e,0x37,0x52,0xf1] = true := by decide +kernel

/-! ### The bytes -/

theorem rejectCopyPlace : refused last [0x60,0xc0,0x5f,0x8e,0x52,0x37,0xf1] = true := by decide +kernel
theorem rejectCopyOfCode : refused last [0x60,0xe0,0x5f,0x8e,0x52,0x39,0xf1] = true := by decide +kernel
-- The offset is the length, or the length the offset.
theorem rejectCopyOperands : (refused (0x8f::0x8f::last) (0x8f::0x80::last) && refused (0x8f::0x8f::last) (0x8e::0x8f::last)) = true := by decide +kernel

/-! ### What is sent -/

-- `len + 31` without the last four bits, and without a mask.
theorem rejectUnfilled : refused [0x60,0x1f,0x19,0x16] [0x60,0x0f,0x19,0x16] = true := by decide +kernel
theorem rejectNotRounded : refused [0x60,0x1f,0x19,0x16] [0x60,0x1f,0x19,0x17] = true := by decide +kernel
theorem rejectShortHead : refused [0x60,0xc4,0x01] [0x60,0xa4,0x01] = true := by decide +kernel
-- The offset of the bytes in the callback's own arguments.
theorem rejectOffset : refused [0x60,0xa0,0x60,0xa0,0x52] [0x60,0x80,0x60,0xa0,0x52] = true := by decide +kernel
theorem rejectSelector : refused [0x23,0xe3,0x0c,0x8b] [0x23,0xe3,0x0c,0x8c] = true := by decide +kernel
theorem rejectStart : refused [0x60,0x1c,0x5f] [0x60,0x1d,0x5f] = true := by decide +kernel
-- The bound of the length is 2^256 - 1, so its sums could wrap.
theorem rejectUnbounded :
    refused [0x68,1,0,0,0,0,0,0,0,0,0x82,0x10] [0x5f,0x19,0x5b,0x5b,0x5b,0x5b,0x5b,0x5b,0x5b,0x5b,0x82,0x10] = true := by
  decide +kernel

/-! ### What the stubs of `interface!` ask of an answer -/

-- A reply of 31 bytes, and a Bool that is 2.
theorem rejectShortReply : refused [0x3d,0x60,0x20,0x11] [0x3d,0x60,0x1f,0x11] = true := by decide +kernel
theorem rejectNoBool : refused [0x80,0x60,0x01,0x10] [0x80,0x60,0x02,0x10] = true := by decide +kernel

end Verified

/-! ### The rule itself -/

-- 0 the length, 1 is 31, 2 the mask, 3 and 4 the whole words, 5 to 8 the sums.
private def sums (mask head : Nat) : Nodes :=
  [.wvar 0,.num 31,.num mask,.op .add [0,1],.op .and [3,2],.num 64,.op .add [5,0],.num head,.op .add [7,4]]

#guard tailEnds (bare (sums (Tarn.W-32) 36)) 1 0 6 8
#guard !tailEnds (bare (sums (Tarn.W-31) 36)) 1 0 6 8
#guard !tailEnds (bare (sums (Tarn.W-32) 32)) 1 0 6 8
#guard !tailEnds (bare (sums (Tarn.W-32) 36)) 2 0 6 8
#guard !tailEnds (bare (sums (Tarn.W-32) 36)) 1 1 6 8
#guard !tailEnds (bare (sums (Tarn.W-32) 36)) 1 0 8 6
