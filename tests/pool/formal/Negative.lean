/- A pool whose code does something other than the source says: another
   field of a shared slot, another fee, another token or no lock. Each case
   replaces bytes of an arm that Statements accepts and is refused. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 65536

namespace Verified

/-- A test of `swap` names the block of it that its bytes are in. -/
private def refused (b : Block) (i : Info) (old new : List Nat) : Bool :=
  refuses tidied.nodes witness cuts code infos b i old new

-- Bytes that are not in the code are no case.
example : refused setFeeBlock setFeeInfo [0xfe,0xfe,0xfe] [0xfe,0xfe,0xff] = false := by decide +kernel

/-! ### Fields that share a slot -/

/-- The second reserve is read a byte too high, and the stamp too low. -/
theorem rejectReserveShift : refused program.at49Block program.at49Info [0x60,0x70,0x1c] [0x60,0x78,0x1c] = true := by decide +kernel
theorem rejectStampShift : refused program.at50Block program.at50Info [0x60,0xe0,0x1c] [0x60,0xd8,0x1c] = true := by decide +kernel
/-- The second reserve is written without the rest of the slot. -/
theorem rejectLostStamp : refused swapPaidBlock swapPaidInfo [0x60,0x70,0x1b,0x17,0x5f,0x55] [0x60,0x70,0x1b,0x16,0x5f,0x55] = true := by
  decide +kernel
theorem rejectFeeShift : refused setFeeBlock setFeeInfo [0x60,0xe0,0x1b] [0x60,0xf0,0x1b] = true := by decide +kernel

/-! ### Amounts -/

theorem rejectFeeUnit : refused program.at51Block program.at51Info [0x61,0x27,0x10] [0x61,0x27,0x0f] = true := by decide +kernel
/-- The owner gets a fifth of the fee. -/
theorem rejectShare : refused program.at51Block program.at51Info [0x60,0x06,0x81,0x04] [0x60,0x05,0x81,0x04] = true := by decide +kernel
/-- The two directions are swapped. -/
theorem rejectDirection : refused program.at51Block program.at51Info [0x85,0x87,0x18,0x88,0x02,0x87,0x18] [0x85,0x87,0x18,0x88,0x02,0x86,0x18] = true := by
  decide +kernel

/-! ### Tokens, the owner and the lock -/

/-- `CODECOPY` of immutable word `i`, up to the operand that names it. -/
private def word (i : Nat) := 0x61 :: Tarn.bytesOf 2 (code.length + 32*i)

theorem rejectOtherToken : refused swapPaidBlock swapPaidInfo (word 0) (word 1) = true := by decide +kernel
theorem rejectPastWords : refused swapPaidBlock swapPaidInfo (word 1) (word 3) = true := by decide +kernel
theorem rejectOrigin : refused collectBlock collectInfo [0x33,0x60,0x20] [0x32,0x60,0x20] = true := by decide +kernel
/-- The fees are asked for with another method. -/
theorem rejectSelector : refused swapPaidBlock swapPaidInfo [0xa9,0x05,0x9c,0xbb] [0xa9,0x05,0x9c,0xba] = true := by decide +kernel
/-- A token that failed is taken to have paid. -/
theorem rejectIgnoredFailure : refused swapPaidBlock swapPaidInfo [0xf1,0x61,0x03,0x63,0x57,0x3d,0x5f,0x5f,0x3e,0x3d,0x5f,0xfd] [0xf1,0x61,0x03,0x63,0x57,0x5b,0x5b,0x5b,0x5b,0x5b,0x5b,0x5b] = true := by
  decide +kernel
/-- The lock is written to storage, or is not given back. -/
theorem rejectStoredLock : refused program.at47Block program.at47Info [0x60,0x01,0x5f,0x5d] [0x60,0x01,0x5f,0x55] = true := by decide +kernel
theorem rejectKeptLock : refused swapSentBlock swapSentInfo [0x5f,0x5f,0x5d] [0x33,0x5f,0x5d] = true := by decide +kernel

end Verified
