/- Codes of the raw methods that read or test another word than the source, or
   revert with another error. The original passes each check that refuses the
   change. -/
import Statements
import Tarn.Tx.Patch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused (b : Block) (i : Info) (old new : List Nat) : Bool :=
  stands tidied.nodes witness cuts code infos b i old && refuses tidied.nodes witness cuts code infos b i old new

/-- The offset of the order is at byte 4 and is 32. -/
theorem rejectOffsetWord : refused fillBlock fillInfo [0x60,0x04,0x35] [0x60,0x24,0x35] = true := by decide +kernel
theorem rejectOffset : refused fillBlock fillInfo [0x60,0x20,0x14] [0x60,0x40,0x14] = true := by decide +kernel
/-- The error of `WrongValue`, and a revert with no data as a decoder has. -/
theorem rejectError : refused fillBlock fillInfo [0x63,0xdf,0x7a,0xf0,0xc0] [0x63,0x19,0x5a,0x3c,0xa1] = true := by decide +kernel
theorem rejectNoData : refused fillBlock fillInfo [0x60,0x04,0x60,0x1c,0xfd] [0x5f,0x5f,0x5b,0x5b,0xfd] = true := by decide +kernel
/-- The limit on the length of the list. -/
theorem rejectCount : refused fillBlock fillInfo [0x64,1,0,0,0,0] [0x64,2,0,0,0,0] = true := by decide +kernel
/-- The amount is the second word, after an address that is not looked at. -/
theorem rejectAmount : refused amountOfBlock amountOfInfo [0x60,0x24,0x35] [0x60,0x04,0x35] = true := by decide +kernel

end Verified
