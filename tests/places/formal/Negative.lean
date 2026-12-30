/- Codes that test less of a struct in the calldata than the source, or read
   another part of it. The original passes each check that refuses the
   change. -/
import Statements
import Tarn.Tx.Patch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused (b : Block) (i : Info) (old new : List Nat) : Bool :=
  stands tidied.nodes witness cuts code infos b i old && refuses tidied.nodes witness cuts code infos b i old new

/-- The head of the order has twelve words, and all of it is there. -/
theorem rejectHead : refused termsBlock termsInfo [0x61,0x01,0x80,0x81,0x10] [0x61,0x01,0x60,0x81,0x10] = true := by decide +kernel
/-- The offset of the payouts is a multiple of 32. -/
theorem rejectAligned : refused termsBlock termsInfo [0x60,0x20,0x83,0x06] [0x60,0x10,0x83,0x06] = true := by decide +kernel
/-- The payouts are the fourth member, and the third has an offset as well. -/
theorem rejectMember : refused termsBlock termsInfo [0x60,0x60,0x83,0x01,0x35] [0x60,0x40,0x83,0x01,0x35] = true := by decide +kernel
/-- A flag is zero or one. -/
theorem rejectFlag : refused termsBlock termsInfo [0x80,0x60,0x01,0x10] [0x80,0x60,0x02,0x10] = true := by decide +kernel
/-- The tick has 24 bits. -/
theorem rejectTick : refused termsBlock termsInfo [0x62,0x80,0x00,0x00] [0x62,0x40,0x00,0x00] = true := by decide +kernel
/-- The index of a payout is below their number. -/
theorem rejectIndex : refused termsBlock termsInfo [0x8c,0x82,0x10,0x60] [0x8c,0x82,0x11,0x60] = true := by decide +kernel
/-- An item has five words, and those of all items are there. -/
theorem rejectItems : refused itemAtBlock itemAtInfo [0x60,0x05,0x60,0x20,0x82] [0x60,0x04,0x60,0x20,0x82] = true := by decide +kernel

end Verified
