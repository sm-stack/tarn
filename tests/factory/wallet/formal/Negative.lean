/- Wallets that anyone can end, or that pay another heir, and constructors
   that keep another owner. The checker refuses each. -/
import Statements
import Tarn.Tx.Patch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified
open Wallet.Witness (witness cuts)

private def accepts (b : Block) (i : Info) (bs : List Nat) :=
  blockHolds tidied.nodes witness cuts bs infos b i

/-- The patch applies, the arm passes before it and is refused after it. -/
private def refused (b : Block) (i : Info) (old new : List Nat) : Bool :=
  match patch code i.entry.pc old new with
  | some bs => accepts b i code && !accepts b i bs
  | none => false

theorem rejectAnyone : refused closeBlock closeInfo [0x33,0x5f,0x54] [0x32,0x5f,0x54] = true := by decide +kernel
theorem rejectStranger : refused closeBlock closeInfo [0x16,0x18,0x60] [0x16,0x11,0x60] = true := by decide +kernel
-- What stands past the end is the next method, which this one never reaches.
theorem rejectHeir : refused closeBlock closeInfo [0x57,0xff,0x5b] [0x57,0x30,0xff] = true := by decide +kernel
theorem rejectWideHeir : refused closeBlock closeInfo [0x81,0x83,0x10,0x17] [0x5f,0x83,0x10,0x17] = true := by
  decide +kernel
theorem rejectNoEnd : refused closeBlock closeInfo [0x57,0xff,0x5b,0x60] [0x57,0x5f,0x5f,0xf3] = true := by decide +kernel
theorem rejectRevert : refused closeBlock closeInfo [0x57,0xff,0x5b,0x60] [0x57,0x5f,0x5f,0xfd] = true := by decide +kernel
/-- Returning is not ending, in the source either. -/
theorem rejectReturn : (closeBlock.body != Flow.finish [] && accepts closeBlock closeInfo code &&
    !accepts {closeBlock with body := .finish []} closeInfo code) = true := by decide +kernel

end Verified

namespace Created
open Wallet.Creation (witness cuts)

private def accepts (bs : List Nat) :=
  check tidied.nodes witness cuts bs tidied.body (cut 0 []) none

private def refused (old new : List Nat) : Bool :=
  match patch code 0 old new with
  | some bs => accepts code && !accepts bs
  | none => false

theorem rejectArgument : refused [0x61,0x00,0xe3] [0x61,0x00,0xe2] = true := by decide +kernel
theorem rejectSlot : refused [0x5f,0x55,0x60,0xab] [0x34,0x55,0x60,0xab] = true := by decide +kernel
theorem rejectImage : refused [0x61,0x00,0x38] [0x61,0x00,0x39] = true := by decide +kernel
theorem rejectShortImage : refused [0x60,0xab,0x5f,0xf3] [0x60,0xaa,0x5f,0xf3] = true := by decide +kernel

end Created
