/- Code that leaves out what a standard module is there for. Each case
   replaces bytes of the checked artifact and is refused where the original
   passes. -/
import Statements
import Tarn.Tx.Patch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.DAG Tarn.Tx.Std

set_option maxRecDepth 16000

-- A body that calls and gives a list of words is not read. `return []` goes
-- after `guarded`.
def listed : Tx (List Nat) :=
  ReentrancyGuard.guarded lock do
    SafeERC20.transfer 5 6 7
    return []

/-- error: unsupported Tx primitive -/
#guard_msgs (substring := true) in
tx_dispatch readsListed [] fallback listed

namespace Verified

private def accepts (a : Arm) (bs : List Nat) :=
  check tidied.nodes witness cuts bs a.1 a.2 none

/-- The patch applies, the arm passes before it and is refused after it. -/
private def refused (a : Arm) (old new : List Nat) : Bool :=
  match patch code a.2.pc old new with
  | some bs => accepts a code && !accepts a bs
  | none => false

example : (patch code withdrawArm.2.pc [0x5f,0x5c] [0x5f,0x5c]).any (accepts withdrawArm) = true := by decide +kernel

/-! ### Ownable -/

theorem rejectOrigin : refused setPausedArm [0x33,0x5f,0x54] [0x32,0x5f,0x54] = true := by decide +kernel
theorem rejectOtherTest : refused setPausedArm [0x81,0x14] [0x81,0x11] = true := by decide +kernel
-- The current owner is tested against zero, not the next one.
theorem rejectZeroOwner : refused transferOwnershipArm [0x83,0x61] [0x82,0x61] = true := by decide +kernel

/-! ### ReentrancyGuard -/

-- The lock is read from storage, or not at all.
theorem rejectStorageLock : refused withdrawArm [0x5f,0x5c] [0x5f,0x54] = true := by decide +kernel
theorem rejectNoTest : refused withdrawArm [0x5f,0x5c,0x61] [0x5f,0x5f,0x61] = true := by decide +kernel
theorem rejectUnlockedRead : refused creditArm [0x5f,0x5c,0x61] [0x5f,0x5f,0x61] = true := by decide +kernel
-- It is not taken, or never given back.
theorem rejectNotTaken : refused depositArm [0x60,1,0x5f,0x5d] [0x60,0,0x5f,0x5d] = true := by decide +kernel
theorem rejectNotLeft : refused withdrawArm [0x5f,0x5f,0x5d,0x00] [0x5f,0x5f,0x55,0x00] = true := by decide +kernel

/-! ### SafeERC20 -/

theorem rejectOtherMethod : refused withdrawArm [0x63,0xa9,0x05,0x9c,0xbb] [0x63,0x09,0x5e,0xa7,0xb3] = true := by
  decide +kernel
theorem rejectOtherWord : refused withdrawArm [0x60,1,0x90,0x14] [0x60,2,0x90,0x14] = true := by decide +kernel
theorem rejectShortAnswer : refused withdrawArm [0x60,0x20,0x11] [0x60,0x1f,0x11] = true := by decide +kernel
-- An account that is there without code has a hash and no size.
theorem rejectCodeHash : refused withdrawArm [0x81,0x3b] [0x81,0x3f] = true := by decide +kernel
theorem rejectCallSize : refused depositArm [0x3d,0x80] [0x36,0x80] = true := by decide +kernel

end Verified
