/- Changed codes and orders that would open the lock of the vault or pay the
   wrong amount. Each case replaces bytes of the checked artifact and is
   refused where the original passes, or keeps the bytes and changes the
   order in the source. The rules of the calls themselves are in
   `tests/calls`. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified
open Safe.Witness (witness cuts)

private def accepts (a : Arm) := check Safe.dispatch.read.nodes witness cuts code a.1 a.2 none
private def refused (a : Arm) (old new : List Nat) : Bool :=
  stands Safe.dispatch.read.nodes witness cuts code a old &&
  refuses Safe.dispatch.read.nodes witness cuts code a old new

/-! ### The lock -/

-- Each writer reads the transient word and goes on where it is zero.
theorem rejectStoredLock : refused withdrawArm [0x5f,0x5c] [0x5f,0x54] = true := by decide +kernel
theorem rejectOtherLock : refused withdrawArm [0x5f,0x5c] [0x30,0x5c] = true := by decide +kernel
theorem rejectOpenDeposit : refused depositArm [0x5f,0x5c,0x61] [0x5f,0x5b,0x61] = true := by decide +kernel
theorem rejectOpenReceive : refused gotArm [0x5f,0x5c,0x61] [0x5f,0x5b,0x61] = true := by decide +kernel
theorem rejectOpenFallback : refused otherArm [0x5f,0x5c,0x61] [0x5f,0x5b,0x61] = true := by decide +kernel

theorem rejectUntaken : refused withdrawArm [0x60,0x01,0x5f,0x5d] [0x60,0x00,0x5f,0x5d] = true := by decide +kernel
theorem rejectTakenInStorage : refused withdrawArm [0x60,0x01,0x5f,0x5d] [0x60,0x01,0x5f,0x55] = true := by
  decide +kernel
theorem rejectKept : refused withdrawDoneArm [0x5f,0x5f,0x5d] [0x5f,0x5f,0x50] = true := by decide +kernel
theorem rejectKeptAtOne : refused withdrawDoneArm [0x5f,0x5f,0x5d] [0x47,0x5f,0x5d] = true := by decide +kernel

/-! ### The payment -/

theorem rejectForeignPayee : refused withdrawArm [0x88,0x85,0x5f,0x19,0xf1] [0x88,0x32,0x5f,0x19,0xf1] = true := by
  decide +kernel
theorem rejectWholeBalance : refused withdrawArm [0x88,0x85,0x5f,0x19,0xf1] [0x47,0x85,0x5f,0x19,0xf1] = true := by
  decide +kernel
-- The guard of the debit is `old < amount`.
theorem rejectUncovered : refused withdrawArm [0x86,0x81,0x10,0x61] [0x81,0x86,0x10,0x61] = true := by decide +kernel
theorem rejectUndebited : refused withdrawArm [0x86,0x90,0x03,0x90,0x55] [0x86,0x90,0x50,0x90,0x55] = true := by
  decide +kernel
theorem rejectCreditedCaller : refused depositArm [0x33,0x34] [0x32,0x34] = true := by decide +kernel

/-! The code is the same, and the source pays before it writes: the total's
write, and then the lock's, comes after the call. -/

/-- Move the last write before the first call behind it. -/
private def late : Flow → Flow
  | .write t k v (.ask q x j p) => .ask q x j (.write t k v p)
  | .write t k v p => .write t k v (late p)
  | .require c d p => .require c d (late p)
  | .read q j p => .read q j (late p)
  | p => p

/-- Leave out the first write, which takes the lock. -/
private def unlocked : Flow → Flow
  | .write true _ _ p => p
  | .require c d p => .require c d (unlocked p)
  | .read q j p => .read q j (unlocked p)
  | p => p

theorem rejectPaidFirst : late withdrawArm.1 ≠ withdrawArm.1 ∧
    accepts (late withdrawArm.1,withdrawArm.2) = false := by decide +kernel
theorem rejectUnlockedSource : unlocked withdrawArm.1 ≠ withdrawArm.1 ∧
    accepts (unlocked withdrawArm.1,withdrawArm.2) = false := by decide +kernel

/-! ### The question to another vault -/

theorem rejectOtherOwner : refused acrossArm [0x60,0x24,0x60,0x1c,0x85] [0x60,0x24,0x60,0x1c,0x30] = true := by
  decide +kernel
theorem rejectClosedGas : refused acrossArm ((0x7f :: Tarn.bytesOf 32 (Tarn.W-2)) ++ [0xfa])
    ((0x7f :: Tarn.bytesOf 32 (Tarn.W-1)) ++ [0xfa]) = true := by decide +kernel
theorem rejectShortReply : refused acrossDoneArm [0x3d,0x60,0x20,0x11] [0x3d,0x60,0x1f,0x11] = true := by
  decide +kernel

end Verified
