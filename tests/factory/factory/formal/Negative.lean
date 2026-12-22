/- Factories that make another contract, at another address or for another
   caller, and that read something else of the chain. Each case replaces bytes
   of the checked artifact or changes the source, and the checker refuses. -/
import Statements
import Tarn.Tx.Patch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified
open Factory.Witness (witness cuts)

private def accepts (a : Arm) (bs : List Nat) :=
  check Factory.dispatch.read.nodes witness cuts bs a.1 a.2 none

/-- The patch applies, the arm passes before it and is refused after it. -/
private def refused (a : Arm) (old new : List Nat) : Bool :=
  match patch code a.2.pc old new with
  | some bs => accepts a code && !accepts a bs
  | none => false

/-! ### Where a wallet is and whose -/

theorem rejectCreate : refused deployArm [0x5f,0x39,0xf5] [0x5f,0x39,0xf0] = true := by decide +kernel
theorem rejectCreate2 : refused spawnArm [0x5f,0x39,0xf0] [0x5f,0x39,0xf5] = true := by decide +kernel
theorem rejectSalt : refused deployArm [0x60,0x04,0x35,0x61] [0x60,0x24,0x35,0x61] = true := by decide +kernel
theorem rejectOwner : refused deployArm [0x81,0x61,0x01,0x31,0x52] [0x30,0x61,0x01,0x31,0x52] = true := by decide +kernel
theorem rejectOwnerPlace : refused deployArm [0x81,0x61,0x01,0x31,0x52] [0x81,0x61,0x01,0x30,0x52] = true := by
  decide +kernel
theorem rejectOtherCode : refused deployArm [0x61,0x02,0x41] [0x61,0x02,0x42] = true := by decide +kernel
theorem rejectShortCode : refused deployArm [0x61,0x01,0x51,0x5f] [0x61,0x01,0x31,0x5f] = true := by decide +kernel
theorem rejectOwnFactory : refused deployArm [0x81,0x14,0x15] [0x81,0x03,0x15] = true := by decide +kernel
-- The deposit salt has the caller in it, and the wallet is the factory's.
theorem rejectAnyCaller : refused collectArm [0x33,0x30,0x90,0x5f,0x52] [0x30,0x30,0x90,0x5f,0x52] = true := by
  decide +kernel
theorem rejectCallersWallet : refused collectArm [0x33,0x30,0x90,0x5f,0x52] [0x33,0x33,0x90,0x5f,0x52] = true := by
  decide +kernel
-- A child that failed is not returned.
theorem rejectUntested : refused collectArm [0xf5,0x80,0x15] [0xf5,0x80,0x5f] = true := by decide +kernel
theorem rejectClose : refused collectArm [0xc7,0x40,0x73,0xa1] [0xc7,0x40,0x73,0xa2] = true := by decide +kernel
theorem rejectHeir : refused collectArm [0x60,0x20,0x52,0x5f,0x5f,0x60,0x24] [0x60,0x21,0x52,0x5f,0x5f,0x60,0x24] = true := by
  decide +kernel
theorem rejectRecord : refused deployMadeArm [0x60,0x01,0x60,0x20,0x52] [0x60,0x02,0x60,0x20,0x52] = true := by
  decide +kernel

/-! ### What is read of the chain -/

theorem rejectGasBefore : refused deployArm [0x5a,0x81] [0x5f,0x81] = true := by decide +kernel
theorem rejectGasAfter : refused deployMadeArm [0x5a,0x5f,0x49] [0x36,0x5f,0x49] = true := by decide +kernel
theorem rejectBlobIndex : refused deployMadeArm [0x5a,0x5f,0x49] [0x5a,0x36,0x49] = true := by decide +kernel
theorem rejectBlobAsBlock : refused deployMadeArm [0x5f,0x49] [0x5f,0x40] = true := by decide +kernel
theorem rejectBalanceAsSize : refused inspectArm [0x80,0x31] [0x80,0x3b] = true := by decide +kernel
theorem rejectHashAsBalance : refused inspectArm [0x81,0x3f] [0x81,0x31] = true := by decide +kernel
theorem rejectOwnCode : refused inspectArm [0x85,0x3c] [0x30,0x3c] = true := by decide +kernel
theorem rejectCopyAsHash : refused inspectArm [0x85,0x3c] [0x85,0x3f] = true := by decide +kernel
theorem rejectCopyOffset : refused inspectArm [0x60,0x20,0x5f,0x5f,0x85] [0x60,0x20,0x36,0x5f,0x85] = true := by
  decide +kernel
theorem rejectCopyLength : refused inspectArm [0x60,0x20,0x5f,0x5f,0x85] [0x60,0x1f,0x5f,0x5f,0x85] = true := by
  decide +kernel

/-! ### The same code for another source -/

private def anySalt : Flow → Flow
  | .create a (some _) x j p => .create a none x j p
  | .require c d p => .require c d (anySalt p)
  | .read q j p => .read q j (anySalt p)
  | .look q j p => .look q j (anySalt p)
  | p => p
/-- The gas before the creation, read after it. -/
private def lateGas : Flow → Flow
  | .look q j (.create a s x i p) => .create a s x i (.look q j p)
  | .require c d p => .require c d (lateGas p)
  | .read q j p => .read q j (lateGas p)
  | p => p

private def changed (f : Flow → Flow) (a : Arm) : Bool :=
  f a.1 != a.1 && accepts a code && !accepts (f a.1,a.2) code

theorem rejectNoSalt : changed anySalt deployArm = true := by decide +kernel
theorem rejectLateGas : changed lateGas deployArm = true := by decide +kernel

end Verified
