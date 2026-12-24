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

private def accepts (b : Block) (i : Info) (bs : List Nat) :=
  blockHolds tidied.nodes witness cuts bs infos b i

/-- The patch applies, the arm passes before it and is refused after it. -/
private def refused (b : Block) (i : Info) (old new : List Nat) : Bool :=
  match patch code i.entry.pc old new with
  | some bs => accepts b i code && !accepts b i bs
  | none => false

/-! ### Where a wallet is and whose -/

theorem rejectCreate : refused deployBlock deployInfo [0x5f,0x39,0xf5] [0x5f,0x39,0xf0] = true := by decide +kernel
theorem rejectCreate2 : refused spawnBlock spawnInfo [0x5f,0x39,0xf0] [0x5f,0x39,0xf5] = true := by decide +kernel
theorem rejectSalt : refused deployBlock deployInfo [0x60,0x04,0x35,0x61] [0x60,0x24,0x35,0x61] = true := by decide +kernel
theorem rejectOwner : refused deployBlock deployInfo [0x82,0x60,0xe3,0x52] [0x30,0x60,0xe3,0x52] = true := by decide +kernel
theorem rejectOwnerPlace : refused deployBlock deployInfo [0x82,0x60,0xe3,0x52] [0x82,0x60,0xe2,0x52] = true := by
  decide +kernel
theorem rejectOtherCode : refused deployBlock deployInfo [0x61,0x01,0xe4] [0x61,0x01,0xe5] = true := by decide +kernel
theorem rejectShortCode : refused deployBlock deployInfo [0x61,0x01,0x03,0x5f] [0x61,0x00,0xe3,0x5f] = true := by
  decide +kernel
theorem rejectOwnFactory : refused deployBlock deployInfo [0x30,0x82,0x14,0x60] [0x30,0x82,0x03,0x60] = true := by
  decide +kernel
-- The deposit salt has the caller in it, and the wallet is the factory's.
theorem rejectAnyCaller : refused collectBlock collectInfo [0x33,0x30,0x90,0x5f,0x52] [0x30,0x30,0x90,0x5f,0x52] = true := by
  decide +kernel
theorem rejectCallersWallet : refused collectBlock collectInfo [0x33,0x30,0x90,0x5f,0x52] [0x33,0x33,0x90,0x5f,0x52] = true := by
  decide +kernel
-- A child that failed is not returned.
theorem rejectUntested : refused collectBlock collectInfo [0xf5,0x80,0x60] [0xf5,0x30,0x60] = true := by decide +kernel
theorem rejectClose : refused collectBlock collectInfo [0xc7,0x40,0x73,0xa1] [0xc7,0x40,0x73,0xa2] = true := by decide +kernel
theorem rejectHeir : refused collectBlock collectInfo [0x60,0x20,0x52,0x5f,0x5f,0x60,0x24] [0x60,0x21,0x52,0x5f,0x5f,0x60,0x24] = true := by
  decide +kernel
theorem rejectRecord : refused deployMadeBlock deployMadeInfo [0x60,0x01,0x60,0x20,0x52] [0x60,0x02,0x60,0x20,0x52] = true := by
  decide +kernel

/-! ### What is read of the chain -/

theorem rejectGasBefore : refused deployBlock deployInfo [0x5a,0x82] [0x5f,0x82] = true := by decide +kernel
theorem rejectGasAfter : refused deployMadeBlock deployMadeInfo [0x5a,0x5f,0x49] [0x36,0x5f,0x49] = true := by decide +kernel
theorem rejectBlobIndex : refused deployMadeBlock deployMadeInfo [0x5a,0x5f,0x49] [0x5a,0x36,0x49] = true := by decide +kernel
theorem rejectBlobAsBlock : refused deployMadeBlock deployMadeInfo [0x5f,0x49] [0x5f,0x40] = true := by decide +kernel
theorem rejectBalanceAsSize : refused inspectBlock inspectInfo [0x80,0x31] [0x80,0x3b] = true := by decide +kernel
theorem rejectHashAsBalance : refused inspectBlock inspectInfo [0x81,0x3f] [0x81,0x31] = true := by decide +kernel
theorem rejectOwnCode : refused inspectBlock inspectInfo [0x85,0x3c] [0x30,0x3c] = true := by decide +kernel
theorem rejectCopyAsHash : refused inspectBlock inspectInfo [0x85,0x3c] [0x85,0x3f] = true := by decide +kernel
theorem rejectCopyOffset : refused inspectBlock inspectInfo [0x60,0x20,0x5f,0x5f,0x85] [0x60,0x20,0x36,0x5f,0x85] = true := by
  decide +kernel
theorem rejectCopyLength : refused inspectBlock inspectInfo [0x60,0x20,0x5f,0x5f,0x85] [0x60,0x1f,0x5f,0x5f,0x85] = true := by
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

private def changed (f : Flow → Flow) (b : Block) (i : Info) : Bool :=
  f b.body != b.body && accepts b i code && !accepts {b with body := f b.body} i code

theorem rejectNoSalt : changed anySalt deployBlock deployInfo = true := by decide +kernel
theorem rejectLateGas : changed lateGas deployBlock deployInfo = true := by decide +kernel

end Verified
