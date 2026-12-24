/- Changed codes that would run other code in the proxy, take ether from
   strangers or pay the wrong account. Each is refused where the original
   passes. The rules of the calls themselves are in `tests/calls`. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused (b : Block) (i : Info) (old new : List Nat) : Bool :=
  stands tidied.nodes witness cuts code infos b i old &&
  refuses tidied.nodes witness cuts code infos b i old new

/-- The proxy is the end of the routing tree, outside every method. -/
private def proxyBlock : Block := ⟨tidied.body,.stop⟩
private def proxyInfo : Info := {entry := Tarn.Tx.DAG.cut 0 []}

-- Slot 0 holds the vault, slot 1 the code that the proxy runs.
theorem rejectOtherCode : refused proxyBlock proxyInfo [0x60,0x01,0x54,0x16] [0x60,0x00,0x54,0x16] = true := by decide +kernel
theorem rejectProxyAsCallcode : refused proxyBlock proxyInfo [0xf4] [0xf2] = true := by decide +kernel
theorem rejectCutCalldata : refused proxyBlock proxyInfo [0x36,0x5f,0x5f,0x37,0xf4] [0x34,0x5f,0x5f,0x37,0xf4] = true := by
  decide +kernel
theorem rejectSwallowedRevert : refused proxyFailedBlock proxyFailedInfo [0x5f,0xfd] [0x5f,0xf3] = true := by decide +kernel

-- Whoever starts the transaction is not who sent the ether.
theorem rejectOrigin : refused fromVaultBlock fromVaultInfo [0x33] [0x32] = true := by decide +kernel
theorem rejectStrangers : refused fromVaultBlock fromVaultInfo [0x16,0x18] [0x16,0x10] = true := by decide +kernel

-- The vault gets the call's value, and the caller what the vault paid.
theorem rejectKeptValue : refused putBlock putInfo [0x60,0x04,0x60,0x1c,0x88,0x85,0x89,0xf1] [0x60,0x04,0x60,0x1c,0x5f,0x85,0x89,0xf1] = true := by
  decide +kernel
theorem rejectUncheckedReply : refused putDoneBlock putDoneInfo [0x3d,0x60,0x20,0x11] [0x3d,0x60,0x1f,0x11] = true := by
  decide +kernel
theorem rejectOtherPayee : refused takenBlock takenInfo [0x87,0x85,0x8e,0xf1] [0x87,0x32,0x8e,0xf1] = true := by
  decide +kernel
theorem rejectUnpaid : refused takenBlock takenInfo [0x87,0x85,0x8e,0xf1] [0x5f,0x85,0x8e,0xf1] = true := by decide +kernel
theorem rejectUndebited : refused takeBlock takeInfo [0x03,0x80,0x91,0x55] [0x50,0x80,0x91,0x55] = true := by decide +kernel
theorem rejectIgnoredVault : refused takeBlock takeInfo [0xf1,0x61,0x01,0xa1,0x57,0x3d,0x5f,0x5f,0x3e,0x3d,0x5f,0xfd] [0xf1,0x61,0x01,0xa1,0x57,0x5b,0x5b,0x5b,0x5b,0x5b,0x5b,0x5b] = true := by
  decide +kernel

end Verified
