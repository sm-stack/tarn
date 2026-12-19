import Main
import Witness
import Tarn.TxProto.Segments

open Tarn.TxProto

set_option Elab.async false
set_option maxRecDepth 16000

-- Also tie the certificate to the reviewed layout when compiling directly.
theorem layoutLocked : Ledger.layout = include_str "../storage.lock.json" := by decide +kernel

namespace Verified

tx_segments dispatch code cut [initToken, totalSupply, balanceOf, allowance, transfer, approve,
  infinite, finite]

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode
end Verified

/-- info: 'dispatch.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dispatch.stdCore
