import Main
import Witness
import Creation
import Tarn.Tx.Segments
import Tarn.Tx.Constructor

open Tarn.Tx

set_option Elab.async false
set_option maxRecDepth 16000

-- Also tie the certificate to the reviewed layout when compiling directly.
theorem layoutLocked : Ledger.layout = include_str "../storage.lock.json" := by decide +kernel

namespace Verified

tx_segments dispatch code witness cuts states [initToken, totalSupply, balanceOf, allowance, transfer, approve,
  transferFrom, infinite, finite, name, symbol, decimals]

tx_encoded_call dispatch code

theorem codeBytes : ∀ b ∈ code, b < 256 := by decide +kernel

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall

theorem nameCall (cd : TxCall) (s : Own) :
    Runs (External.input dispatch.methods[7] [] {cd with value := 0}) s code
      (.pure (abiString! "Reference") s) :=
  @encodedCall dispatch.methods[7] [] (List.getElem_mem _)
    (by decide +kernel) {cd with value := 0} s (.inr rfl)

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode
end Verified

/-- info: 'dispatch.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dispatch.stdCore

-- The constructor, for the runtime above and any bytes after it.
namespace Created
tx_deploys create Verified.code code witness cuts

/-- info: 'Created.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Created.bytecode
end Created
