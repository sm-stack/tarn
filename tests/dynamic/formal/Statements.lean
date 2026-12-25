import Main
import Witness
import Tarn.Tx.Segments

open Tarn.Tx

set_option Elab.async false
set_option maxRecDepth 16000

namespace Verified

tx_segments dispatch code witness cuts states [total, fill]

tx_encoded_call dispatch code

theorem codeBytes : ∀ b ∈ code, b < 256 := by decide +kernel

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall
end Verified
