import Main
import Witness
import Tarn.Tx.Segments

open Tarn.Tx

namespace Verified
tx_segments dispatch code witness cuts states

example : ∀ (cd : TxCall) (pre : Own), Runs cd pre code (dispatch cd pre) := bytecode

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode
end Verified
