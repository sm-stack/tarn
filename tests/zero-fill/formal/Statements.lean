import Main
-- An editor marks the next one as missing until the first `tarn build`.
import Witness
import Tarn.Tx.Segments

open Tarn.Tx

namespace Verified
tx_segments Zeros.dispatch code witness cuts states

tx_encoded_call Zeros.dispatch code

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall
end Verified
