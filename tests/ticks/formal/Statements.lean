import Main
import Witness
import Tarn.Tx.Segments

open Tarn.Tx

namespace Verified

/-- The lock says `int24` and the other signed types as solc's layout does. -/
theorem layoutLocked : Pool.layout = include_str "../storage.lock.json" := rfl

tx_segments dispatch code witness cuts states

tx_encoded_call dispatch code

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall

end Verified
