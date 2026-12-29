import Main
import Witness
import Creation
import Tarn.Tx.Segments
import Tarn.Tx.Constructor

open Tarn.Tx

namespace Verified

tx_segments Tables.dispatch code witness cuts states

tx_encoded_call Tables.dispatch code

/-- What the constructor deploys before the immutable word. -/
def runtime : List Nat := code ++ Tables.child

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall
end Verified

-- The constructor, for the runtime above and any bytes after it.
namespace Created
tx_deploys Tables.create Verified.runtime code witness cuts

/-- info: 'Created.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Created.bytecode
end Created
