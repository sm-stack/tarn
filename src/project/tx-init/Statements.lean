/- What is proved of the generated code. `tarn build` writes Witness.lean and
   Creation.lean, and the kernel checks them here against Main.lean. -/
import Main
import Witness
import Creation
import Tarn.Tx.Segments
import Tarn.Tx.Constructor

open Tarn.Tx

set_option Elab.async false
set_option maxRecDepth 16000

namespace Verified
-- One name for each method of `tx_dispatch`, in its order. A method that
-- calls or creates takes one more for each way to go on after it.
tx_segments dispatch code witness cuts states [count, increment]

tx_encoded_call dispatch code

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall
end Verified

-- The constructor, for the runtime above and any arguments after it.
namespace Created
tx_deploys create Verified.code code witness cuts

/-- info: 'Created.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Created.bytecode
end Created
