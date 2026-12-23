/- What is proved of the generated code. `tarn build` writes Witness.lean and
   Creation.lean, and the kernel checks them here against Main.lean. -/
import Main
-- An editor marks the next two as missing until the first `tarn build`.
import Witness
import Creation
import Tarn.Tx.Segments
import Tarn.Tx.Constructor

open Tarn.Tx

set_option Elab.async false
set_option maxRecDepth 16000

namespace Verified
-- One name of your choice for each arm of the code: each method has one, and
-- one more for each way to go on after a call. `tarn build` prints how many.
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
