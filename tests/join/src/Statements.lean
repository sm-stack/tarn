/- The claim, over the data in First and the checks in Second. An audit replays
   each of the three by itself. -/
import Second

open Tarn.Tx

namespace Verified

set_option tarn.parts 6 in
tx_segments dispatch code witness cuts states

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- The claim says nothing of the modules. -/
theorem same : @bytecode = (bytecode : ∀ cd pre, Runs cd pre code (dispatch cd pre)) := rfl

end Verified
