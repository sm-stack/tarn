-- SPDX-License-Identifier: MIT
/- What is proved of the generated code. `tarn build` writes Witness.lean, and
   the kernel checks it here against Main.lean. -/
import LoopChecks

open Tarn.Tx

namespace Verified
tx_segments dispatch code witness cuts states

tx_encoded_call dispatch code

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall
end Verified
