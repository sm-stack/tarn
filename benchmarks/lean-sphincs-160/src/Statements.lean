-- SPDX-License-Identifier: MIT
/- What is proved of the generated code. `tarn build` writes Witness.lean, and
   the kernel checks it here against Main.lean. -/
import Main
-- An editor marks the next one as missing until the first `tarn build`.
import Witness
import Tarn.Tx.Segments

open Tarn.Tx

namespace Verified
tx_segments dispatch code witness cuts states

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode
end Verified
