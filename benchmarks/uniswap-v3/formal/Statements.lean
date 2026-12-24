-- SPDX-License-Identifier: GPL-2.0-or-later
/- What is proved of the generated code. `tarn build` writes Witness.lean, and
   the kernel checks it here against Main.lean. -/
import Main
-- An editor marks the next one as missing until the first `tarn build`.
import Witness
import Tarn.Tx.Segments

open Tarn.Tx

namespace Verified
tx_segments dispatch code witness cuts states

tx_encoded_call dispatch code

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall
end Verified
