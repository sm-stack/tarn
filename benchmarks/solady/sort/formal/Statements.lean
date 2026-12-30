-- SPDX-License-Identifier: MIT
/- What is proved of the generated code. `tarn build` writes Witness.lean, and
   the kernel checks it here against Main.lean. -/
import Main
-- An editor marks the next one as missing until the first `tarn build`.
import Witness
import Tarn.Tx.Segments

open Tarn.Tx

namespace Verified
set_option maxRecDepth 16000 in
theorem bytecode (cd : TxCall) (pre : Own) : Tarn.EVM.Runs cd pre code (dispatch cd pre) :=
  DAG.Runtime.verified dispatch.stdCore runtimeChecked (by decide +kernel) cd pre

tx_encoded_call dispatch code

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall
end Verified
