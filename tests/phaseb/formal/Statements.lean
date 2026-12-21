import Main
import Witness

open Tarn.Tx Tarn.Tx.DAG
set_option Elab.async false
set_option maxRecDepth 16000

namespace Verified

theorem checked : accepts accumulate.read witness cuts code = true := by
  decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) : Runs cd pre code (accumulate cd pre) :=
  verifiedSource accumulate.stdCore checked cd pre

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode
end Verified
