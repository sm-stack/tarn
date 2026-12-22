import Main
import Witness
import Tarn.Tx.Segments

open Tarn.Tx Tarn.Tx.DAG
set_option Elab.async false
set_option maxRecDepth 16000

namespace Verified

tx_tidied accumulate.read

theorem checked : accepts tidied witness cuts code = true := by
  decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) : Runs cd pre code (accumulate cd pre) :=
  verifiedSource (accumulate.stdCore.trans (tidies [] []).symm) checked cd pre

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode
end Verified
