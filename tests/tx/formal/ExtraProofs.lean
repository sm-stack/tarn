/- The generated runtimes have independent source equations. The
   public theorem covers dispatch, both arms and their direct returns. -/
import Tarn.Tx.Segments
import Tarn.Tx.Timer
import Statements
import Single
import Effects
import Spend

open Tarn.Tx
set_option Elab.async false
set_option maxRecDepth 8000

namespace Effects

-- The repeated write is gone from the code, so it is the simpler entry
-- that is checked.
tx_tidied effects.read

theorem checked : DAG.accepts tidied witness cuts code = true := by decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) :
    Runs cd pre code (effects cd pre) :=
  DAG.verifiedSource (effects.stdCore.trans (tidies [] []).symm) checked cd pre

/-- info: 'Effects.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Effects.bytecode

end Effects

namespace Single

tx_tidied transfer.read

#measure_tx transferCheck in
theorem checked : DAG.accepts tidied witness cuts code = true := by decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) :
    Runs cd pre code (transfer cd pre) :=
  DAG.verifiedSource (transfer.stdCore.trans (tidies [] []).symm) checked cd pre

end Single

namespace Spend
tx_segments spend code witness cuts states [infinite, finite]
end Spend

/-- info: 'Spend.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spend.bytecode

/-- info: 'Single.checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms Single.checked

/-- info: 'Single.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Single.bytecode
