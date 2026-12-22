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

-- The repeated write is gone from the code, so the entry is fused first.
theorem checked : DAG.accepts effects.read.fuse witness cuts code = true := by decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) :
    Runs cd pre code (effects cd pre) :=
  DAG.verifiedSource (effects.stdCore.trans (DAG.fuse_eval effects.read [] []).symm) checked cd pre

/-- info: 'Effects.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Effects.bytecode

end Effects

namespace Single

#measure_tx transferCheck in
theorem checked : DAG.accepts transfer.read witness cuts code = true := by decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) :
    Runs cd pre code (transfer cd pre) :=
  DAG.verifiedSource transfer.stdCore checked cd pre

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
