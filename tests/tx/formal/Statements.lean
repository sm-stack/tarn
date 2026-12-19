/- The generated runtimes have independent source equations. The
   public theorem covers dispatch, both arms and their common return. -/
import Tarn.TxProto.Segments
import Main
import Witness
import Single
import Effects
import Spend

open Tarn.TxProto
set_option Elab.async false
set_option maxRecDepth 8000

namespace Effects

theorem checked : IR.accepts code effects.read cut = true := by decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) :
    Runs cd pre code (effects cd pre) :=
  IR.verified effects.stdCore checked cd pre

/-- info: 'Effects.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Effects.bytecode

end Effects

namespace Single

#measure_tx transferCheck in
theorem checked : IR.accepts code transfer.read cut = true := by decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) :
    Runs cd pre code (transfer cd pre) :=
  IR.verified transfer.stdCore checked cd pre

end Single

namespace Spend
tx_segments spend code cut [infinite, finite]
end Spend

/-- info: 'Spend.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spend.bytecode

namespace Verified

tx_segments dispatch code cut [transfer, balanceOf]

end Verified

/-- info: 'transfer.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms transfer.stdCore

/-- info: 'dispatch.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dispatch.stdCore

/-- info: 'Tarn.TxProto.IR.verified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IR.verified

/-- info: 'Single.checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms Single.checked

/-- info: 'Single.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Single.bytecode

/-- info: 'Verified.checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms Verified.checked

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode
