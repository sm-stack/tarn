import Ordered
import Kernels

open Tarn.Tx Tarn.Tx.DAG
set_option maxRecDepth 16000
set_option Elab.async false

namespace Sweep
theorem checked : (loopEntry bump sweep).accepts witness cuts code back = true := by decide +kernel
theorem bytecode (cd : TxCall) (s : Own) : Runs cd s code ((loopEntry bump sweep).run cd s) :=
  Loop.verified checked cd s
end Sweep

namespace SelectAmount
def program := entry selectAmount
theorem checked : accepts program witness cuts code = true := by decide +kernel
theorem bytecode : ∀ cd s, Runs cd s code (program.run cd s) :=
  @DAG.verified program witness cuts code checked
end SelectAmount

namespace Ticker
theorem checked : accepts (entry ticker (some false)) witness cuts code = true := by decide +kernel
theorem bytecode (cd : TxCall) (s : Own) : Runs cd s code ((entry ticker (some false)).run cd s) :=
  DAG.verified checked cd s
end Ticker

namespace Mirror
theorem checked : accepts (entry mirror (some true)) witness cuts code = true := by decide +kernel
theorem bytecode (cd : TxCall) (s : Own) : Runs cd s code ((entry mirror (some true)).run cd s) :=
  DAG.verified checked cd s
end Mirror

/-- info: 'Sweep.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Sweep.bytecode

/-- info: 'SelectAmount.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelectAmount.bytecode

/-- info: 'Ticker.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ticker.bytecode

/-- info: 'Mirror.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Mirror.bytecode
