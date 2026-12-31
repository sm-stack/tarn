/- The generated runtimes have independent source equations. The
   public theorem covers dispatch, both arms and their direct returns. -/
import Tarn.Tx.Segments
import Main
import Witness

open Tarn.Tx
set_option Elab.async false
set_option maxRecDepth 8000

namespace Verified

tx_segments dispatch code witness cuts states [transfer, balanceOf]

end Verified

/-- info: 'transfer.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms transfer.stdCore

/-- info: 'dispatch.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dispatch.stdCore

/-- info: 'Tarn.Tx.DAG.verified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms DAG.verified

/-- info: 'Verified.checked' depends on axioms: [propext] -/
#guard_msgs in #print axioms Verified.checked

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode
