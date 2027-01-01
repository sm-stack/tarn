import Main
import Witness
import Tarn.Tx.Segments
open Tarn.Tx
set_option Elab.async false
set_option maxRecDepth 65536
namespace Verified
tx_segments dispatch code witness cuts states
/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode
end Verified
