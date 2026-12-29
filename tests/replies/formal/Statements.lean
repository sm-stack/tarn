/- Review Main, the definitions of Tarn.Tx it uses and the propositions
   below. -/
import Main
import Witness
import Tarn.Tx.Segments

open Tarn Tarn.Tx

namespace Verified

tx_segments Replies.dispatch code witness cuts states

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode
end Verified
