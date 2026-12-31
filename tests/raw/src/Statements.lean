/- Review Main, the definitions of Tarn.Tx it uses and the propositions
   below. -/
import Main
import Witness
import Tarn.Tx.Segments

open Tarn Tarn.Tx

/-- What `raw` leaves: a method with no parameters, whose handler is the one
    that is written. `version` looks the same, and its signature has none. -/
example : Orders.dispatch.methods = [
    External.method 0x1b1207b5 true [] fun _ => Orders.fill,
    External.method 0xa340cf79 false [.addr] fun xs => (Orders.paid xs.1).toTx >>= fun x => pure [x.val],
    External.method 0x7378db85 false [] fun _ => Orders.amountOf.toTx >>= fun x => pure [x.val],
    External.method 0x3fca4118 false [.addr] fun xs => (Orders.filled xs.1).toTx >>= fun x => pure [x.val],
    External.method 0x54fd4d50 false [] fun _ => Orders.version.toTx >>= fun x => pure [x.val]] := rfl

namespace Verified

tx_segments Orders.dispatch code witness cuts states

tx_encoded_call Orders.dispatch code

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall
end Verified
