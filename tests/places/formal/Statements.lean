/- Review Main, the definitions of Tarn.Tx it uses and the propositions
   below. -/
import Main
import Witness
import Tarn.Tx.Segments

open Tarn Tarn.Tx

/-- Each argument with a list in it has the type of its struct in the table, and
    a struct of words has a parameter for each. -/
example : Orders.dispatch.methods.map (·.params) = [
    [.tail (some (.tuple OrderComponents.abi)) false],
    [.tail (some (.tuple Order.abi)) false],
    [.tail (some (.tuple OrderComponents.abi)) false],
    [.uint256,.uint256,.tuple Order.abi 1 true,.uint256],
    [.tuple OrderComponents.abi 1 true,.uint256],
    [.address,.bytes32],
    [.bytes32]] := rfl

namespace Verified

tx_segments Orders.dispatch code witness cuts states

tx_encoded_call Orders.dispatch code

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall
end Verified
