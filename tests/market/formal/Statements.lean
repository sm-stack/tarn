import Main
import Witness
import Tarn.Tx.Segments

open Tarn.Tx

namespace Verified

/-- The lock has the slots and the members of both structs too. -/
theorem layoutLocked : Morpho.layout = include_str "../storage.lock.json" := rfl

tx_segments dispatch code witness cuts states

tx_encoded_call dispatch code

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall

-- What Solidity sends for a struct is a call that `encodedCall` is about.
open SolidityABI in
example (params : List AbiValue) (assets who data : AbiValue) (five : params.length = 5) :
    let supply := dispatch.methods[1]'(by decide)
    encodeCall 0x36994049 [.tuple [.address,.address,.address,.address,.uint256],.uint256,.address,.bytes]
        [.seq params,assets,who,data] =
      encodeCall supply.selector (supply.params.map (·.toAbiType)) (params ++ [assets,who,data]) :=
  encodeCall_supply params assets who data five

/-- info: 'Verified.encodeCall_supply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodeCall_supply
end Verified
