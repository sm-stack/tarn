/- What the table of tx_dispatch says of a method that decodes nothing. The
   code of one is run in tests/raw. -/
import Test.Tx.Frontend

namespace Raw
open Tarn hiding dispatch
open Tarn.Tx

@[external "third((uint256,(address,bytes)[]) order,uint256)(uint256)"]
def third : View U256 := View.argument 0x24

@[external "none()(uint256)"]
def none_ : View U256 := View.argument 4

@[external "one(uint256)(uint256)"]
def one (x : U256) : View U256 := return x

/-- error: raw is for a method whose signature has arguments -/
#guard_msgs in tx_dispatch nones [raw none_]

/-- error: expected Tx, View or Query with 0 arguments -/
#guard_msgs in tx_dispatch ones [one, raw one]

-- Without the word the table would have to decode what the signature has.
/-- error: expected Tx, View or Query with 2 arguments -/
#guard_msgs in tx_dispatch thirds [third]

/-- A method can have the name `raw`. -/
@[external "raw(uint256)(uint256)"]
def raw (x : U256) : View U256 := return x

tx_dispatch dispatch [raw, raw third, one]

/-- The selector is that of the whole signature, and the handler is the one
    that is written. -/
example : dispatch.methods[1] =
    External.method 0xff51f525 false [] fun _ => third.toTx >>= fun x => pure [x.val] := rfl

example : dispatch.methods.map (·.params.length) = [1,0,1] := rfl

end Raw
