import Tarn
/- What the table of contract says of a method that decodes nothing. The
   code of one is run in tests/raw. -/
import Test.Tx.Frontend

namespace Raw
open Tarn hiding dispatch
open Tarn.Tx

def third : View U256 := View.argument 0x24

def none_ : View U256 := View.argument 4

def one (x : U256) : View U256 := return x

/-- error: raw is for a method whose signature has arguments -/
#guard_msgs in contract nones [raw none_ "none()(uint256)"]

/-- error: expected Pure, View or Tx with 0 arguments -/
#guard_msgs in contract ones [one "one(uint256)(uint256)", raw one "one(uint256)(uint256)"]

-- Without the word the table would have to decode what the signature has.
/-- error: expected Pure, View or Tx with 2 arguments -/
#guard_msgs in contract thirds [third "third((uint256,(address,bytes)[]) order,uint256)(uint256)"]

/-- A method can have the name `raw`. -/
def raw (x : U256) : View U256 := return x

contract dispatch [raw "raw(uint256)(uint256)", raw third "third((uint256,(address,bytes)[]) order,uint256)(uint256)", one "one(uint256)(uint256)"]

/-- The selector is that of the whole signature, and the handler is the one
    that is written. -/
example : dispatch.methods[1] =
    External.method 0xff51f525 false [] fun _ => third.toTx >>= fun x => pure [x.val] := rfl

example : dispatch.methods.map (·.params.length) = [1,0,1] := rfl

/-- error: conflicting ABI signature for Raw.third: already registered as third((uint256,(address,bytes)[]) order,uint256)(uint256), requested third(bytes)(uint256) -/
#guard_msgs in
contract conflict [raw third "third(bytes)(uint256)"]

end Raw
