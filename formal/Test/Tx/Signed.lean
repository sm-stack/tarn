/- What the frontend says of signed words, of numbers narrower than a word in
   the structs of the ABI, of `Error(string)` and of what a loop carries. The
   code of the sources that it takes is run in tests/signed and tests/ticks. -/
import Test.Tx.Frontend

namespace Signed
open Tarn hiding dispatch
open Tarn.Tx

/-! ### What Solidity knows by another name -/

example : (.ofInt (-887272) : I24).val = W - 887272 := rfl
example : (.ofInt (-(2^255)) : I256).val = 2^255 := rfl

/--
error: could not synthesize default value for parameter '_fits' using tactics
---
error: Tactic `decide` proved that the proposition
  -↑(2 ^ (24 - 1)) ≤ -8388609 ∧ -8388609 < ↑(2 ^ (24 - 1))
is false
-/
#guard_msgs in def tooLow : I24 := .ofInt (-8388609)

/--
error: failed to synthesize instance of type class
  Neg I24

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in def minus (x : I24) : I24 := -x

/--
error: failed to synthesize instance of type class
  HAdd I24 I256 ?m.3

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in def mixed (x : I24) (y : I256) : Tx I256 := do x + y

/--
error: Type mismatch
  y
has type
  U256
but is expected to have type
  I256
-/
#guard_msgs in def signs (x : I256) (y : U256) : Tx Bool := return x < y

@[external "odd(int256)"]
def odd (x : I256) : Tx Unit := do
  let _ ← x.toInt 20
/-- error: a cast is to a width of 8, 16, .. or 256 bits, not 20 -/
#guard_msgs in tx_dispatch odds [odd]

/-! ### Numbers narrower than a word -/

abi_struct! Signature { v : U8, r : Bytes32, s : Bytes32 }

/-- error: a member of abi_struct! is Address, Bool, Bytes32, U8 through U256 or I8 through I256, not U12. A tuple with a dynamic member is not supported -/
#guard_msgs in abi_struct! Odd { v : U12 }

/-- error: Signed.Signature has a U8 to a U248, which an error cannot test. Give the error its members as U256 -/
#guard_msgs in error! Invalid (signature : Signature)

/-- error: expected Address, Bool, U256, Bytes32 or I8 through I256 -/
#guard_msgs in error! Low (fee : U24)

@[external "sign((uint16,bytes32,bytes32))"]
def sign (signature : Signature) : Tx Unit := Core.req (signature.v ≠ 0) []
/-- error: the signature has (uint16,bytes32,bytes32) where Signature is (uint8,bytes32,bytes32) -/
#guard_msgs in tx_dispatch signs_ [sign]

/-! ### The text of a revert -/

@[external "say(uint256)"]
def say (x : U256) : Tx Unit := throw (stringPayload (toString x.val))
/-- error: the text of Error(string) is a literal, not toString inputs.fst.val -/
#guard_msgs in tx_dispatch says [say]

/-! ### Results -/

@[external "wide()(int256)"]
def wide : Tx I24 := return 1
/-- error: a method that returns I24 has the results (int24), not (int256) -/
#guard_msgs in tx_dispatch wides [wide]

@[external "silent()(uint256)"]
def silent : Tx Unit := return
/-- error: a method that returns Unit has the results (), not (uint256) -/
#guard_msgs in tx_dispatch silents [silent]

@[external "pair()(uint256,uint256)"]
def pair : Tx (U256 × U256) := return (1,2)
/-- error: a method returns Unit, one word of the ABI or a List Nat with a word for each result, not U256 × U256 -/
#guard_msgs in tx_dispatch pairs [pair]

/-! ### Loops -/

@[external "last(uint256[])(uint256)"]
def last (xs : CallArray U256) : Tx U256 := do
  let mut seen : List Nat := []
  for i in [0:xs.len] do
    seen := [(← xs.item i).val]
  return Word256.ofNat (seen.headD 0)
/-- error: a loop carries U256, Address, Bool, Bytes32 and signed values, not List Nat -/
#guard_msgs in tx_dispatch lasts [last]

end Signed
