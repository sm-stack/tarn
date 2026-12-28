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

/-- error: a member of abi_struct! is Address, Bool, Bytes32, U8 through U256, I8 through I256, CallBytes, an abi_struct! or a CallArray of Address, U256, Bytes32 or an abi_struct!, not U12 -/
#guard_msgs (whitespace := lax) in abi_struct! Odd { v : U12 }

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

/-- A U256 for a type of the ABI that is narrower: the word if it fits, and a
    revert with no data if not. -/
def answer (bits : Nat) (x : U256) : Tx (List Nat) := if x.val < 2^bits then pure [x.val] else throw []

@[external "low(uint256)(uint128)"]
def low (x : U256) : Tx U256 := x + (1 : U256)
@[external "tier()(uint8)"]
def tier : View U256 := return 7
@[external "full()(uint256)"]
def full : View U256 := return 7
tx_dispatch narrows [low, tier, full]

theorem answer_eq (bits most : Nat) (h : most + 1 = 2^bits) : answer bits = fun x =>
    Core.req (decide (x.val ≤ most)) [] >>= fun _ => pure [x.val] := by
  funext x
  unfold answer Core.req
  by_cases lt : x.val < 2^bits
  · simp only [lt, show x.val ≤ most by omega]; rfl
  · simp only [lt, show ¬x.val ≤ most by omega]; rfl

/-- What the signatures say, without the macro. -/
theorem narrows_methods : narrows.methods = [
    External.method 0x10c888cd false [.word] fun xs => low xs.1 >>= answer 128,
    External.method 0x16f4d022 false [] fun _ => tier.toTx >>= answer 8,
    External.method 0xb86f58fe false [] fun _ => full.toTx >>= fun x => pure [x.val]] := by
  rw [answer_eq 128 (2^128-1) (by decide), answer_eq 8 (2^8-1) (by decide)]
  rfl

@[external "minus()(int128)"]
def minus_ : View U256 := return 7
/-- error: a method that returns U256 has the results (uint256), not (int128) -/
#guard_msgs in tx_dispatch minuses [minus_]

@[external "who()(uint160)"]
def who : View Address := return Address.ofWord 7
/-- error: a method that returns Address has the results (address), not (uint160) -/
#guard_msgs in tx_dispatch whos [who]

@[external "two()(uint128,uint128)"]
def two : View U256 := return 7
/-- error: a method that returns U256 has the results (uint256), not (uint128,uint128) -/
#guard_msgs in tx_dispatch twos [two]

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
/-- error: each turn of a loop that writes a list adds one word to its end: `out := out ++ [x]` -/
#guard_msgs in tx_dispatch lasts [last]

end Signed
