/- Words that both sides of an `if` compute, one of the sides after a call.
   The optimizer takes a word that both read before the fork. The checker
   takes it there only if the witness has it before the answer of the call,
   and `src/graph.rs` has to see to that. Each method is a source for which it
   did not. `sum`, the one loop, has schedules that the others must not pay for. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Arms

error! Refused

storage! Till { owed0 : U128, owed1 : U128, token0 : Address, token1 : Address, open_ : Bool, packed : U256, high : U256 }

/-- A transfer of a token that may answer with no data. -/
def pay (token to : Address) (value : U256) : Tx Unit := do
  let r ← Tx.call token.val 0 (← gas) (callData 0xa9059cbb [to.val,value.val])
  Core.req r.1 Refused
  let size ← replySize r.2
  if size ≠ 0 then
    Core.req (decide (32 ≤ size)) []
    let w ← replyWord r.2 0
    Core.req (decide (w.val ≤ 1)) []
    Core.req (decide (w.val = 1)) Refused

def least (asked owed : U256) : U256 := if owed < asked then owed else asked

/-- Two payments, each on one side of its own `if`. -/
@[external "payBoth(address,uint256,uint256)"]
def payBoth (to : Address) (x y : U256) : Tx Unit := do
  let a := least x (← Till.owed0.get)
  let b := least y (← Till.owed1.get)
  if a ≠ 0 then pay (← Till.token0.get) to a
  if b ≠ 0 then pay (← Till.token1.get) to b
  Till.open_.set true

/-- The high half of a word, which one side takes after a call. -/
@[external "payHigh(address,uint256)"]
def payHigh (to : Address) (x : U256) : Tx Unit := do
  let w ← Till.packed.get
  if x ≠ 0 then
    pay (← Till.token0.get) to x
    Till.high.set (U256.field 128 0xffffffffffffffffffffffffffffffff w)
  else Till.high.set (U256.field 128 0xffffffffffffffffffffffffffffffff w)

/-- The squares below `n`. -/
@[external "sum(uint256)(uint256)"]
def sum (n : U256) : Tx U256 := do
  let mut s : U256 := 0
  let mut i : U256 := 0
  for _ in [0:n.val] do
    let square ← i * i
    s ← s + square
    i ← i + (1 : U256)
  return s

tx_dispatch dispatch [payBoth, payHigh, sum]

end Arms
