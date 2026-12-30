import Tarn.Prelude
open Tarn.Surface

/- Loops whose number of turns is known at the call, four turns at a time. -/
set_option tarn.unroll 4

/-- `x ^ n mod m`, one factor to a turn: a turn that reads no index. -/
@[external "power(uint256,uint256,uint256)(uint256)"]
def power (x n m : U256) : Pure U256 := tarn_do
  unchecked do
    let mut acc : U256 := 1
    for _ in [0:n.val] do
      acc := acc * x % m
    return acc

/-- The sum of `xs`, each no more than `cap`: the index and a choice. -/
@[external "capped(uint256[],uint256)(uint256)"]
def capped [CallCtx] (xs : CallArray U256) (cap : U256) : Pure U256 := tarn_do
  unchecked do
    let mut total : U256 := 0
    for i in [0:xs.len] do
      let x := xs.getUnchecked i
      if x < cap then
        total := total + x
      else
        total := total + cap
    return total
