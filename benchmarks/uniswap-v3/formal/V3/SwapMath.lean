-- SPDX-License-Identifier: GPL-2.0-or-later
/- SwapMath.sol of Uniswap v3-core: one step of a swap, to the next price that
   has a tick or to where the amount ends. -/
import V3.SqrtPriceMath

namespace V3
open Tarn Tarn.Tx FullMath

/-- What a step does: the price after it, what goes in and out, and the fee,
    which is taken from what goes in and is not part of `amountIn`. -/
structure Step where
  price : U256
  amountIn : U256
  amountOut : U256
  fee : U256

/-- What goes in (`into`, rounded up) or out (rounded down) between two
    prices, of token0 if `zero` and of token1 if not. -/
def moved (a b liquidity : U256) (zero into : Bool) : Tx U256 := do
  let x ← if zero then getAmount0Delta a b liquidity into else getAmount1Delta a b liquidity into
  once x.val x.bound

/-- A step from `current` towards `target` with `remaining` to go, which is
    exact input if it is not negative and exact output if it is. The fee is in
    millionths, below 2^24. The two kinds share what they have in
    common. -/
def computeSwapStep (current target liquidity : U256) (remaining : I256) (feePips : U256) : Tx Step := do
  let zeroForOne : Bool := target ≤ current
  let exactIn : Bool := 0 ≤ remaining
  -- Whether the side that moves the price, in or out, is token0.
  let zero : Bool := zeroForOne && exactIn || !zeroForOne && !exactIn
  -- A `uint24` that wraps, for a fee over a million. The factory allows none.
  let part ← once (wand (wsub 1000000 feePips.val) (2^24-1)) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
  let size : U256 := if exactIn then ⟨remaining.val,remaining.bound⟩ else word (wsub 0 remaining.val)
  let size ← once size.val size.bound
  -- What moves the price: an input without its fee, or the output.
  let left ← if exactIn then mulDiv size part (word 1000000 (by decide)) else pure size
  let left ← once left.val left.bound
  let whole ← moved target current liquidity zero exactIn
  let next ← if whole ≤ left then once target.val target.bound
    else nextFrom current liquidity left zero exactIn
  let next ← once next.val next.bound
  -- At the target one of the two amounts is known.
  let used ← if exactIn && decide (next = target) then once whole.val whole.bound
    else moved next current liquidity zeroForOne true
  let out ← if !exactIn && decide (next = target) then once whole.val whole.bound
    else moved next current liquidity (!zeroForOne) false
  let most := if exactIn then out else size
  let out := if most < out then most else out
  -- Short of the target, all that is left of an input is the fee.
  if exactIn && decide (next ≠ target) then return ⟨next,used,out,word (wsub size.val used.val)⟩
  else return ⟨next,used,out,← mulDivRoundingUp used feePips part⟩

-- The reader opens these where they are called.
tx_inline moved
tx_inline computeSwapStep

end V3
