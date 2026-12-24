-- SPDX-License-Identifier: GPL-2.0-or-later
/- SqrtPriceMath.sol of Uniswap v3-core: what a move of the price takes of
   each token, and where the price goes for an amount of one. A price is the
   root of it, a Q64.96 below 2^160, and a liquidity is below 2^128. The
   functions take that for granted, as the types say it in the original, and
   say where a result has 160 bits for that reason. -/
import V3.UnsafeMath
import Tarn.Tx.Signed

namespace V3
open Tarn Tarn.Tx FullMath

/-- `a * b / 2^96`, for a product below 2^352. The words of the product are
    shifted, and nothing is divided. -/
def mulQ96 (a b : Nat) : Nat := wor (wshl 160 (high a b)) (wshr 96 (wmul a b))

/-- One if that leaves a remainder and `up`. -/
def rest96 (a b : Nat) (up : Bool) : Nat := wmul (boolWord up) (wlt 0 (wand (wmul a b) (2^96-1)))

/-- The price after `amount` of token0 goes in (`add`) or out, rounded up:
    `liquidity * price / (liquidity ± amount * price)`, or where that
    overflows on the way in `liquidity / (liquidity / price + amount)`. -/
def nextFromAmount0 (price liquidity amount : U256) (add : Bool) : Tx U256 := do
  if amount.val = 0 then return ← once price.val price.bound
  let l ← once (wshl 96 liquidity.val) (wshl_lt _ _)
  let product ← once (wmul amount.val price.val)
  let d := if add then word (wadd l.val product.val) else word (wsub l.val product.val)
  let d ← once d.val d.bound
  -- That `d` did not wrap: `l ≤ l + product`, or `product ≤ l`.
  let low := if add then l else product
  let top := if add then d else l
  if wdiv product.val amount.val = price.val ∧ low ≤ top ∧ d.val ≠ 0 then
    -- On the way in at most `price`, so the cast refuses nothing there.
    (← mulDivRoundingUp l price d).toU160
  else
    Core.req (boolWord add = 1) []
    -- `amount` is 2^95 at least here, so this has 160 bits too.
    return divRoundingUp l (← (word (wdiv l.val price.val) (wdiv_lt l.bound _)) + amount)

/-- The price after `amount` of token1 goes in (`add`) or out, rounded down:
    `price ± amount / liquidity`. -/
def nextFromAmount1 (price liquidity amount : U256) (add : Bool) : Tx U256 := do
  let q ← if amount.val ≤ 2^160-1 then
      let whole := wshl 96 amount.val
      let more := wmul (boolWord (!add)) (wlt 0 (wmod whole liquidity.val))
      pure (word (wadd (wdiv whole liquidity.val) more))
    else mulDivRound amount (word (2^96) (by decide)) liquidity (!add)
  let q ← once q.val q.bound
  if add then (← price + q).toU160
  else
    Core.req (q.val < price.val) []
    return word (wsub price.val q.val)

/-- The price after `amount` goes in (`add`) or out, of token0 if `zero` and
    of token1 if not. -/
def nextFrom (price liquidity amount : U256) (zero add : Bool) : Tx U256 := do
  Core.req (price.val ≠ 0) []
  Core.req (liquidity.val ≠ 0) []
  if zero then nextFromAmount0 price liquidity amount add
  else nextFromAmount1 price liquidity amount add

/-- The price after `amountIn` of token0 (`zeroForOne`) or of token1 goes in.
    It does not pass the exact price. -/
def getNextSqrtPriceFromInput (price liquidity amountIn : U256) (zeroForOne : Bool) : Tx U256 :=
  nextFrom price liquidity amountIn zeroForOne true

/-- The price after `amountOut` of token1 (`zeroForOne`) or of token0 goes
    out. It is the exact price or beyond it. -/
def getNextSqrtPriceFromOutput (price liquidity amountOut : U256) (zeroForOne : Bool) : Tx U256 :=
  nextFrom price liquidity amountOut (!zeroForOne) false

/-- The token0 between two prices: `liquidity * (b - a) / (a * b)`. -/
def getAmount0Delta (a b liquidity : U256) (roundUp : Bool) : Tx U256 := do
  let low := if b < a then b else a
  let low ← once low.val low.bound
  let top := if b < a then a else b
  let top ← once top.val top.bound
  Core.req (low.val ≠ 0) []
  let l ← once (wshl 96 liquidity.val) (wshl_lt _ _)
  let width ← once (wsub top.val low.val)
  let q ← mulDivRound l width top roundUp
  return word (wadd (wdiv q.val low.val) (wmul (boolWord roundUp) (wlt 0 (wmod q.val low.val))))

/-- The token1 between two prices: `liquidity * (b - a)`. -/
def getAmount1Delta (a b liquidity : U256) (roundUp : Bool) : Tx U256 := do
  let width := if b < a then word (wsub a.val b.val) else word (wsub b.val a.val)
  let width ← once width.val width.bound
  -- Below 2^288, so the quotient has 192 bits.
  return word (wadd (mulQ96 liquidity.val width.val) (rest96 liquidity.val width.val roundUp))

/-- A change of liquidity without its sign. -/
def sizeOf (liquidity : I128) : U256 :=
  if liquidity < 0 then word (wsub 0 liquidity.val) else ⟨liquidity.val,liquidity.bound⟩

/-- The token0 that a change of liquidity takes, rounded up, or gives, which
    is negative and rounded towards 0. -/
def getAmount0Signed (a b : U256) (liquidity : I128) : Tx I256 := do
  let x ← (← getAmount0Delta a b (sizeOf liquidity) (0 ≤ liquidity)).toI256
  return if liquidity < 0 then IntN.ofWord (wsub 0 x.val) else x

/-- The token1 of the same. It has 193 bits at most, so it fits. -/
def getAmount1Signed (a b : U256) (liquidity : I128) : Tx I256 := do
  let x ← getAmount1Delta a b (sizeOf liquidity) (0 ≤ liquidity)
  return if liquidity < 0 then IntN.ofWord (wsub 0 x.val) else IntN.ofWord x.val

-- The reader opens these where they are called.
tx_inline mulQ96
tx_inline rest96
tx_inline nextFromAmount0
tx_inline nextFromAmount1
tx_inline nextFrom
tx_inline getNextSqrtPriceFromInput
tx_inline getNextSqrtPriceFromOutput
tx_inline getAmount0Delta
tx_inline getAmount1Delta
tx_inline sizeOf
tx_inline getAmount0Signed
tx_inline getAmount1Signed

end V3
