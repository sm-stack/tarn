-- SPDX-License-Identifier: GPL-2.0-or-later
/- The math of a Uniswap v3 pool, a port of the libraries of v3-core
   (https://github.com/Uniswap/v3-core, Uniswap Labs, GPL-2.0-or-later), with
   each function as a method so that it can be compared with the original by
   itself. The pool will call the functions of V3/ and not this contract.

   README.md says what is compared, and with what. -/
import V3.BitMath
import V3.LiquidityMath
import V3.TickMath
import V3.SwapMath
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Math

@[external "mulDiv(uint256,uint256,uint256)(uint256)"]
def mulDiv (a b d : U256) : Tx U256 := FullMath.mulDiv a b d

@[external "mulDivRoundingUp(uint256,uint256,uint256)(uint256)"]
def mulDivRoundingUp (a b d : U256) : Tx U256 := FullMath.mulDivRoundingUp a b d

@[external "divRoundingUp(uint256,uint256)(uint256)"]
def divRoundingUp (x y : U256) : Tx U256 := pure (V3.divRoundingUp x y)

@[external "mostSignificantBit(uint256)(uint8)"]
def mostSignificantBit (x : U256) : Tx U256 := V3.mostSignificantBit x

@[external "leastSignificantBit(uint256)(uint8)"]
def leastSignificantBit (x : U256) : Tx U256 := V3.leastSignificantBit x

@[external "getSqrtRatioAtTick(int24)(uint160)"]
def getSqrtRatioAtTick (tick : I24) : Tx U256 := V3.getSqrtRatioAtTick tick

@[external "getTickAtSqrtRatio(uint160)(int24)"]
def getTickAtSqrtRatio (price : U256) : Tx I24 := V3.getTickAtSqrtRatio price

@[external "getNextSqrtPriceFromInput(uint160,uint128,uint256,bool)(uint160)"]
def getNextSqrtPriceFromInput (price liquidity amount : U256) (zeroForOne : Bool) : Tx U256 :=
  V3.getNextSqrtPriceFromInput price liquidity amount zeroForOne

@[external "getNextSqrtPriceFromOutput(uint160,uint128,uint256,bool)(uint160)"]
def getNextSqrtPriceFromOutput (price liquidity amount : U256) (zeroForOne : Bool) : Tx U256 :=
  V3.getNextSqrtPriceFromOutput price liquidity amount zeroForOne

@[external "getAmount0Delta(uint160,uint160,uint128,bool)(uint256)"]
def getAmount0Delta (a b liquidity : U256) (roundUp : Bool) : Tx U256 := V3.getAmount0Delta a b liquidity roundUp

@[external "getAmount1Delta(uint160,uint160,uint128,bool)(uint256)"]
def getAmount1Delta (a b liquidity : U256) (roundUp : Bool) : Tx U256 := V3.getAmount1Delta a b liquidity roundUp

@[external "getAmount0Delta(uint160,uint160,int128)(int256)"]
def getAmount0Signed (a b : U256) (liquidity : I128) : Tx I256 := V3.getAmount0Signed a b liquidity

@[external "getAmount1Delta(uint160,uint160,int128)(int256)"]
def getAmount1Signed (a b : U256) (liquidity : I128) : Tx I256 := V3.getAmount1Signed a b liquidity

@[external "addDelta(uint128,int128)(uint128)"]
def addDelta (x : U256) (y : I128) : Tx U256 := V3.addDelta x y

@[external "computeSwapStep(uint160,uint160,uint128,int256,uint24)(uint160,uint256,uint256,uint256)"]
def computeSwapStep (current target liquidity : U256) (remaining : I256) (feePips : U256) : Tx (List Nat) := do
  let step ← V3.computeSwapStep current target liquidity remaining feePips
  return [step.price.val,step.amountIn.val,step.amountOut.val,step.fee.val]

end Math

open Math

set_option maxRecDepth 1000000 in
tx_dispatch dispatch [Math.mulDiv, Math.mulDivRoundingUp, Math.divRoundingUp, Math.mostSignificantBit,
  Math.leastSignificantBit, Math.getSqrtRatioAtTick, Math.getTickAtSqrtRatio, Math.getNextSqrtPriceFromInput,
  Math.getNextSqrtPriceFromOutput, Math.getAmount0Delta, Math.getAmount1Delta, Math.getAmount0Signed,
  Math.getAmount1Signed, Math.addDelta, Math.computeSwapStep]
