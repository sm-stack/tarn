-- SPDX-License-Identifier: GPL-2.0-or-later
/- The pool of Uniswap v3, a port of UniswapV3Pool.sol and its libraries Tick,
   TickBitmap, Position and Oracle in v3-core
   (https://github.com/Uniswap/v3-core, Uniswap Labs, GPL-2.0-or-later), from
   the `0.8` branch. The math is that of V3/ and FullMath.

   Every method has the checks of the original in their order, its arithmetic,
   its calls, its events and its errors.

   ../README.md says what is compared with the original, and how. -/
import V3.LiquidityMath
import V3.TickMath
import V3.SwapMath
import V3.BitMath
import Tarn

open Tarn hiding dispatch
open Tarn.Tx FullMath

/-! ### Types -/

struct! TickInfo {
  liquidityGross : U128,
  liquidityNet : I128,
  feeGrowthOutside0X128 : U256,
  feeGrowthOutside1X128 : U256,
  tickCumulativeOutside : I56,
  secondsPerLiquidityOutsideX128 : U160,
  secondsOutside : U32,
  initialized : Bool
}

struct! PositionInfo {
  liquidity : U128,
  feeGrowthInside0LastX128 : U256,
  feeGrowthInside1LastX128 : U256,
  tokensOwed0 : U128,
  tokensOwed1 : U128
}

struct! Observation {
  blockTimestamp : U32,
  tickCumulative : I56,
  secondsPerLiquidityCumulativeX128 : U160,
  initialized : Bool
}

-- The first seven are `slot0` of the original.
storage! Pool {
  sqrtPriceX96 : U160,
  tick : I24,
  observationIndex : U16,
  observationCardinality : U16,
  observationCardinalityNext : U16,
  feeProtocol : U8,
  unlocked : Bool,
  feeGrowthGlobal0X128 : U256,
  feeGrowthGlobal1X128 : U256,
  protocolFees0 : U128,
  protocolFees1 : U128,
  liquidity : U128,
  ticks : Mapping I24 TickInfo,
  tickBitmap : Mapping I16 U256,
  positions : Mapping Bytes32 PositionInfo,
  observations : Vector Observation 65535
}

-- `original` is the pool's own address, for `noDelegateCall`.
immutables! Config {
  factory : Address,
  token0 : Address,
  token1 : Address,
  fee : U256,
  tickSpacing : U256,
  maxLiquidityPerTick : U256,
  original : Address
}

interface! IERC20 {
  "balanceOf(address)(uint256)" view (who : Address) : U256
}

interface! IFactory {
  "owner()(address)" view : Address
}

interface! ICallbacks {
  "uniswapV3MintCallback(uint256,uint256,bytes)()" (amount0Owed : U256) (amount1Owed : U256) (data : CallBytes) : Unit
  "uniswapV3FlashCallback(uint256,uint256,bytes)()" (fee0 : U256) (fee1 : U256) (data : CallBytes) : Unit
  "uniswapV3SwapCallback(int256,int256,bytes)()" (amount0Delta : I256) (amount1Delta : I256) (data : CallBytes) : Unit
}

event! Initialize (sqrtPriceX96 : U160) (tick : I24)
event! Mint (sender : Address) (indexed owner : Address) (indexed tickLower : I24) (indexed tickUpper : I24)
  (amount : U128) (amount0 : U256) (amount1 : U256)
event! Collect (indexed owner : Address) (recipient : Address) (indexed tickLower : I24) (indexed tickUpper : I24)
  (amount0 : U128) (amount1 : U128)
event! Burn (indexed owner : Address) (indexed tickLower : I24) (indexed tickUpper : I24)
  (amount : U128) (amount0 : U256) (amount1 : U256)
event! Swap (indexed sender : Address) (indexed recipient : Address) (amount0 : I256) (amount1 : I256)
  (sqrtPriceX96 : U160) (liquidity : U128) (tick : I24)
event! Flash (indexed sender : Address) (indexed recipient : Address) (amount0 : U256) (amount1 : U256)
  (paid0 : U256) (paid1 : U256)
event! IncreaseObservationCardinalityNext (observationCardinalityNextOld : U16) (observationCardinalityNextNew : U16)
event! SetFeeProtocol (feeProtocol0Old : U8) (feeProtocol1Old : U8) (feeProtocol0New : U8) (feeProtocol1New : U8)
event! CollectProtocol (indexed sender : Address) (indexed recipient : Address) (amount0 : U128) (amount1 : U128)

error! LOK
error! TLU
error! TLM
error! TUM
error! AI
error! M0
error! M1
error! L
error! F0
error! F1
error! LO
error! NP
error! I
error! TF
error! AS
error! IIA
error! OLD

/-! ### Words that wrap -/

/-- `x - y` in an `unchecked` block. -/
def less (x y : U256) : U256 := word (wsub x.val y.val)

/-- `x + y` in an `unchecked` block. -/
def more (x y : U256) : U256 := word (wadd x.val y.val)

/-- `uint128(x)`. -/
def low128 (x : U256) : U256 := word (wand x.val (2^128-1)) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))

/-- `uint160(x)`. -/
def low160 (x : U256) : U256 := word (wand x.val (2^160-1)) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))

/-- `uint32(x)`. -/
def low32 (x : U256) : U256 := word (wand x.val (2^32-1)) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))

/-- `int56(x)`. -/
def low56 (x : Nat) : I56 := IntN.field 56 0 (word (wadd x 0))

/-- `int24(x)`. -/
def low24 (x : Nat) : I24 := IntN.field 24 0 (word (wadd x 0))

/-- `FixedPoint128.Q128`. -/
def Q128 : U256 := word (2^128) (by decide)

/-- `_blockTimestamp`. -/
def now : View U256 := do return low32 (word (wadd (← View.timestamp) 0))

/-! ### Guards -/

/-- The first half of `lock`. A pool that has no price yet is locked. -/
def lock : Tx Unit := do
  Core.req (← Pool.unlocked.get) LOK
  Pool.unlocked.set false

/-- The second half. -/
def unlock : Tx Unit := Pool.unlocked.set true

def noDelegateCall : Tx Unit := do
  Core.req (Address.ofWord (← address) = (← Config.original)) []

def onlyFactoryOwner : Tx Unit := do
  Core.req (Address.ofWord (← caller) = (← IFactory.owner (← Config.factory))) []

def spacing : View I24 := do return IntN.ofWord (← Config.tickSpacing).val

/-! ### Tokens -/

/-- `balance0` and `balance1`. -/
def held (token : Address) : Tx U256 := do
  IERC20.balanceOf.tryCall token (Address.ofWord (← address)) (fun amount => return amount) (fun _ => throw [])

/-- `TransferHelper.safeTransfer`. -/
def safeTransfer (token to : Address) (value : U256) : Tx Unit := do
  let r ← Tx.call token.val 0 (← gas) (callData 0xa9059cbb [to.val,value.val])
  Core.req r.1 TF
  let size ← replySize r.2
  if size ≠ 0 then
    Core.req (decide (32 ≤ size)) []
    let w ← replyWord r.2 0
    Core.req (decide (w.val ≤ 1)) []
    Core.req (decide (w.val = 1)) TF

/-! ### Oracle -/

/-- `Oracle.transform`: the two sums of an observation at a later time. -/
def grown (last : At Observation) (time : U256) (tick : I24) (liquidity : U256) : View (I56 × U256) := do
  let delta := low32 (less time (← Observation.blockTimestamp.getAt last))
  let ticks := low56 (wadd (← Observation.tickCumulative.getAt last).val (wmul tick.val delta.val))
  let each := word (wdiv (wshl 128 delta.val) (if liquidity = 0 then 1 else liquidity).val) (wdiv_lt (wshl_lt _ _) _)
  return (ticks,low160 (more (← Observation.secondsPerLiquidityCumulativeX128.getAt last) each))

/-- `Oracle.observeSingle` for this moment. -/
def observeNow (time : U256) (tick : I24) (index liquidity : U256) : Tx (I56 × U256) := do
  let last ← Pool.observations.at index
  if (← Observation.blockTimestamp.getAt last) ≠ time then grown last time tick liquidity
  else return (← Observation.tickCumulative.getAt last,← Observation.secondsPerLiquidityCumulativeX128.getAt last)

/-- What an observation says, read at once. -/
structure Reading where
  time : U256
  ticks : I56
  seconds : U256

def readObservation (o : At Observation) : View Reading := do
  return ⟨← Observation.blockTimestamp.getAt o,← Observation.tickCumulative.getAt o,
    ← Observation.secondsPerLiquidityCumulativeX128.getAt o⟩

/-- `Oracle.lte`: whether `a` is no later than `b`. Both are at most `time` or
    from before the 32 bits of the clock last wrapped. -/
def lte (time a b : U256) : Bool :=
  -- Compare both timestamps in the same era. Adding an epoch to both
  -- preserves the order when neither predates the last wrap.
  let wrapped (x : U256) := if time < x then x else more x (word (2^32) (by decide))
  wrapped a ≤ wrapped b

/-- `Oracle.binarySearch`: the last observation that is no later than `target`.
    A search among 65,535 at most halves them 16 times. -/
def searchObservation (time target index cardinality : U256) : Tx U256 := do
  let oldest ← (← index + (1 : U256)) % cardinality
  let mut l := oldest
  let mut r := less (more oldest cardinality) 1
  let mut found := index
  for _ in [0:16] do
    let i ← more l r / (2 : U256)
    found ← i % cardinality
    let o ← Pool.observations.at found
    if (← Observation.initialized.getAt o) then
      let early := lte time (← Observation.blockTimestamp.getAt o) target
      let next ← Pool.observations.blockTimestamp.get (← more i 1 % cardinality)
      if early then
        if lte time target next then break
        l := more i 1
      else r := less i 1
    else l := more i 1
  return found

/-- The sums at `target` between two observations, on the line through both. -/
def between (a b : Reading) (target : U256) : Tx (I56 × U256) := do
  let whole := low32 (less b.time a.time)
  let part := low32 (less target a.time)
  let slope ← low56 (wsub b.ticks.val a.ticks.val) / low56 whole.val
  let each ← word (wmul (low160 (less b.seconds a.seconds)).val part.val) / whole
  return (low56 (wadd a.ticks.val (wmul slope.val part.val)),low160 (more a.seconds each))

/-- `Oracle.observeSingle`: the two sums some seconds ago. -/
def observeSingle (time secondsAgo : U256) (tick : I24) (index liquidity cardinality : U256) : Tx (I56 × U256) := do
  if secondsAgo = 0 then return ← observeNow time tick index liquidity
  let target := low32 (less time secondsAgo)
  let newest ← Pool.observations.at index
  let newestTime ← Observation.blockTimestamp.getAt newest
  if lte time newestTime target then
    if newestTime = target then
      return (← Observation.tickCumulative.getAt newest,
        ← Observation.secondsPerLiquidityCumulativeX128.getAt newest)
    return ← grown newest target tick liquidity
  let next ← Pool.observations.at (← (← index + (1 : U256)) % cardinality)
  let oldest ← if (← Observation.initialized.getAt next) then pure next else Pool.observations.at 0
  Core.req (lte time (← Observation.blockTimestamp.getAt oldest) target) OLD
  let found ← searchObservation time target index cardinality
  let a ← readObservation (← Pool.observations.at found)
  let b ← readObservation (← Pool.observations.at (← more found 1 % cardinality))
  if target = a.time then return (a.ticks,a.seconds)
  if target = b.time then return (b.ticks,b.seconds)
  between a b target

/-- `Oracle.write`: a new observation, once in a block. The answer is the index
    and the cardinality after it. -/
def writeObservation (index time : U256) (tick : I24) (liquidity cardinality next : U256) : Tx (U256 × U256) := do
  let last ← Pool.observations.at index
  if (← Observation.blockTimestamp.getAt last) = time then return (index,cardinality)
  let size := if cardinality < next ∧ index = less cardinality 1 then next else cardinality
  let at_ ← (← index + (1 : U256)) % size
  let sums ← grown last time tick liquidity
  let o ← Pool.observations.at at_
  Observation.blockTimestamp.setAt o time
  Observation.tickCumulative.setAt o sums.1
  Observation.secondsPerLiquidityCumulativeX128.setAt o sums.2
  Observation.initialized.setAt o true
  return (at_,size)

/-- `Oracle.grow`. It writes to each new slot, so that no swap has to fill an
    empty one. -/
def growObservations (current next : U256) : Tx U256 := do
  Core.req (current ≠ 0) I
  if next ≤ current then return current
  for i in [0:(less next current).val] do
    Pool.observations.blockTimestamp.set (word (wadd current.val i)) 1
  return next

/-! ### Ticks -/

def checkTicks (tickLower tickUpper : I24) : Tx Unit := do
  Core.req (tickLower < tickUpper) TLU
  Core.req ((.ofInt (-887272) : I24) ≤ tickLower) TLM
  Core.req (tickUpper ≤ (887272 : I24)) TUM

/-- `Tick.update`. The answer is whether the tick went from used to unused or
    back. -/
def updateTick (t : At TickInfo) (tick current : I24) (delta : I128) (upper : Bool) (global0 global1 : U256)
    (sums : I56 × U256) (time : U256) : Tx Bool := do
  let before ← TickInfo.liquidityGross.getAt t
  let after ← V3.addDelta before delta
  Core.req (after ≤ (← Config.maxLiquidityPerTick)) LO
  if before = 0 then
    if tick ≤ current then
      TickInfo.feeGrowthOutside0X128.setAt t global0
      TickInfo.feeGrowthOutside1X128.setAt t global1
      TickInfo.secondsPerLiquidityOutsideX128.setAt t sums.2
      TickInfo.tickCumulativeOutside.setAt t sums.1
      TickInfo.secondsOutside.setAt t time
    TickInfo.initialized.setAt t true
  TickInfo.liquidityGross.setAt t after
  let net ← TickInfo.liquidityNet.getAt t
  TickInfo.liquidityNet.setAt t (← if upper then net - delta else net + delta)
  return decide (boolWord (after = 0) ≠ boolWord (before = 0))

/-- `TickBitmap.flipTick`. -/
def flipTick (tick : I24) : Tx Unit := do
  let step ← spacing
  Core.req ((← tick % step) = 0) []
  let compressed ← tick / step
  let flags := Pool.tickBitmap.field (← Pool.tickBitmap (sarW 8 compressed.val))
  let before ← flags.get
  flags.set (word (wxor before.val (wshl (wand compressed.val 255) 1)) (Nat.xor_lt_two_pow before.bound (wshl_lt _ _)))

/-- `Tick.clear`. -/
def clearTick (t : At TickInfo) : Tx Unit := do
  sstore (TickInfo.liquidityGross t.base) 0
  sstore (TickInfo.feeGrowthOutside0X128 t.base) 0
  sstore (TickInfo.feeGrowthOutside1X128 t.base) 0
  sstore (TickInfo.tickCumulativeOutside t.base) 0

/-- `TickBitmap.nextInitializedTickWithinOneWord`: the next tick in use at or
    below `tick`, or above it, or the last one of the word of flags, and whether
    it is in use. -/
def nextInitializedTick (tick step : I24) (down : Bool) : Tx (I24 × Bool) := do
  let whole ← tick / step
  let compressed := if tick < 0 ∧ (← tick % step) ≠ 0 then low24 (wsub whole.val 1) else whole
  if down then
    let bit := word (wand compressed.val 255) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
    let flags ← Pool.tickBitmap.get (IntN.ofWord (sarW 8 compressed.val))
    let masked := word (wand flags.val (wadd (wsub (wshl bit.val 1) 1) (wshl bit.val 1)))
      (Nat.lt_of_le_of_lt Nat.and_le_left flags.bound)
    let back ← if masked = 0 then pure bit else pure (less bit (← V3.mostSignificantBit masked))
    return (low24 (wmul (wsub compressed.val back.val) step.val),masked ≠ 0)
  else
    let first := low24 (wadd compressed.val 1)
    let bit := word (wand first.val 255) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
    let flags ← Pool.tickBitmap.get (IntN.ofWord (sarW 8 first.val))
    let masked := word (wand flags.val (wnot (wsub (wshl bit.val 1) 1)))
      (Nat.lt_of_le_of_lt Nat.and_le_left flags.bound)
    let ahead ← if masked = 0 then pure (less 255 bit) else pure (less (← V3.leastSignificantBit masked) bit)
    return (low24 (wmul (wadd first.val ahead.val) step.val),masked ≠ 0)

/-- `Tick.cross`: what is outside of the tick is now on its other side. The
    answer is the liquidity that a move up adds. -/
def crossTick (tick : I24) (global0 global1 : U256) (sums : I56 × U256) (time : U256) : Tx I128 := do
  let t ← Pool.ticks.at tick
  TickInfo.feeGrowthOutside0X128.setAt t (less global0 (← TickInfo.feeGrowthOutside0X128.getAt t))
  TickInfo.feeGrowthOutside1X128.setAt t (less global1 (← TickInfo.feeGrowthOutside1X128.getAt t))
  TickInfo.secondsPerLiquidityOutsideX128.setAt t
    (low160 (less sums.2 (← TickInfo.secondsPerLiquidityOutsideX128.getAt t)))
  TickInfo.tickCumulativeOutside.setAt t (low56 (wsub sums.1.val (← TickInfo.tickCumulativeOutside.getAt t).val))
  TickInfo.secondsOutside.setAt t (low32 (less time (← TickInfo.secondsOutside.getAt t)))
  TickInfo.liquidityNet.getAt t

/-- `Tick.getFeeGrowthInside`, for one of the tokens. -/
def feeGrowthInside (tickLower tickUpper current : I24) (global lower upper : U256) : U256 :=
  let below := if tickLower ≤ current then lower else less global lower
  let above := if current < tickUpper then upper else less global upper
  less (less global below) above

/-! ### Positions -/

/-- `Position.get`. -/
def positionOf (owner : Address) (tickLower tickUpper : I24) : Tx (At PositionInfo) := do
  let key ← Core.hashPacked [(owner.val,12,20), (tickLower.val,29,3), (tickUpper.val,29,3)]
  Pool.positions.at (Word256.ofNat key)

/-- `Position.update`. -/
def updatePosition (p : At PositionInfo) (delta : I128) (inside0 inside1 : U256) : Tx Unit := do
  let liquidity ← PositionInfo.liquidity.getAt p
  if delta = 0 then Core.req (liquidity ≠ 0) NP
  else PositionInfo.liquidity.setAt p (← V3.addDelta liquidity delta)
  let owed0 := low128 (← mulDiv (less inside0 (← PositionInfo.feeGrowthInside0LastX128.getAt p)) liquidity Q128)
  let owed1 := low128 (← mulDiv (less inside1 (← PositionInfo.feeGrowthInside1LastX128.getAt p)) liquidity Q128)
  PositionInfo.feeGrowthInside0LastX128.setAt p inside0
  PositionInfo.feeGrowthInside1LastX128.setAt p inside1
  if owed0 ≠ 0 ∨ owed1 ≠ 0 then
    PositionInfo.tokensOwed0.setAt p (low128 (more (← PositionInfo.tokensOwed0.getAt p) owed0))
    PositionInfo.tokensOwed1.setAt p (low128 (more (← PositionInfo.tokensOwed1.getAt p) owed1))

/-- `_updatePosition`. -/
def changePosition (p : At PositionInfo) (tickLower tickUpper : I24) (delta : I128) (tick : I24) : Tx Unit := do
  let global0 ← Pool.feeGrowthGlobal0X128.get
  let global1 ← Pool.feeGrowthGlobal1X128.get
  let lower ← Pool.ticks.at tickLower
  let upper ← Pool.ticks.at tickUpper
  let flipped ← if delta ≠ 0 then do
      let time ← now
      let sums ← observeNow time tick (← Pool.observationIndex.get) (← Pool.liquidity.get)
      let flippedLower ← updateTick lower tickLower tick delta false global0 global1 sums time
      let flippedUpper ← updateTick upper tickUpper tick delta true global0 global1 sums time
      if flippedLower then flipTick tickLower
      if flippedUpper then flipTick tickUpper
      pure (flippedLower,flippedUpper)
    else pure (false,false)
  let inside0 := feeGrowthInside tickLower tickUpper tick global0
    (← TickInfo.feeGrowthOutside0X128.getAt lower) (← TickInfo.feeGrowthOutside0X128.getAt upper)
  let inside1 := feeGrowthInside tickLower tickUpper tick global1
    (← TickInfo.feeGrowthOutside1X128.getAt lower) (← TickInfo.feeGrowthOutside1X128.getAt upper)
  updatePosition p delta inside0 inside1
  if delta < 0 then
    if flipped.1 then clearTick lower
    if flipped.2 then clearTick upper

/-- `_modifyPosition`. The two amounts are what the pool is owed, and negative
    where it owes. -/
def modifyPosition (p : At PositionInfo) (tickLower tickUpper : I24) (delta : I128) : Tx (I256 × I256) := do
  noDelegateCall
  checkTicks tickLower tickUpper
  let price ← Pool.sqrtPriceX96.get
  let tick ← Pool.tick.get
  let index ← Pool.observationIndex.get
  let cardinality ← Pool.observationCardinality.get
  let next ← Pool.observationCardinalityNext.get
  changePosition p tickLower tickUpper delta tick
  if delta = 0 then return (0,0)
  if tick < tickLower then
    return (← V3.getAmount0Signed (← V3.getSqrtRatioAtTick tickLower) (← V3.getSqrtRatioAtTick tickUpper) delta,0)
  else if tick < tickUpper then
    let liquidity ← Pool.liquidity.get
    let written ← writeObservation index (← now) tick liquidity cardinality next
    Pool.observationIndex.set written.1
    Pool.observationCardinality.set written.2
    let amount0 ← V3.getAmount0Signed price (← V3.getSqrtRatioAtTick tickUpper) delta
    let amount1 ← V3.getAmount1Signed (← V3.getSqrtRatioAtTick tickLower) price delta
    Pool.liquidity.set (← V3.addDelta liquidity delta)
    return (amount0,amount1)
  else
    return (0,← V3.getAmount1Signed (← V3.getSqrtRatioAtTick tickLower) (← V3.getSqrtRatioAtTick tickUpper) delta)

/-! ### Actions -/

def initialize_ (sqrtPriceX96 : U256) : Tx Unit := do
  Core.req ((← Pool.sqrtPriceX96.get) = 0) AI
  let tick ← V3.getTickAtSqrtRatio sqrtPriceX96
  let first ← Pool.observations.at 0
  Observation.blockTimestamp.setAt first (← now)
  Observation.tickCumulative.setAt first 0
  Observation.secondsPerLiquidityCumulativeX128.setAt first 0
  Observation.initialized.setAt first true
  Pool.sqrtPriceX96.set sqrtPriceX96
  Pool.tick.set tick
  Pool.observationIndex.set 0
  Pool.observationCardinality.set 1
  Pool.observationCardinalityNext.set 1
  Pool.feeProtocol.set 0
  Pool.unlocked.set true
  Initialize.emit sqrtPriceX96 tick

def mint (recipient : Address) (tickLower tickUpper : I24) (amount : U256) (data : CallBytes) : Tx (List Nat) := do
  lock
  Core.req (amount ≠ 0) []
  let delta ← amount.toI128
  let p ← positionOf recipient tickLower tickUpper
  let owed ← modifyPosition p tickLower tickUpper delta
  let amount0 := word (wadd owed.1.val 0)
  let amount1 := word (wadd owed.2.val 0)
  let token0 ← Config.token0
  let token1 ← Config.token1
  let before0 ← if amount0 ≠ 0 then held token0 else pure 0
  let before1 ← if amount1 ≠ 0 then held token1 else pure 0
  let sender := Address.ofWord (← caller)
  ICallbacks.uniswapV3MintCallback sender amount0 amount1 data
  if amount0 ≠ 0 then Core.req ((← before0 + amount0) ≤ (← held token0)) M0
  if amount1 ≠ 0 then Core.req ((← before1 + amount1) ≤ (← held token1)) M1
  Mint.emit sender recipient tickLower tickUpper amount amount0 amount1
  unlock
  return [amount0.val,amount1.val]

/-- What to pay of the amount asked for where `owed` is there. -/
def least (asked owed : U256) : U256 := if owed < asked then owed else asked

def collect (recipient : Address) (tickLower tickUpper : I24) (amount0Requested amount1Requested : U256) :
    Tx (List Nat) := do
  lock
  let sender := Address.ofWord (← caller)
  let p ← positionOf sender tickLower tickUpper
  let amount0 := least amount0Requested (← PositionInfo.tokensOwed0.getAt p)
  let amount1 := least amount1Requested (← PositionInfo.tokensOwed1.getAt p)
  if amount0 ≠ 0 then
    PositionInfo.tokensOwed0.setAt p (less (← PositionInfo.tokensOwed0.getAt p) amount0)
    safeTransfer (← Config.token0) recipient amount0
  if amount1 ≠ 0 then
    PositionInfo.tokensOwed1.setAt p (less (← PositionInfo.tokensOwed1.getAt p) amount1)
    safeTransfer (← Config.token1) recipient amount1
  Collect.emit sender recipient tickLower tickUpper amount0 amount1
  unlock
  return [amount0.val,amount1.val]

def burn (tickLower tickUpper : I24) (amount : U256) : Tx (List Nat) := do
  lock
  let delta ← (← amount.toI128).neg
  let sender := Address.ofWord (← caller)
  let p ← positionOf sender tickLower tickUpper
  let owed ← modifyPosition p tickLower tickUpper delta
  let amount0 := word (wsub 0 owed.1.val)
  let amount1 := word (wsub 0 owed.2.val)
  if amount0 ≠ 0 ∨ amount1 ≠ 0 then
    PositionInfo.tokensOwed0.setAt p (low128 (more (← PositionInfo.tokensOwed0.getAt p) amount0))
    PositionInfo.tokensOwed1.setAt p (low128 (more (← PositionInfo.tokensOwed1.getAt p) amount1))
  Burn.emit sender tickLower tickUpper amount amount0 amount1
  unlock
  return [amount0.val,amount1.val]

/-- What `paid` leaves for the protocol, whose part of it is `1/part`. -/
def protocolPart (paid part : U256) : Tx U256 := do
  if part = 0 then return 0 else paid / part

/-- The tick at the end of a step, within the ticks that have a price. -/
def clampTick (tick : I24) : I24 :=
  if tick < .ofInt (-887272) then .ofInt (-887272) else if (887272 : I24) < tick then 887272 else tick

def swap (recipient : Address) (zeroForOne : Bool) (amountSpecified : I256) (sqrtPriceLimitX96 : U256)
    (data : CallBytes) : Tx (List Nat) := do
  noDelegateCall
  Core.req (amountSpecified ≠ 0) AS
  let price0 ← Pool.sqrtPriceX96.get
  let tick0 ← Pool.tick.get
  let index ← Pool.observationIndex.get
  let cardinality ← Pool.observationCardinality.get
  let next ← Pool.observationCardinalityNext.get
  let protocol ← Pool.feeProtocol.get
  Core.req (← Pool.unlocked.get) LOK
  if zeroForOne then
    Core.req (sqrtPriceLimitX96 < price0 ∧ V3.MIN_SQRT_RATIO < sqrtPriceLimitX96.val) (stringPayload "SPL")
  else
    Core.req (price0 < sqrtPriceLimitX96 ∧ sqrtPriceLimitX96.val < V3.MAX_SQRT_RATIO) (stringPayload "SPL")
  Pool.unlocked.set false
  let liquidity0 ← Pool.liquidity.get
  let time ← now
  let part ← if zeroForOne then protocol % (16 : U256) else protocol / (16 : U256)
  let fee ← Config.fee
  let step ← spacing
  let exactInput : Bool := 0 < amountSpecified
  let mut remaining := amountSpecified
  let mut calculated : I256 := 0
  let mut price := price0
  let mut tick := tick0
  let mut growth ← if zeroForOne then Pool.feeGrowthGlobal0X128.get else Pool.feeGrowthGlobal1X128.get
  let mut protocolFee : U256 := 0
  let mut liquidity := liquidity0
  -- The oracle now, read when the first tick is crossed.
  let mut observed := false
  let mut ticksNow : I56 := 0
  let mut secondsNow : U256 := 0
  -- A turn that is not the last one moves the tick, and there are 2^24.
  for _ in [0:2^24] do
    if remaining = 0 ∨ price = sqrtPriceLimitX96 then break
    let start := price
    let ahead ← nextInitializedTick tick step zeroForOne
    let tickNext := clampTick ahead.1
    let priceNext ← V3.getSqrtRatioAtTick tickNext
    let target := if zeroForOne then (if priceNext < sqrtPriceLimitX96 then sqrtPriceLimitX96 else priceNext)
      else if sqrtPriceLimitX96 < priceNext then sqrtPriceLimitX96 else priceNext
    let s ← V3.computeSwapStep price target liquidity remaining fee
    price := s.price
    if exactInput then
      remaining := IntN.ofWord (wsub remaining.val (← (more s.amountIn s.fee).toI256).val)
      calculated ← calculated - (← s.amountOut.toI256)
    else
      remaining := IntN.ofWord (wadd remaining.val (← s.amountOut.toI256).val)
      calculated ← calculated + (← (← s.amountIn + s.fee).toI256)
    let taken ← protocolPart s.fee part
    protocolFee := low128 (more protocolFee taken)
    if liquidity ≠ 0 then growth := more growth (← mulDiv (less s.fee taken) Q128 liquidity)
    if price = priceNext then
      if ahead.2 then
        if !observed then
          let sums ← observeNow time tick0 index liquidity0
          observed := true
          ticksNow := sums.1
          secondsNow := sums.2
        let global0 ← if zeroForOne then pure growth else Pool.feeGrowthGlobal0X128.get
        let global1 ← if zeroForOne then Pool.feeGrowthGlobal1X128.get else pure growth
        let net ← crossTick tickNext global0 global1 (ticksNow,secondsNow) time
        liquidity ← V3.addDelta liquidity (if zeroForOne then IntN.ofWord (wsub 0 net.val) else net)
      tick := if zeroForOne then low24 (wsub tickNext.val 1) else tickNext
    else if price ≠ start then
      tick ← V3.getTickAtSqrtRatio price
  if tick ≠ tick0 then
    let written ← writeObservation index time tick0 liquidity0 cardinality next
    Pool.tick.set tick
    Pool.observationIndex.set written.1
    Pool.observationCardinality.set written.2
  Pool.sqrtPriceX96.set price
  if liquidity0 ≠ liquidity then Pool.liquidity.set liquidity
  if zeroForOne then
    Pool.feeGrowthGlobal0X128.set growth
    if protocolFee ≠ 0 then Pool.protocolFees0.set (low128 (more (← Pool.protocolFees0.get) protocolFee))
  else
    Pool.feeGrowthGlobal1X128.set growth
    if protocolFee ≠ 0 then Pool.protocolFees1.set (low128 (more (← Pool.protocolFees1.get) protocolFee))
  let used : I256 := IntN.ofWord (wsub amountSpecified.val remaining.val)
  let amount0 := if zeroForOne = exactInput then used else calculated
  let amount1 := if zeroForOne = exactInput then calculated else used
  let token0 ← Config.token0
  let token1 ← Config.token1
  let paid := if zeroForOne then amount0 else amount1
  let given := if zeroForOne then amount1 else amount0
  let tokenIn := if zeroForOne then token0 else token1
  let tokenOut := if zeroForOne then token1 else token0
  if given < 0 then safeTransfer tokenOut recipient (word (wsub 0 given.val))
  let before ← held tokenIn
  let sender := Address.ofWord (← caller)
  ICallbacks.uniswapV3SwapCallback sender amount0 amount1 data
  Core.req ((← before + word (wadd paid.val 0)) ≤ (← held tokenIn)) IIA
  Swap.emit sender recipient amount0 amount1 price liquidity tick
  unlock
  return [amount0.val,amount1.val]

def flash (recipient : Address) (amount0 amount1 : U256) (data : CallBytes) : Tx Unit := do
  lock
  noDelegateCall
  let liquidity ← Pool.liquidity.get
  Core.req (liquidity ≠ 0) L
  let fee ← Config.fee
  let fee0 ← mulDivRoundingUp amount0 fee 1000000
  let fee1 ← mulDivRoundingUp amount1 fee 1000000
  let token0 ← Config.token0
  let token1 ← Config.token1
  let before0 ← held token0
  let before1 ← held token1
  if amount0 ≠ 0 then safeTransfer token0 recipient amount0
  if amount1 ≠ 0 then safeTransfer token1 recipient amount1
  let sender := Address.ofWord (← caller)
  ICallbacks.uniswapV3FlashCallback sender fee0 fee1 data
  let after0 ← held token0
  let after1 ← held token1
  Core.req ((← before0 + fee0) ≤ after0) F0
  Core.req ((← before1 + fee1) ≤ after1) F1
  let paid0 := less after0 before0
  let paid1 := less after1 before1
  if paid0 ≠ 0 then
    let part ← protocolPart paid0 (← (← Pool.feeProtocol.get) % (16 : U256))
    if low128 part ≠ 0 then Pool.protocolFees0.set (low128 (more (← Pool.protocolFees0.get) part))
    let growth ← mulDiv (less paid0 part) Q128 liquidity
    Pool.feeGrowthGlobal0X128.set (more (← Pool.feeGrowthGlobal0X128.get) growth)
  if paid1 ≠ 0 then
    let part ← protocolPart paid1 (← (← Pool.feeProtocol.get) / (16 : U256))
    if low128 part ≠ 0 then Pool.protocolFees1.set (low128 (more (← Pool.protocolFees1.get) part))
    let growth ← mulDiv (less paid1 part) Q128 liquidity
    Pool.feeGrowthGlobal1X128.set (more (← Pool.feeGrowthGlobal1X128.get) growth)
  Flash.emit sender recipient amount0 amount1 paid0 paid1
  unlock

def increaseObservationCardinalityNext (observationCardinalityNext : U256) : Tx Unit := do
  lock
  noDelegateCall
  let old ← Pool.observationCardinalityNext.get
  let new ← growObservations old observationCardinalityNext
  Pool.observationCardinalityNext.set new
  if old ≠ new then IncreaseObservationCardinalityNext.emit old new
  unlock

/-! ### The owner of the factory -/

/-- No fee, or a part from 1/4 to 1/10. -/
def allowedPart (part : U256) : Tx Unit := do
  Core.req (part = 0 ∨ (4 ≤ part ∧ part ≤ 10)) []

def setFeeProtocol (feeProtocol0 feeProtocol1 : U256) : Tx Unit := do
  lock
  onlyFactoryOwner
  allowedPart feeProtocol0
  allowedPart feeProtocol1
  let old ← Pool.feeProtocol.get
  Pool.feeProtocol.set (word (wadd feeProtocol0.val (wshl 4 feeProtocol1.val)))
  SetFeeProtocol.emit (← old % (16 : U256)) (← old / (16 : U256)) feeProtocol0 feeProtocol1
  unlock

/-- What to pay of a protocol fee: one less than all, so that the slot is not
    cleared. -/
def leaveOne (amount fees : U256) : U256 := if amount = fees then less amount 1 else amount

def collectProtocol (recipient : Address) (amount0Requested amount1Requested : U256) : Tx (List Nat) := do
  lock
  onlyFactoryOwner
  let fees0 ← Pool.protocolFees0.get
  let fees1 ← Pool.protocolFees1.get
  let most0 := least amount0Requested fees0
  let most1 := least amount1Requested fees1
  let amount0 := if most0 = 0 then 0 else leaveOne most0 fees0
  let amount1 := if most1 = 0 then 0 else leaveOne most1 fees1
  if most0 ≠ 0 then
    Pool.protocolFees0.set (less fees0 amount0)
    safeTransfer (← Config.token0) recipient amount0
  if most1 ≠ 0 then
    Pool.protocolFees1.set (less (← Pool.protocolFees1.get) amount1)
    safeTransfer (← Config.token1) recipient amount1
  CollectProtocol.emit (Address.ofWord (← caller)) recipient amount0 amount1
  unlock
  return [amount0.val,amount1.val]

/-! ### What anyone can read -/

/-- The `uint32[]` that is the only argument. The table of `contract` has no
    such parameter, so `observe` is a `raw` method and finds it here, with the
    checks of Solidity's decoder. -/
def secondsAgosArgument : Tx (CallArray U256) := do
  let size ← Core.callSize
  Core.req (decide (36 ≤ size)) []
  let head ← argument 4
  Core.req (decide (head.val < 2^64 ∧ wadd head.val 36 ≤ size)) []
  let length ← argument (wadd 4 head.val)
  Core.req (decide (length.val < 2^64 ∧ wadd (wadd head.val 36) (wmul 32 length.val) ≤ size)) []
  return ⟨wadd head.val 36,length.val⟩

/-- The two sums at each of these times. Both arrays are one list of the answer,
    so the second loop goes on where the first one ends, and finds each
    observation again. A pool that has no price reverts with `I`. -/
def observe : Tx (List Nat) := tarn_do
  let secondsAgos ← secondsAgosArgument
  noDelegateCall
  let time ← now
  let tick ← Pool.tick.get
  let index ← Pool.observationIndex.get
  let liquidity ← Pool.liquidity.get
  let cardinality ← Pool.observationCardinality.get
  Core.req (cardinality ≠ 0) I
  let mut out : List Nat := []
  for i in [0:secondsAgos.len] do
    let ago ← secondsAgos.item i
    Core.req (ago.val ≤ 2^32-1) []
    out := out ++ [(← observeSingle time ago tick index liquidity cardinality).1.val]
  out := out ++ [secondsAgos.len]
  for i in [0:secondsAgos.len] do
    let ago ← secondsAgos.item i
    out := out ++ [(← observeSingle time ago tick index liquidity cardinality).2.val]
  returnBytes (wordsBytes [0x40, wadd 0x60 (wmul 32 secondsAgos.len), secondsAgos.len] ++ wordsBytes out)

def snapshotCumulativesInside (tickLower tickUpper : I24) : Tx (List Nat) := do
  noDelegateCall
  checkTicks tickLower tickUpper
  let lower ← Pool.ticks.at tickLower
  let upper ← Pool.ticks.at tickUpper
  let ticks0 ← TickInfo.tickCumulativeOutside.getAt lower
  let each0 ← TickInfo.secondsPerLiquidityOutsideX128.getAt lower
  let time0 ← TickInfo.secondsOutside.getAt lower
  Core.req (← TickInfo.initialized.getAt lower) []
  let ticks1 ← TickInfo.tickCumulativeOutside.getAt upper
  let each1 ← TickInfo.secondsPerLiquidityOutsideX128.getAt upper
  let time1 ← TickInfo.secondsOutside.getAt upper
  Core.req (← TickInfo.initialized.getAt upper) []
  let tick ← Pool.tick.get
  if tick < tickLower then
    return [(low56 (wsub ticks0.val ticks1.val)).val,(low160 (less each0 each1)).val,(low32 (less time0 time1)).val]
  else if tick < tickUpper then
    let time ← now
    let sums ← observeNow time tick (← Pool.observationIndex.get) (← Pool.liquidity.get)
    return [(low56 (wsub (wsub sums.1.val ticks0.val) ticks1.val)).val,(low160 (less (less sums.2 each0) each1)).val,
      (low32 (less (less time time0) time1)).val]
  else
    return [(low56 (wsub ticks1.val ticks0.val)).val,(low160 (less each1 each0)).val,(low32 (less time1 time0)).val]

def slot0 : View (List Nat) := do
  return [(← Pool.sqrtPriceX96.get).val,(← Pool.tick.get).val,(← Pool.observationIndex.get).val,
    (← Pool.observationCardinality.get).val,(← Pool.observationCardinalityNext.get).val,
    (← Pool.feeProtocol.get).val,boolWord (← Pool.unlocked.get)]

def feeGrowthGlobal0X128 : View U256 := Pool.feeGrowthGlobal0X128.get

def feeGrowthGlobal1X128 : View U256 := Pool.feeGrowthGlobal1X128.get

def protocolFees : View (List Nat) := do return [(← Pool.protocolFees0.get).val,(← Pool.protocolFees1.get).val]

def liquidity : View U256 := Pool.liquidity.get

def ticks (tick : I24) : View (List Nat) := do
  let t ← Pool.ticks.at tick
  return [(← TickInfo.liquidityGross.getAt t).val,(← TickInfo.liquidityNet.getAt t).val,
    (← TickInfo.feeGrowthOutside0X128.getAt t).val,(← TickInfo.feeGrowthOutside1X128.getAt t).val,
    (← TickInfo.tickCumulativeOutside.getAt t).val,(← TickInfo.secondsPerLiquidityOutsideX128.getAt t).val,
    (← TickInfo.secondsOutside.getAt t).val,boolWord (← TickInfo.initialized.getAt t)]

def tickBitmap (wordPosition : I16) : View U256 := Pool.tickBitmap.get wordPosition

def positions (key : Bytes32) : View (List Nat) := do
  let p ← Pool.positions.at key
  return [(← PositionInfo.liquidity.getAt p).val,(← PositionInfo.feeGrowthInside0LastX128.getAt p).val,
    (← PositionInfo.feeGrowthInside1LastX128.getAt p).val,(← PositionInfo.tokensOwed0.getAt p).val,
    (← PositionInfo.tokensOwed1.getAt p).val]

def observations (index : U256) : Tx (List Nat) := do
  Core.req (index < 65535) []
  let o ← Pool.observations.at index
  return [(← Observation.blockTimestamp.getAt o).val,(← Observation.tickCumulative.getAt o).val,
    (← Observation.secondsPerLiquidityCumulativeX128.getAt o).val,boolWord (← Observation.initialized.getAt o)]

def factory : View Address := Config.factory

def token0 : View Address := Config.token0

def token1 : View Address := Config.token1

def fee : View U256 := Config.fee

def tickSpacing : View I24 := spacing

def maxLiquidityPerTick : View U256 := Config.maxLiquidityPerTick

set_option maxRecDepth 1000000 in
contract dispatch [
  swap "swap(address,bool,int256,uint160,bytes)(int256,int256)",
  mint "mint(address,int24,int24,uint128,bytes)(uint256,uint256)",
  burn "burn(int24,int24,uint128)(uint256,uint256)",
  collect "collect(address,int24,int24,uint128,uint128)(uint128,uint128)",
  flash "flash(address,uint256,uint256,bytes)",
  slot0 "slot0()(uint160,int24,uint16,uint16,uint16,uint8,bool)",
  liquidity "liquidity()(uint128)",
  positions "positions(bytes32)(uint128,uint256,uint256,uint128,uint128)",
  ticks "ticks(int24)(uint128,int128,uint256,uint256,int56,uint160,uint32,bool)",
  tickBitmap "tickBitmap(int16)(uint256)",
  observations "observations(uint256)(uint32,int56,uint160,bool)",
  raw observe "observe(uint32[])(int56[],uint160[])",
  snapshotCumulativesInside "snapshotCumulativesInside(int24,int24)(int56,uint160,uint32)",
  feeGrowthGlobal0X128 "feeGrowthGlobal0X128()(uint256)",
  feeGrowthGlobal1X128 "feeGrowthGlobal1X128()(uint256)",
  protocolFees "protocolFees()(uint128,uint128)",
  initialize_ "initialize(uint160)",
  increaseObservationCardinalityNext "increaseObservationCardinalityNext(uint16)",
  setFeeProtocol "setFeeProtocol(uint8,uint8)",
  collectProtocol "collectProtocol(address,uint128,uint128)(uint128,uint128)",
  factory "factory()(address)",
  token0 "token0()(address)",
  token1 "token1()(address)",
  fee "fee()(uint24)",
  tickSpacing "tickSpacing()(int24)",
  maxLiquidityPerTick "maxLiquidityPerTick()(uint128)"]

/-! ### Deployment -/

/-- `Tick.tickSpacingToMaxLiquidityPerTick`. -/
def tickSpacingToMaxLiquidityPerTick (tickSpacing : I24) : Tx U256 := do
  let least ← (← (.ofInt (-887272) : I24) / tickSpacing) * tickSpacing
  let greatest ← (← (887272 : I24) / tickSpacing) * tickSpacing
  let ticks := wand (wadd (← (← greatest - least) / tickSpacing).val 1) (2^24-1)
  return ⟨wdiv (2^128-1) ticks,wdiv_lt (by decide) _⟩

/-- The original asks its deployer for the five by a call of `parameters()`.
    Here they are arguments: a constructor that returns immutable words makes
    no call. What does not fit the type of the original reverts. -/
def construct (factory token0 token1 : Address) (fee tickSpacing : U256) : Tx (List Nat) := do
  Core.req (fee.val ≤ 2^24-1) []
  Core.req (signExtend 24 tickSpacing.val = tickSpacing.val) []
  let most ← tickSpacingToMaxLiquidityPerTick (IntN.ofWord tickSpacing.val)
  return Config.words factory token0 token1 fee tickSpacing most (Address.ofWord (← address))

tx_constructor create := construct
