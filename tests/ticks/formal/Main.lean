/- A pool with signed words, in the shapes of Uniswap V3: ticks and what they
   hold are signed, share slots and are keys, and a swap crosses them in a
   loop. The price is not Uniswap's: every tick costs the liquidity there. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

struct! TickInfo {
  liquidityGross : U128,
  liquidityNet : I128,
  feeGrowthOutside : U256,
  tickCumulativeOutside : I56,
  secondsOutside : U32,
  initialized : Bool
}

storage! Pool {
  sqrtPriceX96 : U160,
  tick : I24,
  observationIndex : U16,
  unlocked : Bool,
  liquidity : U128,
  ticks : Mapping I24 TickInfo,
  owed : Mapping Address I256
}

interface! ISwapCallback {
  "uniswapV3SwapCallback(int256,int256,bytes)()" (amount0Delta : I256) (amount1Delta : I256) (data : CallBytes) : Unit
}

event! Swap (indexed sender : Address) (amount0 : I256) (amount1 : I256) (liquidity : U128) (tick : I24)

error! TickOrder (tickLower : I24) (tickUpper : I24)
error! TickMisaligned (tick : I24)
error! Locked
error! AmountSpecified (amount : I256)

def MIN_TICK : I24 := .ofInt (-887220)
def MAX_TICK : I24 := 887220
def SPACING : I24 := 60

@[external "initialize(int24)"]
def start (tick : I24) : Tx Unit := do
  Core.req (MIN_TICK ≤ tick ∧ tick < MAX_TICK) (TickMisaligned tick)
  Pool.tick.set tick
  Pool.unlocked.set true

/-- `net` more at `tick`: what a swap past it adds to the liquidity. -/
def update (tick : I24) (net : I128) : Tx Unit := do
  let info ← Pool.ticks.at tick
  TickInfo.liquidityNet.setAt info (← (← TickInfo.liquidityNet.getAt info) + net)
  TickInfo.initialized.setAt info true

@[external "mint(int24,int24,int128)"]
def mint (tickLower tickUpper : I24) (amount : I128) : Tx Unit := do
  Core.req (tickLower < tickUpper ∧ MIN_TICK ≤ tickLower ∧ tickUpper ≤ MAX_TICK) (TickOrder tickLower tickUpper)
  Core.req ((← tickLower % SPACING) = 0 ∧ (← tickUpper % SPACING) = 0) (TickOrder tickLower tickUpper)
  update tickLower amount
  update tickUpper (← amount.neg)
  let tick ← Pool.tick.get
  let added := if tickLower ≤ tick ∧ tick < tickUpper then amount else 0
  Pool.liquidity.set (← (← Pool.liquidity.get) + (← added.toU128))

/-- At most sixteen ticks. What a tick costs is the liquidity there, and one
    that is initialized changes it. -/
@[external "swap(bool,int256)(int256,int256)"]
def swap (zeroForOne : Bool) (amountSpecified : I256) : Tx (List Nat) := do
  Core.req (amountSpecified > 0) (AmountSpecified amountSpecified)
  Core.req (← Pool.unlocked.get) Locked
  let mut remaining := amountSpecified
  let mut tick ← Pool.tick.get
  let mut liquidity ← Pool.liquidity.get
  for _ in [0:16] do
    let cost ← liquidity.toI256
    if remaining < cost then break
    remaining ← remaining - cost
    tick ← tick + (if zeroForOne then .ofInt (-60) else 60 : I24)
    let info ← Pool.ticks.at tick
    if (← TickInfo.initialized.getAt info) then
      let net ← TickInfo.liquidityNet.getAt info
      let net ← if zeroForOne then net.neg else pure net
      liquidity ← (← cost + net.toI256).toU128
  Pool.tick.set tick
  Pool.liquidity.set liquidity
  let given ← amountSpecified - remaining
  let taken ← given.neg
  let sender := Address.ofWord (← caller)
  Pool.owed.set sender (← (← Pool.owed.get sender) + given)
  let amount0 := if zeroForOne then given else taken
  let amount1 := if zeroForOne then taken else given
  Swap.emit sender amount0 amount1 liquidity tick
  return [amount0.val,amount1.val]

/-- Asks the caller to pay what it owes, as a swap of Uniswap V3 does. -/
@[external "settle(int256,bytes)"]
def settle (amount : I256) (data : CallBytes) : Tx Unit := do
  let sender := Address.ofWord (← caller)
  let owed ← Pool.owed.get sender
  Core.req (amount > 0 ∧ amount ≤ owed) (AmountSpecified amount)
  Pool.owed.set sender (← owed - amount)
  ISwapCallback.uniswapV3SwapCallback sender amount (← amount.neg) data

/-- Who is owed most, and whether anybody is owed. -/
@[external "richest(address[])(address,bool)"]
def richest (who : CallArray Address) : Tx (List Nat) := do
  let mut best : Address := 0
  let mut most : I256 := 0
  let mut any := false
  for i in [0:who.len] do
    let next ← who.item i
    let owed ← Pool.owed.get next
    if owed > most then
      best := next
      most := owed
      any := true
  return [best.val,boolWord any]

tx_dispatch dispatch [start,mint,swap,settle,richest]
