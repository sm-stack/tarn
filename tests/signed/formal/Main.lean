/- Signed words: arithmetic, casts, order, packed fields and keys. Then the
   numbers without a sign that are narrower than a word, in the structs of
   the ABI, and `Error(string)`. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

-- As in Uniswap V3. The four after the third word share a slot.
struct! TickInfo {
  liquidityGross : U128,
  liquidityNet : I128,
  feeGrowthOutside : U256,
  tickCumulativeOutside : I56,
  next : I24,
  level : I8,
  initialized : Bool
}

struct! Market {
  supplyAssets : U128,
  supplyShares : U128,
  borrowAssets : U128,
  borrowShares : U128,
  lastUpdate : U128,
  fee : U128
}

storage! Book {
  sqrtPriceX96 : U160,
  tick : I24,
  observationIndex : U16,
  unlocked : Bool,
  ticks : Mapping I24 TickInfo,
  owed : Mapping Address I256,
  market : Mapping Bytes32 Market,
  signer : Address
}

abi_struct! Signature { v : U8, r : Bytes32, s : Bytes32 }
abi_struct! MarketState {
  supplyAssets : U128,
  supplyShares : U128,
  borrowAssets : U128,
  borrowShares : U128,
  lastUpdate : U128,
  fee : U128
}
abi_struct! Range { lower : I24, upper : I24, fee : U24 }

interface! IIrm {
  "borrowRate((uint128,uint128,uint128,uint128,uint128,uint128))(uint256)" (market : MarketState) : U256
}

interface! ITicks {
  "spacing(int24)(int24)" view (tick : I24) : I24
}

event! Moved (indexed tick : I24) (net : I128) (range : Range)

error! Below (tick : I24) (least : I24)

def MIN_TICK : I24 := .ofInt (-887272)

/-! ### Operators -/

@[external] def add24 (a b : I24) : View I24 := do a + b
@[external] def sub24 (a b : I24) : View I24 := do a - b
@[external] def mul24 (a b : I24) : View I24 := do a * b
@[external] def div24 (a b : I24) : View I24 := do a / b
@[external] def mod24 (a b : I24) : View I24 := do a % b
@[external] def add256 (a b : I256) : View I256 := do a + b
@[external] def sub256 (a b : I256) : View I256 := do a - b
@[external] def mul256 (a b : I256) : View I256 := do a * b
@[external] def div256 (a b : I256) : View I256 := do a / b
@[external] def mod256 (a b : I256) : View I256 := do a % b

/-- The six comparisons. -/
@[external "rank(int24,int24)(bool,bool,bool,bool,bool,bool)"]
def rank (a b : I24) : View (List Nat) := do
  return [boolWord (decide (a < b)),boolWord (decide (a ≤ b)),boolWord (decide (a > b)),
    boolWord (decide (a ≥ b)),boolWord (decide (a = b)),boolWord (decide (a ≠ b))]

@[external "constants(int24)(int24,int24,int24,int24)"]
def constants (a : I24) : View (List Nat) := do
  let q ← a / (.ofInt (-60) : I24)
  let r ← a % (60 : I24)
  let m ← a * (.ofInt (-3) : I24)
  let n ← a.neg
  return [q.val,r.val,m.val,n.val]

/-- `View` and `Query` add and subtract as `Tx` does. -/
@[external] def between (a b : U256) : View U256 := do
  let sum ← a + b
  sum - (← a - b)

/-! ### Casts -/

@[external] def toI24 (x : I256) : View I24 := do x.toI24
@[external] def toU160 (x : I256) : View U256 := do x.toU160
@[external] def fromU256 (x : U256) : View I128 := do x.toI128
@[external] def widen (x : I24) : View I256 := return x.toI256

/-! ### Storage -/

@[external] def setTick (tick : I24) (net : I128) (cumulative : I56) (next : I24) (level : I8) : Tx Unit := do
  Core.req (tick ≥ MIN_TICK) (Below tick MIN_TICK)
  let t ← Book.ticks.at tick
  TickInfo.liquidityNet.setAt t (← (← TickInfo.liquidityNet.getAt t) + net)
  TickInfo.tickCumulativeOutside.setAt t cumulative
  TickInfo.next.setAt t next
  TickInfo.level.setAt t level
  TickInfo.initialized.setAt t true
  Book.tick.set tick

@[external "ticks(int24)(uint128,int128,uint256,int56,int24,int8,bool)"]
def ticks (tick : I24) : View (List Nat) := do
  let t ← Book.ticks.at tick
  return [(← TickInfo.liquidityGross.getAt t).val,(← TickInfo.liquidityNet.getAt t).val,
    (← TickInfo.feeGrowthOutside.getAt t).val,(← TickInfo.tickCumulativeOutside.getAt t).val,
    (← TickInfo.next.getAt t).val,(← TickInfo.level.getAt t).val,boolWord (← TickInfo.initialized.getAt t)]

@[external] def owe (who : Address) (amount : I256) : Tx Unit := do
  Book.owed.set who (← (← Book.owed.get who) + amount)

/-! ### Structs of the ABI -/

@[external "move((int24,int24,uint24),int128)"]
def move (range : Range) (net : I128) : Tx Unit := do
  Core.req (range.lower < range.upper) (stringPayload "the lower tick of a range is below the upper")
  Moved.emit range.lower net range

@[external "sign((uint8,bytes32,bytes32),bytes32)(address)"]
def sign (signature : Signature) (digest : Bytes32) : Tx Address := do
  let signer := Address.ofWord (← recover digest.val signature.v.val signature.r.val signature.s.val)
  Core.req (signer ≠ 0) (stringPayload "invalid signature")
  Book.signer.set signer
  return signer

@[external "store(bytes32,(uint128,uint128,uint128,uint128,uint128,uint128))"]
def store (id : Bytes32) (state : MarketState) : Tx Unit := do
  let m ← Book.market.at id
  Market.supplyAssets.setAt m state.supplyAssets
  Market.supplyShares.setAt m state.supplyShares
  Market.borrowAssets.setAt m state.borrowAssets
  Market.borrowShares.setAt m state.borrowShares
  Market.lastUpdate.setAt m state.lastUpdate
  Market.fee.setAt m state.fee

@[external] def rate (irm : Address) (id : Bytes32) : Tx U256 := do
  let m ← Book.market.at id
  IIrm.borrowRate irm ⟨← Market.supplyAssets.getAt m,← Market.supplyShares.getAt m,← Market.borrowAssets.getAt m,
    ← Market.borrowShares.getAt m,← Market.lastUpdate.getAt m,← Market.fee.getAt m⟩

/-- An answer that is no `int24` reverts. -/
@[external] def spacing (oracle : Address) (tick : I24) : Query I24 := do (← ITicks.spacing oracle tick) + tick

/-- `uint160` and `uint24` as arguments of their own. -/
@[external "price(uint160,uint24)"]
def price (sqrtPriceX96 fee : U256) : Tx Unit := do Book.sqrtPriceX96.set (← sqrtPriceX96 + fee)

tx_dispatch dispatch [add24,sub24,mul24,div24,mod24,add256,sub256,mul256,div256,mod256,rank,constants,between,
  toI24,toU160,fromU256,widen,setTick,ticks,owe,move,sign,store,rate,spacing,price]
