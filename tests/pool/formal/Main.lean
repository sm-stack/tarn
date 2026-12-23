/- A constant product pool of two tokens, with shares, a fee of which the
   owner gets a sixth, and the price sums that a time-weighted average is
   taken from. `swap` is here for the number of words it keeps at once, and
   the two packed slots for what reads and writes of several fields cost.

   The pool believes what it is told to pull: a token that takes a fee of
   its own on a transfer leaves it with less than its reserves say. The
   first shares are as many as the first amount of token 0. -/
import Tarn.Tx.Constructor

open Tarn hiding dispatch
open Tarn.Tx

immutables! Config { token0 : Address, token1 : Address, owner : Address }

-- Slots 0 and 4 hold three fields each. Slot 0 is full.
storage! Pool {
  reserve0 : U112, reserve1 : U112, stamp : U32,
  price0 : U256,
  price1 : U256,
  supply : U256,
  owed0 : U112, owed1 : U112, fee : U16,
  shares : Mapping Address U256
}

event! Swap (indexed sender : Address) (indexed dst : Address) (zeroForOne : Bool) (amountIn : U256) (amountOut : U256)
event! Mint (indexed sender : Address) (indexed dst : Address) (amount0 : U256) (amount1 : U256) (minted : U256)
event! Burn (indexed sender : Address) (indexed dst : Address) (amount0 : U256) (amount1 : U256) (burned : U256)
event! FeeSet (fee : U256)

error! Locked
error! NotOwner (who : Address)
error! Expired (deadline : U256)
error! Dry
error! Overflow
error! Slippage (got : U256) (wanted : U256)
error! Refused (token : Address)

/-- The transient word that is 1 while a method calls a token. -/
abbrev LOCK : Nat := 0

abbrev transfer_ : Nat := 0xa9059cbb
abbrev transferFrom_ : Nat := 0x23b872dd

def enter : Tx Unit := tarn_do
  let held ← tload LOCK
  Core.req (held = 0) Locked
  tstore LOCK 1

def onlyOwner : Tx Unit := tarn_do
  let sender ← caller
  let owner ← Config.owner
  Core.req (sender = owner.val) (NotOwner (Address.ofWord sender))

/-- A token has to answer with the word 1. -/
def told (token : Address) (r : Bool × List Nat) : Tx Unit := tarn_do
  succeed r
  let n ← replySize r.2
  Core.req (32 ≤ n) (Refused token)
  let word ← replyWord r.2 0
  Core.req (word.val = 1) (Refused token)

def pull (token : Address) (sender : Nat) (amount : U256) : Tx Unit := tarn_do
  let self ← address
  let r ← Tx.call token.val 0 (W - 1) (callData transferFrom_ [sender, self, amount.val])
  told token r

def push (token dst : Address) (amount : U256) : Tx Unit := tarn_do
  let r ← Tx.call token.val 0 (W - 1) (callData transfer_ [dst.val, amount.val])
  told token r

/-- A price sum after `elapsed` seconds. It wraps, as its reader expects. -/
def grown (sum top bottom elapsed : U256) : U256 :=
  ⟨wadd sum.val (wmul (wdiv (wshl 112 top.val) bottom.val) elapsed.val),Nat.mod_lt _ (by decide)⟩

/-- The seconds as the 32 bits that are stored. -/
def clock (now : Nat) : U256 := ⟨wand now 0xffffffff,Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩

def since (now stamp : U256) : U256 :=
  ⟨wand (wsub now.val stamp.val) 0xffffffff,Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩

/-- Rounded down. Zero where `n` is. -/
def portion (x n : U256) : U256 := ⟨wdiv x.val n.val,by
  unfold wdiv
  split
  · decide
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.bound⟩

/-- `x` where `flag` is 1 and `y` where it is 0. The reader takes no `if`
    that gives a value. -/
def pick (flag : Nat) (x y : U256) : U256 :=
  ⟨wand (wxor y.val (wmul (wxor x.val y.val) flag)) (2^256-1),
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩

def side (flag : Nat) (x y : Address) : Address :=
  Address.ofWord (wxor y.val (wmul (wxor x.val y.val) flag))

/-- A product that fits. The reader has rules for checked sums and
    differences only, so this one has an error of its own. -/
def product (a b : U256) : Tx U256 := tarn_do
  let c := wmul a.val b.val
  Core.req (a.val = 0 ∨ wdiv c a.val = b.val) Overflow
  return ⟨c,Nat.mod_lt _ (by decide)⟩

/-- Adds the price of the time since the last change of the reserves. -/
def accrue (r0 r1 : U256) : Tx Unit := tarn_do
  let now ← timestamp
  let stamp ← Pool.stamp.get
  let elapsed := since (clock now) stamp
  let p0 ← Pool.price0.get
  Pool.price0.set (grown p0 r1 r0 elapsed)
  let p1 ← Pool.price1.get
  Pool.price1.set (grown p1 r0 r1 elapsed)
  Pool.stamp.set (clock now)

tx_inline grown
tx_inline clock
tx_inline since
tx_inline portion
tx_inline pick
tx_inline side
tx_inline product
tx_inline enter
tx_inline onlyOwner
tx_inline told
tx_inline pull
tx_inline push
tx_inline accrue

@[external "reserves()(uint256,uint256,uint256)"]
def reserves : View (List Nat) := tarn_do
  let r0 ← Pool.reserve0.get
  let r1 ← Pool.reserve1.get
  let stamp ← Pool.stamp.get
  return [r0.val, r1.val, stamp.val]

@[external "sharesOf(address)(uint256)"]
def sharesOf (who : Address) : View U256 := Pool.shares.get who

@[external "setFee(uint256)()"]
def setFee (fee : U256) : Tx (List Nat) := tarn_do
  onlyOwner
  Core.req (decide (fee.val ≤ 100)) []
  Pool.fee.set fee
  FeeSet.emit fee
  return []

/-- Sells `amountIn` of one token for at least `minOut` of the other. -/
@[external "swap(bool,uint256,uint256,address,uint256)(uint256)"]
def swap (zeroForOne : Bool) (amountIn minOut : U256) (dst : Address) (deadline : U256) : Tx U256 := tarn_do
  enter
  let now ← timestamp
  Core.req (now ≤ deadline.val) (Expired deadline)
  let sender ← caller
  let r0 ← Pool.reserve0.get
  let r1 ← Pool.reserve1.get
  Core.req (0 < r0.val) Dry
  Core.req (0 < r1.val) Dry
  accrue r0 r1
  let rate ← Pool.fee.get
  let scaled ← product amountIn rate
  let fee := portion scaled 10000
  let net ← amountIn - fee
  let cut := portion fee 6
  let kept ← amountIn - cut
  let up := zeroForOne.toNat
  let rIn := pick up r0 r1
  let rOut := pick up r1 r0
  let top ← product rOut net
  let bottom ← rIn + net
  let out := portion top bottom
  Core.req (decide (minOut.val ≤ out.val)) (Slippage out minOut)
  Core.req (decide (0 < out.val)) Dry
  let newIn ← rIn + kept
  let newOut ← rOut - out
  Pool.reserve0.set (pick up newIn newOut)
  Pool.reserve1.set (pick up newOut newIn)
  let owed0 ← Pool.owed0.get
  let more0 ← owed0 + pick up cut 0
  Pool.owed0.set more0
  let owed1 ← Pool.owed1.get
  let more1 ← owed1 + pick up 0 cut
  Pool.owed1.set more1
  let token0 ← Config.token0
  let token1 ← Config.token1
  pull (side up token0 token1) sender amountIn
  push (side up token1 token0) dst out
  Swap.emit (Address.ofWord sender) dst zeroForOne amountIn out
  tstore LOCK 0
  return out

/-- What two amounts and the shares for them do to a pool, and the calls. -/
def join (sender : Nat) (dst : Address) (r0 r1 supply amount0 amount1 minted : U256) : Tx Unit := tarn_do
  let new0 ← r0 + amount0
  let new1 ← r1 + amount1
  Pool.reserve0.set new0
  Pool.reserve1.set new1
  let total ← supply + minted
  Pool.supply.set total
  let held ← Pool.shares.get dst
  let more ← held + minted
  Pool.shares.set dst more
  let token0 ← Config.token0
  pull token0 sender amount0
  let token1 ← Config.token1
  pull token1 sender amount1
  Mint.emit (Address.ofWord sender) dst amount0 amount1 minted
  tstore LOCK 0

tx_inline join

/-- The first shares. The amounts set the price. -/
@[external "seed(uint256,uint256,address)(uint256)"]
def seed (amount0 amount1 : U256) (dst : Address) : Tx U256 := tarn_do
  enter
  let sender ← caller
  let supply ← Pool.supply.get
  Core.req (supply.val = 0) []
  Core.req (decide (0 < amount0.val)) Dry
  Core.req (decide (0 < amount1.val)) Dry
  let r0 ← Pool.reserve0.get
  let r1 ← Pool.reserve1.get
  let now ← timestamp
  Pool.stamp.set (clock now)
  join sender dst r0 r1 supply amount0 amount1 amount0
  return amount0

/-- Makes `minted` shares for what they are worth, rounded up, and at most
    `max0` and `max1`. -/
@[external "mint(uint256,uint256,uint256,address)(uint256,uint256)"]
def mint (minted max0 max1 : U256) (dst : Address) : Tx (List Nat) := tarn_do
  enter
  let sender ← caller
  let r0 ← Pool.reserve0.get
  let r1 ← Pool.reserve1.get
  accrue r0 r1
  let supply ← Pool.supply.get
  Core.req (decide (0 < supply.val)) Dry
  let part0 ← product minted r0
  let part1 ← product minted r1
  let amount0 ← portion part0 supply + (1 : U256)
  let amount1 ← portion part1 supply + (1 : U256)
  Core.req (decide (amount0.val ≤ max0.val)) (Slippage amount0 max0)
  Core.req (decide (amount1.val ≤ max1.val)) (Slippage amount1 max1)
  join sender dst r0 r1 supply amount0 amount1 minted
  return [amount0.val, amount1.val]

/-- Takes the part of both tokens that `burned` of the shares are worth. -/
@[external "burn(uint256,uint256,uint256,address)(uint256,uint256)"]
def burn (burned min0 min1 : U256) (dst : Address) : Tx (List Nat) := tarn_do
  enter
  let sender ← caller
  let r0 ← Pool.reserve0.get
  let r1 ← Pool.reserve1.get
  accrue r0 r1
  let supply ← Pool.supply.get
  let held ← Pool.shares.get (Address.ofWord sender)
  let left ← held - burned
  Pool.shares.set (Address.ofWord sender) left
  let part0 ← product burned r0
  let part1 ← product burned r1
  let amount0 := portion part0 supply
  let amount1 := portion part1 supply
  Core.req (decide (min0.val ≤ amount0.val)) (Slippage amount0 min0)
  Core.req (decide (min1.val ≤ amount1.val)) (Slippage amount1 min1)
  let total ← supply - burned
  Pool.supply.set total
  let new0 ← r0 - amount0
  let new1 ← r1 - amount1
  Pool.reserve0.set new0
  Pool.reserve1.set new1
  let token0 ← Config.token0
  push token0 dst amount0
  let token1 ← Config.token1
  push token1 dst amount1
  Burn.emit (Address.ofWord sender) dst amount0 amount1 burned
  tstore LOCK 0
  return [amount0.val, amount1.val]

/-- What the fees left to the owner. -/
@[external "collect(address)(uint256,uint256)"]
def collect (dst : Address) : Tx (List Nat) := tarn_do
  onlyOwner
  enter
  let owed0 ← Pool.owed0.get
  let owed1 ← Pool.owed1.get
  Pool.owed0.set 0
  Pool.owed1.set 0
  let token0 ← Config.token0
  push token0 dst owed0
  let token1 ← Config.token1
  push token1 dst owed1
  tstore LOCK 0
  return [owed0.val, owed1.val]

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
-- The kernel took 160 s for one equation of the table on a runner of CI.
set_option tarn.kernelSeconds 300

tx_dispatch dispatch [reserves, sharesOf, setFee, swap, seed, mint, burn, collect]

def construct (token0 token1 owner : Address) (fee : U256) : Tx (List Nat) := tarn_do
  Pool.fee.set fee
  return Config.words token0 token1 owner

tx_constructor create := construct
