/- A table of 32 methods, for what a wide contract costs to check. Each of
   its four rows has two views, two setters with checked arithmetic, two
   methods with a mapping and an event, a call of unknown code and a loop.
   The first 8 or 16 methods are the same mix (`make scale`). -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

storage! Guild {
  owner : Address,
  supply : U256, cap : U256, floor : U256, fee : U256,
  quota : U256, delay : U256, rate : U256, spent : U256,
  shares : Mapping Address U256,
  credit : Mapping Address U256,
  votes : Mapping Address U256,
  stake : Mapping Address U256,
  allowances : Mapping Address (Mapping Address U256)
}

event! Moved (indexed src : Address) (indexed dst : Address) (value : U256)
event! Allowed (indexed owner : Address) (indexed spender : Address) (value : U256)
event! Credited (indexed who : Address) (value : U256)
event! Voted (indexed who : Address) (value : U256)
event! Staked (indexed who : Address) (value : U256) (total : U256)
event! Changed (what : U256) (value : U256)

error! NotOwner (who : Address)
error! OutOfRange (value : U256) (limit : U256)
error! Refused (to : Address)

def onlyOwner : Tx Unit := tarn_do
  let sender ← caller
  let owner ← Guild.owner.get
  Core.req (sender = owner.val) (NotOwner (Address.ofWord sender))

/-! ### The first row -/

@[external]
def supply : View U256 := Guild.supply.get

@[external]
def sharesOf (who : Address) : View U256 := Guild.shares.get who

@[external "raiseCap(uint256)(uint256)"]
def raiseCap (by_ : U256) : Tx U256 := tarn_do
  onlyOwner
  let old ← Guild.cap.get
  let new ← old + by_
  Guild.cap.set new
  return new

@[external "lowerFloor(uint256)(uint256)"]
def lowerFloor (by_ : U256) : Tx U256 := tarn_do
  onlyOwner
  let old ← Guild.floor.get
  let new ← old - by_
  Guild.floor.set new
  return new

@[external "transfer(address,uint256)(bool)"]
def transfer (dst : Address) (amount : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  let held ← Guild.shares.get (Address.ofWord sender)
  let debit ← held - amount
  Guild.shares.set (Address.ofWord sender) debit
  let old ← Guild.shares.get dst
  let credit ← old + amount
  Guild.shares.set dst credit
  Moved.emit (Address.ofWord sender) dst amount
  return [1]

@[external "approve(address,uint256)(bool)"]
def approve (spender : Address) (amount : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  Guild.allowances.set (Address.ofWord sender) spender amount
  Allowed.emit (Address.ofWord sender) spender amount
  return [1]

@[external "withdraw(uint256)(uint256)"]
def withdraw (amount : U256) : Tx U256 := tarn_do
  let sender ← caller
  let old ← Guild.credit.get (Address.ofWord sender)
  let new ← old - amount
  Guild.credit.set (Address.ofWord sender) new
  let r ← Tx.call sender amount.val 50000 []
  Core.req r.1 (Refused (Address.ofWord sender))
  return new

@[external "sum(uint256[],uint256)(uint256)"]
def sum (xs : CallArray U256) (limit : U256) : Tx U256 := tarn_do
  let mut total : U256 := 0
  for i in [0:xs.len] do
    let x ← xs.item i
    Core.req (decide (x.val ≤ limit.val)) (OutOfRange x limit)
    total ← total + x
  return total

/-! ### The second row -/

@[external]
def creditOf (who : Address) : View U256 := Guild.credit.get who

@[external]
def allowance (owner spender : Address) : View U256 := Guild.allowances.get owner spender

@[external "setFee(uint256)(uint256)"]
def setFee (fee : U256) : Tx U256 := tarn_do
  onlyOwner
  let floor ← Guild.floor.get
  let sum ← floor + fee
  let cap ← Guild.cap.get
  Core.req (decide (sum.val ≤ cap.val)) (OutOfRange sum cap)
  Guild.fee.set fee
  return sum

@[external "spend(uint256)(uint256)"]
def spend (amount : U256) : Tx U256 := tarn_do
  onlyOwner
  let old ← Guild.spent.get
  let new ← old + amount
  let quota ← Guild.quota.get
  let left ← quota - new
  Guild.spent.set new
  return left

@[external "mint(address,uint256)(uint256)"]
def mint (dst : Address) (amount : U256) : Tx U256 := tarn_do
  onlyOwner
  let supply ← Guild.supply.get
  let total ← supply + amount
  Guild.supply.set total
  let old ← Guild.shares.get dst
  let new ← old + amount
  Guild.shares.set dst new
  Moved.emit 0 dst amount
  return total

@[external "transferFrom(address,address,uint256)(bool)"]
def transferFrom (src dst : Address) (amount : U256) : Tx (List Nat) := tarn_do
  let sender ← caller
  let limit ← Guild.allowances.get src (Address.ofWord sender)
  let remaining ← limit - amount
  Guild.allowances.set src (Address.ofWord sender) remaining
  let held ← Guild.shares.get src
  let debit ← held - amount
  Guild.shares.set src debit
  let old ← Guild.shares.get dst
  let credit ← old + amount
  Guild.shares.set dst credit
  Moved.emit src dst amount
  return [1]

@[external "deposit()(uint256)", payable]
def deposit : Tx U256 := tarn_do
  let sender ← caller
  let amount ← received
  let old ← Guild.credit.get (Address.ofWord sender)
  let new ← old + amount
  Guild.credit.set (Address.ofWord sender) new
  let r ← Tx.call sender 0 50000 (callData 0x4e2c1f0a [new.val])
  succeed r
  Credited.emit (Address.ofWord sender) new
  return new

@[external "creditAll(address[],uint256[])(uint256)"]
def creditAll (to : CallArray Address) (amounts : CallArray U256) : Tx U256 := tarn_do
  onlyOwner
  Core.req (decide (to.len = amounts.len)) []
  let mut total : U256 := 0
  for i in [0:to.len] do
    let dst ← to.item i
    let amount ← amounts.item i
    total ← total + amount
    let old ← Guild.credit.get dst
    let new ← old + amount
    Guild.credit.set dst new
  return total

/-! ### The third row -/

@[external]
def votesOf (who : Address) : View U256 := Guild.votes.get who

@[external]
def quota : View U256 := Guild.quota.get

@[external "raiseQuota(uint256)(uint256)"]
def raiseQuota (by_ : U256) : Tx U256 := tarn_do
  onlyOwner
  let old ← Guild.quota.get
  let new ← old + by_
  let spent ← Guild.spent.get
  let left ← new - spent
  Guild.quota.set new
  Changed.emit 1 new
  return left

@[external "setDelay(uint256,uint256)(uint256)"]
def setDelay (base extra : U256) : Tx U256 := tarn_do
  onlyOwner
  let delay ← base + extra
  Core.req (decide (delay.val ≤ 604800)) []
  Guild.delay.set delay
  Changed.emit 2 delay
  return delay

@[external "vote(address,uint256)(uint256)"]
def vote (who : Address) (weight : U256) : Tx U256 := tarn_do
  let sender ← caller
  let held ← Guild.shares.get (Address.ofWord sender)
  Core.req (decide (weight.val ≤ held.val)) (OutOfRange weight held)
  let old ← Guild.votes.get who
  let new ← old + weight
  Guild.votes.set who new
  Voted.emit who new
  return new

@[external "stake(uint256)(uint256)"]
def stake (amount : U256) : Tx U256 := tarn_do
  let sender ← caller
  let held ← Guild.shares.get (Address.ofWord sender)
  let debit ← held - amount
  Guild.shares.set (Address.ofWord sender) debit
  let old ← Guild.stake.get (Address.ofWord sender)
  let new ← old + amount
  Guild.stake.set (Address.ofWord sender) new
  Staked.emit (Address.ofWord sender) amount new
  return new

@[external "pay(address,uint256)(uint256)"]
def pay (dst : Address) (amount : U256) : Tx U256 := tarn_do
  onlyOwner
  let spent ← Guild.spent.get
  let new ← spent + amount
  Guild.spent.set new
  let r ← Tx.call dst.val amount.val 50000 []
  succeed r
  return new

@[external "voteAll(address[],uint256)(uint256)"]
def voteAll (to : CallArray Address) (weight : U256) : Tx U256 := tarn_do
  onlyOwner
  let mut last : U256 := 0
  for i in [0:to.len] do
    let who ← to.item i
    let old ← Guild.votes.get who
    last ← old + weight
    Guild.votes.set who last
    Voted.emit who last
  return last

/-! ### The fourth row -/

@[external]
def stakeOf (who : Address) : View U256 := Guild.stake.get who

@[external "limits()(uint256,uint256,uint256)"]
def limits : View (List Nat) := tarn_do
  let floor ← Guild.floor.get
  let cap ← Guild.cap.get
  let fee ← Guild.fee.get
  return [floor.val, cap.val, fee.val]

@[external "setRate(uint256)(uint256)"]
def setRate (rate : U256) : Tx U256 := tarn_do
  onlyOwner
  let fee ← Guild.fee.get
  let sum ← rate + fee
  let old ← Guild.rate.get
  let up ← sum - old
  Guild.rate.set sum
  return up

@[external "refund(uint256)(uint256)"]
def refund (amount : U256) : Tx U256 := tarn_do
  onlyOwner
  let spent ← Guild.spent.get
  let new ← spent - amount
  Guild.spent.set new
  Changed.emit 3 new
  return new

@[external "burn(address,uint256)(uint256)"]
def burn (src : Address) (amount : U256) : Tx U256 := tarn_do
  onlyOwner
  let old ← Guild.shares.get src
  let new ← old - amount
  Guild.shares.set src new
  let supply ← Guild.supply.get
  let total ← supply - amount
  Guild.supply.set total
  Moved.emit src 0 amount
  return total

@[external "unstake(uint256)(uint256)"]
def unstake (amount : U256) : Tx U256 := tarn_do
  let sender ← caller
  let old ← Guild.stake.get (Address.ofWord sender)
  let new ← old - amount
  Guild.stake.set (Address.ofWord sender) new
  let held ← Guild.shares.get (Address.ofWord sender)
  let back ← held + amount
  Guild.shares.set (Address.ofWord sender) back
  Staked.emit (Address.ofWord sender) amount new
  return new

@[external "ask(address,uint256)(uint256)"]
def ask (oracle : Address) (x : U256) : Tx U256 := tarn_do
  let r ← Tx.static oracle.val 50000 (callData 0x1c2d3e4f [x.val])
  succeed r
  let n ← replySize r.2
  Core.req (32 ≤ n) (Refused oracle)
  let word ← replyWord r.2 0
  let fee ← Guild.fee.get
  let price ← word + fee
  return price

@[external "count(address[])(uint256)"]
def count (who : CallArray Address) : Tx U256 := tarn_do
  let mut total : U256 := 0
  for i in [0:who.len] do
    let one ← who.item i
    let held ← Guild.shares.get one
    let staked ← Guild.stake.get one
    let both ← held + staked
    total ← total + both
  return total

tx_inline onlyOwner

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

tx_dispatch dispatch [
  supply, sharesOf, raiseCap, lowerFloor, transfer, approve, withdraw, sum,
  creditOf, allowance, setFee, spend, mint, transferFrom, deposit, creditAll,
  votesOf, quota, raiseQuota, setDelay, vote, stake, pay, voteAll,
  stakeOf, limits, setRate, refund, burn, unstake, ask, count]
