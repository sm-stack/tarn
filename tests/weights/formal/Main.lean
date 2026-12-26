/- Rewards by the time staked. Each method begins with `accrue`, so the code
   holds it three times. Tarn.toml lets a call pay 40 gas for bytes and says
   that `stake` is called most: it keeps its copy, and the others share one. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Farm

storage! Pool {
  index : U256, stamp : U256, rate : U256, given : U256,
  staked : Mapping Address U256
}

event! Accrued (index : U256) (given : U256)

error! Early (stamp : U256)

def clock (now : Nat) : U256 := ⟨wand now 0xffffffffffffffff,Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩

/-- Bring the index up to now, and note the time and all that was given. -/
def accrue : Tx U256 := tarn_do
  let now := clock (← timestamp)
  let stamp ← Pool.stamp.get
  Core.req (decide (stamp.val ≤ now.val)) (Early stamp)
  let rate ← Pool.rate.get
  let index ← Pool.index.get
  let time ← now - stamp
  let grown ← rate * time
  let reached ← index + grown
  Pool.index.set reached
  Pool.stamp.set now
  let given ← Pool.given.get
  let more ← given + grown
  Pool.given.set more
  Accrued.emit reached more
  return reached

@[external "stake(uint256)(uint256)"]
def stake (amount : U256) : Tx U256 := tarn_do
  let _ ← accrue
  let who ← caller
  let staked ← Pool.staked.get (Address.ofWord who)
  let more ← staked + amount
  Pool.staked.set (Address.ofWord who) more
  return more

@[external "leave(uint256)(uint256)"]
def leave (amount : U256) : Tx U256 := tarn_do
  let _ ← accrue
  let who ← caller
  let staked ← Pool.staked.get (Address.ofWord who)
  let left ← staked - amount
  Pool.staked.set (Address.ofWord who) left
  return left

@[external "setRate(uint256)(uint256)"]
def setRate (rate : U256) : Tx U256 := tarn_do
  let index ← accrue
  Pool.rate.set rate
  return index

end Farm

open Farm

tx_dispatch dispatch [leave, setRate, stake]
