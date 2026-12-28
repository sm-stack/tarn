/- A small contract with a method of each kind that a split has to tell apart:
   one that stores and logs, one that reads an immutable word, one that
   reverts with an error, one that reverts with no data after it stored, one that
   asks another contract, one that reverts with what a call did, two with one
   body, one that ends in SELFDESTRUCT and one that returns all of a reply. The
   last two stay in the router. -/
import Tarn.Tx.Constructor
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Facets

immutables! Config { owner : Address, cap : U256 }

storage! S {
  total : U256,
  shares : Mapping Address U256,
  feed : Address
}

error! NotOwner (caller : Address)
error! OverCap (asked : U256) (cap : U256)
event! Deposited (indexed who : Address) (amount : U256)

@[external "total()(uint256)"]
def total : View U256 := S.total.get

@[external "deposit(uint256)(uint256)"]
def deposit (amount : U256) : Tx U256 := tarn_do
  let old ← S.total.get
  let sum ← old + amount
  let cap ← Config.cap
  Core.req (sum.val ≤ cap.val) (OverCap sum cap)
  S.total.set sum
  let who := Address.ofWord (← caller)
  let mine ← S.shares.get who
  let more ← mine + amount
  S.shares.set who more
  Deposited.emit who amount
  return sum

@[external "setFeed(address)()"]
def setFeed (feed : Address) : Tx Unit := tarn_do
  let who := Address.ofWord (← caller)
  let owner ← Config.owner
  Core.req (who = owner) (NotOwner who)
  S.feed.set feed

/-- Stores first and asks later. What it stored goes with the revert, which
    has no data. -/
@[external "force(uint256)()"]
def force (total : U256) : Tx Unit := tarn_do
  S.total.set total
  let cap ← Config.cap
  Core.req (total.val ≤ cap.val) []

/-- What the feed answers to a call without data, in a static frame. -/
@[external "price()(uint256)"]
def price : Tx (List Nat) := tarn_do
  let feed ← S.feed.get
  let r ← Tx.static feed.val (W-2) []
  Core.req r.1 []
  let w ← replyWord r.2 0
  return [w.val]

def shareOf (who : Address) : Tx U256 := S.shares.get who

/-- Two names of one method. -/
@[external "balanceOf(address)(uint256)"]
def balanceOf (who : Address) : Tx U256 := shareOf who

@[external "shares(address)(uint256)"]
def sharesOf (who : Address) : Tx U256 := shareOf who

@[external "close(address)()"]
def close (heir : Address) : Tx (List Nat) := tarn_do
  let who := Address.ofWord (← caller)
  let owner ← Config.owner
  Core.req (who = owner) (NotOwner who)
  Tx.destroy heir.val

/-- Sends the ether of the account, and reverts with what the call reverted
    with. -/
@[external "sweep(address)()"]
def sweep (to : Address) : Tx (List Nat) := do
  let who := Address.ofWord (← caller)
  let owner ← Config.owner
  Core.req (who = owner) (NotOwner who)
  let r ← Tx.call to.val (← selfbalance) (← gas) []
  succeed r
  return []

/-- All that an account answers. -/
@[external "peek(address)()"]
def peek (at_ : Address) : Tx (List Nat) := do
  let r ← Tx.static at_.val (W-2) []
  succeed r
  relay r.2

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

tx_dispatch dispatch [total, deposit, setFeed, force, price, balanceOf, sharesOf, close, sweep, peek]

def construct (owner : Address) (cap : U256) : Tx (List Nat) := tarn_do
  return Config.words owner cap

tx_constructor create := construct

end Facets
