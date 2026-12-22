/- A router in front of the vault of `tests/router/vault`, and a proxy for
   everything else. It keeps one deposit there and counts whose it is. Its
   fallback runs the code of another account as its own, so no theorem here
   says what a call of an unknown selector does to its storage. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

storage! Router { vault : Address, code : Address, shares : Mapping Address U256 }

event! Moved (indexed owner : Address) (left : U256)

abbrev deposit_ : Nat := 0xd0e30db0
abbrev withdraw_ : Nat := 0x2e1a7d4d
abbrev balanceOf_ : Nat := 0x70a08231

/-- Once, by whoever comes first. -/
@[external "init(address,address)()"]
def init (vault code : Address) : Tx (List Nat) := tarn_do
  let old ← Router.vault.get
  Core.req (old.val = 0) []
  Router.vault.set vault
  Router.code.set code
  return []

/-- Passes the value on and returns what the vault holds for all of us. -/
@[external "put()(uint256)", payable]
def put_ : Tx U256 := tarn_do
  let amount ← received
  let vault ← Router.vault.get
  let r ← Tx.call vault.val amount.val (W - 1) (callData deposit_ [])
  succeed r
  let n ← replySize r.2
  Core.req (32 ≤ n) []
  let all ← replyWord r.2 0
  let sender ← caller
  let old ← Router.shares.get (Address.ofWord sender)
  let new ← old + amount
  Router.shares.set (Address.ofWord sender) new
  Moved.emit (Address.ofWord sender) new
  return all

/-- Takes the caller's ether out of the vault, which sends it to `receive`,
    and sends it on. -/
@[external "take(uint256)(uint256)"]
def take_ (amount : U256) : Tx U256 := tarn_do
  let sender ← caller
  let old ← Router.shares.get (Address.ofWord sender)
  let new ← old - amount
  Router.shares.set (Address.ofWord sender) new
  let vault ← Router.vault.get
  let r ← Tx.call vault.val 0 (W - 1) (callData withdraw_ [amount.val])
  succeed r
  let q ← Tx.call sender amount.val (W - 1) []
  succeed q
  Moved.emit (Address.ofWord sender) new
  return new

@[external "shares(address)(uint256)"]
def sharesOf (who : Address) : View U256 := Router.shares.get who

/-- What the vault says it holds for this contract. -/
@[external "backing()(uint256)"]
def backing : Query U256 := tarn_do
  let vault ← Router.vault.get
  let size ← Query.codeSize vault.val
  Core.req (0 < size) []
  let self ← View.address
  let r ← Query.static vault.val (W - 2) (callData balanceOf_ [self])
  Query.succeed r
  let n ← Query.replySize r.2
  Core.req (32 ≤ n) []
  let word ← Query.replyWord r.2 0
  return word

/-- Ether comes from the vault alone. -/
def fromVault : Tx Unit := tarn_do
  let sender ← caller
  let vault ← Router.vault.get
  Core.req (sender = vault.val) []

@[payable]
def proxy : Tx (List Nat) := tarn_do
  let code ← Router.code.get
  let data ← Tx.calldata
  let r ← Tx.delegate code.val (W - 1) data
  succeed r
  relay r.2

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

tx_dispatch dispatch [init, put_, take_, sharesOf, backing] receive fromVault fallback proxy
