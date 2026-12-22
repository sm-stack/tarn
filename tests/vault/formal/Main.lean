/- A small vault whose constructor fixes two immutable words and whose
   first and third slots hold several fields each. It moves no ether and no
   token: the total only counts. It is here for the masks, the code suffix
   and the constructor that writes it. -/
import Tarn.Tx.Constructor

open Tarn hiding dispatch
open Tarn.Tx

immutables! Config { admin : Address, cap : U256 }

-- Slot 0 is full up to one byte. Slot 2 splits into two equal halves.
storage! Vault {
  owner : Address, paused : Bool, fee : U16, nonce : U64,
  total : U256,
  low : U128, high : U128
}

event! FeeSet (indexed by_ : Address) (fee : U256)

@[external "admin()(address)"]
def adminOf : View (List Nat) := tarn_do
  let a ← Config.admin
  return [a.val]

@[external "cap()(uint256)"]
def capOf : View U256 := Config.cap

@[external "fields()(address,bool,uint16,uint64,uint256,uint128,uint128)"]
def fields : View (List Nat) := tarn_do
  let owner ← Vault.owner.get
  let paused ← Vault.paused.get
  let fee ← Vault.fee.get
  let nonce ← Vault.nonce.get
  let total ← Vault.total.get
  let low ← Vault.low.get
  let high ← Vault.high.get
  return [owner.val, paused.toNat, fee.val, nonce.val, total.val, low.val, high.val]

def onlyAdmin : Tx Nat := tarn_do
  let sender ← caller
  let admin ← Config.admin
  Core.req (sender = admin.val) []
  return sender

tx_inline onlyAdmin

@[external "setOwner(address)(bool)"]
def setOwner (who : Address) : Tx (List Nat) := tarn_do
  let _ ← onlyAdmin
  Vault.owner.set who
  return [1]

@[external "setPaused(bool)(bool)"]
def setPaused (on : Bool) : Tx (List Nat) := tarn_do
  let _ ← onlyAdmin
  Vault.paused.set on
  return [1]

@[external "setFee(uint256)(bool)"]
def setFee (fee : U256) : Tx (List Nat) := tarn_do
  let sender ← onlyAdmin
  Vault.fee.set fee
  FeeSet.emit (Address.ofWord sender) fee
  return [1]

-- The last field of slot 0 and both halves of slot 2.
@[external "deposit(uint256,uint256)(uint256)"]
def deposit (a b : U256) : Tx U256 := tarn_do
  let paused ← Vault.paused.get
  Core.req (!paused) []
  let nonce ← Vault.nonce.get
  let next ← nonce + (1 : U256)
  Vault.nonce.set next
  Vault.low.set a
  Vault.high.set b
  let old ← Vault.total.get
  let part ← old + a
  let total ← part + b
  let cap ← Config.cap
  Core.req (total.val ≤ cap.val) []
  Vault.total.set total
  return total

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

tx_dispatch dispatch [adminOf, capOf, fields, setOwner, setPaused, setFee, deposit]

def construct (admin owner : Address) (cap : U256) (paused : Bool) : Tx (List Nat) := tarn_do
  Vault.owner.set owner
  Vault.paused.set paused
  return Config.words admin cap

tx_constructor create := construct
