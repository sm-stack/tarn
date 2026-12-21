import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

storage! Vault {
  padding : U256,
  owner : Address,
  amount : U256,
  active : Bool,
  credit : Mapping Address (Mapping Address U256)
}

event! Recorded (indexed who : Address) (amount : U256) (indexed active : Bool) (copy : U256)

@[external, payable]
def recordAmount (who : Address) (x : U256) (active : Bool) : Tx U256 := tarn_do
  Vault.owner.set who
  Vault.amount.set x
  Vault.active.set active
  Vault.credit.set who who x
  let flag ← Vault.active.get
  let copy ← Vault.amount.get
  Recorded.emit who x flag copy
  return x

@[external]
def saved : View U256 := tarn_do
  let who ← Vault.owner.get
  let x ← Vault.credit.get who who
  return x

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
tx_dispatch dispatch [recordAmount, saved]

@[external "environment()(uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256)", payable]
def environment : Tx (List Nat) := tarn_do
  let a ← Tx.origin
  let b ← Tx.gasprice
  let c ← Tx.blockhash 1
  let d ← Tx.coinbase
  let e ← Tx.timestamp
  let f ← Tx.number
  let g ← Tx.prevrandao
  let h ← Tx.gaslimit
  let i ← Tx.chainid
  let j ← Tx.selfbalance
  let k ← Tx.basefee
  let l ← Tx.blobbasefee
  return [a,b,c,d,e,f,g,h,i,j,k,l]

tx_dispatch contextEntry [environment]

@[external "symbol()(string)"]
def symbol : Tx (List Nat) := tarn_do
  return abiString! "A second string spans two words — Ξ"

tx_dispatch metadata [symbol]

example : (wordsBytes (abiString! "A second string spans two words — Ξ")).map Nat.toUInt8 =
    (SolidityABI.encodeTuple [.string] [.bytes "A second string spans two words — Ξ".toUTF8]).data.toList := by decide +kernel

#check_failure (Recorded.emit true (0 : U256) false (0 : U256))
