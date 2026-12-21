import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

storage! Vault {
  owner : Address,
  amount : U256,
  active : Bool,
  credit : Mapping Address (Mapping Address U256)
}

event! Deposited (indexed who : Address) (amount : U256) (indexed active : Bool) (copy : U256)

@[external "deposit(address,uint256,bool)(uint256)", payable]
def deposit (who : Address) (x : U256) (active : Bool) : Tx U256 := tarn_do
  Vault.owner.set who
  Vault.amount.set x
  Vault.active.set active
  Vault.credit.set who who x
  let flag ← Vault.active.get
  let copy ← Vault.amount.get
  Deposited.emit who x flag copy
  return x

@[external "held()(uint256)"]
def held : View U256 := tarn_do
  let who ← Vault.owner.get
  let x ← Vault.credit.get who who
  return x

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
tx_dispatch dispatch [deposit, held]

@[external "snapshot()(uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256)", payable]
def snapshot : View (List Nat) := tarn_do
  let a ← View.origin
  let b ← View.gasprice
  let c ← View.blockhash 0
  let d ← View.coinbase
  let e ← View.timestamp
  let f ← View.number
  let g ← View.prevrandao
  let h ← View.gaslimit
  let i ← View.chainid
  let j ← View.selfbalance
  let k ← View.basefee
  let l ← View.blobbasefee
  return [a,b,c,d,e,f,g,h,i,j,k,l]

tx_dispatch contextEntry [snapshot]

@[external "name()(string)"]
def name : View (List Nat) := tarn_do
  return abiString! "Tarn"

tx_dispatch metadata [name]

example : (wordsBytes (abiString! "Tarn")).map Nat.toUInt8 =
    (SolidityABI.encodeTuple [.string] [.bytes "Tarn".toUTF8]).data.toList := by decide +kernel

#check_failure (Deposited.emit true (0 : U256) false (0 : U256))
