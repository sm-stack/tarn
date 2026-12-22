/- Makes wallets. `deploy` puts one where anyone can compute it from the salt
   and the owner. `spawn` lets the chain choose. `collect` empties a deposit
   address: it makes a wallet of the factory's own there and ends it in the
   same transaction, so the address can be used again.

   The contract is a module of its own, so that `bridges/ethlib` can import
   it beside the entry of another project. -/
import Tarn.Tx.Dispatch
import WalletCode

namespace Factory
open Tarn hiding dispatch
open Tarn.Tx

storage! Book { count : U256, owners : Mapping Address Address }

-- The gas left on both sides of the creation, and the first blob of the
-- transaction or zero.
event! Deployed (indexed wallet : Address) (indexed owner : Address) (before : U256) (after : U256) (blob : U256)

abbrev close_ : Nat := 0xc74073a1

/-- Counts a new wallet and writes down its owner. -/
def record (wallet owner : Address) : Tx Unit := tarn_do
  let n ← Book.count.get
  let next ← n + (1 : U256)
  Book.count.set next
  Book.owners.set wallet owner

tx_inline record

/-- A wallet at the address that the salt, the owner and `Wallet.initcode`
    fix (EIP-1014). It reverts with no data where one is there already. The
    factory itself owns none, or anyone could take a deposit address. -/
@[external "deploy(uint256,address)(address)"]
def deploy (salt : U256) (owner : Address) : Tx (List Nat) := tarn_do
  let self ← address
  Core.req (weq owner.val self = 0) []
  let before ← Tx.gas
  let r ← Tx.create 0 (some salt.val) (embed Wallet.initcode [owner.val])
  let a ← installed r
  let after ← Tx.gas
  let blob ← blobhash 0
  record (Address.ofWord a) owner
  -- Raw, since GAS and BLOBHASH give plain words.
  logWords [Deployed.topic, a, owner.val] [before, after, blob]
  return [a]

/-- A wallet at the next address of the factory. -/
@[external "spawn(address)(address)"]
def spawn (owner : Address) : Tx (List Nat) := tarn_do
  let r ← Tx.create 0 none (embed Wallet.initcode [owner.val])
  let a ← installed r
  record (Address.ofWord a) owner
  return [a]

/-- Sends the ether at the caller's deposit address to `heir` and returns how
    much it was. The salt is hashed with the caller, so nobody else reaches
    that address. -/
@[external "collect(uint256,address)(uint256)"]
def collect (salt : U256) (heir : Address) : Tx (List Nat) := tarn_do
  let sender ← caller
  let self ← address
  let own ← Core.hashPacked [(sender, 0, 32), (salt.val, 0, 32)]
  let r ← Tx.create 0 (some own) (embed Wallet.initcode [self])
  let a ← installed r
  let amount ← Tx.balance a
  let q ← Tx.call a 0 (W - 1) (callData close_ [heir.val])
  succeed q
  return [amount]

/-- What is at an address: its balance, the hash and the first word of its
    code, and the owner that the factory wrote down. -/
@[external "inspect(address)(uint256,uint256,uint256,address)"]
def inspect (wallet : Address) : Tx (List Nat) := tarn_do
  let b ← Tx.balance wallet.val
  let h ← Tx.codeHash wallet.val
  let w ← Tx.codeWords wallet.val 0 1
  let o ← Book.owners.get wallet
  return [b, h, (w 0).val, o.val]

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

tx_dispatch dispatch [deploy, spawn, collect, inspect]

end Factory
