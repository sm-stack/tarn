/- An ether wallet with one owner, made by the factory beside it. It takes
   ether from anyone. Only the owner can send it on or end the contract.

   The contract is a module of its own, so that `bridges/ethlib` can import
   it beside the entry of another project. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Constructor

namespace Wallet
open Tarn hiding dispatch
open Tarn.Tx

storage! Book { owner : Address }

def onlyOwner : Tx Unit := tarn_do
  let sender ← caller
  let owner ← Book.owner.get
  Core.req (sender = owner.val) []

tx_inline onlyOwner

@[external "owner()(address)"]
def owner : View (List Nat) := tarn_do
  let who ← Book.owner.get
  return [who.val]

/-- Pays `to` with all the gas there is. A payment that fails reverts with
    the receiver's data. -/
@[external "pay(address,uint256)()"]
def pay (to : Address) (amount : U256) : Tx (List Nat) := tarn_do
  onlyOwner
  let r ← Tx.call to.val amount.val (W - 1) []
  succeed r
  return []

/-- Ends the wallet. The heir gets what it holds and runs no code. The code
    goes only if the wallet was made in this transaction (EIP-6780). -/
@[external "close(address)()"]
def close (heir : Address) : Tx (List Nat) := tarn_do
  onlyOwner
  Tx.destroy heir.val

def got : Tx Unit := pure ()

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

tx_dispatch dispatch [owner, pay, close] receive got

def construct (owner : Address) : Tx Unit := Book.owner.set owner

tx_constructor create := construct

end Wallet
