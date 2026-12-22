/- A token that pays many accounts in one call. The arrays come from the
   caller, and the loop carries the sum it takes from them at the end. -/
import Tarn.Tx.Constructor

open Tarn hiding dispatch
open Tarn.Tx

storage! Ledger {
  totalSupply : U256,
  balances : Mapping Address U256
}

event! Transfer (indexed from : Address) (indexed to : Address) (value : U256)

@[external]
def totalSupply : View U256 := Ledger.totalSupply.get

@[external]
def balanceOf (who : Address) : View U256 := Ledger.balances.get who

-- The caller is credited like anybody else, and debited once, after the
-- last turn. A debit that fails takes every turn back.
@[external "batchTransfer(address[],uint256[])(uint256)"]
def batchTransfer (to : CallArray Address) (amounts : CallArray U256) : Tx U256 := tarn_do
  Core.req (decide (to.len = amounts.len)) []
  let sender ← caller
  let mut total : U256 := 0
  for i in [0:to.len] do
    let dst ← to.item i
    let amount ← amounts.item i
    total ← total + amount
    let old ← Ledger.balances.get dst
    let credit ← old + amount
    Ledger.balances.set dst credit
    Transfer.emit (Address.ofWord sender) dst amount
  let held ← Ledger.balances.get (Address.ofWord sender)
  let debit ← held - total
  Ledger.balances.set (Address.ofWord sender) debit
  return total

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

tx_dispatch dispatch [totalSupply, balanceOf, batchTransfer]

def construct (owner : Address) (amount : U256) : Tx Unit := tarn_do
  Ledger.totalSupply.set amount
  Ledger.balances.set owner amount
  Transfer.emit 0 owner amount

tx_constructor create := construct
