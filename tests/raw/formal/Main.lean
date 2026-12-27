/- Methods that read their calldata themselves, beside one whose arguments the
   table decodes. `fill` takes only the encoding that Solidity writes. Another
   offset has an error of its own here, where a decoder would follow it or
   revert with no data. The order is of no contract. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Orders

storage! S {
  paid : Mapping Address U256,
  filled : Mapping Address U256
}

event! Filled (indexed maker : Address) (amount : U256)

error! BadOffset
error! WrongValue (sent : U256) (due : U256)

/-- The word at byte `at_` of the calldata is the offset `offset`. -/
def expect (at_ offset : Nat) : Tx Unit := do
  let x ← argument at_
  Core.req (decide (x.val = offset)) BadOffset

/-- An order is its maker, an amount, payouts and a signature. The words before
    the first payout are at places that do not change. The high bits of an
    address are left out, and the signature is not looked at. -/
@[external "fill((address,uint256,(uint256,address)[],bytes) order)(bool)", payable]
def fill : Tx (List Nat) := do
  expect 0x04 0x20
  expect 0x64 0x80
  let count ← argument 0xa4
  Core.req (decide (count.val < 2^32)) BadOffset
  expect 0x84 (wadd 0xa0 (wmul 64 count.val))
  let amount ← argument 0x44
  let mut due := amount
  for i in [0:count.val] do
    let part ← argument (wadd 0xc4 (wmul 64 i))
    let to ← argument (wadd 0xe4 (wmul 64 i))
    let old ← S.paid.get (Address.ofWord to.val)
    let new ← old + part
    S.paid.set (Address.ofWord to.val) new
    due ← due + part
  let sent ← received
  Core.req (sent = due) (WrongValue sent due)
  let maker := Address.ofWord (← argument 0x24).val
  let old ← S.filled.get maker
  let new ← old + amount
  S.filled.set maker new
  Filled.emit maker amount
  return [1]

/-- What is not there is zero, and what follows is not looked at. -/
@[external "amountOf((address,uint256) order)(uint256)"]
def amountOf : View U256 := View.argument 0x24

@[external]
def paid (who : Address) : View U256 := S.paid.get who

@[external]
def filled (who : Address) : View U256 := S.filled.get who

/-- It has no argument to decode, and is not raw. -/
@[external]
def version : View U256 := pure 1

tx_dispatch dispatch [raw fill, paid, raw amountOf, filled, version]

end Orders
