/- Structs with lists in them and lists of those, which Solidity decodes to
   where each lies in the calldata. The structs are those of an exchange of
   orders and the methods read each kind of member there is. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

abi_struct! Item { kind : U8, token : Address, id : U256, startAmount : U256, endAmount : U256 }

abi_struct! OrderComponents {
  offerer : Address,
  zone : Address,
  offer : CallArray Item,
  payouts : CallArray U256,
  fee : Item,
  partly : Bool,
  tick : I24,
  salt : Bytes32
}

abi_struct! Order { parameters : OrderComponents, signature : CallBytes }

abi_struct! Range { start : U256, stop : U256 }

storage! Orders {
  cancelled : Mapping Address (Mapping Bytes32 Bool),
  validated : Mapping Bytes32 U256
}

error! NotYours(offerer : Address)

namespace Orders

/-- Each order can be cancelled by who offers it and by its zone. -/
@[external "cancel((address,address,(uint8,address,uint256,uint256,uint256)[],uint256[],(uint8,address,uint256,uint256,uint256),bool,int24,bytes32)[])(bool)"]
def cancel (orders : Places OrderComponents.abi) : Tx Bool := tarn_do
  let sender ← caller
  for i in [0:orders.count] do
    let order : OrderComponents ← orders.item i
    let offerer ← order.offerer
    let zone ← order.zone
    Core.req (sender = offerer.val || sender = zone.val) (NotYours offerer)
    Orders.cancelled.set offerer (← order.salt) true
  return true

/-- Keeps the hash of each signature under the salt of its order. -/
@[external "validate(((address,address,(uint8,address,uint256,uint256,uint256)[],uint256[],(uint8,address,uint256,uint256,uint256),bool,int24,bytes32),bytes)[])(bool)"]
def validate (orders : Places Order.abi) : Tx Bool := tarn_do
  for i in [0:orders.count] do
    let order : Order ← orders.item i
    let signature ← order.signature
    let hash ← hashBytes (← signature.bytes)
    let parameters ← order.parameters
    Orders.validated.set (← parameters.salt) (Word256.ofNat hash)
  return true

/-- All that the items of all orders end with. -/
@[external "offered((address,address,(uint8,address,uint256,uint256,uint256)[],uint256[],(uint8,address,uint256,uint256,uint256),bool,int24,bytes32)[])(uint256)"]
def offered (orders : Places OrderComponents.abi) : Tx U256 := tarn_do
  let mut sum : U256 := 0
  for i in [0:orders.count] do
    let order : OrderComponents ← orders.item i
    let items ← order.offer
    for j in [0:items.count] do
      let amount ← Item.endAmount.getAt (← items.item j)
      sum ← sum + amount
  return sum

/-- A struct of words, one with lists and a word, each an argument of its own. -/
@[external "itemAt((uint256,uint256),((address,address,(uint8,address,uint256,uint256,uint256)[],uint256[],(uint8,address,uint256,uint256,uint256),bool,int24,bytes32),bytes),uint256)(uint256,address,uint256)"]
def itemAt (range : Range) (order : Order) (i : U256) : View (List Nat) := tarn_do
  View.need (decide (range.start.val ≤ i.val))
  View.need (decide (i.val < range.stop.val))
  let parameters ← order.parameters
  let item ← (← parameters.offer).item i.val
  return [(← Item.kind.getAt item).val, (← Item.token.getAt item).val, (← Item.startAmount.getAt item).val]

/-- The members that lie in the head itself, and one payout. -/
@[external "terms((address,address,(uint8,address,uint256,uint256,uint256)[],uint256[],(uint8,address,uint256,uint256,uint256),bool,int24,bytes32),uint256)(address,uint256,bool,int24,uint256)"]
def terms (order : OrderComponents) (i : U256) : View (List Nat) := tarn_do
  let fee ← order.fee
  let partly ← order.partly
  let payout ← (← order.payouts).item i.val
  return [(← Item.token.getAt fee).val, (← Item.id.getAt fee).val, (if partly then 1 else 0), (← order.tick).val, payout.val]

@[external "isCancelled(address,bytes32)(bool)"]
def isCancelled (who : Address) (salt : Bytes32) : View Bool := Orders.cancelled.get who salt

@[external "signatureOf(bytes32)(uint256)"]
def signatureOf (salt : Bytes32) : View U256 := Orders.validated.get salt

end Orders

tx_dispatch Orders.dispatch [Orders.cancel, Orders.validate, Orders.offered, Orders.itemAt, Orders.terms, Orders.isCancelled, Orders.signatureOf]
