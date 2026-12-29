/- Answers of other contracts that are no single word: arrays of structs, a
   struct with a list and bytes in it, a list of words and several values. The
   first is what a contract that offers items tells an exchange. The contract is
   made for the reads and does nothing useful. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

abi_struct! SpentItem { kind : U8, token : Address, id : U256, amount : U256 }

abi_struct! ReceivedItem { kind : U8, token : Address, id : U256, amount : U256, recipient : Address }

abi_struct! Quote { maker : Address, items : CallArray SpentItem, note : CallBytes, fee : SpentItem, tick : I24, open_ : Bool }

interface! IOfferer {
  "generateOrder(address,(uint8,address,uint256,uint256)[],(uint8,address,uint256,uint256)[],bytes)((uint8,address,uint256,uint256)[],(uint8,address,uint256,uint256,address)[])"
    (fulfiller : Address) (minimumReceived : CallArray SpentItem) (maximumSpent : CallArray SpentItem) (context : CallBytes)
    : (CallArray SpentItem) × (CallArray ReceivedItem)
  "quote(uint256)((address,(uint8,address,uint256,uint256)[],bytes,(uint8,address,uint256,uint256),int24,bool))" view (id : U256) : Quote
  "item(uint256)((uint8,address,uint256,uint256))" view (id : U256) : SpentItem
  "prices(address[])(uint256[])" view (tokens : CallArray Address) : (CallArray U256)
  "price(bytes32)(uint256)" view (id : Bytes32) : U256
  "reserves()(uint112,address,bool,bytes32)" view : U112 × Address × Bool × Bytes32
}

event! Generated (orderHash : Bytes32) (offer : CallArray SpentItem) (consideration : CallArray ReceivedItem)

namespace Replies

/-- Asks for the items of an order and logs both lists. -/
@[external "generate(address,bytes32,(uint8,address,uint256,uint256)[],(uint8,address,uint256,uint256)[],bytes)(uint256,uint256)"]
def generate (offerer : Address) (hash : Bytes32) (least most : Places SpentItem.abi) (context : CallBytes) : Tx (List Nat) := tarn_do
  let (offer,asked) ← IOfferer.generateOrder offerer (Address.ofWord (← caller)) least most context
  let mut out : List Nat := []
  for i in [0:offer.count] do
    let item ← offer.item i
    out := out ++ [(← SpentItem.kind.ofReply item).val, (← SpentItem.token.ofReply item).val,
      (← SpentItem.id.ofReply item).val, (← SpentItem.amount.ofReply item).val]
  out := out ++ [asked.count]
  for i in [0:asked.count] do
    let item ← asked.item i
    out := out ++ [(← ReceivedItem.kind.ofReply item).val, (← ReceivedItem.token.ofReply item).val,
      (← ReceivedItem.id.ofReply item).val, (← ReceivedItem.amount.ofReply item).val, (← ReceivedItem.recipient.ofReply item).val]
  logBytes [Generated.topic] (wordsBytes [hash.val, 0x60, wadd 0x80 (wmul 128 offer.count), offer.count] ++ wordsBytes out)
  return [offer.count, asked.count]

/-- How many items there are, or what the call reverted with. -/
@[external "attempt(address,(uint8,address,uint256,uint256)[])(bool,uint256)"]
def attempt (offerer : Address) (least : Places SpentItem.abi) : Tx (List Nat) := tarn_do
  IOfferer.generateOrder.tryCall offerer 0 least least ⟨0,0⟩
    (fun (offer,asked) => pure [1, wadd offer.count asked.count]) fun data => do
      return [0, ← replySize data]

/-- The parts of a struct: its words, a struct in it, the amounts of the list
    and the last word of the bytes. -/
@[external "quote(address,uint256)(address,uint256,uint256,bytes32,int24,bool)"]
def quote (desk : Address) (id : U256) : Tx (List Nat) := tarn_do
  let q ← IOfferer.quote desk id
  let items ← Quote.items.ofReply q
  let mut total : U256 := 0
  for i in [0:items.count] do
    let amount ← SpentItem.amount.ofReply (← items.item i)
    total ← total + amount
  let fee ← SpentItem.amount.ofReply (← Quote.fee.ofReply q)
  let note ← Quote.note.ofReply q
  let last ← note.wordAt (wsub note.count 32)
  return [(← Quote.maker.ofReply q).val, total.val, fee.val, last.val, (← Quote.tick.ofReply q).val, (← Quote.open_.ofReply q).toNat]

/-- One word of a struct of words. -/
@[external "recipient(address,uint256)(address)"]
def recipient (desk : Address) (id : U256) : Tx Address := tarn_do
  let item ← IOfferer.item desk id
  return ← SpentItem.token.ofReply item

/-- The hash of a list of words, as `keccak256(abi.encodePacked(prices))`. -/
@[external "digest(address,address[])(bytes32)"]
def digest (desk : Address) (tokens : CallArray Address) : Tx (List Nat) := tarn_do
  let prices ← IOfferer.prices desk tokens
  let mut out : List Nat := []
  for i in [0:prices.count] do
    out := out ++ [(← (← prices.item i).uint256).val]
  return [← hashBytes (wordsBytes out)]

@[external "reserves(address)(uint256,address,bool,bytes32)"]
def reserves (desk : Address) : Tx (List Nat) := tarn_do
  let (left,token,on,tag) ← IOfferer.reserves desk
  return [left.val, token.val, on.toNat, tag.val]

/-- A call for each item in the loop, whose answer goes into the list. -/
@[external "each(address,bytes32[])(bytes32)"]
def each (desk : Address) (ids : CallArray Bytes32) : Tx (List Nat) := tarn_do
  let mut out : List Nat := []
  for i in [0:ids.len] do
    let price ← IOfferer.price desk (← ids.item i)
    out := out ++ [price.val]
  return [← hashBytes (wordsBytes out)]

tx_dispatch dispatch [generate, attempt, quote, recipient, digest, reserves, each]
end Replies
