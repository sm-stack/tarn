/- Calls whose arguments have structs and lists inside each other, written as
   Solidity encodes them. The types are those that an exchange of orders sends
   to a zone and to a conduit. The contract is made for the writer and does
   nothing useful. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

abi_struct! SpentItem { kind : U8, token : Address, id : U256, amount : U256 }

abi_struct! ReceivedItem { kind : U8, token : Address, id : U256, amount : U256, recipient : Address }

abi_struct! ZoneParameters {
  orderHash : Bytes32,
  fulfiller : Address,
  offerer : Address,
  offer : CallArray SpentItem,
  consideration : CallArray ReceivedItem,
  extraData : CallBytes,
  orderHashes : CallArray Bytes32,
  startTime : U256,
  endTime : U256,
  zoneHash : Bytes32
}

abi_struct! Transfer { kind : U8, token : Address, source : Address, to : Address, id : U256, amount : U256 }

abi_struct! Batch { token : Address, source : Address, to : Address, ids : CallArray U256, amounts : CallArray U256 }

abi_struct! Note { data : CallBytes, tag : I24 }

abi_struct! Parcel { maker : Address, note : Note, fee : SpentItem, open_ : Bool }

interface! IZone {
  "authorizeOrder((bytes32,address,address,(uint8,address,uint256,uint256)[],(uint8,address,uint256,uint256,address)[],bytes,bytes32[],uint256,uint256,bytes32))(bytes4)"
    (order : ZoneParameters) : Bytes4
}

interface! IConduit {
  "execute((uint8,address,address,address,uint256,uint256)[])(bytes4)" (transfers : CallArray Transfer) : Bytes4
}

interface! IDesk {
  "file(uint256,(address,(bytes,int24),(uint8,address,uint256,uint256),bool),bytes)()" (ref : U256) (parcel : Parcel) (more : CallBytes) : Unit
  "count(uint256[],(bytes,int24))(uint256)" view (xs : CallArray U256) (note : Note) : U256
}

event! Filed (id : U256) (parcel : Parcel) (items : CallArray SpentItem)

storage! Zones { last : U256 }

namespace Zones

@[external "authorize(address,(bytes32,address,address,(uint8,address,uint256,uint256)[],(uint8,address,uint256,uint256,address)[],bytes,bytes32[],uint256,uint256,bytes32))(bytes32)"]
def authorize (zone : Address) (order : ZoneParameters) : Tx Bytes32 := tarn_do
  let answer ← IZone.authorizeOrder zone order
  return answer

@[external "execute(address,(uint8,address,address,address,uint256,uint256)[])(bytes32)"]
def execute (conduit : Address) (transfers : Places Transfer.abi) : Tx Bytes32 := tarn_do
  let answer ← IConduit.execute conduit transfers
  return answer

@[external "file(address,uint256,(address,(bytes,int24),(uint8,address,uint256,uint256),bool),bytes)()"]
def file (desk : Address) (ref : U256) (parcel : Parcel) (more : CallBytes) : Tx Unit := tarn_do
  IDesk.file desk ref parcel more

@[external "count(address,uint256[],(bytes,int24))(uint256)"]
def count (desk : Address) (xs : CallArray U256) (note : Note) : Query U256 := tarn_do
  let n ← IDesk.count desk xs note
  return n

@[external "note(uint256,(address,(bytes,int24),(uint8,address,uint256,uint256),bool),(uint8,address,uint256,uint256)[])()"]
def note (id : U256) (parcel : Parcel) (items : Places SpentItem.abi) : Tx Unit := tarn_do
  Filed.emit id parcel items

/-- A struct that the method makes: the bytes in a struct of its own, and a
    list of two that have a tail each. -/
@[external "wrap(uint256,bytes,bytes)((uint256,(bytes,uint256),bytes[]),bool)"]
def wrap (x : U256) (a b : CallBytes) : Tx (List Nat) := tarn_do
  let first ← a.bytes
  let second ← b.bytes
  returnBytes (encoded [
    .ofStruct [.word x.val, .ofStruct [.ofBytes first, .word b.len], .ofArray 2 [.ofBytes second, .ofBytes first]],
    .word 1])

/-- The numbers before the first zero, in a struct with bytes behind them, and
    the bytes once more. The list is that of the loop, whose length places what
    follows it. -/
@[external "screen(address,uint256,uint256[],bytes)()"]
def screen (desk : Address) (ref : U256) (xs : CallArray U256) (data : CallBytes) : Tx Unit := tarn_do
  let mut out : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    if x = 0 then break
    out := out ++ [x.val]
  let bs ← data.bytes
  succeed (← Tx.call desk.val 0 (← gas) (callData 0xbc7cce77 [] ++
    encoded [.ofStruct [.word ref.val, .ofWords out, .ofBytes bs], .ofBytes bs]))

/-- `executeBatch1155` of a conduit. How many batches there are is not known,
    so the source has one list of words: a loop writes where each batch starts,
    and the next one goes on with the batches, whose lists are loops in it. -/
@[external "batch(address,(address,address,address,uint256[],uint256[])[])()"]
def batch (conduit : Address) (batches : Places Batch.abi) : Tx Unit := tarn_do
  let mut out : List Nat := []
  let mut at_ : U256 := Word256.ofNat (wmul 32 batches.count)
  for i in [0:batches.count] do
    let b : Batch ← batches.item i
    let ids ← b.ids
    let amounts ← b.amounts
    out := out ++ [at_.val]
    let size : U256 := Word256.ofNat (wmul 32 (wadd 7 (wadd ids.len amounts.len)))
    at_ ← at_ + size
  for i in [0:batches.count] do
    let b : Batch ← batches.item i
    let ids ← b.ids
    let amounts ← b.amounts
    out := out ++ [(← b.token).val, (← b.source).val, (← b.to).val, 0xa0, wmul 32 (wadd 6 ids.len), ids.len]
    for j in [0:ids.len] do
      out := out ++ [(← ids.item j).val]
    out := out ++ [amounts.len]
    for j in [0:amounts.len] do
      out := out ++ [(← amounts.item j).val]
  succeed (← Tx.call conduit.val 0 (← gas) (callData 0x8df25d92 [] ++ (wordsBytes [0x20, batches.count] ++ wordsBytes out)))

tx_dispatch dispatch [authorize, execute, file, count, note, wrap, screen, batch]
end Zones
