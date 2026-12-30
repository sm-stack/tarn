import Tarn
/- What a method of `interface!` or an `event!` with bytes or arrays means
   without the macro. In a method that is no view, one `bytes` that comes last
   is as before. -/
import Tarn.Tx.Schema
import Tarn.Tx.DynamicProof

namespace Test.Tx.Interface
open Tarn Tarn.Tx Tarn.Surface

interface! Guard {
  "check(address,bytes,bytes)()" (who : Address) (a : CallBytes) (b : CallBytes) : Unit
  "one(address,bytes)()" (who : Address) (a : CallBytes) : Unit
  "mid(bytes,uint256)(uint256)" (a : CallBytes) (n : U256) : U256
  "none(uint256)()" (n : U256) : Unit }

example (c who : Address) (a b : CallBytes) : Guard.check c who a b = (do
    let da ← a.bytes
    let db ← b.bytes
    let size ← codeSize c.val
    Core.req (decide (size ≠ 0)) []
    let left ← gas
    let r ← call c.val 0 left (bytesOf 4 Guard.check.selector ++ encoded [.word who.val,.ofBytes da,.ofBytes db])
    succeed r
    pure ()) := rfl

example (c : Address) (a : CallBytes) (n : U256) : Guard.mid c a n = (do
    let da ← a.bytes
    let left ← gas
    let r ← call c.val 0 left (bytesOf 4 Guard.mid.selector ++ encoded [.ofBytes da,.word n.val])
    succeed r
    let size ← replySize r.2
    Core.req (decide (32 ≤ size)) []
    (replyWord r.2 0 >>= fun w => pure w)) := rfl

example (c who : Address) (a : CallBytes) : Guard.one c who a = (do
    let input ← Tx.forward Guard.one.selector [who.val] a
    let size ← codeSize c.val
    Core.req (decide (size ≠ 0)) []
    let left ← gas
    let r ← call c.val 0 left input
    succeed r
    pure ()) := rfl

example (c : Address) (n : U256) : Guard.none c n = (do
    let size ← codeSize c.val
    Core.req (decide (size ≠ 0)) []
    let left ← gas
    let r ← call c.val 0 left (callData Guard.none.selector [n.val])
    succeed r
    pure ()) := rfl

/-! ### Views, arrays and `bytes4` -/

interface! Signer {
  "isValidSignature(bytes,bytes)(bytes4)" view (data : CallBytes) (signature : CallBytes) : Bytes4
  "last(uint256,bytes)(uint256)" view (n : U256) (data : CallBytes) : U256
  "supportsInterface(bytes4)(bool)" view (id : Bytes4) : Bool
  "quote(uint256[],bytes32[])(uint256)" view (amounts : CallArray U256) (ids : CallArray Bytes32) : U256 }

example (c : Address) (data sig : CallBytes) : Signer.isValidSignature c data sig = (do
    let d ← data.bytes
    let s ← sig.bytes
    let r ← Query.static c.val (W - 2) (bytesOf 4 0x20c13b0b ++ encoded [.ofBytes d,.ofBytes s])
    Query.succeed r
    let size ← Query.replySize r.2
    Core.req (decide (32 ≤ size)) []
    let w ← Query.replyWord r.2 0
    Core.req (decide (wand w.val (2^224-1) = 0)) []
    return (⟨w.val,w.bound⟩ : Bytes32) : Query Bytes32) := rfl

example (c : Address) (n : U256) (data : CallBytes) : Signer.last c n data = (do
    let d ← data.bytes
    let r ← Query.static c.val (W - 2) (bytesOf 4 Signer.last.selector ++ encoded [.word n.val,.ofBytes d])
    Query.succeed r
    let size ← Query.replySize r.2
    Core.req (decide (32 ≤ size)) []
    Query.replyWord r.2 0 >>= fun w => pure w : Query U256) := rfl

example (c : Address) (id : Bytes32) : Signer.supportsInterface c id = (do
    Core.req (decide (wand id.val (2^224-1) = 0)) []
    let r ← Query.static c.val (W - 2) (callData 0x01ffc9a7 [id.val])
    Query.succeed r
    let size ← Query.replySize r.2
    Core.req (decide (32 ≤ size)) []
    let w ← Query.replyWord r.2 0
    Core.req (decide (w.val ≤ 1)) []
    return decide (w.val = 1) : Query Bool) := rfl

example (c : Address) (amounts : CallArray U256) (ids : CallArray Bytes32) : Signer.quote c amounts ids = (do
    Core.req (decide (amounts.len < 2^59)) []
    let xs ← CallArray.bytes ⟨amounts.off,wmul 32 amounts.len⟩
    Core.req (decide (ids.len < 2^59)) []
    let ys ← CallArray.bytes ⟨ids.off,wmul 32 ids.len⟩
    let r ← Query.static c.val (W - 2) (bytesOf 4 Signer.quote.selector ++
      encoded [.tail (wordsBytes [amounts.len] ++ xs),.tail (wordsBytes [ids.len] ++ ys)])
    Query.succeed r
    let size ← Query.replySize r.2
    Core.req (decide (32 ≤ size)) []
    Query.replyWord r.2 0 >>= fun w => pure w : Query U256) := rfl

interface! Payer { "pay(uint8,address[])()" (kind : U8) (to : CallArray Address) : Unit }

-- An address is read by `item`, which reverts for a word that is none.
example (c : Address) (kind : U256) (to : CallArray Address) : Payer.pay c kind to = (do
    Core.req (decide (kind.val ≤ 255)) []
    Core.req (decide (to.len < 2^59)) []
    for i in [0:to.len] do
      let _ ← to.item i
    let xs ← CallArray.bytes ⟨to.off,wmul 32 to.len⟩
    let size ← codeSize c.val
    Core.req (decide (size ≠ 0)) []
    let left ← gas
    let r ← call c.val 0 left (bytesOf 4 Payer.pay.selector ++ encoded [.word kind.val,.tail (wordsBytes [to.len] ++ xs)])
    succeed r
    pure ()) := rfl

/-! ### Events -/

event! SafeSetup (indexed initiator : Address) (owners : CallArray Address) (threshold : U256)
  (initializer : Address) (fallbackHandler : Address)
event! Sent (to : Address) (data : CallBytes) (operation : U8) (signatures : CallBytes)
event! Words (indexed kind : Bytes4) (n : U256)

example (a i h : Address) (owners : CallArray Address) (n : U256) : SafeSetup.emit a owners n i h = (do
    Core.req (decide (owners.len < 2^59)) []
    for i in [0:owners.len] do
      let _ ← owners.item i
    let xs ← CallArray.bytes ⟨owners.off,wmul 32 owners.len⟩
    logBytes [SafeSetup.topic,a.val]
      (encoded [.tail (wordsBytes [owners.len] ++ xs),.word n.val,.word i.val,.word h.val])) := rfl

example (to : Address) (data sigs : CallBytes) (op : U256) : Sent.emit to data op sigs = (do
    Core.req (decide (op.val ≤ 255)) []
    let d ← data.bytes
    let s ← sigs.bytes
    logBytes [Sent.topic] (encoded [.word to.val,.ofBytes d,.word op.val,.ofBytes s])) := rfl

-- Words alone are written as before.
example (kind : Bytes32) (n : U256) : Words.emit kind n = (do
    Core.req (decide (wand kind.val (2^224-1) = 0)) []
    logWords [Words.topic,kind.val] [n.val]) := rfl

/-- The bytes of an array as they lie in the calldata are what `abi.encode`
    gives of its words. -/
example (data : Nat → Nat) (off n : Nat) :
    Arg.tail (wordsBytes [n] ++ bytesAt data off (32 * n)) = Arg.ofWords (readWords data off n) := by
  rw [Arg.ofWords,Kernel.bytesAt_words]
  have len : ∀ n off, (readWords data off n).length = n := fun n => by
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro off; exact congrArg (· + 1) (ih (off + 32))
  rw [len n off]
  simp [wordsBytes]

/-! ### Structs with a tail and arrays of structs -/

abi_struct! Range { low : U256, high : U256 }
abi_struct! Item { kind : U8, token : Address, id : U256 }
abi_struct! Order { maker : Address, ranges : CallArray Range, items : CallArray Item, fee : Range, note : CallBytes }
abi_struct! Signed { salt : Bytes32, order : Order }

interface! Desk {
  "spans((uint256,uint256)[],uint256)(uint256)" view (ranges : CallArray Range) (n : U256) : U256
  "file((bytes32,(address,(uint256,uint256)[],(uint8,address,uint256)[],(uint256,uint256),bytes)))()" (signed : Signed) : Unit }

-- Words that may be anything are copied, 64 bytes for each range.
example (c : Address) (ranges : Places Range.abi) (n : U256) : Desk.spans c ranges n = (do
    Core.req (decide (ranges.count < 2^59)) []
    let xs ← CallArray.bytes ⟨ranges.at_,wmul 64 ranges.count⟩
    let r ← Query.static c.val (W - 2) (bytesOf 4 Desk.spans.selector ++ encoded [.ofItems ranges.count xs,.word n.val])
    Query.succeed r
    let size ← Query.replySize r.2
    Core.req (decide (32 ≤ size)) []
    Query.replyWord r.2 0 >>= fun w => pure w : Query U256) := rfl

-- Each member is read as the method itself would, and in the order of the
-- struct. The numbers of a struct of words are among those around it.
example (c : Address) (signed : Signed) : Desk.file c signed = (do
    let salt ← signed.salt
    let order ← signed.order
    let maker ← order.maker
    let ranges ← order.ranges
    Core.req (decide (ranges.count < 2^59)) []
    let rs ← CallArray.bytes ⟨ranges.at_,wmul 64 ranges.count⟩
    let items ← order.items
    Core.req (decide (items.count < 2^59)) []
    for i in [0:items.count] do
      let item ← items.item i
      let _ ← Item.kind.getAt item
      let _ ← Item.token.getAt item
      let _ ← Item.id.getAt item
    let xs ← CallArray.bytes ⟨items.at_,wmul 96 items.count⟩
    let fee ← order.fee
    let low ← Range.low.getAt fee
    let high ← Range.high.getAt fee
    let note ← (do (← order.note).bytes : View (List Nat))
    let size ← codeSize c.val
    Core.req (decide (size ≠ 0)) []
    let left ← gas
    let r ← call c.val 0 left (bytesOf 4 Desk.file.selector ++ encoded [.ofStruct [.word salt.val,.ofStruct
      [.word maker.val,.ofItems ranges.count rs,.ofItems items.count xs,.word low.val,.word high.val,.ofBytes note]]])
    succeed r
    pure ()) := rfl

/-! ### Answers that are no word -/

struct! Shelf { count : U256 }

interface! Shop {
  "stock(uint256)((uint8,address,uint256)[],uint256,bytes)" (n : U256) : (CallArray Item) × U256 × CallBytes
  "best()((uint8,address,uint256))" view : Item
  "tags()(bytes32[])" view : (CallArray Bytes32) }

example (c : Address) (n : U256) : Shop.stock c n = (do
    let left ← gas
    let r ← call c.val 0 left (callData Shop.stock.selector [n.val])
    succeed r
    let all ← ReplyPlace.answer (ts := [.dynArray (.tuple Item.abi),.uint 256,.bytes]) r.2
    let items ← ReplyPlace.member all 0
    let count ← ReplyPlace.member all 1 >>= ReplyPlace.uint256
    let note ← ReplyPlace.member all 2
    pure (items,count,note)) := rfl

-- Its only value is a place in the reply. A STATICCALL has the same gas in `Tx`.
example (c : Address) : Shop.best c = (do
    let r ← static c.val (W - 2) (callData Shop.best.selector [])
    succeed r
    let all ← ReplyPlace.answer (ts := [.tuple Item.abi]) r.2
    let item ← ReplyPlace.member all 0
    pure item : Tx (ReplyPlace (.tuple Item.abi))) := rfl

example (c : Address) (ok : ReplyPlace (.dynArray (.fixedBytes 32)) → Tx Unit) (fail : List Nat → Tx Unit) :
    Shop.tags.tryCall c ok fail = (static c.val (W - 2) (callData Shop.tags.selector []) >>= fun r =>
      if r.1 then (ReplyPlace.answer (ts := [.dynArray (.fixedBytes 32)]) r.2 >>= fun all => ReplyPlace.member all 0 >>= pure) >>= ok
        else fail r.2) := rfl

-- A member of a struct of words and one of a struct with lists.
example (p : ReplyPlace (.tuple Item.abi)) : Item.token.ofReply p = (ReplyPlace.member p 1 >>= ReplyPlace.address) := rfl
example (p : ReplyPlace (.tuple Item.abi)) : Item.kind.ofReply p = (ReplyPlace.member p 0 >>= ReplyPlace.uint) := rfl
example (p : ReplyPlace (.tuple Order.abi)) : Order.items.ofReply p = ReplyPlace.member p 2 := rfl

/-- error: declare Test.Tx.Interface.Shelf with abi_struct! to have it as an answer: struct! is for storage -/
#guard_msgs in interface! Bad { "f()(uint256)" : Shelf }
/-- error: the parameters and the answer are those of f()(uint256,bytes), not of f()(uint256) -/
#guard_msgs in interface! Bad { "f()(uint256)" : U256 × CallBytes }

/-! ### What is refused -/

/-- error: an indexed parameter is a word and no struct, no bytes and no array -/
#guard_msgs in event! Bad (indexed data : CallBytes)
/-- error: an array to write is one of Address, U256, Bytes32 or an abi_struct! -/
#guard_msgs in event! Bad (flags : CallArray Bool)
/-- error: expected the name of a type or a CallArray -/
#guard_msgs in event! Bad (x : Mapping Address U256)
/-- error: a view method takes no array with an address or a narrow number: a Query has no loop to test them -/
#guard_msgs in interface! Bad { "f(address[])(uint256)" view (to : CallArray Address) : U256 }
/-- error: the parameters and the answer are those of f(bytes)(bytes4), not of f(bytes)(bytes32) -/
#guard_msgs in interface! Bad { "f(bytes)(bytes32)" view (data : CallBytes) : Bytes4 }

/-- error: a call and an event write no array of (address,(uint256,uint256)[],(uint8,address,uint256)[],(uint256,uint256),bytes), whose elements have tails. Write it with `encoded` -/
#guard_msgs in event! Bad (orders : CallArray Order)
/-- error: a view method takes no array with an address or a narrow number: a Query has no loop to test them -/
#guard_msgs in interface! Bad { "f((uint8,address,uint256)[])(uint256)" view (items : CallArray Item) : U256 }
/-- error: Test.Tx.Interface.Order is a place in the calldata, which an error does not write -/
#guard_msgs in error! Bad (order : Order)

-- As `cast sig` gives them.
#guard Guard.check.selector == 0x35a1a96c && Guard.mid.selector == 0x948122fc && Signer.isValidSignature.selector == 0x20c13b0b &&
  Signer.supportsInterface.selector == 0x01ffc9a7 &&
  SafeSetup.topic == 0x141df868a6331af528e38c83b7aa03edc19be66e37ae67f9285bf4f8e3c6a1a8
end Test.Tx.Interface
