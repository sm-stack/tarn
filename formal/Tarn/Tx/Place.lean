/- Where a value of a nested ABI type lies in the calldata, and what reads its
   parts. A struct with a dynamic member and an array of structs are not
   decoded as a whole: a method takes a `Place` of one, and each part is
   checked when it is read. Bytes that nothing reads are not checked.

   `struct`, `array`, `member` and `item` return whole places, the last two from
   a whole one: all heads of the struct or array lie in the calldata. The type
   does not say so. An offset is a multiple of 32 past the head that it is in.
   What is no such place, or no value of its type, reverts with no data. -/
import Tarn.Tx.Calls
import Tarn.Tx.Signed
import Tarn.Surface.Dispatch

namespace Tarn.Tx
open Surface SolidityABI

/-- Whether a value lies behind the head, which then has its offset. -/
def dynamic : AbiType → Bool
  | .bytes | .string | .dynArray _ => true
  | .fixedArray t _ => dynamic t
  | .tuple ts => any ts
  | _ => false
  where any : List AbiType → Bool
    | [] => false
    | t :: ts => if dynamic t then true else any ts

/-- How many words of the head a value takes. -/
def headWords (t : AbiType) : Nat := ((codec t).elim 0 Codec.width) / 32

def headsWords (ts : List AbiType) : Nat := (ts.map headWords).sum

/-- Member `k` of a tuple. A tuple has no member past its last. -/
abbrev memberType : List AbiType → Nat → AbiType
  | [], _ => .tuple []
  | t :: _, 0 => t
  | _ :: ts, k+1 => memberType ts k

/-- A value of type `t` in the calldata. `at_` is the first byte of a word, of
    a struct, of `bytes` past their length and of an array's first element.
    `count` is that length, and zero for the others. -/
structure Place (t : AbiType) where
  at_ : Nat
  count : Nat := 0

/-- An array of structs. -/
abbrev Places (ts : List AbiType) := Place (.dynArray (.tuple ts))

namespace Place
variable {t : AbiType} {ts : List AbiType}

/-- The place that word `slot` of the head at `base` leads to. The head has
    `words` words. -/
def pointer (base slot words : Nat) : View Nat := fun cd _ => Prelude.abiPointer cd.toCall base slot words

/-- The same for an array: its first element and its length. An element has
    `each` words where the elements stand. -/
def elements (each base slot words : Nat) : View (Nat × Nat) := fun cd _ =>
  Prelude.abiTailAt cd.toCall base slot (fun n => wdiv n each) words

/-- The same for `bytes`, with the zeros after them. -/
def blob (base slot words : Nat) : View (Nat × Nat) := fun cd _ =>
  Prelude.abiTailAt cd.toCall base slot (fun n => wmul n 32) words

/-- Go on where `n` elements of `each` words lie from byte `start` on. -/
def fits (start n each : Nat) : View Unit :=
  liftM (Core.callSize : Surface.Pure Nat) >>= fun size =>
  View.need (decide (n ≤ wdiv (wsub size start) (32 * each)))

/-- The struct that starts at byte `start`. -/
def struct (start : Nat) : View (Place (.tuple ts)) :=
  liftM (Core.callSize : Surface.Pure Nat) >>= fun size =>
  View.need (decide (32 * headsWords ts ≤ wsub size start)) >>= fun _ => pure ⟨start,0⟩

/-- The place of an array or of `bytes` that the decoder found. A length of
    2^64 or more reverts, as for `External.sized`. -/
def sized (x : Nat × Nat) : View (Place t) := View.need (decide (x.2 < 2^64)) >>= fun _ => pure ⟨x.1,x.2⟩

/-- An array that the decoder of a method found. That asks for one word of
    each element, and structs without a dynamic member have more. -/
def array (x : Nat × Nat) : View (Place (.dynArray t)) :=
  if dynamic t then sized x else fits x.1 x.2 (headWords t) >>= fun _ => sized x

/-- The value that word `slot` of a head stands for or leads to. -/
def part (base slot words : Nat) : (t : AbiType) → View (Place t)
  | .bytes => blob base slot words >>= sized
  | .dynArray t => elements (headWords t) base slot words >>= sized
  | .tuple ts =>
    if dynamic.any ts then pointer base slot words >>= struct else pure ⟨wadd base (wmul 32 slot),0⟩
  | t => if dynamic t then throw [] else pure ⟨wadd base (wmul 32 slot),0⟩

/-- Member `k` of a struct. -/
def member (p : Place (.tuple ts)) (k : Nat) : View (Place (memberType ts k)) :=
  part p.at_ (headsWords (ts.take k)) (headsWords ts) (memberType ts k)

/-- Element `i` of an array. An index past the end reverts with no data, as
    `CallArray.item` does. -/
def item (p : Place (.dynArray t)) (i : Nat) : View (Place t) :=
  View.need (decide (i < p.count)) >>= fun _ => part p.at_ (wmul i (headWords t)) p.count t

/- What a method takes for an argument of the same type. `CallArray.item`
   checks each element of a list, and a word has the test of an argument. -/

def list.uint256 (p : Place (.dynArray (.uint 256))) : View (CallArray U256) := pure ⟨p.at_,p.count⟩

def list.bytes32 (p : Place (.dynArray (.fixedBytes 32))) : View (CallArray Bytes32) := pure ⟨p.at_,p.count⟩

def list.address (p : Place (.dynArray .address)) : View (CallArray Address) := pure ⟨p.at_,p.count⟩

def bytes (p : Place .bytes) : View CallBytes := pure ⟨p.at_,p.count⟩

def uint256 (p : Place (.uint 256)) : View U256 := View.argument p.at_

def bytes32 (p : Place (.fixedBytes 32)) : View Bytes32 := View.argument p.at_ >>= fun x => pure ⟨x.val,x.bound⟩

def address (p : Place .address) : View Address := View.argument p.at_ >>= fun x =>
  View.need (decide (x.val ≤ 2^160-1)) >>= fun _ => pure (Address.ofWord x.val)

def bool (p : Place .bool) : View Bool := View.argument p.at_ >>= fun x =>
  View.need (decide (x.val ≤ 1)) >>= fun _ => pure (decide (x.val = 1))

def uint {bits : Nat} (p : Place (.uint bits)) : View U256 := View.argument p.at_ >>= fun x =>
  View.need (decide (x.val ≤ 2^bits-1)) >>= fun _ => pure x

def int {bits : Nat} (p : Place (.int bits)) : View (IntN bits) := View.argument p.at_ >>= fun x =>
  View.need (decide (wadd (2^(bits-1)) x.val ≤ 2^bits-1)) >>= fun _ => pure ⟨x.val,x.bound⟩

end Place

/-! ### In a reply

The answer of another contract is an ABI tuple in the bytes of the reply. The
same parts are read from there as actions of `Tx`, each with the checks that
Solidity makes of it: an offset and a length lead to no byte past the end. An
offset does not have to be a multiple of 32 here. What is no such place, or no
value of its type, reverts with no data. As above a part is checked when it is
read, and bytes that nothing reads are not. The next call replaces the reply. -/

/-- A value of type `t` in the reply `data`, as `Place` has it. -/
structure ReplyPlace (t : AbiType) where
  data : List Nat
  at_ : Nat
  count : Nat := 0

/-- An array of structs in a reply. -/
abbrev ReplyPlaces (ts : List AbiType) := ReplyPlace (.dynArray (.tuple ts))

namespace ReplyPlace
variable {t : AbiType} {ts : List AbiType}

/-- What an answer of the types `ts` is, from its first byte on. -/
def answer (data : List Nat) : Tx (ReplyPlace (.tuple ts)) :=
  replySize data >>= fun size =>
  Core.req (decide (32 * headsWords ts ≤ size)) [] >>= fun _ => pure ⟨data,0,0⟩

/-- Where word `slot` of the head at `base` leads to, if `bytes` bytes lie from
    there on. -/
def pointer (data : List Nat) (base slot bytes : Nat) : Tx Nat :=
  replySize data >>= fun size =>
  replyWord data (wadd base (wmul 32 slot)) >>= fun rel =>
  Core.req (decide (rel.val ≤ wsub size base)) [] >>= fun _ =>
  Core.req (decide (bytes ≤ wsub size (wadd base rel.val))) [] >>= fun _ => pure (wadd base rel.val)

/-- An array or `bytes` behind that word, where an element takes `each` bytes. -/
def elements (data : List Nat) (each base slot : Nat) : Tx (ReplyPlace t) :=
  pointer data base slot 32 >>= fun start =>
  replyWord data start >>= fun n =>
  replySize data >>= fun size =>
  Core.req (decide (n.val < 2^64)) [] >>= fun _ =>
  Core.req (decide (n.val ≤ wdiv (wsub size (wadd start 32)) each)) [] >>= fun _ => pure ⟨data,wadd start 32,n.val⟩

/-- The value that word `slot` of a head stands for or leads to. -/
def part (data : List Nat) (base slot : Nat) : (t : AbiType) → Tx (ReplyPlace t)
  | .bytes => elements data 1 base slot
  | .dynArray t => elements data (32 * headWords t) base slot
  | .tuple ts =>
    if dynamic.any ts then pointer data base slot (32 * headsWords ts) >>= fun start => pure ⟨data,start,0⟩
    else pure ⟨data,wadd base (wmul 32 slot),0⟩
  | t => if dynamic t then throw [] else pure ⟨data,wadd base (wmul 32 slot),0⟩

/-- Member `k` of a struct. -/
def member (p : ReplyPlace (.tuple ts)) (k : Nat) : Tx (ReplyPlace (memberType ts k)) :=
  part p.data p.at_ (headsWords (ts.take k)) (memberType ts k)

/-- Element `i` of an array. An index past the end reverts with no data. -/
def item (p : ReplyPlace (.dynArray t)) (i : Nat) : Tx (ReplyPlace t) :=
  Core.req (decide (i < p.count)) [] >>= fun _ => part p.data p.at_ (wmul i (headWords t)) t

def uint256 (p : ReplyPlace (.uint 256)) : Tx U256 := replyWord p.data p.at_

/-- The word at byte `i` of `bytes`, which has to lie in them. -/
def wordAt (p : ReplyPlace .bytes) (i : Nat) : Tx U256 :=
  Core.req (decide (32 ≤ p.count)) [] >>= fun _ =>
  Core.req (decide (i ≤ wsub p.count 32)) [] >>= fun _ => replyWord p.data (wadd p.at_ i)

def bytes32 (p : ReplyPlace (.fixedBytes 32)) : Tx Bytes32 := replyWord p.data p.at_ >>= fun x => pure ⟨x.val,x.bound⟩

def address (p : ReplyPlace .address) : Tx Address := replyWord p.data p.at_ >>= fun x =>
  Core.req (decide (x.val ≤ 2^160-1)) [] >>= fun _ => pure (Address.ofWord x.val)

def bool (p : ReplyPlace .bool) : Tx Bool := replyWord p.data p.at_ >>= fun x =>
  Core.req (decide (x.val ≤ 1)) [] >>= fun _ => pure (decide (x.val = 1))

def uint {bits : Nat} (p : ReplyPlace (.uint bits)) : Tx U256 := replyWord p.data p.at_ >>= fun x =>
  Core.req (decide (x.val ≤ 2^bits-1)) [] >>= fun _ => pure x

def int {bits : Nat} (p : ReplyPlace (.int bits)) : Tx (IntN bits) := replyWord p.data p.at_ >>= fun x =>
  Core.req (decide (wadd (2^(bits-1)) x.val ≤ 2^bits-1)) [] >>= fun _ => pure ⟨x.val,x.bound⟩

end ReplyPlace
end Tarn.Tx
