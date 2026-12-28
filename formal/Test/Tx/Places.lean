/- Places of nested ABI types: what `abi_struct!` and `tx_dispatch` write for
   them without the macros, what is refused, and what a method reads of a call
   that Solidity encodes. -/
import Tarn.Tx.Dispatch
import Tarn.Proof.AbiPlace

namespace PlacesTest
open Tarn hiding dispatch
open Tarn.Tx Surface SolidityABI

abi_struct! Leg { token : Address, amount : U256, open_ : Bool }
abi_struct! Order { maker : Address, legs : CallArray Leg, fees : CallArray U256, note : CallBytes, fee : Leg, tick : I24, kind : U8, salt : Bytes32 }
abi_struct! Signed { order : Order, signature : CallBytes, takers : CallArray Address, keys : CallArray Bytes32, more : CallArray Order, total : U256 }

/-! ### What the macros give -/

example : Leg.abi = [.address,.uint 256,.bool] := rfl
example : Order.abi = [.address,.dynArray (.tuple Leg.abi),.dynArray (.uint 256),.bytes,.tuple Leg.abi,.int 24,.uint 8,.fixedBytes 32] := rfl
example : Signed.abi = [.tuple Order.abi,.bytes,.dynArray .address,.dynArray (.fixedBytes 32),.dynArray (.tuple Order.abi),.uint 256] := rfl
example : Order = Place (.tuple Order.abi) := rfl

example (l : Leg) : l = ⟨l.token,l.amount,l.open_⟩ := rfl
example (p : Place (.tuple Leg.abi)) : Leg.token.getAt p = p.member 0 >>= Place.address := rfl
example (p : Place (.tuple Leg.abi)) : Leg.amount.getAt p = p.member 1 >>= Place.uint256 := rfl
example (p : Place (.tuple Leg.abi)) : Leg.open_.getAt p = p.member 2 >>= Place.bool := rfl

example (o : Order) : o.maker = Place.member o 0 >>= Place.address := rfl
example (o : Order) : o.legs = (Place.member o 1 : View (Places Leg.abi)) := rfl
example (o : Order) : o.fees = Place.member o 2 >>= Place.list.uint256 := rfl
example (o : Order) : o.note = Place.member o 3 >>= Place.bytes := rfl
example (o : Order) : o.fee = (Place.member o 4 : View (Place (.tuple Leg.abi))) := rfl
example (o : Order) : o.tick = Place.member o 5 >>= Place.int := rfl
example (o : Order) : o.kind = Place.member o 6 >>= Place.uint := rfl
example (o : Order) : o.salt = Place.member o 7 >>= Place.bytes32 := rfl
example (s : Signed) : s.order = (Place.member s 0 : View Order) := rfl
example (s : Signed) : s.takers = Place.member s 2 >>= Place.list.address := rfl
example (s : Signed) : s.keys = Place.member s 3 >>= Place.list.bytes32 := rfl
example (s : Signed) : s.more = (Place.member s 4 : View (Places Order.abi)) := rfl

-- The words of a head: a struct of words has one for each, all else has one.
example : headsWords Leg.abi = 3 ∧ headsWords Order.abi = 10 ∧ headsWords Signed.abi = 6 := by decide +kernel
example : headWords (.tuple Leg.abi) = 3 ∧ headWords (.tuple Order.abi) = 1 := by decide +kernel
example : dynamic (.tuple Leg.abi) = false ∧ dynamic (.tuple Order.abi) = true := ⟨rfl,rfl⟩

@[external "total((address,(address,uint256,bool)[],uint256[],bytes,(address,uint256,bool),int24,uint8,bytes32),uint256)(uint256)"]
def total (order : Order) (i : U256) : View U256 := do
  let leg ← (← order.legs).item i.val
  Leg.amount.getAt leg

@[external "first((address,uint256,bool)[])(address)"]
def first (legs : Places Leg.abi) : View Address := do Leg.token.getAt (← legs.item 0)

tx_dispatch table [total, first]

example : table.methods.map (·.params) = [[.tuple Order.abi 1 true,.uint256],[.tail (some (.tuple Leg.abi)) false]] := rfl

-- A handler has the place of its argument, whole, before it runs.
example : table.methods = [
    External.method 0x270d519d false [.tuple Order.abi,.word] fun xs =>
      (Place.struct xs.1).toTx >>= fun order => (total order xs.2.1).toTx >>= fun x => pure [x.val],
    External.method 0x2c0b2997 false [.array (.tuple Leg.abi)] fun xs =>
      (Place.array xs.1).toTx >>= fun legs => (first legs).toTx >>= fun x => pure [x.val]] := rfl

/-- info: 'PlacesTest.table.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms table.stdCore

/-! ### What is refused -/

-- A length of 2^64 or more, an index past the end and a type that `Place` does
-- not read.
example (t : AbiType) (x : Nat × Nat) (h : ¬ x.2 < 2^64) (cd own) :
    (Place.sized x : View (Place t)) cd own = .error [] := by
  unfold Place.sized View.need; rw [decide_eq_false h]; rfl
example (p : Place (.dynArray .address)) (i : Nat) (h : ¬ i < p.count) (cd own) : p.item i cd own = .error [] := by
  unfold Place.item View.need; rw [decide_eq_false h]; rfl
example (base slot words cd own) : Place.part base slot words .string cd own = .error [] := rfl

/-- error: PlacesTest.Order is a place in the calldata, which an event, an error and a call do not write -/
#guard_msgs in event! Placed (order : Order)

@[external "wrong((address,uint256,bool)[])"]
def wrong (orders : Places Order.abi) : Tx Unit := Core.req (orders.count ≠ 0) []
/-- error: the signature has (address,uint256,bool)[], and Places Order.abi is no place of one -/
#guard_msgs in tx_dispatch wrongs [wrong]

@[external "unknown((string,uint256))"]
def unknown (order : Order) : Tx Unit := Core.req (order.at_ ≠ 0) []
/-- error: the signature has (string,uint256), and Order is no place of one -/
#guard_msgs in tx_dispatch unknowns [unknown]

/-! ### A call as Solidity encodes it -/

/-- `total` of an order gives the amount of leg `i`. -/
theorem total_eq {α : Type} {m : ABI.MethodOf α} (params : m.params = [.tuple Order.abi 1 true,.uint256])
    {vs legs : List AbiValue} {maker fees note fee tick kind salt token open_ : AbiValue} {amount : Nat} {i : U256}
    (ok : ABI.Canonical m [.seq vs,.num i.val]) (order : vs = [maker,.seq legs,fees,note,fee,tick,kind,salt])
    (leg : legs[i.val]? = some (.seq [token,.num amount,open_]))
    {cd : TxCall} (own : Own) (chain : Chain) (short : dataSize cd.toCall < 2^64) (e : cd.toCall = m.input chain [.seq vs,.num i.val]) :
    ∃ x, (Place.struct (ts := Order.abi) 68 >>= fun o => total o i) cd own = .ok x ∧ x.val = amount := by
  have h := Place.given ok chain 0 e
  rw [params] at h
  have h := h.1
  change Place.Holds cd (.tuple Order.abi) (.seq vs) ⟨68,0⟩ at h
  subst order
  obtain ⟨_,p,a,read,h1⟩ := Place.member_ok (own := own) (k := 1) h (by decide) short rfl
  cases a
  obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp leg
  obtain ⟨_,q,a,item,h2⟩ := Place.item_ok (own := own) h1 inside short rfl
  cases leg.symm.trans a
  obtain ⟨_,r,a,amount_,h3⟩ := Place.member_ok (own := own) (k := 1) h2 (by decide) short rfl
  cases a
  obtain ⟨x,lt,a,word⟩ := Place.uint256_ok (own := own) h3
  cases a
  refine ⟨⟨amount,lt⟩,(Place.bind_ok (Place.struct_ok h)).trans ?_,rfl⟩
  exact (Place.bind_ok read).trans ((Place.bind_ok item).trans ((Place.bind_ok amount_).trans word))

/-- info: 'PlacesTest.total_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms total_eq

end PlacesTest
