import Tarn
/- What a first contract writes without being told: checked `*`, `/` and `%`
   in each kind of method, helpers of the same file without `tx_inline`, and
   no `set_option`. Below that what the frontend refuses, by its message and
   its place. The code of such sources is run in tests/checked. -/
import Test.Tx.Conditions

namespace Frontend
open Tarn hiding dispatch
open Tarn.Tx

storage! Shop { price : U256, owner : Address }

def LIMIT : U256 := 1000

def total (count : U256) : Tx U256 := tarn_do
  let price ← Shop.price.get
  let all ← price * count
  return all

/-- A helper of a helper. -/
def capped (count : U256) : Tx U256 := tarn_do
  let all ← total count
  Core.req (all ≤ LIMIT) []
  return all

def buy (count : U256) : Tx U256 := tarn_do
  let all ← capped count
  let fee ← all / (100 : U256)
  let rest ← all % count
  let sum ← fee + rest
  return sum

def each (count : U256) : View U256 := tarn_do
  let price ← Shop.price.get
  let one ← price / count
  return one

def left (count : U256) : Query U256 := tarn_do
  let price ← Shop.price.get
  let rest ← price % count
  Core.req (rest < LIMIT) []
  let twice ← (2 : U256) * rest
  return twice

contract dispatch [buy "buy(uint256)(uint256)", each "each(uint256)(uint256)", left "left(uint256)(uint256)"]

/-- info: 'Frontend.dispatch.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dispatch.stdCore

/-! ### Options -/

open Lean Elab Command in
/-- The two limits. -/
private def limits : CommandElabM (Nat × Nat) :=
  return (maxRecDepth.get (← getOptions),Lean.maxHeartbeats.get (← getOptions))

-- `contract` above left the file as it was.
#eval show Lean.Elab.Command.CommandElabM Unit from do
  unless (← limits) == (512,200000) do throwError "the limits of the file are {← limits}"

-- Inside a command they are raised, and never below what the file has.
/-- info: (16000, 4000000) -/
#guard_msgs in #eval Read.withRoom limits
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- info: (20000, 0) -/
#guard_msgs in #eval Read.withRoom limits

/-! ### What is refused -/

def again : Nat → U256 → Tx U256
  | 0, x => pure x
  | n+1, x => again n x

def loop : Tx U256 := again 3 5

-- The error stands at the method in the table.
/--
@ +1:49...53
error: again (this file:72) calls itself, and an action cannot. Write it as a loop: `for i in [0:n] do`.
-/
#guard_msgs (positions := true) in
contract looping [each "each(uint256)(uint256)", loop "loop()(uint256)"]

def bump (x : U256) : Tx U256 := Conditions.next x

-- Imported methods elaborate both directly and after an explicit inline request.
contract closed [each "each(uint256)(uint256)", bump "bump(uint256)(uint256)"]

tx_inline Conditions.next
contract opened [each "each(uint256)(uint256)", bump "bump(uint256)(uint256)"]

/-- error: two parameters are called who -/
#guard_msgs in event! Paid (indexed who : Address) (who : U256)

/-- error: two parameters are called who -/
#guard_msgs in error! Unpaid (who : Address) (who : U256)

-- A parameter may have the name of something the macro uses.
event! Named (indexed topic : Address) (sel : U256) (from : U256)

/-- `known` of src/project/TxProbe.lean, which writes these names plainly since
    it does not import what they name. One that is renamed fails here. -/
def known : List Lean.Name := [``Tarn.Tx.External.route, ``Tarn.Tx.External.dispatch, ``Tarn.Tx.External.method,
  ``Tarn.Tx.External.unpaid, ``Tarn.ABI.dispatch, ``Tarn.Tx.callData, ``Tarn.Tx.logWords, ``Tarn.Tx.View, ``Tarn.Tx.Query,
  ``Tarn.Address, ``Tarn.U256, ``Tarn.Bytes32, ``Tarn.IntN, ``Tarn.Core.req,
  ``Tarn.Tx.Place, ``Tarn.Tx.Places, ``Tarn.Tx.Place.member, ``SolidityABI.AbiType.tuple, ``SolidityABI.AbiType.dynArray]

/-! ### Structs of the ABI -/

abi_struct! Order { maker : Address, amount : U256, id : Bytes32, open_ : Bool }

/-- error: a member of abi_struct! is Address, Bool, Bytes32, U8 through U256, I8 through I256, CallBytes, an abi_struct! or a CallArray of Address, U256, Bytes32 or an abi_struct!, not CallArray Bool -/
#guard_msgs (whitespace := lax) in abi_struct! Batch { maker : Address, flags : CallArray Bool }

/-- error: a struct has a member -/
#guard_msgs in abi_struct! Nothing {}

/-- error: an indexed parameter is a word and no struct, no bytes and no array -/
#guard_msgs in event! Placed (indexed order : Order)

-- The signature is inferred, and a member is used as any argument is.
def fill (order : Order) (amount : U256) : Tx U256 := do
  Core.req order.open_ []
  Core.req (order.maker == Address.ofWord (← caller)) []
  order.amount - amount

def quote_ (order : Order) : View U256 := pure order.amount

contract orders [fill, quote_ "price((address,uint256,bytes32,bool))(uint256)"]

/-- info: 'Frontend.orders.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms orders.stdCore

-- A signature with other members names another method.
def swapped (order : Order) : View U256 := pure order.amount

/--
@ +1:16...23
error: the signature has (uint256,address,bytes32,bool) where Order is (address,uint256,bytes32,bool)
-/
#guard_msgs (positions := true) in
contract wrong [swapped "swapped((uint256,address,bytes32,bool))(uint256)"]

structure Plain where
  amount : U256

def plain (x : Plain) : View U256 := pure x.amount

/-- error: the argument of ABI type (uint256) is a struct of `abi_struct!`, not Plain -/
#guard_msgs in
contract unknown [plain "plain((uint256))(uint256)"]

/-! ### Bytes -/

-- Two of them, a word between, and each sent on with other words before it.
def both (x : CallBytes) (who : Address) (y : CallBytes) : Tx (List Nat) := do
  let first ← Tx.forward 1 [] x
  succeed (← Tx.call who.val 0 (← gas) first)
  let second ← Tx.forward 2 [x.len, who.val] y
  succeed (← Tx.static who.val (← gas) second)
  return [wadd x.len y.len]

contract bytesTable [both "both(bytes,address,bytes)(uint256)"]

/-- info: 'Frontend.bytesTable.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bytesTable.stdCore

-- A method gets no array and no bytes of 2^64 elements or more. Its table says so.
example {α : Type} (x : Nat × Nat) (cd : TxCall) (s : Own) :
    (External.sized x : View (CallArray α)) cd s = if x.2 < 2^64 then .ok ⟨x.1,x.2⟩ else .error [] := by
  unfold External.sized View.need
  by_cases h : x.2 < 2^64 <;> simp only [h,decide_true,decide_false,ite_true,ite_false] <;> rfl

def size (x : CallBytes) (who : CallArray Address) : View (List Nat) := pure [wadd x.len who.len]

contract sizes [size "size(bytes,address[])(uint256)"]

example : sizes.methods = [External.method 0xc33ed81c false [.bytes,.addrs] fun xs =>
    (External.sized xs.1).toTx >>= fun x => (External.sized xs.2.1).toTx >>= fun who => (size x who).toTx] := rfl

example (cd : TxCall) (s : Own) (b : CallBytes) (short : b.len < 2^64) :
    Tx.forward 1 [7] b cd s =
      .pure (callData 1 [7,64,b.len] ++ bytesAt cd.data b.off b.len ++ Tx.padding b.len) s := by
  simp [Tx.forward,Tx.packed,Core.req,short]

/--
error: failed to synthesize instance of type class
  Element Tx.Byte

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
def noItem (x : CallBytes) : Tx Unit := do
  let _ ← x.item 0

/-- error: Application type mismatch -/
#guard_msgs (substring := true) in
def notLast (x : CallBytes) (n : U256) : Tx (List Nat) := Tx.forward 1 [x] n

-- Nothing comes after the bytes.
def more (who : Address) (x : CallBytes) : Tx (List Nat) := do
  let input ← Tx.forward 1 [] x
  succeed (← Tx.call who.val 0 (← gas) (input ++ wordsBytes [1]))
  return []

/--
error: what `Tx.forward` gives is the whole input of a call. `encoded` lays out any number of `bytes`
-/
#guard_msgs in contract after [more "more(address,bytes)()"]

def born (x : CallBytes) : Tx (List Nat) := do
  let input ← Tx.forward 1 [] x
  return [(← Tx.create 0 none input).1]

/-- error: what Tx.forward gives is the input of a call and no initcode -/
#guard_msgs in contract births [born "born(bytes)(uint256)"]

/-! ### Structs in storage -/

struct! Loan { assets : U128, shares : U128, rate : U256, open_ : Bool, borrower : Address }
storage! Desk { owner : Address, loan : Mapping Bytes32 Loan, held : Mapping Bytes32 (Mapping Address Loan) }

-- Each field by its path, with a literal of seven digits on the right of a
-- checked sum. The proof of the read must not go through its units.
def lend (id : Bytes32) (x : U256) : Tx U256 := do
  let loan ← Desk.loan.at id
  let shares ← Loan.shares.getAt loan
  let more ← (← x * (← shares + (1000000 : U256))) / (← (← Loan.assets.getAt loan) + (1 : U256))
  Loan.shares.setAt loan (← shares + more)
  Desk.loan.open_.set id true
  Desk.held.borrower.set id (Address.ofWord (← caller)) (← Loan.borrower.getAt loan)
  return more

def rate (id : Bytes32) (who : Address) : View U256 := Desk.held.rate.get id who

contract desk [lend "lend(bytes32,uint256)(uint256)", rate "rate(bytes32,address)(uint256)"]

/-- info: 'Frontend.desk.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms desk.stdCore

-- The slots are those of the declaration, from the hash on.
example (base : Nat) : (Loan.assets base, Loan.shares base, Loan.rate base, Loan.open_ base, Loan.borrower base) =
    (base, base, wadd base 1, wadd base 2, wadd base 2) := rfl

/-- error: give a field of struct! the type Bool, Address, Bytes32, U8 through U256 or I8 through I256, not mapping(address=>uint256) -/
#guard_msgs in struct! Nested { inner : Mapping Address U256 }

/-- error: give a field of struct! the type Bool, Address, Bytes32, U8 through U256 or I8 through I256, not struct Frontend.Loan -/
#guard_msgs in struct! Outer { inner : Loan }

/-- error: give the struct a field -/
#guard_msgs in struct! Empty_ {}

/-- error: declare the struct Frontend.Loan inside a Mapping or a Vector, as in Mapping Bytes32 Frontend.Loan -/
#guard_msgs in storage! Direct { loan : Loan }

/-- error: declare Frontend.Order with struct! to keep it in storage: abi_struct! is for arguments, events and errors -/
#guard_msgs in storage! Orders { order : Mapping Bytes32 Order }

/-- error: declare Frontend.Loan with abi_struct! to use it here: struct! is for storage -/
#guard_msgs in event! Lent (loan : Loan)

-- A handle names its struct: a slot is none, and neither is another struct's.
/--
error: Application type mismatch: The argument
  slot
has type
  Nat
but is expected to have type
  At Loan
in the application
  Loan.rate.getAt slot
-/
#guard_msgs in def raw (slot : Nat) : View U256 := Loan.rate.getAt slot

struct! Offer { rate : U256 }
/--
error: Application type mismatch: The argument
  offer
has type
  At Offer
but is expected to have type
  At Loan
in the application
  Loan.rate.getAt offer
-/
#guard_msgs in def other (offer : At Offer) : View U256 := Loan.rate.getAt offer

/-! ### Methods of other contracts -/

interface! IDesk {
  "move(address,uint256)(bool)" (to : Address) (amount : U256) : Bool
  "take((address,uint256,bytes32,bool),uint128,bytes)(address)" (order : Order) (size : U128) (data : CallBytes) : Address
  "poke()()" : Unit
  "price(bytes32)(uint64)" view (id : Bytes32) : U64
  "keeper()(address)" view : Address
}

-- `from` is a token of Lean, and a name here as in Solidity.
interface! IToken {
  "transfer(address,uint256)(bool)" (to : Address) (amount : U256) : Bool
  "transferFrom(address,address,uint256)(bool)" (from : Address) (to : Address) (amount : U256) : Bool
}
#guard IToken.transfer.selector == 0xa9059cbb && IToken.transferFrom.selector == 0x23b872dd

def drive (desk : Address) (order : Order) (data : CallBytes) : Tx U256 := do
  let price ← IDesk.price desk order.id
  Core.req (← IDesk.move desk order.maker price) []
  let who ← IDesk.take desk order price data
  IDesk.poke who
  IDesk.move.tryCall desk who price (fun ok => do Core.req ok []; return price) (fun _ => return 0)

def ask (desk : Address) : Query U256 := do
  let keeper ← IDesk.keeper desk
  IDesk.price keeper ⟨7,by decide⟩

contract driver [drive "drive(address,(address,uint256,bytes32,bool),bytes)(uint256)", ask "ask(address)(uint256)"]

/-- info: 'Frontend.driver.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms driver.stdCore

/-- A stub is the call as one writes it by hand, with the selector computed. -/
example (desk to : Address) (amount : U256) : IDesk.move desk to amount = (do
    let left ← gas
    let r ← Tx.call desk.val 0 left (callData IDesk.move.selector [to.val,amount.val])
    succeed r
    Core.req (decide (32 ≤ (← replySize r.2))) []
    let w ← replyWord r.2 0
    Core.req (decide (w.val ≤ 1)) []
    return decide (w.val = 1)) := rfl

/-- One with `view` sends the constant for all the gas that the rule for a
    STATICCALL asks for: with `gas` there it would have no code. -/
example (desk : Address) (id : Bytes32) : IDesk.price desk id = (do
    let r ← Query.static desk.val (W - 2) (callData IDesk.price.selector [id.val])
    Query.succeed r
    Core.req (decide (32 ≤ (← Query.replySize r.2))) []
    let w ← Query.replyWord r.2 0
    Core.req (decide (w.val ≤ 2^64-1)) []
    return w) := rfl

/-- error: the parameters and the answer are those of move(address,uint256)(bool), not of move(address,uint128)(bool) -/
#guard_msgs in interface! IWrong { "move(address,uint128)(bool)" (to : Address) (amount : U256) : Bool }

/-- error: the parameters and the answer are those of move(address)(), not of move(address)(bool) -/
#guard_msgs in interface! INone { "move(address)(bool)" (to : Address) : Unit }

/-- error: two parameters are called callee -/
#guard_msgs in interface! ICallee { "f(address)()" (callee : Address) : Unit }

/-- error: the parameters and the answer are those of f()((address,uint256,bytes32,bool)), not of f()(uint256) -/
#guard_msgs in interface! IStruct { "f()(uint256)" : Order }

/-! ### A place in a reply that another call replaced -/

interface! IShelf { "order(uint256)((address,uint256,bytes32,bool))" view (id : U256) : Order }

def stale (shelf : Address) : Tx U256 := do
  let first ← IShelf.order shelf ⟨1,by decide⟩
  let _ ← IShelf.order shelf ⟨2,by decide⟩
  Order.amount.ofReply first
/-- error: a reply is read after another call replaced it -/
#guard_msgs in contract stales [stale "stale(address)(uint256)"]

/-! ### A struct in a call that Solidity encodes -/

def twice (first : Order) (sell : Bool) (second : Order) : Tx U256 := do
  Core.req sell []
  first.amount - second.amount

contract pairs [quote_ "price((address,uint256,bytes32,bool))(uint256)", twice "both((address,uint256,bytes32,bool),bool,(address,uint256,bytes32,bool))(uint256)"]
-- There is no code here, so its theorem stands on what is never given.
class Never : Prop where
  no : False
section
set_option linter.unusedSectionVars false
variable [Never]
def code : List Nat := []
theorem bytecode (cd : TxCall) (pre : Own) : Runs cd pre code (pairs cd pre) := Never.no.elim
tx_encoded_call pairs code

open SolidityABI in
/-- One lemma for the method with structs, whatever stands around them. -/
example (a b : List AbiValue) (sell : AbiValue) (h : a.length = 4) (h' : b.length = 4) :
    let m := pairs.methods[1]'(by decide)
    encodeCall m.selector [.tuple [.address,.uint256,.bytes32,.bool],.bool,.tuple [.address,.uint256,.bytes32,.bool]]
        [.seq a,sell,.seq b] =
      encodeCall m.selector (m.params.map (·.toAbiType)) (a ++ sell :: b) :=
  encodeCall_twice a sell b h h'
end

/-- info: 'Frontend.encodeCall_twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms encodeCall_twice

/-! ### A table of all these arguments -/

abi_struct! Tick { index : I24, net : I128, gross : U128, open_ : Bool }
storage! Pool { tick : I24, net : I128, gross : U128, count : U256 }

def tickOf (shift : I24) : View I24 := do (← Pool.tick.get) + shift

def setTick (tick : Tick) : Tx Unit := do
  Core.req tick.open_ []
  Pool.tick.set tick.index
  Pool.net.set (← (← Pool.net.get) + tick.net)
  Pool.gross.set tick.gross

def tell (who : Address) (tick : Tick) (size : U256) (data : CallBytes) : Tx Unit := do
  let input ← Tx.forward 1 [tick.gross.val,size.val] data
  succeed (← Tx.call who.val 0 (← gas) input)

def scale (x : I256) (more : U256) : Query I256 := do
  Core.req (x < (0 : I256)) []
  x + (← more.toI256)

def grossOf : View U256 := do return (← Pool.gross.get)

def clear : Tx Unit := Pool.count.set 0

contract combined [tickOf, setTick "setTick((int24,int128,uint128,bool))()", tell "tell(address,(int24,int128,uint128,bool),uint64,bytes)", scale "scale(int256,uint8)(int256)", grossOf, clear]

/-- info: 'Frontend.combined.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms combined.stdCore

-- A calldata length is a Nat. Either argument of min may supply its word bound.
def hashPrefix (b : CallBytes) (limit : U256) : Tx Bytes32 := do
  let n := min b.len limit.val
  return Word256.ofNat (← Tx.precompileSlice .sha256 b.off (min limit.val n))

contract clipped [hashPrefix]

/-- info: 'Frontend.clipped.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms clipped.stdCore

-- A constructor has no method table to supply the custom error rule.
error! InvalidOwner (who : Address)

def construct (who : Address) : Tx Unit := do
  Core.req (who.val ≠ 0) (InvalidOwner who)
  Shop.owner.set who

tx_constructor deployShop := construct

/-- info: 'Frontend.deployShop.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deployShop.stdCore

end Frontend
