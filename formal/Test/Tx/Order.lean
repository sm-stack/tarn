/- Tables whose last method goes two ways, by an `if` or in a loop, in another
   order than the source's. Such a method has no mark of its own in the flow,
   since each of its ways has one. The others are here to compare. Then tables
   with a method whose selector is 0, whole and split. What compiles is in
   tests/hybrid. -/
import Tarn
import Tarn.Tx.Asking
import Tarn.Tx.Splitting

open Tarn hiding dispatch
open Tarn.Tx

storage! OrderTest { held : Mapping U256 U256 }

namespace Test.Tx.Order
open Tarn.Tx.DAG Tarn.Tx.DAG.Asking

def held (at_ : U256) : Tx U256 := OrderTest.held.get at_

def put (at_ value : U256) : Tx Unit := OrderTest.held.set at_ value

/-- Two ways that both return. -/
def either (x : U256) : Tx U256 := do
  if x < 9 then OrderTest.held.get x else return x

/-- A loop with a way out and an `if` before it. -/
def walk (x n : U256) : Tx U256 := tarn_do
  if x = 0 then return n
  let mut x := x
  for i in [0:n.val] do
    if x = (Word256.ofNat i : U256) then break
    x ← OrderTest.held.get x
  return x

/-- A loop and one way after it. -/
def turns (x n : U256) : Tx U256 := tarn_do
  let mut x := x
  for _ in [0:n.val] do
    x ← OrderTest.held.get x
  return x

/-- A check, which is no way of its own. -/
def checked (x : U256) : Tx U256 := do
  Core.req (decide (x.val < 9)) []
  OrderTest.held.get x

contract ofEither [held "held(uint256)(uint256)", put "put(uint256,uint256)()", either "either(uint256)(uint256)"]
contract ofWalk [held "held(uint256)(uint256)", put "put(uint256,uint256)()", walk "walk(uint256,uint256)(uint256)"]
contract ofTurns [held "held(uint256)(uint256)", put "put(uint256,uint256)()", turns "turns(uint256,uint256)(uint256)"]
contract ofChecked [held "held(uint256)(uint256)", put "put(uint256,uint256)()", checked "checked(uint256)(uint256)"]
-- The same method with others after it.
contract inside [held "held(uint256)(uint256)", either "either(uint256)(uint256)", put "put(uint256,uint256)()"]

/-- The arms of the table in the order `t`, each of which `same` takes. -/
private def arms (body : Arms) (t : Asks) : Except String Nat := do
  let (a,g) ← lowerMany body
  let r ← arrange a g false 3 t
  r.holds a
  return r.moves.length

/-- The last one first, and halves with it in either. -/
private def orders (sels : List Nat) : List Asks :=
  let above (m : Nat) := (List.range 3).filter fun i => sels.getD m 0 ≤ sels.getD i 0
  let below (m : Nat) := (List.range 3).filter fun i => sels.getD i 0 < sels.getD m 0
  let all (ms : List Nat) := ms.foldr .first .miss
  all [2,1,0] :: ([0,1,2].filter fun m => !(below m).isEmpty).map fun m => .fork (sels.getD m 0) (all (below m)) (all (above m))

private def taken (body : Arms) : Bool := match lowerMany body with
  | .error _ => false
  | .ok (a,_) => match selectors a false 3 with
    | .error _ => false
    | .ok sels => (orders sels).length == 3 && (orders sels).all fun t => (arms body t).toOption.isSome

#guard taken ofEither.ap
#guard taken ofWalk.ap
#guard taken ofTurns.ap
#guard taken ofChecked.ap
#guard taken inside.ap

/-- How many blocks there are to name in the source and in another order. -/
private def names (body : Arms) : Option (Nat × Nat) := do
  let (a,g) ← (lowerMany body).toOption
  let r ← (arrange a g false 3 (.first 2 (.first 1 (.first 0 .miss)))).toOption
  return (a.body.methods.length,r.entry.body.methods.length)
#guard names ofEither.ap == some (4,5)
#guard names ofTurns.ap == some (3,3)
#guard names inside.ap == some (5,5)

/-- An order without the last method is refused, and so is a table of more. -/
private def says (x : Except String Nat) : String := match x with | .ok n => toString n | .error e => e
#guard says (arms ofEither.ap (.first 1 (.first 0 .miss))) == "the order is not of the same methods"
#guard says (arms ofWalk.ap (.first 1 (.first 0 .miss))) == "the order is not of the same methods"

/-! ### The selector 0

The test of it is an `iszero`, as the one before `receive` is. -/

def zero : Tx U256 := OrderTest.held.get 0

/-- The same selector, and a loop. -/
def zeroTurns : Tx Unit := tarn_do
  let n ← OrderTest.held.get 0
  for i in [0:n.val] do
    OrderTest.held.set (Word256.ofNat i) 0

/-- A loop behind a test of another word against 0. -/
def filled : Tx Unit := tarn_do
  let n ← OrderTest.held.get 1
  if n = 0 then return
  for i in [0:n.val] do
    OrderTest.held.set (Word256.ofNat i) 1

contract zeroFirst [zero "wycpnbqcyf()(uint256)", held "held(uint256)(uint256)", put "put(uint256,uint256)()"]
contract zeroInside [held "held(uint256)(uint256)", zero "wycpnbqcyf()(uint256)", put "put(uint256,uint256)()"]
contract zeroLast [held "held(uint256)(uint256)", put "put(uint256,uint256)()", zero "wycpnbqcyf()(uint256)"]
contract zeroLoop [held "held(uint256)(uint256)", zeroTurns "wycpnbqcyf()()", put "put(uint256,uint256)()"]
contract zeroDoor [held "held(uint256)(uint256)", zero "wycpnbqcyf()(uint256)", put "put(uint256,uint256)()"] receive filled
contract zeroNext [zero "wycpnbqcyf()(uint256)", held "held(uint256)(uint256)", put "put(uint256,uint256)()"] receive filled
contract zeroBehind [zero "wycpnbqcyf()(uint256)", held "held(uint256)(uint256)", put "put(uint256,uint256)()"] fallback filled

#guard taken zeroFirst.ap
#guard taken zeroInside.ap
#guard taken zeroLast.ap
#guard taken zeroLoop.ap
#guard taken zeroBehind.ap

/-- The selectors that are read, and the methods that have a loop. -/
private def told (body : Arms) (first : Bool) : Option (List Nat × List (Option Nat)) := do
  let (a,_) ← (lowerMany body).toOption
  return (← (selectors a first 3).toOption,looped a)
#guard (told zeroInside.ap false).any fun x => x.1[1]? == some 0 && x.2 == []
#guard (told zeroLoop.ap false).any fun x => x.1[1]? == some 0 && x.2 == [some 0]
-- That of `receive` and that of the fallback are in no method.
#guard (told zeroDoor.ap true).any fun x => x.1[1]? == some 0 && x.2 == [none]
#guard (told zeroNext.ap true).any fun x => x.1[0]? == some 0 && x.2 == [none]
#guard (told zeroBehind.ap false).any fun x => x.1[0]? == some 0 && x.2 == [none]

/-- The table as a router that sends method `m` on, and a facet that has it. -/
private def cut (body : Arms) (first : Bool) (m : Nat) : Except String Unit := do
  let (a,g) ← lowerMany body
  let some s := (← selectors a first 3)[m]? | throw "no such method"
  let (r,o) ← Split.router a g first 3 (.first 2 (.first 0 (.first 1 .miss))) fun i => if i == m then some 0x1000 else none
  r.routes o a [(0x1000,[s])]
  let (r,o) ← Split.facet a g first 3 (.first m .miss) 100 0
  r.serves o a first 100 0

/-- Whichever method leaves. -/
private def cuts (body : Arms) (first : Bool) : Bool := (List.range 3).all fun m => (cut body first m).toOption.isSome
#guard cuts zeroFirst.ap false
#guard cuts zeroInside.ap false
#guard cuts zeroLast.ap false
#guard cuts zeroLoop.ap false
#guard cuts zeroDoor.ap true
#guard cuts zeroNext.ap true
#guard cuts zeroBehind.ap false

end Test.Tx.Order
