/- Methods whose paths meet again before their end. With `join_after = 0` in
   Tarn.toml each `if` that is not the end of its method becomes one join, and
   what follows is compiled once. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

namespace Join

/-- No word leaves the `if`. -/
@[external "mark(uint256,uint256)(uint256)"]
def mark (x y : U256) : Tx (List Nat) := do
  if x < y then sstore 0 x.val else sstore 1 y.val
  sstore 2 (← sload 0)
  return [x.val]

/-- One side has nothing to do. -/
@[external "most(uint256,uint256)(uint256)"]
def most (x y : U256) : Tx (List Nat) := do
  let mut a := x
  if x < y then
    sstore 3 y.val
    a := y
  sstore 0 a.val
  return [a.val]

/-- Two words, and one side can revert. -/
@[external "pair(uint256,uint256)(uint256,uint256)"]
def pair (x y : U256) : Tx (List Nat) := do
  let mut a := x
  let mut b := y
  if x < y then
    let s ← a + b
    a := s
    b := x
  else
    let s ← b + (1 : U256)
    b := s
  sstore 0 a.val
  sstore 1 b.val
  return [a.val, b.val]

/-- The callee can run this contract again: what follows reads the slots
    after the call, and no reply. -/
@[external "pay(address,uint256)(uint256)"]
def pay (to : Address) (amount : U256) : Tx (List Nat) := do
  let count ← sload 0
  let mut kind := (1 : U256)
  if amount ≠ 0 then
    let r ← Tx.call to.val amount.val (W - 1) []
    succeed r
    kind := 2
  sstore 0 kind.val
  let now ← sload 1
  return [count, now]

/-- The call comes first, and both sides use its reply. -/
@[external "ask(address,uint256)(uint256)"]
def ask (to : Address) (x : U256) : Tx (List Nat) := do
  let r ← Tx.call to.val 0 (W - 1) (callData 0x3fa4f245 [])
  succeed r
  let word ← replyWord r.2 0
  let mut a := x
  if x < 9 then
    sstore 4 word.val
    a := word
  else
    sstore 2 word.val
  sstore 3 a.val
  return [a.val, word.val]

/-- A join in the side of another, a side with a way out, and a flag. -/
@[external "deep(uint256,uint256)(uint256,uint256)"]
def deep (x y : U256) : Tx (List Nat) := do
  let mut a := x
  let mut b := y
  let mut f : Bool := true
  if x ≠ 0 then
    if x < 9 then sstore 2 x.val else sstore 3 x.val
    Core.req (y ≠ 7) []
    if y = 8 then return [y.val, 0]
    sstore 5 6
    a := y
  if a < y then
    let s : U256 ← a + b
    a := s
    b := x
    f := false
  sstore 0 a.val
  sstore 1 b.val
  sstore 2 (boolWord f)
  return [a.val, b.val]

/-- A join in the turn of a loop, and one after it. -/
@[external "around(uint256,uint256)(uint256)"]
def around (x y : U256) : Tx (List Nat) := do
  let mut a := x
  for i in [0:4] do
    if x < y then
      a := y
      sstore i 7
    else
      sstore i a.val
    sstore 9 1
    sstore 10 a.val
  if a < 5 then sstore 11 1 else sstore 12 x.val
  sstore 13 a.val
  return [a.val]

/-- A loop in one side. -/
@[external "side(uint256,uint256)(uint256)"]
def side (x y : U256) : Tx (List Nat) := do
  let mut a := x
  if x < y then
    for i in [0:3] do
      let s ← a + y
      a := s
      sstore i a.val
  sstore 13 a.val
  sstore 14 y.val
  return [a.val]

/-- A signed word, which one side negates. That reverts for the least one. -/
@[external "minus(bool)(int128)"]
def minus (back : Bool) : Tx (List Nat) := do
  let x : I128 := .ofWord (← sload 0)
  let x : I128 ← if back then x.neg else pure x
  sstore 1 x.val
  return [x.val]

end Join

open Join

tx_dispatch dispatch [mark, most, pair, pay, ask, deep, around, side, minus]

