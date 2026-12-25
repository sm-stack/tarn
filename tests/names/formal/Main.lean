/- Words that a plain `let` names, slots that a method computes, and `throw`
   on either side of an `if`. Nothing here helps the reader: no
   `x / 1` that gives a word a name, no `set_option` and no `tx_inline`. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

namespace Names

error! Low (x : U256) (least : U256)
error! Closed

/-- A word of the wrapping arithmetic. -/
abbrev word (x : Nat) (bound : x < 2^256 := by exact Nat.mod_lt _ (by decide)) : U256 := ⟨x,bound⟩

/-- x * (x + 3) uses its argument twice. -/
def step (x : U256) : U256 := word (wmul x.val (wadd x.val 3))

/-! ### A `let` that is used more than once -/

/-- Written out at each use this has 2^16 products and not 16. -/
@[external "chain(uint256)(uint256)"]
def chain (x : U256) : Tx U256 := do
  let y := step x
  let y := step y
  let y := step y
  let y := step y
  let y := step y
  let y := step y
  let y := step y
  let y := step y
  let y := step y
  let y := step y
  let y := step y
  let y := step y
  let y := step y
  let y := step y
  let y := step y
  let y := step y
  return y

/-- Before an `if`, in one side of it and after both. -/
@[external "sides(uint256,uint256)(uint256)"]
def sides (x least : U256) : Tx U256 := do
  let y := step x
  let mut z := y
  if y < least then
    let u := step y
    let u := step u
    let u := step u
    let u := step u
    let u := step u
    let u := step u
    let u := step u
    let u := step u
    z := word (wadd u.val (wmul u.val y.val))
  else sstore 0 y.val
  let w := step z
  let w := step w
  let w := step w
  let w := step w
  let w := step w
  let w := step w
  let w := step w
  let w := step w
  sstore 1 w.val
  return word (wadd w.val y.val)

/-- In the body of a loop. -/
@[external "turns(uint256)(uint256)"]
def turns (n : U256) : Tx U256 := do
  let mut s : U256 := 1
  for i in [0:n.val] do
    let t := step s
    let t := step t
    let t := step t
    let t := step t
    let t := step t
    let t := step t
    let t := step t
    let t := step t
    let u := step (word (wadd t.val i))
    s := word (wmul u.val t.val)
  return s

/-- `step` as a helper that can revert: what it returns is no `let`. -/
def careful (x : U256) : Tx U256 := do
  Core.req (x ≠ 7) []
  return step x

@[external "returned(uint256)(uint256)"]
def returned (x : U256) : Tx U256 := do
  let y ← careful x
  let y ← careful y
  let y ← careful y
  let y ← careful y
  let y ← careful y
  let y ← careful y
  let y ← careful y
  let y ← careful y
  let y ← careful y
  let y ← careful y
  let y ← careful y
  let y ← careful y
  return y

/-- `Word256.ofNat` is no number and its bound: the name has to find one. -/
@[external "masked(uint256)(uint256)"]
def masked (x : U256) : Tx U256 := do
  let y : U256 := Word256.ofNat (wmul (wadd x.val 1) (wadd x.val 3))
  let y : U256 := Word256.ofNat (wadd y.val (wmul y.val y.val))
  let y : U256 := Word256.ofNat (wadd y.val (wmul y.val y.val))
  let y : U256 := Word256.ofNat (wadd y.val (wmul y.val y.val))
  let y : U256 := Word256.ofNat (wadd y.val (wmul y.val y.val))
  let y : U256 := Word256.ofNat (wadd y.val (wmul y.val y.val))
  let y : U256 := Word256.ofNat (wadd y.val (wmul y.val y.val))
  let z ← careful y
  return Word256.ofNat (wadd (wmul z.val z.val) y.val)

/-- In a `View`, beside a name for a word that has one and a constant. -/
@[external "seen(uint256)(uint256)"]
def seen (x : U256) : View U256 := do
  let same := x
  let one : U256 := 1
  let y := step same
  let y := step y
  let y := step y
  let y := step y
  let y := step y
  let y := step y
  let y := step y
  let y := step y
  let kept ← View.readSlot 1
  let z := word (wadd y.val kept.val)
  if z < y then return word (wmul z.val y.val)
  z + one

/-- Signed words, which are named by way of a U256. -/
@[external "signed(int256,uint256)(int256)"]
def signed (x : I256) (least : U256) : Tx I256 := do
  let twice : I256 := ⟨wadd x.val x.val,Nat.mod_lt _ (by decide)⟩
  let square : I256 := ⟨wmul twice.val (wadd twice.val 1),Nat.mod_lt _ (by decide)⟩
  if sltW square.val twice.val ≠ 0 then return twice
  sstore 5 square.val
  if square.val < least.val then return square
  return ⟨wadd square.val twice.val,Nat.mod_lt _ (by decide)⟩

/-- A `Bytes32`, named in the same way, and a short row of two. -/
@[external "digest(bytes32,uint256)(bytes32)"]
def digest (x : Bytes32) (least : U256) : Tx Bytes32 := do
  let y : Bytes32 := ⟨wadd x.val 1,Nat.mod_lt _ (by decide)⟩
  let z : Bytes32 := ⟨wmul y.val y.val,Nat.mod_lt _ (by decide)⟩
  if z.val < least.val then
    sstore 5 y.val
    return ⟨wadd z.val z.val,Nat.mod_lt _ (by decide)⟩
  return ⟨wadd z.val y.val,Nat.mod_lt _ (by decide)⟩

/-! ### One method twice, with names and without -/

/-- `square` is read on both sides, `sum` on one and `twice` by the error. -/
@[external "named(uint256,uint256)(uint256)"]
def named (x least : U256) : Tx U256 := do
  let square := word (wmul x.val x.val)
  let sum := word (wadd square.val least.val)
  let twice := word (wadd x.val x.val)
  if x < least then
    sstore 6 square.val
    return word (wmul sum.val sum.val)
  if x > 100 then throw (Low twice twice)
  return square

/-- `named` with each word written out where it is read. -/
@[external "written(uint256,uint256)(uint256)"]
def written (x least : U256) : Tx U256 := do
  if x < least then
    sstore 6 (wmul x.val x.val)
    return word (wmul (wadd (wmul x.val x.val) least.val) (wadd (wmul x.val x.val) least.val))
  if x > 100 then throw (Low (word (wadd x.val x.val)) (word (wadd x.val x.val)))
  return word (wmul x.val x.val)

/-! ### A slot that the method computes -/

/-- An array that starts at slot 100. -/
@[external "put(uint256,uint256)"]
def put (i x : U256) : Tx Unit := do
  let slot ← (100 : U256) + i
  sstore slot.val x.val

@[external "item(uint256)(uint256)"]
def item (i : U256) : Tx U256 := do
  let slot ← (100 : U256) + i
  readSlot slot.val

@[external "itemSeen(uint256)(uint256)"]
def itemSeen (i : U256) : View U256 := View.readSlot (wadd 100 i.val)

/-- `sload` and `sstore` of one computed slot. -/
@[external "bump(uint256)(uint256)"]
def bump (i : U256) : Tx (List Nat) := do
  let slot := word (wadd 100 i.val)
  let old ← sload slot.val
  sstore slot.val (wadd old 1)
  return [old]

/-- The same in transient storage: what it leaves is gone with the call. -/
@[external "brief(uint256,uint256)(uint256,uint256)"]
def brief (i x : U256) : Tx (List Nat) := do
  let slot := word (wadd 100 i.val)
  let before ← tload slot.val
  tstore slot.val x.val
  let after ← tload (wadd i.val 100)
  return [before, after]

/-- An entry of a mapping whose own slot is computed. -/
@[external "entry(uint256,uint256)(uint256)"]
def entry (i key : U256) : Tx (List Nat) := do
  let base := word (wadd 100 i.val)
  let slot ← mappingSlot [key.val] base.val
  let old ← sload slot
  sstore slot (wadd old base.val)
  return [old]

/-! ### A `throw` on either side -/

@[external "noneThen(uint256)(uint256)"]
def noneThen (x : U256) : Tx U256 := if x < 5 then throw [] else pure x

@[external "noneElse(uint256)(uint256)"]
def noneElse (x : U256) : Tx U256 := if x < 5 then pure x else throw []

@[external "lowThen(uint256)(uint256)"]
def lowThen (x : U256) : Tx U256 := if x < 5 then throw (Low x 5) else pure x

@[external "lowElse(uint256)(uint256)"]
def lowElse (x : U256) : Tx U256 := if x < 5 then pure x else throw (Low x 5)

/-- Early exits of a `do`, one of them after a write. -/
@[external "early(uint256)(uint256)"]
def early (x : U256) : Tx U256 := do
  if x = 0 then throw []
  sstore 2 x.val
  if x < 5 then throw (Low x 5)
  if x > 100 then
    sstore 3 x.val
    throw []
  x * x

/-- One side of an `if` within a side, before what follows both. -/
@[external "nested(uint256,uint256)(uint256)"]
def nested (x y : U256) : Tx U256 := do
  if x < 5 then
    if y < 5 then throw [] else sstore 4 y.val
  else throw Closed
  x * y

@[external "nestedSeen(uint256)(uint256)"]
def nestedSeen (x : U256) : View U256 := do
  if x < 5 then throw []
  if x > 9 then throw (Low x 9)
  View.readSlot 2

/-- Out of a loop. -/
@[external "stop(uint256)(uint256)"]
def stop (n : U256) : Tx U256 := do
  let mut s : U256 := 1
  for i in [0:n.val] do
    if i = 7 then throw []
    s ← s + s
  return s

tx_dispatch dispatch [chain, sides, turns, returned, masked, seen, signed, digest, put, item, itemSeen, bump,
  brief, entry, noneThen, noneElse, lowThen, lowElse, early, nested, nestedSeen, stop, named, written]

end Names
