/- Loops whose turns write two lists. The one that is handed over last lies
   under the other, with room for all that its turns can add. The names are of
   no contract. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Pair

error! Odd (at_ : U256)

/-- Two words a turn in one list and one in the other. -/
@[external "both(uint256[])()"]
def both (xs : CallArray U256) : Tx Unit := do
  Core.req (decide (xs.len < 2^59)) []
  let mut out : List Nat := []
  let mut other : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    out := out ++ [x.val, i]
    other := other ++ [x.val]
  logBytes [1] (wordsBytes [xs.len] ++ wordsBytes out)
  logBytes [2] (wordsBytes other)

/-- The second list goes first, and each has words before it. -/
@[external "swapped(uint256[],address)(bytes)"]
def swapped (xs : CallArray U256) (to : Address) : Tx (List Nat) := do
  Core.req (decide (xs.len < 2^59)) []
  let mut out : List Nat := []
  let mut other : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    out := out ++ [x.val, i, to.val]
    other := other ++ [← hashBytes (wordsBytes [x.val, i])]
  let hash ← hashBytes (wordsBytes [7, xs.len] ++ wordsBytes other)
  returnBytes (wordsBytes [hash, 0x40, xs.len] ++ wordsBytes out)

/-- Words among the lists, a turn with no word for either, the first list
    started again and a way out of the loop. -/
@[external "mixed(uint256[])(bytes)"]
def mixed (xs : CallArray U256) : Tx (List Nat) := do
  Core.req (decide (xs.len < 2^59)) []
  let mut sum : U256 := 0
  let mut out : List Nat := []
  let mut odd : Bool := false
  let mut other : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    sum := Word256.ofNat (wadd sum.val x.val)
    if x.val = 0 then
      pure ()
    else if x.val = 5 then
      out := []
      other := other ++ [i]
    else if x.val = 7 then
      out := out ++ [7]
      other := other ++ [sum.val, 7]
      break
    else if wand x.val 1 = 0 then
      out := out ++ [i, x.val]
    else
      odd := true
      other := other ++ [x.val, i, sum.val]
  logBytes [1, boolWord odd] (wordsBytes out)
  returnBytes (wordsBytes [sum.val] ++ wordsBytes other)

/-- A turn calls, logs, reverts with an error and hands the upper list over. -/
@[external "asked(uint256[],address)()"]
def asked (xs : CallArray U256) (to : Address) : Tx Unit := do
  Core.req (decide (xs.len < 2^59)) []
  let mut out : List Nat := []
  let mut other : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    Core.req (decide (x.val ≠ 1)) (Odd (Word256.ofNat i))
    out := out ++ [x.val, i]
    let r ← Tx.call to.val 0 (← gas) (bytesOf 4 0x01e4d72a ++ (wordsBytes [i] ++ wordsBytes out))
    succeed r
    let s ← Tx.static to.val (W-2) (wordsBytes [x.val])
    logBytes [3] (wordsBytes [i])
    other := other ++ [boolWord s.1, ← replySize s.2]
  logBytes [1] (wordsBytes out)
  succeed (← Tx.call to.val 0 (← gas) (bytesOf 4 0x4ce34aa2 ++ (wordsBytes [0x20, xs.len] ++ wordsBytes other)))

/-- What follows the loop asks twice and meets again before it writes. -/
@[external "after(uint256[],address,bool)()"]
def after (xs : CallArray U256) (to : Address) (skip : Bool) : Tx Unit := do
  Core.req (decide (xs.len < 2^59)) []
  let mut hashes : List Nat := []
  let mut items : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    hashes := hashes ++ [← hashBytes (wordsBytes [1, x.val])]
    items := items ++ [2, to.val, x.val]
  let hash ← hashBytes (wordsBytes hashes)
  logBytes [hash] (wordsBytes [xs.len] ++ wordsBytes items)
  if skip then
    sstore 1 hash
  else
    let r ← Tx.call to.val 0 (← gas) (wordsBytes [hash])
    succeed r
  sstore 0 xs.len

/-- The upper list goes to a call and the lower one to another, whose answer is
    read only if it is long enough. -/
@[external "answered(uint256[],address)()"]
def answered (xs : CallArray U256) (to : Address) : Tx Unit := do
  Core.req (decide (xs.len < 2^59)) []
  let mut out : List Nat := []
  let mut other : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    out := out ++ [x.val, i]
    other := other ++ [i]
  logBytes [1] (wordsBytes other)
  let r ← Tx.call to.val 0 (← gas) (wordsBytes [xs.len] ++ wordsBytes out)
  let size ← replySize r.2
  let x : U256 ← if 32 ≤ size then replyWord r.2 0 else pure 0
  Core.req (decide (x.val ≠ 5)) (Odd x)
  sstore 1 x.val

/-- Two logs, one of each list, and a word that one way of an `if` changes. -/
@[external "changed(uint256[],bool)()"]
def changed (xs : CallArray U256) (more : Bool) : Tx Unit := do
  Core.req (decide (xs.len < 2^59)) []
  let mut out : List Nat := []
  let mut other : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    out := out ++ [i]
    other := other ++ [x.val, x.val]
  logBytes [2] (wordsBytes [xs.len] ++ wordsBytes other)
  logBytes [1] (wordsBytes out)
  let mut x : U256 := 7
  if more then
    sstore 3 4
    x := 8
  sstore 1 x.val

tx_dispatch dispatch [both, swapped, mixed, asked, after, answered, changed]

end Pair
