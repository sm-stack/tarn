/- An array that a loop makes in memory, and that later loops read and write by an
   index. The names are of no contract. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

namespace Memtable

error! Taken (key : U256)
error! Short (at_ : U256)

/-- An insertion sort in place. -/
@[external "sort(uint256[])(uint256[])"]
def sort (xs : CallArray U256) : Tx (List Nat) := do
  let mut t : Array U256 := #[]
  for i in [0:xs.len] do
    t := t.push (← xs.item i)
  for i in [0:xs.len] do
    let x ← Checked.get t i
    let mut hole : U256 := Word256.ofNat i
    for _ in [0:i] do
      let y ← Checked.get t (wsub hole.val 1)
      if y.val ≤ x.val then break
      t ← Checked.set t hole.val y
      hole := Word256.ofNat (wsub hole.val 1)
    t ← Checked.set t hole.val x
  returnBytes (encoded [.ofWords (t.toList.map (·.val))])

/-- A heap sort: the largest word goes to the end, and the last one sinks. -/
@[external "heap(uint256[])(uint256[])"]
def heap (xs : CallArray U256) : Tx (List Nat) := do
  let mut t : Array U256 := #[]
  for i in [0:xs.len] do
    t := t.push (← xs.item i)
  for i in [0:xs.len] do
    let mut at_ : U256 := Word256.ofNat i
    let x ← Checked.get t i
    for _ in [0:256] do
      if at_.val = 0 then break
      let up := wshr 1 (wsub at_.val 1)
      let y ← Checked.get t up
      if x.val ≤ y.val then break
      t ← Checked.set t at_.val y
      at_ := Word256.ofNat up
    t ← Checked.set t at_.val x
  for i in [0:xs.len] do
    let last := wsub xs.len (wadd i 1)
    let x ← Checked.get t last
    t ← Checked.set t last (← Checked.get t 0)
    let mut hole : U256 := 0
    for _ in [0:256] do
      let left := wadd (wmul 2 hole.val) 1
      if last ≤ left then break
      let mut child := Word256.ofNat left
      let mut y ← Checked.get t left
      if wadd left 1 < last then
        let z ← Checked.get t (wadd left 1)
        if y.val < z.val then
          child := Word256.ofNat (wadd left 1)
          y := z
      if y.val ≤ x.val then break
      t ← Checked.set t hole.val y
      hole := child
    t ← Checked.set t hole.val x
  returnBytes (encoded [.ofWords (t.toList.map (·.val))])

/-- Amounts added up by an index of the calldata, and what each came to is
    logged. A write to storage follows when the table is no longer needed. -/
@[external "tally(uint256,uint256[],uint256[])()"]
def tally (n : U256) (keys amounts : CallArray U256) : Tx Unit := do
  Core.req (decide (n.val < 2^16)) []
  let mut t : Array U256 := #[]
  for _ in [0:n.val] do
    t := t.push 0
  for i in [0:keys.len] do
    let k ← keys.item i
    let x ← Checked.get t k.val
    t ← Checked.set t k.val (← x + (← amounts.item i))
  for i in [0:n.val] do
    let x ← Checked.get t i
    if x.val ≠ 0 then logWords [i] [x.val]
  sstore 0 keys.len

/-- No key twice: each turn looks through what the table has so far. -/
@[external "distinct(uint256[])(bytes32)"]
def distinct (xs : CallArray U256) : Tx (List Nat) := do
  let mut t : Array U256 := #[]
  for i in [0:xs.len] do
    let x ← xs.item i
    for j in [0:i] do
      let y ← Checked.get t j
      Core.req (decide (y.val ≠ x.val)) (Taken x)
    t := t.push x
  let hash ← hashBytes (wordsBytes (t.toList.map (·.val)))
  sstore 1 hash
  return [hash]

/-- Places that the source names, and the size. -/
@[external "ends(uint256[])(uint256,uint256,uint256)"]
def ends (xs : CallArray U256) : Tx (List Nat) := do
  let mut t : Array U256 := #[]
  for i in [0:xs.len] do
    t := t.push (← xs.item i)
  let a ← Checked.get t 0
  let b ← Checked.get t 1
  t ← Checked.set t 0 b
  t ← Checked.set t 1 a
  return [(← Checked.get t 0).val, (← Checked.get t (wsub t.size 1)).val, t.size]

/-- What each of `n` accounts is owed over all items is paid at once. The lock
    goes when the table is no longer needed. -/
@[external "pay(address[],uint256[],uint256[])()"]
def pay (to : CallArray Address) (keys amounts : CallArray U256) : Tx Unit := do
  Core.req (decide ((← tload 0) = 0)) []
  tstore 0 1
  let mut t : Array U256 := #[]
  for _ in [0:to.len] do
    t := t.push 0
  for i in [0:keys.len] do
    let k ← keys.item i
    let x ← Checked.get t k.val
    t ← Checked.set t k.val (← x + (← amounts.item i))
  for i in [0:to.len] do
    let x ← Checked.get t i
    if x.val ≠ 0 then
      let r ← Tx.call (← to.item i).val x.val (← gas) []
      Core.req (decide (r.1 ≠ false)) (Short (Word256.ofNat i))
      t ← Checked.set t i 0
  tstore 0 0

/-- More than the table goes round, a turn that leaves, and two paths that meet
    once the table is not needed. -/
@[external "least(uint256[],uint256)(uint256)"]
def least (xs : CallArray U256) (stop : U256) : Tx (List Nat) := do
  let mut t : Array U256 := #[]
  let mut sum : U256 := 0
  let mut found : Bool := false
  for i in [0:xs.len] do
    let x ← xs.item i
    if x.val = stop.val then
      found := true
      break
    sum := Word256.ofNat (wadd sum.val x.val)
    t := t.push x
  let mut low := U256.max
  for i in [0:t.size] do
    let x ← Checked.get t i
    if x.val < low.val then low := x
  if found then
    sstore 1 low.val
  sstore 0 sum.val
  return [low.val]

/-- Each key is asked for, and each answer once more: a word of a reply is read
    while the table is made and while it is changed. -/
@[external "quotes(address,uint256[])(uint256[])"]
def quotes (of : Address) (keys : CallArray U256) : Tx (List Nat) := do
  let mut t : Array U256 := #[]
  for i in [0:keys.len] do
    let r ← Tx.call of.val 0 (← gas) (wordsBytes [(← keys.item i).val])
    Core.req (decide (r.1 ≠ false)) []
    t := t.push (← replyWord r.2 0)
  for i in [0:t.size] do
    let r ← Tx.call of.val 0 (← gas) (wordsBytes [(← Checked.get t i).val])
    Core.req (decide (r.1 ≠ false)) []
    t ← Checked.set t i (← replyWord r.2 0)
  returnBytes (encoded [.ofWords (t.toList.map (·.val))])

/-- Keep two snapshots above a table. Change its first cell, hash the two
    lower regions and return all three in memory order. -/
@[external "snapshots(uint256[],uint256)(bytes)"]
def snapshots (xs : CallArray U256) (y : U256) : Tx (List Nat) := tarn_do
  let mut t : Array U256 := #[]
  for i in [0:xs.len] do t := t.push (← xs.item i)
  let mut a : List Nat := []
  for i in [0:xs.len] do a := a ++ [(← Checked.get t i).val]
  let mut b : List Nat := []
  for i in [0:xs.len] do b := b ++ [i, (← Checked.get t i).val]
  t ← Checked.set t 0 y
  let z ← hashBytes (wordsBytes (t.toList.map (·.val)) ++ wordsBytes a)
  sstore 0 z
  returnBytes (wordsBytes [32, wmul 128 xs.len] ++ wordsBytes (t.toList.map (·.val)) ++ wordsBytes a ++ wordsBytes b)

/-- Borrow two words after the outer table while both children are live.
    The second hash must exclude the suffix and the first cell stays zero. -/
@[external "overlap(uint256[])(bytes32)"]
def overlap (xs : CallArray U256) : Tx (List Nat) := tarn_do
  let mut t : Array U256 := #[]
  for i in [0:xs.len] do t := t.push (← xs.item i)
  let mut u : Array U256 := Array.replicate xs.len 0
  for i in [0:xs.len] do
    if i ≠ 0 then u ← Checked.set u i (← Checked.get t i)
  let mut w : List Nat := []
  for i in [0:xs.len] do w := w ++ [i]
  let z ← hashBytes (wordsBytes (t.toList.map (·.val)) ++ wordsBytes [7, 8])
  sstore 0 z
  let h ← hashBytes (wordsBytes (t.toList.map (·.val)))
  sstore 1 h
  let both ← hashBytes (wordsBytes (u.toList.map (·.val)) ++ wordsBytes w)
  returnBytes (wordsBytes [both])

tx_dispatch dispatch [sort, heap, tally, distinct, ends, pay, least, quotes, snapshots, overlap]

end Memtable
