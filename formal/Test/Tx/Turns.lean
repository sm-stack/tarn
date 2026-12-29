/- What the reader makes of the turns of a loop that tests a lot. It reads both
   here with the kernel, and nothing is compiled: tests/ticks and tests/lists
   have loops with a witness. -/
import Tarn.Tx.Dispatch

namespace Test.Tx.Turns
open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.DAG Tarn.Kernel

/-! ### A turn with many `if`s

They come one after the other, so there are 2^20 ways through a turn. The
kernel must not follow them, or this does not end. -/

/-- `x`, with a word added for each bit of `n`. -/
def ladder (n x : U256) : Tx U256 := do
  let mut r := x
  if wand n.val 0x1 ≠ 0 then r := Word256.ofNat (wxor r.val 3)
  if wand n.val 0x2 ≠ 0 then r := Word256.ofNat (wxor r.val 5)
  if wand n.val 0x4 ≠ 0 then r := Word256.ofNat (wxor r.val 7)
  if wand n.val 0x8 ≠ 0 then r := Word256.ofNat (wxor r.val 11)
  if wand n.val 0x10 ≠ 0 then r := Word256.ofNat (wxor r.val 13)
  if wand n.val 0x20 ≠ 0 then r := Word256.ofNat (wxor r.val 17)
  if wand n.val 0x40 ≠ 0 then r := Word256.ofNat (wxor r.val 19)
  if wand n.val 0x80 ≠ 0 then r := Word256.ofNat (wxor r.val 23)
  if wand n.val 0x100 ≠ 0 then r := Word256.ofNat (wxor r.val 29)
  if wand n.val 0x200 ≠ 0 then r := Word256.ofNat (wxor r.val 31)
  if wand n.val 0x400 ≠ 0 then r := Word256.ofNat (wxor r.val 37)
  if wand n.val 0x800 ≠ 0 then r := Word256.ofNat (wxor r.val 41)
  if wand n.val 0x1000 ≠ 0 then r := Word256.ofNat (wxor r.val 43)
  if wand n.val 0x2000 ≠ 0 then r := Word256.ofNat (wxor r.val 47)
  if wand n.val 0x4000 ≠ 0 then r := Word256.ofNat (wxor r.val 53)
  if wand n.val 0x8000 ≠ 0 then r := Word256.ofNat (wxor r.val 59)
  if wand n.val 0x10000 ≠ 0 then r := Word256.ofNat (wxor r.val 61)
  if wand n.val 0x20000 ≠ 0 then r := Word256.ofNat (wxor r.val 67)
  if wand n.val 0x40000 ≠ 0 then r := Word256.ofNat (wxor r.val 71)
  if wand n.val 0x80000 ≠ 0 then r := Word256.ofNat (wxor r.val 73)
  return r

/-- A guard and a way out come before the `if`s of a turn. -/
@[external "climb(uint256,uint256)(uint256)"]
def climb (turns n : U256) : Tx U256 := do
  let mut x := n
  for _ in [0:turns.val] do
    if x = 7 then break
    Core.req (decide (x.val < 2^200)) []
    x ← ladder n x
  return x

tx_dispatch many [climb]
/-- info: 'Test.Tx.Turns.many.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms many.stdCore

/-! ### A list where a turn has a test of two numbers

`Vector.at` tests its index, and `0 < 65535` is two literals. A list keeps the
tests of its turn, and no code has one of these. -/

struct! Seen { time : U32, on : Bool }
storage! S { seen : Vector Seen 65535 }

@[external "times(uint256)(uint256[])"]
def times (n : U256) : Tx (List Nat) := do
  Core.req (decide (n.val < 2^64)) []
  let mut out : List Nat := []
  for i in [0:n.val] do
    let next ← S.seen.at (Word256.ofNat i)
    let o ← if (← Seen.on.getAt next) then pure next else S.seen.at 0
    out := out ++ [(← Seen.time.getAt o).val]
  returnBytes (wordsBytes [0x20,n.val] ++ wordsBytes out)

tx_dispatch dispatch [times]

/-- The nodes that compare two numbers. -/
private def settled (g : Nodes) : List Kernel.Node := g.filter fun
  | .op .lt [x,y] => (g[x]?.any (· matches .num _)) && (g[y]?.any (· matches .num _))
  | _ => false
#guard settled dispatch.specialized.read.nodes == []

/-- info: 'Test.Tx.Turns.dispatch.stdCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dispatch.stdCore

end Test.Tx.Turns
