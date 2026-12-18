import Tarn.Surface.Read

namespace Arr
open Tarn

/-- Prefix totals followed by a compact list of the odd totals. -/
def oddTotals (cd : Call) : May (List Nat) := kernel_do
  let mut a := Array.replicate 8 0
  for i in [0:8] do
    a := a.set! i (cd (wadd 4 (wmul 32 i)))
  let mut count := 0
  for i in [1:a.size] do
    let v := wadd a[i]! a[wsub i 1]!
    a := a.set! i v
    if wand v 1 = 1 then count := wadd count 1
  let mut odd := Array.replicate count 0
  let mut j := 0
  for i in [1:a.size] do
    if wand a[i]! 1 = 1 then
      odd := odd.set! j a[i]!
      j := wadd j 1
  return [count, keccakBytes cd (arrBytes odd 0 odd.size 32)]

/-- Apply three rounds of a nonlinear filter to two channels.
    A sentinel stops the current round. -/
def filterPair (cd : Call) (seed : Nat) : May (List Nat) := kernel_do
  let mut a := Array.replicate 8 0
  let mut b := Array.replicate 8 0
  for i in [0:8] do
    a := a.set! i (cd (wadd 36 (wmul 32 i)))
    b := b.set! i (cd (wadd 292 (wmul 32 i)))
  let mut acc := seed
  let mut sum := 0
  let mut peak := 0
  let mut energy := 0
  for _ in [0:3] do
    let mut j := 0
    for _ in [0:8] do
      let x := a[j]!
      let y := b[j]!
      if x = 0 then break
      let next := wand (wadd j 1) 7
      let left := wadd (wmul x acc) (wadd sum a[next]!)
      let right := wadd (wmul y sum) (wadd peak b[next]!)
      let lo := if left < right then left else right
      let hi := if left < right then right else left
      let out := if wand x 1 = 0 then keccak cd [lo, hi] else keccak cd [hi, lo]
      a := a.set! j (wadd out x)
      b := b.set! j (wadd lo y)
      acc := wadd acc out
      sum := wadd sum lo
      energy := wadd energy (wmul left left)
      if peak < hi then peak := hi
      j := wadd j 1
  return [acc, sum, peak, energy, a[0]!, b[0]!]

-- Exercise the counted store under a choice directly in the region checker.
set_option tarn.directJoins true in
plain_kernel oddTotals
-- Include the checked normalization of the nested loop and its six-field state.
set_option maxHeartbeats 1000000 in
plain_kernel filterPair

/-- info: 'Arr.oddTotals.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms oddTotals.outcome
/-- info: 'Arr.filterPair.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms filterPair.outcome
end Arr
