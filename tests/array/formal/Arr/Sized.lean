import Tarn.Surface.Read

namespace Arr
open Tarn

/-- Adds `v` to 40 entries. -/
@[internal] def addAll (a : Array Nat) (v : Nat) : May (Array Nat) := kernel_do
  let mut b := a
  for j in [0:40] do
    b := b.set! j (wadd b[j]! v)
  return b

/-- Adds `v` to entry `i`. -/
@[internal] def addAt (a : Array Nat) (i v : Nat) : May (Array Nat) := kernel_do
  return a.set! i (wadd a[i]! v)

/-- The length of `c` is a literal and that of `d` only a test shows. Both
    go through the same helpers, in a loop and after it. No access needs a
    test of its own, if each length is known wherever a helper takes it. -/
def sized (cd : Call) (n v : Nat) : May (List Nat) := kernel_do
  let mut c := Array.replicate 40 0
  c ← addAll c v
  let mut d := Array.replicate (wand n 63) 0
  if d.size = 40 then
    for i in [0:c.size] do
      c ← addAt c i (cd (wadd 68 (wmul 32 i)))
      d ← addAt d i c[i]!
    d ← addAll d v
    return [c[3]!, c[39]!, d[3]!]
  throw []

plain_kernel sized
/-- info: 'Arr.sized.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sized.outcome
end Arr
