import Adder.Surface.Read

namespace Arr
open Adder

/-- An empty packet needs no samples. Otherwise check and scale each sample. -/
def samples (cd : Call) (n : Nat) : May (Array Nat) := kernel_do
  let empty := Array.replicate 1 0
  let mut out := Array.replicate n 0
  for i in [0:n] do
    let x := cd (wadd 36 (wmul 32 i))
    if x = 0 then throw []
    out := out.set! i (wmul x 3)
  -- The zero-length range never reads calldata or raises a failure.
  if out.size = 0 then return empty
  return out

def scaled (cd : Call) (n : Nat) : May (List Nat) := kernel_do
  if n ≥ 9 then throw []
  let a ← samples cd n
  return [keccakBytes cd (arrBytes a 0 a.size 32)]

/-- Each sample contributes only to its own row. The other bucket must
    read as zero even if it held a value on the preceding turn. -/
def buckets (cd : Call) (n : Nat) : May (List Nat) := kernel_do
  if n ≥ 9 then throw []
  let mut total := 0
  for i in [0:8] do
    let mut row := Array.replicate n 0
    let x := cd (wadd 36 (wmul 32 i))
    row := row.set! (wand x 1) x
    total := wadd total (wadd row[0]! (wmul 3 row[1]!))
  return [total]

plain_kernel scaled
plain_kernel buckets
/-- info: 'Arr.scaled.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scaled.outcome
/-- info: 'Arr.buckets.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms buckets.outcome
end Arr
