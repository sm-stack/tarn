import Adder.Read

namespace Arr
open Adder

/-- Distribute each payment over all earlier buckets. The inner
    range is empty for the first payment. -/
def distribute (seed count : Nat) : May (List Nat) := do
  if count ≥ 16 then throw [0x41]
  let n := count
  let mut buckets := Array.replicate n 0
  let mut total := 0
  for i in [0:n] do
    let payment := wadd seed i
    for j in [0:i] do
      let next := wadd buckets[j]! payment
      buckets := buckets.set! j next
      total := wadd total next
  return [total, buckets[0]!]

/-- Scan four bytes up to the first empty bit of each. Bits 32–35
    give the width. Reject an oversized width or a marked bit. -/
def scanRows (bits invalid : Nat) : May (List Nat) := do
  let width := wand (wshr 32 bits) 15
  if width ≥ 9 then throw [0x43]
  let mut filled := Array.replicate 4 0
  for i in [0:4] do
    let mut j := 0
    for _ in [0:width] do
      let p := wadd (wmul i 8) j
      if ¬(j < width ∧ wand (wshr p bits) 1 ≠ 0) then break
      if wand (wshr p invalid) 1 = 1 then throw [0x42]
      j := wadd j 1
      filled := filled.set! i j
  return [filled[0]!, filled[1]!, filled[2]!, filled[3]!]

plain_kernel distribute
plain_kernel scanRows

/-- info: 'Arr.distribute.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms distribute.outcome
/-- info: 'Arr.scanRows.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scanRows.outcome
end Arr
