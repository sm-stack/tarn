/- Read-only tables. The two outcome theorems cover the reader. -/
import Adder.Surface.Read

namespace Arr
open Adder

/-- Select a rate by the low three bits and return two fixed fees
    and the number of fee classes. Only the rates need a runtime table. -/
def tariff (zone : Nat) : May (List Nat) := kernel_do
  let rates : Array Nat := #[9, 14, 22, 38, 45, 81, 127, 160]
  let fees : Array Nat := #[20, 12, 7]
  return [rates[wand zone 7]!, fees[1]!, fees[5]!, fees.size]

def weights : Array Nat := #[1000, 500, 250, 125, 60, 30]

/-- Sum a window of at most seven weights. Out-of-range entries
    contribute zero, and the word index can wrap back to zero. -/
def score (start count : Nat) : May (List Nat) := kernel_do
  let ws := weights
  let mut total := 0
  for i in [0:wand count 7] do
    total := wadd total ws[wadd start i]!
  return [total, weights[wand start 3]!]

plain_kernel tariff
plain_kernel score

/-- info: 'Arr.tariff.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tariff.outcome
/-- info: 'Arr.score.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms score.outcome

end Arr
