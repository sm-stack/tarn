/- A counted loop that calls a word leaf, laid out for a satellite
   (`--objects 1`): the leaf takes the scratch address after its word, and
   nothing here hashes calldata. -/
import Tarn.Surface.Read

namespace Arr
open Tarn

def tolls : Array Nat := #[9, 14, 22, 38, 45, 81, 127, 160]

@[internal] def toll (x : Nat) : Nat := wadd (wmul 3 x) tolls[wand x 7]!

/-- The tolls of four gates in a row. -/
def gates (start : Nat) : May (List Nat) := kernel_do
  let mut total := 0
  for i in [0:4] do
    total := wadd total (toll (wadd start i))
  return [total]

plain_kernel gates

/-- info: 'Arr.gates.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms gates.outcome

end Arr
