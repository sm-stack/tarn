/-
The hash of a window of an array that starts past its first entry
(`Proof/WindowHash.lean`), in its two forms: one clamped to the array and
one that the masks of its start and its count show to end inside. Written
here for the rules, as no verifier's piece needs them.
-/
import Tarn.Surface.Read

open Tarn

namespace Hashes

/-- `stretch(uint256 start, uint256 count, uint256 x)`: of eight entries
    that `x` fills, the hash of at most `count` from entry `start` on, any
    two words, and of at most three from one of the first four. -/
def stretch (cd : Call) (start count x : Nat) : May (List Nat) := kernel_do
  let mut a := Array.replicate 8 0
  for i in [0:8] do
    a := a.set! i (wmul x (wadd i 1))
  return [keccakBytes cd (arrBytes a start count 32),
    keccakBytes cd (arrBytes a (wand start 3) (wand count 3) 32)]

plain_kernel stretch

/-- info: 'Hashes.stretch.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stretch.outcome

end Hashes
