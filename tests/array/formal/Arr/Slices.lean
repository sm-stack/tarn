import Adder.Surface.Read

namespace Arr
open Adder

def digest (cd : Call) (off n : Nat) : May (List Nat) := kernel_do
  return [keccakBytes cd (dataBytes cd off (wand n 127))]

/-- Keep a live array across two hashes of overlapping calldata windows. -/
def tagged (cd : Call) (tag off n : Nat) : May (List Nat) := kernel_do
  let mut digests := Array.replicate 2 0
  for i in [0:2] do
    let bytes := bytesAt cd.data (wadd off i) (wand n 127)
    digests := digests.set! i (keccakBytes cd (wordBytes tag ++ bytes))
  return [digests[0]!, digests[1]!]

plain_kernel digest
plain_kernel tagged

/-- info: 'Arr.digest.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms digest.outcome
/-- info: 'Arr.tagged.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tagged.outcome

end Arr
