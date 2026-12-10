/-
One contract of two functions that compute modulo different numbers:
`both`, modulo the BN254 scalar field's order, and `goldRound`, modulo the
Goldilocks prime. A modulus belongs to a kernel, and a contract is a list
of kernels, so each function keeps its own; the dispatcher computes words
only and has none to speak of.
-/
import Algebra.Both
import Algebra.Gold

open Adder

namespace Algebra

/-- `both(uint256,uint256)` and `goldRound(uint256,uint256,uint256)`. -/
def mixed : Kernel.Functions :=
  [(0x56d0b49d, both.kernel), (0x8f991d8f, goldRound.kernel)]

end Algebra
