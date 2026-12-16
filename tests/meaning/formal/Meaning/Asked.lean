/-
`Gen`'s refusal of a kernel that leaves a failing run unasked, met by the
kernels of `Four.lean`.

`Gen` runs `asked` on the source kernel before any check. Through
`Gen.main` it cannot be refused today: every kernel given there is one of
`Lang.lean` sent to `Kernel.lean`'s language by `up`, which asks about
each run. So the refusal is held here to kernels written in that language:
it takes the four as they are, and refuses each one whose loop can fail
once its questions are taken out, with the sentence `Gen` would print.
-/
import Adder.Gen.Gen
import Meaning.Four

namespace Meaning
open Adder.Kernel.Gen (asked)

def refused : Except String Unit → Option String
  | .ok _ => none
  | .error why => some why

def refusal : String :=
  "the source kernel has a run that can fail and no requirement asking about it (asksAll)"

#guard [rpowKernel, verifyAKernel, sortUniqueKernel, layerKernel].all fun k => refused (asked k) == none

#guard [unasked rpowKernel, unasked verifyAKernel, unasked layerKernel].all fun k =>
  refused (asked k) == some refusal

-- The sort's loops cannot fail: without questions it is still taken.
#guard refused (asked (unasked sortUniqueKernel)) == none

end Meaning
