/-
`tests/fixtures/legacy/exp64`'s `powChecked` written with `do` and `throw`: the same
requirements in the same order, and `pow`'s own `if` with a `return` on
each side. `log2`, `pow2` and `mask128` are the example's. The code
compiled from it is held to the example's (`Makefile`: `same`).
-/
import Adder.Surface.Read
import Exp64.Pow

open Adder

namespace Do

/-- `Exp64.pow`, raising where that one requires. -/
def pow (x y z : Nat) : May (List Nat) := kernel_do
  if z = 0 then throw []
  if x = 0 then
    if y = 0 then throw []
    return [0]
  else
    let l := wdiv (wmul (wand (wsub Exp64.mask128 (Exp64.log2 x)) Exp64.mask128) y) z
    return [choose (wlt Exp64.mask128 l) 0 (Exp64.pow2 (wand (wsub Exp64.mask128 l) Exp64.mask128))]

/-- `Exp64.powChecked`: `pow` behind solc's decoder. -/
def powChecked (cd : Call) (x y z : Nat) : May (List Nat) := kernel_do
  if callValue cd ≠ 0 then throw []
  if dataSize cd < 100 then throw []
  if x ≥ 2 ^ 128 then throw []
  if y ≥ 2 ^ 128 then throw []
  if z ≥ 2 ^ 128 then throw []
  pow x y z

plain_kernel powChecked

end Do
