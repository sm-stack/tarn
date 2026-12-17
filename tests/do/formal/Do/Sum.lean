/-
`tests/fixtures/legacy/calldata`'s `sumChecked` written with `do` and `throw`, and its
offsets with Nat's own `+` and `*`: each is the word's operation by what
the requirements before it bound. `sumFrom` is the example's loop. The
code compiled from it is held to the example's (`Makefile`: `same`).
-/
import Adder.Surface.Read
import Calldata.Sum

open Adder

namespace Do

def sumChecked (cd : Call) (off : Nat) : May (List Nat) := kernel_do
  let size := dataSize cd
  if callValue cd ≠ 0 then throw []
  if size < 36 then throw []
  if off ≥ 2 ^ 64 then throw []
  let start := off + 4
  if start + 31 ≥ size then throw []
  let n := cd start
  if n ≥ 2 ^ 64 then throw []
  let first := start + 32
  if size < first + n * 32 then throw []
  return [Calldata.sumFrom cd first n]

plain_kernel sumChecked unrolled 4

end Do
