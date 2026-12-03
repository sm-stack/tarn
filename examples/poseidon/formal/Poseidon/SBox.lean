/-
The S-box of Poseidon over this field: the fifth power, in three products.
-/
import Adder.Plain

open Adder

namespace Poseidon

def fifth (x : Nat) : Nat :=
  let x2 := fmul x x
  fmul (fmul x2 x2) x

end Poseidon
