/-
STATEMENTS for `Exp64x64.pow`.

What to read: the function (`Exp64/Pow.lean`: `log2`, `pow2`, `pow`,
`powChecked` and their three tables), the arithmetic it is written with
(`formal/Adder/Plain.lean`), `List.foldl`, and `Evm.lean` for the opcodes
and `Runs`, with `Call`, `W` and `Outcome` from `Lang.lean`: nothing of
the kernel language, the kernel being read from an ordinary function. The
checker, its soundness proof and the generated artifact file need no
review: Lean's kernel checks them.

`pow_bytecode` says the bytes do on every call what `powChecked` says.
Not proved: that `powChecked` is what solc makes of
`Exp64x64.pow(uint128,uint128,uint128)` of yieldspace-tv behind an
external function (`baseline/src/Pow.sol`): the example's check runs both
on words of every size and at the edges of a `uint128`. Nor that `pow`
is x^(y/z) scaled as its library says. The model has no gas.

Where the function leaves the library's shape. It was written from the
library once, by an agent given the repository, and is as it was first
written; it was read against the Solidity statement by statement
afterwards, and no line of it was changed for gas. The three tables hold
the library's constants in the library's order (compared by a script: 7
steps, 57 bits, 57 factors).

- `log_2` requires its argument not to be zero, and `log2` here does
  not: `pow` calls it only on the side where `x` is not zero, the one
  place the library calls it from for this function.
- An `if` that assigns is a `choose` of the value assigned and the value
  before, and `pow`'s last `if`, which returns 0 or `pow_2`, is a
  `choose` of the two. `if (x == 0)`, whose sides end the call
  differently, stays an `if`.
- A `uint128` is a word here: where the library narrows a value
  (`uint128(l)`, `uint128(r)`, the difference it gives `pow_2`) the
  function takes the low 128 bits (`wand` with 2^128 - 1).
- The steps are folds over the tables, not lines written out.

Where the code leaves the baseline: it does not look at the selector,
and the baseline reverts on any other than
`pow(uint128,uint128,uint128)`.
-/
import Adder.Sound
import Exp64.Pow
import Exp64.PowArtifact

open Adder

namespace Exp64

/-! The modulus is the default `P`; the function computes on words alone. -/
example : (compile powChecked.kernel).modulus = P := rfl

/-- The bytes compiled from `powChecked`. -/
def powCode : List Nat := PowArtifact.code

/-- On every call the code does what `powChecked` says: it returns what
    `pow` of the three argument words returns or reverts with no data as
    `pow` does, after the requirements of solc's decoder. -/
theorem pow_bytecode (cd : Call) :
    Runs cd powCode (powChecked cd) := by
  have h : Runs cd powCode (outcome powChecked.kernel cd) := PowArtifact.runs cd
  rwa [powChecked.outcome] at h

/-- info: 'Exp64.pow_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pow_bytecode

end Exp64
