/-
STATEMENTS for `Exp64x64.pow`.

What to read: the function (`Exp64/Pow.lean`: `log2`, `pow2`, `pow`,
`powChecked` and their three tables), the scoped notation in `Adder.Prelude`,
the arithmetic and `Outcome.of` in `formal/Adder/Plain.lean`,
`List.foldl`, and `Evm.lean` for the opcodes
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

The three tables retain the library's constants in order (7 steps, 57
bits, 57 factors). The Lean function differs in the following ways.

- `log_2` requires its argument not to be zero, and `log2` here does
  not: `pow` calls it only on the side where `x` is not zero, the one
  place the library calls it from for this function.
- An `if` that assigns becomes a `choose` between the new and old values.
  In `pow`, zero input and an oversized exponent return early. Zero input
  still requires a nonzero `y` after the check on `z`.
- A `uint128` is a word here: where the library narrows a value
  (`uint128(l)`, `uint128(r)`, the difference it gives `pow_2`) the
  function takes the low 128 bits (`&&& mask128`).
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
example : powChecked.kernel.modulus = P := rfl

/-- The bytes compiled from `powChecked`. -/
def powCode : List Nat := PowArtifact.code

/-- On every call the code does what `powChecked` says: it returns what
    `pow` of the three argument words returns or reverts with no data as
    `pow` does, after the requirements of solc's decoder. -/
theorem pow_bytecode (cd : Call) :
    Runs cd powCode (Outcome.of (powChecked cd (cd 4) (cd 36) (cd 68))) := by
  have h : Runs cd powCode (powChecked.kernel.outcome cd) := PowArtifact.runs cd
  rwa [powChecked.outcome] at h

/-- info: 'Exp64.pow_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pow_bytecode

end Exp64
