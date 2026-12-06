/-
STATEMENTS for the Poseidon2 sponge over two to five inputs.

`hashUpTo5_bytecode` states an ordinary Lean function. To read it takes
the functions and their constants (`Poseidon2/Sponge.lean`,
`Poseidon2/Consts.lean`), what they are written with
(`formal/Adder/Plain.lean`: the arithmetic and `Outcome.requireElse`; and
`P`, `Outcome` and the bytes of an error in `Lang.lean`), `List.foldl`,
and `Evm.lean` with `Call` and `W` (what the opcodes do, and what `Runs`
says): nothing of the kernel language. `@[plain_fn]` on `permutation` adds
nothing to read: the theorem states `hashUpTo5` as written. The checker,
its soundness proof and the generated artifact file need no review: Lean's
kernel checks them.

Not proved: that the function is the Poseidon2 of its specification. The
example's check runs the code beside `Poseidon2T4.hashUpTo5` built by solc
and, for two and three inputs, beside zemse's Huff contract as deployed.
-/
import Adder.Sound
import Poseidon2.Sponge
import Poseidon2.SpongeArtifact

open Adder

namespace Poseidon2

/-! The modulus of the kernel is `P`, the BN254 scalar field's order: the
    one a kernel has when it names none (`Compiled` in `Lang.lean`). -/

example : (compile hashUpTo5.kernel).modulus = P := rfl

/-- The bytes compiled from `hashUpTo5`: the permutation is laid out once,
    and called once or twice. -/
def spongeCode : List Nat := SpongeArtifact.code

/-- On every calldata the code does what `hashUpTo5` of the six argument
    words is: for a length outside two to five it reverts with the four
    bytes of `InvalidHashLength()`, and otherwise it returns the hash,
    after one permutation or two. -/
theorem hashUpTo5_bytecode (cd : Call) :
    Runs cd spongeCode (hashUpTo5 (cd 4) (cd 36) (cd 68) (cd 100) (cd 132) (cd 164)) := by
  have h : Runs cd spongeCode (outcome hashUpTo5.kernel cd) := SpongeArtifact.runs cd
  rwa [hashUpTo5.outcome] at h

/-- info: 'Poseidon2.hashUpTo5_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms hashUpTo5_bytecode

/-! `SpongeArtifact.fn0_returns` is the permutation's code inside those
    bytes, as a statement of its own: entered with a state of four words
    and a return address on the stack, over anything, it comes to that
    address with the permuted state in their place.
    `SpongeArtifact.fnRel0` says the results are the source's function's,
    on arguments that are related. -/

/-- info: 'Poseidon2.SpongeArtifact.fn0_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms SpongeArtifact.fn0_returns

end Poseidon2
