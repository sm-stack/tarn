/-
STATEMENTS for the check of a path of an incremental Merkle tree.

What to read. The theorem states an ordinary Lean function: the function
(`Imt/Verify.lean`), the hash it calls (`Poseidon.poseidonT3` with its
constants, in `examples/poseidon/formal/Poseidon/T3.lean`, `SBox.lean` and
`Consts.lean`), what both are written with (`formal/Adder/Plain.lean`: the
arithmetic on words and modulo `P`, `iterate`, `Outcome.requireElse`; `P`,
`Call` and how a word of its data is read, `Outcome` and the bytes of an
error in `Lang.lean`), `List.foldl`, and `Evm.lean` with `W`. Nothing of
the kernel language. The checker, its soundness proof and the generated
artifact file need no review: Lean's kernel checks them. The second graph
of the hash the optimizer was given as a hint (the Makefile's `regen`) is
in no statement: the code is proved against the function as written.

What the theorem does not say. That `verify` is what zk-kit's
`InternalBinaryIMT._verify` computes over poseidon-solidity's `PoseidonT3`
is not proved: the example's check runs the library itself and the code on
5,000 calls of every kind. Nor that `Poseidon.poseidonT3` is the Poseidon
hash of the paper, or that a tree of such hashes binds its leaves. The
model has no gas.

Where the function leaves the library's shape. It was written from the
library once and is as it was written: no line was changed for gas.

- The root and the depth are arguments. The library reads them from the
  storage of the contract that holds the tree, and a kernel reads none.
- A level's two choices are arithmetic. The library takes a branch for a
  sibling not below the modulus or an index that is neither 0 nor 1, and
  another for which word is hashed first; a loop's body is laid out
  without a branch, so each is a sum with a word that is 0 or 1.
- A level does not revert. Where the library reverts at a level, the
  function keeps the error of the first such level in the loop's state
  (`err`) and requires it to be none after the loop: the outcome is the
  library's, the same error from the same level, but every level is hashed
  before it is given. The check's inputs have such calls, and they cost
  more here than in the library.
- Nothing is checked of the call's data. The two arrays are read where the
  ABI puts them: on data a Solidity decoder refuses (an offset or a length
  past the data, an index of more than 8 bits) the library reverts with no
  data and the function reads what is there. The comparison is on calls a
  decoder accepts.
- The library counts levels in a `uint8`, and its trees have at most 32.
  The function takes as many turns as the depth says; a path of 256 levels
  or more was not compared.
-/
import Adder.Sound
import Imt.Verify
import Imt.VerifyArtifact

open Adder

namespace Imt

/-! The modulus of the kernel is `P`, the BN254 scalar field's order:
    the one a kernel has when it names none (`Compiled` in `Lang.lean`). -/

example : (compile verify.kernel).modulus = P := rfl

/-- The bytes compiled from the function `verify`. -/
def verifyCode : List Nat := VerifyArtifact.code

/-- On every call the code does what `verify` says of the call and its
    five argument words: it reverts with the error of the first requirement
    that fails, and otherwise returns 1 where the leaf and the path read
    from the call hash up to the root, and 0 where they do not. -/
theorem verify_bytecode (cd : Call) :
    Runs cd verifyCode (verify cd (cd 4) (cd 36) (cd 68) (cd 100) (cd 132)) :=
  VerifyArtifact.function cd

/-- info: 'Imt.verify_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms verify_bytecode

end Imt
