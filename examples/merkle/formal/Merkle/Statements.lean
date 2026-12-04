/-
STATEMENTS for the check of a Merkle path.

What to read. The five theorems state ordinary Lean functions: the
functions (`Merkle/Verify.lean`), what they are written with
(`formal/Adder/Plain.lean`: the arithmetic on words, `choose`, `iterate`,
`keccak`, `dataSize`, `callValue` and `Outcome.require`; `Call`, `Chain` and `Outcome`
in `Lang.lean`), and `Evm.lean` with `W`. Nothing of the kernel language.
The checker, its soundness proof and the generated artifact files need no
review: Lean's kernel checks them.

The hash. Each theorem is about every call `cd`, and a call carries the
chain it runs on, whose hash nothing is assumed of (`Chain`): so each holds
for every hash function. The EVM's is Keccak-256. That the bytes KECCAK256
is given are the words' bytes, thirty-two each and big end first, is
`Call.hashWords` in `Lang.lean`, which `Evm.lean`'s KECCAK256 and `keccak`
both are; that a real chain's KECCAK256 does the same is checked only by
running the code beside Solidity's `keccak256`.

What these do not say. That a tree of such hashes binds its leaves is the
hash's property, and no theorem here states it. A path is read from
calldata as the EVM reads it: `verify` checks nothing of the call, so a
length that runs past the data hashes in the zeros a real call finds there;
`verifyChecked` requires what Solidity requires and reverts as it does. The
model has no gas.
-/
import Adder.Sound
import Merkle.Verify
import Merkle.VerifyArtifact
import Merkle.VerifyCheckedArtifact
import Merkle.PairArtifact
import Merkle.VerifyAtArtifact
import Merkle.StepAtArtifact

open Adder

namespace Merkle

/-! The modulus of each kernel here is `P`, the one a kernel has when it
    names none (`Compiled` in `Lang.lean`); none of them reduces by it. -/

example : (compile verify.kernel).modulus = P := rfl
example : (compile verifyChecked.kernel).modulus = P := rfl
example : (compile pair.kernel).modulus = P := rfl
example : (compile verifyAt.kernel).modulus = P := rfl
example : (compile stepAt.kernel).modulus = P := rfl

/-- The bytes compiled from the function `verify`. -/
def verifyCode : List Nat := VerifyArtifact.code

/-- On every call, whatever the chain's hash, the code returns `verify` of
    the call and its three argument words: 1 where the leaf and the path
    read from the call hash up to the root, and 0 where they do not. -/
theorem verify_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Returns cd verifyCode [verify cd (cd 4) (cd 36) (cd 68)] := by
  have h : Returns cd verifyCode (denote verify.kernel cd) := VerifyArtifact.returns cd hcd
  rwa [verify.denote] at h

/-- info: 'Merkle.verify_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms verify_bytecode

/-- The bytes compiled from the function `verifyChecked`. -/
def verifyCheckedCode : List Nat := VerifyCheckedArtifact.code

/-- On every call the code does what `verifyChecked` says: it reverts with no
    data where one of the function's requirements fails, and returns the
    answer where none does. -/
theorem verifyChecked_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Runs cd verifyCheckedCode (verifyChecked cd (cd 4) (cd 36) (cd 68)) := by
  have h : Runs cd verifyCheckedCode (outcome verifyChecked.kernel cd) := VerifyCheckedArtifact.runs cd hcd
  rwa [verifyChecked.outcome] at h

/-- info: 'Merkle.verifyChecked_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms verifyChecked_bytecode

/-- The bytes compiled from the function `pair`. -/
def pairCode : List Nat := PairArtifact.code

/-- On every call the code returns the hash of the two argument words, the
    smaller first. -/
theorem pair_bytecode (cd : Call) (hcd : ∀ o, cd o < W) : Returns cd pairCode [pair cd (cd 4) (cd 36)] := by
  have h : Returns cd pairCode (denote pair.kernel cd) := PairArtifact.returns cd hcd
  rwa [pair.denote] at h

/-- info: 'Merkle.pair_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pair_bytecode

/-- The bytes compiled from the function `verifyAt`. -/
def verifyAtCode : List Nat := VerifyAtArtifact.code

/-- On every call, whatever the chain's hash, the code returns `verifyAt` of
    the call and its four argument words: 1 where the leaf at that place and
    the path read from the call hash up to the root, and 0 where not. -/
theorem verifyAt_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Returns cd verifyAtCode [verifyAt cd (cd 4) (cd 36) (cd 68) (cd 100)] := by
  have h : Returns cd verifyAtCode (denote verifyAt.kernel cd) := VerifyAtArtifact.returns cd hcd
  rwa [verifyAt.denote] at h

/-- info: 'Merkle.verifyAt_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms verifyAt_bytecode

/-- The bytes compiled from the function `stepAt`. -/
def stepAtCode : List Nat := StepAtArtifact.code

/-- On every call the code returns the hash of the two argument words in the
    order the lowest bit of the third gives. -/
theorem stepAt_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Returns cd stepAtCode [stepAt cd (cd 4) (cd 36) (cd 68)] := by
  have h : Returns cd stepAtCode (denote stepAt.kernel cd) := StepAtArtifact.returns cd hcd
  rwa [stepAt.denote] at h

/-- info: 'Merkle.stepAt_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stepAt_bytecode

end Merkle
