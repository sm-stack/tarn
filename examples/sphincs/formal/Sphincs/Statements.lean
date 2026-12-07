/-
STATEMENTS for the leanSPHINCS verifier, whole, and for three pieces of it.

What to read. Each theorem states an ordinary Lean function: the function
(`Sphincs/Verify.lean` for `verify`, which is written with `chainBlock`
and `level` of `Sphincs/Pieces.lean`, where the pieces are), what it is
written with (the arithmetic on words, `iterate`, `choose`, `keccakOf`,
`dataSize`, `callValue` and `Outcome.require` in
`formal/Adder/Plain.lean`; `Call`, `Chain`, `Outcome`, `selectorBytes`,
`wordBytes` and, for which bytes a hash takes, `cutBytes` in `Lang.lean`),
and `Evm.lean` with `W`. Nothing of the kernel language. The
checker, its soundness proof and the generated artifact files need no
review: Lean's kernel checks them.

`verify_bytecode` is about every call: the code reverts where `verify`
says a call reverts, with the bytes it says, and returns the word it
says where it does not.

What `verify_bytecode` does not say.
- That `verify` is leanSPHINCS. Nothing here names EthLib's definition
  (`../../spec`), and no theorem joins the two: that the function accepts
  what the scheme accepts rests on runs, of this code beside the
  verifier's own on the verifier's known answers, on signatures changed
  in one digit, on calls its checks refuse and on random ones.
- Anything of Keccak-256: see "The hash" below.
- What a call costs. The model has no gas. Where the verifier's code
  ends a call with `false` at the first encoding that is no codeword,
  this code computes every layer: the answer is the same and a signature
  that is refused costs more here.
- Anything of the selector. `verify` is one function and no contract: a
  call with another selector, or with fewer than four bytes of one, is
  answered as its data reads from byte 4 on, where the verifier's code
  reverts. (A call of fewer than four bytes reverts here too, the data
  being too short for the four words.)
- That the data's length is compared as solc's decoder compares it, as
  a signed number: `verify` compares it as it is, which differs only for
  a call whose data is 2^255 bytes or longer.

The hash. Each theorem is about every call, and a call carries the chain
it runs on, whose hash nothing is assumed of: so each holds for every hash
function. The EVM's is Keccak-256.

What these do not say. That `climb`, `chain` and `otsLeaf` are the
scheme's: nothing here names EthLib's specification, and what says the
functions compute what the verifier's statements compute is the run
against them, `chain` on prefix words whose last byte is 1, as a chain's
at step 0 is, and `otsLeaf` on a valid key's seed, which makes them so. A
path and a signature are read from calldata as the EVM reads it, with
nothing checked of the call. The model has no gas.

`otsLeaf` calls `chainBlock`, a function marked `@[plain_fn]`: the theorem
states `otsLeaf` as written, and how its code calls the function, which
writes its results into memory where the last hash takes them, is the
optimizer's and the checker's matter.
-/
import Adder.Sound
import Sphincs.Pieces
import Sphincs.ClimbArtifact
import Sphincs.Climb8Artifact
import Sphincs.ChainArtifact
import Sphincs.Chain3Artifact
import Sphincs.LeafArtifact
import Sphincs.Verify
import Sphincs.VerifyArtifact

open Adder

namespace Sphincs

/-! The modulus of each kernel here is `P`, the one a kernel has when it
    names none (`Compiled` in `Lang.lean`); none of them reduces by it. -/

example : (compile climb.kernel).modulus = P := rfl
example : (compile climb8.kernel).modulus = P := rfl
example : (compile chain.kernel).modulus = P := rfl
example : (compile chain3.kernel).modulus = P := rfl
example : (compile otsLeaf.kernel).modulus = P := rfl
example : (compile verify.kernel).modulus = P := rfl

/-- The bytes compiled from the function `climb`. -/
def climbCode : List Nat := ClimbArtifact.code

/-- On every call the code returns `climb` of the call and its six argument
    words, for every height. -/
theorem climb_bytecode (cd : Call) :
    Returns cd climbCode [climb cd (cd 4) (cd 36) (cd 68) (cd 100) (cd 132) (cd 164)] :=
  ClimbArtifact.function cd

/-- info: 'Sphincs.climb_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms climb_bytecode

/-- The bytes compiled from the function `climb8`. -/
def climb8Code : List Nat := Climb8Artifact.code

/-- On every call the code returns `climb8` of the call and its five
    argument words. -/
theorem climb8_bytecode (cd : Call) :
    Returns cd climb8Code [climb8 cd (cd 4) (cd 36) (cd 68) (cd 100) (cd 132)] := by
  have h : Returns cd climb8Code (denote climb8.kernel cd) := Climb8Artifact.returns cd
  rwa [climb8.denote] at h

/-- info: 'Sphincs.climb8_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms climb8_bytecode

/-- The bytes compiled from the function `chain`. -/
def chainCode : List Nat := ChainArtifact.code

/-- On every call the code returns `chain` of the call and its three
    argument words. -/
theorem chain_bytecode (cd : Call) :
    Returns cd chainCode [chain cd (cd 4) (cd 36) (cd 68)] := by
  have h : Returns cd chainCode (denote chain.kernel cd) := ChainArtifact.returns cd
  rwa [chain.denote] at h

/-- info: 'Sphincs.chain_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms chain_bytecode

/-- The bytes compiled from the function `chain3`. -/
def chain3Code : List Nat := Chain3Artifact.code

/-- On every call the code returns `chain3` of the call and its two
    argument words. -/
theorem chain3_bytecode (cd : Call) :
    Returns cd chain3Code [chain3 cd (cd 4) (cd 36)] := by
  have h : Returns cd chain3Code (denote chain3.kernel cd) := Chain3Artifact.returns cd
  rwa [chain3.denote] at h

/-- info: 'Sphincs.chain3_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms chain3_bytecode

/-- The bytes compiled from the function `otsLeaf`: the code of
    `chainBlock` once, called 16 times. -/
def leafCode : List Nat := LeafArtifact.code

/-- On every call the code returns `otsLeaf` of the call and its five
    argument words: the hash of the 64 chain ends, whatever the encoding
    says of each chain's steps. -/
theorem otsLeaf_bytecode (cd : Call) :
    Returns cd leafCode [otsLeaf cd (cd 4) (cd 36) (cd 68) (cd 100) (cd 132)] := by
  have h : Returns cd leafCode (denote otsLeaf.kernel cd) := LeafArtifact.returns cd
  rwa [otsLeaf.denote] at h

/-- info: 'Sphincs.otsLeaf_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms otsLeaf_bytecode

/-- The bytes compiled from the function `verify`: its checks, and the
    code of `accepts`, `layer8`, `forsTree` and `chainBlock`, each once. -/
def verifyCode : List Nat := VerifyArtifact.code

/-- On every call the code does what `verify` says of the call and its
    four argument words: it reverts with no data where the call is not one
    Solidity's decoder takes, with `Error("Invalid sig length")` or
    `Error("Invalid public key")` where the verifier does, and otherwise
    returns the word `accepts` gives, 1 or 0. -/
theorem verify_bytecode (cd : Call) :
    Runs cd verifyCode (verify cd (cd 4) (cd 36) (cd 68) (cd 100)) := by
  have h : Runs cd verifyCode (outcome verify.kernel cd) := VerifyArtifact.runs cd
  rwa [verify.outcome] at h

/-- info: 'Sphincs.verify_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms verify_bytecode

end Sphincs
