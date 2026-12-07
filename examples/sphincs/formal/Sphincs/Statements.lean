/-
STATEMENTS for the leanSPHINCS verifier.

What to read. `verify_bytecode` states an ordinary Lean function: the
function (`verify` in `Sphincs/Verify.lean`, written with `chainBlock` and
`level` of `Sphincs/Pieces.lean`), what it is written with (the arithmetic
on words, `iterate`, `choose`, `keccakOf`, `dataSize`, `callValue` and
`Outcome.require` in `formal/Adder/Plain.lean`; `Call`, `Chain`,
`Outcome`, `selectorBytes`, `wordBytes` and, for which bytes a hash takes,
`cutBytes` in `Lang.lean`), and `Evm.lean` with `W`. Nothing of the kernel
language. The checker, its soundness proof and the generated artifact
file need no review: Lean's kernel checks them.

The theorem is about every call: the code reverts where `verify` says a
call reverts, with the bytes it says, and returns the word it says where
it does not. `verify` calls functions marked `@[plain_fn]` (`accepts`,
`layer8`, `forsTree`, `chainBlock`): the theorem states `verify` as
written, and how its code calls them, two of them writing their results
into memory where a hash takes them, is the optimizer's and the checker's
matter.

The hash. The theorem is about every call, and a call carries the chain
it runs on, whose hash nothing is assumed of: so it holds for every hash
function. The EVM's is Keccak-256.

What `verify_bytecode` does not say.
- That `verify` is leanSPHINCS. Nothing here names EthLib's definition
  (`../../spec`), and no theorem joins the two: that the function accepts
  what the scheme accepts rests on runs, of this code beside the
  verifier's own on the verifier's known answers, on signatures a signer
  written here makes, on those and the known ones changed in one place,
  and on calls its checks refuse.
- Anything of Keccak-256: that KECCAK256 on a real chain is the model's
  is checked only by those runs and by the model's own beside revm
  (`../../model`).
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
-/
import Adder.Sound
import Sphincs.Verify
import Sphincs.VerifyArtifact

open Adder

namespace Sphincs

/-! The kernel's modulus is `P`, the one a kernel has when it names none
    (`Compiled` in `Lang.lean`); it does not reduce by it. -/

example : (compile verify.kernel).modulus = P := rfl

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
