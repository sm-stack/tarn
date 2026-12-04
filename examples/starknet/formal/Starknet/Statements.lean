/-
STATEMENTS for a periodic column of the verifier of Cairo.

What to read. `pedersenX_bytecode` states an ordinary Lean function: the
function (`Starknet/Columns.lean`) with its coefficients
(`Starknet/Consts.lean`), what it is written with (`Mod.add`, `Mod.mul` and
`Mod.of` in `formal/Adder/Plain.lean`), and `Evm.lean` with `Call` and `W`
from `Lang.lean`. Nothing of the kernel language. `pedersenX_polynomial`
states the same of a sum of the coefficients times the powers of the
argument: `polyAt` in `Starknet/Poly.lean`, with the coefficients and
`Evm.lean`, is then all there is to read. The checker, its soundness proof
and the generated artifact file need no review: Lean's kernel checks them.

What these do not say. That the coefficients are the contract's on
Ethereum: `Consts.lean` is written from its Solidity source by a program,
and what says so is the run against the code deployed, on 5,000 inputs and
on the four values the contract gave on the chain. That the polynomial is
the one through the points of the Pedersen hash on the trace's domain.
`pedersenX_bytecode` is about the function alone, whose code does not
examine the selector, the length of the call's data or a value sent.
`column_bytecode` is about the contract that does, as the one deployed
does; that the two revert on the same calls is again what the run says,
not a theorem. The model has no gas.
-/
import Adder.Sound
import Starknet.Columns
import Starknet.Poly
import Starknet.PedersenXArtifact
import Starknet.ColumnArtifact

open Adder

namespace Starknet

/-! The modulus of the kernel is the Stark prime, which the function names
    in each `Mod.add`, `Mod.mul` and `Mod.of`. Stated for Lean's kernel
    alone: the elaborator's check of the same `rfl` unfolds the kernel's
    two thousand nodes without sharing. -/

kernel_rfl pedersenX_modulus : (compile pedersenPointsX.kernel).modulus = stark
kernel_rfl pedersenXChecked_modulus : (compile pedersenPointsXChecked.kernel).modulus = stark

/-- The bytes compiled from the function `pedersenPointsX`. -/
def pedersenXCode : List Nat := PedersenXArtifact.code

/-- On every call the code returns `pedersenPointsX` of the argument word. -/
theorem pedersenX_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Returns cd pedersenXCode [pedersenPointsX (cd 4)] := by
  have h : Returns cd pedersenXCode (denote pedersenPointsX.kernel cd) := PedersenXArtifact.returns cd hcd
  rwa [pedersenPointsX.denote] at h

/-- info: 'Starknet.pedersenX_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pedersenX_bytecode

/-- On every call the code returns the value at the argument word of the
    polynomial whose coefficient of `x ^ i` is the `i`-th from the end of
    `pedersenX`, modulo the Stark prime: the sum of 512 terms, for any word,
    below the prime or not. -/
theorem pedersenX_polynomial (cd : Call) (hcd : ∀ o, cd o < W) :
    Returns cd pedersenXCode [polyAt pedersenX.reverse (cd 4) % stark] := by
  have h := pedersenX_bytecode cd hcd
  rwa [pedersenPointsX, horner_spec] at h

/-- info: 'Starknet.pedersenX_polynomial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pedersenX_polynomial

/-- The bytes compiled from the contract `column`. -/
def columnCode : List Nat := ColumnArtifact.code

/-- On every call the code does what `column` says (`dispatch`, in
    `Dispatch.lean`): under the selector of `compute(uint256)` it does what
    `pedersenPointsXChecked` does, which reverts with no data where a value
    is sent or the data is shorter than 36 bytes and else returns the
    polynomial's value (`pedersenPointsXChecked.outcome`); under any other
    selector it reverts with no data. -/
theorem column_bytecode (cd : Call) (hcd : ∀ o, cd o < W) : Runs cd columnCode (dispatch column cd) :=
  ColumnArtifact.runs cd hcd

/-- info: 'Starknet.column_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms column_bytecode

end Starknet
