/-
A periodic column of StarkWare's STARK verifier for Cairo, as an ordinary
function. `PedersenHashPointsXColumn.compute(uint256 x)` is the value at `x`
of a polynomial of 512 coefficients modulo the Stark prime, by Horner's
rule: the verifier calls it once a proof for a point it draws. The
coefficients are those of the contract (`Consts.lean`, read from its
source), in the order it takes them.

`pedersenPointsX` is the function only; `column` is a contract of it that
answers every call as the one deployed does. That the function is a
polynomial's value is `Poly.lean`; that the polynomial is the one through the points of the
Pedersen hash is nowhere here.
-/
import Adder.Read
import Starknet.Consts

open Adder

namespace Starknet

/-- The Stark prime, the modulus of Cairo's field. -/
def stark : Nat := 2 ^ 251 + 17 * 2 ^ 192 + 1

/-- The value at `x`, modulo the Stark prime, of the polynomial with these
    coefficients, that of the highest power first, by Horner's rule: a
    product by `x` and a sum for each coefficient after the first.

    The coefficient is written first in its sum. With it second, Lean's
    kernel, checking that the kernel read from this function is this
    function, counts a number of that size down one at a time. -/
def horner : List Nat → Nat → Nat
  | [], _ => 0
  | c :: rest, x => rest.foldl (fun acc c => Mod.add stark c (Mod.mul stark acc x)) (Mod.of stark c)

/-- `compute(uint256)` of `PedersenHashPointsXColumn`. -/
def pedersenPointsX (x : Nat) : Nat := horner pedersenX x

plain_kernel pedersenPointsX

/-- The same as the contract deployed answers a call of `compute`: with
    nothing sent and the argument's 32 bytes there, the value; else a revert
    with no data. -/
def pedersenPointsXChecked (cd : Call) (x : Nat) : Outcome :=
  .require (wiszero (callValue cd)) [] <|
  .require (wiszero (wlt (dataSize cd) 36)) [] <|
  .returns [horner pedersenX x]

plain_kernel pedersenPointsXChecked

/-- The contract: that function under the selector of `compute(uint256)`,
    and a revert under any other, as the contract deployed does. -/
def column : Kernel.Functions := [(0x5ed86d5c, pedersenPointsXChecked.kernel)]

end Starknet
