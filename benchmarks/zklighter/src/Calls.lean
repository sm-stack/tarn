import Tarn.Precompiles
import Tarn.Prelude
open Tarn.Core
open Tarn.Surface

-- All points use EIP-2537 order, high limb before low limb.
structure Point where
  xh : Nat
  xl : Nat
  yh : Nat
  yl : Nat

-- gnark's error_mod_exp declares 12 bytes but writes all 13. Keep the
-- trailing 'p' in the padding for byte-for-byte revert compatibility.
private def badPower := (stringPayload "error mod exp").set 67 12

def powerMod (base exponent modulus : Nat) : Pure Nat := tarn_do
  let some w ← precompile .modexp (List.flatMap Tarn.wordBytes [32, 32, 32, base, exponent, modulus]) | revert! badPower
  return w

private def limb (xs : Array Nat) (i : Nat) : Pure Nat := tarn_do
  let some value ← preArray .bls12G1Msm xs 0 xs.size i | revert! stringPayload "error ec operation"
  return value

def msmWords (xs : Array Nat) : Pure (Nat × Nat × Nat × Nat) := tarn_do
  return (← limb xs 1, ← limb xs 2, ← limb xs 3, ← limb xs 4)

def batchHash (xs : List Nat) : Pure Nat := tarn_do
  let some value ← precompile .sha256 (List.flatMap Tarn.wordBytes xs) | revert! stringPayload "error random gen kzg"
  return value
