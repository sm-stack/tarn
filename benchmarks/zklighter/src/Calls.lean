import Adder.Precompiles
import Adder.Surface.Checked
open Adder.Surface

-- All points use EIP-2537 order, high limb before low limb.
structure Point where
  xh : Nat
  xl : Nat
  yh : Nat
  yl : Nat

-- gnark's error_mod_exp declares 12 bytes but writes all 13. Keep the
-- trailing 'p' in the padding for byte-for-byte revert compatibility.
private def badPower := (stringPayload "error mod exp").set 67 12

def powerMod (base exponent modulus : Nat) (cd : Adder.Call) : May Nat := do
  match Adder.modexpWord cd base exponent modulus with
  | none => throw badPower
  | some w => return w

private def limb (xs : Array Nat) (i : Nat) (cd : Adder.Call) : May Nat := do
  match Adder.Precompiles.preWordAt cd .bls12G1Msm (Adder.arrBytes xs 0 xs.size 32) i with
  | none => revertString! "error ec operation"
  | some w => return w

def msmWords (xs : Array Nat) (cd : Adder.Call) : May (Nat × Nat × Nat × Nat) := do
  return (← limb xs 1 cd, ← limb xs 2 cd, ← limb xs 3 cd, ← limb xs 4 cd)

def batchHash (xs : List Nat) (cd : Adder.Call) : May Nat := do
  match Adder.precompileWord cd .sha256 (xs.flatMap Adder.wordBytes) with
  | none => revertString! "error random gen kzg"
  | some w => return w
