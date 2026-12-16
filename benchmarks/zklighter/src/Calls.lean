import Adder.Precompiles
open Adder.Surface

-- All points use EIP-2537 order, high limb before low limb.
structure Point where
  xh : Nat
  xl : Nat
  yh : Nat
  yl : Nat

-- gnark emits Error(string), including the short length in error_mod_exp.
private def reason (s : String) (len : Nat := s.utf8ByteSize) :=
  Adder.selectorBytes 0x08c379a0 ++ Adder.wordBytes 32 ++ Adder.wordBytes len ++
    s.toUTF8.data.toList.map UInt8.toNat ++ List.replicate (32 - s.utf8ByteSize) 0

def wrongCount := reason "wrong number of public inputs"
def badInput := reason "inputs are bigger than r"
def wrongSize := reason "wrong proof size"
def badOpening := reason "openings bigger than r"
def badPoint := reason "error ec operation"
def badPair := reason "error pairing"
def badPower := reason "error mod exp" 12
def badHash := reason "error verify"
def badRandom := reason "error random gen kzg"

def powerMod (base exponent modulus : Nat) (cd : Adder.Call) : May Nat := do
  match Adder.modexpWord cd base exponent modulus with
  | none => throw badPower
  | some w => return w

private def limb (xs : Array Nat) (i : Nat) (cd : Adder.Call) : May Nat := do
  match Adder.Precompiles.preWordAt cd .bls12G1Msm (Adder.arrBytes xs 0 xs.size 32) i with
  | none => throw badPoint
  | some w => return w

def msmWords (xs : Array Nat) (cd : Adder.Call) : May (Nat × Nat × Nat × Nat) := do
  return (← limb xs 1 cd, ← limb xs 2 cd, ← limb xs 3 cd, ← limb xs 4 cd)

def batchHash (xs : List Nat) (cd : Adder.Call) : May Nat := do
  match Adder.precompileWord cd .sha256 (xs.flatMap Adder.wordBytes) with
  | none => throw badRandom
  | some w => return w
