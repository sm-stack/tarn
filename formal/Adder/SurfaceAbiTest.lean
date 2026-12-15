import Adder.Prelude

namespace Adder.SurfaceAbiTest

structure Receipt where
  owner : Address
  accepted : Bool

def submit [CallCtx] (_ : Surface.BytesSlice) (_ : Array Bytes32) (n : U256)
    (pair : Address × Bool) : May (Receipt × U256) :=
  pure (⟨pair.1, pair.2⟩, n)

def commitment (owner : Address) (data : Surface.BytesSlice) : Surface.View Bytes32 := do
  let tag ← data.readBytes18 0
  Surface.keccak (owner, tag)

def echo (_ : Call) (r : Receipt) : Receipt := r
def ping : Unit := ()
def reset : May Unit := pure ()
def hashes (xs : CallArray Bytes32) := xs

open Lean in
run_cmd do
  for (decl, expected) in [
      (``submit, "submit(bytes,bytes32[],uint256,(address,bool))((address,bool),uint256)"),
      (``commitment, "commitment(address,bytes)(bytes32)"),
      (``echo, "echo((address,bool))((address,bool))"),
      (``ping, "ping()()"), (``reset, "reset()()"), (``hashes, "hashes(bytes32[])(bytes32[])")] do
    let sig ← Lean.Elab.Command.liftTermElabM <| ABI.inferSignature decl
    unless sig == expected do throwError "expected {expected}, got {sig}"
  for n in [``ABI.size_tabulate, ``ABI.read_tabulate, ``ABI.default_tabulate,
            ``ABI.bang_tabulate, ``ABI.selectWord] do
    for dep in ← collectAxioms n do
      unless [``propext, ``Quot.sound].contains dep do throwError "{n} depends on {dep}"

/-- error: cannot infer ABI type for Nat. Use U256 for an unsigned word or give an explicit @[abi "..."] -/
#guard_msgs in
@[external] def ambiguous (x : Nat) : U256 := .ofNat x

end Adder.SurfaceAbiTest
