import Tarn

namespace Tarn.SurfaceAbiTest

structure Receipt where
  owner : Address
  accepted : Bool

def submit [CallCtx] (_ : Surface.CallBytes) (_ : Array Bytes32) (n : U256)
    (pair : Address × Bool) : May (Receipt × U256) :=
  pure (⟨pair.1, pair.2⟩, n)

def commitment (owner : Address) (data : Surface.CallBytes) : Surface.Pure Bytes32 := tarn_do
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

def ambiguous (x : Nat) : U256 := .ofNat x
/-- error: cannot infer ABI type for Nat. Use U256 for an unsigned word or give an explicit signature in contract -/
#guard_msgs in
contract badEntry [ambiguous]

end Tarn.SurfaceAbiTest

namespace Tarn.SurfaceAbiTest.Packed
open Tarn.Surface Tarn.Surface.Pure

set_option maxRecDepth 4096

private def blank (size : Nat) : Call := ⟨fun _ => 0, size, 0, {hash := fun _ => 0}⟩

packedLayout! Scalars [a : u8, b : u16, c : u32, d : u64, e : u128, f : u256] exact

example : Scalars.read (blank 63) = .ok ⟨0,0,0,0,0,0⟩ := by rfl'
example : Scalars.read (blank 62) = .error [] := by rfl'
example : Scalars.read (blank 64) = .error [] := by rfl'

packedLayout! Bounded [n : u16, nonpayable, slice body : n max < 256, rest tail] <

-- This also pins the single combined length check and the guard order.
set_option maxHeartbeats 2000000 in
example : Bounded.read = (tarn_do
    let n := wshr 240 (← Pure.loadWord 0)
    require! (← Pure.callValue) == 0
    require! n < 256
    require! wadd 2 n < (← Pure.calldataLength)
    return ⟨n, 2, wadd 2 n⟩ : Pure Bounded) := by
  conv => rhs; tarn_normalize
  rfl'
example : Bounded.read (blank 2) = .error [] := by rfl'
example : Bounded.read (blank 3) = .ok ⟨0,2,2⟩ := by rfl'
example : Bounded.read {blank 3 with value := 1} = .error [] := by rfl'

packedLayout! Relative from 4 + base max 32 [
  a : u8, slice x : a max <= 8, b : u8, slice y : b max 4, rest finalPos] <=

example : Relative.read 32 (blank 38) = .ok ⟨0,37,0,38,38⟩ := by rfl'
example : Relative.read 33 (blank 39) = .error [] := by rfl'
example : Relative.read (W - 1) (blank 38) = .error [] := by rfl'
example : Cursor.remaining 4 (blank 3) = .error [] := rfl
example : Cursor.skip 4 (W - 1) (blank 8) = .error [] := rfl
example : Cursor.takeWords 4 2 2 (blank 68) = .ok ((4,2),68) := rfl
example : Cursor.takeWords 4 (2^251) (2^251) (blank 4) = .error [] := rfl
example : Cursor.takeBytes 4 2 1 (blank 6) = .error [] := rfl
example : Cursor.requireEnd 4 (blank 5) = .error [] := rfl
example : Cursor.u64 1 (blank 9) = .ok (0,9) := rfl
example : Cursor.u128 1 (blank 16) = .error [] := rfl
example : Cursor.bytes32 1 (blank 33) = .ok (0,33) := rfl

open Lean in
run_cmd do
  let env ← getEnv
  let field := Parser.runParserCategory env `packedField
  unless (field "slice body : n max 8").isOk && !(field "slice body : n").isOk do
    throwError "a packed slice must specify a maximum length"

/-- error: slice length must name an earlier scalar -/
#guard_msgs in
packedLayout! Invalid [off : bytes 18, slice body : off max 8] exact

/-- error: rest must be the last field -/
#guard_msgs in
packedLayout! Invalid [rest tail, n : u8] exact

/-- error: packed layout exceeds the word address space -/
#guard_msgs in
packedLayout! Invalid [n : u256,
  slice body : n max 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff] exact

-- Each slice fits individually, but together they would wrap.
/-- error: packed layout exceeds the word address space -/
#guard_msgs in
packedLayout! Invalid [n : u256,
  slice x : n max 0x8000000000000000000000000000000000000000000000000000000000000000,
  slice y : n max 0x8000000000000000000000000000000000000000000000000000000000000000] <=

end Tarn.SurfaceAbiTest.Packed
