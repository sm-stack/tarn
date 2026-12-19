import Tarn.Prelude

namespace Tarn.StdlibTest
open Tarn.Surface

set_option maxRecDepth 4096

private def overflow := [0x4e,0x48,0x7b,0x71] ++ wordBytes 0x11
private def zeroDivisor := [0x4e,0x48,0x7b,0x71] ++ wordBytes 0x12

example : (Checked.add (W-1) 1 : May Nat) = .error overflow := rfl
example : (Checked.sub 0 1 : May Nat) = .error overflow := rfl
example : (Checked.mul (2^255) 2 : May Nat) = .error overflow := rfl
example : (Checked.mul 0 (W-1) : May Nat) = .ok 0 := rfl
example : (Checked.div 42 0 : May Nat) = .error zeroDivisor := rfl
example : (Checked.mod 42 0 : May Nat) = .error zeroDivisor := rfl
example : (Checked.mul 3 7 : May U256) = .ok 21 := rfl
example : (Checked.add (W-2) 1 : May Nat) = .ok (W-1) := rfl
example : (Checked.sub 5 5 : May Nat) = .ok 0 := rfl
example : (Checked.div 17 3 : May Nat) = .ok 5 := rfl
example : (Checked.mod 17 3 : May Nat) = .ok 2 := rfl

def failWith (code : Nat) : May (List Nat) := kernel_do
  if code = 0 then revertString! "invalid"
  evmPanic! code
plain_kernel failWith
example : failWith 17 = .error overflow := rfl
example : failWith 0 = .error (stringPayload "invalid") := rfl

def checkedMath (x y : U256) : May U256 := kernel_do
  let a ← Checked.add x y
  let b ← Checked.sub a y
  let c ← Checked.mul b y
  Checked.div c y
plain_kernel checkedMath

def checks (x y : Nat) : Pure (List Nat) := tarn_do
  if y == 0 then evmPanic! 0x12
  let z := wmod x y
  if z = 2 then evmPanic! 0x11
  if z = 1 then revertString! "é"
  return [z]
plain_kernel checks

private def blank (len : Nat) : Call := ⟨fun _ => 0, len, 0, {hash := fun _ => 0}⟩
example : checks 8 3 (blank 0) = .error overflow := by rfl'
example : checks 7 3 (blank 0) = .error
    ([8,195,121,160] ++ wordBytes 32 ++ wordBytes 2 ++ [195,169] ++ List.replicate 30 0) := by rfl'
example : (stringPayload "").length = 68 := rfl
example : (stringPayload "12345678901234567890123456789012").length = 100 := rfl
example : (stringPayload "123456789012345678901234567890123").length = 132 := rfl

example : reverse32 0xff12345678 = 0x78563412 := rfl
example : reverse64 0x0123456789abcdef = 0xefcdab8967452301 := rfl
example : reverse128 0x0102030405060708090a0b0c0d0e0f10 = 0x100f0e0d0c0b0a090807060504030201 := rfl
example : reverse256 0x0102 = 0x0201 <<< 240 := rfl
def reverseWord (x : Nat) := reverse256 x
plain_kernel reverseWord

buffer! State [valid : 1, point : 4, cache : 128]
example : State.size = 133 := rfl
example : State.valid = 0 := rfl
example : State.point 3 = 4 := rfl
example : State.cache 127 = 132 := rfl
example : State.get (State.set State.zeros State.valid 7) State.valid = 7 := rfl

/-- error: overlapping buffer fields -/
#guard_msgs in
buffer! Bad [a : 2, b : 1 @ 1]
/-- error: buffer must contain fewer than 2^32 words -/
#guard_msgs in
buffer! Bad [a : 4294967295, b : 1]
/-- error: buffer field width must be positive -/
#guard_msgs in
buffer! Bad [a : 0]

def workspace (i x : Nat) : Pure (List Nat) := tarn_do
  let a ← State.write State.zeros (State.point i) x
  return [← State.read a (State.point 2)]
plain_kernel workspace

def direct (i x : Nat) : Pure (List Nat) := tarn_do
  let mut a := Array.replicate 133 0
  unchecked do
    a[wadd 1 i] := x
    return [a[3]!]
plain_kernel direct
example : workspace.kernel = direct.kernel := rfl

table! squares : Array Nat := (Array.range 5).map (fun i => i*i)
example : squares = (Array.range 5).map (fun i => i*i) := squares_eq
/-- info: 'Tarn.StdlibTest.squares_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms squares_eq
example : ∀ i, i < squares.size → squares[i]! < 17 := squares_lt
example : squares = #[0,1,4,9,16] := rfl
def lookup (i : Nat) : May (List Nat) := pure [squares[i]!]
def literal (i : Nat) : May (List Nat) := pure [(#[0,1,4,9,16] : Array Nat)[i]!]
plain_kernel lookup
plain_kernel literal
example : lookup.kernel = literal.kernel := rfl

/-- error: a literal array has fewer than 2^32 entries, each below 2^256 -/
#guard_msgs in
table! invalid : Array Nat := #[2^256]

open Tarn.Surface.Pure
packedLayout! Header [n : u8, group keys : 2 * 4, group rows : n max 3 * 16,
  tag : le32, tail : be32] exact

def unpack : Pure (List Nat) := Header.parse fun h => tarn_do
  return [h.keys 1, h.rows 0, h.tag, h.tail, ← le32 (h.keys 1), ← le128 (h.rows 0)]
plain_kernel unpack

private def packet (len n : Nat) : Call :=
  ⟨fun i => if i == 0 then n else if i == 5 then 7 else if i == 9 then 8 else
      if i == 25 then 9 else if i == 29 then 10 else 0, len, 0, {hash := fun _ => 0}⟩
example : unpack (packet 33 1) = .ok [5,9,9,10 <<< 24,7,8] := by rfl'
example : unpack (packet 32 1) = .error [] := by rfl'
example : unpack (packet 34 1) = .error [] := by rfl'
example : unpack (packet 81 4) = .error [] := by rfl'
example : le64 5 (packet 33 1) = .ok (7 + (8 <<< 32)) := rfl

/-- error: group count must name an earlier scalar -/
#guard_msgs in
packedLayout! Bad [group rows : n max 2 * 16, n : u8] exact

/-- error: packed layout exceeds the word address space -/
#guard_msgs in
packedLayout! Bad [n : u256, group rows : n max
  0x8000000000000000000000000000000000000000000000000000000000000000 * 2] exact

-- Keep the manual Falcon-512 and leanSPHINCS-144 header decoders as
-- specifications, including guard order and the trailing-byte policy.
packedLayout! FalconHeader [len : u32, key : bytes 1024, nonpayable, salt : bytes 40,
  slice message : len max < 65536, rest payload] <
example {α : Type} (k : FalconHeader → Pure α) : FalconHeader.parse k = (tarn_do
    let len := wshr 224 (← Pure.loadWord 0)
    require! (← Pure.callValue) == 0
    require! len < 65536
    require! wadd 1068 len < (← Pure.calldataLength)
    k ⟨len, 4, 1028, 1068, wadd 1068 len⟩) := by
  conv => rhs; tarn_normalize
  rfl'

packedLayout! VerifyHead [nonpayable, tag : u32 == 0xf2fd7e98, args : bytes 160] <=
example {α : Type} (k : VerifyHead → Pure α) : VerifyHead.parse k = (tarn_do
    require! (← Pure.callValue) == 0
    let tag := wshr 224 (← Pure.loadWord 0)
    require! tag == 0xf2fd7e98
    require! 164 <= (← Pure.calldataLength)
    k ⟨tag, 4⟩) := by
  conv => rhs; tarn_normalize
  rfl'

packedLayout! Signature from 4 + offset max < 0x10000000000000000
  [len : u256, slice data : len max < 0x10000000000000000] <=
example {α : Type} (offset : Nat) (k : Signature → Pure α) : Signature.parse offset k = (tarn_do
    require! offset < 0x10000000000000000
    let len ← Pure.loadWord (wadd offset 4)
    require! len < 0x10000000000000000
    require! wadd (wadd offset len) 36 <= (← Pure.calldataLength)
    k ⟨len, wadd offset 36⟩) := by
  conv => rhs; tarn_normalize
  rfl'

end Tarn.StdlibTest

-- Exercise direct returns as well as operations bound inside a do block.
namespace Tarn.CheckedTest
open Tarn.Surface
@[external] def product (a b : U256) : May U256 := Checked.mul a b
@[external] def quotient (a b : U256) : Pure U256 := Checked.div a b
run_cmd do discard <| Prelude.exportContract `Tarn.CheckedTest.router
plain_kernel router.entry
end Tarn.CheckedTest

namespace LibraryFrameTest
open Tarn Tarn.Surface
attribute [internal] Tarn.Surface.ByteSwap.reverse32
def swapped : Pure (List Nat) := tarn_do
  return [ByteSwap.reverse32 (← Pure.loadWord 0)]
set_option tarn.scalarFrames true in
plain_kernel swapped
example : swapped.fns.length = 1 := by decide +kernel
end LibraryFrameTest
