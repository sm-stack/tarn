import Adder.Swar

namespace Adder.SwarTest
open Swar

-- The top bit of a lane must be checked before the biased addition.
example : inRange4 BabyBear (BabyBear * 2^192) = 0 := by decide +kernel
example : inRange8 Falcon (2^255) = 0 := by decide +kernel
example : inRange8 MLDSA (MLDSA * 2^96) = 0 := by decide +kernel
example : inRange16 MLKEM (MLKEM * 2^240) = 0 := by decide +kernel
example : inRange8 MLDSA (broadcast 32 8 (MLDSA-1)) = 1 := by decide +kernel
example : inRange4 KoalaBear (broadcast 64 4 (KoalaBear-1)) = 1 := by decide +kernel
example : inRange16 Falcon (2^256-1) = 0 := by decide +kernel

example : get4 (set4 7 3 42) 3 = 42 := by decide +kernel
example : get4 (set4 7 3 42) 0 = 7 := by decide +kernel
example : bswap4x64 0x0123456789abcdef0000000000000001 =
    0xefcdab89674523010100000000000000 := by decide +kernel
example : bswap8x32 0xabcdef0102030405 = 0x01efcdab05040302 := by decide +kernel
example : bswap16x16 0xabcdef0102030405 = 0xcdab01ef03020504 := by decide +kernel
example : widen 0x0004000300020001 = (0x300000001,0x400000002) := by decide +kernel
example : narrow 0xaffff 0xabcd1234 = 0x1234ffff := by decide +kernel
example : add16 (2^256-1) (broadcast 16 16 1) = 0 := by decide +kernel

example : addMod4 M31 (broadcast 64 4 (M31-1)) (broadcast 64 4 1) = 0 := by decide +kernel
example : subMod4 BabyBear 0 1 = BabyBear-1 := by decide +kernel
example : mulScalarMod4 KoalaBear (KoalaBear-1) (broadcast 64 4 (KoalaBear-1)) =
    ones 64 4 := by decide +kernel
example : mulScalarMod4 BabyBear 0 (broadcast 64 4 123) = 0 := by decide +kernel
example : addMod8 MLDSA (broadcast 32 8 (MLDSA-1)) (ones 32 8) = 0 := by decide +kernel
example : subMod8 MLDSA 0 (ones 32 8) = broadcast 32 8 (MLDSA-1) := by decide +kernel
example : mulScalarMod8 Falcon (Falcon-1) (broadcast 32 8 (Falcon-1)) =
    ones 32 8 := by decide +kernel
example : mulScalarMod8 MLKEM 2 (pack8 (fun i => 3328-i)) =
    pack8 (fun i => 3327-2*i) := by decide +kernel

example : getNibble (splatNibble 13) 63 = 13 := by decide +kernel
example : addBin 0xff00 0x0ff0 = 0xf0f0 := by decide +kernel
example : mulF16Bitslice ⟨0,0,0,2^255⟩ ⟨0,2^255,0,0⟩ =
    ⟨2^255,2^255,0,0⟩ := by decide +kernel
-- AES example 0x57 · 0x83 = 0xc1.
example : mulF256Bitslice ⟨⟨1,1,1,0⟩,1,0,1,0⟩ ⟨⟨1,1,0,0⟩,0,0,0,1⟩ =
    ⟨⟨1,0,0,0⟩,0,0,1,1⟩ := by decide +kernel

section
open Adder.Prelude

def checked (cd : Call) : May (List Word) := kernel_do
  let mut buf : Array Word := zeros 2
  for i in [0:2] do
    let x := cd (32 * i)
    require! inRange8 Falcon x
    buf[i] := mulScalarMod8 Falcon 7 x
  let z := widen (bswap16x16 (cd 64))
  return [buf[0], buf[1], narrow z.1 z.2, set4 (cd 96) 1 42]

plain_kernel checked

set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
def binary8 (cd : Call) : May (List Word) := kernel_do
  let a : Slice8 := ⟨⟨cd 0, cd 32, cd 64, cd 96⟩, cd 128, cd 160, cd 192, cd 224⟩
  let b : Slice8 := ⟨⟨cd 256, cd 288, cd 320, cd 352⟩, cd 384, cd 416, cd 448, cd 480⟩
  let z := mulF256Bitslice a b
  return [z.c0, z.c1, z.c2, z.c3, z.c4, z.c5, z.c6, z.c7]
plain_kernel binary8
end

/-- info: 'Adder.SwarTest.binary8.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms binary8.outcome

/-- info: 'Adder.SwarTest.checked.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checked.outcome

/-- info: 'Adder.Swar.addBin_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.addBin_ok

/-- info: 'Adder.Swar.getNibble_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.getNibble_ok

/-- info: 'Adder.Swar.splatNibble_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.splatNibble_ok

/-- info: 'Adder.Swar.mulF16Bitslice_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.mulF16Bitslice_ok

/-- info: 'Adder.Swar.mulF256Bitslice_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.mulF256Bitslice_ok

/-- info: 'Adder.Swar.bswap16x16_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.bswap16x16_ok

/-- info: 'Adder.Swar.bswap8x32_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.bswap8x32_ok

/-- info: 'Adder.Swar.bswap4x64_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.bswap4x64_ok

/-- info: 'Adder.Swar.unpack_pack16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.unpack_pack16

/-- info: 'Adder.Swar.inRange16_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.inRange16_iff

/-- info: 'Adder.Swar.mask16_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.mask16_ok

/-- info: 'Adder.Swar.widen_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.widen_ok

/-- info: 'Adder.Swar.narrow_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.narrow_ok

/-- info: 'Adder.Swar.narrow_widen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.narrow_widen

/-- info: 'Adder.Swar.add16_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.add16_ok

/-- info: 'Adder.Swar.unpack_pack4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.unpack_pack4

/-- info: 'Adder.Swar.inRange4_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.inRange4_iff

/-- info: 'Adder.Swar.addMod4_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.addMod4_ok

/-- info: 'Adder.Swar.subMod4_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.subMod4_ok

/-- info: 'Adder.Swar.mulScalar4_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.mulScalar4_ok

/-- info: 'Adder.Swar.mulScalarMod4_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.mulScalarMod4_ok

/-- info: 'Adder.Swar.get4_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.get4_ok

/-- info: 'Adder.Swar.set4_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.set4_ok

/-- info: 'Adder.Swar.unpack_pack8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.unpack_pack8

/-- info: 'Adder.Swar.inRange8_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.inRange8_iff

/-- info: 'Adder.Swar.addMod8_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.addMod8_ok

/-- info: 'Adder.Swar.subMod8_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.subMod8_ok

/-- info: 'Adder.Swar.mulScalar8_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.mulScalar8_ok

/-- info: 'Adder.Swar.mulScalarMod8_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.mulScalarMod8_ok

/-- info: 'Adder.Swar.broadcast_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.broadcast_ok

/-- info: 'Adder.Swar.inRange_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.inRange_ok

/-- info: 'Adder.Swar.mulAdd4_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.mulAdd4_ok

/-- info: 'Adder.Swar.mulAdd8_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Swar.mulAdd8_ok

-- Fail the build if any SWAR proof acquires an extra dependency.
open Lean in
run_cmd do
  for (name, info) in (← getEnv).constants do
    if ((`Adder.Swar).isPrefixOf name || (`Adder.Library).isPrefixOf name) && info.isTheorem then
      for ax in ← collectAxioms name do
        unless ax == ``propext || ax == ``Quot.sound do
          throwError "{name} depends on {ax}"

end Adder.SwarTest

namespace Adder.LibraryTest
open Swar
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

def residue (x : Nat) := wmod x 16

@[local adder_refine ←] theorem residue_eq {x : Nat} (h : x ≤ 15 ∧ x < 2^256) : x = residue x := by
  exact (Nat.mod_eq_of_lt (show x < 16 by omega)).symm

section
open Adder.Prelude

def observable (cd : Call) : May (List Word) := kernel_do
  let x := arg0 cd
  require! x <= 15
  return [keccak cd [residue x, xorLanes4 (arg1 cd) (Prelude.argWord cd 2 + 1)],
    residue (wand (cd 100) 15), residue (cd 132)]

-- The same call in a sibling branch must keep the original reduction.
def scopedGuards (cd : Call) : May (List Word) := kernel_do
  if cd 4 = 0 then
    require! cd 36 <= 15
    return [residue (cd 36)]
  else return [residue (cd 36)]

def counted (cd : Call) : May (List Word) := kernel_do
  let mut x := residue (wmod (cd 4) 16)
  for _ in [0:cd 36] do
    x := x + 1
  return [x]

run_cmd do
  for n in [`Adder.LibraryTest.observable, `Adder.LibraryTest.scopedGuards, `Adder.LibraryTest.counted] do
    unless ← Library.refineEntry n do throwError "no library equation applied to {n}"

example (cd : Call) : observable.refined cd = (do
    require! cd 4 <= 15
    return [keccak cd [cd 4, addBin (cd 36) (Prelude.argWord cd 2 + 1)],
      wand (cd 100) 15, residue (cd 132)]) := rfl

example (cd : Call) : scopedGuards.refined cd = (do
    if cd 4 = 0 then
      require! cd 36 <= 15
      return [cd 36]
    else return [residue (cd 36)]) := rfl

example (cd : Call) : counted.kernel.outcome cd = Outcome.of (counted cd) := counted.outcome cd
end

open Lean in
run_cmd do
  for n in [``observable.outcome, ``scopedGuards.outcome, ``counted.outcome] do
    for dep in ← collectAxioms n do
      unless dep == ``propext || dep == ``Quot.sound do
        throwError "{n} depends on {dep}"

end Adder.LibraryTest
