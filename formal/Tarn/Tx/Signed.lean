/- Statement definitions for signed words in a stateful project: the names of
   the types, constants, casts, and the signed field of a storage word. The
   type itself is `IntN` in `Surface/Types`: a word that holds the number in
   two's complement, extended to 256 bits. Its checked `+`, `-`, `*`, `/` and
   `%` are `signedAdd` to `signedMod` in `Surface/Checked`. -/
import Tarn.Tx.Actions
import Tarn.Surface.Checked

namespace Tarn.Tx

/-! `I128` and `I256` are in `Surface/Types`. -/
abbrev I8 := IntN 8
abbrev I16 := IntN 16
abbrev I24 := IntN 24
abbrev I32 := IntN 32
abbrev I40 := IntN 40
abbrev I48 := IntN 48
abbrev I56 := IntN 56
abbrev I64 := IntN 64
abbrev I72 := IntN 72
abbrev I80 := IntN 80
abbrev I88 := IntN 88
abbrev I96 := IntN 96
abbrev I104 := IntN 104
abbrev I112 := IntN 112
abbrev I120 := IntN 120
abbrev I136 := IntN 136
abbrev I144 := IntN 144
abbrev I152 := IntN 152
abbrev I160 := IntN 160
abbrev I168 := IntN 168
abbrev I176 := IntN 176
abbrev I184 := IntN 184
abbrev I192 := IntN 192
abbrev I200 := IntN 200
abbrev I208 := IntN 208
abbrev I216 := IntN 216
abbrev I224 := IntN 224
abbrev I232 := IntN 232
abbrev I240 := IntN 240
abbrev I248 := IntN 248

/-- The low `bits` bits of a word as a signed number: moved to the top, and
    back with copies of the sign. -/
def signExtend (bits w : Nat) : Nat := sarW (256-bits) (wshl (256-bits) w)

private theorem shl_lt (s w : Nat) : wshl s w < W := by
  unfold wshl
  split
  · exact Nat.mod_lt _ (by decide)
  · decide

theorem signExtend_lt (bits w : Nat) : signExtend bits w < W := Kernel.sarW_lt _ (shl_lt ..)

/-- The signed field of `bits` bits that starts at bit `shift` of a storage
    word. Whatever lies above and below it is dropped. -/
def IntN.field (bits shift : Nat) (w : U256) : IntN bits :=
  ⟨sarW (256-bits) (wshl (256-bits-shift) w.val),Kernel.sarW_lt _ (shl_lt ..)⟩

end Tarn.Tx

namespace Tarn.IntN
variable {n : Nat}

/-- A constant: `(.ofInt (-887272) : I24)`. One that does not fit is an error
    of Lean. `-x` has no meaning here, see `neg`. -/
def ofInt {bits : Nat} (x : Int)
    (_fits : -((2^(bits-1) : Nat) : Int) ≤ x ∧ x < ((2^(bits-1) : Nat) : Int) := by decide) : IntN bits :=
  ⟨(x % (W : Nat)).toNat,by
    have low := Int.emod_nonneg x (b := (W : Nat)) (by decide)
    have high := Int.emod_lt_of_pos x (b := (W : Nat)) (by decide)
    omega⟩

/-- `0 - x`, which panics for the least number as Solidity's `-x` does. -/
def neg (x : IntN n) : May (IntN n) := (0 : IntN n) - x

/-! ### Casts

One that keeps the number, or reverts with empty data. Solidity's own
`int24(x)` drops the high bits without a word, which is `IntN.ofWord x.val`. -/

/-- To `int<bits>`. To a wider type it always fits. -/
def toInt (bits : Nat) (x : IntN n) : May (IntN bits) :=
  if n ≤ bits ∨ Tx.signExtend bits x.val = x.val then pure ⟨x.val,x.bound⟩ else throw []

/-- To `uint<bits>`: not negative, and no more than fits. -/
def toUint (bits : Nat) (x : IntN n) : May U256 :=
  if sltW x.val 0 = 0 ∧ x.val ≤ 2^bits - 1 then pure ⟨x.val,x.bound⟩ else throw []

/-- To `int256`, which holds every signed number. -/
def toI256 (x : IntN n) : I256 := ⟨x.val,x.bound⟩

def toI8 (x : IntN n) : May (IntN 8) := x.toInt 8
def toI16 (x : IntN n) : May (IntN 16) := x.toInt 16
def toI24 (x : IntN n) : May (IntN 24) := x.toInt 24
def toI32 (x : IntN n) : May (IntN 32) := x.toInt 32
def toI56 (x : IntN n) : May (IntN 56) := x.toInt 56
def toI64 (x : IntN n) : May (IntN 64) := x.toInt 64
def toI128 (x : IntN n) : May (IntN 128) := x.toInt 128
def toU8 (x : IntN n) : May U256 := x.toUint 8
def toU16 (x : IntN n) : May U256 := x.toUint 16
def toU24 (x : IntN n) : May U256 := x.toUint 24
def toU32 (x : IntN n) : May U256 := x.toUint 32
def toU64 (x : IntN n) : May U256 := x.toUint 64
def toU128 (x : IntN n) : May U256 := x.toUint 128
def toU160 (x : IntN n) : May U256 := x.toUint 160
def toU256 (x : IntN n) : May U256 := x.toUint 256

end Tarn.IntN

namespace Tarn.Word256

/-- To `int<bits>`, for an unsigned word: below 2^(bits-1). -/
def toInt (bits : Nat) (x : U256) : May (IntN bits) :=
  if x.val ≤ 2^(bits-1) - 1 then pure ⟨x.val,x.bound⟩ else throw []

/-- To `uint<bits>`. The type stays U256, and the number fits. -/
def toUint (bits : Nat) (x : U256) : May U256 := if x.val ≤ 2^bits - 1 then pure x else throw []

def toI8 (x : U256) : May (IntN 8) := toInt 8 x
def toI16 (x : U256) : May (IntN 16) := toInt 16 x
def toI24 (x : U256) : May (IntN 24) := toInt 24 x
def toI32 (x : U256) : May (IntN 32) := toInt 32 x
def toI56 (x : U256) : May (IntN 56) := toInt 56 x
def toI64 (x : U256) : May (IntN 64) := toInt 64 x
def toI128 (x : U256) : May (IntN 128) := toInt 128 x
def toI256 (x : U256) : May (IntN 256) := toInt 256 x
def toU8 (x : U256) : May U256 := toUint 8 x
def toU16 (x : U256) : May U256 := toUint 16 x
def toU24 (x : U256) : May U256 := toUint 24 x
def toU32 (x : U256) : May U256 := toUint 32 x
def toU64 (x : U256) : May U256 := toUint 64 x
def toU128 (x : U256) : May U256 := toUint 128 x
def toU160 (x : U256) : May U256 := toUint 160 x

end Tarn.Word256
