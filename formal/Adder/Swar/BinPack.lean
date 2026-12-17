import Adder.Swar.Core

namespace Adder.Swar

def addBin (x y : Bin256) : Bin256 := wxor x y

theorem addBin_ok (x y j : Nat) :
    (addBin x y).testBit j = (x.testBit j ^^ y.testBit j) := Nat.testBit_xor ..

def getNibble (x i : Nat) := wand (wshr (wmul 4 i) x) 15
def splatNibble (v : Nat) := broadcast 4 64 v

theorem getNibble_ok (x : Nat) {i : Nat} (hi : i < 64) :
    getNibble x i = lane 4 x i := by
  rw [getNibble, wmul, Nat.mod_eq_of_lt (by omega), wshr, ite_eq_left (by omega)]
  exact and_low 4 _

theorem splatNibble_ok {v i : Nat} (hv : v < 16) (hi : i < 64) :
    getNibble (splatNibble v) i = v := by
  rw [getNibble_ok _ hi, splatNibble, Proof.splat (by decide : 4*64 = 256) hv]
  exact Proof.lane_pack (fun _ _ => hv) hi

/-- Polynomial coefficients in increasing degree. Each word holds one
    coefficient of 256 independent field elements. -/
structure Poly4 (α : Type) where
  c0 : α
  c1 : α
  c2 : α
  c3 : α
  deriving DecidableEq

structure Poly8 (α : Type) extends Poly4 α where
  c4 : α
  c5 : α
  c6 : α
  c7 : α
  deriving DecidableEq

abbrev Slice4 := Poly4 Bin256
abbrev Slice8 := Poly8 Bin256

namespace Poly4
variable {α : Type}

def zip (op : α → α → α) (a b : Poly4 α) : Poly4 α :=
  ⟨op a.c0 b.c0, op a.c1 b.c1, op a.c2 b.c2, op a.c3 b.c3⟩

def scale (op : α → α → α) (a : Poly4 α) (v : α) : Poly4 α :=
  ⟨op a.c0 v, op a.c1 v, op a.c2 v, op a.c3 v⟩

/-- Multiply by X, replacing X⁴ with X + 1. -/
def shift (plus : α → α → α) (a : Poly4 α) : Poly4 α :=
  ⟨a.c3, plus a.c0 a.c3, a.c1, a.c2⟩

/-- Horner evaluation of a·b in the polynomial quotient. -/
def product (plus times : α → α → α) (a b : Poly4 α) :=
  let z := scale times a b.c3
  let z := zip plus (shift plus z) (scale times a b.c2)
  let z := zip plus (shift plus z) (scale times a b.c1)
  zip plus (shift plus z) (scale times a b.c0)

def atBit (a : Slice4) (j : Nat) : Poly4 Bool :=
  ⟨a.c0.testBit j, a.c1.testBit j, a.c2.testBit j, a.c3.testBit j⟩

theorem bit_zip (a b : Slice4) (j : Nat) :
    atBit (zip wxor a b) j = zip Bool.xor (atBit a j) (atBit b j) := by
  simp only [atBit, zip, show wxor = fun x y : Nat => x ^^^ y from rfl, Nat.testBit_xor]

theorem bit_scale (a : Slice4) (v j : Nat) :
    atBit (scale wand a v) j = scale Bool.and (atBit a j) (v.testBit j) := by
  simp only [atBit, scale, show wand = fun x y : Nat => x &&& y from rfl, Nat.testBit_and]

theorem bit_shift (a : Slice4) (j : Nat) :
    atBit (shift wxor a) j = shift Bool.xor (atBit a j) := by
  simp only [atBit, shift, show wxor = fun x y : Nat => x ^^^ y from rfl, Nat.testBit_xor]
end Poly4

namespace Poly8
variable {α : Type}

def zip (op : α → α → α) (a b : Poly8 α) : Poly8 α :=
  ⟨a.toPoly4.zip op b.toPoly4, op a.c4 b.c4, op a.c5 b.c5, op a.c6 b.c6, op a.c7 b.c7⟩

def scale (op : α → α → α) (a : Poly8 α) (v : α) : Poly8 α :=
  ⟨a.toPoly4.scale op v, op a.c4 v, op a.c5 v, op a.c6 v, op a.c7 v⟩

/-- AES reduction, X⁸ = X⁴ + X³ + X + 1. -/
def shift (plus : α → α → α) (a : Poly8 α) : Poly8 α :=
  ⟨⟨a.c7, plus a.c0 a.c7, a.c1, plus a.c2 a.c7⟩, plus a.c3 a.c7, a.c4, a.c5, a.c6⟩

def product (plus times : α → α → α) (a b : Poly8 α) :=
  let z := scale times a b.c7
  let z := zip plus (shift plus z) (scale times a b.c6)
  let z := zip plus (shift plus z) (scale times a b.c5)
  let z := zip plus (shift plus z) (scale times a b.c4)
  let z := zip plus (shift plus z) (scale times a b.c3)
  let z := zip plus (shift plus z) (scale times a b.c2)
  let z := zip plus (shift plus z) (scale times a b.c1)
  zip plus (shift plus z) (scale times a b.c0)

def atBit (a : Slice8) (j : Nat) : Poly8 Bool :=
  ⟨a.toPoly4.atBit j, a.c4.testBit j, a.c5.testBit j, a.c6.testBit j, a.c7.testBit j⟩

theorem bit_zip (a b : Slice8) (j : Nat) :
    atBit (zip wxor a b) j = zip Bool.xor (atBit a j) (atBit b j) := by
  simp only [atBit, zip, Poly4.zip, Poly4.atBit, show wxor = fun x y : Nat => x ^^^ y from rfl, Nat.testBit_xor]

theorem bit_scale (a : Slice8) (v j : Nat) :
    atBit (scale wand a v) j = scale Bool.and (atBit a j) (v.testBit j) := by
  simp only [atBit, scale, Poly4.scale, Poly4.atBit, show wand = fun x y : Nat => x &&& y from rfl, Nat.testBit_and]

theorem bit_shift (a : Slice8) (j : Nat) :
    atBit (shift wxor a) j = shift Bool.xor (atBit a j) := by
  simp only [atBit, Poly4.atBit, shift, show wxor = fun x y : Nat => x ^^^ y from rfl, Nat.testBit_xor]
end Poly8

@[adder_leaf] def mulF16Bitslice (a b : Slice4) := Poly4.product wxor wand a b
def mulF256Bitslice (a b : Slice8) := Poly8.product wxor wand a b

theorem mulF16Bitslice_ok (a b : Slice4) (j : Nat) :
    (mulF16Bitslice a b).atBit j = Poly4.product Bool.xor Bool.and (a.atBit j) (b.atBit j) := by
  simp only [mulF16Bitslice, Poly4.product, Poly4.bit_zip, Poly4.bit_shift, Poly4.bit_scale]
  rfl

theorem mulF256Bitslice_ok (a b : Slice8) (j : Nat) :
    (mulF256Bitslice a b).atBit j = Poly8.product Bool.xor Bool.and (a.atBit j) (b.atBit j) := by
  simp only [mulF256Bitslice, Poly8.product, Poly8.bit_zip, Poly8.bit_shift, Poly8.bit_scale]
  rfl

end Adder.Swar
