import Adder.Surface.Library
import Adder.Swar.Pack4x64
import Adder.Swar.BinPack
import Adder.Swar.Fields

namespace Adder.Swar

/-- Four independent results, least significant lane first. -/
abbrev Vec4 := Nat × Nat × Nat × Nat

def split4 (x : Nat) : Vec4 :=
  (wand x (2^64-1), get4 x 1, get4 x 2, wshr 192 x)

@[adder_leaf] def join4 (v : Vec4) : Nat :=
  wadd v.1 (wmul (2^64) (wadd v.2.1 (wmul (2^64) (wadd v.2.2.1 (wmul (2^64) v.2.2.2)))))

/-- Specify operations one lane at a time, with the original wire format. -/
def zip4 (op : Nat → Nat → Nat) (x y : Nat) :=
  let f i := op (get4 x i) (get4 y i)
  join4 (f 0, f 1, f 2, f 3)

def addLanes4 (p x y : Nat) := zip4 (Mod.add p) x y
@[adder_leaf] def xorLanes4 (x y : Nat) := zip4 wxor x y

namespace Proof

theorem join4_eq (f : Nat → Nat) (h : Bounded 4 (2^64) f) :
    join4 (f 0, f 1, f 2, f 3) = pack4 f := by
  have hw : pack4 f < 2^256 := word rfl h
  conv => rhs; rw [← Nat.mod_eq_of_lt hw]
  simp only [join4, wadd, wmul, Nat.mul_mod_mod, Nat.add_mod_mod]
  simp [pack4, pack]

theorem zip4_eq {op : Nat → Nat → Nat} {x y z : Nat} (hz : z < 2^256)
    (h : ∀ i, i < 4 → unpack4 z i = op (unpack4 x i) (unpack4 y i)) :
    z = zip4 op x y := by
  have e (i : Nat) (hi : i < 4) : op (get4 x i) (get4 y i) = unpack4 z i := by
    rw [get4_ok x hi, get4_ok y hi, h i hi]
  unfold zip4
  dsimp only
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide),
    join4_eq (unpack4 z) (digits 64 4 z)]
  exact (ofWord (b := 64) (n := 4) rfl hz).symm

end Proof

@[adder_fact] theorem range4_of_guard {p x : Nat} (hp : p ≤ 2^63)
    (hx : x < 2^256) (guarded : inRange4 p x ≠ 0) : InRange4 p x :=
  (inRange_ok (k := 63) (n := 4) rfl (by decide) hp hx).mp guarded

@[adder_refine ←] theorem addLanes4_eq {p x y : Nat} (hp : p ≤ 2^62)
    (hx : x < 2^256) (hy : y < 2^256) (a : InRange4 p x) (b : InRange4 p y) :
    addMod4 p x y = addLanes4 p x y :=
  Proof.zip4_eq (z := addMod4 p x y) (op := Mod.add p)
    (Nat.mod_lt _ (Nat.two_pow_pos _)) (fun _ hi => addMod4_ok hp hx hy a b hi)

@[adder_refine ←] theorem xorLanes4_eq {x y : Nat} (hx : x < 2^256) (hy : y < 2^256) :
    addBin x y = xorLanes4 x y := by
  apply Proof.zip4_eq (op := wxor) (Nat.xor_lt_two_pow hx hy)
  intro i _
  change (x ^^^ y) / 2^(64*i) % 2^64 = _ ^^^ _
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow]
  rfl

/-- Successive scalar multiplications of four separate words. -/
def scale4 (s : Nat) (v : Vec4) : Vec4 :=
  (wmul v.1 s, wmul v.2.1 s, wmul v.2.2.1 s, wmul v.2.2.2 s)

def scaleRounds4 (n s : Nat) (v : Vec4) := iterate n v (fun _ => scale4 s)

def packedRounds4 (n s x : Nat) := iterate n x (fun _ z => wmul z s)

namespace Proof

def four (f : Nat → Nat) : Vec4 := (f 0, f 1, f 2, f 3)

theorem rounds {s n : Nat} (f : Nat → Nat) (hs : s < 16)
    (h : Bounded 4 (2^64 / 16^n) f) :
    split4 (packedRounds4 n s (pack4 f)) = scaleRounds4 n s (four f) := by
  induction n generalizing f with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one] at h
    have e (i : Nat) (hi : i < 4) : get4 (pack4 f) i = f i :=
      (get4_ok _ hi).trans (unpack_pack4 h hi)
    have low : wand (pack4 f) (2^64-1) = f 0 := by
      simpa [get4, wshr, wmul] using e 0 (by decide)
    have high : wshr 192 (pack4 f) = f 3 := by
      have hw : pack4 f < 2^256 := word rfl h
      have fit : pack4 f / 2^192 < 2^64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hw
      exact (Nat.mod_eq_of_lt fit).symm.trans (unpack_pack4 h (by decide : 3 < 4))
    exact Prod.ext low (Prod.ext (e 1 (by decide))
      (Prod.ext (e 2 (by decide)) high))
  | succ n ih =>
    let g i := f i * s
    have hg : Bounded 4 (2^64 / 16^n) g := by
      intro i hi
      have hf := h i hi
      rw [Nat.pow_succ 16, ← Nat.div_div_eq_div_mul] at hf
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hs))
        (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hf (by decide)) (Nat.div_mul_le_self _ _))
    have fit : Bounded 4 (2^64) g :=
      fun i hi => Nat.lt_of_lt_of_le (hg i hi) (Nat.div_le_self ..)
    have step : wmul (pack4 f) s = pack4 g := mul rfl s fit
    have e (i : Nat) (hi : i < 4) : wmul (f i) s = g i :=
      Nat.mod_eq_of_lt (Nat.lt_trans (fit i hi) (by decide : 2^64 < 2^256))
    have sv : scale4 s (four f) = four g :=
      Prod.ext (e 0 (by decide)) (Prod.ext (e 1 (by decide))
        (Prod.ext (e 2 (by decide)) (e 3 (by decide))))
    change split4 (packedRounds4 n s (wmul (pack4 f) s)) = scaleRounds4 n s (scale4 s (four f))
    rw [step, sv, ih g hg]
end Proof

@[adder_refine ←] theorem scaleRounds4_eq {n s a b c d : Nat} (hn : n < 9) (hs : s < 16)
    (ha : a < 4294967296) (hb : b < 4294967296) (hc : c < 4294967296) (hd : d < 4294967296) :
    split4 (packedRounds4 n s (join4 (a,b,c,d))) = scaleRounds4 n s (a,b,c,d) := by
  let f (i : Nat) := if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  have small : Bounded 4 (2^32) f := by
    intro i _
    unfold f
    split <;> first | assumption | split <;> first | assumption | split <;> assumption
  have bound : 2^32 ≤ 2^64 / 16^n := by
    apply (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mpr
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 16)
      (show n ≤ 8 by omega))) (by decide)
  have h : Bounded 4 (2^64 / 16^n) f := fun i hi => Nat.lt_of_lt_of_le (small i hi) bound
  have eq : join4 (a,b,c,d) = pack4 f :=
    Proof.join4_eq f (fun i hi => Nat.lt_trans (small i hi) (by decide))
  rw [eq]
  exact Proof.rounds f hs h

end Adder.Swar
