/- Bounds used to construct typed words. -/
import Tarn.Surface.Word
import Tarn.Proof.WordBounds

namespace Tarn.Kernel

theorem max_lt : 2^256 - 1 < 2^256 := by decide

theorem mod_word_lt (x : Nat) : x % 2^256 < 2^256 := Nat.mod_lt _ (by decide)
theorem mod_W_lt (x : Nat) : x % W < W := mod_word_lt x
theorem wadd_lt (x y : Nat) : wadd x y < 2^256 := mod_word_lt _
theorem wsub_lt (x y : Nat) : wsub x y < 2^256 := mod_word_lt _
theorem wmul_lt (x y : Nat) : wmul x y < 2^256 := mod_word_lt _

theorem wdiv_lt {x : Nat} (y : Nat) (hx : x < 2^256) : wdiv x y < 2^256 := by
  unfold wdiv
  split
  · decide
  exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) hx

theorem wmod_lt {x : Nat} (y : Nat) (hx : x < 2^256) : wmod x y < 2^256 := by
  unfold wmod
  split
  · decide
  exact Nat.lt_of_le_of_lt (Nat.mod_le ..) hx

theorem wnot_lt (x : Nat) : wnot x < 2^256 := by unfold wnot; omega

theorem wshl_lt (s x : Nat) : wshl s x < W := by
  unfold wshl
  split
  · exact mod_word_lt _
  · decide

theorem wshr_lt (s : Nat) {x : Nat} (hx : x < 2^256) : wshr s x < 2^256 := by
  unfold wshr
  split
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) hx
  · decide

theorem sarW_wshl_lt (a b x : Nat) : sarW a (wshl b x) < W :=
  sarW_lt _ (wshl_lt ..)

theorem address_lt (n : Nat) : wand n (2^160 - 1) < 2^160 :=
  Nat.and_lt_two_pow _ (by decide)

theorem byte_lt {x : Nat} (hx : x < 256) : x < 2^256 := Nat.lt_trans hx (by decide)

theorem ofInt_lt (x : Int) : (x % (W : Nat)).toNat < W := by
  have low := Int.emod_nonneg x (b := (W : Nat)) (by decide)
  have high := Int.emod_lt_of_pos x (b := (W : Nat)) (by decide)
  omega

theorem wmod_pos_lt (x p : Nat) [NeZero p] : wmod x p < p := by
  simp only [wmod, ite_eq_right (NeZero.ne p)]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))

theorem waddmod_lt (x y p : Nat) [NeZero p] : waddmod x y p < p := by
  simp only [waddmod, ite_eq_right (NeZero.ne p)]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))

theorem wmulmod_lt (x y p : Nat) [NeZero p] : wmulmod x y p < p := by
  simp only [wmulmod, ite_eq_right (NeZero.ne p)]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))

end Tarn.Kernel

namespace Tarn

theorem IntN.eqVal {bits : Nat} (x y : IntN bits) : x = y ↔ x.val = y.val := by
  cases x; cases y; simp

theorem Word256.eqVal {d : Domain} (a b : Word256 d) : (a = b) ↔ (a.val = b.val) := by
  cases a; cases b; simp

theorem Address.eqVal (a b : Address) : a = b ↔ a.val = b.val := by
  cases a; cases b; simp

end Tarn
