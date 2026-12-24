-- SPDX-License-Identifier: MIT
/- That FullMath.lean divides exactly: `mulDiv` is the quotient of the product
   of 512 bits rounded down, `mulDivRoundingUp` the same rounded up, and each
   reverts where that is no word or the divisor is 0, and nowhere else. -/
import FullMath

namespace FullMath
open Tarn Tarn.Tx

/-! ### The product -/

theorem high_eq {a b : Nat} (ha : a < 2^256) (hb : b < 2^256) : high a b = a * b / 2^256 := by
  have most : a * b ≤ (2^256-1) * (2^256-1) := Nat.mul_le_mul (by omega) (by omega)
  unfold high wmulmod wmul wsub wlt
  generalize a * b = n at most ⊢
  have parts := Nat.div_add_mod n (2^256)
  have low := Nat.mod_lt n (show 0 < 2^256 by decide)
  have few : n / 2^256 < 2^256 - 1 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
  generalize n / 2^256 = h at parts few ⊢
  generalize n % 2^256 = l at parts low ⊢
  have eq : n % (2^256-1) = (h + l) % (2^256-1) := by
    rw [show n = (2^256-1) * h + (h + l) by omega, Nat.mul_add_mod]
  rw [ite_eq_right (show ¬ 2^256-1 = 0 by decide), eq]
  by_cases c : h + l < 2^256-1
  · rw [show (h + l) % (2^256-1) = h + l by omega]
    dsimp only
    rw [ite_eq_right (show ¬ h + l < l by omega)]
    omega
  · rw [show (h + l) % (2^256-1) = h + l - (2^256-1) by omega]
    dsimp only
    rw [ite_eq_left (show h + l - (2^256-1) < l by omega)]
    omega

/-! ### The power of 2 in the divisor -/

private theorem disjoint : ∀ (n e : Nat), e < 2^n → e &&& (2^n - 1 - e) = 0
  | 0, e, h => by simp only [show e = 0 by omega, Nat.zero_and]
  | n+1, e, h => by
    have ih := disjoint n (e/2) (by omega)
    have half : (e &&& (2^(n+1) - 1 - e)) / 2 = 0 := by
      rw [Nat.and_div_two, show (2^(n+1) - 1 - e) / 2 = 2^n - 1 - e/2 by omega, ih]
    have last : (e &&& (2^(n+1) - 1 - e)) % 2 = 0 := by
      have := Nat.and_mod_two_pow (a := e) (b := 2^(n+1) - 1 - e) (n := 1)
      rw [Nat.pow_one] at this
      rw [this]
      rcases Nat.mod_two_eq_zero_or_one e with z | o
      · rw [z, Nat.zero_and]
      · rw [show (2^(n+1) - 1 - e) % 2 = 0 by omega, Nat.and_zero]
    omega

theorem lowest : ∀ (n d : Nat), 0 < d → d < 2^n →
    ∃ k o, k < n ∧ o % 2 = 1 ∧ d = 2^k * o ∧ d &&& (2^n - d) = 2^k
  | 0, d, pos, lt => absurd lt (by omega)
  | n+1, d, pos, lt => by
    have parity (b : Nat) : (d &&& b) % 2 = (d % 2 &&& b % 2) := by
      have := Nat.and_mod_two_pow (a := d) (b := b) (n := 1)
      rwa [Nat.pow_one] at this
    rcases Nat.mod_two_eq_zero_or_one d with z | o
    · obtain ⟨k,o,hk,odd,eq,low⟩ := lowest n (d/2) (by omega) (by omega)
      refine ⟨k+1,o,by omega,odd,?_,?_⟩
      · rw [Nat.pow_succ, Nat.mul_right_comm, ← eq]; omega
      · have half : (d &&& (2^(n+1) - d)) / 2 = 2^k := by
          rw [Nat.and_div_two, show (2^(n+1) - d) / 2 = 2^n - d/2 by omega, low]
        have last := parity (2^(n+1) - d)
        rw [z, Nat.zero_and] at last
        rw [show 2^(k+1) = 2 * 2^k by rw [Nat.pow_succ, Nat.mul_comm]]
        omega
    · refine ⟨0,d,by omega,o,by omega,?_⟩
      have half : (d &&& (2^(n+1) - d)) / 2 = 0 := by
        rw [Nat.and_div_two, show (2^(n+1) - d) / 2 = 2^n - 1 - d/2 by omega, disjoint n (d/2) (by omega)]
      have last := parity (2^(n+1) - d)
      rw [o, show (2^(n+1) - d) % 2 = 1 by omega] at last
      have : (1 &&& 1 : Nat) = 1 := rfl
      omega

/-- `mulDiv` divides `d` by that power, and what is left is odd. -/
theorem odd_part {d : Nat} (pos : 0 < d) (word : d < 2^256) : wdiv d (wand d (wsub 0 d)) % 2 = 1 := by
  obtain ⟨k,o,_,odd,eq,low⟩ := lowest 256 d pos word
  have : wand d (wsub 0 d) = 2^k := by
    rw [show wsub 0 d = 2^256 - d by unfold wsub; omega]
    exact low
  have tpos : 0 < 2^k := Nat.two_pow_pos k
  rw [this]
  unfold wdiv
  rw [ite_eq_right (by omega), eq, Nat.mul_div_cancel_left _ tpos, odd]

/-! ### The inverse -/

/-- If `x` inverts `o` modulo `m`, the next one does modulo `m * m`. -/
private theorem doubles {o x m : Nat} (big : 1 < m) (div : m * m ∣ 2^256) (h : o * x % m = 1) :
    o * better o x % (m * m) = 1 := by
  obtain ⟨j,w⟩ := div
  unfold better wmul wsub
  have u := Nat.div_add_mod (o * x) m
  rw [h] at u
  generalize o * x / m = c at u
  -- What the step multiplies by, and `o * x`, add up to 2 modulo 2^256.
  obtain ⟨e,sum⟩ : ∃ e, (2^256 + 2 - o * x % 2^256) % 2^256 + o * x = 2^256 * e + 2 := by
    have p := Nat.div_add_mod (o * x) (2^256)
    have l := Nat.mod_lt (o * x) (show 0 < 2^256 by decide)
    generalize o * x / 2^256 = c at p
    generalize o * x % 2^256 = l' at p l ⊢
    by_cases s : l' ≤ 2
    · exact ⟨c,by omega⟩
    · exact ⟨c+1,by omega⟩
  generalize (2^256 + 2 - o * x % 2^256) % 2^256 = v at sum ⊢
  have same : o * (x * v % 2^256) % (m * m) = o * x * v % (m * m) := by
    rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ ⟨j,w⟩, ← Nat.mul_mod, Nat.mul_assoc]
  rw [same]
  generalize o * x = y at u sum ⊢
  -- `y * v + (m * c)^2 = 2^256 * e * y + 1`
  have key : y * v + m * m * (c * c) = m * m * (j * (e * y)) + 1 := by
    have a : y * v + y * y = y * (2^256 * e) + y * 2 := by rw [← Nat.mul_add, sum, Nat.mul_add]
    have b : y * y + 1 = 2 * y + m * m * (c * c) := by
      rw [← u, Nat.add_mul, Nat.mul_add, Nat.mul_mul_mul_comm]
      omega
    have d : y * (2^256 * e) = m * m * (j * (e * y)) := by
      rw [w, Nat.mul_comm y, Nat.mul_assoc (m * m * j), Nat.mul_assoc (m * m)]
    omega
  have := congrArg (· % (m * m)) key
  simp only [Nat.add_mul_mod_self_left, Nat.mul_add_mod] at this
  rw [this]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le big (Nat.le_mul_of_pos_left m (by omega)))

private theorem first {o : Nat} (odd : o % 2 = 1) : o * wxor (wmul 3 o) 2 % 2^4 = 1 := by
  have all : ∀ r, r < 16 → r % 2 = 1 → r * ((3 * r % 2^4) ^^^ (2 % 2^4)) % 2^4 = 1 := by decide
  have low : wxor (wmul 3 o) 2 % 2^4 = (3 * (o % 16) % 2^4) ^^^ (2 % 2^4) := by
    show (wmul 3 o ^^^ 2) % 2^4 = _
    rw [Nat.xor_mod_two_pow]
    congr 1
    unfold wmul
    omega
  rw [Nat.mul_mod, low, ← all (o % 16) (by omega) (by omega), Nat.mul_mod (o % 16)]

private theorem step {o x k : Nat} (pos : 0 < k) (le : 2 * k ≤ 256) (h : o * x % 2^k = 1) :
    o * better o x % 2^(2*k) = 1 := by
  have sq : 2^k * 2^k = 2^(2*k) := by rw [← Nat.pow_add, Nat.two_mul]
  rw [← sq]
  exact doubles (Nat.one_lt_two_pow (by omega)) (sq ▸ Nat.pow_dvd_pow 2 le) h

/-- The six steps of `mulDiv`. -/
theorem inverse {o : Nat} (odd : o % 2 = 1) :
    o * better o (better o (better o (better o (better o (better o (wxor (wmul 3 o) 2)))))) % 2^256 = 1 :=
  step (k := 128) (by decide) (by decide) <| step (k := 64) (by decide) (by decide) <|
  step (k := 32) (by decide) (by decide) <| step (k := 16) (by decide) (by decide) <|
  step (k := 8) (by decide) (by decide) <| step (k := 4) (by decide) (by decide) (first odd)

/-! ### The quotient -/

theorem quotient_lt {n d : Nat} (pos : 0 < d) (fits : n / 2^256 < d) : n / d < 2^256 := by
  rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by decide)).mp fits

/-- The words of `mulDiv` after its tests. -/
def exact (h l r d x : Nat) : Nat :=
  let h := wsub h (wlt l r)
  let l := wsub l r
  let t := wand d (wsub 0 d)
  wmul (wor (wdiv l t) (wmul h (wadd (wdiv (wsub 0 t) t) 1))) x

theorem exact_eq {n d x : Nat} (pos : 0 < d) (word : d < 2^256) (fits : n / 2^256 < d)
    (inv : wdiv d (wand d (wsub 0 d)) * x % 2^256 = 1) :
    exact (n / 2^256) (n % 2^256) (n % d) d x = n / d := by
  have small := quotient_lt pos fits
  obtain ⟨k,o,hk,odd,eq,low⟩ := lowest 256 d pos word
  have back : wsub 0 d = 2^256 - d := by unfold wsub; omega
  have tpos : 0 < 2^k := Nat.two_pow_pos k
  have all : 2^256 = 2^k * 2^(256-k) := by rw [← Nat.pow_add]; congr 1; omega
  have half : 0 < 2^(256-k) := Nat.two_pow_pos _
  have tle : 2^k ≤ d := by rw [eq]; exact Nat.le_mul_of_pos_right _ (by omega)
  have twos : wand d (wsub 0 d) = 2^k := by rw [back]; exact low
  have rest : wdiv d (2^k) = o := by
    unfold wdiv
    rw [ite_eq_right (by omega), eq, Nat.mul_div_cancel_left _ tpos]
  rw [twos, rest] at inv
  have scale : wadd (wdiv (wsub 0 (2^k)) (2^k)) 1 = 2^(256-k) % 2^256 := by
    have : wsub 0 (2^k) = 2^k * (2^(256-k) - 1) := by
      unfold wsub
      rw [Nat.mul_sub, ← all]
      omega
    unfold wadd wdiv
    rw [ite_eq_right (by omega), this, Nat.mul_div_cancel_left _ tpos, Nat.sub_add_cancel half]
  -- The product less its remainder, in two words.
  have cut : 2^256 * wsub (n / 2^256) (wlt (n % 2^256) (n % d)) + wsub (n % 2^256) (n % d) = n / d * d := by
    have a := Nat.div_add_mod n (2^256)
    have b := Nat.div_add_mod' n d
    have c := Nat.mod_lt n pos
    have e := Nat.mod_lt n (show 0 < 2^256 by decide)
    generalize n / d * d = z at b ⊢
    unfold wsub wlt
    split <;> omega
  have lowLt : wsub (n % 2^256) (n % d) < 2^256 := Nat.mod_lt _ (by decide)
  unfold exact
  simp only [twos, scale]
  generalize wsub (n / 2^256) (wlt (n % 2^256) (n % d)) = h at cut ⊢
  generalize wsub (n % 2^256) (n % d) = l at cut lowLt ⊢
  generalize n / d = q at cut small ⊢
  rw [all] at cut
  -- Both words divided by `2^k`.
  have parts : 2^k * (2^(256-k) * h + l / 2^k) = 2^k * (q * o) ∧ l / 2^k < 2^(256-k) := by
    have dvd : l % 2^k = 0 := by
      have := congrArg (· % 2^k) cut
      simpa only [eq, Nat.mul_assoc, Nat.mul_add_mod, Nat.mul_left_comm q, Nat.mul_mod_right] using this
    have whole := Nat.div_add_mod l (2^k)
    refine ⟨?_,(Nat.div_lt_iff_lt_mul tpos).mpr (Nat.mul_comm .. ▸ all ▸ lowLt)⟩
    rw [Nat.mul_add, ← Nat.mul_assoc, show 2^k * (l / 2^k) = l by omega, cut, eq, Nat.mul_left_comm]
  have product := Nat.eq_of_mul_eq_mul_left tpos parts.1
  have joined : wor (wdiv l (2^k)) (wmul h (2^(256-k) % 2^256)) = q * o % 2^256 := by
    have shift : wmul h (2^(256-k) % 2^256) = 2^(256-k) * (h % 2^k) := by
      unfold wmul
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm h]
      conv => lhs; rw [all, Nat.mul_comm (2^k)]
      rw [Nat.mul_mod_mul_left]
    rw [shift, wdiv, ite_eq_right (by omega)]
    show l / 2^k ||| _ = _
    rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt parts.2, ← product]
    have : h % 2^k < 2^k := Nat.mod_lt _ tpos
    have split := Nat.div_add_mod h (2^k)
    have lt : 2^(256-k) * (h % 2^k) + l / 2^k < 2^256 := by
      have : 2^(256-k) * (h % 2^k + 1) ≤ 2^(256-k) * 2^k := Nat.mul_le_mul_left _ this
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ (2^k), ← all] at this
      have := parts.2
      omega
    conv => rhs; rw [← split, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2^(256-k)) (2^k), ← all, Nat.add_assoc, Nat.mul_add_mod]
    exact (Nat.mod_eq_of_lt lt).symm
  rw [joined]
  unfold wmul
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod, inv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt small]

/-! ### The two functions -/

/-- The checked quotient of U256, where the divisor is not 0. -/
theorem div_word (x y : U256) (nz : y.val ≠ 0) :
    (liftM (x / y : May U256) : Tx U256) = pure ⟨x.val / y.val,Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.bound⟩ := by
  have e : wadd (wdiv x.val y.val) 0 = x.val / y.val := by
    unfold wadd wdiv
    rw [ite_eq_right nz, Nat.add_zero]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.bound)
  show (liftM (if y.val = 0 then _ else Except.ok (⟨wadd (wdiv x.val y.val) 0,Nat.mod_lt _ (by decide)⟩ : U256)) : Tx U256) = _
  rw [ite_eq_right nz]
  simp only [e]
  rfl

theorem once_eq (x : Nat) (h : x < 2^256) : once x h = pure ⟨x,h⟩ := by
  unfold once
  rw [div_word _ _ (by decide)]
  simp only [show (1 : U256).val = 1 from rfl, Nat.div_one]

/-- `once` gives a word a name and does nothing else. -/
theorem once_bind {α : Type} (x : Nat) (h : x < 2^256) (k : U256 → Tx α) : (once x h >>= k) = k ⟨x,h⟩ :=
  (congrArg (· >>= k) (once_eq x h)).trans (Tx.pure_bind _ _)

private theorem same_word {x y : Nat} {hx : x < 2^256} {hy : y < 2^256} (e : x = y) :
    (pure (⟨x,hx⟩ : U256) : Tx U256) = pure ⟨y,hy⟩ := by subst e; rfl

private theorem accept {α : Type} {b : Bool} (h : b = true) (k : Unit → Tx α) : (Core.req b [] >>= k) = k () := by
  subst h; unfold Core.req; rfl

private theorem refuse {α : Type} {b : Bool} (h : b = false) (k : Unit → Tx α) : (Core.req b [] >>= k) = throw [] := by
  subst h; unfold Core.req; rfl

/-- `mulDiv` returns the quotient rounded down, if the divisor is not 0 and
    the quotient is a word. Otherwise it reverts with no data. -/
theorem mulDiv_exact (a b d : U256) : mulDiv a b d =
    if h : d.val ≠ 0 ∧ a.val * b.val / d.val < 2^256 then pure ⟨a.val * b.val / d.val,h.2⟩ else throw [] := by
  unfold mulDiv
  simp only [high_eq a.bound b.bound]
  by_cases top : a.val * b.val / 2^256 = 0
  · rw [ite_eq_left top]
    have small : a.val * b.val < 2^256 := by
      have := Nat.div_add_mod (a.val * b.val) (2^256)
      omega
    have low : wmul a.val b.val = a.val * b.val := Nat.mod_eq_of_lt small
    by_cases z : d.val = 0
    · rw [refuse (decide_eq_false (not_not_intro z)), dite_eq_right fun h => h.1 z]
    · rw [accept (decide_eq_true z), div_word _ _ z,
        dite_eq_left ⟨z,Nat.lt_of_le_of_lt (Nat.div_le_self ..) small⟩]
      simp only [low]
  · rw [ite_eq_right top]
    by_cases fits : a.val * b.val / 2^256 < d.val
    · rw [accept (decide_eq_true fits)]
      iterate 8 refine (once_bind _ _ _).trans ?_
      refine (once_eq _ _).trans ?_
      have pos : 0 < d.val := by omega
      have small := quotient_lt pos fits
      rw [dite_eq_left ⟨Nat.ne_of_gt pos,small⟩]
      have odd : wdiv d.val (wand d.val (wsub 0 d.val)) % 2 = 1 := odd_part pos d.bound
      have eq := exact_eq pos d.bound fits (inverse odd)
      have rem : wmulmod a.val b.val d.val = a.val * b.val % d.val := ite_eq_right (Nat.ne_of_gt pos)
      rw [← rem, ← high_eq a.bound b.bound] at eq
      exact same_word eq
    · rw [refuse (decide_eq_false fits), dite_eq_right]
      intro h
      have pos : 0 < d.val := Nat.pos_of_ne_zero h.1
      have lt := (Nat.div_lt_iff_lt_mul pos).mp h.2
      have := (Nat.le_div_iff_mul_le (by decide)).mp (Nat.le_of_not_lt fits)
      rw [Nat.mul_comm] at this
      omega

private theorem ceil {n d : Nat} (pos : 0 < d) : (n + (d - 1)) / d = n / d + if n % d = 0 then 0 else 1 := by
  have whole := Nat.div_add_mod n d
  have part := Nat.mod_lt n pos
  rw [show n + (d - 1) = d * (n / d) + (n % d + (d - 1)) by omega, Nat.mul_add_div pos]
  split
  · rw [Nat.div_eq_of_lt (a := n % d + (d - 1)) (by omega)]
  · rw [show n % d + (d - 1) = (n % d - 1) + d by omega, Nat.add_div_right _ pos,
      Nat.div_eq_of_lt (a := n % d - 1) (by omega)]

/-- `mulDivRound` returns the quotient rounded up or down, as asked, if the
    divisor is not 0 and that is a word. Otherwise it reverts with no data. -/
theorem mulDivRound_exact (a b d : U256) (up : Bool) : mulDivRound a b d up =
    if h : d.val ≠ 0 ∧ (a.val * b.val + if up then d.val - 1 else 0) / d.val < 2^256 then
      pure ⟨(a.val * b.val + if up then d.val - 1 else 0) / d.val,h.2⟩ else throw [] := by
  unfold mulDivRound
  rw [mulDiv_exact]
  by_cases z : d.val = 0
  · rw [dite_eq_right fun h => h.1 z, dite_eq_right fun h => h.1 z]
    rfl
  have pos : 0 < d.val := Nat.pos_of_ne_zero z
  have rem : wmulmod a.val b.val d.val = a.val * b.val % d.val := ite_eq_right z
  obtain ⟨m,few,more,sum⟩ : ∃ m, m ≤ 1 ∧ wmul (Tx.boolWord up) (wlt 0 (a.val * b.val % d.val)) = m ∧
      (a.val * b.val + if up then d.val - 1 else 0) / d.val = a.val * b.val / d.val + m := by
    cases up
    · exact ⟨0,by decide,by simp [Tx.boolWord, wmul],rfl⟩
    · refine ⟨if a.val * b.val % d.val = 0 then 0 else 1,by split <;> decide,?_,ceil pos⟩
      by_cases whole : a.val * b.val % d.val = 0
      · rw [whole]; rfl
      · rw [ite_eq_right whole, show wlt 0 (a.val * b.val % d.val) = 1 from ite_eq_left (Nat.pos_of_ne_zero whole)]
        rfl
  simp only [rem, more, sum]
  by_cases small : a.val * b.val / d.val < 2^256
  · rw [dite_eq_left ⟨z,small⟩]
    refine (Tx.pure_bind _ _).trans ?_
    by_cases next : a.val * b.val / d.val + m < 2^256
    · have eq : wadd (a.val * b.val / d.val) m = a.val * b.val / d.val + m := Nat.mod_eq_of_lt next
      rw [dite_eq_left ⟨z,next⟩]
      refine (accept (decide_eq_true (show a.val * b.val / d.val ≤ wadd (a.val * b.val / d.val) m by omega)) _).trans ?_
      exact same_word eq
    · rw [dite_eq_right fun h => next h.2]
      refine refuse (decide_eq_false (show ¬ a.val * b.val / d.val ≤ wadd (a.val * b.val / d.val) m from ?_)) _
      have : wadd (a.val * b.val / d.val) m = 0 := by unfold wadd; omega
      omega
  · rw [dite_eq_right fun h => small h.2, dite_eq_right fun h => small (Nat.lt_of_le_of_lt (Nat.le_add_right ..) h.2)]
    rfl

/-- `mulDivRoundingUp` returns the quotient rounded up, if the divisor is not
    0 and that is a word. Otherwise it reverts with no data. -/
theorem mulDivRoundingUp_exact (a b d : U256) : mulDivRoundingUp a b d =
    if h : d.val ≠ 0 ∧ (a.val * b.val + (d.val - 1)) / d.val < 2^256 then
      pure ⟨(a.val * b.val + (d.val - 1)) / d.val,h.2⟩ else throw [] := mulDivRound_exact a b d true

/-- info: 'FullMath.mulDiv_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mulDiv_exact

/-- info: 'FullMath.mulDivRound_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mulDivRound_exact

/-- info: 'FullMath.mulDivRoundingUp_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mulDivRoundingUp_exact

end FullMath
