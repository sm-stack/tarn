-- SPDX-License-Identifier: MIT
/- That the products and quotients of Main.lean are exact: each is the quotient
   of the whole product, rounded as its name says, and each reverts where that
   is no word or the divisor is 0, and nowhere else. The number theory is that
   of benchmarks/uniswap-v3/formal/FullMathProof.lean. -/
import Main

namespace Solady
open Tarn hiding dispatch
open Tarn.Tx

/-! ### The product -/

/-- The high word of `a * b`, from the product modulo 2^256 - 1. -/
theorem high_eq {a b : Nat} (ha : a < 2^256) (hb : b < 2^256) :
    wsub (wmulmod a b (2^256-1)) (wadd (wmul a b) (wlt (wmulmod a b (2^256-1)) (wmul a b))) = a * b / 2^256 := by
  have most : a * b ≤ (2^256-1) * (2^256-1) := Nat.mul_le_mul (by omega) (by omega)
  unfold wmulmod wmul wsub wadd wlt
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
  · rw [show (h + l) % (2^256-1) = h + l by omega, ite_eq_right (show ¬ h + l < l by omega)]
    omega
  · rw [show (h + l) % (2^256-1) = h + l - (2^256-1) by omega,
      ite_eq_left (show h + l - (2^256-1) < l by omega)]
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

/-- The source divides `d` by that power, and what is left is odd. -/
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

/-- `better` of the source on numbers. -/
def refined (o x : Nat) : Nat := wmul x (wsub 2 (wmul o x))

/-- If `x` inverts `o` modulo `m`, the next one does modulo `m * m`. -/
private theorem doubles {o x m : Nat} (big : 1 < m) (div : m * m ∣ 2^256) (h : o * x % m = 1) :
    o * refined o x % (m * m) = 1 := by
  obtain ⟨j,w⟩ := div
  unfold refined wmul wsub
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
    o * refined o x % 2^(2*k) = 1 := by
  have sq : 2^k * 2^k = 2^(2*k) := by rw [← Nat.pow_add, Nat.two_mul]
  rw [← sq]
  exact doubles (Nat.one_lt_two_pow (by omega)) (sq ▸ Nat.pow_dvd_pow 2 le) h

/-- The six steps of the source. -/
theorem inverse {o : Nat} (odd : o % 2 = 1) :
    o * refined o (refined o (refined o (refined o (refined o (refined o (wxor (wmul 3 o) 2)))))) % 2^256 = 1 :=
  step (k := 128) (by decide) (by decide) <| step (k := 64) (by decide) (by decide) <|
  step (k := 32) (by decide) (by decide) <| step (k := 16) (by decide) (by decide) <|
  step (k := 8) (by decide) (by decide) <| step (k := 4) (by decide) (by decide) (first odd)

/-! ### The quotient -/

theorem quotient_lt {n d : Nat} (pos : 0 < d) (fits : n / 2^256 < d) : n / d < 2^256 := by
  rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by decide)).mp fits

/-- The words of the source after its tests. -/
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

/-! ### The functions -/

private theorem same_word {x y : Nat} {hx : x < 2^256} {hy : y < 2^256} (e : x = y) :
    (pure (⟨x,hx⟩ : U256) : Tx U256) = pure ⟨y,hy⟩ := by subst e; rfl

private theorem val_eq {x y : U256} : x = y ↔ x.val = y.val :=
  ⟨congrArg _,fun h => by cases x; cases y; cases h; rfl⟩

/-- A `throw` under an `if` ends the function, -/
private theorem stop {α β : Type} {c : Prop} [Decidable c] {e : List Nat} {k : β → Tx α} {rest : Tx α} (h : c) :
    (if c then (throw e : Tx β) >>= k else rest) = throw e := (ite_eq_left h).trans rfl

private theorem ceil {n d : Nat} (pos : 0 < d) : (n + (d - 1)) / d = n / d + if n % d = 0 then 0 else 1 := by
  have whole := Nat.div_add_mod n d
  have part := Nat.mod_lt n pos
  rw [show n + (d - 1) = d * (n / d) + (n % d + (d - 1)) by omega, Nat.mul_add_div pos]
  split
  · rw [Nat.div_eq_of_lt (a := n % d + (d - 1)) (by omega)]
  · rw [show n % d + (d - 1) = (n % d - 1) + d by omega, Nat.add_div_right _ pos,
      Nat.div_eq_of_lt (a := n % d - 1) (by omega)]

/-- 1 more where there is a remainder, as the source says it. -/
private theorem ceil_word {n d : Nat} (pos : 0 < d) (small : (n + (d - 1)) / d < 2^256) :
    wadd (wiszero (wiszero (n % d))) (n / d) = (n + (d - 1)) / d := by
  rw [ceil pos] at small ⊢
  unfold wadd wiszero
  by_cases z : n % d = 0
  · rw [ite_eq_left z] at small ⊢
    rw [ite_eq_left z, ite_eq_right (by decide), Nat.zero_add]
    exact Nat.mod_eq_of_lt small
  · rw [ite_eq_right z] at small ⊢
    rw [ite_eq_right z, ite_eq_left rfl, Nat.add_comm]
    exact Nat.mod_eq_of_lt small

theorem up_lt {n d : Nat} (pos : 0 < d) (small : n < 2^256) : (n + (d - 1)) / d < 2^256 := by
  by_cases one : d = 1
  · subst one
    omega
  · rw [ceil pos]
    have := Nat.div_le_div_left (a := n) (show 2 ≤ d by omega) (by decide)
    split <;> omega

/-- The test of the source: the product is a word, and `d` is not 0. -/
theorem fits_iff (x y d : U256) :
    (mul (or (iszero x) (eq (div (mul x y) x) y)) d).val ≠ 0 ↔ x.val * y.val < 2^256 ∧ d.val ≠ 0 := by
  show wmul (wor (wiszero x.val) (weq (wdiv (wmul x.val y.val) x.val) y.val)) d.val ≠ 0 ↔ _
  have hd := d.bound
  have one : wmul 1 d.val = d.val := by unfold wmul; omega
  by_cases z : x.val = 0
  · have : wor (wiszero x.val) (weq (wdiv (wmul x.val y.val) x.val) y.val) = 1 := by
      unfold wiszero weq
      rw [ite_eq_left z]
      split <;> rfl
    rw [this, one, z, Nat.zero_mul]
    exact ⟨fun h => ⟨by decide,h⟩,fun h => h.2⟩
  · have first : wiszero x.val = 0 := ite_eq_right z
    by_cases small : x.val * y.val < 2^256
    · have : weq (wdiv (wmul x.val y.val) x.val) y.val = 1 := by
        unfold weq wdiv wmul
        rw [ite_eq_right z, Nat.mod_eq_of_lt small, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero z), ite_eq_left rfl]
      rw [first, this, show wor 0 1 = 1 from rfl, one]
      exact ⟨fun h => ⟨small,h⟩,fun h => h.2⟩
    · have : weq (wdiv (wmul x.val y.val) x.val) y.val = 0 := by
        unfold weq wdiv wmul
        rw [ite_eq_right z, ite_eq_right]
        intro e
        have := Nat.div_mul_le_self (x.val * y.val % 2^256) x.val
        rw [e, Nat.mul_comm] at this
        have := Nat.mod_lt (x.val * y.val) (show 0 < 2^256 by decide)
        omega
      rw [first, this, show wor 0 0 = 0 from rfl, show wmul 0 d.val = 0 from by unfold wmul; rw [Nat.zero_mul]]
      exact ⟨fun h => absurd rfl h,fun h => absurd h.1 small⟩

/-- `fullMulDiv` returns the quotient of the whole product rounded down, if
    the divisor is not 0 and the quotient is a word. Otherwise it reverts with
    `FullMulDivFailed()`. -/
theorem quotient_exact (x y d : U256) : quotient x y d =
    if h : d.val ≠ 0 ∧ x.val * y.val / d.val < 2^256 then pure ⟨x.val * y.val / d.val,h.2⟩
    else throw FullMulDivFailed := by
  unfold quotient
  by_cases easy : (mul (or (iszero x) (eq (div (mul x y) x) y)) d).val ≠ 0
  · obtain ⟨small,nz⟩ := (fits_iff x y d).mp easy
    have lt := Nat.lt_of_le_of_lt (Nat.div_le_self (x.val * y.val) d.val) small
    rw [dite_eq_left ⟨nz,lt⟩]
    refine (ite_eq_left fun h => easy (val_eq.mp h)).trans (same_word ?_)
    show wdiv (wmul x.val y.val) d.val = _
    unfold wdiv wmul
    rw [ite_eq_right nz, Nat.mod_eq_of_lt small]
  · refine (ite_eq_right fun h => easy fun e => h (val_eq.mpr e)).trans ?_
    have top : (sub (mulmod x y MAX) (add (mul x y) (lt (mulmod x y MAX) (mul x y)))).val = x.val * y.val / 2^256 :=
      high_eq x.bound y.bound
    by_cases fits : x.val * y.val / 2^256 < d.val
    · have below : sub (mulmod x y MAX) (add (mul x y) (lt (mulmod x y MAX) (mul x y))) < d :=
        Nat.lt_of_le_of_lt (Nat.le_of_eq top) fits
      refine (ite_eq_right (not_not_intro below)).trans ?_
      have pos : 0 < d.val := by omega
      have small := quotient_lt pos fits
      rw [dite_eq_left ⟨Nat.ne_of_gt pos,small⟩]
      have odd := odd_part pos d.bound
      have eq := exact_eq pos d.bound fits (inverse odd)
      have rem : wmulmod x.val y.val d.val = x.val * y.val % d.val := ite_eq_right (Nat.ne_of_gt pos)
      refine same_word (Eq.trans ?_ eq)
      rw [← rem, ← top]
      show wmul (wor (wmul _ _) _) (refined _ (refined _ (refined _ (refined _ (refined _ (refined _ (wxor 2 (wmul 3 _)))))))) = _
      rw [show ∀ a b, wor a b = wor b a from Nat.or_comm, show ∀ a, wxor 2 a = wxor a 2 from fun a => Nat.xor_comm 2 a]
      rfl
    · rw [dite_eq_right]
      · exact stop fun h => fits (Nat.lt_of_le_of_lt (Nat.le_of_eq top.symm) h)
      intro h
      have pos : 0 < d.val := Nat.pos_of_ne_zero h.1
      have lt := (Nat.div_lt_iff_lt_mul pos).mp h.2
      have := (Nat.le_div_iff_mul_le (by decide)).mp (Nat.le_of_not_lt fits)
      rw [Nat.mul_comm] at this
      omega

theorem fullMulDiv_exact (x y d : U256) : fullMulDiv x y d =
    if h : d.val ≠ 0 ∧ x.val * y.val / d.val < 2^256 then pure ⟨x.val * y.val / d.val,h.2⟩
    else throw FullMulDivFailed := quotient_exact x y d

/-- `fullMulDivUp` is the same, rounded up. -/
theorem fullMulDivUp_exact (x y d : U256) : fullMulDivUp x y d =
    if h : d.val ≠ 0 ∧ (x.val * y.val + (d.val - 1)) / d.val < 2^256 then
      pure ⟨(x.val * y.val + (d.val - 1)) / d.val,h.2⟩
    else throw FullMulDivFailed := by
  unfold fullMulDivUp
  rw [quotient_exact]
  by_cases z : d.val = 0
  · rw [dite_eq_right fun h => h.1 z, dite_eq_right fun h => h.1 z]
    rfl
  have up := ceil (n := x.val * y.val) (Nat.pos_of_ne_zero z)
  have rem : (mulmod x y d).val = x.val * y.val % d.val := ite_eq_right z
  by_cases small : x.val * y.val / d.val < 2^256
  · rw [dite_eq_left ⟨z,small⟩]
    refine (Tx.pure_bind _ _).trans ?_
    by_cases whole : x.val * y.val % d.val = 0
    · rw [ite_eq_left whole, Nat.add_zero] at up
      refine (ite_eq_left (val_eq.mpr (rem.trans whole))).trans ?_
      rw [dite_eq_left ⟨z,up ▸ small⟩]
      exact same_word up.symm
    · rw [ite_eq_right whole] at up
      refine (ite_eq_right fun h => whole (rem.symm.trans (val_eq.mp h))).trans ?_
      by_cases next : x.val * y.val / d.val + 1 < 2^256
      · rw [dite_eq_left ⟨z,up ▸ next⟩]
        have eq : wadd (x.val * y.val / d.val) 1 = x.val * y.val / d.val + 1 := Nat.mod_eq_of_lt next
        refine (ite_eq_right fun h => ?_).trans (same_word (eq.trans up.symm))
        exact absurd (eq.symm.trans (val_eq.mp h)) (Nat.succ_ne_zero _)
      · rw [dite_eq_right fun h => next (up ▸ h.2)]
        refine stop (val_eq.mpr ?_)
        show (x.val * y.val / d.val + 1) % 2^256 = 0
        omega
  · rw [dite_eq_right fun h => small h.2, dite_eq_right fun h => small (Nat.lt_of_le_of_lt (up ▸ Nat.le_add_right ..) h.2)]
    rfl

/-! ### 18 decimals -/

private theorem most_iff {x y : Nat} (pos : 0 < y) : x ≤ (2^256 - 1) / y ↔ x * y < 2^256 := by
  rw [Nat.le_div_iff_mul_le pos]
  exact ⟨fun h => by omega,fun h => by omega⟩

/-- `mulWad` returns `x * y / 10^18` rounded down, if the product is a word.
    Otherwise it reverts with `MulWadFailed()`. -/
theorem mulWad_exact (x y : U256) : mulWad x y =
    if h : x.val * y.val < 2^256 then
      pure ⟨x.val * y.val / 10^18,Nat.lt_of_le_of_lt (Nat.div_le_self ..) h⟩
    else throw MulWadFailed := by
  unfold mulWad
  have limit (z : y.val ≠ 0) : div MAX y < x ↔ ¬ x.val * y.val < 2^256 := by
    have : (div MAX y).val = (2^256 - 1) / y.val := ite_eq_right z
    show (div MAX y).val < x.val ↔ _
    rw [this, ← most_iff (Nat.pos_of_ne_zero z), Nat.not_le]
  by_cases small : x.val * y.val < 2^256
  · rw [dite_eq_left small]
    have done : (pure (div (mul x y) WAD) : Tx U256) =
        pure ⟨x.val * y.val / 10^18,Nat.lt_of_le_of_lt (Nat.div_le_self ..) small⟩ := same_word (by
      show wmul x.val y.val / 10^18 = _
      unfold wmul
      rw [Nat.mod_eq_of_lt small])
    by_cases z : y.val = 0
    · by_cases c : div MAX y < x
      · exact ((ite_eq_left c).trans (ite_eq_right fun h => h (val_eq.mpr z))).trans done
      · exact (ite_eq_right c).trans done
    · exact (ite_eq_right fun h => (limit z).mp h small).trans done
  · rw [dite_eq_right small]
    have z : y.val ≠ 0 := fun z => small (by rw [z, Nat.mul_zero]; decide)
    exact (ite_eq_left ((limit z).mpr small)).trans (stop fun h => z (val_eq.mp h))

/-- `mulWadUp` is the same, rounded up. -/
theorem mulWadUp_exact (x y : U256) : mulWadUp x y =
    if h : x.val * y.val < 2^256 then
      pure ⟨(x.val * y.val + (10^18 - 1)) / 10^18,by omega⟩
    else throw MulWadFailed := by
  unfold mulWadUp
  have back (z : y.val ≠ 0) : div (mul x y) y = x ↔ x.val * y.val < 2^256 := by
    have : (div (mul x y) y).val = x.val * y.val % 2^256 / y.val := ite_eq_right z
    rw [val_eq, this]
    constructor
    · intro h
      have := Nat.div_mul_le_self (x.val * y.val % 2^256) y.val
      rw [h] at this
      have := Nat.mod_lt (x.val * y.val) (show 0 < 2^256 by decide)
      omega
    · intro h
      rw [Nat.mod_eq_of_lt h, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero z)]
  by_cases small : x.val * y.val < 2^256
  · rw [dite_eq_left small]
    have done : (pure (add (iszero (iszero (mod (mul x y) WAD))) (div (mul x y) WAD)) : Tx U256) =
        pure ⟨(x.val * y.val + (10^18 - 1)) / 10^18,by omega⟩ := same_word (by
      show wadd (wiszero (wiszero (wmul x.val y.val % 10^18))) (wmul x.val y.val / 10^18) = _
      unfold wmul
      rw [Nat.mod_eq_of_lt small]
      exact ceil_word (by decide) (by omega))
    by_cases z : y.val = 0
    · by_cases c : div (mul x y) y = x
      · exact (ite_eq_right fun h => h c).trans done
      · exact ((ite_eq_left c).trans (ite_eq_right fun h => h (val_eq.mpr z))).trans done
    · exact (ite_eq_right fun h => h ((back z).mpr small)).trans done
  · rw [dite_eq_right small]
    have z : y.val ≠ 0 := fun z => small (by rw [z, Nat.mul_zero]; decide)
    exact (ite_eq_left fun h => small ((back z).mp h)).trans (stop fun h => z (val_eq.mp h))

private theorem wad_test (x y : U256) :
    mul y (lt x (add 1 (div MAX WAD))) = 0 ↔ ¬ (y.val ≠ 0 ∧ x.val * 10^18 < 2^256) := by
  have most : (2^256 - 1) / 10^18 + 1 = (add 1 (div MAX WAD)).val := by decide
  rw [val_eq]
  show wmul y.val (wlt x.val (add 1 (div MAX WAD)).val) = 0 ↔ _
  rw [← most, ← most_iff (by decide)]
  have hy := y.bound
  unfold wmul wlt
  by_cases c : x.val < (2^256 - 1) / 10^18 + 1
  · rw [ite_eq_left c, Nat.mul_one, Nat.mod_eq_of_lt hy]
    exact ⟨fun z h => h.1 z,fun h => Decidable.byContradiction fun z => h ⟨z,Nat.le_of_lt_succ c⟩⟩
  · rw [ite_eq_right c]
    exact ⟨fun _ h => c (Nat.lt_succ_of_le h.2),fun _ => rfl⟩

/-- `divWad` returns `x * 10^18 / y` rounded down, if `y` is not 0 and
    `x * 10^18` is a word. Otherwise it reverts with `DivWadFailed()`. -/
theorem divWad_exact (x y : U256) : divWad x y =
    if h : y.val ≠ 0 ∧ x.val * 10^18 < 2^256 then
      pure ⟨x.val * 10^18 / y.val,Nat.lt_of_le_of_lt (Nat.div_le_self ..) h.2⟩
    else throw DivWadFailed := by
  unfold divWad
  by_cases small : y.val ≠ 0 ∧ x.val * 10^18 < 2^256
  · rw [dite_eq_left small]
    refine (ite_eq_right fun h => (wad_test x y).mp h small).trans (same_word ?_)
    show wdiv (wmul x.val (10^18)) y.val = _
    unfold wdiv wmul
    rw [ite_eq_right small.1, Nat.mod_eq_of_lt small.2]
  · rw [dite_eq_right small]
    exact stop ((wad_test x y).mpr small)

/-- `divWadUp` is the same, rounded up. -/
theorem divWadUp_exact (x y : U256) : divWadUp x y =
    if h : y.val ≠ 0 ∧ x.val * 10^18 < 2^256 then
      pure ⟨(x.val * 10^18 + (y.val - 1)) / y.val,up_lt (Nat.pos_of_ne_zero h.1) h.2⟩
    else throw DivWadFailed := by
  unfold divWadUp
  by_cases small : y.val ≠ 0 ∧ x.val * 10^18 < 2^256
  · rw [dite_eq_left small]
    refine (ite_eq_right fun h => (wad_test x y).mp h small).trans (same_word ?_)
    have pos := Nat.pos_of_ne_zero small.1
    show wadd (wiszero (wiszero (wmod (wmul x.val (10^18)) y.val))) (wdiv (wmul x.val (10^18)) y.val) = _
    unfold wmod wdiv wmul
    rw [ite_eq_right small.1, ite_eq_right small.1, Nat.mod_eq_of_lt small.2]
    exact ceil_word pos (up_lt pos small.2)
  · rw [dite_eq_right small]
    exact stop ((wad_test x y).mpr small)

/-- info: 'Solady.fullMulDiv_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fullMulDiv_exact

/-- info: 'Solady.fullMulDivUp_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fullMulDivUp_exact

/-- info: 'Solady.mulWad_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mulWad_exact

/-- info: 'Solady.mulWadUp_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mulWadUp_exact

/-- info: 'Solady.divWad_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms divWad_exact

/-- info: 'Solady.divWadUp_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms divWadUp_exact

end Solady
