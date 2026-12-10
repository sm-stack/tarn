/-
What the definitions of `Plain.lean` come to, for proofs about functions
written with them: that a function is the specification it was written
from, say. Nothing here is read to trust a bytecode theorem.

Also what the reader unrolls a loop with (`Read.lean`, `plain_kernel f
unrolled`): `iterateBy`, a loop taken several turns at a time, and that it
is the loop (`iterateBy_eq`). A theorem about a kernel read so still
states the function as written, with `iterate`.

And what it takes a function by cases of its count with, where the count
has a bound (`upto`): `uptoFrom`, that it is the function (`upto_eq`), and
the bounds of a count it knows.

Not here: anything about the words or the arithmetic modulo a number.
-/
import Adder.Plain

namespace Adder

/-- `wsub` as the EVM's SUB is usually written, the constant second.
    `Plain.lean` has it first, for Lean's kernel. -/
theorem wsub_eq (a b : Nat) : wsub a b = (a + 2 ^ 256 - b) % 2 ^ 256 :=
  congrArg (fun s => (s - b) % 2 ^ 256) (Nat.add_comm (2 ^ 256) a)

/-- The mask of a table is at least its length, and one less than a power
    of two. -/
theorem maskFor.go_spec (n : Nat) : ∀ (fuel m : Nat), n ≤ m + fuel → (∃ k, m + 1 = 2 ^ k) →
    n ≤ maskFor.go n fuel m ∧ ∃ k, maskFor.go n fuel m + 1 = 2 ^ k
  | 0, m, h, hk => by simpa [maskFor.go] using ⟨h, hk⟩
  | fuel + 1, m, h, ⟨k, hk⟩ => by
      unfold maskFor.go
      split
      · exact ⟨by assumption, k, hk⟩
      · exact maskFor.go_spec n fuel (2 * m + 1) (by omega) ⟨k + 1, by rw [Nat.pow_succ]; omega⟩

/-- A number below 2^k keeps all its bits under the mask 2^k - 1. Core has
    this with the axiom of choice; here it is without. -/
theorem and_mask : ∀ (k r : Nat), r < 2 ^ k → r &&& (2 ^ k - 1) = r
  | 0, r, h => by
      have : r = 0 := by simpa using h
      subst this
      exact Nat.zero_and _
  | k + 1, r, h => by
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hd : (r &&& (2 ^ (k + 1) - 1)) / 2 = r / 2 := by
        rw [Nat.and_div_two, show (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 by omega]
        exact and_mask k (r / 2) (by omega)
      have hm : (r &&& (2 ^ (k + 1) - 1)) % 2 = r % 2 := by
        have h1 := @Nat.and_mod_two_eq_one r (2 ^ (k + 1) - 1)
        have hodd : (2 ^ (k + 1) - 1) % 2 = 1 := by omega
        by_cases hr : r % 2 = 1
        · rw [hr]; exact h1.mpr ⟨hr, hodd⟩
        · have : ¬(r &&& (2 ^ (k + 1) - 1)) % 2 = 1 := fun h => hr (h1.mp h).1
          omega
      omega

/-- The low `e` bits of a number are its remainder by 2^e. Core has this
    with the axiom of choice too. -/
theorem and_low : ∀ (e n : Nat), n &&& (2 ^ e - 1) = n % 2 ^ e
  | 0, n => by simp [Nat.mod_one]
  | e + 1, n => by
      have hpos : 0 < 2 ^ e := Nat.pow_pos (by decide)
      have hp : 2 ^ (e + 1) = 2 * 2 ^ e := by rw [Nat.pow_succ, Nat.mul_comm]
      have hd : (n &&& (2 ^ (e + 1) - 1)) / 2 = (n / 2) % 2 ^ e := by
        rw [Nat.and_div_two, show (2 ^ (e + 1) - 1) / 2 = 2 ^ e - 1 by omega]
        exact and_low e (n / 2)
      have hm : (n &&& (2 ^ (e + 1) - 1)) % 2 = n % 2 := by
        have h1 := @Nat.and_mod_two_eq_one n (2 ^ (e + 1) - 1)
        have hodd : (2 ^ (e + 1) - 1) % 2 = 1 := by omega
        by_cases hr : n % 2 = 1
        · rw [hr]; exact h1.mpr ⟨hr, hodd⟩
        · have : ¬(n &&& (2 ^ (e + 1) - 1)) % 2 = 1 := fun h => hr (h1.mp h).1
          omega
      have h3 : n % 2 ^ (e + 1) = 2 * ((n / 2) % 2 ^ e) + n % 2 := by
        rw [hp]
        have hlt := Nat.mod_lt n (show 0 < 2 * 2 ^ e by omega)
        have hn := Nat.div_add_mod n (2 * 2 ^ e)
        rw [Nat.mul_assoc] at hn
        have hhalf : n / 2 = 2 ^ e * (n / (2 * 2 ^ e)) + n % (2 * 2 ^ e) / 2 := by omega
        have hmod : (n / 2) % 2 ^ e = n % (2 * 2 ^ e) / 2 := by
          rw [hhalf, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
      omega

/-! ### A loop taken several turns at a time -/

/-- `g` applied `k` times. -/
def times {σ : Type} : Nat → (σ → σ) → σ → σ
  | 0, _, s => s
  | k + 1, g, s => times k g (g s)

/-- A loop whose step does not read the turns left, `2 ^ e` turns at a
    time, and then the turns that remain one at a time. What the reader
    reads in the place of `iterate` where it is asked to unroll: the count
    of each loop is a shift and a mask of the count given. -/
def iterateBy {σ : Type} (e n : Nat) (init : σ) (step : Nat → σ → σ) : σ :=
  iterate (wand n (2 ^ e - 1)) (iterate (wshr e n) init fun _ => times (2 ^ e) (step 0)) step

theorem iterate_const {σ : Type} (g : σ → σ) : ∀ (n : Nat) (s : σ), iterate n s (fun _ => g) = times n g s
  | 0, _ => rfl
  | n + 1, s => by rw [iterate, times, iterate_const g n]

theorem times_add {σ : Type} (g : σ → σ) : ∀ (a b : Nat) (s : σ), times (a + b) g s = times b g (times a g s)
  | 0, b, s => by rw [Nat.zero_add]; rfl
  | a + 1, b, s => by rw [Nat.succ_add, times, times_add g a b]; rfl

theorem times_mul {σ : Type} (g : σ → σ) (k : Nat) : ∀ (q : Nat) (s : σ), times (q * k) g s = times q (times k g) s
  | 0, s => by rw [Nat.zero_mul]; rfl
  | q + 1, s => by rw [Nat.succ_mul, Nat.add_comm, times_add, times, times_mul g k q]

/-- UNROLL. A loop whose step does not read the turns left is the same
    loop taken `2 ^ e` turns at a time: whatever the count, the turns are
    as many. -/
theorem iterateBy_eq {σ : Type} (e : Nat) (he : e < 256) (n : Nat) (init : σ) (g : σ → σ) :
    iterateBy e n init (fun _ => g) = iterate n init (fun _ => g) := by
  unfold iterateBy
  rw [iterate_const, iterate_const, iterate_const]
  have hq : wshr e n = n / 2 ^ e := by simp [wshr, he]
  have hr : wand n (2 ^ e - 1) = n % 2 ^ e := and_low e n
  rw [hq, hr, ← times_mul, ← times_add, Nat.div_add_mod']

/-- A function of a number taken by cases of it, from `k` on: `d` tests,
    and past them the case `k + d`. What the reader writes a function
    with whose count of turns has a bound (`Read.lean`, `upto`), each case
    a loop of a count that is written. -/
def uptoFrom : Nat → Nat → Nat → (Nat → Nat) → Nat
  | 0, k, _, G => G k
  | d + 1, k, n, G => choose (weq n k) (G k) (uptoFrom d (k + 1) n G)

theorem uptoFrom_eq (G : Nat → Nat) : ∀ (d k n : Nat), k ≤ n → n ≤ k + d → uptoFrom d k n G = G n
  | 0, k, n, h1, h2 => by
    have h : n = k := by omega
    rw [h]; rfl
  | d + 1, k, n, h1, h2 => by
    unfold uptoFrom
    by_cases h : n = k
    · rw [h]; simp [choose, weq]
    · have ih := uptoFrom_eq G d (k + 1) n (by omega) (by omega)
      simp [choose, weq, h, ih]

/-- UPTO. While the number is at most `N`, the cases `0` to `N` of a
    function of it are the function. -/
theorem upto_eq (N n : Nat) (G : Nat → Nat) (h : n ≤ N) : uptoFrom N 0 n G = G n :=
  uptoFrom_eq G N 0 n (Nat.zero_le n) (by omega)

/-- Bounds the reader shows a count to have: of a mask, of a remainder, and of
    a number written less one no greater. -/
theorem wand_le_left (a b : Nat) : wand a b ≤ a := Nat.and_le_left
theorem wand_le_right (a b : Nat) : wand a b ≤ b := Nat.and_le_right
theorem wsub_le (a b c : Nat) (hb : b ≤ c) (hc : c ≤ a) (ha : a < 2 ^ 256) : wsub a b ≤ a := by
  unfold wsub; omega
theorem wmod_le (a b : Nat) : wmod a b ≤ b - 1 := by
  unfold wmod; split
  · omega
  · have := Nat.mod_lt a (show b > 0 by omega); omega

/-- While the turns left are at most the table's length, `Mod.entry` is the
    entry before that position: the last turn reads `table[0]`, and a loop
    of `table.length` turns reads the whole table, from its end. -/
theorem Mod.entry_of_le (m : Nat) (table : List Nat) {r : Nat} (hr : r ≤ table.length) (h0 : 0 < r) :
    Mod.entry m table r = table.getD (r - 1) 0 % m := by
  obtain ⟨hle, k, hk⟩ := maskFor.go_spec table.length table.length 0 (by omega) ⟨0, rfl⟩
  have hm : maskFor table.length = 2 ^ k - 1 := by unfold maskFor; omega
  have hand : Nat.land r (maskFor table.length) = r := by
    rw [hm]
    exact and_mask k r (by omega)
  unfold Mod.entry
  rw [hand]
  cases r with
  | zero => omega
  | succ i => rfl

/-- The same modulo p. -/
theorem entryAt_of_le (table : List Nat) {r : Nat} (hr : r ≤ table.length) (h0 : 0 < r) :
    entryAt table r = table.getD (r - 1) 0 % P :=
  Mod.entry_of_le P table hr h0

end Adder

/-- info: 'Adder.entryAt_of_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.entryAt_of_le

/-- info: 'Adder.iterateBy_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.iterateBy_eq

/-- info: 'Adder.upto_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.upto_eq
