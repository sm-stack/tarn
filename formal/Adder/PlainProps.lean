/-
What the definitions of `Plain.lean` come to, for proofs about functions
written with them: that a function is the specification it was written
from, say. Nothing here is read to trust a bytecode theorem.

Not here: anything about `iterate`, the words, or the arithmetic modulo a
number.
-/
import Adder.Plain

namespace Adder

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
