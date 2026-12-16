import Adder.Lang

namespace Adder.Kernel

theorem signed_lt (negative : Bool) (m : Nat) : signed negative m < W := by
  unfold signed
  split <;> exact Nat.mod_lt _ (by decide)

theorem smodW_lt (x y : Nat) : smodW x y < W := by
  unfold smodW
  split
  · decide
  · exact signed_lt _ _

theorem sarW_lt (s : Nat) {x : Nat} (hx : x < W) : sarW s x < W := by
  have hW : 0 < W := by decide
  unfold sarW
  split
  · split
    · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
    · omega
  · split
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    · exact hW

theorem beNat_lt : ∀ (l : List Nat) (acc k : Nat), (∀ b ∈ l, b < 256) → acc < 256 ^ k →
    beNat l acc < 256 ^ (k + l.length)
  | [], acc, k, _, h => by simpa [beNat] using h
  | b :: l, acc, k, hb, h => by
      have hb0 : b < 256 := hb b (by simp)
      have hstep : acc * 256 + b < 256 ^ (k + 1) := by
        rw [Nat.pow_succ]
        generalize 256 ^ k = X at h
        omega
      have ih := beNat_lt l (acc * 256 + b) (k + 1) (fun x hx => hb x (by simp [hx])) hstep
      have e : k + 1 + l.length = k + (b :: l).length := by simp; omega
      rw [← e]
      exact ih

theorem bytesAt_length (f : Nat → Nat) : ∀ (n o : Nat), (bytesAt f o n).length = n
  | 0, _ => rfl
  | n + 1, o => by simp [bytesAt, bytesAt_length f n (o + 1)]

theorem bytesAt_lt (f : Nat → Nat) : ∀ (n o b : Nat), b ∈ bytesAt f o n → b < 256
  | 0, _, _, h => by simp [bytesAt] at h
  | n + 1, o, b, h => by
      simp only [bytesAt, List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.mod_lt _ (by decide)
      · exact bytesAt_lt f n (o + 1) b h

/-- A word read from bytes is a word. -/
theorem loadWord_lt (f : Nat → Nat) (o : Nat) : loadWord f o < W := by
  have h := beNat_lt (bytesAt f o 32) 0 0 (fun b hb => bytesAt_lt f 32 o b hb) (by decide)
  rw [bytesAt_length] at h
  have e : 256 ^ (0 + 32) = W := by decide
  rw [← e]
  exact h

/-- A word of a call's data is a word: what the theorems here once took as
    a hypothesis of the call. -/
theorem _root_.Adder.Call.word_lt (cd : Call) (o : Nat) : cd o < W := loadWord_lt cd.data o

end Adder.Kernel
