/- Checked arithmetic on `U256` as arithmetic on `Nat`, in any monad that can
   revert. Each operation returns the word whose value is the exact result, or
   reverts with Solidity's panic where there is none. The guards of the source
   and its wrapping words do not appear. For proofs only. -/
import Tarn.Surface.Checked

namespace Tarn.Surface.Checked

variable {m : Type → Type} [Monad m] [MonadExceptOf (List Nat) m] (a b : U256)

theorem pack_eq {n : Nat} (h : n < 2^256) : (Operand.pack n : U256) = ⟨n,h⟩ := by
  change (⟨(n + 0) % 2^256,_⟩ : U256) = _
  congr
  exact Nat.mod_eq_of_lt h

theorem wsub_val {a b : U256} (h : b.val ≤ a.val) : wsub a.val b.val = a.val - b.val := by
  rw [wsub, Nat.add_sub_assoc h, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) a.bound)

theorem sub_lt : a.val - b.val < 2^256 := Nat.lt_of_le_of_lt (Nat.sub_le ..) a.bound
theorem div_lt : a.val / b.val < 2^256 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) a.bound
theorem mod_lt : a.val % b.val < 2^256 := Nat.lt_of_le_of_lt (Nat.mod_le ..) a.bound

/-- A claim about a guarded value is one about each branch. -/
theorem dite_iff {γ : Type} {p : Prop} [Decidable p] {x : p → γ} {y : γ} (P : γ → Prop) :
    P (if h : p then x h else y) ↔ (∀ h : p, P (x h)) ∧ (¬ p → P y) := by
  split
  · rename_i h; exact ⟨fun w => ⟨fun _ => w,fun n => absurd h n⟩,fun w => w.1 h⟩
  · rename_i h; exact ⟨fun w => ⟨fun p => absurd p h,fun _ => w⟩,fun w => w.2 h⟩

theorem ite_iff {γ : Type} {p : Prop} [Decidable p] {x y : γ} (P : γ → Prop) :
    P (if p then x else y) ↔ (p → P x) ∧ (¬ p → P y) :=
  dite_iff (x := fun _ => x) P

theorem add_eq : (add a b : m U256) =
    if h : a.val + b.val < 2^256 then pure ⟨a.val + b.val,h⟩ else throw (panicPayload 0x11) := by
  have wrapped : wadd a.val b.val < a.val ↔ 2^256 ≤ a.val + b.val := by
    have ha := a.bound
    have hb := b.bound
    unfold wadd
    constructor <;> intro h <;> omega
  unfold add
  simp only [Operand.val,wrapped]
  by_cases h : a.val + b.val < 2^256
  · rw [dite_eq_left h,ite_eq_right (Nat.not_le.mpr h),wadd,Nat.mod_eq_of_lt h,pack_eq h]
  · rw [dite_eq_right h,ite_eq_left (Nat.not_lt.mp h)]

theorem sub_eq : (sub a b : m U256) =
    if b.val ≤ a.val then pure ⟨a.val - b.val,sub_lt a b⟩ else throw (panicPayload 0x11) := by
  unfold sub
  simp only [Operand.val]
  by_cases h : b.val ≤ a.val
  · rw [ite_eq_left h,ite_eq_right (Nat.not_lt.mpr h),wsub_val h,pack_eq (sub_lt a b)]
  · rw [ite_eq_right h,ite_eq_left (Nat.not_le.mp h)]

private theorem mul_guard :
    (wand (wiszero (wiszero a.val)) (wiszero (weq (wdiv (wmul a.val b.val) a.val) b.val)) ≠ 0) ↔
      2^256 ≤ a.val * b.val := by
  by_cases ha : a.val = 0
  · simp [ha, wiszero, wand, Nat.zero_and]
  have ha' := Nat.pos_of_ne_zero ha
  by_cases h : a.val * b.val < 2^256
  · simp [wiszero, ha, weq, wdiv, wmul, Nat.mod_eq_of_lt h, Nat.mul_div_cancel_left _ ha',
      wand, Nat.not_le_of_lt h]
  -- After overflow, dividing the wrapped product cannot recover the multiplier.
  have ne : (a.val * b.val % 2^256) / a.val ≠ b.val := by
    intro eq
    have le := Nat.div_mul_le_self (a.val * b.val % 2^256) a.val
    rw [eq, Nat.mul_comm b.val] at le
    exact h (Nat.lt_of_le_of_lt le (Nat.mod_lt _ (by decide)))
  simp [wiszero, ha, weq, wdiv, wmul, ne, Nat.le_of_not_lt h]
  decide

theorem mul_eq : (mul a b : m U256) =
    if h : a.val * b.val < 2^256 then pure ⟨a.val * b.val,h⟩ else throw (panicPayload 0x11) := by
  unfold mul
  simp only [Operand.val,mul_guard]
  by_cases h : a.val * b.val < 2^256
  · rw [dite_eq_left h,ite_eq_right (Nat.not_le.mpr h),wmul,Nat.mod_eq_of_lt h,pack_eq h]
  · rw [dite_eq_right h,ite_eq_left (Nat.not_lt.mp h)]

theorem div_eq : (div a b : m U256) =
    if b.val = 0 then throw (panicPayload 0x12) else pure ⟨a.val / b.val,div_lt a b⟩ := by
  unfold div
  simp only [Operand.val]
  by_cases h : b.val = 0
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h,wdiv,ite_eq_right h,pack_eq (div_lt a b)]

theorem mod_eq : (mod a b : m U256) =
    if b.val = 0 then throw (panicPayload 0x12) else pure ⟨a.val % b.val,mod_lt a b⟩ := by
  unfold mod
  simp only [Operand.val]
  by_cases h : b.val = 0
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h,wmod,ite_eq_right h,pack_eq (mod_lt a b)]

end Tarn.Surface.Checked
