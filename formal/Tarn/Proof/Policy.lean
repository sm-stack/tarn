import Tarn.Surface.Dispatch
import Tarn.Proof.Sound

namespace Tarn.ABI
open Prelude
variable {α : Type}

private theorem flags (bs : List Nat) (a : Nat) (ha : a = 0 ∨ a = 1) :
    bs.foldl (fun x y => wand x (wiszero y)) a ≠ 0 ↔
      (a ≠ 0 ∧ ∀ b ∈ bs, b = 0) := by
  induction bs generalizing a with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, ih, List.forall_mem_cons]
    all_goals rcases ha with rfl|rfl <;> by_cases h : b = 0 <;> simp [wiszero,h,wand]

private theorem checks (bs : List Nat) (a : Nat) :
    bs.foldl wor a = 0 ↔ (a = 0 ∧ ∀ b ∈ bs, b = 0) := by
  induction bs generalizing a with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, ih, List.forall_mem_cons]
    simp [wor,Nat.or_eq_zero_iff,and_assoc]

private abbrev valid (cd : Call) (m : MethodOf α) :=
  4 + 32 * width m.params ≤ dataSize cd ∧ (overlaps cd (width m.params) m.params 0).all (· == 0) = true

private theorem arm_guard (cd : Call) (m : MethodOf α) (n : Nat)
    (size : 4 + 32*n ≤ dataSize cd) :
    arm cd n m = if valid cd m then m.invoke cd else .error [] := by
  unfold arm
  dsimp only
  generalize eq : overlaps .. ++ _ = l
  have ok : (∀ b ∈ l, b = 0) ↔ valid cd m := by
    rw [← eq]
    unfold valid
    by_cases same : width m.params = n
    · simp [same,size]
    · simp [same,wlt,or_imp,forall_and,And.comm]
  cases l with
  | nil => rw [ite_eq_left (ok.mp (by simp))]
  | cons b bs =>
    rw [List.forall_mem_cons, ← checks] at ok
    by_cases h : valid cd m
    · simp [h,ok.mpr h]
    · simp [h,mt ok.mp h]

private theorem select_guard (cd : Call) (ms : List (MethodOf α)) (n : Nat)
    (unpaid : ∀ m ∈ ms, m.payable = false)
    (least : ∀ m ∈ ms, n ≤ width m.params) (size : 4 ≤ dataSize cd) :
    selectMethod cd (paidArm cd) (.error []) ms =
      if callValue cd = 0 ∧ 4 + 32*n ≤ dataSize cd then dispatchList cd n ms else .error [] := by
  induction ms with
  | nil => simp [dispatchList,selectMethod]
  | cons m ms ih =>
    rw [List.forall_mem_cons] at unpaid least
    unfold dispatchList at *
    rw [selectMethod,selectMethod]
    split
    · rw [paidArm,unpaid.1,arm_guard cd m 0 (by omega)]
      simp only [Bool.false_or, beq_iff_eq]
      by_cases val : callValue cd = 0
      · by_cases len : 4 + 32*n ≤ dataSize cd
        · simp [val,len,arm_guard cd m n len]
        · have bad : ¬ valid cd m := fun h =>
            len (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 32 least.1) 4) h.1)
          simp [val,len,bad]
      · simp [val]
    · exact ih unpaid.2 least.2

private theorem least_width (ms : List (MethodOf α)) (n : Nat) (m : MethodOf α)
    (h : m ∈ ms ∨ n ≤ width m.params) :
    (ms.map (width ·.params)).foldl min n ≤ width m.params := by
  induction ms generalizing n with
  | nil => simpa using h
  | cons a ms ih =>
    simp only [List.map_cons,List.foldl_cons]
    apply ih
    rcases h with h|h
    · rcases List.mem_cons.mp h with rfl|h
      · exact .inr (Nat.min_le_right ..)
      exact .inl h
    exact .inr (Nat.le_trans (Nat.min_le_left ..) h)

/-- Fusing the payment and common head checks preserves even malformed calls,
    including a one-method table and every possible revert payload. -/
theorem dispatch_nonpayable (ms : List (MethodOf α)) (cd : Call)
    (unpaid : ∀ m ∈ ms, m.payable = false) :
    dispatch ms cd = dispatch ms cd (.perMethod (.error [])) := by
  match ms with
  | [] => simp [dispatch,closed,selectMethod]
  | [m] =>
    have no := unpaid m (by simp)
    let n := width m.params
    have flag : matchSelector cd m.selector.toNat n = 0 ∨ matchSelector cd m.selector.toNat n = 1 := by
      unfold matchSelector weq wiszero
      repeat' first | split | decide
    rw [dispatch,closed,single,dispatch]
    by_cases size : 4 ≤ dataSize cd
    · rw [ite_eq_left size,selectMethod,paidArm,no,arm_guard cd m 0 (by omega)]
      have iffFlag : matchSelector cd m.selector.toNat n ≠ 0 ↔
          selector cd = m.selector.toNat ∧ callValue cd = 0 ∧ 4 + 32*n ≤ dataSize cd := by
        by_cases sel : selector cd = m.selector.toNat <;> by_cases val : callValue cd = 0 <;>
          by_cases len : dataSize cd < 4 + 32*n <;> simp [matchSelector,weq,sel,val,wiszero,wlt,len,wand] <;> omega
      have validFlag := flags (overlaps cd n m.params 0) _ flag
      rw [iffFlag] at validFlag
      unfold n at validFlag
      simp only [validFlag,selectMethod,valid,List.all_eq_true,beq_iff_eq,weq,Bool.false_or]
      by_cases sel : selector cd = m.selector.toNat <;> by_cases val : callValue cd = 0 <;>
        simp [sel,val]
    · have short : dataSize cd < 4 + 32 * width m.params := by omega
      rw [ite_eq_right size,ite_eq_right]
      intro h
      have passed := ((flags _ _ flag).mp h).1
      simp [matchSelector,n,wlt,short,wiszero,wand] at passed
  | a :: b :: ms =>
    let n := ((b :: ms).map (width ·.params)).foldl min (width a.params)
    have least (m) (h : m ∈ a :: b :: ms) : n ≤ width m.params :=
      least_width _ _ _ (by rcases List.mem_cons.mp h with rfl|h; exact .inr (Nat.le_refl _); exact .inl h)
    rw [dispatch,closed,dispatch]
    generalize hn : ((b :: ms).map (width ·.params)).foldl min (width a.params) = k at *
    change ∀ m ∈ a :: b :: ms, ((b :: ms).map (width ·.params)).foldl min (width a.params) ≤ width m.params at least
    rw [hn] at least
    by_cases size : 4 ≤ dataSize cd
    · rw [ite_eq_left size, select_guard cd _ k unpaid least size]
      split
      · rename_i h
        simp [h,wlt,Nat.not_lt.mpr size,wiszero,wand]
        split <;> simp_all
      · by_cases val : callValue cd = 0 <;> by_cases len : dataSize cd < 4 + 32*k <;>
          simp [wor,Nat.or_eq_zero_iff,wlt,val,len,Nat.not_lt.symm]
    · have short : dataSize cd < 4 + 32*k := by omega
      simp [size,wlt,Nat.lt_of_not_le size,short,wand,wiszero,wor,Nat.or_eq_zero_iff]

end Tarn.ABI
