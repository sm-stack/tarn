/- Link rules for signed words. The reader gives each literal of a rule, such
   as the shift that a width needs, with a proof that it is the right one. -/
import Tarn.Tx.Link
import Tarn.Tx.Signed

theorem Tarn.Tx.signExtend_lt (bits w : Nat) : Tarn.Tx.signExtend bits w < Tarn.W :=
  Tarn.Kernel.sarW_wshl_lt ..

namespace Tarn.Tx.Link
open Surface

variable {n : Nat}

/-! ### Bounds of what an operation gives -/

theorem add_lt (a b : Nat) : wadd a b < W := Nat.mod_lt _ (by decide)
theorem sub_lt (a b : Nat) : wsub a b < W := Nat.mod_lt _ (by decide)
theorem mul_lt (a b : Nat) : wmul a b < W := Nat.mod_lt _ (by decide)
theorem xor_lt (a b : Nat) (ha : a < W) (hb : b < W) : wxor a b < W := Nat.xor_lt_two_pow ha hb
theorem eq_lt (a b : Nat) : weq a b < W := by unfold weq; split <;> decide
theorem lt_lt (a b : Nat) : wlt a b < W := by unfold wlt; split <;> decide
theorem zero_lt (a : Nat) : wiszero a < W := by unfold wiszero; split <;> decide
theorem slt_lt (a b : Nat) : sltW a b < W := by
  unfold sltW
  repeat' split
  all_goals decide
theorem sar_lt (s a b : Nat) : sarW s (wshl a b) < W := Kernel.sarW_lt _ (by
  unfold wshl; split
  · exact Nat.mod_lt _ (by decide)
  · decide)

/-! ### Flags

A comparison that is kept, and not only branched on, as a word of 0 or 1. The
instance of `decide` is the one that is there: it can speak of the source where
the test has words by now, and `simp` would look for its own. -/

section
variable (a b : Nat) (p q : Prop)

theorem bool_eq {_ : Decidable (a = b)} : boolWord (decide (a = b)) = weq a b := by by_cases h : a = b <;> simp [boolWord,weq,h]
theorem bool_ne {_ : Decidable (a ≠ b)} : boolWord (decide (a ≠ b)) = wiszero (weq a b) := by
  by_cases h : a = b <;> simp [boolWord,weq,wiszero,h]
theorem bool_lt {_ : Decidable (a < b)} : boolWord (decide (a < b)) = wlt a b := by by_cases h : a < b <;> simp [boolWord,wlt,h]
theorem bool_le {_ : Decidable (a ≤ b)} : boolWord (decide (a ≤ b)) = wiszero (wlt b a) := by
  by_cases h : b < a
  · simp [boolWord,wlt,wiszero,h,Nat.not_le.mpr h]
  · simp [boolWord,wlt,wiszero,h,Nat.not_lt.mp h]
/-- Goes before `bool_ne`, which holds of it too. -/
theorem bool_slt {_ : Decidable (sltW a b ≠ 0)} : boolWord (decide (sltW a b ≠ 0)) = sltW a b := by
  unfold sltW boolWord
  repeat' split
  all_goals simp_all
theorem bool_not [Decidable p] {_ : Decidable (¬p)} : boolWord (decide (¬p)) = wiszero (boolWord (decide p)) := by
  by_cases h : p <;> simp [boolWord,wiszero,h]
theorem bool_and [Decidable p] [Decidable q] {_ : Decidable (p ∧ q)} :
    boolWord (decide (p ∧ q)) = wand (boolWord (decide p)) (boolWord (decide q)) := by
  by_cases h : p <;> by_cases g : q <;> simp [boolWord,wand,h,g]
theorem bool_or [Decidable p] [Decidable q] {_ : Decidable (p ∨ q)} :
    boolWord (decide (p ∨ q)) = wor (boolWord (decide p)) (boolWord (decide q)) := by
  by_cases h : p <;> by_cases g : q <;> simp [boolWord,wor,h,g]
end

theorem flag_neg (a : Bool) : boolWord (!a) = wiszero (boolWord a) := by cases a <;> rfl
theorem flag_both (a b : Bool) : boolWord (a && b) = wand (boolWord a) (boolWord b) := by cases a <;> cases b <;> rfl
theorem flag_either (a b : Bool) : boolWord (a || b) = wor (boolWord a) (boolWord b) := by cases a <;> cases b <;> rfl

/-! ### Choices

`let x := if p then a else b` with a value on each side. Both are computed,
and no jump picks one. -/

/-- `m` where `c` is 1 and `n` where it is 0. -/
def mixed (c m n : Nat) : Nat := wxor n (wmul c (wxor m n))

section
variable (p : Prop) {_ : Decidable p}

theorem mixed_as (c m n : Nat) : mixed c m n = wxor n (wmul c (wxor m n)) := rfl
theorem mixed_turned (c m n : Nat) : mixed c m n = wxor n (wmul c (wxor n m)) :=
  congrArg (fun x => wxor n (wmul c x)) (Nat.xor_comm m n)

private theorem mixed_eq {m n : Nat} (hm : m < W) (hn : n < W) :
    mixed (boolWord (decide p)) m n = if p then m else n := by
  have lt : m ^^^ n < W := Nat.xor_lt_two_pow hm hn
  by_cases h : p
  · show n ^^^ (_ * (m ^^^ n)) % W = _
    simp only [h,decide_true,boolWord,ite_true,Nat.one_mul,Nat.mod_eq_of_lt lt]
    rw [Nat.xor_comm m,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  · show n ^^^ (_ * (m ^^^ n)) % W = _
    simp [h,boolWord]

private theorem mixed_lt {m n k : Nat} (hm : m < W) (hn : n < W) (a : m < k) (b : n < k) :
    mixed (boolWord (decide p)) m n < k := by
  rw [mixed_eq p hm hn]; split <;> assumption

private theorem address_lt (a : Address) : a.val < W := Nat.lt_trans a.bound (by decide)

theorem nat_ite {m n : Nat} (hm : m < W) (hn : n < W) : (if p then m else n) = mixed (boolWord (decide p)) m n :=
  (mixed_eq p hm hn).symm
theorem word_ite (a b : Word256 d) : (if p then a else b) =
    ⟨mixed (boolWord (decide p)) a.val b.val,mixed_lt p a.bound b.bound a.bound b.bound⟩ := by
  simp only [mixed_eq p a.bound b.bound]; split <;> rfl
theorem int_ite (a b : IntN n) : (if p then a else b) =
    ⟨mixed (boolWord (decide p)) a.val b.val,mixed_lt p a.bound b.bound a.bound b.bound⟩ := by
  simp only [mixed_eq p a.bound b.bound]; split <;> rfl
theorem addr_ite (a b : Address) : (if p then a else b) =
    ⟨mixed (boolWord (decide p)) a.val b.val,mixed_lt p (address_lt a) (address_lt b) a.bound b.bound⟩ := by
  simp only [mixed_eq p (address_lt a) (address_lt b)]; split <;> rfl

private theorem flag_lt (a : Bool) : boolWord a < W := by cases a <;> decide

theorem flag_ite (a b : Bool) :
    boolWord (if p then a else b) = mixed (boolWord (decide p)) (boolWord a) (boolWord b) := by
  rw [mixed_eq p (flag_lt a) (flag_lt b)]; split <;> rfl
theorem flag_if (a b : Bool) :
    ((if p then a else b) = true) = (mixed (boolWord (decide p)) (boolWord a) (boolWord b) ≠ 0) := by
  rw [mixed_eq p (flag_lt a) (flag_lt b)]; split <;> cases a <;> cases b <;> simp [boolWord]
end

/-! ### Tests of flags

Two flags are compared as words. One of two flags is a test where a condition
has it. The value of such a choice stays with `flag_ite`. -/

theorem flag_beq (a b : Bool) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
theorem flag_bne (a b : Bool) : (a != b) = decide (¬ a = b) := by cases a <;> cases b <;> rfl
/-- The instance is of what `b` was before it was rewritten. -/
theorem flag_held (b : Bool) {_ : Decidable (b = true)} : decide (b = true) = b := by cases b <;> simp
theorem flag_apart (a b : Bool) : (a ≠ b) = ¬ a = b := rfl
theorem flag_same (a b : Bool) : (a = b) = (boolWord a = boolWord b) := by cases a <;> cases b <;> simp [boolWord]
theorem flag_off (a : Bool) : (a = false) = ((!a) = true) := by cases a <;> simp
theorem off_flag (a : Bool) : (false = a) = ((!a) = true) := by cases a <;> simp
theorem on_flag (a : Bool) : (true = a) = (a = true) := by cases a <;> simp

section
variable (p : Prop) {_ : Decidable p}

theorem flag_pick (a b : Bool) :
    (if p then a else b) = decide (mixed (boolWord (decide p)) (boolWord a) (boolWord b) ≠ 0) := by
  rw [mixed_eq p (flag_lt a) (flag_lt b)]; split <;> cases a <;> cases b <;> simp [boolWord]
theorem test_pick (a b : Prop) [Decidable a] [Decidable b] :
    (if p then a else b) = (mixed (boolWord (decide p)) (boolWord (decide a)) (boolWord (decide b)) ≠ 0) := by
  rw [← flag_if]; split <;> simp
end

/-- What a decided flag requires. -/
theorem req_on (e : List Nat) : (Core.req true e : Tx Unit) = pure () := by unfold Core.req; rfl
theorem req_off (e : List Nat) : (Core.req false e : Tx Unit) = throw e := by unfold Core.req; rfl

/-! ### Words -/

theorem int_lt (a b : IntN n) : (a < b) = (sltW a.val b.val ≠ 0) := rfl
theorem int_le (a b : IntN n) : (a ≤ b) = (sltW b.val a.val = 0) := rfl
theorem int_eq (a b : IntN n) : (a = b) = (a.val = b.val) := propext (IntN.eqVal a b)
theorem int_ne (a b : IntN n) : (a ≠ b) = (a.val ≠ b.val) := congrArg Not (int_eq a b)
theorem int_beq (a b : IntN n) : (a == b) = decide (a.val = b.val) := rfl
theorem int_bne (a b : IntN n) : (a != b) = !decide (a.val = b.val) := rfl
theorem int_ofWord (x : Nat) : (IntN.ofWord x : IntN n).val = sarW (256-n) (wshl (256-n) x) := rfl
theorem int_sar (x : IntN n) (k : Nat) : (x >>> k).val = sarW k x.val := rfl
theorem int_field (k : Nat) (w : U256) : (IntN.field n k w).val = sarW (256-n) (wshl (256-n-k) w.val) := rfl

theorem whole {x : Nat} (h : x < W) : signExtend 256 x = x := by
  have e : wshl 0 x = x := by
    unfold wshl
    rw [ite_eq_left (by decide),Nat.pow_zero]
    rw [Nat.mul_one]
    exact Nat.mod_eq_of_lt h
  show sarW 0 (wshl 0 x) = x
  rw [e]
  unfold sarW
  simp only [Nat.pow_zero,Nat.div_one,show (0:Nat) < 256 by decide,ite_true]
  split
  · exact Nat.sub_sub_self (Nat.le_sub_one_of_lt h)
  · rfl

theorem bounded {x v : Nat} (h : x = v) (lt : x < W) : v < W := h ▸ lt
theorem whole_add (a b : Nat) : signExtend 256 (wadd a b) = wadd a b := whole (Nat.mod_lt _ (by decide))
theorem whole_sub (a b : Nat) : signExtend 256 (wsub a b) = wsub a b := whole (Nat.mod_lt _ (by decide))
theorem whole_mul (a b : Nat) : signExtend 256 (wmul a b) = wmul a b := whole (Nat.mod_lt _ (by decide))
theorem whole_div (a b : Nat) : signExtend 256 (sdivW a b) = sdivW a b := whole (Kernel.sdivW_lt ..)

private theorem nonneg {x : Nat} : sltW x 0 = 0 ↔ x < 2^255 := by
  unfold sltW isNeg
  by_cases h : 2^255 ≤ x
  · simp [h,Nat.not_lt.mpr h]
  · simp [h,Nat.lt_of_not_le h]

/-! ### Checked arithmetic

`c` is the word that comes out, extended from the width of the type. A panic is
the one of the unsigned operations. -/

private theorem tested (x : May (IntN n)) (c : U256) (p : U256 → Prop) [∀ c, Decidable (p c)]
    (yes : p c → x = .ok ⟨c.val,c.bound⟩) (no : ¬ p c → x = .error (panicPayload 0x11)) :
    (liftM x : Tx (IntN n)) = named c >>= fun c =>
      if p c then pure ⟨c.val,c.bound⟩ else abort 0x4e487b71 [0x11] := by
  show _ = if p c then _ else _
  by_cases h : p c
  · rw [yes h,ite_eq_left h]; rfl
  · rw [no h,ite_eq_right h,← panic_eq]; rfl

private theorem known (x : May (IntN n)) (c : U256) (is : x = .ok ⟨c.val,c.bound⟩) :
    (liftM x : Tx (IntN n)) = named c >>= fun c => pure ⟨c.val,c.bound⟩ := by rw [is]; rfl

theorem int_add (a b : IntN n) (c : U256) (hc : signExtend n (wadd a.val b.val) = c.val) :
    (liftM (a + b : May (IntN n)) : Tx (IntN n)) = named c >>= fun c =>
      if sltW c.val a.val = sltW b.val 0 then pure ⟨c.val,c.bound⟩ else abort 0x4e487b71 [0x11] := by
  have is : (a + b : May (IntN n)) =
      if sltW (signExtend n (wadd a.val b.val)) a.val ≠ sltW b.val 0 then .error (panicPayload 0x11)
      else .ok ⟨signExtend n (wadd a.val b.val),signExtend_lt ..⟩ := by
    show Checked.signedAdd a b = _
    unfold Checked.signedAdd
    show (if sltW (signExtend n (wadd a.val b.val)) a.val ≠ _ then _ else _) = _
    split <;> rfl
  simp only [hc] at is
  refine tested _ c (fun c => sltW c.val a.val = sltW b.val 0) (fun h => ?_) fun h => ?_
  · rw [is,ite_eq_right (not_not_intro h)]
  · rw [is,ite_eq_left h]

theorem int_sub (a b : IntN n) (c : U256) (hc : signExtend n (wsub a.val b.val) = c.val) :
    (liftM (a - b : May (IntN n)) : Tx (IntN n)) = named c >>= fun c =>
      if sltW a.val c.val = sltW b.val 0 then pure ⟨c.val,c.bound⟩ else abort 0x4e487b71 [0x11] := by
  have is : (a - b : May (IntN n)) =
      if sltW a.val (signExtend n (wsub a.val b.val)) ≠ sltW b.val 0 then .error (panicPayload 0x11)
      else .ok ⟨signExtend n (wsub a.val b.val),signExtend_lt ..⟩ := by
    show Checked.signedSub a b = _
    unfold Checked.signedSub
    show (if sltW _ (signExtend n (wsub a.val b.val)) ≠ _ then _ else _) = _
    split <;> rfl
  simp only [hc] at is
  refine tested _ c (fun c => sltW a.val c.val = sltW b.val 0) (fun h => ?_) fun h => ?_
  · rw [is,ite_eq_right (not_not_intro h)]
  · rw [is,ite_eq_left h]

private theorem ands (p q : Prop) [Decidable p] [Decidable q] :
    wand (if p then 1 else 0) (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
  by_cases p <;> by_cases q <;> simp [*,wand]

private theorem both {x y p q : Nat} : wand (weq x p) (weq y q) = 0 ↔ ¬ (x = p ∧ y = q) := by
  unfold weq
  rw [ands]
  split <;> simp [*]

/-- `least` is the least number of the type and `top` is -1. -/
private theorem mul_is (a b : IntN n) (c : U256) (least top : Nat) (hl : wsub 0 (wshl (n-1) 1) = least) (ht : W-1 = top)
    (hc : signExtend n (wmul a.val b.val) = c.val) : (a * b : May (IntN n)) =
      if ¬ (b.val = least ∧ a.val = top) ∧ (a.val = 0 ∨ sdivW c.val a.val = b.val) then .ok ⟨c.val,c.bound⟩
      else .error (panicPayload 0x11) := by
  subst hl ht
  have zero (x : Nat) : wand (wiszero (wiszero a.val)) (wiszero (weq x b.val)) = 0 ↔ a.val = 0 ∨ x = b.val := by
    unfold wiszero weq
    by_cases h : a.val = 0 <;> by_cases g : x = b.val <;> simp [h,g,wand]
  have ors (x y : Nat) : wor x y = 0 ↔ x = 0 ∧ y = 0 := Nat.or_eq_zero_iff
  show Checked.signedMul a b = _
  unfold Checked.signedMul
  show (if wor (wand (weq b.val (wsub 0 (wshl (n-1) 1))) (weq a.val (W-1)))
    (wand (wiszero (wiszero a.val)) (wiszero (weq (sdivW (signExtend n (wmul a.val b.val)) a.val) b.val))) ≠ 0 then _ else _) = _
  have out : (⟨c.val,c.bound⟩ : IntN n) = ⟨signExtend n (wmul a.val b.val),signExtend_lt ..⟩ := by congr 1; exact hc.symm
  rw [out,← hc]
  have key := (ors (wand (weq b.val (wsub 0 (wshl (n-1) 1))) (weq a.val (W-1)))
    (wand (wiszero (wiszero a.val)) (wiszero (weq (sdivW (signExtend n (wmul a.val b.val)) a.val) b.val)))).trans
    (and_congr both (zero _))
  split
  · rename_i h; rw [ite_eq_right (mt key.mpr h)]; rfl
  · rename_i h; rw [ite_eq_left (key.mp (Decidable.not_not.mp h))]; rfl

theorem int_mul (a b : IntN n) (c : U256) (least top : Nat) (hl : wsub 0 (wshl (n-1) 1) = least) (ht : W-1 = top)
    (hc : signExtend n (wmul a.val b.val) = c.val) :
    (liftM (a * b : May (IntN n)) : Tx (IntN n)) = named c >>= fun c =>
      if ¬ (b.val = least ∧ a.val = top) ∧ (a.val = 0 ∨ sdivW c.val a.val = b.val) then pure ⟨c.val,c.bound⟩
      else abort 0x4e487b71 [0x11] := by
  have is := mul_is a b c least top hl ht hc
  exact tested _ c (fun c => ¬ (b.val = least ∧ a.val = top) ∧ (a.val = 0 ∨ sdivW c.val a.val = b.val))
    (fun h => is.trans (ite_eq_left h)) fun h => is.trans (ite_eq_right h)

/-- The operand on the left is known, and neither 0 nor -1. -/
theorem int_mul_left (a b : IntN n) (c : U256) (hc : signExtend n (wmul a.val b.val) = c.val)
    (nz : a.val ≠ 0 ∧ a.val ≠ W-1) :
    (liftM (a * b : May (IntN n)) : Tx (IntN n)) = named c >>= fun c =>
      if sdivW c.val a.val = b.val then pure ⟨c.val,c.bound⟩ else abort 0x4e487b71 [0x11] := by
  have is := mul_is a b c _ _ rfl rfl hc
  exact tested _ c (fun c => sdivW c.val a.val = b.val)
    (fun h => is.trans (ite_eq_left ⟨fun e => nz.2 e.2,.inr h⟩))
    fun h => is.trans (ite_eq_right fun e => e.2.elim nz.1 h)

/-- The operand on the right is known, and not the least number. -/
theorem int_mul_right (a b : IntN n) (c : U256) (hc : signExtend n (wmul a.val b.val) = c.val)
    (big : b.val ≠ wsub 0 (wshl (n-1) 1)) :
    (liftM (a * b : May (IntN n)) : Tx (IntN n)) = named c >>= fun c =>
      if a.val = 0 ∨ sdivW c.val a.val = b.val then pure ⟨c.val,c.bound⟩ else abort 0x4e487b71 [0x11] := by
  have is := mul_is a b c _ _ rfl rfl hc
  exact tested _ c (fun c => a.val = 0 ∨ sdivW c.val a.val = b.val)
    (fun h => is.trans (ite_eq_left ⟨fun e => big e.1,h⟩)) fun h => is.trans (ite_eq_right fun e => h e.2)

private theorem div_is (a b : IntN n) (c : U256) (hc : signExtend n (sdivW a.val b.val) = c.val) : (a / b : May (IntN n)) =
      if b.val = 0 then .error (panicPayload 0x12)
      else if a.val = wsub 0 (wshl (n-1) 1) ∧ b.val = W-1 then .error (panicPayload 0x11)
      else .ok ⟨c.val,c.bound⟩ := by
  have out : (⟨c.val,c.bound⟩ : IntN n) = ⟨signExtend n (sdivW a.val b.val),signExtend_lt ..⟩ := by congr 1; exact hc.symm
  rw [out]
  show Checked.signedDiv a b = _
  unfold Checked.signedDiv
  by_cases z : b.val = 0
  · rw [ite_eq_left z,ite_eq_left z]; rfl
  rw [ite_eq_right z,ite_eq_right z]
  show (if wand (weq a.val (wsub 0 (wshl (n-1) 1))) (weq b.val (W-1)) ≠ 0 then _ else _) = _
  by_cases h : a.val = wsub 0 (wshl (n-1) 1) ∧ b.val = W-1
  · rw [ite_eq_left h,ite_eq_left fun e => both.mp e h]; rfl
  · rw [ite_eq_right h,ite_eq_right (not_not_intro (both.mpr h))]; rfl

theorem int_div (a b : IntN n) (c : U256) (least top : Nat) (hl : wsub 0 (wshl (n-1) 1) = least) (ht : W-1 = top)
    (hc : signExtend n (sdivW a.val b.val) = c.val) :
    (liftM (a / b : May (IntN n)) : Tx (IntN n)) =
      if b.val ≠ 0 then
        if ¬ (a.val = least ∧ b.val = top) then named c >>= fun c => pure ⟨c.val,c.bound⟩ else abort 0x4e487b71 [0x11]
      else abort 0x4e487b71 [0x12] := by
  subst hl ht
  rw [div_is a b c hc]
  by_cases z : b.val = 0
  · rw [ite_eq_left z,ite_eq_right (not_not_intro z),← panic_eq]; rfl
  rw [ite_eq_right z,ite_eq_left z]
  split
  · rw [← panic_eq]; rfl
  · rfl

/-- The divisor is known, and neither 0 nor -1. -/
theorem int_div_known (a b : IntN n) (c : U256) (hc : signExtend n (sdivW a.val b.val) = c.val)
    (nz : b.val ≠ 0 ∧ b.val ≠ W-1) :
    (liftM (a / b : May (IntN n)) : Tx (IntN n)) = named c >>= fun c => pure ⟨c.val,c.bound⟩ :=
  known _ c ((div_is a b c hc).trans ((ite_eq_right nz.1).trans (ite_eq_right fun e => nz.2 e.2)))

private theorem mod_is (a b : IntN n) (c : U256) (hc : smodW a.val b.val = c.val) : (a % b : May (IntN n)) =
      if b.val = 0 then .error (panicPayload 0x12) else .ok ⟨c.val,c.bound⟩ := by
  have out : (⟨c.val,c.bound⟩ : IntN n) = ⟨smodW a.val b.val,Kernel.smodW_lt ..⟩ := by congr 1; exact hc.symm
  rw [out]
  show Checked.signedMod a b = _
  unfold Checked.signedMod
  split <;> rfl

theorem int_mod (a b : IntN n) (c : U256) (hc : smodW a.val b.val = c.val) :
    (liftM (a % b : May (IntN n)) : Tx (IntN n)) =
      if b.val ≠ 0 then named c >>= fun c => pure ⟨c.val,c.bound⟩ else abort 0x4e487b71 [0x12] := by
  rw [mod_is a b c hc]
  by_cases z : b.val = 0
  · rw [ite_eq_left z,ite_eq_right (not_not_intro z),← panic_eq]; rfl
  · rw [ite_eq_right z,ite_eq_left z]; rfl

theorem int_mod_known (a b : IntN n) (c : U256) (hc : smodW a.val b.val = c.val) (nz : b.val ≠ 0) :
    (liftM (a % b : May (IntN n)) : Tx (IntN n)) = named c >>= fun c => pure ⟨c.val,c.bound⟩ :=
  known _ c ((mod_is a b c hc).trans (ite_eq_right nz))

/-! ### Casts -/

private theorem required_is {α : Type} {p q : Prop} [Decidable p] [Decidable q] (a : α) (is : p ↔ q) :
    (liftM (if p then pure a else throw [] : May α) : Tx α) = Core.req (decide q) [] >>= fun _ => pure a := by
  by_cases h : p
  · rw [ite_eq_left h,decide_eq_true (is.mp h)]; unfold Core.req; rfl
  · rw [ite_eq_right h,decide_eq_false (mt is.mpr h)]; unfold Core.req; rfl

theorem int_wider (m : Nat) (x : IntN n) (h : n ≤ m) :
    (liftM (x.toInt m) : Tx (IntN m)) = pure ⟨x.val,x.bound⟩ := by
  unfold IntN.toInt; rw [ite_eq_left (.inl h)]; rfl

theorem int_narrower (m s : Nat) (x : IntN n) (h : ¬ n ≤ m) (hs : 256-m = s) :
    (liftM (x.toInt m) : Tx (IntN m)) =
      Core.req (decide (sarW s (wshl s x.val) = x.val)) [] >>= fun _ => pure ⟨x.val,x.bound⟩ := by
  subst hs
  exact required_is _ ⟨fun e => e.resolve_left h,.inr⟩

/-- One comparison of words without a sign says both. -/
theorem int_unsigned (m most : Nat) (x : IntN n) (h : 2^(min m 255) - 1 = most) :
    (liftM (x.toUint m) : Tx U256) = Core.req (decide (x.val ≤ most)) [] >>= fun _ => pure ⟨x.val,x.bound⟩ := by
  subst h
  refine required_is _ ?_
  rw [nonneg]
  have pos (k : Nat) : 0 < 2^k := Nat.two_pow_pos k
  have low := pos (min m 255)
  by_cases le : m ≤ 255
  · rw [Nat.min_eq_left le] at *
    have := Nat.pow_le_pow_right (n := 2) (by decide) le
    exact ⟨fun e => e.2,fun e => ⟨by omega,e⟩⟩
  · rw [Nat.min_eq_right (Nat.le_of_not_le le)] at *
    have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_le le)
    exact ⟨fun e => Nat.le_sub_one_of_lt e.1,fun e => ⟨by omega,by omega⟩⟩

theorem word_signed (m most : Nat) (x : U256) (h : 2^(m-1) - 1 = most) :
    (liftM (x.toInt m) : Tx (IntN m)) = Core.req (decide (x.val ≤ most)) [] >>= fun _ => pure ⟨x.val,x.bound⟩ := by
  subst h; exact required_is _ Iff.rfl

theorem word_narrower (m most : Nat) (x : U256) (h : 2^m - 1 = most) :
    (liftM (x.toUint m) : Tx U256) = Core.req (decide (x.val ≤ most)) [] >>= fun _ => pure x := by
  subst h; exact required_is _ Iff.rfl

end Tarn.Tx.Link
