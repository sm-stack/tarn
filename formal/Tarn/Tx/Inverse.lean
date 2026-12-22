/- What a source that returned must have done, one step at a time. For the
   functional claims of a project. Compilation does not use this. -/
import Tarn.Tx.Normalize
import Tarn.Tx.Turns

namespace Tarn.Tx.Inverse
open Surface

variable {α β : Type} {cd : TxCall} {s t : Own}

theorem ran {x : Tx α} {k : α → Tx β} {b : β} (h : (x >>= k) cd s = .pure b t) :
    ∃ a u, x cd s = .pure a u ∧ k a cd u = .pure b t := by
  rw [Tx.bind_apply] at h
  cases e : x cd s <;> rw [e] at h
  case pure a u => exact ⟨a,u,rfl,h⟩
  all_goals cases h

theorem required {b : Bool} {u : Unit} (h : (Core.req b [] : Tx Unit) cd s = .pure u t) :
    b = true ∧ s = t := by
  rw [req_apply] at h
  cases b
  · cases h
  · injection h with _ e
    exact ⟨rfl,e⟩

theorem added {x y z : U256} (h : (x + y : Tx U256) cd s = .pure z t) :
    z.val = x.val + y.val ∧ s = t := by
  change ((if (x.val + y.val) % W < x.val then throw (Surface.panicPayload 17) else
    pure (Surface.Checked.Operand.pack (wadd x.val y.val))) : Tx U256) cd s = _ at h
  rw [Link.packAdd] at h
  have hx : x.val < W := x.bound
  have hy : y.val < W := y.bound
  split at h
  · cases h
  · injection h with e same
    subst e
    refine ⟨?_,same⟩
    change (x.val + y.val) % W = _
    by_cases fit : x.val + y.val < W
    · exact Nat.mod_eq_of_lt fit
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt fit),Nat.mod_eq_of_lt (by omega)] at *
      omega

theorem subtracted {x y z : U256} (h : (x - y : Tx U256) cd s = .pure z t) :
    y.val ≤ x.val ∧ z.val = x.val - y.val ∧ s = t := by
  change ((if x.val < y.val then throw (Surface.panicPayload 17) else
    pure (Surface.Checked.Operand.pack (wsub x.val y.val))) : Tx U256) cd s = _ at h
  rw [Link.packSub] at h
  have hx : x.val < W := x.bound
  have hy : y.val < W := y.bound
  split at h
  · cases h
  · rename_i le
    injection h with e same
    subst e
    refine ⟨Nat.le_of_not_lt le,?_,same⟩
    change (W + x.val - y.val) % W = _
    rw [show W + x.val - y.val = x.val - y.val + W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem stored {k v : Nat} {u : Unit} (h : sstore k v cd s = .pure u t) : t = s.sstore k v := by
  unfold sstore write at h
  split at h
  · cases h
  · injection h with _ e
    exact e.symm

theorem emitted {l : Log} {u : Unit} (h : emit l cd s = .pure u t) : t = s.emit l := by
  unfold emit write at h
  split at h
  · cases h
  · injection h with _ e
    exact e.symm

theorem put_slot (s : Own) (k v : Nat) : (s.sstore k v).slot k = v := ite_eq_left rfl

/-- A loop that returned ran every turn, if none of them breaks. `P i a` is
    what holds of the carried words before turn `i`. -/
theorem looped {σ : Type} {n : Nat} {pos : 0 < 1} {init a : σ} {f : Nat → σ → Tx (ForInStep σ)}
    (P : Nat → σ → Prop) (first : P 0 init)
    (turn : ∀ i a u r v, i < n → P i a → f i a cd u = .pure r v → ∃ b, r = .yield b ∧ P (i+1) b)
    (h : (forIn (m := Tx) (Std.Legacy.Range.mk 0 n 1 pos) init f) cd s = .pure a t) : P n a := by
  have size : Std.Legacy.Range.size ⟨0,n,1,pos⟩ = n := by
    simp [Std.Legacy.Range.size]
  change (Core.forLoop (Std.Legacy.Range.size ⟨0,n,1,pos⟩) init fun i a =>
    f (0 + i * 1) a >>= fun
      | .done b => pure (.brk b)
      | .yield b => pure (.cont b)) cd s = _ at h
  rw [size] at h
  unfold Core.forLoop at h
  change (turns _ n init) cd s = _ at h
  suffices ∀ r a' s, r ≤ n → P (n-r) a' → (turns _ r a') cd s = .pure a t → P n a from
    this n init s (Nat.le_refl _) (by rwa [Nat.sub_self]) h
  intro r
  induction r with
  | zero =>
    intro a' s _ p h
    injection h with e _
    rwa [e] at p
  | succ r ih =>
    intro a' s le p h
    rw [turns,Nat.min_eq_left le] at h
    obtain ⟨x,v,step,h⟩ := ran h
    obtain ⟨_,_,step,back⟩ := ran step
    obtain ⟨y,_,step,inner⟩ := ran step
    rw [Nat.zero_add,Nat.mul_one] at step
    obtain ⟨b,rfl,q⟩ := turn _ a' s y _ (by omega) p step
    cases inner
    cases back
    exact ih b _ (by omega) (by rwa [show n-(r+1)+1 = n-r by omega] at q) h

end Tarn.Tx.Inverse
