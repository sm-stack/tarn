/- Conservative extension of every successful stock execution. Satellite
   invocations reuse Tarn.exec, including the stock fuel discipline. -/
import Tarn.TxProto.Machine

namespace Tarn.TxProto

private theorem base_lift (tx : TxCall) (code : List Nat) (m : State) (pc : Nat) (i : Instr)
    (ok : execI tx.toCall code i pc m.toMachine ≠ .fail) :
    baseStep tx code m pc i =
      liftStep m.own (baseRet tx m i) (execI tx.toCall code i pc m.toMachine) := by
  unfold baseStep
  dsimp only
  split
  · rename_i gas addr off len o l st hi hs
    split
    · rename_i opened
      exfalso
      apply ok
      simp only [execI, hs]
      split
      · rfl
      split
      · rfl
      unfold isOpen at opened
      obtain ⟨hp, hc⟩ := Bool.and_eq_true_iff.mp opened
      rw [Option.isNone_iff_eq_none.mp hp]
      simp [hc]
    · rfl
  · rfl

private theorem step_lift (tx : TxCall) (code : List Nat) (m : Machine) (s : Own)
    (d : List Nat) (ok : Tarn.step tx.toCall code m ≠ .fail) :
    ∃ ret, step tx code ⟨m,s,d⟩ = liftStep s ret (Tarn.step tx.toCall code m) := by
  unfold Tarn.step at ok ⊢
  cases hd : decode (drop m.pc code) with
  | none => simp [hd] at ok
  | some pair =>
    obtain ⟨i, len⟩ := pair
    simp only [hd] at ok
    refine ⟨baseRet tx ⟨m,s,d⟩ i, ?_⟩
    simp only [step, fetch, decodeAt, hd]
    exact base_lift tx code ⟨m,s,d⟩ (m.pc + len) i ok

theorem lift_exec (tx : TxCall) (code : List Nat) (s : Own) (fuel : Nat)
    (m : Machine) (d : List Nat) (out : Outcome)
    (h : exec tx.toCall code fuel m = some out) :
    segment tx code fuel ⟨m,s,d⟩ = some (.done (ofOutcome s out)) := by
  induction fuel generalizing m d with
  | zero => contradiction
  | succ n ih =>
    rw [exec] at h
    have ok : Tarn.step tx.toCall code m ≠ .fail := by
      intro hf
      rw [hf] at h
      contradiction
    obtain ⟨ret, hs⟩ := step_lift tx code m s d ok
    rw [segment, hs]
    cases ht : Tarn.step tx.toCall code m <;> rw [ht] at h
    · exact ih _ _ h
    · cases h; rfl
    · rename_i input target k
      cases he : exec input target n ⟨0, [], fun _ => 0⟩ <;>
        simp only [he, liftStep] at h ⊢
      · contradiction
      · exact ih _ _ h
    · contradiction

theorem lift_runs {cd : Call} {code : List Nat} {out : Outcome} (h : Tarn.Runs cd code out)
    (tx : TxCall) (extendsCall : tx.toCall = cd) (pre : Own) :
    Runs tx pre code (ofOutcome pre out) := by
  subst cd
  obtain ⟨fuel, hf⟩ := h
  have run := lift_exec tx code pre fuel _ [] out hf
  cases out <;> exact ⟨fuel, run⟩

end Tarn.TxProto
