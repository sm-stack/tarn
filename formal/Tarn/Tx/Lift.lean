/- Conservative extension of a successful stock execution. Satellite
   invocations reuse Tarn.exec, including the stock fuel discipline. The one
   stock step Tx refuses is EXTCODECOPY of an account without code, so the
   run must satisfy `Backed`. -/
import Tarn.Tx.Machine

namespace Tarn.Tx

private theorem base_lift (tx : TxCall) (code : List Nat) (m : State) (pc : Nat) (i : Instr)
    (ok : execI tx.toCall code i pc m.toMachine ≠ .fail)
    (rom : i = .extcodecopy → ∀ a, m.stack.head? = some a →
      (tx.toCall.chain.codeAt (a % 2^160)).isEmpty = false) :
    baseStep tx code m pc i =
      liftStep m.own (baseRet tx m i) (execI tx.toCall code i pc m.toMachine) := by
  unfold baseStep
  dsimp only
  split
  · rename_i gas addr off len o l st hi hs
    split
    · split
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
    · rename_i other
      exact absurd (by simp only [execI, hs, ne_eq, other, not_false_eq_true, ite_true]) ok
  · rename_i addr _ _ _ _ hs
    rw [rom rfl addr (by rw [hs]; rfl)]
    rfl
  · rfl

/-- An EXTCODECOPY in this step names an account with code. -/
def BackedStep (cd : Call) (code : List Nat) (m : Machine) : Prop :=
  ∀ n, decode (drop m.pc code) = some (.extcodecopy,n) → ∀ a, m.stack.head? = some a →
    (cd.chain.codeAt (a % 2^160)).isEmpty = false

/-- Every step of a stock run is `BackedStep`, for as much fuel. The code
    of a satellite runs under the stock rule and is not constrained. -/
def Backed (cd : Call) (code : List Nat) : Nat → Machine → Prop
  | 0, _ => True
  | n+1, m => BackedStep cd code m ∧
    match Tarn.step cd code m with
    | .next m' => Backed cd code n m'
    | .invoke input target k => ∀ out, exec input target n ⟨0, [], fun _ => 0⟩ = some out →
        Backed cd code n (k out)
    | _ => True

/-- Code without EXTCODECOPY at any offset needs nothing of the chain. -/
theorem Backed.of_code {cd : Call} {code : List Nat}
    (no : ∀ pc n, decode (drop pc code) ≠ some (.extcodecopy,n)) :
    ∀ n m, Backed cd code n m
  | 0, _ => trivial
  | n+1, m => by
    refine ⟨fun k h => absurd h (no _ k), ?_⟩
    split
    · exact of_code no n _
    · exact fun _ _ => of_code no n _
    · trivial

theorem step_lift (tx : TxCall) (code : List Nat) (m : Machine) (s : Own)
    (d : List Nat) (ok : Tarn.step tx.toCall code m ≠ .fail)
    (rom : BackedStep tx.toCall code m) :
    ∃ ret, step tx code ⟨m,s,d⟩ = liftStep s ret (Tarn.step tx.toCall code m) := by
  unfold Tarn.step at ok ⊢
  cases hd : decode (drop m.pc code) with
  | none => simp [hd] at ok
  | some pair =>
    obtain ⟨i, len⟩ := pair
    simp only [hd] at ok
    refine ⟨baseRet tx ⟨m,s,d⟩ i, ?_⟩
    simp only [step, fetch, decodeAt, hd]
    exact base_lift tx code ⟨m,s,d⟩ (m.pc + len) i ok fun eq => rom len (eq ▸ hd)

theorem lift_exec (tx : TxCall) (code : List Nat) (s : Own) (fuel : Nat)
    (m : Machine) (d : List Nat) (out : Outcome)
    (h : exec tx.toCall code fuel m = some out) (rom : Backed tx.toCall code fuel m) :
    segment tx code fuel ⟨m,s,d⟩ = some (.done (ofOutcome s out)) := by
  induction fuel generalizing m d with
  | zero => contradiction
  | succ n ih =>
    rw [exec] at h
    have ok : Tarn.step tx.toCall code m ≠ .fail := by
      intro hf
      rw [hf] at h
      contradiction
    obtain ⟨here, rom⟩ := rom
    obtain ⟨ret, hs⟩ := step_lift tx code m s d ok here
    rw [segment, hs]
    cases ht : Tarn.step tx.toCall code m <;> rw [ht] at h <;> simp only [ht] at rom
    · exact ih _ _ h rom
    · cases h; rfl
    · rename_i input target k
      cases he : exec input target n ⟨0, [], fun _ => 0⟩ <;>
        simp only [he, liftStep] at h ⊢
      · contradiction
      · exact ih _ _ h (rom _ he)
    · contradiction

theorem lift_runs {cd : Call} {code : List Nat} {out : Outcome} (h : Tarn.Runs cd code out)
    (tx : TxCall) (extendsCall : tx.toCall = cd) (pre : Own)
    (rom : ∀ n, Backed cd code n ⟨0, [], fun _ => 0⟩) :
    Runs tx pre code (ofOutcome pre out) := by
  subst cd
  obtain ⟨fuel, hf⟩ := h
  have run := lift_exec tx code pre fuel _ [] out hf (rom fuel)
  cases out <;> exact ⟨fuel, run⟩

end Tarn.Tx
