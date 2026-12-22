import Tarn.CoreSpec
import Tarn.DynamicReturnDef
import Tarn.Proof.Sound
import Std.WP

namespace Tarn.Spec
open Surface Std.WP

variable {α : Type}

/-- Every successful call satisfying P establishes Q. Reverts are permitted. -/
abbrev OnSuccess (P : Call → Prop) (x : Pure α) (Q : α → Call → Prop) : Prop :=
  Triple x P Q (fun _ => True)

/-- Every call satisfying P must return a result satisfying Q. -/
abbrev Succeeds (P : Call → Prop) (x : Pure α) (Q : α → Call → Prop) : Prop :=
  Triple x P Q (fun _ => False)

theorem Succeeds.onSuccess {P : Call → Prop} {x : Pure α} {Q : α → Call → Prop}
    (h : Succeeds P x Q) : OnSuccess P x Q :=
  ⟨WP.wp_monotone_epost_le x Q _ _ (fun _ _ => trivial) h.le_wp⟩

/-- Calls satisfying P must revert, optionally with a specified payload. -/
abbrev RevertsWhen (P : Call → Prop) (x : Pure α) (E : List Nat → Prop := fun _ => True) : Prop :=
  Triple x P (fun _ _ => False) E

/-- Successful calls agree with a pure reference function. -/
abbrev Refines (P : Call → Prop) (x : Pure α) (spec : Call → α) : Prop :=
  OnSuccess P x (fun r cd => r = spec cd)

/-- Every call satisfying P must return the reference result. -/
abbrev RefinesTotal (P : Call → Prop) (x : Pure α) (spec : Call → α) : Prop :=
  Succeeds P x (fun r cd => r = spec cd)

variable {P : Call → Prop} {entry : Pure (List Nat)} {code : List Nat}

/-- Lift a source postcondition to any successful execution of the verified runtime. -/
theorem OnSuccess.returns {Q : List Nat → Call → Prop}
    (h : OnSuccess P entry Q)
    (bytecode : ∀ cd, Runs cd code (Outcome.of (entry cd))) :
    ∀ cd, P cd → ∀ res, Returns cd code res → Q res cd := by
  intro cd hp res run
  have eq := (bytecode cd).unique run
  have post : wp (entry cd) (fun r => Q r cd) (fun _ => True) := Triple.iff.mp h cd hp
  cases he : entry cd with
  | error => rw [he] at eq; contradiction
  | ok r =>
    rw [he] at eq post
    cases eq
    exact post

/-- The verified runtime must return a result satisfying the source postcondition. -/
theorem Succeeds.runs {Q : List Nat → Call → Prop}
    (h : Succeeds P entry Q)
    (bytecode : ∀ cd, Runs cd code (Outcome.of (entry cd))) :
    ∀ cd, P cd → ∃ res, Returns cd code res ∧ Q res cd := by
  intro cd hp
  have run := bytecode cd
  have post : wp (entry cd) (fun r => Q r cd) (fun _ => False) := h.le_wp cd hp
  cases he : entry cd with
  | error =>
    rw [he] at post
    exact False.elim post
  | ok r =>
    rw [he] at run post
    exact ⟨r, run, post⟩

/-- What a successful call returned, where the entry's words describe it: the
    outcome is the source's with its words rewritten by `enc`. -/
private theorem returned {Q : List Nat → Call → Prop} {enc : Call → List Nat → List Nat}
    {out : Call → Outcome → Outcome} (ok : ∀ cd r, out cd (.returns r) = .returns (enc cd r))
    (fails : ∀ cd e, out cd (.reverts e) = .reverts e) (h : OnSuccess P entry Q)
    (bytecode : ∀ cd, Runs cd code (out cd (Outcome.of (entry cd)))) :
    ∀ cd, P cd → ∀ res, Returns cd code res → ∃ r, res = enc cd r ∧ Q r cd := by
  intro cd hp res run
  have eq := (bytecode cd).unique run
  have post : wp (entry cd) (fun r => Q r cd) (fun _ => True) := Triple.iff.mp h cd hp
  cases he : entry cd with
  | error e =>
    rw [he] at eq
    exact nomatch (fails cd e).symm.trans eq
  | ok r =>
    rw [he] at eq post
    exact ⟨r, Outcome.returns.inj ((ok cd r).symm.trans eq) |>.symm, post⟩

private theorem runs_as {Q : List Nat → Call → Prop} {enc : Call → List Nat → List Nat}
    {out : Call → Outcome → Outcome} (ok : ∀ cd r, out cd (.returns r) = .returns (enc cd r))
    (h : Succeeds P entry Q)
    (bytecode : ∀ cd, Runs cd code (out cd (Outcome.of (entry cd)))) :
    ∀ cd, P cd → ∃ r, Returns cd code (enc cd r) ∧ Q r cd := by
  intro cd hp
  have run := bytecode cd
  have post : wp (entry cd) (fun r => Q r cd) (fun _ => False) := h.le_wp cd hp
  cases he : entry cd with
  | error =>
    rw [he] at post
    exact False.elim post
  | ok r =>
    rw [he] at run post
    exact ⟨r, (congrArg (Runs cd code) (ok cd r)).mp run, post⟩

open Kernel

/-- `OnSuccess.returns` for an entry that returns a slice. `Q` speaks of the
    words that describe it, and `encode` gives the words returned. -/
theorem OnSuccess.returns_slice {Q : List Nat → Call → Prop} (h : OnSuccess P entry Q)
    (bytecode : ∀ cd, Runs cd code (DynamicReturn.result cd (Outcome.of (entry cd)))) :
    ∀ cd, P cd → ∀ res, Returns cd code res → ∃ r, res = DynamicReturn.encode cd r ∧ Q r cd :=
  returned (fun _ _ => rfl) (fun _ _ => rfl) h bytecode

/-- `OnSuccess.returns` for an entry that returns two tails. -/
theorem OnSuccess.returns_pair {Q : List Nat → Call → Prop} (h : OnSuccess P entry Q)
    (bytecode : ∀ cd, Runs cd code (DynamicReturn.Pair.result cd (Outcome.of (entry cd)))) :
    ∀ cd, P cd → ∀ res, Returns cd code res → ∃ r, res = DynamicReturn.Pair.encode cd r ∧ Q r cd :=
  returned (fun _ _ => rfl) (fun _ _ => rfl) h bytecode

/-- `Succeeds.runs` for an entry that returns a slice. -/
theorem Succeeds.runs_slice {Q : List Nat → Call → Prop} (h : Succeeds P entry Q)
    (bytecode : ∀ cd, Runs cd code (DynamicReturn.result cd (Outcome.of (entry cd)))) :
    ∀ cd, P cd → ∃ r, Returns cd code (DynamicReturn.encode cd r) ∧ Q r cd :=
  runs_as (fun _ _ => rfl) h bytecode

/-- `Succeeds.runs` for an entry that returns two tails. -/
theorem Succeeds.runs_pair {Q : List Nat → Call → Prop} (h : Succeeds P entry Q)
    (bytecode : ∀ cd, Runs cd code (DynamicReturn.Pair.result cd (Outcome.of (entry cd)))) :
    ∀ cd, P cd → ∃ r, Returns cd code (DynamicReturn.Pair.encode cd r) ∧ Q r cd :=
  runs_as (fun _ _ => rfl) h bytecode

/-- Lift a mandatory revert, including the predicate on its exact bytes. -/
theorem RevertsWhen.runs {E : List Nat → Prop}
    (h : RevertsWhen P entry E)
    (bytecode : ∀ cd, Runs cd code (Outcome.of (entry cd))) :
    ∀ cd, P cd → ∃ e, Runs cd code (.reverts e) ∧ E e := by
  intro cd hp
  have run := bytecode cd
  have post : wp (entry cd) (fun _ => False) E := Triple.iff.mp h cd hp
  cases he : entry cd with
  | error e =>
    rw [he] at run post
    exact ⟨e, run, post⟩
  | ok =>
    rw [he] at post
    exact False.elim post

end Tarn.Spec
