import Adder.CoreSpec
import Adder.Proof.Sound
import Std.WP

namespace Adder.Spec
open Surface Std.WP

variable {α : Type}

/-- Every successful call satisfying P establishes Q. Reverts are permitted. -/
abbrev OnSuccess (P : Call → Prop) (x : View α) (Q : α → Call → Prop) : Prop :=
  Triple x P Q (fun _ => True)

/-- Calls satisfying P must revert, optionally with a specified payload. -/
abbrev RevertsWhen (P : Call → Prop) (x : View α) (E : List Nat → Prop := fun _ => True) : Prop :=
  Triple x P (fun _ _ => False) E

/-- Successful calls agree with a pure reference function. -/
abbrev Refines (P : Call → Prop) (x : View α) (spec : Call → α) : Prop :=
  OnSuccess P x (fun r cd => r = spec cd)

variable {P : Call → Prop} {entry : View (List Nat)} {code : List Nat}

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

end Adder.Spec
