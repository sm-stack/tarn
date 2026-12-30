import Tarn.CoreSpec
import Tarn.DynamicReturnDef
import Tarn.Proof.Machine
import Std.WP

namespace Tarn.Surface
open Surface Std.WP
open Tx (TxCall Own)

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

/-- What a compiler theorem says of a runtime: called by anyone, with its
    account in any state, the code does what `out` says of the call. -/
abbrev Computes (code : List Nat) (out : Call → Outcome) : Prop :=
  ∀ (cd : TxCall) (own : Own), EVM.Runs cd own code (EVM.ended own (out cd.toCall))

/-- Lift a source postcondition to any successful execution of the verified runtime. -/
theorem OnSuccess.returns {Q : List Nat → Call → Prop}
    (h : OnSuccess P entry Q) (bytecode : Computes code fun cd => .of (entry cd)) :
    ∀ (cd : TxCall) (own : Own), P cd.toCall → ∀ res t, EVM.Runs cd own code (.pure res t) → Q res cd.toCall := by
  intro cd own hp res t run
  have eq := (bytecode cd own).once run
  dsimp only at eq
  have post : wp (entry cd.toCall) (fun r => Q r cd.toCall) (fun _ => True) := Triple.iff.mp h cd.toCall hp
  cases he : entry cd.toCall with
  | error => rw [he] at eq; contradiction
  | ok r =>
    rw [he] at eq post
    cases eq
    exact post

/-- The verified runtime must return a result satisfying the source postcondition. -/
theorem Succeeds.runs {Q : List Nat → Call → Prop}
    (h : Succeeds P entry Q) (bytecode : Computes code fun cd => .of (entry cd)) :
    ∀ (cd : TxCall) (own : Own), P cd.toCall → ∃ res, EVM.Runs cd own code (.pure res own) ∧ Q res cd.toCall := by
  intro cd own hp
  have run := bytecode cd own
  dsimp only at run
  have post : wp (entry cd.toCall) (fun r => Q r cd.toCall) (fun _ => False) := h.le_wp cd.toCall hp
  cases he : entry cd.toCall with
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
    (bytecode : Computes code fun cd => out cd (.of (entry cd))) :
    ∀ (cd : TxCall) (own : Own), P cd.toCall → ∀ res t, EVM.Runs cd own code (.pure res t) →
      ∃ r, res = enc cd.toCall r ∧ Q r cd.toCall := by
  intro cd own hp res t run
  have eq := (bytecode cd own).once run
  dsimp only at eq
  have post : wp (entry cd.toCall) (fun r => Q r cd.toCall) (fun _ => True) := Triple.iff.mp h cd.toCall hp
  cases he : entry cd.toCall with
  | error e =>
    rw [he] at eq
    exact nomatch eq.trans (congrArg (EVM.ended own) (fails cd.toCall e))
  | ok r =>
    rw [he] at eq post
    cases eq.trans (congrArg (EVM.ended own) (ok cd.toCall r))
    exact ⟨r, rfl, post⟩

private theorem runs_as {Q : List Nat → Call → Prop} {enc : Call → List Nat → List Nat}
    {out : Call → Outcome → Outcome} (ok : ∀ cd r, out cd (.returns r) = .returns (enc cd r))
    (h : Succeeds P entry Q) (bytecode : Computes code fun cd => out cd (.of (entry cd))) :
    ∀ (cd : TxCall) (own : Own), P cd.toCall →
      ∃ r, EVM.Runs cd own code (.pure (enc cd.toCall r) own) ∧ Q r cd.toCall := by
  intro cd own hp
  have run := bytecode cd own
  dsimp only at run
  have post : wp (entry cd.toCall) (fun r => Q r cd.toCall) (fun _ => False) := h.le_wp cd.toCall hp
  cases he : entry cd.toCall with
  | error =>
    rw [he] at post
    exact False.elim post
  | ok r =>
    rw [he] at run post
    exact ⟨r, (congrArg (fun o => EVM.Runs cd own code (EVM.ended own o)) (ok cd.toCall r)).mp run, post⟩

open Kernel

/-- `OnSuccess.returns` for an entry that returns a slice. `Q` speaks of the
    words that describe it, and `encode` gives the words returned. -/
theorem OnSuccess.returns_slice {Q : List Nat → Call → Prop} (h : OnSuccess P entry Q)
    (bytecode : Computes code fun cd => DynamicReturn.result cd (.of (entry cd))) :
    ∀ (cd : TxCall) (own : Own), P cd.toCall → ∀ res t, EVM.Runs cd own code (.pure res t) →
      ∃ r, res = DynamicReturn.encode cd.toCall r ∧ Q r cd.toCall :=
  returned (fun _ _ => rfl) (fun _ _ => rfl) h bytecode

/-- `OnSuccess.returns` for an entry that returns two tails. -/
theorem OnSuccess.returns_pair {Q : List Nat → Call → Prop} (h : OnSuccess P entry Q)
    (bytecode : Computes code fun cd => DynamicReturn.Pair.result cd (.of (entry cd))) :
    ∀ (cd : TxCall) (own : Own), P cd.toCall → ∀ res t, EVM.Runs cd own code (.pure res t) →
      ∃ r, res = DynamicReturn.Pair.encode cd.toCall r ∧ Q r cd.toCall :=
  returned (fun _ _ => rfl) (fun _ _ => rfl) h bytecode

/-- `Succeeds.runs` for an entry that returns a slice. -/
theorem Succeeds.runs_slice {Q : List Nat → Call → Prop} (h : Succeeds P entry Q)
    (bytecode : Computes code fun cd => DynamicReturn.result cd (.of (entry cd))) :
    ∀ (cd : TxCall) (own : Own), P cd.toCall →
      ∃ r, EVM.Runs cd own code (.pure (DynamicReturn.encode cd.toCall r) own) ∧ Q r cd.toCall :=
  runs_as (fun _ _ => rfl) h bytecode

/-- `Succeeds.runs` for an entry that returns two tails. -/
theorem Succeeds.runs_pair {Q : List Nat → Call → Prop} (h : Succeeds P entry Q)
    (bytecode : Computes code fun cd => DynamicReturn.Pair.result cd (.of (entry cd))) :
    ∀ (cd : TxCall) (own : Own), P cd.toCall →
      ∃ r, EVM.Runs cd own code (.pure (DynamicReturn.Pair.encode cd.toCall r) own) ∧ Q r cd.toCall :=
  runs_as (fun _ _ => rfl) h bytecode

/-- Lift a mandatory revert, including the predicate on its exact bytes. -/
theorem RevertsWhen.runs {E : List Nat → Prop}
    (h : RevertsWhen P entry E) (bytecode : Computes code fun cd => .of (entry cd)) :
    ∀ (cd : TxCall) (own : Own), P cd.toCall → ∃ e, EVM.Runs cd own code (.reverts e) ∧ E e := by
  intro cd own hp
  have run := bytecode cd own
  dsimp only at run
  have post : wp (entry cd.toCall) (fun _ => False) E := Triple.iff.mp h cd.toCall hp
  cases he : entry cd.toCall with
  | error e =>
    rw [he] at run post
    exact ⟨e, run, post⟩
  | ok =>
    rw [he] at post
    exact False.elim post

end Tarn.Surface
