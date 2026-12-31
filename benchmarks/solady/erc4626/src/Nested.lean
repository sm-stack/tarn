-- SPDX-License-Identifier: MIT
/- A contract that others call back in the middle of a method, for a Spec.
   `Touched` says of those others only that they change the contract by calling
   it, however deep they nest their calls, and `ok` says which calls these are.
   `always` then takes an invariant from one call to all of them. Statements of
   the Spec use the definitions here. erc4626 has a copy of this file. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Reenter
import Tarn.Tx.Rules

namespace Nested
open Tarn Tarn.Tx

mutual
/-- What others can do to the storage of the contract with this entry: calls of
    it, one after the other. Ether may come and go, and so `still` says that
    the storage alone is as it was. -/
inductive Touches (entry : TxCall → Own → Run) (ok : TxCall → Prop) : Own → Own → Prop where
  | still {s t : Own} (same : Own.Same s t) : Touches entry ok s t
  | call {cd : TxCall} {s t : Own} {x : Resolved} (fine : ok cd) (path : Takes entry ok (entry cd s) x)
      (left : x.left = some t) : Touches entry ok s t
  | next {s t u : Own} (first : Touches entry ok s t) (rest : Touches entry ok t u) : Touches entry ok s u

/-- A path of one call, where whoever is asked does only that before the answer. -/
inductive Takes (entry : TxCall → Own → Run) (ok : TxCall → Prop) : Run → Resolved → Prop where
  | returns {out : List Nat} {s : Own} : Takes entry ok (.pure out s) (.returns out s)
  | raw {data : List Nat} {s : Own} : Takes entry ok (.raw data s) (.raw data s)
  | reverts {data : List Nat} : Takes entry ok (.reverts data) (.reverts data)
  | halts : Takes entry ok .halts .halts
  | destroys {to : Nat} {s : Own} : Takes entry ok (.destroys to s) (.destroys to s)
  | ask {q : Question} {s : Own} {k : q.Answer → Run} {a : q.Answer} {x : Resolved}
      (inner : Touches entry ok s (s.after q a)) (rest : Takes entry ok (k a) x) : Takes entry ok (.ask q s k) x
end

/-- The answers of an environment that touches the contract in no other way. -/
def Touched (entry : TxCall → Own → Run) (ok : TxCall → Prop) : Allowed := fun q s a => Touches entry ok s (s.after q a)

section
variable {entry : TxCall → Own → Run} {ok : TxCall → Prop} {I : Own → Prop}
  (same : ∀ {s t}, Own.Same s t → I s → I t)
  (one : ∀ cd s, ok cd → I s → (entry cd s).wp (Preserves I) (Leaves I))
include same one

/-- However deep the calls go. -/
theorem keeps {s t : Own} (h : Touches entry ok s t) : I s → I t :=
  h.rec (motive_1 := fun s t _ => I s → I t) (motive_2 := fun r x _ => ∀ post, r.wp (Preserves I) post → post x)
    (fun e => same e)
    (fun {cd s t x} fine _ left path start => by
      have done := path _ (one cd s fine start)
      cases x <;> cases left <;> exact done)
    (fun _ _ first rest start => rest (first start))
    (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (fun _ _ inner rest post h => rest post (h _ inner))

/-- What one call keeps, if those it calls keep it, all calls keep. -/
theorem always {cd : TxCall} {s : Own} (fine : ok cd) (start : I s) :
    (entry cd s).wp (Touched entry ok) (Leaves I) :=
  Run.wp_mono (fun _ _ _ again => keeps same one again) (fun _ h => h) (one cd s fine start)
end


/-! A view of this contract or of others leaves the state, whatever they answer. -/

section
variable {α : Type} {allowed : Allowed} {cd : TxCall} {s : Own} {P : Own → Prop}

theorem query_leaves {x : Query (List Nat)} (h : P s) : Run.wp allowed (x.toTx cd s) (Leaves P) := by
  have (r : Asking (List Nat)) : Run.wp allowed (r.run s) (Leaves P) := by
    induction r with
    | ok => exact h
    | error | halts => trivial
    | ask q reads next ih => exact fun a _ => ih a
  exact this (x cd s)

theorem view_leaves {x : View (List Nat)} (h : P s) : Run.wp allowed (x.toTx cd s) (Leaves P) := by
  unfold View.toTx
  split
  · exact h
  · trivial

theorem view_wp {post : Resolved → Prop} {x : View α} {k : α → Tx (List Nat)} (no : ∀ e, post (.reverts e))
    (h : ∀ a, Run.wp allowed (k a cd s) post) : Run.wp allowed ((x.toTx >>= k) cd s) post := by
  rw [Tx.bind_apply]
  unfold View.toTx
  split
  · exact h _
  · exact no _
end

end Nested
