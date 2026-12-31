/- An invariant that a contract keeps against itself. A claim under
   `Preserves I` assumes that every call it makes comes back with `I`. If all
   that a callee can do to the storage is to call the contract again, the
   same claim about each call of the contract proves the assumption, however
   deep the calls go. That nothing else writes the storage is what remains
   assumed here. It fails for DELEGATECALL and CALLCODE, which run foreign
   code as the account. `bridges/ethlib` proves it of EthLib's runs. -/
import Tarn.Tx.Invariants
import Tarn.Tx.AnswersProof

namespace Tarn.Tx

variable {entry : TxCall → Own → Run} {I : Own → Prop}

/-- A claim under `Preserves I` about each call is one about all of them. -/
theorem Reenters.keeps (same : ∀ {s t}, Own.Same s t → I s → I t)
    (ends : ∀ cd s, I s → (entry cd s).wp (Preserves I) (Leaves I)) {s t : Own}
    (h : Reenters entry s t) : I s → I t :=
  h.rec (motive_1 := fun s t _ => I s → I t)
    (motive_2 := fun r x _ => ∀ post, r.wp (Preserves I) post → post x)
    (fun eq => same eq)
    (fun {cd s t x} _ left path hi => by
      have done := path _ (ends cd s hi)
      cases x <;> cases left <;> exact done)
    (fun _ _ first rest hi => rest (first hi))
    (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (fun _ _ inner rest post h => rest post (h _ inner))

/-- So the assumption may be dropped from a claim about one call. -/
theorem Run.wp_reentered (same : ∀ {s t}, Own.Same s t → I s → I t)
    (ends : ∀ cd s, I s → (entry cd s).wp (Preserves I) (Leaves I)) {r : Run} {post : Resolved → Prop}
    (h : r.wp (Preserves I) post) : r.wp (Reentered entry) post :=
  Run.wp_mono (fun _ _ _ again => again.keeps same ends) (fun _ h => h) h

end Tarn.Tx
