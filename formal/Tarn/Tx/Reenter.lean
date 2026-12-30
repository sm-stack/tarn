/- An invariant that a contract keeps against itself. A claim under
   `Preserves I` assumes that every call it makes comes back with `I`. If all
   that a callee can do to the storage is to call the contract again, the
   same claim about each call of the contract proves the assumption, however
   deep the calls go. That nothing else writes the storage is what remains
   assumed here. It fails for DELEGATECALL and CALLCODE, which run foreign
   code as the account. `bridges/ethlib` proves it of EthLib's runs. -/
import Tarn.Tx.AnswersProof

namespace Tarn.Tx

/-- The state that a path leaves behind, if it commits. -/
def Resolved.left : Resolved → Option Own
  | .returns _ s | .raw _ s | .destroys _ s => some s
  | .reverts _ | .halts => none

mutual
/-- What any number of calls of the contract, one after the other, can do to
    its state. Between them the balance and the logs are free. -/
inductive Reenters (entry : TxCall → Own → Run) : Own → Own → Prop where
  | still {s t : Own} (same : Own.Same s t) : Reenters entry s t
  | call {cd : TxCall} {s t : Own} {x : Resolved} (path : Takes entry (entry cd s) x)
      (left : x.left = some t) : Reenters entry s t
  | next {s t u : Own} (first : Reenters entry s t) (rest : Reenters entry t u) : Reenters entry s u

/-- A path of one call, where each callee did to the contract only what calls
    of it can do. -/
inductive Takes (entry : TxCall → Own → Run) : Run → Resolved → Prop where
  | returns {out : List Nat} {s : Own} : Takes entry (.pure out s) (.returns out s)
  | raw {data : List Nat} {s : Own} : Takes entry (.raw data s) (.raw data s)
  | reverts {data : List Nat} : Takes entry (.reverts data) (.reverts data)
  | halts : Takes entry .halts .halts
  | destroys {to : Nat} {s : Own} : Takes entry (.destroys to s) (.destroys to s)
  | ask {q : Question} {s : Own} {k : q.Answer → Run} {a : q.Answer} {x : Resolved}
      (inner : Reenters entry s (s.after q a)) (rest : Takes entry (k a) x) : Takes entry (.ask q s k) x
end

/-- A callee changes the contract's storage only by calling the contract. -/
def Reentered (entry : TxCall → Own → Run) : Allowed := fun q s a => Reenters entry s (s.after q a)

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
