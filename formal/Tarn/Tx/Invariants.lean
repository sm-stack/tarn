/- Definitions used in stateful statements. Proofs and automation live
   separately in Reenter and Spec. -/
import Tarn.Tx.Answers

namespace Tarn.Tx

/-- `I` is an invariant of the calls that `ok` picks. -/
structure Upholds (ok : TxCall → Prop) (I : Own → Prop) (entry : TxCall → Own → Run) : Prop where
  /-- It reads the storage alone, and as words. -/
  same : ∀ {s t}, Own.Same s t → I s → I t
  /-- No DELEGATECALL and no CALLCODE. -/
  plain : ∀ cd s, ok cd → (entry cd s).allAsks fun q _ => q.sharesStorage = false
  /-- A call that starts with it ends with it, if each call that it makes with
      it comes back with it. -/
  ends : ∀ cd s, ok cd → I s → (entry cd s).wp (Preserves I) (Leaves I)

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

/-- Only calls back to the contract may change its storage. -/
def Reentered (entry : TxCall → Own → Run) : Allowed := fun q s a => Reenters entry s (s.after q a)

/-- `total` is the sum over `hs` of what `part` says that each holds. -/
def BackedOn (total : Own → Nat) (part : Own → Nat → Nat) (hs : List Nat) (s : Own) : Prop :=
  total s = (hs.map (part s)).sum

/-- A contiguous range of storage words, with offsets modulo the word size. -/
structure Span where
  base : Nat
  width : Nat

/-- The ranges have no word in common. -/
def Span.Apart (a b : Span) : Prop :=
  ∀ i, i < a.width → ∀ j, j < b.width → wadd a.base i ≠ wadd b.base j

/-- A finite premise on the slots a claim names. -/
def SlotsApart (spans : List Span) : Prop := spans.Pairwise Span.Apart

/-- Only the listed storage words may differ after a call. -/
def ChangesOnly (spans : List Span) (s t : Own) : Prop :=
  ∀ q, q < W → (∀ a ∈ spans, ∀ i, i < a.width → q ≠ wadd a.base i) →
    t.slot q % W = s.slot q % W

/-- A call made with the lock set leaves the frame intact. -/
def HoldsLock (lock : Nat) (entry : TxCall → Own → Run) : Prop :=
  ∀ (cd : TxCall) (s : Own), s.temp lock % W = 1 → (entry cd s).wp (Locked lock) (Leaves (· = s))

end Tarn.Tx
