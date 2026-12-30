/- What the environment may answer, and postconditions over every path that
   such answers allow. The two assumptions here are what an EthLib run
   grants to a contract that keeps its side (`Bridge/Reentry.lean`). In a
   theorem of this file alone they stay assumptions about the callee. The
   lemmas are in AnswersProof. -/
import Tarn.Tx.Run

namespace Tarn.Tx

def Run.allAsks (P : Question → Own → Prop) : Run → Prop
  | .ask q s k => P q s ∧ ∀ a, allAsks P (k a)
  | _ => True

/-- Which answers the environment may give to a question in a state. It is
    a relation, not a function: GAS asked twice in one state, or one call
    made twice, may be answered differently. It sees no history, so a tie
    between answers is stated in the postcondition. -/
abbrev Allowed := (q : Question) → Own → q.Answer → Prop

/-- How a path of the tree ends. -/
inductive Resolved where
  | returns (out : List Nat) (s : Own)
  | raw (data : List Nat) (s : Own)
  | reverts (data : List Nat)
  | halts
  | destroys (to : Nat) (s : Own)

/-- Every path along allowed answers ends in `post`. A question that has no
    allowed answer makes this true, so show that one exists where it
    matters. -/
def Run.wp (allowed : Allowed) (r : Run) (post : Resolved → Prop) : Prop :=
  match r with
  | .pure a s => post (.returns a s)
  | .raw d s => post (.raw d s)
  | .reverts d => post (.reverts d)
  | .halts => post .halts
  | .destroys to s => post (.destroys to s)
  | .ask q s k => ∀ a, allowed q s a → wp allowed (k a) post

/-- DELEGATECALL and CALLCODE run foreign code as the account itself. No
    rule about other accounts says what they do. -/
def Question.sharesStorage : Question → Bool
  | .callcode .. | .delegate .. => true
  | _ => false

/-- What an answer brings to the account: its store and the logs added. -/
def Question.brings : (q : Question) → q.Answer → Option (Store × List Log)
  | .call .., .ok _ st added | .callcode .., .ok _ st added | .delegate .., .ok _ st added
  | .create .., .ok _ st added => some (st,added)
  | _, _ => none

/-- The state after an answer. -/
def Own.after (s : Own) (q : Question) (a : q.Answer) : Own :=
  match q.brings a with
  | some (st,added) => s.afterCall st added
  | none => s

/-- Both kinds of storage read the same. The balance may differ, since
    anyone can send ether. -/
structure Own.Same (s t : Own) : Prop where
  slot : ∀ k, k < W → t.slot k % W = s.slot k % W
  temp : ∀ k, k < W → t.temp k % W = s.temp k % W

/-- While the transient word `lock` is 1, a call that succeeds has changed
    no storage of the account and logged nothing in its name. -/
def Locked (lock : Nat) : Allowed := fun q s a =>
  s.temp lock % W = 1 → ∀ st added, q.brings a = some (st,added) →
    Own.Same s (s.afterCall st added) ∧ added = []

/-- A call made in a state with `I` comes back to one. -/
def Preserves (I : Own → Prop) : Allowed := fun q s a => I s → I (s.after q a)

/-- A path that commits ends in a state with `P`. -/
def Leaves (P : Own → Prop) : Resolved → Prop
  | .returns _ s | .raw _ s | .destroys _ s => P s
  | .reverts _ | .halts => True

end Tarn.Tx
