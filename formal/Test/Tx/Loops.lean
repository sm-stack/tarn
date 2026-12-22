/- `Run.wp_forIn` over a loop that calls. Whatever each payee answers, a
   contract that holds its lock while it pays ends with the storage it had,
   or reverts. A loop with a break has an exit predicate of its own.
   Compiling such loops is checked in tests/payouts. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Inverse
import Tarn.Tx.Rules

namespace Loops
open Tarn hiding dispatch
open Tarn.Tx

/-- Pays `each` to the accounts from `first` on and returns how many took it. -/
def payAll (n first each : Nat) : Tx (List Nat) := do
  let mut took : U256 := 0
  for i in [0:n] do
    let r ← Tx.call (first + i) each 50000 []
    took := if r.1 then wordOf (took.val + 1) else took
  return [took.val]

/-- An answer that keeps the lock keeps what the account stores. -/
private theorem keeps {q : Question} {s : Own} {a : q.Answer} (lock : s.temp 0 % W = 1)
    (ok : Locked 0 q s a) : Own.Same s (s.after q a) := by
  unfold Own.after
  cases h : q.brings a with
  | none => exact .refl
  | some x => exact (ok lock x.1 x.2 h).1

theorem unchanged (n first each : Nat) (cd : TxCall) (s : Own) (live : cd.static = false)
    (lock : s.temp 0 % W = 1) :
    Run.wp (Locked 0) (payAll n first each cd s) (Leaves (Own.Same s)) := by
  unfold payAll
  refine Run.wp_forIn (fun _ _ => Own.Same s) (fun _ => Own.Same s) .refl ?_ (fun _ _ h => h) fun _ _ h => h
  intro i a t next _ same go _
  have held : t.temp 0 % W = 1 := (same.temp 0 (by decide)).trans lock
  rw [Tx.bind_assoc,Tx.bind_apply]
  simp only [Tx.call,live,Bool.false_and,Bool.false_eq_true,ite_false,Run.bind]
  intro x ok
  have kept := same.trans (keeps held ok)
  cases x with
  | failed d => exact go _ _ kept
  | ok d st added => exact go _ _ kept

/-- The first slot below `n` that holds something, or `n`. -/
def search (n : Nat) : Tx (List Nat) := do
  let mut at_ := n
  for i in [0:n] do
    let v ← sload i
    if v ≠ 0 then
      at_ := i
      break
  return [at_]

/-- A break owes `Q` where it leaves, and not the invariant of the last turn:
    here the slots from the break on are not known to be empty. -/
theorem found (n : Nat) (cd : TxCall) (s : Own) (allowed : Allowed) :
    Run.wp allowed (search n cd s) fun r => ∃ k, r = .returns [k] s ∧
      (∀ j, j < k → s.slot j % W = 0) ∧ (k < n → s.slot k % W ≠ 0) := by
  unfold search
  refine Run.wp_forIn (fun i a t => t = s ∧ a = n ∧ ∀ j, j < i → s.slot j % W = 0)
    (fun a t => t = s ∧ (∀ j, j < a → s.slot j % W = 0) ∧ (a < n → s.slot a % W ≠ 0))
    ⟨rfl,rfl,nofun⟩ ?_ ?_ fun a t h => ⟨a,by rw [h.1],h.2⟩
  · rintro i a t next lt ⟨rfl,rfl,empty⟩ again leave
    simp only [tx_wp]
    refine ⟨fun some => leave _ _ ⟨rfl,empty,fun _ => some⟩,fun zero =>
      again _ _ ⟨rfl,rfl,fun j below => ?_⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp below with h | rfl
    · exact empty j h
    · exact Decidable.not_not.mp zero
  · rintro a t ⟨rfl,rfl,empty⟩
    exact ⟨rfl,empty,fun h => absurd h (Nat.lt_irrefl _)⟩

/-- info: 'Loops.found' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms found

/-- info: 'Tarn.Tx.Run.wp_forIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Run.wp_forIn

/-- info: 'Loops.unchanged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unchanged

end Loops
