/- A lock in a transient word that the contract names. A method that enters
   it cannot be entered again, by itself or by another method with the same
   lock, until it leaves. The word is zero again when the transaction ends,
   and `leave` clears it for the next call of the same transaction.

   What the lock is for is `Locked` in `Answers`: an environment whose calls
   cannot change the storage of a contract that holds the lock. That holds
   only where every method that writes takes the same lock. `Locked` is an
   assumption of a claim that uses it and not a result of this file. -/
import Tarn.Tx.Schema
import Tarn.Tx.Answers
import Tarn.Tx.FieldProof

namespace Tarn.Tx.Std.ReentrancyGuard
open Surface

abbrev reentered.signature : String := "ReentrancyGuardReentrantCall()"
abbrev reentered.selector : Nat := 0x3ee5aeb5
def reentered : List Nat := callData reentered.selector []

/-- Takes the lock, or reverts with `held` where it is taken. -/
def enter (lock : Nat) (held : List Nat := reentered) : Tx Unit := do
  let taken ← tload lock
  Core.req (taken = 0) held
  tstore lock 1

def leave (lock : Nat) : Tx Unit := tstore lock 0

/-- Runs `body` with the lock taken. A body that ends the call itself, with
    `relay` or `destroy`, never gets to `leave`. The reader takes a body that
    calls another contract if it gives a word or nothing, and not a list of
    words: `return []` goes after `guarded`. -/
def guarded {α : Type} (lock : Nat) (body : Tx α) (held : List Nat := reentered) : Tx α := do
  enter lock held
  let out ← body
  leave lock
  pure out

/-- For a method that only reads: reverts while the lock is taken, when the
    storage may be halfway through a change. -/
def unlocked (lock : Nat) (held : List Nat := reentered) : Tx Unit := do
  let taken ← tload lock
  Core.req (taken = 0) held

/-! ### For a Spec -/

variable {allowed : Allowed} {post : Resolved → Prop} {cd : TxCall} {s t : Own} {lock : Nat} {held : List Nat}

/-- What `enter` does, whole. -/
theorem enter_apply : enter lock held cd s =
    if s.temp lock % W = 0 then if cd.static then .halts else .pure () (s.tstore lock 1) else .reverts held := by
  show Run.bind (Core.req (m := Tx) (decide (s.temp lock % W = 0)) held cd s) (fun _ => tstore lock 1 cd) = _
  rw [check_apply]
  by_cases h : s.temp lock % W = 0
  · rw [decide_eq_true h,ite_eq_left h]; rfl
  · rw [decide_eq_false h,ite_eq_right h]; rfl

theorem wp_enter {k : Unit → Tx (List Nat)} :
    Run.wp allowed ((enter lock held >>= k) cd s) post ↔
      (s.temp lock % W ≠ 0 → post (.reverts held)) ∧
      (s.temp lock % W = 0 → (cd.static = true → post .halts) ∧
        (cd.static = false → Run.wp allowed (k () cd (s.tstore lock 1)) post)) := by
  show Run.wp allowed (Run.bind (enter lock held cd s) fun a => k a cd) post ↔ _
  rw [enter_apply]
  by_cases h : s.temp lock % W = 0
  · rw [ite_eq_left h]
    cases e : cd.static
    · exact ⟨fun w => ⟨fun n => absurd h n,fun _ => ⟨nofun,fun _ => w⟩⟩,fun w => (w.2 h).2 rfl⟩
    · exact ⟨fun w => ⟨fun n => absurd h n,fun _ => ⟨fun _ => w,nofun⟩⟩,fun w => (w.2 h).1 rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun w => ⟨fun _ => w,fun e => absurd e h⟩,fun w => w.1 h⟩

/-- `guarded` is `enter`, the body and `leave`, before whatever follows. -/
theorem wp_guarded {α : Type} {body : Tx α} {k : α → Tx (List Nat)} :
    Run.wp allowed ((guarded lock body held >>= k) cd s) post ↔
      (s.temp lock % W ≠ 0 → post (.reverts held)) ∧
      (s.temp lock % W = 0 → (cd.static = true → post .halts) ∧
        (cd.static = false →
          Run.wp allowed ((body >>= fun out => leave lock >>= fun _ => k out) cd (s.tstore lock 1)) post)) := by
  have e : (guarded lock body held >>= k) = enter lock held >>= fun _ => body >>= fun out => leave lock >>= fun _ => k out := by
    unfold guarded
    simp only [Tx.bind_assoc,Tx.pure_bind]
  rw [e]
  exact wp_enter

/-- Reentry: a method that takes the lock commits nothing and asks nothing
    while it is taken. -/
theorem refused {α : Type} {body : Tx α} {k : α → Tx (List Nat)} (h : s.temp lock % W ≠ 0) :
    (guarded lock body held >>= k) cd s = .reverts held := by
  have e : guarded lock body held cd s = .reverts held := by
    show Run.bind (enter lock held cd s) _ = _
    rw [enter_apply,ite_eq_right h]; rfl
  show Run.bind (guarded lock body held cd s) _ = _
  rw [e]; rfl

/-- The body starts with the lock taken, and everything else as it was. -/
theorem taken (s : Own) (lock : Nat) : (s.tstore lock 1).temp lock % W = 1 ∧ (s.tstore lock 1).slot = s.slot ∧
    (s.tstore lock 1).logs = s.logs := ⟨by simp only [Own.tstore,Own.temp,put,ite_true]; rfl,rfl,rfl⟩

/-- `leave` gives it back. -/
theorem released (s : Own) (lock : Nat) : (s.tstore lock 0).temp lock % W = 0 := by
  simp only [Own.tstore,Own.temp,put,ite_true]; rfl

/-- While the lock is taken, an answer that `Locked` allows leaves both kinds
    of storage and the logs, and so the lock taken. -/
theorem kept {q : Question} {a : q.Answer} (ok : Locked lock q s a) (h : s.temp lock % W = 1) :
    Own.Same s (s.after q a) ∧ (s.after q a).logs = s.logs := by
  unfold Own.after
  split
  · rename_i st added e
    obtain ⟨same,rfl⟩ := ok h _ _ e
    exact ⟨same,List.append_nil _⟩
  · exact ⟨Own.Same.refl,rfl⟩

theorem still_taken {q : Question} {a : q.Answer} (lt : lock < W) (ok : Locked lock q s a) (h : s.temp lock % W = 1) :
    (s.after q a).temp lock % W = 1 := ((kept ok h).1.temp lock lt).trans h

end Tarn.Tx.Std.ReentrancyGuard

tx_inline Tarn.Tx.Std.ReentrancyGuard.reentered
tx_inline Tarn.Tx.Std.ReentrancyGuard.enter
tx_inline Tarn.Tx.Std.ReentrancyGuard.leave
tx_inline Tarn.Tx.Std.ReentrancyGuard.guarded
tx_inline Tarn.Tx.Std.ReentrancyGuard.unlocked
