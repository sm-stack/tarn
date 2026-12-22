/- `Run.wp_forIn` over a loop that calls. Whatever each payee answers, a
   contract that holds its lock while it pays ends with the storage it had,
   or reverts. Compiling such a loop is checked in tests/payouts. -/
import Tarn.Tx.Dispatch
import Tarn.Tx.Inverse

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
  refine Run.wp_forIn (fun _ _ t => Own.Same s t) .refl ?_ fun _ _ h => h
  intro i a t next _ same go _
  have held : t.temp 0 % W = 1 := (same.temp 0 (by decide)).trans lock
  rw [Tx.bind_assoc,Tx.bind_apply]
  simp only [Tx.call,live,Bool.false_and,Bool.false_eq_true,ite_false,Run.bind]
  intro x ok
  have kept := same.trans (keeps held ok)
  cases x with
  | failed d => exact go _ _ kept
  | ok d st added => exact go _ _ kept

/-- info: 'Tarn.Tx.Run.wp_forIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Run.wp_forIn

/-- info: 'Loops.unchanged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unchanged

end Loops
