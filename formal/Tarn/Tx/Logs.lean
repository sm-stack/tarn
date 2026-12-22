/- Frame logs along all successful paths, including nested replies.
   Rollback has no successful state to which this property applies. -/
import Tarn.Tx.Machine

namespace Tarn.Tx
open EVM (State From segment)

-- Start a new prefix obligation at every interaction.
def Run.KeepsLogs (before : List Log) : Run → Prop
  | .pure _ s | .raw _ s | .destroys _ s => before <+: s.logs
  | .reverts _ | .halts => True
  | .ask _ s k => before <+: s.logs ∧ ∀ a, KeepsLogs s.logs (k a)

private def boundaryKeeps (ls : List Log) : EVM.Boundary → Prop
  | .done r => Run.KeepsLogs ls r
  | .ask _ s k => ls <+: s.logs ∧ ∀ a, s.logs <+: (k a).own.logs

private def actionKeeps (ls : List Log) : EVM.Action → Prop
  | .next m => ls <+: m.own.logs
  | .exit b => boundaryKeeps ls b
  | .invoke _ _ k => ∀ r, ls <+: (k r).own.logs
  | .stuck => True

private theorem step_keeps (cd code) (m : State) (ls : List Log) (h : ls <+: m.own.logs) :
    actionKeeps ls (EVM.step cd code m) := by
  unfold EVM.step
  split
  · unfold EVM.execute
    dsimp only
    split
    all_goals repeat' first
      | exact h
      | trivial
      | exact h.trans (List.prefix_append _ _)
      | exact fun _ => h
      | exact ⟨h,fun _ => List.prefix_refl _⟩
      | exact ⟨h,fun r => by cases r <;> first | exact List.prefix_refl _ | exact List.prefix_append _ _⟩
      | split
  · trivial

private theorem segment_keeps {cd code} (ls : List Log) (n : Nat) (m : State)
    (h : ls <+: m.own.logs) (b : EVM.Boundary) (run : segment cd code n m = some b) :
    boundaryKeeps ls b := by
  induction n generalizing m with
  | zero => contradiction
  | succ n ih =>
    have p := step_keeps cd code m ls h
    rw [segment] at run
    cases hs : EVM.step cd code m <;> rw [hs] at p run
    · exact ih _ p run
    · cases run; exact p
    · dsimp only at run
      split at run
      · exact ih _ (p _) run
      · contradiction
    · contradiction

theorem From.keepsLogs {cd code m r} (run : From cd code m r)
    (ls : List Log) (h : ls <+: m.own.logs) : Run.KeepsLogs ls r := by
  induction r generalizing m ls with
  | ask q s k ih =>
    rw [From] at run
    obtain ⟨n, f, he, hr⟩ := run
    have p := segment_keeps ls n m h _ he
    exact ⟨p.1, fun a => ih a (hr a) _ (p.2 a)⟩
  | _ =>
    rw [From] at run
    obtain ⟨n, he⟩ := run
    exact segment_keeps ls n m h _ he

end Tarn.Tx
