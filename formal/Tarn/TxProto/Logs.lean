/- Frame logs along all successful paths, including nested replies.
   Rollback has no successful state to which this property applies. -/
import Tarn.TxProto.Machine

namespace Tarn.TxProto

-- Start a new prefix obligation at every interaction.
def Run.KeepsLogs (before : List Log) : Run → Prop
  | .pure _ s | .raw _ s => before <+: s.logs
  | .reverts _ | .halts => True
  | .calls _ s k => before <+: s.logs ∧ ∀ r, KeepsLogs s.logs (k r)
  | .asks _ s k => before <+: s.logs ∧ ∀ b d, KeepsLogs s.logs (k b d)

private def Boundary.keeps (ls : List Log) : Boundary → Prop
  | .done r => Run.KeepsLogs ls r
  | .calls _ s k => ls <+: s.logs ∧ ∀ r, s.logs <+: (k r).own.logs
  | .asks _ s k => ls <+: s.logs ∧ ∀ b d, s.logs <+: (k b d).own.logs

private def Action.keeps (ls : List Log) : Action → Prop
  | .next m => ls <+: m.own.logs
  | .exit b => b.keeps ls
  | .invoke _ _ k => ∀ r, ls <+: (k r).own.logs
  | .stuck => True

private theorem lift_keeps (s : Own) (d : List Nat) (step : Step) (ls : List Log)
    (h : ls <+: s.logs) : (liftStep s d step).keeps ls := by
  cases step with
  | done r => cases r <;> first | exact h | trivial
  | next => exact h
  | invoke => exact fun _ => h
  | fail => trivial

private theorem base_keeps (cd code) (m : State) (pc i ls) (h : ls <+: m.own.logs) :
    (baseStep cd code m pc i).keeps ls := by
  unfold baseStep
  dsimp only
  split
  · split
    · split
      · trivial
      · exact ⟨h, fun _ _ => List.prefix_refl _⟩
    · exact lift_keeps _ _ _ _ h
  · exact lift_keeps _ _ _ _ h

private theorem step_keeps (cd code) (m : State) (ls : List Log) (h : ls <+: m.own.logs) :
    (step cd code m).keeps ls := by
  unfold step
  split
  · unfold execute
    dsimp only
    split
    all_goals try exact h
    all_goals try exact base_keeps _ _ _ _ _ _ h
    all_goals try unfold protect
    all_goals repeat' first | exact h | trivial | split
    · exact h.trans (List.prefix_append _ _)
    · refine ⟨h, ?_⟩
      intro r
      cases r
      · exact List.prefix_refl _
      · exact List.prefix_append _ _
  · trivial

private theorem segment_keeps {cd code} (ls : List Log) (n : Nat) (m : State)
    (h : ls <+: m.own.logs) (b : Boundary) (run : segment cd code n m = some b) :
    b.keeps ls := by
  induction n generalizing m with
  | zero => contradiction
  | succ n ih =>
    have p := step_keeps cd code m ls h
    rw [segment] at run
    cases hs : step cd code m <;> rw [hs] at p run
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
  | calls q s k ih =>
    rw [From] at run
    obtain ⟨n, f, he, hr⟩ := run
    have p := segment_keeps ls n m h _ he
    exact ⟨p.1, fun a => ih a (hr a) _ (p.2 a)⟩
  | asks q s k ih =>
    rw [From] at run
    obtain ⟨n, f, he, hr⟩ := run
    have p := segment_keeps ls n m h _ he
    exact ⟨p.1, fun b d => ih b d (hr b d) _ (p.2 b d)⟩
  | _ =>
    rw [From] at run
    obtain ⟨n, he⟩ := run
    exact segment_keeps ls n m h _ he

end Tarn.TxProto
