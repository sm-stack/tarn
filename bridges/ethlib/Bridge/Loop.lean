import Bridge.Preservation

namespace Osaka
open EthLib.Base EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)
abbrev Msg := Message .fusaka

def children (bound : Nat) : MessageRunner .fusaka Nat bound :=
  fun caller msg _ =>
    match msg.target with
    | some _ => processMessage .fusaka msg caller.state caller.substate.child
    | none => processCreateMessage .fusaka msg caller.state caller.substate.child

def execute (bound : Nat) (e : Frame) (h : e.gas ≤ bound) : Except EvmError Frame :=
  runFrame (step .fusaka) (step_decreases .fusaka) bound (children bound) e h

def RunsFrame (e f : Frame) := ∃ bound h, execute bound e h = .ok f

def ChildRun (c : Frame) (msg : Msg) (child : Frame) :=
  ∃ bound h, Subtype.val <$> children bound c msg h = .ok child

inductive Tick (e final : Frame) : Prop where
  | error {err} (stepErr : step .fusaka e = .error err)
      (eq : final = exceptionalHalt e err)
  | next {f} (stepOk : step .fusaka e = .ok (.next f))
      (tail : RunsFrame f final)
  | child {c msg resume child f}
      (stepOk : step .fusaka e = .ok (.child c msg resume))
      (body : ChildRun c msg child) (back : resume child = .ok f)
      (tail : RunsFrame f final)
  | resumeError {c msg resume child err}
      (stepOk : step .fusaka e = .ok (.child c msg resume))
      (body : ChildRun c msg child) (back : resume child = .error err)
      (eq : final = exceptionalHalt e err)

theorem stopped {e f : Frame} (h : RunsFrame e f) (stop : e.running = false) : f = e := by
  obtain ⟨n,hn,h⟩ := h
  unfold execute runFrame at h
  rw [runFrameWith.eq_1, dite_eq_right (by simp [stop])] at h
  cases h; rfl

theorem unroll {e final : Frame} (h : RunsFrame e final) (run : e.running = true) :
    Tick e final := by
  obtain ⟨n,hn,h⟩ := h
  unfold execute runFrame at h
  rw [runFrameWith.eq_1, dite_eq_left run] at h
  split at h
  · rename_i err he
    split at h
    · cases h
    · cases h; exact .error he rfl
  · rename_i f he
    exact .next he ⟨n, Nat.le_trans (gasHeld_le_of_measure_lt
      (step_decreases _ run he)) hn, h⟩
  · rename_i c msg resume he
    have dec := step_decreases _ run he
    have lt := Nat.lt_of_lt_of_le dec.1 hn
    cases hc : children n c msg lt with
    | error err => simp only [hc] at h; cases h
    | ok child =>
      simp only [hc, bindOk, Pure.pure, Except.pure] at h
      have body : ChildRun c msg child.val := ⟨n, lt, by rw [hc]; rfl⟩
      split at h
      · rename_i err herr
        split at h
        · cases h
        · cases h; exact .resumeError he body herr rfl
      · rename_i after ha
        exact .child he body ha ⟨n, Nat.le_trans (gasHeld_le_of_measure_lt
          (dec.2 _ _ child.property ha)) hn, h⟩

def initial (c : Frame) (msg : Msg) : Frame :=
  startFrame msg c.state c.substate.child msg.gas

theorem child_loop_effects {c child : Frame} {msg : Msg} (body : ChildRun c msg child)
    (target : msg.target.isSome = true) (value : msg.value = 0)
    (ordinary : precompileAddress .fusaka msg = none) :
    ∃ f, RunsFrame (initial c msg) f ∧ child.error = f.error ∧ child.output = f.output ∧
      (effects f = effects (initial c msg) → effects child = effects (initial c msg)) := by
  obtain ⟨b,hb,body⟩ := body
  unfold children at body
  cases ht : msg.target with
  | none => simp [ht] at target
  | some a =>
    simp only [ht, processMessage] at body
    rw [processMessageWith.eq_1] at body
    simp only [value, ne_eq, not_true_eq_false, and_false, ↓reduceIte, Pure.pure, Except.pure,
      bindOk, ordinary, startState, show ¬ Fork.fusaka < .paris by decide] at body
    generalize hr : runFrameWith (M := Except EvmError) (fork := .fusaka) (Meter := Nat) _ _ _ _ _ _ _ = result at body
    cases result with
    | error => cases body
    | ok f =>
      cases body
      refine ⟨f.val, ⟨msg.gas, Nat.le_refl _, ?_⟩, ?_, ?_, ?_⟩
      · exact congrArg (Functor.map Subtype.val) hr
      · dsimp only [rollbackOnError]; split <;> rfl
      · dsimp only [rollbackOnError]; split <;> rfl
      · dsimp only [rollbackOnError]; split
        · intro eq
          simp only [effects, Prod.mk.injEq] at eq
          exact Prod.ext eq.1 (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl eq.2.2.2.2.2))))
        · exact id

theorem child_loop {c child : Frame} {msg : Msg} (body : ChildRun c msg child)
    (target : msg.target.isSome = true) (value : msg.value = 0)
    (ordinary : precompileAddress .fusaka msg = none) :
    ∃ f, RunsFrame (initial c msg) f ∧ child.error = f.error ∧ child.output = f.output := by
  obtain ⟨f,run,err,out,_⟩ := child_loop_effects body target value ordinary
  exact ⟨f,run,err,out⟩

end Osaka
