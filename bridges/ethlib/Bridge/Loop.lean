import Bridge.Preservation

namespace Osaka
open EthLib.Base EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

def children (bound : Nat) : MessageRunner fork Meter bound :=
  fun caller msg _ =>
    match msg.target with
    | some _ => processMessage fork msg caller.state caller.substate.child
    | none => processCreateMessage fork msg caller.state caller.substate.child

def execute (bound : Nat) (e : Evm fork Meter)
    (h : GasMeter.gasHeld e.gas ≤ bound) : Except EvmError (Evm fork Meter) :=
  runFrame (step fork) (step_decreases fork) bound (children bound) e h

def RunsFrame (e f : Evm fork Meter) := ∃ bound h, execute bound e h = .ok f

def ChildRun (c : Evm fork Meter) (msg : Message fork) (child : Evm fork Meter) :=
  ∃ bound h, Subtype.val <$> children bound c msg h = .ok child

inductive Tick (e final : Evm fork Meter) : Prop where
  | error {err} (stepErr : step fork e = .error err)
      (eq : final = exceptionalHalt e err)
  | next {f} (stepOk : step fork e = .ok (.next f))
      (tail : RunsFrame f final)
  | child {c msg resume child f}
      (stepOk : step fork e = .ok (.child c msg resume))
      (body : ChildRun c msg child) (back : resume child = .ok f)
      (tail : RunsFrame f final)
  | resumeError {c msg resume child err}
      (stepOk : step fork e = .ok (.child c msg resume))
      (body : ChildRun c msg child) (back : resume child = .error err)
      (eq : final = exceptionalHalt e err)

theorem stopped {e f : Evm fork Meter} (h : RunsFrame e f) (stop : e.running = false) : f = e := by
  obtain ⟨n,hn,h⟩ := h
  unfold execute runFrame at h
  rw [runFrameWith.eq_1, dite_eq_right (by simp [stop])] at h
  cases h; rfl

theorem unroll {e final : Evm fork Meter} (h : RunsFrame e final) (run : e.running = true) :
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

def initial (c : Evm fork Meter) (msg : Message fork) : Evm fork Meter :=
  startFrame msg c.state c.substate.child (GasMeter.start msg.gas msg.reservoir)

theorem child_loop_effects {c child : Evm fork Meter} {msg : Message fork} (body : ChildRun c msg child)
    (target : msg.target.isSome = true) (value : msg.value = 0)
    (ordinary : precompileAddress fork msg = none) :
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
      bindOk, ordinary, startState, Late.merged] at body
    generalize hr : runFrameWith (M := Except EvmError) (fork := fork) (Meter := Meter) _ _ _ _ _ _ _ = result at body
    cases result with
    | error => cases body
    | ok f =>
      cases body
      refine ⟨f.val, ⟨msg.gas, Nat.le_of_eq (LawfulGasMeter.gasHeld_start ..), ?_⟩, ?_, ?_, ?_⟩
      · exact congrArg (Functor.map Subtype.val) hr
      · dsimp only [rollbackOnError]; split <;> rfl
      · dsimp only [rollbackOnError]; split <;> rfl
      · dsimp only [rollbackOnError]; split
        · intro eq
          simp only [effects, Prod.mk.injEq] at eq
          exact Prod.ext eq.1 (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl eq.2.2.2.2.2))))
        · exact id

theorem child_loop {c child : Evm fork Meter} {msg : Message fork} (body : ChildRun c msg child)
    (target : msg.target.isSome = true) (value : msg.value = 0)
    (ordinary : precompileAddress fork msg = none) :
    ∃ f, RunsFrame (initial c msg) f ∧ child.error = f.error ∧ child.output = f.output := by
  obtain ⟨f,run,err,out,_⟩ := child_loop_effects body target value ordinary
  exact ⟨f,run,err,out⟩

end Osaka
