import Bridge.Boundary

namespace Osaka
open EthLib.Base EthLib.Execution.Evm Tarn
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

def fresh : Machine := ⟨0, [], fun _ => 0⟩

theorem start_rel (msg : Message fork) (s : TransactionState) (u : Substate) (g : Meter) :
    StateRel fresh (startFrame msg s u g) := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  unfold fresh view
  congr 1

theorem Inputs.move {cd : Call} {e f : Evm fork Meter} (h : Inputs cd e)
    (eq : f.message = e.message) : Inputs cd f :=
  ⟨by rw [eq,h.data], by rw [eq,h.size], by rw [eq,h.value], h.hash⟩

inductive Simulation (cd : Call) (e : Evm fork Meter) (i : Instr) (n : Nat) (r : StepResult fork Meter) : Prop where
  | localStep {f} (eq : r = .next f)
      (effect : Ordinary e (execI cd (bytes e.code) i (e.pc+n) (view e)) f)
  | call (tag : i = .staticcall) (width : n = 1) (step : callStep .staticcall e = .ok r)
      (child : ∀ ⦃c msg k⦄, r = .child c msg k → ∃ a, Prepared e c msg k a)
      (direct : ∀ ⦃f⦄, r = .next f →
        (f.running = false ∧ f.error ≠ none) ∨ f.stack.val.head? = some 0)

theorem single_step {cd : Call} {e : Evm fork Meter} {r : StepResult fork Meter} {i : Instr} {n : Nat}
    (h : StateRel (view e) e) (env : Inputs cd e) (acc : i = .extcodecopy → Accounts cd e)
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = some (i,n))
    (metered : EthLib.Execution.Evm.step fork e = .ok r) :
    Simulation cd e i n r := by
  obtain ⟨op,tr,eq⟩ := decode_eq e dec
  rw [eq] at metered
  by_cases hi : i = .staticcall
  · subst i
    cases op <;> cases tr
    simp only [dispatch,instruction,messageInstruction,returnOpStep,callInstruction,callInstructionFor,
      Late.byzantium,ite_true] at metered
    exact .call rfl rfl metered (fun _ _ _ eq => prepare (metered.trans (congrArg _ eq)))
      (fun _ eq => direct_call (metered.trans (congrArg _ eq)))
  obtain ⟨_,hr,hs⟩ := dispatch_sim h env acc tr metered hi
  exact .localStep hr hs

variable {root result : Evm fork Meter} {ch : Chain} {mode : Bool}

theorem simulate_effects (matchingEnv : Matching ch root result mode)
    (paid : mode = true → Paid root result)
    (guarded : mode = false → Discipline root result)
    (fuel : Nat) {cd : Call} {e z : Evm fork Meter} {out : Outcome}
    (chain : cd.chain = ch) (env : Inputs cd e)
    (rel : StateRel (view e) e) (vis : Visit root result e z)
    (loop : RunsFrame e z) (goal : mode = true ∨ z.error = none)
    (model : exec cd (bytes e.code) fuel (view e) = some out) :
    SameOutcome out z ∧ effects z = effects e := by
  induction fuel generalizing cd e z out with
  | zero => cases model
  | succ fuel ih =>
    have live := rel.running
    obtain ⟨acc,targets⟩ := matchingEnv vis live goal
    rw [exec, Tarn.step] at model
    cases dec : decode (Tarn.drop e.pc (bytes e.code)) with
    | none => simp only [view, dec] at model; cases model
    | some pair =>
      obtain ⟨i,n⟩ := pair
      have pc : (view e).pc = e.pc := rfl
      simp only [pc,dec] at model
      cases unroll loop live with
      | error hs eq =>
        rcases goal with exactMode | success
        · exact False.elim ((paid exactMode vis live).1 _ hs)
        · subst z; cases success
      | resumeError hs body back eq =>
        rcases goal with exactMode | success
        · exact False.elim ((paid exactMode vis live).2.1 hs body back)
        · subst z; cases success
      | @next f hs tail =>
        rcases next_effects rel env (fun eq => acc cd chain n (eq ▸ dec)) dec hs with
          ⟨rfl,rfl,hc⟩ | ⟨_,effect,keep⟩
        · have closed : Sealed e := sealed_of dec fun bad => by rw [bad] at model; cases model
          cases mode with
          | true => exact False.elim ((paid rfl vis live).2.2 closed f hc)
          | false => exact False.elim (no_direct_success (guarded rfl) vis live closed hc tail
              (goal.resolve_left (by decide)))
        · generalize hx : execI cd (bytes e.code) i (e.pc+n) (view e) = action at effect model
          cases effect with
          | done hout =>
            cases model
            rw [stopped tail hout.halted]
            exact ⟨hout,congrArg Prod.fst keep⟩
          | next nextRel same msg =>
            have hm := nextRel.machine
            rw [hm, ← same] at model
            rw [← show effects f = effects e from congrArg Prod.fst keep]
            exact ih chain (env.move msg) (hm ▸ nextRel) (.next vis live hs tail) tail goal model
      | @child c msg k child f hs body back tail =>
        cases single_step rel env (fun eq => acc cd chain n (eq ▸ dec)) dec hs with
        | localStep eq _ => cases eq
        | call hi hn hc prep _ =>
          subst i n
          obtain ⟨a,p⟩ := prep rfl
          have closed : Sealed e := sealed_of dec fun bad => by rw [bad] at model; cases model
          have subGoal : mode = true ∨ child.error = none := by
            cases mode with
            | true => exact .inl rfl
            | false => exact .inr (child_success (guarded rfl) vis live closed hc p body back tail
                (goal.resolve_left (by decide)))
          have target := targets closed hc p body subGoal
          rw [← chain] at target
          have cont := from_child_with rel p body target id (fuel := fuel) (out := out) (by
            intro hp y childModel
            simp only [Target, hp] at target
            obtain ⟨sub, subLoop, err, output, kept⟩ := child_loop_effects body (by rw [p.target]; rfl) p.zero target.1
            have subRel : StateRel fresh (initial c msg) := start_rel ..
            change exec _ _ _ fresh = some y at childModel
            rw [target.2, subRel.machine] at childModel
            have same := ih (cd := a.input e cd.chain) chain (input_matches rel env p)
              (subRel.machine ▸ subRel) (.enter vis live closed hs body target.1 subLoop err output)
              subLoop (by rwa [← err]) childModel
            exact ⟨err.trans same.1.error, (congrArg bytes output).trans same.1.output,
              kept same.2⟩) model
          obtain ⟨nextRel,code,message⟩ := resume_sim rel p back
          obtain ⟨cont,safe⟩ := cont
          rw [← (resume_effects hc p back safe).1]
          rw [nextRel.machine, ← code] at cont
          exact ih chain (env.move message) (nextRel.machine ▸ nextRel)
            (.resume vis live hs body back tail) tail goal cont

theorem simulate (matchingEnv : Matching ch root result mode)
    (paid : mode = true → Paid root result)
    (guarded : mode = false → Discipline root result)
    (fuel : Nat) {cd : Call} {e z : Evm fork Meter} {out : Outcome}
    (chain : cd.chain = ch) (env : Inputs cd e)
    (rel : StateRel (view e) e) (vis : Visit root result e z)
    (loop : RunsFrame e z) (goal : mode = true ∨ z.error = none)
    (model : exec cd (bytes e.code) fuel (view e) = some out) :
    SameOutcome out z :=
  (simulate_effects matchingEnv paid guarded fuel chain env rel vis loop goal model).1

end Osaka
