import Bridge.Refinement

namespace Osaka
open EthLib.Base EthLib.Execution.Evm Tarn

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

-- These are the syntactic restrictions imposed by Tarn.decode and
-- Tarn.execI on the successful paths. No Tarn execution is assumed.
def Covered (ch : Chain) (root result : Evm fork Meter) : Prop :=
  ∀ ⦃e z⦄, Visit root result e z → e.running = true → z.error = none →
    (∃ i n, decode (Tarn.drop e.pc (bytes e.code)) = some (i,n)) ∧
    (AtCall e → ∀ a : Args, e.stack.val = a.stack →
      a.gas.toNat = W - 1 ∧ a.addr.toNat < 2^160 ∧
      (Precompile.ofAddr a.addr.toNat = none → (ch.codeAt a.addr.toNat).isEmpty = false))

-- The fuel argument is a height bound for the Tarn evaluation tree.
-- As in Tarn/Proof/Sound.lean, raise two independent witnesses to their sum.
theorem exec_more (cd : Call) (code : List Nat) : ∀ (fuel k : Nat) (m : Machine) (out : Outcome),
    exec cd code fuel m = some out → exec cd code (fuel + k) m = some out
  | 0, _, _, _, h => by simp [exec] at h
  | fuel + 1, k, m, out, h => by
      rw [show fuel + 1 + k = fuel + k + 1 by omega]
      simp only [exec] at h ⊢
      cases hs : Tarn.step cd code m with
      | next m' => rw [hs] at h; simpa [hs] using exec_more cd code fuel k m' out h
      | invoke input target resume =>
        rw [hs] at h
        cases hr : exec input target fuel ⟨0, [], fun _ => 0⟩ with
        | none => simp [hr] at h
        | some result =>
          simp only [hr] at h
          simp only [exec_more input target fuel k _ _ hr]
          exact exec_more cd code fuel k _ _ h
      | done o => rw [hs] at h; simpa [hs] using h
      | fail => rw [hs] at h; simp at h

theorem ChildRun.gas {c child : Evm fork Meter} {msg : Message fork} (h : ChildRun c msg child) :
    GasMeter.gasHeld child.gas ≤ msg.gas := by
  obtain ⟨b,hb,h⟩ := h
  cases he : children b c msg hb with
  | error => rw [he] at h; cases h
  | ok v => rw [he] at h; cases h; exact v.property

theorem call_reaches {cd : Call} {e c child : Evm fork Meter} {msg : Message fork} {k : Resume fork Meter} {a : Args}
    (h : StateRel (view e) e) (dec : AtCall e) (p : Prepared e c msg k a)
    (body : ChildRun c msg child) (target : Target cd.chain a c msg)
    (good : child.error = none)
    (gas : a.gas.toNat = W - 1) (low : a.addr.toNat < 2^160)
    (nonempty : Precompile.ofAddr a.addr.toNat = none →
      (cd.chain.codeAt a.addr.toNat).isEmpty = false)
    (satellite : Precompile.ofAddr a.addr.toNat = none →
      ∃ y, Runs (a.input e cd.chain) (cd.chain.codeAt a.addr.toNat) y ∧
        child.error = failure y ∧ bytes child.output = payload y)
    {out : Outcome} (cont : Reaches cd (bytes e.code) (a.after e child) out) :
    Reaches cd (bytes e.code) (view e) out := by
  obtain ⟨fuel,tail⟩ := cont
  have pc : (view e).pc = e.pc := rfl
  unfold AtCall at dec
  cases hp : Precompile.ofAddr a.addr.toNat with
  | some pre =>
    simp only [Target,hp] at target
    obtain ⟨addr,enabled,t,run,oracle⟩ := target
    obtain ⟨err,output,_⟩ := precompile_result body (by rw [p.target]; rfl)
      p.zero addr enabled run
    rw [← err, ← output, input_eq h p, good] at oracle
    have cap (l : List Nat) (o n : Nat) (m : Nat → Nat) :
        copyBytes l o (min n l.length) m = copyBytes l o n m := by
      unfold copyBytes; rw [Nat.min_assoc, Nat.min_self]
    refine ⟨fuel+1,?_⟩
    rw [exec, Tarn.step, pc, dec]
    simp only [execI, view, p.stack, Args.stack, List.map_cons, gas, ne_eq, not_true_eq_false,
      ↓reduceIte, ite_eq_right (Nat.not_le.mpr low), hp, oracle, Option.isNone_none, cap]
    simp only [Args.after, status, good] at tail
    exact tail
  | none =>
    obtain ⟨y,⟨sub,hsub⟩,err,output⟩ := satellite hp
    have hs := exec_more _ _ sub fuel _ _ hsub
    have ht := exec_more _ _ fuel sub _ _ tail
    rw [Nat.add_comm fuel] at ht
    unfold Args.after status at ht
    rw [err,output] at ht
    refine ⟨sub+fuel+1,?_⟩
    rw [exec, Tarn.step, pc, dec]
    unfold Args.input at hs
    simp only [execI, view, p.stack, Args.stack, List.map_cons, gas, ne_eq, not_true_eq_false,
      ↓reduceIte, ite_eq_right (Nat.not_le.mpr low), hp, nonempty hp, Bool.false_eq_true, hs]
    cases y <;> exact ht

theorem reflect_run {ch : Chain} {root result : Evm fork Meter}
    (matchingEnv : Matching ch root result false)
    (guarded : Discipline root result) (covered : Covered ch root result)
    {e z : Evm fork Meter} {cd : Call} (chain : cd.chain = ch) (env : Inputs cd e)
    (rel : StateRel (view e) e) (vis : Visit root result e z)
    (loop : RunsFrame e z) (success : z.error = none) :
    ∃ out, Reaches cd (bytes e.code) (view e) out ∧ SameOutcome out z := by
  have live := rel.running
  obtain ⟨acc,targets⟩ := matchingEnv vis live (.inr success)
  obtain ⟨⟨i,n,dec⟩,calls⟩ := covered vis live success
  cases unroll loop live with
  | error _ eq | resumeError _ _ _ eq => subst z; cases success
  | @next f hs tail =>
    have lower : measure f < measure e := step_decreases _ live hs
    cases single_step rel env (fun eq => acc cd chain n (eq ▸ dec)) dec hs with
    | call hi hn hc _ _ =>
      subst i n
      obtain ⟨a,stack⟩ := called_stack hc
      have closed : Sealed e := ⟨dec,by rw [stack]; exact congrArg some (calls dec a stack).1⟩
      exact False.elim (no_direct_success guarded vis live closed hc tail success)
    | localStep eq effect =>
      cases eq
      have pc : (view e).pc = e.pc := rfl
      generalize hx : execI cd (bytes e.code) i (e.pc+n) (view e) = action at effect
      cases effect with
      | @done out _ hout =>
        rw [stopped tail hout.halted]
        refine ⟨out, ⟨1,?_⟩, hout⟩
        rw [exec, Tarn.step, pc, dec]
        simp only [hx]
      | next nextRel same msg =>
        have hm := nextRel.machine
        obtain ⟨out,⟨fuel,hr⟩,ho⟩ := reflect_run matchingEnv guarded covered chain
          (env.move msg) (hm ▸ nextRel) (.next vis live hs tail) tail success
        refine ⟨out,⟨fuel+1,?_⟩,ho⟩
        rw [exec, Tarn.step, pc, dec]
        simp only [hx,hm]
        rwa [same] at hr
  | @child c msg k child f hs body back tail =>
    have lower := step_decreases _ live hs
    have sublt : measure (initial c msg) < measure e := by
      have lt : msg.gas < GasMeter.gasHeld e.gas := lower.1
      change 2 * GasMeter.gasHeld (GasMeter.start (Meter := Meter) msg.gas msg.reservoir) + 1 <
        2 * GasMeter.gasHeld e.gas + e.running.toNat
      rw [LawfulGasMeter.gasHeld_start]
      omega
    have lt : measure f < measure e := lower.2 child f body.gas back
    cases single_step rel env (fun eq => acc cd chain n (eq ▸ dec)) dec hs with
    | localStep eq _ => cases eq
    | call hi hn hc prep _ =>
      subst i n
      obtain ⟨a,p⟩ := prep rfl
      have closed : Sealed e := ⟨dec,by rw [p.stack]; exact congrArg some (calls dec a p.stack).1⟩
      have good := child_success guarded vis live closed hc p body back tail success
      have target := targets closed hc p body (.inr good)
      obtain ⟨gas,low,nonempty⟩ := calls dec a p.stack
      rw [← chain] at nonempty target
      obtain ⟨nextRel,code,message⟩ := resume_sim rel p back
      obtain ⟨out,cont,ho⟩ := reflect_run matchingEnv guarded covered chain (env.move message)
        (nextRel.machine ▸ nextRel) (.resume vis live hs body back tail) tail success
      rw [code, ← nextRel.machine] at cont
      refine ⟨out,call_reaches rel dec p body target good gas low nonempty ?_ cont,ho⟩
      intro hp
      simp only [Target,hp] at target
      obtain ⟨sub, subLoop, err, output⟩ := child_loop body (by rw [p.target]; rfl) p.zero target.1
      have subRel : StateRel fresh (initial c msg) := start_rel ..
      obtain ⟨y,hr,hy⟩ := reflect_run matchingEnv guarded covered
        (cd := a.input e cd.chain) chain (input_matches rel env p)
        (subRel.machine ▸ subRel) (.enter vis live closed hs body target.1 subLoop err output)
        subLoop (err.symm.trans good)
      refine ⟨y,?_,err.trans hy.error,(congrArg bytes output).trans hy.output⟩
      rw [target.2]
      rw [← subRel.machine] at hr
      exact hr
termination_by measure e

end Osaka
