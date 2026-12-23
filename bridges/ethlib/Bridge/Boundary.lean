import Bridge.Call

namespace Osaka
open EthLib.Base EthLib.Execution.Evm Tarn

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

def AtCall (e : Evm fork Meter) :=
  decode (Tarn.drop e.pc (bytes e.code)) = some (.staticcall, 1)

-- A closed STATICCALL. Any other gas operand makes the call open: the Tx
-- model asks for its answer, and nothing here constrains its callee.
def Sealed (e : Evm fork Meter) : Prop :=
  AtCall e ∧ e.stack.val.head?.map BitVec.toNat = some (W - 1)

theorem sealed_of {cd : Call} {e : Evm fork Meter} {n : Nat} (dec : AtCall e)
    (runs : execI cd (bytes e.code) .staticcall n (view e) ≠ .fail) : Sealed e := by
  refine ⟨dec,?_⟩
  cases hs : e.stack.val with
  | nil => exact absurd (by simp only [view,hs,List.map_nil,execI]) runs
  | cons g st =>
    refine congrArg some (Decidable.byContradiction fun bad => runs ?_)
    rcases st with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨f,st⟩⟩⟩⟩⟩ <;>
      simp only [view,hs,List.map_cons,List.map_nil,execI]
    exact ite_eq_left bad

-- The first two indices are the original invocation. The last two are a
-- suffix of that run, possibly inside a nested ordinary message.
inductive Visit (root result : Evm fork Meter) : Evm fork Meter → Evm fork Meter → Prop where
  | start : Visit root result root result
  | next {e z f} (here : Visit root result e z) (running : e.running = true)
      (stepOk : EthLib.Execution.Evm.step fork e = .ok (.next f))
      (tail : RunsFrame f z) : Visit root result f z
  | resume {e z c msg k child f} (here : Visit root result e z) (running : e.running = true)
      (stepOk : EthLib.Execution.Evm.step fork e = .ok (.child c msg k))
      (body : ChildRun c msg child) (back : k child = .ok f)
      (tail : RunsFrame f z) : Visit root result f z
  | enter {e z c msg k child f} (here : Visit root result e z) (running : e.running = true) (closed : Sealed e)
      (stepOk : EthLib.Execution.Evm.step fork e = .ok (.child c msg k))
      (body : ChildRun c msg child) (ordinary : precompileAddress fork msg = none)
      (loop : RunsFrame (initial c msg) f)
      (err : child.error = f.error) (out : child.output = f.output) :
      Visit root result (initial c msg) f

-- At a successful precompile lookup the chain function must give the real
-- result. For exact refinement we also need the failure case to agree.
def Target (ch : Chain) (a : Args) (c : Evm fork Meter) (msg : Message fork) : Prop :=
  match Precompile.ofAddr a.addr.toNat with
  | none => precompileAddress fork msg = none ∧ ch.codeAt a.addr.toNat = bytes msg.code
  | some p =>
    precompileAddress fork msg = some a.addr.toNat ∧ msg.disablePrecompiles = false ∧
    ∃ t, runPrecompile fork a.addr.toNat (initial c msg) = some t ∧
      ch.precompile p (bytes msg.data) =
        if t.error.isNone then some (bytes t.output) else none

def Matching (ch : Chain) (root result : Evm fork Meter) (exactMode : Bool) : Prop :=
  ∀ ⦃e z⦄, Visit root result e z → e.running = true →
    (exactMode = true ∨ z.error = none) →
    (∀ cd : Call, cd.chain = ch → ∀ n,
      decode (Tarn.drop e.pc (bytes e.code)) = some (.extcodecopy,n) → Accounts cd e) ∧
    (Sealed e → ∀ ⦃c msg k child a⦄, callStep .staticcall e = .ok (.child c msg k) →
      Prepared e c msg k a → ChildRun c msg child →
      (exactMode = true ∨ child.error = none) → Target ch a c msg)

-- A paid execution may REVERT, including in a child. The exact theorem
-- excludes exceptional halts and STATICCALLs that never started a child.
def Paid (root result : Evm fork Meter) : Prop :=
  ∀ ⦃e z⦄, Visit root result e z → e.running = true →
    (∀ err, EthLib.Execution.Evm.step fork e ≠ .error err) ∧
    (∀ ⦃c msg k child err⦄, EthLib.Execution.Evm.step fork e = .ok (.child c msg k) →
      ChildRun c msg child → k child ≠ .error err) ∧
    (Sealed e → ∀ f, callStep .staticcall e ≠ .ok (.next f))

inductive AfterCall (e : Evm fork Meter) : Evm fork Meter → Prop where
  | direct {f} (step : callStep .staticcall e = .ok (.next f)) : AfterCall e f
  | resumed {c msg k child f} (step : callStep .staticcall e = .ok (.child c msg k))
      (body : ChildRun c msg child) (back : k child = .ok f) : AfterCall e f

-- The continuation after status zero must revert or halt exceptionally.
-- This only constrains the frame that made the call.
def Discipline (root result : Evm fork Meter) : Prop :=
  ∀ ⦃e z f⦄, Visit root result e z → e.running = true → Sealed e →
    AfterCall e f → RunsFrame f z → f.stack.val.head? = some 0 → z.error ≠ none

theorem no_direct_success {root result e z f : Evm fork Meter}
    (guarded : Discipline root result) (vis : Visit root result e z)
    (live : e.running = true) (dec : Sealed e)
    (hc : callStep .staticcall e = .ok (.next f)) (tail : RunsFrame f z)
    (success : z.error = none) : False := by
  rcases direct_call hc with ⟨halt,err⟩ | zero
  · rw [stopped tail halt] at success
    exact err success
  · exact guarded vis live dec (.direct hc) tail zero success

theorem child_success {root result e z c child f : Evm fork Meter} {msg : Message fork} {k : Resume fork Meter}
    {a : Args}
    (guarded : Discipline root result) (vis : Visit root result e z)
    (live : e.running = true) (dec : Sealed e)
    (hc : callStep .staticcall e = .ok (.child c msg k)) (p : Prepared e c msg k a)
    (body : ChildRun c msg child) (back : k child = .ok f) (tail : RunsFrame f z)
    (success : z.error = none) : child.error = none := by
  by_cases good : child.error = none
  · exact good
  exact False.elim (guarded vis live dec (.resumed hc body back) tail (failed_resume p back good) success)

theorem precompile_result_effects {c child t : Evm fork Meter} {msg : Message fork} {addr : Nat}
    (body : ChildRun c msg child) (target : msg.target.isSome = true)
    (value : msg.value = 0) (addrEq : precompileAddress fork msg = some addr)
    (enabled : msg.disablePrecompiles = false)
    (run : runPrecompile fork addr (initial c msg) = some t) :
    child.error = t.error ∧ child.output = t.output ∧
      (child.error.isNone = false → child.output = .empty) ∧
      (effects child = effects (initial c msg)) := by
  have empty : t.error.isNone = false → t.output = .empty := by
    rcases runPrecompile_eq_some_iff.mp run with
      ⟨_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩
    · intro; rfl
    · intro; rfl
    · intro bad; cases bad
  obtain ⟨b,hb,body⟩ := body
  unfold children at body
  cases ht : msg.target with
  | none => simp [ht] at target
  | some a =>
    simp only [ht, processMessage] at body
    rw [processMessageWith.eq_1] at body
    simp only [value, ne_eq, not_true_eq_false, and_false, ↓reduceIte, Pure.pure, Except.pure,
      bindOk, addrEq, startState, Late.merged, enabled,
      Bool.false_eq_true] at body
    split at body
    · rename_i after he
      simp only [value, not_true_eq_false, and_false, ↓reduceIte] at he
      change runPrecompile fork addr (initial c msg) = some after at he
      rw [run] at he
      cases he; cases body
      dsimp only [rollbackOnError]
      split <;> refine ⟨rfl,rfl,empty,?_⟩ <;>
        rcases runPrecompile_eq_some_iff.mp run with
          ⟨_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ <;> rfl
    · rename_i he
      simp only [value, not_true_eq_false, and_false, ↓reduceIte] at he
      change runPrecompile fork addr (initial c msg) = none at he
      rw [run] at he; cases he

theorem precompile_result {c child t : Evm fork Meter} {msg : Message fork} {addr : Nat}
    (body : ChildRun c msg child) (target : msg.target.isSome = true)
    (value : msg.value = 0) (addrEq : precompileAddress fork msg = some addr)
    (enabled : msg.disablePrecompiles = false)
    (run : runPrecompile fork addr (initial c msg) = some t) :
    child.error = t.error ∧ child.output = t.output ∧
      (child.error.isNone = false → child.output = .empty) := by
  obtain ⟨err,out,empty,_⟩ := precompile_result_effects body target value addrEq enabled run
  exact ⟨err,out,empty⟩

-- Thread an additional fact about the child through both kinds of STATICCALL.
theorem from_child_with {P : Prop} {cd : Call} {e c child : Evm fork Meter} {msg : Message fork} {a : Args}
    {k : Resume fork Meter}
    (h : StateRel (view e) e) (p : Prepared e c msg k a) (body : ChildRun c msg child)
    (target : Target cd.chain a c msg)
    (preserved : effects child = effects (initial c msg) → P)
    {fuel : Nat} (satellite : Precompile.ofAddr a.addr.toNat = none →
      ∀ out, exec (a.input e cd.chain) (cd.chain.codeAt a.addr.toNat) fuel
        ⟨0,[],fun _ => 0⟩ = some out →
        child.error = failure out ∧ bytes child.output = payload out ∧ P)
    {out : Outcome}
    (hr : (match execI cd (bytes e.code) .staticcall (e.pc+1) (view e) with
      | .next m => exec cd (bytes e.code) fuel m
      | .invoke input code resume =>
        match exec input code fuel ⟨0,[],fun _ => 0⟩ with
        | some result => exec cd (bytes e.code) fuel (resume result)
        | none => none
      | .done y => some y
      | .fail => none) = some out) :
    exec cd (bytes e.code) fuel (a.after e child) = some out ∧ P := by
  simp only [view, p.stack, Args.stack, List.map_cons, execI] at hr
  by_cases gas : a.gas.toNat ≠ W - 1
  · rw [ite_eq_left gas] at hr; cases hr
  simp only [gas, ↓reduceIte] at hr
  by_cases high : a.addr.toNat ≥ 2^160
  · rw [ite_eq_left high] at hr; cases hr
  rw [ite_eq_right high] at hr
  unfold Target at target
  cases hp : Precompile.ofAddr a.addr.toNat with
  | some pre =>
    rw [hp] at target hr
    obtain ⟨addr,enabled,t,run,oracle⟩ := target
    obtain ⟨err,output,empty,safe⟩ := precompile_result_effects body (by rw [p.target]; rfl)
      p.zero addr enabled run
    refine ⟨?_,preserved safe⟩
    rw [← err, ← output, input_eq h p] at oracle
    simp only [oracle] at hr
    cases he : child.error.isNone with
    | true =>
      simp only [he, ↓reduceIte] at hr
      have cap (l : List Nat) (o n : Nat) (m : Nat → Nat) :
          copyBytes l o (min n l.length) m = copyBytes l o n m := by
        unfold copyBytes; rw [Nat.min_assoc, Nat.min_self]
      rw [cap] at hr
      simp only [Args.after, status, he, ↓reduceIte]
      exact hr
    | false =>
      simp only [he, Bool.false_eq_true, ↓reduceIte] at hr
      have copy : copyBytes (bytes child.output) a.dst.toNat a.cap.toNat (mem e.memory) =
          mem e.memory := by
        rw [empty he]
        funext i
        simp [copyBytes]
        omega
      simp only [Args.after, status, he, Bool.false_eq_true, ↓reduceIte, copy]
      exact hr
  | none =>
    simp only [hp] at hr
    by_cases empty : (cd.chain.codeAt a.addr.toNat).isEmpty = true
    · simp only [empty, ↓reduceIte] at hr; cases hr
    simp only [empty, Bool.false_eq_true, ↓reduceIte] at hr
    split at hr
    · rename_i y hy
      have eq := satellite hp y hy
      refine ⟨?_,eq.2.2⟩
      unfold Args.after status
      rw [eq.1,eq.2.1]
      cases y <;> exact hr
    · cases hr

theorem from_child {cd : Call} {e c child : Evm fork Meter} {msg : Message fork} {a : Args} {k : Resume fork Meter}
    (h : StateRel (view e) e) (p : Prepared e c msg k a) (body : ChildRun c msg child)
    (target : Target cd.chain a c msg)
    {fuel : Nat} (satellite : Precompile.ofAddr a.addr.toNat = none →
      ∀ out, exec (a.input e cd.chain) (cd.chain.codeAt a.addr.toNat) fuel
        ⟨0,[],fun _ => 0⟩ = some out →
        child.error = failure out ∧ bytes child.output = payload out)
    {out : Outcome}
    (hr : (match execI cd (bytes e.code) .staticcall (e.pc+1) (view e) with
      | .next m => exec cd (bytes e.code) fuel m
      | .invoke input code resume =>
        match exec input code fuel ⟨0,[],fun _ => 0⟩ with
        | some result => exec cd (bytes e.code) fuel (resume result)
        | none => none
      | .done y => some y
      | .fail => none) = some out) :
    exec cd (bytes e.code) fuel (a.after e child) = some out := by
  refine (from_child_with (P := True) h p body target (fun _ => trivial) ?_ hr).1
  intro hp y hy
  exact ⟨(satellite hp y hy).1,(satellite hp y hy).2,trivial⟩

end Osaka
