/- Runs of arbitrary code, by induction on EthLib's own measure. A frame
   changes only the storage and the logs of the account it runs as, and a
   static one changes nothing. Self-destruction takes effect at the end of a
   transaction, which is outside. -/
import Bridge.Open
import Bridge.Frame

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

/-- The frame `c` goes on after a message with the state the message left. -/
def Returns (c : Evm fork Meter) (k : Resume fork Meter) : Prop := ∀ ⦃child f⦄, k child = .ok f →
  f.state = child.state ∧ f.message = c.message ∧ f.code = c.code ∧
  (f.substate.logs = if child.error.isNone then c.substate.logs ++ child.substate.logs
    else c.substate.logs) ∧ Mute c f

theorem Launch.returns {kind : CallKind} {e c : Evm fork Meter} {msg : Message fork} {k : Resume fork Meter}
    {o : Operands}
    (l : Launch kind e c msg k o) : Returns c k := by
  intro child f h
  obtain ⟨_,rfl⟩ := l.back
  obtain ⟨hc,_,hs,hl,ho⟩ := resumed h
  simp only [core,Prod.mk.injEq] at hc
  exact ⟨hs,hc.2.2.2.2.2.2.2,hc.2.2.2.2.2.2.1,hl,fun r => ⟨hc.2.2.2.1 ▸ r,ho⟩⟩

private theorem created {c : Evm fork Meter} {fee : Nat} {a : Address} :
    Returns c (resumeCreate fork c fee a) := by
  intro child f h
  cases hs : child.error.isNone <;>
    simp only [resumeCreate, incorporateChild, hs, Bool.false_eq_true, ↓reduceIte,
      refillStateGas, pushWord, Stack.push, bindDif, bindOk, bindErr, Pure.pure,
      Except.pure] at h <;> split at h <;> cases h <;> exact ⟨rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩

theorem pushed {e f : Evm fork Meter} {x : U256} (h : pushWord e x = .ok f) : Held e f := by
  obtain ⟨_,-,h⟩ := bind_ok_iff.mp h; cases h; exact ⟨rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩

private theorem salted {b : Bool} {e f : Evm fork Meter} {x} (h : popSalt b e = .ok (x,f)) : Held e f := by
  unfold popSalt at h
  split at h
  · obtain ⟨⟨_,_⟩,h1,h⟩ := bind_ok_iff.mp h; cases h; exact popped h1
  · cases h; exact .refl

/-- A message that a step sends. -/
structure Sends (e c : Evm fork Meter) (msg : Message fork) (k : Resume fork Meter) : Prop where
  moves : Moves e c []
  returns : Returns c k
  /-- A creation takes an address without a contract. -/
  fresh : msg.target = none → e.message.isStatic = false ∧ ¬ Occupied msg.currentTarget e.state
  target : msg.target.isSome = true → ∃ kind o, Launch kind e c msg k o

private theorem nexted {x : Except EvmError (Evm fork Meter)} {r : StepResult fork Meter}
    (h : (StepResult.next <$> x) = .ok r) :
    ∃ f, r = .next f ∧ x = .ok f := by
  cases x <;> cases h; exact ⟨_,rfl,rfl⟩

theorem create_cases {two : Bool} {e : Evm fork Meter} {r : StepResult fork Meter} (h : createStep two e = .ok r) :
    (∃ f, r = .next f ∧ Moves e f [] ∧ (e.message.isStatic = true → Held e f)) ∨
    (∃ c msg k, r = .child c msg k ∧ Sends e c msg k) := by
  obtain ⟨value,_,_,salt,_,_,_,_,w,_,h1,h2,h3,h4,h5,h⟩ := createStepUsing_steps h
  have start := (((popped h1).trans (popped h2)).trans (popped h3)).trans ((salted h4).trans (grown h5))
  obtain ⟨_,live,h⟩ := genericCreateUsing_eq_ok h
  rw [start.msg] at live
  unfold launchCreateUsing at h
  dsimp only at h
  have cleared : Held w (recordAccountRead {w with returnData := .empty} w.message.currentTarget) :=
    ⟨rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩
  generalize recordAccountRead {w with returnData := .empty} w.message.currentTarget = v at h cleared
  have start := start.trans cleared
  split at h
  · left
    cases hs : skipCall v 0 0 with
    | error => rw [hs] at h; cases h
    | ok f =>
      rw [hs] at h; cases h
      have := start.trans (passed hs).2.1
      exact ⟨f,rfl,this.moves,fun _ => this⟩
  obtain ⟨a,-,h⟩ := bind_ok_iff.mp h
  have start := (start.trans (accessed (x := a))).trans (touched (x := a))
  generalize recordAccountRead (accessAddress v a).2 a = v' at h start
  rcases keepReads_eq_ok h with h | ⟨_,rfl⟩
  case inr => exact .inl ⟨_,rfl,(start.trans halted).moves,fun _ => start.trans halted⟩
  obtain ⟨x,h6,h⟩ := bind_ok_iff.mp h
  obtain ⟨y,h7,h⟩ := bind_ok_iff.mp h
  obtain ⟨t,h8,h⟩ := bind_ok_iff.mp h
  have start := start.trans ((state_charged h6).trans (charged h7))
  have shift := nonce_shift (mapped h8)
  have go (m : Meter) : Moves e {y with state := t, gas := m} [] :=
    start.then ⟨.of_all shift,by simp,rfl,by simp,rfl,fun r => ⟨r,rfl⟩⟩
  split at h
  · rename_i free
    cases h
    refine .inr ⟨_,_,_,rfl,⟨go _,created,fun _ => ⟨?_,fun o => ?_⟩,nofun⟩⟩
    · exact live
    · have o := o.of_world start.state
      simp only [TransactionState.accountDeployable,Bool.and_eq_true,decide_eq_true_eq] at free
      rcases o with bad | bad
      · exact bad free.1
      · exact bad free.2
  · obtain ⟨f,h9,h⟩ := bind_ok_iff.mp h
    cases h
    have last := pushed h9
    refine .inl ⟨_,rfl,⟨(go y.gas).state.trans (.of_world last.state),?_,last.msg.trans (go y.gas).msg,by simp,
      last.code.trans start.code,(go y.gas).mute.trans last.mute⟩,
      fun s => by rw [live] at s; cases s⟩
    exact (congrArg Array.toList last.logs).trans (go y.gas).logs

/-- One step of any code. -/
theorem step_cases {e : Evm fork Meter} {r : StepResult fork Meter} (h : EthLib.Execution.Evm.step fork e = .ok r) :
    (∃ f l, r = .next f ∧ Moves e f l ∧ (e.message.isStatic = true → Held e f)) ∨
    (∃ c msg k, r = .child c msg k ∧ Sends e c msg k) := by
  simp only [EthLib.Execution.Evm.step,stepWith] at h
  split at h
  case isFalse =>
    cases h
    have all : Held e (advance {e with running := false}) := ⟨rfl,rfl,rfl,rfl,nofun⟩
    exact .inl ⟨_,[],rfl,all.moves,fun _ => all⟩
  split at h
  · cases h
  split at h
  · rename_i run at_
    obtain ⟨f,rfl,hf⟩ := nexted h
    obtain ⟨l,m⟩ := moves at_ hf
    exact .inl ⟨f,l,rfl,m⟩
  split at h
  · rename_i run at_
    rcases messageInstruction_eq_some at_ with ⟨kind,rfl⟩ | ⟨two,rfl⟩
    · rcases call_cases h with ⟨f,rfl,held,_⟩ | ⟨f,o,rfl,why,_⟩ | ⟨c,msg,k,o,rfl,l⟩
      · exact .inl ⟨f,[],rfl,held.moves,fun _ => held⟩
      · exact .inl ⟨f,[],rfl,why.held.moves,fun _ => why.held⟩
      · refine .inr ⟨c,msg,k,rfl,⟨l.held.moves,l.returns,?_,fun _ => ⟨kind,o,l⟩⟩⟩
        intro bad; rw [l.target] at bad; cases bad
    · rcases create_cases h with ⟨f,eq,m⟩ | r
      · exact .inl ⟨f,[],eq,m.1,m.2⟩
      · exact .inr r
  · cases h

/-- The state and the substate in which the code of a message starts: the
    value has moved. From Glamsterdam the system address logs it. -/
inductive Opens (msg : Message fork) (t : TransactionState) (u : Substate) (p : TransactionState)
    (v : Substate) : Prop where
  | moved (move : msg.shouldTransferValue = true ∧ msg.value ≠ 0)
      (state : t.moveEther fork msg.caller msg.currentTarget msg.value = .ok p)
      (sub : v = {u with
        logs := pushTransferLog fork u.logs msg.caller msg.currentTarget msg.value
        simulatedLogs := pushSimulatedTransferLog fork u.simulatedLogs msg.caller
          msg.currentTarget msg.value msg.isCallCode})
  | kept (stay : ¬ (msg.shouldTransferValue = true ∧ msg.value ≠ 0)) (state : p = t) (sub : v = u)

theorem Opens.logs {msg : Message fork} {t p : TransactionState} {u v : Substate} (h : Opens msg t u p v) :
    ∃ l, v.logs.toList = u.logs.toList ++ l ∧
      ∀ x ∈ l, .glamsterdam ≤ fork ∧ x.address = SYSTEM_ADDRESS := by
  cases h with
  | moved _ _ eq => rw [eq]; exact transfer_logs ..
  | kept _ _ eq => rw [eq]; exact ⟨[],by simp,nofun⟩

/-- The frame that ends the code of a message. A precompile runs no code. -/
def Serves (msg : Message fork) (p : TransactionState) (v : Substate) (z : Evm fork Meter) : Prop :=
  precompileAddress fork msg = none ∧ Executes msg p v msg.gas z ∨
    z.message = msg ∧ z.state = p ∧ z.substate.logs = v.logs ∧ precompileAddress fork msg ≠ none

private theorem got {ε α β : Type} {x : Except ε α} {f : α → β} {y : β} (h : f <$> x = .ok y) :
    ∃ a, x = .ok a ∧ f a = y := by
  cases x <;> cases h; exact ⟨_,rfl,rfl⟩

theorem message_parts {msg : Message fork} {t : TransactionState} {u : Substate} {child : Evm fork Meter} {held}
    (h : processMessage fork msg t u = .ok ⟨child,held⟩) :
    ∃ p v z, Opens msg t u p v ∧ Serves msg p v z ∧ child = rollbackOnError t z := by
  unfold processMessage at h
  rw [processMessageWith.eq_1] at h
  simp only [startState,Late.merged,ite_false,Pure.pure,Except.pure,
    liftExcept] at h
  obtain ⟨⟨z,used⟩,hz,eq⟩ := got h
  clear h
  cases eq
  have h := hz
  clear hz
  have tail {p : TransactionState} {v : Substate} (opens : Opens msg t u p v)
      (serves : Serves msg p v z) :
      ∃ p v w, Opens msg t u p v ∧ Serves msg p v w ∧ rollbackOnError t z = rollbackOnError t w :=
    ⟨p,v,z,opens,serves,rfl⟩
  by_cases move : msg.shouldTransferValue = true ∧ msg.value ≠ 0
  · have both := move
    simp only [move,ne_eq,not_false_eq_true,and_self,ite_true] at h
    cases hm : t.moveEther fork msg.caller msg.currentTarget msg.value with
    | error => rw [hm] at h; cases h
    | ok p =>
      rw [hm] at h
      simp only [Except.mapError,bindOk] at h
      refine tail (.moved both hm rfl) ?_
      cases ha : precompileAddress fork msg with
      | none =>
        simp only [ha] at h
        exact .inl ⟨ha,congrArg (Functor.map Subtype.val) h⟩
      | some a =>
        refine .inr ?_
        simp only [ha] at h
        split at h
        · cases h; exact ⟨rfl,rfl,rfl,by simp [ha]⟩
        split at h
        · rename_i hr
          cases h
          rcases runPrecompile_eq_some_iff.mp hr with
            ⟨_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ <;> refine ⟨rfl,rfl,?_,by simp [ha]⟩ <;>
            simp only [exceptionalHalt,startFrame] <;> split <;> first | rfl | exact absurd move ‹_› | exact absurd ‹_ ∧ _› move
        · cases h; exact ⟨rfl,rfl,rfl,by simp [ha]⟩
  · simp only [ite_eq_right move,bindOk] at h
    refine tail (.kept move rfl rfl) ?_
    cases ha : precompileAddress fork msg with
    | none =>
      simp only [ha] at h
      exact .inl ⟨ha,congrArg (Functor.map Subtype.val) h⟩
    | some a =>
      refine .inr ?_
      simp only [ha] at h
      split at h
      · cases h; exact ⟨rfl,rfl,rfl,by simp [ha]⟩
      split at h
      · rename_i hr
        cases h
        rcases runPrecompile_eq_some_iff.mp hr with
          ⟨_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ <;> refine ⟨rfl,rfl,?_,by simp [ha]⟩ <;>
            simp only [exceptionalHalt,startFrame] <;> split <;> first | rfl | exact absurd move ‹_› | exact absurd ‹_ ∧ _› move
      · cases h; exact ⟨rfl,rfl,rfl,by simp [ha]⟩

/-- A message in parts. -/
inductive Parts (c : Evm fork Meter) (msg : Message fork) (child : Evm fork Meter) : Prop where
  | call {p v z} (target : msg.target.isSome = true) (opens : Opens msg c.state c.substate.child p v)
      (serves : Serves msg p v z) (ends : child = rollbackOnError c.state z)
  | create {q p v z} (target : msg.target = none)
      (prepared : prepareCreation fork c.state msg.currentTarget = .ok q)
      (opens : Opens msg q c.substate.child p v) (serves : Serves msg p v z)
      (ends : depositCode fork c.state (rollbackOnError q z) = .ok child)

theorem ChildRun.parts {c child : Evm fork Meter} {msg : Message fork}
    (h : ChildRun c msg child) : Parts c msg child := by
  obtain ⟨b,hb,h⟩ := h
  unfold children at h
  cases ht : msg.target with
  | some a =>
    simp only [ht] at h
    obtain ⟨⟨m,held⟩,hr,eq⟩ := got h
    cases eq
    obtain ⟨p,v,z,o,s,e⟩ := message_parts hr
    exact .call (by rw [ht]; rfl) o s e
  | none =>
    simp only [ht] at h
    obtain ⟨⟨final,held⟩,hr,eq⟩ := got h
    cases eq
    unfold processCreateMessage at hr
    rw [processCreateMessageWith.eq_1] at hr
    cases hp : prepareCreation fork c.state msg.currentTarget with
    | error e => rw [hp] at hr; cases hr
    | ok q =>
      rw [hp] at hr
      simp only [liftExcept,Pure.pure,Except.pure,bindOk] at hr
      obtain ⟨⟨m,held⟩,hm,hr⟩ := bind_ok_iff.mp hr
      obtain ⟨p,v,z,o,s,e⟩ := message_parts hm
      dsimp only at hr
      split at hr
      · cases hr
      · rename_i eq
        cases hr
        exact .create ht hp o s (e ▸ eq)

theorem frame_gas {e : Evm fork Meter} {c msg k} (live : e.running = true)
    (hs : EthLib.Execution.Evm.step fork e = .ok (.child c msg k)) : msg.gas < GasMeter.gasHeld e.gas :=
  (step_decreases _ live hs).1

/-- Induct over a run and the messages in it. -/
theorem run_induct {P : Evm fork Meter → Evm fork Meter → Prop}
    {Q : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    (stop : ∀ {e}, P e e) (fail : ∀ {e err}, P e (exceptionalHalt e err))
    (next : ∀ {e f z}, EthLib.Execution.Evm.step fork e = .ok (.next f) → P f z → P e z)
    (child : ∀ {e c msg k child f z}, EthLib.Execution.Evm.step fork e = .ok (.child c msg k) →
      Q c msg child → k child = .ok f → P f z → P e z)
    (enter : ∀ {c msg child}, ChildRun c msg child →
      (∀ {p v z}, Executes msg p v msg.gas z → P (start msg p v msg.gas) z) → Q c msg child)
    {e z : Evm fork Meter} (run : RunsFrame e z) : P e z := by
  by_cases live : e.running = true
  case neg => rw [stopped run (by simpa using live)]; exact stop
  cases unroll run live with
  | error _ eq => rw [eq]; exact fail
  | resumeError _ _ _ eq => rw [eq]; exact fail
  | next hs tail =>
    have lower := step_decreases _ live hs
    exact next hs (run_induct stop fail next child enter tail)
  | @child c msg k child' f hs body back tail =>
    have lower := step_decreases _ live hs
    have lt : measure f < measure e := lower.2 child' f body.gas back
    refine child hs (enter body fun {p v z} ex => ?_) back
      (run_induct stop fail next child enter tail)
    have sub : measure (start (Meter := Meter) msg p v msg.gas) < measure e := by
      have := frame_gas live hs
      have held := start_held (Meter := Meter) msg p v msg.gas
      change 2 * GasMeter.gasHeld (start (Meter := Meter) msg p v msg.gas).gas + 1 <
        2 * GasMeter.gasHeld e.gas + e.running.toNat
      omega
    exact run_induct stop fail next child enter ⟨msg.gas,start_held ..,ex⟩
termination_by measure e

/-- The same for a message. -/
theorem message_induct {P : Evm fork Meter → Evm fork Meter → Prop}
    {Q : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    (stop : ∀ {e}, P e e) (fail : ∀ {e err}, P e (exceptionalHalt e err))
    (next : ∀ {e f z}, EthLib.Execution.Evm.step fork e = .ok (.next f) → P f z → P e z)
    (child : ∀ {e c msg k child f z}, EthLib.Execution.Evm.step fork e = .ok (.child c msg k) →
      Q c msg child → k child = .ok f → P f z → P e z)
    (enter : ∀ {c msg child}, ChildRun c msg child →
      (∀ {p v z}, Executes msg p v msg.gas z → P (start msg p v msg.gas) z) → Q c msg child)
    {c child' : Evm fork Meter} {msg : Message fork} (run : ChildRun c msg child') : Q c msg child' :=
  enter run fun ex => run_induct stop fail next child enter ⟨msg.gas,start_held ..,ex⟩

/-- A failure puts back what the message started from. -/
theorem restored {t p : TransactionState} (h : p.parent = t.parent) :
    world (p.restoreTxState t) = world t := by
  simp only [world,TransactionState.restoreTxState,h]

end Osaka.Tx
