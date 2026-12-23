/- The four calls as EthLib starts and ends them, for any gas, value and
   target. What the callee does in between is a run of its own. How much gas
   the callee gets is not stated, since the Tx model asks for the answer. -/
import Bridge.Message

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

/-- What a call pops. Two of the four calls have no value. -/
structure Operands where
  gas : U256
  addr : U256
  value : U256
  src : U256
  len : U256
  dst : U256
  cap : U256
  rest : List U256

def Operands.stack (o : Operands) : CallKind → List U256
  | .call | .callcode => o.gas :: o.addr :: o.value :: o.src :: o.len :: o.dst :: o.cap :: o.rest
  | .delegatecall | .staticcall => o.gas :: o.addr :: o.src :: o.len :: o.dst :: o.cap :: o.rest

/-- The code an account has. -/
def codeOf (t : TransactionState) (a : Address) : Except StateError ByteArray :=
  t.getCode (t.getAccount a).codeHash

/-- The code that a call of `a` runs: its own, or that of the account it
    names under EIP-7702. A delegate at a precompile's address runs empty. -/
def Loads (t : TransactionState) (a : Address) (msg : Message fork) : Prop :=
  ∃ code, codeOf t a = .ok code ∧
    ((msg.codeAddress = some a ∧ msg.code = code ∧ msg.disablePrecompiles = false) ∨
      ∃ d, delegatedAddress code = some d ∧ msg.codeAddress = some d ∧
        codeOf t d = .ok msg.code ∧ msg.disablePrecompiles = true)

/-- The message of a call of kind `kind` by the frame `e`, which waits as `c`. -/
structure Launch (kind : CallKind) (e c : Evm fork Meter) (msg : Message fork) (resume : Resume fork Meter)
    (o : Operands) : Prop where
  stack : e.stack.val = o.stack kind
  caller : core c = (e.pc, o.rest, grow e.memory [(o.src,o.len),(o.dst,o.cap)],
    e.running, e.error, e.validJumpDestinations, e.code, e.message)
  held : Held e c
  input : msg.data = memoryReadBytes c.memory o.src.toNat o.len.toNat
  value : msg.value = match kind with
    | .call | .callcode => o.value | .delegatecall => e.message.value | .staticcall => 0
  target : msg.target = some msg.currentTarget
  current : msg.currentTarget = match kind with
    | .call | .staticcall => toAddressMasked o.addr
    | .callcode | .delegatecall => e.message.currentTarget
  sender : msg.caller = if kind = .delegatecall then e.message.caller else e.message.currentTarget
  transfers : msg.shouldTransferValue = (kind != .delegatecall)
  static : msg.isStatic = (kind == .staticcall || e.message.isStatic)
  dynamic : kind = .call → e.message.isStatic = true → o.value = 0
  loads : Loads c.state (toAddressMasked o.addr) msg
  back : ∃ fee, resume = resumeCall fork c fee o.dst o.cap
  valued : kind.sendsValue = false → o.value = 0
  /-- The callee sees the block and the transaction of its caller. -/
  around : msg.blockEnv = e.message.blockEnv ∧ msg.txEnv = e.message.txEnv

/-- A call that starts no callee: the caller is too deep, or lacks the
    value. It pushes zero and empties the return buffer. -/
structure Refused (kind : CallKind) (e f : Evm fork Meter) (o : Operands) : Prop where
  stack : e.stack.val = o.stack kind
  after : core f = (e.pc+1, 0 :: o.rest, grow e.memory [(o.src,o.len),(o.dst,o.cap)],
    e.running, e.error, e.validJumpDestinations, e.code, e.message)
  held : Held e f
  empty : f.returnData = .empty
  why : e.message.depth + 1 > STACK_DEPTH_LIMIT ∨
    (e.state.getAccount e.message.currentTarget).balance < o.value
  valued : kind.sendsValue = false → o.value = 0

private theorem popped_operands {kind : CallKind} {e f : Evm fork Meter} {call : CallOperands}
    (h : popCallOperands kind e = .ok (call,f)) :
    ∃ o : Operands, e.stack.val = o.stack kind ∧ (kind.sendsValue = false → o.value = 0) ∧
      call = ⟨o.gas,toAddressMasked o.addr,o.value,o.src,o.len,o.dst,o.cap⟩ ∧
      core f = (e.pc,o.rest,e.memory,e.running,e.error,e.validJumpDestinations,e.code,e.message) ∧
      Held e f := by
  rcases e with ⟨p,⟨st,hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  cases kind
  all_goals
    rcases st with _|⟨g,_|⟨x,_|⟨a1,_|⟨a2,_|⟨a3,_|⟨a4,_|⟨a5,st⟩⟩⟩⟩⟩⟩⟩
    all_goals cases h
  · exact ⟨⟨g,x,a1,a2,a3,a4,a5,st⟩,rfl,(nomatch ·),rfl,rfl,rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩
  · exact ⟨⟨g,x,a1,a2,a3,a4,a5,st⟩,rfl,(nomatch ·),rfl,rfl,rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩
  · exact ⟨⟨g,x,0,a1,a2,a3,a4,[]⟩,rfl,fun _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩
  · exact ⟨⟨g,x,0,a1,a2,a3,a4,_::st⟩,rfl,fun _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩
  · exact ⟨⟨g,x,0,a1,a2,a3,a4,[]⟩,rfl,fun _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩
  · exact ⟨⟨g,x,0,a1,a2,a3,a4,_::st⟩,rfl,fun _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩

private def Loaded (t : TransactionState) (a : Address) (c : Callee) : Prop :=
  ∃ code, codeOf t a = .ok code ∧
    ((c.codeAddress = a ∧ c.code = code ∧ c.delegated = false) ∨
      ∃ d, delegatedAddress code = some d ∧ c.codeAddress = d ∧ codeOf t d = .ok c.code ∧
        c.delegated = true)

theorem same_code {t p : TransactionState} (h : world p = world t) (a : Address) :
    codeOf p a = codeOf t a := by
  unfold codeOf
  rw [same_account h]
  simp only [world,Prod.mk.injEq] at h
  simp only [TransactionState.getCode,h.1,h.2.2.2.1]

private theorem seen {e : Evm fork Meter} {a b : Address} :
    core (recordAccountRead (accessAddress e a).2 b) = core e := by
  unfold accessAddress; split <;> rfl

private theorem access {e f : Evm fork Meter} {a : Address} {known : Nat} {callee : Callee}
    (h : accessDelegation e a known = .ok (callee,f)) :
    core f = core e ∧ Held e f ∧ Loaded f.state a callee := by
  obtain ⟨code,hc,h⟩ := bind_ok_iff.mp h
  have hc : codeOf e.state a = .ok code := mapped hc
  dsimp only at h
  simp only [Late.pectra,ite_true] at h
  split at h
  · rename_i d hd
    obtain ⟨_,-,h⟩ := bind_ok_iff.mp h
    obtain ⟨dc,hdc,h⟩ := bind_ok_iff.mp h
    have hdc := mapped hdc
    cases h
    have held := (accessed (e := e) (x := d)).trans (touched (x := d))
    exact ⟨seen,held,code,(same_code held.state a).trans hc,
      .inr ⟨d,hd,rfl,hdc,rfl⟩⟩
  · cases h
    exact ⟨rfl,.refl,code,hc,.inl ⟨rfl,rfl,rfl⟩⟩

private theorem pay {kind : CallKind} {e f : Evm fork Meter} {args : CallOperands} {mc ec nc sub : Nat}
    (h : payCall kind args mc ec nc e = .ok (sub,f)) : core f = core e ∧ Held e f := by
  have same {e f : Evm fork Meter} {n : Nat} (h : chargeGas e n = .ok f) : core f = core e := by
    obtain ⟨_,_,h⟩ := bind_ok_iff.mp h
    cases h; rfl
  rcases payCall_steps h with ⟨_,_,_,h1,h2,h3,_⟩ | ⟨_,h,_⟩
  · refine ⟨(same h3).trans (.trans ?_ (same h1)),((charged h1).trans (state_charged h2)).trans (charged h3)⟩
    obtain ⟨_,_,h2⟩ := bind_ok_iff.mp h2
    cases h2; rfl
  · exact ⟨same h,charged h⟩

theorem passed {c f : Evm fork Meter} {g r : Nat} (h : skipCall c g r = .ok f) :
    core f = (c.pc+1,0 :: c.stack.val,c.memory,c.running,c.error,c.validJumpDestinations,c.code,c.message) ∧
      Held c f ∧ f.returnData = .empty := by
  simp only [skipCall,pushWord,Stack.push,bindDif,bindOk,bindErr,Pure.pure,Except.pure] at h
  split at h <;> cases h
  exact ⟨rfl,⟨rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩,rfl⟩

private theorem nexted {x : Except EvmError (Evm fork Meter)} {r : StepResult fork Meter}
    (h : (StepResult.next <$> x) = .ok r) :
    ∃ f, r = .next f ∧ x = .ok f := by
  cases x <;> cases h; exact ⟨_,rfl,rfl⟩

/-- A call step either halts the frame, starts no callee, or launches one. -/
theorem call_cases {kind : CallKind} {e : Evm fork Meter} {r : StepResult fork Meter} (h : callStep kind e = .ok r) :
    (∃ f, r = .next f ∧ Held e f ∧ f.running = false ∧ f.error ≠ none) ∨
    (∃ f o, r = .next f ∧ Refused kind e f o ∧ (kind = .call → e.message.isStatic = true → o.value = 0)) ∨
    (∃ c msg resume o, r = .child c msg resume ∧ Launch kind e c msg resume o) := by
  rw [callStep_eq] at h
  obtain ⟨⟨call,e1⟩,pop,h⟩ := bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_,-,h⟩ := bind_ok_iff.mp h
  obtain ⟨o,stack,valued,rfl,start,held⟩ := popped_operands pop
  rcases keepReads_eq_ok h with h | ⟨_,rfl⟩
  case inr => exact .inl ⟨_,rfl,((held.trans accessed).trans touched).trans halted,rfl,by simp [exceptionalHalt]⟩
  obtain ⟨⟨callee,e2⟩,acc,h⟩ := bind_ok_iff.mp h
  obtain ⟨c2,h2,loaded⟩ := access acc
  rcases keepReads_eq_ok h with h | ⟨_,rfl⟩
  case inr => exact .inl ⟨_,rfl,(((held.trans accessed).trans touched).trans h2).trans halted,rfl,by simp [exceptionalHalt]⟩
  obtain ⟨⟨sub,e3⟩,paid,h⟩ := bind_ok_iff.mp h
  obtain ⟨c3,h3⟩ := pay paid
  have cc : core e3 = _ := ((c3.trans c2).trans seen).trans start
  have held : Held e e3 := (((held.trans accessed).trans touched).trans h2).trans h3
  have loaded : Loaded e3.state (toAddressMasked o.addr) callee := by
    obtain ⟨code,hc,rest⟩ := loaded
    refine ⟨code,(same_code h3.state _).trans hc,?_⟩
    rcases rest with rest | ⟨d,hd,ha,hdc,rest⟩
    · exact .inl rest
    · exact .inr ⟨d,hd,ha,(same_code h3.state _).trans hdc,rest⟩
  simp only [core,Prod.mk.injEq] at cc start
  obtain ⟨hp,hs,hm,hr,hz,hj,hk,hmsg⟩ := cc
  have msize : e1.memory = e.memory := start.2.2.1
  clear acc paid pop start c2 h2 c3 h3
  unfold finishCall finishCallUsing at h
  dsimp only at h
  split at h
  · cases h
  rename_i calm
  have dynamic : kind = .call → e.message.isStatic = true → o.value = 0 := by
    intro a b
    refine Decidable.byContradiction fun c => calm ⟨a,?_,c⟩
    rw [hmsg]; exact b
  have waits : Held e3 (callerFrame e3 (extendMemory e1.memory.size
      [(o.src,o.len),(o.dst,o.cap)]).expandBy) := ⟨rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩
  have frame : core (callerFrame e3 (extendMemory e1.memory.size
      [(o.src,o.len),(o.dst,o.cap)]).expandBy) =
      (e.pc,o.rest,grow e.memory [(o.src,o.len),(o.dst,o.cap)],e.running,e.error,
        e.validJumpDestinations,e.code,e.message) := by
    simp only [core,callerFrame,recordAccountRead,grow,hp,hs,hm,hr,hz,hj,hk,hmsg,msize]
  generalize callerFrame e3 _ = w at h waits frame
  have held := held.trans waits
  have loaded : Loaded w.state (toAddressMasked o.addr) callee := by
    obtain ⟨code,hc,rest⟩ := loaded
    refine ⟨code,(same_code waits.state _).trans hc,?_⟩
    rcases rest with rest | ⟨d,hd,ha,hdc,rest⟩
    · exact .inl rest
    · exact .inr ⟨d,hd,ha,(same_code waits.state _).trans hdc,rest⟩
  simp only [core,Prod.mk.injEq] at frame
  obtain ⟨hp,hs,hm,hr,hz,hj,hk,hmsg⟩ := frame
  have stay {f : Evm fork Meter} {g r n : Nat} (hf : skipCall (refillStateGas w n) g r = .ok f)
      (why : e.message.depth + 1 > STACK_DEPTH_LIMIT ∨
        (e.state.getAccount e.message.currentTarget).balance < o.value) : Refused kind e f o := by
    obtain ⟨hc,hh,empty⟩ := passed hf
    refine ⟨stack,?_,held.trans ((show Held w (refillStateGas w n) from ⟨rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩).trans hh),empty,why,valued⟩
    rw [hc]
    simp only [refillStateGas,hp,hs,hm,hr,hz,hj,hk,hmsg]
  split at h
  · rename_i poor
    obtain ⟨f,rfl,hf⟩ := nexted h
    refine .inr (.inl ⟨f,o,rfl,stay hf (.inr ?_),dynamic⟩)
    rwa [hmsg,same_account held.state] at poor
  unfold genericCall at h
  split at h
  · rename_i deep
    obtain ⟨f,rfl,hf⟩ := nexted h
    refine .inr (.inl ⟨f,o,rfl,stay hf (.inl ?_),dynamic⟩)
    rwa [hmsg] at deep
  cases h
  refine .inr (.inr ⟨_,_,_,o,rfl,stack,?_,held,rfl,?_,rfl,?_,?_,rfl,?_,dynamic,?_,⟨_,rfl⟩,valued,?_⟩)
  · simp only [core,hp,hs,hm,hr,hz,hj,hk,hmsg]
  · cases kind <;> simp only [callMessage,hmsg] <;> first | rfl | exact valued rfl
  · cases kind <;> simp only [callMessage,hmsg] <;> rfl
  · cases kind <;> simp only [callMessage,hmsg] <;> rfl
  · cases kind <;> simp only [callMessage,hmsg]
  · obtain ⟨code,hc,rest⟩ := loaded
    refine ⟨code,hc,?_⟩
    rcases rest with ⟨ha,hcode,del⟩ | ⟨d,hd,rfl,hdc,del⟩
    · exact .inl ⟨congrArg some ha,hcode,del⟩
    · exact .inr ⟨_,hd,rfl,hdc,del⟩
  · simp only [callMessage,hmsg,and_self]

/-- What the caller learns: the status and the return buffer. -/
def told : Option (Evm fork Meter) → Bool × List Nat
  | some child => (child.error.isNone,bytes child.output)
  | none => (false,[])

/-- A call from `e` to its next frame `f`, with the callee's last frame if
    one ran. The callee is EthLib's own run of the message. -/
inductive Went (kind : CallKind) (e f : Evm fork Meter) (o : Operands) : Option (Evm fork Meter) → Prop where
  | refused (hs : EthLib.Execution.Evm.step fork e = .ok (.next f)) (why : Refused kind e f o) :
      Went kind e f o none
  | ran {c msg k child} (hs : EthLib.Execution.Evm.step fork e = .ok (.child c msg k))
      (launch : Launch kind e c msg k o) (body : ChildRun c msg child) (back : k child = .ok f) :
      Went kind e f o (some child)

/-- The caller after its callee. -/
theorem resumed {c child f : Evm fork Meter} {fee : Nat} {d n : U256}
    (h : resumeCall fork c fee d n child = .ok f) :
    core f = (c.pc+1,status child :: c.stack.val,
      memoryWrite c.memory d.toNat (copied child.output n.toNat),
      c.running,c.error,c.validJumpDestinations,c.code,c.message) ∧
    f.returnData = child.output ∧ f.state = child.state ∧
    (f.substate.logs = if child.error.isNone then c.substate.logs ++ child.substate.logs
      else c.substate.logs) ∧
    f.output = c.output := by
  cases hs : child.error.isNone <;>
    simp only [resumeCall, incorporateChild, hs, Bool.false_eq_true, ↓reduceIte,
      refillStateGas, pushWord, Stack.push, bindDif, bindOk, bindErr, Pure.pure,
      Except.pure] at h <;> split at h <;> cases h <;> simp only [status, hs] <;>
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The machine state after a call, whatever became of the callee. -/
theorem Went.machine {kind : CallKind} {e f : Evm fork Meter} {o : Operands} {w : Option (Evm fork Meter)}
    (h : StateRel (view e) e) (g : Went kind e f o w) :
    StateRel ⟨e.pc+1,(if (told w).1 then 1 else 0) :: o.rest.map BitVec.toNat,
      copyBytes (told w).2 o.dst.toNat o.cap.toNat (mem e.memory)⟩ f ∧
    bytes f.returnData = (told w).2 ∧ f.code = e.code ∧ f.message = e.message := by
  have grew := growth e.memory [(o.src,o.len),(o.dst,o.cap)] h.aligned
  cases g with
  | refused _ why =>
    have hc := why.after
    simp only [core,Prod.mk.injEq] at hc
    obtain ⟨pc,stack,mm,run,err,flags,code,msg⟩ := hc
    refine ⟨⟨?_,run.trans h.running,err.trans h.clean,by rw [mm]; exact grew.1,by rw [flags,code,h.flags]⟩,
      by rw [why.empty]; rfl,code,msg⟩
    simp only [view,pc,stack,mm,mem_grow,told,Bool.false_eq_true,ite_false,List.map_cons]
    congr 1
    funext i
    simp [copyBytes]
    omega
  | ran hs launch body back =>
    rename_i c msg k child
    obtain ⟨fee,rfl⟩ := launch.back
    obtain ⟨hf,ret,_⟩ := resumed back
    have hc := launch.caller
    simp only [core,Prod.mk.injEq] at hc
    obtain ⟨pc,stack,mm,run,err,flags,code,msg⟩ := hc
    simp only [core,Prod.mk.injEq,pc,stack,mm,run,err,flags,code,msg] at hf
    obtain ⟨pc',stack',mm',run',err',flags',code',msg'⟩ := hf
    obtain ⟨sz,wr⟩ := copy_back (grew.2 (o.dst,o.cap) (by simp)) child.output
    refine ⟨⟨?_,run'.trans h.running,err'.trans h.clean,by rw [mm',sz]; exact grew.1,
      by rw [flags',code',h.flags]⟩,by rw [ret]; rfl,code',msg'⟩
    simp only [view,pc',stack',mm',wr,mem_grow,List.map_cons,told,status]
    by_cases ok : child.error.isNone = true <;>
      simp only [ok,ite_true,ite_false,Bool.false_eq_true] <;> rfl

end Osaka.Tx
