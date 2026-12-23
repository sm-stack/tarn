import Bridge.Loop

namespace Osaka
open EthLib.Base EthLib.Execution.Evm Tarn

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

theorem grant_eq (tang : fork ≥ .tangerineWhistle) (requested left memory extra : Nat)
    (paid : extra + memory ≤ left) :
    (messageCallGas fork 0 requested left memory extra).subCall =
      min requested ((left-memory-extra) - (left-memory-extra)/64) := by
  simp [messageCallGas, messageCallGasUsing, maxMessageCallGas, paid,
    tang]

theorem quadratic (n : Nat) :
    memoryGasCost n = wordCount n * 3 + wordCount n ^ 2 / 512 := rfl

abbrev Resume (fork : Fork) (Meter : Type) := Evm fork Meter → Except EvmError (Evm fork Meter)

structure Args where
  gas : U256
  addr : U256
  src : U256
  len : U256
  dst : U256
  cap : U256
  rest : List U256

def Args.stack (a : Args) := a.gas :: a.addr :: a.src :: a.len :: a.dst :: a.cap :: a.rest

def core (e : Evm fork Meter) :=
  (e.pc, e.stack.val, e.memory, e.running, e.error, e.validJumpDestinations, e.code, e.message)

private theorem accessed (e : Evm fork Meter) (a : Address) :
    core (accessAddress e a).2 = core e ∧ (accessAddress e a).2.gas = e.gas ∧
      effects (accessAddress e a).2 = effects e := by
  unfold accessAddress; split <;> exact ⟨rfl,rfl,rfl⟩

private theorem extra_eq {s : EthLib.Execution.State.TransactionState} {o : CallOperands} {cold : Bool}
    {callee : Callee} (z : o.value = 0) :
    callExtraGas fork .staticcall s o cold callee = callBaseCost fork cold + callee.accessCost := by
  simp [callExtraGas, callNewAccountExecutionGas, callValueCost, z]

private theorem access_core_effects {e f : Evm fork Meter} {addr : Address} {known : Nat} {callee : Callee}
    (h : accessDelegation e addr known = .ok (callee,f)) : core f = core e ∧ f.gas = e.gas ∧ effects f = effects e := by
  obtain ⟨code, -, h⟩ := bind_ok_iff.mp h
  dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h; exact accessed ..
  · cases h; exact ⟨rfl,rfl,rfl⟩

private theorem access_core {e f : Evm fork Meter} {addr : Address} {known : Nat} {callee : Callee}
    (h : accessDelegation e addr known = .ok (callee,f)) : core f = core e ∧ f.gas = e.gas := by
  obtain ⟨hc,hg,_⟩ := access_core_effects h
  exact ⟨hc,hg⟩

private theorem pay_core_effects {e f : Evm fork Meter} {args : CallOperands} {mc ec nc sub : Nat}
    (h : payCall .staticcall args mc ec nc e = .ok (sub,f)) : core f = core e ∧ effects f = effects e := by
  rcases payCall_steps h with ⟨⟨_,hk⟩,_⟩ | ⟨_,h,_⟩
  · cases hk
  · obtain ⟨_,_,h⟩ := bind_ok_iff.mp h
    cases h; exact ⟨rfl,rfl⟩

private theorem pay_core {e f : Evm fork Meter} {args : CallOperands} {mc ec nc sub : Nat}
    (h : payCall .staticcall args mc ec nc e = .ok (sub,f)) : core f = core e := by
  exact (pay_core_effects h).1

theorem paid_grant {e f : Evm fork Meter} {args : CallOperands} {mc ec nc sub left : Nat}
    (h : payCall .staticcall args mc ec nc e = .ok (sub,f)) (zero : args.value = 0)
    (eq : GasMeter.gasLeft e.gas = left) :
    ec + mc ≤ left ∧ sub = min args.gas.toNat ((left-mc-ec) - (left-mc-ec)/64) := by
  subst left
  rcases payCall_steps h with ⟨⟨_,hk⟩,_⟩ | ⟨_,paid,grant⟩
  · cases hk
  have bound : ec + mc ≤ GasMeter.gasLeft e.gas := by
    obtain ⟨_,charged,_⟩ := bind_ok_iff.mp paid
    have le := Exact.left charged
    by_cases hp : ec + mc ≤ GasMeter.gasLeft e.gas
    · exact hp
    simp only [messageCallGas, messageCallGasUsing, hp, and_false, ↓reduceIte] at le
    omega
  rw [zero] at grant
  exact ⟨bound,grant.trans (grant_eq Late.tangerineWhistle _ _ _ _ bound)⟩

structure Prepared (e c : Evm fork Meter) (msg : Message fork) (resume : Resume fork Meter) (a : Args) : Prop where
  stack : e.stack.val = a.stack
  caller : core c = (e.pc, a.rest, grow e.memory [(a.src,a.len),(a.dst,a.cap)],
    e.running, e.error, e.validJumpDestinations, e.code, e.message)
  input : msg.data = memoryReadBytes c.memory a.src.toNat a.len.toNat
  zero : msg.value = 0
  target : msg.target = some (toAddressMasked a.addr)
  static : msg.isStatic = true
  grant : ∃ delegateCost,
    let cold := (accessAddress e (toAddressMasked a.addr)).1
    let extra := callBaseCost fork cold + delegateCost
    let memory := (extendMemory e.memory.size [(a.src,a.len),(a.dst,a.cap)]).cost
    let left := GasMeter.gasLeft e.gas - memory - extra
    extra + memory ≤ GasMeter.gasLeft e.gas ∧ msg.gas = min a.gas.toNat (left - left/64)
  back : ∃ fee, resume = resumeCall fork c fee a.dst a.cap

private theorem noSkip {c : Evm fork Meter} {msg : Message fork} {resume : Resume fork Meter}
    {s : Except EvmError (Evm fork Meter)} (h : (StepResult.next <$> s) = .ok (.child c msg resume)) :
    False := by cases s <;> cases h

set_option maxHeartbeats 1500000 in
theorem prepare_effects {e c : Evm fork Meter} {msg : Message fork} {resume : Resume fork Meter}
    (h : callStep .staticcall e = .ok (.child c msg resume)) :
    (∃ a, Prepared e c msg resume a) ∧ effects c = effects e := by
  rw [callStep_eq] at h
  obtain ⟨⟨call,e1⟩, pop, h⟩ := bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨_,bad⟩
  case inr => cases bad
  obtain ⟨⟨callee,e2⟩, access, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨_,bad⟩
  case inr => cases bad
  obtain ⟨⟨grant,e3⟩, pay, h⟩ := bind_ok_iff.mp h
  have hac := access_core access
  have hc : core e3 = core e1 := (pay_core pay).trans (hac.1.trans (accessed ..).1)
  have keep : effects e3 = effects e1 := (pay_core_effects pay).2.trans
    ((access_core_effects access).2.2.trans (accessed ..).2.2)
  have gasEq : e2.gas = e1.gas := hac.2.trans (accessed ..).2.1
  clear access hac
  unfold finishCall finishCallUsing at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · exact False.elim (noSkip h)
  unfold genericCall at h
  split at h
  · exact False.elim (noSkip h)
  cases h
  rcases e with ⟨p, ⟨_|⟨g,_|⟨addr,_|⟨x,_|⟨y,_|⟨d,_|⟨n,s⟩⟩⟩⟩⟩⟩,hs⟩,m,k,j,gas,r,msg,o,t,a,u,z⟩
  all_goals cases pop
  refine ⟨⟨⟨g,addr,x,y,d,n,s⟩, rfl, ?_, rfl, rfl, rfl, rfl, ?_, _, rfl⟩,keep⟩
  case refine_2 =>
    rw [extra_eq rfl] at pay
    simp only [accessAddress,Late.berlin,ite_true] at pay ⊢
    exact ⟨callee.accessCost,paid_grant pay rfl (congrArg GasMeter.gasLeft gasEq)⟩
  simp only [core, Prod.mk.injEq] at hc
  obtain ⟨hp,hs,hm,hr,hz,hj,hk,hmsg⟩ := hc
  simp only [core, callerFrame, recordAccountRead, grow, hp,hs,hm,hr,hz,hj,hk,hmsg]

theorem prepare {e c : Evm fork Meter} {msg : Message fork} {resume : Resume fork Meter}
    (h : callStep .staticcall e = .ok (.child c msg resume)) :
    ∃ a, Prepared e c msg resume a := by
  exact (prepare_effects h).1

def copied (b : ByteArray) (n : Nat) := b.extract 0 (min n b.size)

theorem copy_back {m : ByteArray} {d n : Nat} (fit : Fits m d n) (b : ByteArray) :
    let r := memoryWrite m d (copied b n)
    r.size = m.size ∧ mem r = copyBytes (bytes b) d n (mem m) := by
  have sz : (copied b n).size = min n b.size := by simp [copied, ByteArray.size_extract]
  have bound : Fits m d (copied b n).size := by unfold Fits at *; omega
  obtain ⟨a, w⟩ := write bound
  refine ⟨a, ?_⟩
  rw [w, sz]
  unfold copyBytes
  rw [length_bytes]
  funext i
  split
  · rw [asMem, mem_mod]
    unfold mem copied
    rw [bytes_extract, List.drop_zero, Nat.sub_zero, List.getD_eq_getElem?_getD,
      List.getElem?_take, ite_eq_left (by omega), List.getD_eq_getElem?_getD]
  · rfl

def status (child : Evm fork Meter) : U256 := if child.error.isNone then 1 else 0

private theorem resume_core {c child f : Evm fork Meter} {fee : Nat} {d n : U256}
    (h : resumeCall fork c fee d n child = .ok f) :
    core f = (c.pc+1, status child :: c.stack.val,
      memoryWrite c.memory d.toNat (copied child.output n.toNat),
      c.running, c.error, c.validJumpDestinations, c.code, c.message) := by
  cases hs : child.error.isNone <;>
    simp only [resumeCall, incorporateChild, hs, Bool.false_eq_true, ↓reduceIte,
      refillStateGas, pushWord, Stack.push, bindDif, bindOk, bindErr, Pure.pure,
      Except.pure] at h <;> split at h <;> cases h <;> simp only [status, hs] <;> rfl

def Args.input (a : Args) (e : Evm fork Meter) (ch : Chain) : Call :=
  ⟨fun i => if i < a.len.toNat then mem e.memory (a.src.toNat+i) % 256 else 0,
    a.len.toNat, 0, ch⟩

def Args.after (a : Args) (e child : Evm fork Meter) : Machine :=
  ⟨e.pc+1, (status child).toNat :: a.rest.map BitVec.toNat,
   copyBytes (bytes child.output) a.dst.toNat a.cap.toNat (mem e.memory)⟩

variable {a : Args} {e c child f : Evm fork Meter} {msg : Message fork} {resume : Resume fork Meter}

theorem input_eq (h : StateRel (view e) e) (p : Prepared e c msg resume a) :
    bytes msg.data = bytesAt (mem e.memory) a.src.toNat a.len.toNat := by
  have hc := p.caller
  simp only [core, Prod.mk.injEq] at hc
  have fit := (growth e.memory [(a.src,a.len),(a.dst,a.cap)] h.aligned).2
    (a.src,a.len) (by simp)
  rw [p.input, hc.2.2.1, slice fit, mem_grow]

theorem input_matches {cd : Call} (h : StateRel (view e) e) (env : Inputs cd e)
    (p : Prepared e c msg resume a) :
    Inputs (a.input e cd.chain) (initial c msg) := by
  have eq := input_eq h p
  refine ⟨?_, ?_, ?_, env.hash⟩
  · funext i
    change (if i < a.len.toNat then _ else _) = mem msg.data i
    conv => rhs; rw [mem, eq, List.getD_eq_getElem?_getD, get_at]
    split <;> rfl
  · change a.len.toNat = msg.data.size
    rw [← length_bytes, eq, len_at]
  · change 0 = msg.value.toNat
    rw [p.zero]; rfl

theorem resume_sim (h : StateRel (view e) e) (p : Prepared e c msg resume a)
    (back : resume child = .ok f) :
    StateRel (a.after e child) f ∧ f.code = e.code ∧ f.message = e.message := by
  obtain ⟨fee,eq⟩ := p.back
  rw [eq] at back
  have hf := resume_core back
  have hc := p.caller
  simp only [core, Prod.mk.injEq] at hc
  obtain ⟨pc,stack,mm,run,err,flags,code,msg⟩ := hc
  simp only [core, Prod.mk.injEq, pc,stack,mm,run,err,flags,code,msg] at hf
  obtain ⟨pc',stack',mm',run',err',flags',code',msg'⟩ := hf
  have hg := growth e.memory [(a.src,a.len),(a.dst,a.cap)] h.aligned
  obtain ⟨sz,wr⟩ := copy_back (hg.2 (a.dst,a.cap) (by simp)) child.output
  refine ⟨⟨?_,run'.trans h.running,err'.trans h.clean,?_,?_⟩,code',msg'⟩
  · simp only [Args.after, view, pc', stack', List.map_cons, mm', wr, mem_grow]
  · rw [mm', sz]; exact hg.1
  · rw [flags',code',h.flags]

theorem resume_effects (hc : callStep .staticcall e = .ok (.child c msg resume))
    (p : Prepared e c msg resume a) (back : resume child = .ok f)
    (safe : effects child = effects (initial c msg)) :
    effects f = effects e ∧ f.returnData = child.output := by
  obtain ⟨fee,rfl⟩ := p.back
  rw [← (prepare_effects hc).2]
  cases he : child.error.isNone <;>
    simp only [resumeCall, incorporateChild, he, Bool.false_eq_true, ↓reduceIte,
      refillStateGas, pushWord, Stack.push, bindDif, bindOk, bindErr, Pure.pure,
      Except.pure] at back <;> split at back <;> cases back
  · simp only [effects, Prod.mk.injEq] at safe
    exact ⟨Prod.ext safe.1 (Prod.ext safe.2.1 (Prod.ext safe.2.2.1
      (Prod.ext safe.2.2.2.1 (Prod.ext safe.2.2.2.2.1 rfl)))),rfl⟩
  simp only [effects, Prod.mk.injEq] at safe
  obtain ⟨hp,hs,hc,ht,ha,hl⟩ := safe
  change child.substate.logs = #[] at hl
  simp only [effects,advance,hp,hs,hc,ht,ha,hl,Array.append_empty]
  exact ⟨rfl,trivial⟩

theorem called_stack {r : EthLib.Execution.Evm.StepResult fork Meter} (h : callStep .staticcall e = .ok r) :
    ∃ a : Args, e.stack.val = a.stack := by
  rw [callStep_eq] at h
  obtain ⟨_,pop,-⟩ := bind_ok_iff.mp h
  rcases e with ⟨p,⟨_|⟨g,_|⟨x,_|⟨a1,_|⟨a2,_|⟨a3,_|⟨a4,st⟩⟩⟩⟩⟩⟩,hs⟩,m,k,j,l,r,msg,o,t,a,u,z⟩
  all_goals cases pop
  exact ⟨⟨g,x,a1,a2,a3,a4,st⟩,rfl⟩

theorem failed_resume (p : Prepared e c msg resume a) (back : resume child = .ok f)
    (failed : child.error ≠ none) : f.stack.val.head? = some 0 := by
  obtain ⟨fee,eq⟩ := p.back
  rw [eq] at back
  have hf := resume_core back
  simp only [core, Prod.mk.injEq] at hf
  rw [hf.2.1]
  cases he : child.error with
  | none => contradiction
  | some => simp [status, he]

private theorem skipped {g r : Nat}
    (h : (StepResult.next <$> skipCall c g r) = .ok (.next f)) :
    f.stack.val.head? = some 0 := by
  simp only [skipCall, pushWord, Stack.push, bindDif, bindOk, bindErr, Pure.pure,
    Except.pure] at h
  split at h <;> cases h
  rfl

-- A call returning directly either halted during charging or pushed zero.
theorem direct_call (h : callStep .staticcall e = .ok (.next f)) :
    (f.running = false ∧ f.error ≠ none) ∨ f.stack.val.head? = some 0 := by
  rw [callStep_eq] at h
  obtain ⟨⟨call,e1⟩, -, h⟩ := bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨_,bad⟩
  case inr => cases bad; exact .inl ⟨rfl, by simp [exceptionalHalt]⟩
  obtain ⟨⟨callee,e2⟩, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨_,bad⟩
  case inr => cases bad; exact .inl ⟨rfl, by simp [exceptionalHalt]⟩
  obtain ⟨⟨grant,e3⟩, -, h⟩ := bind_ok_iff.mp h
  unfold finishCall finishCallUsing at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · exact .inr (skipped h)
  unfold genericCall at h
  split at h
  · exact .inr (skipped h)
  cases h

end Osaka
