/- CREATE and CREATE2 as EthLib starts and ends them, for any gas, value and
   initcode. What the initcode does in between is a run of its own. How much
   gas it gets is not stated, since the Tx model asks for the answer. -/
import Bridge.Isolate
import Tarn.Proof.WordBounds

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

/-- An address is a word below 2^160. -/
theorem address_low (a : Address) : a.toU256.toNat < 2^160 := by
  have bytes_ : ∀ b ∈ a.toList.map UInt8.toNat, b < 256 := by
    intro b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
    exact x.toNat_lt
  have low := Kernel.beNat_lt _ 0 0 bytes_ (by decide)
  rw [show (a.toList.map UInt8.toNat).length = 20 by simp] at low
  unfold Address.toU256
  rw [BitVec.toNat_ofNat,ofBE_eq,Nat.mod_eq_of_lt (Nat.lt_trans low (by decide))]
  exact low

/-- What a creation pops. Only CREATE2 has a salt. -/
structure Making where
  value : U256
  start : U256
  size : U256
  salt : Option U256
  rest : List U256

def Making.stack (o : Making) : List U256 := o.value :: o.start :: o.size :: (o.salt.toList ++ o.rest)

/-- `p` is `t` with the nonce of `a` one higher. -/
def Counts (fork : Fork) (a : Address) (t p : TransactionState) : Prop :=
  ∃ q, world q = world t ∧ q.incrementNonce fork a = .ok p

/-- `b` reads the same but for its nonce. -/
structure Kept (b : Address) (t p : TransactionState) : Prop extends Unmoved b t p where
  occupied : Occupied b p
  balance : (p.getAccount b).balance = (t.getAccount b).balance

theorem Kept.of_world {b : Address} {t p : TransactionState} (h : world p = world t) (o : Occupied b t) :
    Kept b t p := ⟨.of_world h,o.of_world h,by rw [same_account h]⟩

theorem Kept.then {b : Address} {t p q : TransactionState} (h : Kept b t p) (same : world q = world p) :
    Kept b t q :=
  ⟨h.toUnmoved.trans (.of_world same),h.occupied.of_world same,by rw [same_account same]; exact h.balance⟩

theorem Counts.kept {a b : Address} {t p : TransactionState} (h : Counts fork a t p) (o : Occupied b t) :
    Kept b t p := by
  obtain ⟨q,same,h⟩ := h
  have first : Unmoved b t q := .of_world same
  obtain ⟨o',un⟩ := (nonce_shift h).2 (o.of_world same)
  refine ⟨first.trans un,o',?_⟩
  by_cases ne : b = a
  · subst ne
    rw [changed (f := fun x => .ok {x with nonce := x.nonce + 1}) rfl (.inl (Nat.succ_ne_zero _)) h,
      same_account same]
  · rw [(modified_other ne h).2.1,same_account same]

/-- The message of a creation by the frame `e`, which waits as `c`. -/
structure Starts (e c : Evm fork Meter) (msg : Message fork) (resume : Resume fork Meter) (o : Making) : Prop where
  stack : e.stack.val = o.stack
  caller : core c = (e.pc,o.rest,grow e.memory [(o.start,o.size)],e.running,e.error,
    e.validJumpDestinations,e.code,e.message)
  mute : Mute e c
  logs : c.substate.logs = e.substate.logs
  state : Counts fork e.message.currentTarget e.state c.state
  dynamic : e.message.isStatic = false
  code : msg.code = memoryReadBytes c.memory o.start.toNat o.size.toNat
  small : msg.code.size ≤ maxInitCodeSize fork
  data : msg.data = .empty
  plain : msg.codeAddress = none
  value : msg.value = o.value
  target : msg.target = none
  sender : msg.caller = e.message.currentTarget
  transfers : msg.shouldTransferValue = true
  calm : msg.isStatic = false
  free : ¬ Occupied msg.currentTarget e.state
  /-- The address follows from the sender with its nonce, or with the salt
      and the initcode. -/
  place : creationAddress e.message.currentTarget (e.state.getAccount e.message.currentTarget).nonce
    o.salt msg.code = .ok msg.currentTarget
  back : ∃ fee, resume = resumeCreate fork c fee msg.currentTarget

/-- A creation that starts no initcode. It pushes zero and empties the
    return buffer. At an address in use the nonce has still grown. -/
structure Unmade (e f : Evm fork Meter) (o : Making) : Prop where
  stack : e.stack.val = o.stack
  after : core f = (e.pc+1,0 :: o.rest,grow e.memory [(o.start,o.size)],e.running,e.error,
    e.validJumpDestinations,e.code,e.message)
  mute : Mute e f
  logs : f.substate.logs = e.substate.logs
  empty : f.returnData = .empty
  dynamic : e.message.isStatic = false
  small : (memoryReadBytes f.memory o.start.toNat o.size.toNat).size ≤ maxInitCodeSize fork
  why : world f.state = world e.state ∧
      ((e.state.getAccount e.message.currentTarget).balance < o.value ∨
        (e.state.getAccount e.message.currentTarget).nonce = MAX_NONCE ∨
        e.message.depth + 1 > STACK_DEPTH_LIMIT) ∨
    Counts fork e.message.currentTarget e.state f.state ∧ ∃ a, Occupied a e.state ∧
      creationAddress e.message.currentTarget (e.state.getAccount e.message.currentTarget).nonce o.salt
        (memoryReadBytes f.memory o.start.toNat o.size.toNat) = .ok a

private def outline (e : Evm fork Meter) :=
  (e.pc,e.memory,e.running,e.error,e.validJumpDestinations,e.code,e.message)

private theorem pop_outline {e f : Evm fork Meter} {x : U256} (h : popWord e = .ok (x,f)) :
    e.stack.val = x :: f.stack.val ∧ outline f = outline e := by
  rcases e with ⟨p,⟨st,hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  rcases st with _|⟨y,st⟩ <;> cases h
  exact ⟨rfl,rfl⟩

private theorem salt_outline {two : Bool} {e f : Evm fork Meter} {x : Option U256}
    (h : popSalt two e = .ok (x,f)) :
    e.stack.val = x.toList ++ f.stack.val ∧ x.isSome = two ∧ outline f = outline e ∧ Held e f := by
  unfold popSalt at h
  split at h
  · rename_i eq
    obtain ⟨⟨_,_⟩,h1,h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨st,out⟩ := pop_outline h1
    exact ⟨st,eq.symm,out,popped h1⟩
  · rename_i eq
    cases h
    exact ⟨rfl,by simpa using eq,rfl,.refl⟩

private theorem grown_core {e f : Evm fork Meter} {n : Nat} {rs} (h : chargeGasAndMemory e n rs = .ok f) :
    core f = (e.pc,e.stack.val,grow e.memory rs,e.running,e.error,e.validJumpDestinations,e.code,
      e.message) := by
  obtain ⟨_,h1,h⟩ := bind_ok_iff.mp h
  obtain ⟨_,_,h1⟩ := bind_ok_iff.mp h1
  cases h1; cases h; rfl

private theorem charged_core {e f : Evm fork Meter} {n : Nat} (h : chargeGas e n = .ok f) :
    core f = core e ∧ f.returnData = e.returnData := by
  obtain ⟨_,_,h⟩ := bind_ok_iff.mp h; cases h; exact ⟨rfl,rfl⟩
private theorem state_charged_core {e f : Evm fork Meter} {n : Nat} (h : chargeStateGas e n = .ok f) :
    core f = core e ∧ f.returnData = e.returnData := by
  obtain ⟨_,_,h⟩ := bind_ok_iff.mp h; cases h; exact ⟨rfl,rfl⟩
private theorem accessed_core {e : Evm fork Meter} {x : Address} :
    core (recordAccountRead (accessAddress e x).2 x) = core e ∧
      (recordAccountRead (accessAddress e x).2 x).returnData = e.returnData := by
  unfold accessAddress; split <;> exact ⟨rfl,rfl⟩
private theorem pushed_core {e f : Evm fork Meter} {x : U256} (h : pushWord e x = .ok f) :
    core f = (e.pc,x :: e.stack.val,e.memory,e.running,e.error,e.validJumpDestinations,e.code,
      e.message) ∧ f.returnData = e.returnData ∧ f.state = e.state := by
  simp only [pushWord,Stack.push,bindDif,bindOk,bindErr,Pure.pure,Except.pure] at h
  split at h <;> cases h
  exact ⟨rfl,rfl,rfl⟩

/-- A creation step either halts the frame, starts no initcode, or sends a
    message. -/
theorem make_cases {two : Bool} {e : Evm fork Meter} {r : StepResult fork Meter} (h : createStep two e = .ok r) :
    (∃ f, r = .next f ∧ f.running = false ∧ f.error ≠ none) ∨
    (∃ f o, r = .next f ∧ Unmade e f o ∧ o.salt.isSome = two) ∨
    (∃ c msg k o, r = .child c msg k ∧ Starts e c msg k o ∧ o.salt.isSome = two) := by
  obtain ⟨value,off,size,salt,e1,e2,e3,e4,w,_,h1,h2,h3,h4,h5,h⟩ := createStepUsing_steps h
  obtain ⟨s1,o1⟩ := pop_outline h1
  obtain ⟨s2,o2⟩ := pop_outline h2
  obtain ⟨s3,o3⟩ := pop_outline h3
  obtain ⟨s4,salted,o4,held4⟩ := salt_outline h4
  have cw := grown_core h5
  have start := (((popped h1).trans (popped h2)).trans (popped h3)).trans (held4.trans (grown h5))
  have out := ((o4.trans o3).trans o2).trans o1
  simp only [outline,Prod.mk.injEq] at out
  obtain ⟨hp,hm,hr,hz,hj,hk,hg⟩ := out
  rw [hp,hm,hr,hz,hj,hk,hg] at cw
  have stack : e.stack.val = (⟨value,off,size,salt,e4.stack.val⟩ : Making).stack := by
    rw [s1,s2,s3,s4]; rfl
  obtain ⟨small,live,h⟩ := genericCreateUsing_eq_ok h
  have small : (memoryReadBytes w.memory off.toNat size.toNat).size ≤ maxInitCodeSize fork := small Late.shapella
  clear h1 h2 h3 h4 h5 s1 s2 s3 s4 o1 o2 o3 o4 held4 hp hm hr hz hj hk hg
  rw [start.msg] at live
  unfold launchCreateUsing at h
  dsimp only at h
  have cleared : Held w (recordAccountRead {w with returnData := .empty} w.message.currentTarget) :=
    ⟨rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩
  have cv : core (recordAccountRead {w with returnData := .empty} w.message.currentTarget) = core w := rfl
  have rv : (recordAccountRead {w with returnData := .empty} w.message.currentTarget).returnData =
    .empty := rfl
  generalize recordAccountRead {w with returnData := .empty} w.message.currentTarget = v at h cleared cv rv
  have msg : w.message = e.message := start.msg
  have start := start.trans cleared
  have cv := cv.trans cw
  have mem : w.memory = grow e.memory [(off,size)] := congrArg (·.2.2.1) cw
  rw [mem] at h small
  rw [msg] at h
  have acc : v.state.getAccount e.message.currentTarget = e.state.getAccount e.message.currentTarget :=
    same_account start.state _
  rw [acc,start.msg] at h
  split at h
  · rename_i why
    right; left
    cases hs : skipCall v 0 0 with
    | error => rw [hs] at h; cases h
    | ok f =>
      rw [hs] at h; cases h
      obtain ⟨cf,held,empty⟩ := passed hs
      simp only [core,Prod.mk.injEq] at cv
      obtain ⟨hp,hs',hm,hr,hz,hj,hk,hg⟩ := cv
      rw [hp,hs',hm,hr,hz,hj,hk,hg] at cf
      have fm : f.memory = grow e.memory [(off,size)] := congrArg (·.2.2.1) cf
      have all := start.trans held
      exact ⟨f,⟨value,off,size,salt,e4.stack.val⟩,rfl,
        ⟨stack,cf,all.mute,all.logs,empty,live,by rw [fm]; exact small,.inl ⟨all.state,why⟩⟩,salted⟩
  obtain ⟨a,place,h⟩ := bind_ok_iff.mp h
  have start := (start.trans (accessed (x := a))).trans (touched (x := a))
  have cx := accessed_core (e := v) (x := a)
  generalize recordAccountRead (accessAddress v a).2 a = v' at h start cx
  rcases keepReads_eq_ok h with h | ⟨_,rfl⟩
  case inr => exact .inl ⟨_,rfl,rfl,by simp [exceptionalHalt]⟩
  obtain ⟨x,h6,h⟩ := bind_ok_iff.mp h
  obtain ⟨y,h7,h⟩ := bind_ok_iff.mp h
  obtain ⟨t,h8,h⟩ := bind_ok_iff.mp h
  have start := start.trans ((state_charged h6).trans (charged h7))
  obtain ⟨c7,r7⟩ := charged_core h7
  obtain ⟨c6,r6⟩ := state_charged_core h6
  have cy := (((c7.trans c6).trans cx.1).trans cv)
  have ry := (((r7.trans r6).trans cx.2).trans rv)
  have counts : Counts fork e.message.currentTarget e.state t := ⟨_,start.state,mapped h8⟩
  clear h6 h7 h8 c6 c7 r6 r7 cx
  simp only [core,Prod.mk.injEq] at cy
  obtain ⟨hp,hs',hm,hr,hz,hj,hk,hg⟩ := cy
  right
  split at h
  · rename_i free
    cases h
    refine .inr ⟨_,_,_,⟨value,off,size,salt,e4.stack.val⟩,rfl,
      ⟨stack,?_,start.mute,start.logs,counts,live,?_,small,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,place,⟨_,rfl⟩⟩,salted⟩
    · simp only [core,hp,hs',hm,hr,hz,hj,hk,hg]
    · dsimp only; rw [hm]
    · intro o
      have o := o.of_world start.state
      simp only [TransactionState.accountDeployable,Bool.and_eq_true,decide_eq_true_eq] at free
      rcases o with bad | bad
      · exact bad free.1
      · exact bad free.2
  · rename_i used
    obtain ⟨f,h9,h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨cf,rf,sf⟩ := pushed_core h9
    have last := pushed h9
    simp only [refillStateGas,core,Prod.mk.injEq,hp,hs',hm,hr,hz,hj,hk,hg] at cf
    obtain ⟨fp,fs,fm,fr,fz,fj,fk,fg⟩ := cf
    refine .inl ⟨_,⟨value,off,size,salt,e4.stack.val⟩,rfl,
      ⟨stack,?_,start.mute.trans last.mute,last.logs.trans start.logs,rf.trans ry,live,?_,
        .inr ⟨?_,a,?_,?_⟩⟩,salted⟩
    · simp only [core,advance,fp,fs,fm,fr,fz,fj,fk,fg]
    · simp only [advance,fm]; exact small
    · simp only [advance]; rw [sf]; exact counts
    · refine Occupied.of_world start.state.symm ?_
      simp only [TransactionState.accountDeployable,Bool.and_eq_true,decide_eq_true_eq,
        Decidable.not_and_iff_not_or_not] at used
      exact used
    · simp only [advance,fm]; exact place

/-- The frame after a creation whose initcode ended as `child`. -/
theorem remade {c child f : Evm fork Meter} {fee : Nat} {a : Address}
    (h : resumeCreate fork c fee a child = .ok f) :
    core f = (c.pc+1,(if child.error.isNone then a.toU256 else 0) :: c.stack.val,c.memory,
      c.running,c.error,c.validJumpDestinations,c.code,c.message) ∧
    f.returnData = (if child.error.isNone then .empty else child.output) ∧ f.state = child.state ∧
    (f.substate.logs = if child.error.isNone then c.substate.logs ++ child.substate.logs
      else c.substate.logs) ∧ f.output = c.output := by
  cases hs : child.error.isNone <;>
    simp only [resumeCreate,incorporateChild,hs,Bool.false_eq_true,↓reduceIte,refillStateGas,
      pushWord,Stack.push,bindDif,bindOk,bindErr,Pure.pure,Except.pure] at h <;>
    split at h <;> cases h <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- A creation from `e` to its next frame `f`, with the last frame of the
    initcode and the new address if one ran. -/
inductive Made (e f : Evm fork Meter) (o : Making) : Option (Address × Evm fork Meter) → Prop where
  | refused (hs : EthLib.Execution.Evm.step fork e = .ok (.next f)) (why : Unmade e f o) :
      Made e f o none
  | ran {c msg k child} (hs : EthLib.Execution.Evm.step fork e = .ok (.child c msg k))
      (starts : Starts e c msg k o) (body : ChildRun c msg child) (back : k child = .ok f) :
      Made e f o (some (msg.currentTarget,child))

/-- The word a creation pushes, and the return buffer. -/
def tells : Option (Address × Evm fork Meter) → Nat × List Nat
  | some (a,child) => if child.error.isNone then (a.toU256.toNat,[]) else (0,bytes child.output)
  | none => (0,[])

theorem Made.stack {e f : Evm fork Meter} {o : Making} {w} (g : Made e f o w) : e.stack.val = o.stack := by
  cases g with
  | refused _ why => exact why.stack
  | ran _ starts => exact starts.stack
theorem Made.dynamic {e f : Evm fork Meter} {o : Making} {w} (g : Made e f o w) : e.message.isStatic = false := by
  cases g with
  | refused _ why => exact why.dynamic
  | ran _ starts => exact starts.dynamic

/-- The initcode is what memory has, and within the limit of the fork. -/
theorem Made.small {e f : Evm fork Meter} {o : Making} {w} (h : StateRel (view e) e) (g : Made e f o w) :
    o.size.toNat ≤ maxInitCodeSize fork := by
  have grew := (growth e.memory [(o.start,o.size)] h.aligned).2 (o.start,o.size) (by simp)
  have len := congrArg List.length (slice grew)
  rw [length_bytes,len_at] at len
  cases g with
  | refused _ why =>
    have low := why.small
    rw [show f.memory = _ from congrArg (·.2.2.1) why.after] at low
    exact len ▸ low
  | @ran c _ _ _ _ starts =>
    have low := starts.small
    rw [starts.code,show c.memory = _ from congrArg (·.2.2.1) starts.caller] at low
    exact len ▸ low

/-- What runs is the bytes of the caller's memory. -/
theorem Starts.init {e c : Evm fork Meter} {msg : Message fork} {k : Resume fork Meter} {o : Making}
    (aligned : e.memory.size % 32 = 0)
    (g : Starts e c msg k o) : bytes msg.code = bytesAt (mem e.memory) o.start.toNat o.size.toNat := by
  have grew := (growth e.memory [(o.start,o.size)] aligned).2 (o.start,o.size) (by simp)
  rw [g.code,show c.memory = _ from congrArg (·.2.2.1) g.caller,slice grew,mem_grow]

theorem Starts.returns {e c : Evm fork Meter} {msg : Message fork} {k : Resume fork Meter} {o : Making}
    (g : Starts e c msg k o) :
    Returns c k := by
  intro child f h
  obtain ⟨_,rfl⟩ := g.back
  obtain ⟨hc,_,hs,hl,ho⟩ := remade h
  simp only [core,Prod.mk.injEq] at hc
  exact ⟨hs,hc.2.2.2.2.2.2.2,hc.2.2.2.2.2.2.1,hl,fun r => ⟨hc.2.2.2.1 ▸ r,ho⟩⟩

/-- The machine state after a creation, whatever became of the initcode. -/
theorem Made.machine {e f : Evm fork Meter} {o : Making} {w} (h : StateRel (view e) e) (g : Made e f o w) :
    StateRel ⟨e.pc+1,(tells w).1 :: o.rest.map BitVec.toNat,mem e.memory⟩ f ∧
    bytes f.returnData = (tells w).2 ∧ f.code = e.code ∧ f.message = e.message := by
  have grew := growth e.memory [(o.start,o.size)] h.aligned
  cases g with
  | refused _ why =>
    have hc := why.after
    simp only [core,Prod.mk.injEq] at hc
    obtain ⟨pc,stack,mm,run,err,flags,code,msg⟩ := hc
    refine ⟨⟨?_,run.trans h.running,err.trans h.clean,by rw [mm]; exact grew.1,by rw [flags,code,h.flags]⟩,
      by rw [why.empty]; rfl,code,msg⟩
    simp only [view,pc,stack,mm,mem_grow,tells,List.map_cons]
    rfl
  | @ran c msg k child hs starts body back =>
    obtain ⟨fee,rfl⟩ := starts.back
    obtain ⟨hf,ret,_⟩ := remade back
    have hc := starts.caller
    simp only [core,Prod.mk.injEq] at hc
    obtain ⟨pc,stack,mm,run,err,flags,code,msg⟩ := hc
    simp only [core,Prod.mk.injEq,pc,stack,mm,run,err,flags,code,msg] at hf
    obtain ⟨pc',stack',mm',run',err',flags',code',msg'⟩ := hf
    refine ⟨⟨?_,run'.trans h.running,err'.trans h.clean,by rw [mm']; exact grew.1,
      by rw [flags',code',h.flags]⟩,?_,code',msg'⟩
    · simp only [view,pc',stack',mm',mem_grow,List.map_cons,tells]
      by_cases ok : child.error.isNone = true <;> simp only [ok,ite_true,ite_false,Bool.false_eq_true] <;> rfl
    · rw [ret]
      by_cases ok : child.error.isNone = true <;>
        simp only [ok,ite_true,ite_false,Bool.false_eq_true,tells] <;> rfl

end Osaka.Tx
