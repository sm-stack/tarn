/- Local stateful instruction effects after successful payment. Exceptional
   exits and complete executions are handled in StateRun. -/
import Bridge.World

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm Tarn.Tx GasCosts
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

abbrev state (e : Evm fork Meter) (s : Own) : EVM.State := EVM.frame (view e) s (bytes e.returnData)

/-- For a concrete frame, which nothing then has to unfold. -/
theorem Rel.here {cd : TxCall} {e : Evm fork Meter} {s : Own} (base : StateRel (view e) e) (env : Env cd e)
    (world : World e.message.currentTarget s e.state e.substate) : Rel cd (state e s) e :=
  ⟨base,env,world,rfl⟩

/-- The instruction where the frame stands. A PUSH takes more than one byte
    and is not one of these. -/
abbrev Fetches (e : Evm fork Meter) (op : EVM.Instr) : Prop :=
  EVM.fetch (bytes e.code) e.pc = some (op,e.pc+1)

theorem steps {cd : TxCall} {e : Evm fork Meter} {s : Own} {op : EVM.Instr} (h : Fetches e op) :
    EVM.step cd (bytes e.code) (state e s) = EVM.execute cd (bytes e.code) (state e s) (e.pc+1) op := by
  rw [EVM.step,show EVM.fetch (bytes e.code) (state e s).pc = _ from h]

def Advances (cd : TxCall) (e f : Evm fork Meter) (action : EVM.Action) : Prop :=
  ∃ s, action = .next (state f s) ∧ Rel cd (state f s) f ∧ f.code = e.code ∧ f.message = e.message

def Exceptional (f : Evm fork Meter) := ∃ prior : Evm fork Meter, ∃ err, f = exceptionalHalt prior err

theorem Exceptional.failed {f : Evm fork Meter} (h : Exceptional f) : f.error ≠ none := by
  obtain ⟨_,_,rfl⟩ := h
  intro eq; cases eq

def Local (op : EVM.Instr) (run : Evm fork Meter → Except EvmError (Evm fork Meter)) :=
  ∀ {cd : TxCall} {e f : Evm fork Meter} {s : Own}, Rel cd (state e s) e → run e = .ok f →
    (op = .sstore → ¬ Exceptional f) →
      Advances cd e f (EVM.execute cd (bytes e.code) (state e s) (e.pc+1) op)

theorem signextend_eq (b x : U256) : (signextend b x).toNat = EVM.signextendW b.toNat x.toNat := by
  unfold signextend EVM.signextendW
  have top : x.toNat < 2^256 := x.isLt
  by_cases last : 31 ≤ b.toNat
  · rw [ite_eq_right (Nat.not_lt.mpr last),show x.toNat % W = x.toNat from Nat.mod_eq_of_lt top]
    split
    · rfl
    have eq : b.toNat = 31 := by omega
    simp only [eq,Nat.mod_eq_of_lt top]
    split <;> rw [BitVec.toNat_ofNat] <;> omega
  have small : b.toNat < 31 := by omega
  rw [ite_eq_right (show ¬ b.toNat > 31 by omega),ite_eq_left small]
  dsimp only
  rw [show 8*(b.toNat+1) = 8*b.toNat+8 by omega,show 8*b.toNat+8-1 = 8*b.toNat+7 from rfl]
  have fits : 2^(8*b.toNat+8) ≤ 2^256 := Nat.pow_le_pow_right (by decide) (by omega)
  have below := Nat.mod_lt x.toNat (Nat.two_pow_pos (8*b.toNat+8))
  by_cases sign : 2^(8*b.toNat+7) ≤ x.toNat % 2^(8*b.toNat+8)
  · rw [ite_eq_right (Nat.not_lt.mpr sign),ite_eq_left sign,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [ite_eq_left (Nat.not_le.mp sign),ite_eq_right sign,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

/-- SIGNEXTEND, which the stock decoder does not have. -/
theorem signextend_step : Local (fork := fork)
    (Meter := Meter) .signextend (binaryOp OPCODE_SIGNEXTEND signextend) := by
  intro cd e f s h hr _
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,st⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  simp only [binaryOp, popWord, Stack.pop, chargeGas, pushWord, Stack.push,
    bindIf, bindDif, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  refine ⟨s, ?_, ⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
    h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
  simp only [state, EVM.frame, view, EVM.execute, advance, List.map_cons, signextend_eq]

theorem caller_step : Local (fork := fork)
    (Meter := Meter) .caller (readFrame OPCODE_CALLER fun e => e.message.caller.toU256) := by
  intro cd e f s h hr _
  rcases e with ⟨p, ⟨st, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  simp only [readFrame, chargeGas, bindIf, bindOk, bindErr,
    Pure.pure, Except.pure, pushWord, Stack.push, bindDif] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  refine ⟨s, ?_, ⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
    h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
  have eq : cd.sender = _ := (Nat.mod_mod _ _).symm.trans h.env.sender
  dsimp only at eq
  simp only [state, EVM.frame, view, EVM.execute, advance, eq]
  <;> rfl

theorem address_step : Local (fork := fork)
    (Meter := Meter) .address (readFrame OPCODE_ADDRESS fun e => e.message.currentTarget.toU256) := by
  intro cd e f s h hr _
  rcases e with ⟨p, ⟨st, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  simp only [readFrame, chargeGas, bindIf, bindOk, bindErr,
    Pure.pure, Except.pure, pushWord, Stack.push, bindDif] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  refine ⟨s, ?_, ⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
    h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
  have eq := h.env.self
  dsimp only at eq
  simp only [state, EVM.frame, view, EVM.execute, advance, eq]
  <;> rfl

theorem sload_step : Local (fork := fork) (Meter := Meter) .sload sloadStep := by
  intro cd e f s h hr _
  rcases e with ⟨p, ⟨_|⟨x,st⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  simp only [sloadStep, chargeGas, bindIf, bindOk, bindErr,
    Pure.pure, Except.pure, popWord, Stack.pop, pushWord, Stack.push, bindDif,
    accessStorageKey, Late.berlin, ↓reduceIte] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  refine ⟨s, ?_, ⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
    h.env.move rfl,⟨h.world.slot,h.world.temp,h.world.balance,h.world.logs⟩,rfl⟩,rfl,rfl⟩
  have eq := h.world.slot x
  dsimp only [state,EVM.frame] at eq
  simp only [state, EVM.frame, view, EVM.execute, advance, List.map_cons, eq]
  <;> rfl

theorem tload_step : Local (fork := fork) (Meter := Meter) .tload tloadStep := by
  intro cd e f s h hr _
  rcases e with ⟨p, ⟨_|⟨x,st⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  simp only [tloadStep, chargeGas, bindIf, bindOk, bindErr,
    Pure.pure, Except.pure, popWord, Stack.pop, pushWord, Stack.push, bindDif] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  refine ⟨s, ?_, ⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
    h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
  have eq := h.world.temp x
  dsimp only [state,EVM.frame] at eq
  simp only [state, EVM.frame, view, EVM.execute, advance, List.map_cons, eq]
  <;> rfl

theorem tstore_step : Local (fork := fork) (Meter := Meter) .tstore tstoreStep := by
  intro cd e f s h hr _
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,st⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  simp only [tstoreStep, chargeGas, bindIf, bindOk, bindErr,
    Pure.pure, Except.pure, popWord, Stack.pop] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  refine ⟨s.tstore x.toNat y.toNat, ?_, ⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
    h.env.move rfl,h.world.tstore x y,rfl⟩,rfl,rfl⟩
  unfold EVM.execute
  simp only [state, EVM.frame, view, List.map_cons, h.env.static]
  split <;> first | contradiction | rfl

theorem sstore_step : Local (fork := fork) (Meter := Meter) .sstore sstoreStep := by
  intro cd e f s h hr clean
  obtain ⟨_,x,e₁,y,e₂,hx,hy,_,rest⟩ := sstoreStep_eq_ok hr
  rcases rest with ⟨e₄,e₅,t',gas,cost,live,write,rfl⟩ | ⟨err,_,rfl⟩
  · obtain ⟨_,_,hg⟩ := bind_ok_iff.mp gas
    obtain ⟨_,_,hc⟩ := bind_ok_iff.mp cost
    rcases e with ⟨p, ⟨_|⟨b,_|⟨c,st⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
    · cases hx
    · cases hx; cases hy
    cases hx; cases hy; cases hg; cases hc
    simp only [accessStorageKey,Late.berlin,ite_true] at live
    change msg.isStatic = false at live
    have stat := h.env.static.trans live
    simp only [advance, refillStateGas, recordStorageRead, accessStorageKey,
      Late.berlin, ↓reduceIte] at write ⊢
    cases hw : (a.recordStorageRead msg.currentTarget (U256.toBeBytes x)).setStorage
        msg.currentTarget (U256.toBeBytes x) y with
    | error => rw [hw] at write; cases write
    | ok tx =>
      rw [hw] at write; cases write
      have w : World msg.currentTarget s (a.recordStorageRead msg.currentTarget (U256.toBeBytes x)) u :=
        ⟨h.world.slot,h.world.temp,h.world.balance,h.world.logs⟩
      refine ⟨s.sstore x.toNat y.toNat, ?_, ⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
        h.env.move rfl,?_,rfl⟩,rfl,rfl⟩
      · simp only [state, EVM.frame, view, List.map_cons, EVM.execute, stat, Bool.false_eq_true, ite_false]
      · have wp := w.sstore x y hw
        exact ⟨wp.slot,wp.temp,wp.balance,wp.logs⟩
  · exact False.elim (clean rfl ⟨_,err,rfl⟩)

private theorem topics {e f : Evm fork Meter} {ts : List Hash32} {n : Nat}
    (h : popTopics e n = .ok (ts,f)) :
    ∃ l : List U256, splitN n (e.stack.val.map BitVec.toNat) =
      some (l.map BitVec.toNat, f.stack.val.map BitVec.toNat) ∧
      ts = l.map U256.toBeBytes ∧ f = {e with stack := f.stack} := by
  induction n generalizing e ts with
  | zero => cases h; exact ⟨[],rfl,rfl,rfl⟩
  | succ n ih =>
    rcases e with ⟨p, ⟨_|⟨x,st⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
    · cases h
    rw [popTopics] at h
    obtain ⟨⟨_,_⟩,hx,h⟩ := bind_ok_iff.mp h
    cases hx
    obtain ⟨⟨_,_⟩,ht,h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨l,sp,rfl,eq⟩ := ih ht
    dsimp only at sp
    exact ⟨x::l,by simp only [List.map_cons, splitN, sp],rfl,eq⟩

theorem log_step (n : Nat) : Local (fork := fork) (Meter := Meter) (.log n) (logStep n) := by
  intro cd e f s h hr _
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,st⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  simp only [logStep,popWord,Stack.pop,bindOk,Pure.pure,Except.pure] at hr
  obtain ⟨⟨ts,b⟩,ht,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨l,sp,rfl,eq⟩ := topics ht
  dsimp only at sp hr
  rw [EVM.splitN_eq] at sp
  split at sp
  case isFalse => cases sp
  rename_i le
  obtain ⟨took,left⟩ := Prod.mk.inj (Option.some.inj sp)
  rw [eq] at hr
  simp only [chargeGasAndMemory,chargeGas,bindIf,bindOk,bindErr,
    Pure.pure,Except.pure,asGrow] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr,asGrow] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  have hg := growth m [(x,y)] h.base.aligned
  have data := slice (hg.2 (x,y) (by simp))
  rw [mem_grow] at data
  have stat := h.env.static
  dsimp only at stat
  refine ⟨s.emit ⟨l.map BitVec.toNat,bytesAt (mem m) x.toNat y.toNat⟩, ?_,
    ⟨⟨rfl,h.base.running,h.base.clean,hg.1,h.base.flags⟩,h.env.move rfl,
      ⟨h.world.slot,h.world.temp,h.world.balance,?_⟩,rfl⟩,rfl,rfl⟩
  · simp only [state,EVM.frame,view,EVM.execute,List.map_cons,ite_eq_left le,took,left,stat,advance,mem_grow]
    split <;> first | contradiction | rfl
  · have old := h.world.logs
    dsimp only [state,EVM.frame] at old
    unfold own at old ⊢
    simp [state,EVM.frame,Own.emit,advance,old,observed,emitted,data,Function.comp_def,List.filter_append]
    rfl

end Osaka.Tx
