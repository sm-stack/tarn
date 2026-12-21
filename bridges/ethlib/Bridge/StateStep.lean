/- Local stateful instruction effects after successful payment. Exceptional
   exits and complete executions are handled in StateRun. -/
import Bridge.World

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm Tarn.Tx GasCosts
open Tarn hiding Address U256 Bytes32

abbrev state (e : Frame) (s : Own) : Tarn.Tx.State := ⟨view e,s,bytes e.returnData⟩

def Advances (cd : TxCall) (e f : Frame) (action : Action) : Prop :=
  ∃ s, action = .next (state f s) ∧ Rel cd (state f s) f ∧ f.code = e.code ∧ f.message = e.message

def Exceptional (f : Frame) := ∃ prior : Frame, ∃ err, f = exceptionalHalt prior err

theorem Exceptional.failed {f : Frame} (h : Exceptional f) : f.error ≠ none := by
  obtain ⟨_,_,rfl⟩ := h
  intro eq; cases eq

def Local (op : Tarn.Tx.Op) (run : Frame → Except EvmError Frame) :=
  ∀ {cd : TxCall} {e f : Frame} {s : Own}, Rel cd (state e s) e → run e = .ok f →
    (op = .retSize → e.returnData.size < W) → (op = .sstore → ¬ Exceptional f) →
      Advances cd e f (Tarn.Tx.execute cd (bytes e.code) (state e s) (e.pc+1) op)

theorem caller_step : Local .caller (readFrame OPCODE_CALLER fun e => e.message.caller.toU256) := by
  intro cd e f s h hr _ _
  rcases e with ⟨p, ⟨st, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  simp only [readFrame, chargeGas, GasMeter.charge, bindIf, bindOk, bindErr,
    Pure.pure, Except.pure, pushWord, Stack.push, bindDif] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  refine ⟨s, ?_, ⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
    h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
  have eq := h.env.sender
  dsimp only at eq
  simp only [state, view, Tarn.Tx.execute, advance, eq]
  <;> rfl

theorem address_step : Local .address (readFrame OPCODE_ADDRESS fun e => e.message.currentTarget.toU256) := by
  intro cd e f s h hr _ _
  rcases e with ⟨p, ⟨st, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  simp only [readFrame, chargeGas, GasMeter.charge, bindIf, bindOk, bindErr,
    Pure.pure, Except.pure, pushWord, Stack.push, bindDif] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  refine ⟨s, ?_, ⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
    h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
  have eq := h.env.self
  dsimp only at eq
  simp only [state, view, Tarn.Tx.execute, advance, eq]
  <;> rfl

theorem sload_step : Local .sload sloadStep := by
  intro cd e f s h hr _ _
  rcases e with ⟨p, ⟨_|⟨x,st⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  simp only [sloadStep, chargeGas, GasMeter.charge, bindIf, bindOk, bindErr,
    Pure.pure, Except.pure, popWord, Stack.pop, pushWord, Stack.push, bindDif,
    accessStorageKey, show Fork.fusaka ≥ .berlin by decide, ↓reduceIte] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  refine ⟨s, ?_, ⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
    h.env.move rfl,⟨h.world.slot,h.world.temp,h.world.balance,h.world.logs⟩,rfl⟩,rfl,rfl⟩
  have eq := h.world.slot x
  dsimp only at eq
  simp only [state, view, Tarn.Tx.execute, advance, List.map_cons, eq]
  <;> rfl

theorem tload_step : Local .tload tloadStep := by
  intro cd e f s h hr _ _
  rcases e with ⟨p, ⟨_|⟨x,st⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  simp only [tloadStep, chargeGas, GasMeter.charge, bindIf, bindOk, bindErr,
    Pure.pure, Except.pure, popWord, Stack.pop, pushWord, Stack.push, bindDif] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  refine ⟨s, ?_, ⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
    h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
  have eq := h.world.temp x
  dsimp only at eq
  simp only [state, view, Tarn.Tx.execute, advance, List.map_cons, eq]
  <;> rfl

theorem tstore_step : Local .tstore tstoreStep := by
  intro cd e f s h hr _ _
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,st⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  simp only [tstoreStep, chargeGas, GasMeter.charge, bindIf, bindOk, bindErr,
    Pure.pure, Except.pure, popWord, Stack.pop] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  refine ⟨s.tstore x.toNat y.toNat, ?_, ⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
    h.env.move rfl,h.world.tstore x y,rfl⟩,rfl,rfl⟩
  unfold Tarn.Tx.execute protect
  simp only [state, view, List.map_cons, h.env.static]
  split <;> first | contradiction | rfl

theorem sstore_step : Local .sstore sstoreStep := by
  intro cd e f s h hr _ clean
  obtain ⟨_,x,e₁,y,e₂,hx,hy,_,rest⟩ := sstoreStep_eq_ok hr
  rcases rest with ⟨e₄,e₅,t',gas,cost,live,write,rfl⟩ | ⟨err,_,rfl⟩
  · obtain ⟨_,_,hg⟩ := bind_ok_iff.mp gas
    obtain ⟨_,_,hc⟩ := bind_ok_iff.mp cost
    rcases e with ⟨p, ⟨_|⟨b,_|⟨c,st⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
    · cases hx
    · cases hx; cases hy
    cases hx; cases hy; cases hg; cases hc
    change msg.isStatic = false at live
    have stat := h.env.static.trans live
    simp only [advance, refillStateGas, recordStorageRead, accessStorageKey,
      show Fork.fusaka ≥ .berlin by decide, ↓reduceIte] at write ⊢
    cases hw : (a.recordStorageRead msg.currentTarget (U256.toBeBytes x)).setStorage
        msg.currentTarget (U256.toBeBytes x) y with
    | error => rw [hw] at write; cases write
    | ok tx =>
      rw [hw] at write; cases write
      have w : World msg.currentTarget s (a.recordStorageRead msg.currentTarget (U256.toBeBytes x)) u :=
        ⟨h.world.slot,h.world.temp,h.world.balance,h.world.logs⟩
      refine ⟨s.sstore x.toNat y.toNat, ?_, ⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
        h.env.move rfl,?_,rfl⟩,rfl,rfl⟩
      · simp only [state, view, List.map_cons, Tarn.Tx.execute, protect, stat, Bool.false_eq_true, ite_false]
      · have wp := w.sstore x y hw
        exact ⟨wp.slot,wp.temp,wp.balance,wp.logs⟩
  · exact False.elim (clean rfl ⟨_,err,rfl⟩)

private theorem topics {e f : Frame} {ts : List Hash32} {n : Nat}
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

theorem log_step (n : Nat) : Local (.log n) (logStep n) := by
  intro cd e f s h hr _ _
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,st⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  simp only [logStep,popWord,Stack.pop,bindOk,Pure.pure,Except.pure] at hr
  obtain ⟨⟨ts,b⟩,ht,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨l,sp,rfl,eq⟩ := topics ht
  dsimp only at sp hr
  rw [eq] at hr
  simp only [chargeGasAndMemory,chargeGas,GasMeter.charge,bindIf,bindOk,bindErr,
    Pure.pure,Except.pure,asGrow] at hr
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
  · simp only [state,view,Tarn.Tx.execute,List.map_cons,sp,protect,stat,advance,mem_grow]
    split <;> first | contradiction | rfl
  · have old := h.world.logs
    dsimp only [state] at old
    simp [Own.emit,advance,old,observed,emitted,data,Function.comp_def]

end Osaka.Tx
