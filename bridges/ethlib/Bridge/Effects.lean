import Bridge.Step

namespace Osaka
open EthLib.Base EthLib.Execution.Evm Tarn GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]
variable {cd : Call} {e : Evm fork Meter}

theorem asGrow (m : ByteArray) (rs) :
    memoryExtend m (extendMemory m.size rs).expandBy = grow m rs := rfl

theorem asMem (m : ByteArray) (i : Nat) : (bytes m).getD i 0 = mem m i := rfl

theorem zero_iff (x : U256) : x.toNat = 0 ↔ x = 0 := BitVec.toNat_inj (y := (0 : U256))

theorem pop_sim (h : StateRel (view e) e) :
    Sim cd e .pop 1 (popStep) := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨x,s⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  simp only [popStep, popWord, Stack.pop, chargeGas,
    bindIf, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  exact .next ⟨rfl,h.running,h.clean,h.aligned,h.flags⟩ rfl rfl

theorem jumpdest_sim (h : StateRel (view e) e) :
    Sim cd e .jumpdest 1 (jumpdestStep) := by
  intro f hr
  rcases e with ⟨p, ⟨s, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  simp only [jumpdestStep, chargeGas,
    bindIf, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  exact .next ⟨rfl,h.running,h.clean,h.aligned,h.flags⟩ rfl rfl

theorem callvalue_sim (h : StateRel (view e) e) (env : Inputs cd e) :
    Sim cd e .callvalue 1 (readFrame OPCODE_CALLVALUE fun e => e.message.value) := by
  intro f hr
  rcases e with ⟨p, ⟨s, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  simp only [readFrame, pushWord, Stack.push, bindDif, chargeGas,
    bindIf, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  refine .next ⟨?_,h.running,h.clean,h.aligned,h.flags⟩ rfl rfl
  simp only [view, advance, List.map_cons, env.value, W, Nat.mod_eq_of_lt msg.value.isLt]

theorem cdsize_sim (h : StateRel (view e) e) (env : Inputs cd e) :
    Sim cd e .cdsize 1 (readFrame OPCODE_CALLDATASIZE fun e => BitVec.ofNat 256 e.message.data.size) := by
  intro f hr
  rcases e with ⟨p, ⟨s, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  simp only [readFrame, pushWord, Stack.push, bindDif, chargeGas,
    bindIf, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  refine .next ⟨?_,h.running,h.clean,h.aligned,h.flags⟩ rfl rfl
  simp only [view, advance, List.map_cons, env.size, W, BitVec.toNat_ofNat]

theorem cdload_sim (h : StateRel (view e) e) (env : Inputs cd e) :
    Sim cd e .cdload 1 (calldataloadStep) := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨x,s⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  simp only [calldataloadStep, pushWord, Stack.push, bindDif, popWord, Stack.pop, chargeGas,
    bindIf, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  refine .next ⟨?_,h.running,h.clean,h.aligned,h.flags⟩ rfl rfl
  simp only [view, advance, List.map_cons, Call.word, env.data, load_eq]

theorem jump_sim (h : StateRel (view e) e) :
    Sim cd e .jump 1 (jumpStep) := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨x,s⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  simp only [jumpStep, popWord, Stack.pop, chargeGas,
    bindIf, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  all_goals
    have flags : j = validJumpDestinations k := h.flags
    simp only [view, execI, List.map_cons, dest_eq, ← flags]
    clear flags
    simp only [*, ↓reduceIte]
    exact .next ⟨rfl,h.running,h.clean,h.aligned,h.flags⟩ rfl rfl

theorem jumpi_sim (h : StateRel (view e) e) :
    Sim cd e .jumpi 1 (jumpiStep) := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,s⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  simp only [jumpiStep, popWord, Stack.pop, chargeGas,
    bindIf, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  all_goals
    have flags : j = validJumpDestinations k := h.flags
    simp only [view, execI, List.map_cons, dest_eq, ← flags, zero_iff]
    clear flags
    simp only [*, ↓reduceIte]
    exact .next ⟨rfl,h.running,h.clean,h.aligned,h.flags⟩ rfl rfl

theorem mload_sim (h : StateRel (view e) e) :
    Sim cd e .mload 1 (mloadStep) := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨x,s⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  simp only [mloadStep, chargeGasAndMemory, pushWord, Stack.push, bindDif, popWord, Stack.pop, chargeGas,
    bindIf, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  have hg := growth m [(x,32)] h.aligned
  have fit : Fits (grow m [(x,32)]) x.toNat 32 := hg.2 (x,32) (by simp)
  refine .next ⟨?_,h.running,h.clean,hg.1,h.flags⟩ rfl rfl
  simp only [view, List.map_cons, advance, asGrow, load_slice fit, mem_grow]

theorem mstore_sim (h : StateRel (view e) e) :
    Sim cd e .mstore 1 (mstoreStep) := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,s⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  simp only [mstoreStep, chargeGasAndMemory, popWord, Stack.pop, chargeGas,
    bindIf, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  have hg := growth m [(x,32)] h.aligned
  have fit : Fits (grow m [(x,32)]) x.toNat 32 := hg.2 (x,32) (by simp)
  obtain ⟨sz,wr⟩ := store_eq fit y
  refine .next ⟨?_,h.running,h.clean,sz.symm ▸ hg.1,h.flags⟩ rfl rfl
  simp only [view, advance, List.map_cons, asGrow, wr, mem_grow]

theorem mstore8_sim (h : StateRel (view e) e) :
    Sim cd e .mstore8 1 (mstore8Step) := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,s⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  simp only [mstore8Step, chargeGasAndMemory, popWord, Stack.pop, chargeGas,
    bindIf, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  have hg := growth m [(x,1)] h.aligned
  have fit : Fits (grow m [(x,1)]) x.toNat 1 := hg.2 (x,1) (by simp)
  obtain ⟨sz,wr⟩ := store8_eq fit y
  refine .next ⟨?_,h.running,h.clean,sz.symm ▸ hg.1,h.flags⟩ rfl rfl
  simp only [view, advance, List.map_cons, asGrow, wr, mem_grow]

theorem mcopy_sim (h : StateRel (view e) e) :
    Sim cd e .mcopy 1 (mcopyStep) := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,_|⟨w,s⟩⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  · cases hr
  simp only [mcopyStep, chargeGasAndMemory, popWord, Stack.pop, chargeGas,
    bindIf, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  have hg := growth m [(y,w),(x,w)] h.aligned
  obtain ⟨sz,wr⟩ := copy_eq (hg.2 (x,w) (by simp)) (slice (hg.2 (y,w) (by simp)))
  refine .next ⟨?_,h.running,h.clean,sz.symm ▸ hg.1,h.flags⟩ rfl rfl
  simp only [view, advance, List.map_cons, asGrow, wr, mem_grow]
  rfl

theorem codecopy_sim (h : StateRel (view e) e) :
    Sim cd e .codecopy 1 (fun e => copyToMemory OPCODE_CODECOPY_BASE e.code e) := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,_|⟨w,s⟩⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  · cases hr
  simp only [copyToMemory, chargeGasAndMemory, popWord, Stack.pop, chargeGas,
    bindIf, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  have hg := growth m [(x,w)] h.aligned
  have fit := hg.2 (x,w) (by simp)
  obtain ⟨sz,wr⟩ := copy_eq fit (padded k y.toNat w.toNat)
  refine .next ⟨?_,h.running,h.clean,sz.symm ▸ hg.1,h.flags⟩ rfl rfl
  simp only [view, advance, List.map_cons, asGrow, wr, mem_grow]
  unfold copyCode
  simp only [asMem, mem_mod]

theorem cdcopy_sim (h : StateRel (view e) e) (env : Inputs cd e) :
    Sim cd e .cdcopy 1 (fun e => copyToMemory OPCODE_CALLDATACOPY_BASE e.message.data e) := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,_|⟨w,s⟩⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  · cases hr
  simp only [copyToMemory, chargeGasAndMemory, popWord, Stack.pop, chargeGas,
    bindIf, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  have hg := growth m [(x,w)] h.aligned
  have fit := hg.2 (x,w) (by simp)
  obtain ⟨sz,wr⟩ := copy_eq fit (padded msg.data y.toNat w.toNat)
  refine .next ⟨?_,h.running,h.clean,sz.symm ▸ hg.1,h.flags⟩ rfl rfl
  simp only [view, advance, List.map_cons, asGrow, wr, mem_grow, env.data]
  unfold copyData
  simp only [mem_mod]

theorem keccak_sim (h : StateRel (view e) e) (env : Inputs cd e) :
    Sim cd e .keccak 1 (keccak256Step) := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,s⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  simp only [keccak256Step, chargeGasAndMemory, pushWord, Stack.push, bindDif, popWord, Stack.pop, chargeGas,
    bindIf, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  have hg := growth m [(x, y)] h.aligned
  have fit := hg.2 (x,y) (by simp)
  have hh := env.hash (b := memoryReadBytes (grow m [(x,y)]) x.toNat y.toNat)
  rw [slice fit, mem_grow] at hh
  refine .next ⟨?_,h.running,h.clean,hg.1,h.flags⟩ rfl rfl
  simp only [view, List.map_cons, advance, asGrow, hh, mem_grow]

theorem ret_sim (h : StateRel (view e) e) :
    Sim cd e .ret 1 (returnStep) := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,s⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  simp only [returnStep, haltWithOutput, chargeGasAndMemory, popWord, Stack.pop, chargeGas,
    bindIf, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  have hg := growth m [(x, y)] h.aligned
  have fit := hg.2 (x,y) (by simp)
  have eq := slice fit
  rw [mem_grow] at eq
  simp only [view, execI, List.map_cons]
  split
  · rename_i ha
    have hw := bytesAt_words (mem m) (y.toNat / 32) x.toNat
    rw [show 32 * (y.toNat / 32) = y.toNat by omega] at hw
    exact .done ⟨rfl,h.clean,eq.trans hw,fun _ _ => congrArg Outcome.returns (words_eq eq).symm⟩
  · have size := congrArg List.length eq
    rw [length_bytes,len_at] at size
    refine .done ⟨rfl,h.clean,eq,?_⟩
    intro _ aligned
    change (memoryReadBytes (grow m [(x,y)]) x.toNat y.toNat).size % 32 = 0 at aligned
    rw [size] at aligned
    contradiction

theorem revert_sim (h : StateRel (view e) e) :
    Sim cd e .revert 1 (revertStep) := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,s⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  simp only [revertStep, haltWithOutput, chargeGasAndMemory, popWord, Stack.pop, chargeGas,
    bindIf, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  have hg := growth m [(x, y)] h.aligned
  have fit := hg.2 (x,y) (by simp)
  have eq := slice fit
  rw [mem_grow] at eq
  simp only [view, execI, List.map_cons]
  exact .done ⟨rfl,rfl,eq,fun h => by cases h⟩


def Accounts (cd : Call) (e : Evm fork Meter) : Prop :=
  ∀ (v : U256) (b : ByteArray), e.stack.val.head? = some v →
    accountCode (recordAccountRead e (toAddressMasked v)) (toAddressMasked v) = .ok b →
    cd.chain.codeAt (v.toNat % 2^160) = bytes b

theorem extcodecopy_sim (h : StateRel (view e) e) (accounts : Accounts cd e) :
    Sim cd e .extcodecopy 1 extcodecopyStep := by
  intro f hr
  rcases e with ⟨p, ⟨_|⟨v,_|⟨x,_|⟨y,_|⟨w,s⟩⟩⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  · cases hr
  · cases hr
  simp only [extcodecopyStep, popWord, Stack.pop, accessAddress, Late.berlin, ↓reduceIte,
    chargeGasAndMemory, chargeGas, bindIf, bindOk, bindErr, Pure.pure,
    Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  · cases hr
  obtain ⟨b,hb,hr⟩ := bind_ok_iff.mp hr
  cases hr
  have eq := accounts v b rfl hb
  have hg := growth m [(x,w)] h.aligned
  obtain ⟨sz,wr⟩ := copy_eq (hg.2 (x,w) (by simp)) (padded b y.toNat w.toNat)
  refine .next ⟨?_,h.running,h.clean,sz.symm ▸ hg.1,h.flags⟩ rfl rfl
  simp only [view, advance, recordAccountRead, List.map_cons, asGrow, wr, mem_grow, eq]
  unfold copyCode
  simp only [asMem, mem_mod]

end Osaka
