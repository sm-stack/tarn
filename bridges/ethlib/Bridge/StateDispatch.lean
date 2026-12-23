/- The instructions that the machine has and the stock decoder has not, each
   matched with the dispatch of EthLib. What a frame asks its environment is
   matched with the EthLib step here, and answered in Answer.lean. -/
import Bridge.StateStep

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm Tarn.Tx GasCosts
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

theorem retCopy_step : Local (fork := fork) (Meter := Meter) .retcopy returndatacopyStep := by
  intro cd e f s h hr _
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,_|⟨w,st⟩⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  · cases hr
  simp only [returndatacopyStep, popWord, Stack.pop, chargeGas,
    bindIf, bindOk, bindErr, Pure.pure, Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  have bound : y.toNat + w.toNat ≤ t.size := by omega
  have hg := growth m [(x,w)] h.base.aligned
  obtain ⟨sz,wr⟩ := copy_eq (hg.2 (x,w) (by simp))
    (slice (show Fits t y.toNat w.toNat from .inr bound))
  refine ⟨s, ?_, ⟨⟨rfl,h.base.running,h.base.clean,sz.symm ▸ hg.1,h.base.flags⟩,
    h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
  simp only [state,EVM.frame,view,EVM.execute,List.map_cons,length_bytes,bound,ite_true,advance,
    asGrow,wr,mem_grow]
  unfold EVM.write EVM.bytesFrom
  congr 3
  funext i
  split <;> first | rfl | exact mem_mod _ _

theorem retSize_step : Local (fork := fork) (Meter := Meter) .retsize
    (readFrame OPCODE_RETURNDATASIZE fun e => BitVec.ofNat 256 e.returnData.size) := by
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
  simp only [state,EVM.frame,view,EVM.execute,advance,List.map_cons,length_bytes,BitVec.toNat_ofNat]
  rfl

-- EthLib's readNumber rejects overflows. A successful read pushes the
-- same word as the machine's reduction modulo W.
private theorem word_mod (x : U256) : x.toNat % W = x.toNat := Nat.mod_eq_of_lt x.isLt

local macro "prove_context_read" : tactic => `(tactic| (
  intro cd e f s h hr _
  have ctx := h.env.block
  rcases e with ⟨p,⟨st,hs⟩,m,k,j,g,live,msg,o,t,a,u,z⟩
  dsimp only at ctx
  simp only [readNumber,readFrame,chargeGas,pushWord,Stack.push,
    bindIf,bindDif,bindOk,bindErr,Pure.pure,Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals
    cases hr
    refine ⟨s,?_,⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
      h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
    simp only [EVM.execute,ctx,context,state,EVM.frame,view,advance,List.map_cons,
      BitVec.toNat_ofNat,word_mod]
    all_goals rfl))

theorem origin_step : Local (fork := fork) (Meter := Meter) .origin
    (readFrame OPCODE_ORIGIN fun e => e.message.txEnv.origin.toU256) := by
  prove_context_read

theorem gasprice_step : Local (fork := fork) (Meter := Meter) .gasprice
    (readNumber OPCODE_GASPRICE fun e => e.message.txEnv.gasPrice) := by
  prove_context_read

theorem coinbase_step : Local (fork := fork) (Meter := Meter) .coinbase
    (readFrame OPCODE_COINBASE fun e => e.message.blockEnv.coinbase.toU256) := by
  prove_context_read

theorem timestamp_step : Local (fork := fork) (Meter := Meter) .timestamp
    (readFrame OPCODE_TIMESTAMP fun e => e.message.blockEnv.timestamp) := by
  prove_context_read

theorem number_step : Local (fork := fork) (Meter := Meter) .number
    (readNumber OPCODE_NUMBER fun e => e.message.blockEnv.number) := by
  prove_context_read

theorem prevrandao_step : Local (fork := fork) (Meter := Meter) .prevrandao
    (readFrame OPCODE_PREVRANDAO fun e => U256.fromBeBytes (e.message.blockEnv.prevRandao Late.paris)) := by
  prove_context_read

theorem gaslimit_step : Local (fork := fork) (Meter := Meter) .gaslimit
    (readNumber OPCODE_GASLIMIT fun e => e.message.blockEnv.gasLimit) := by
  prove_context_read

theorem chainid_step : Local (fork := fork) (Meter := Meter) .chainid
    (readFrame OPCODE_CHAINID fun e => BitVec.ofNat 256 e.message.blockEnv.chainId.toNat) := by
  prove_context_read

theorem basefee_step : Local (fork := fork) (Meter := Meter) .basefee
    (readNumber OPCODE_BASEFEE fun e => e.message.blockEnv.baseFeePerGas Late.london) := by
  prove_context_read

theorem blobbasefee_step : Local (fork := fork) (Meter := Meter) .blobbasefee
    (readNumber OPCODE_BLOBBASEFEE fun e => e.message.blockEnv.blobBaseFee Late.dencun) := by
  prove_context_read

theorem blockhash_step : Local (fork := fork) (Meter := Meter) .blockhash blockhashStep := by
  intro cd e f s h hr _
  have ctx := h.env.block
  rcases e with ⟨p,⟨_|⟨x,st⟩,hs⟩,m,k,j,g,live,msg,o,t,a,u,z⟩
  · cases hr
  dsimp only at ctx
  simp only [blockhashStep,popWord,Stack.pop,chargeGas,
    pushWord,Stack.push,bindIf,bindDif,bindOk,bindErr,Pure.pure,Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals
    cases hr
    refine ⟨s,?_,⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
      h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
    simp only [EVM.execute,ctx,context,state,EVM.frame,view,advance,List.map_cons,word_mod]

theorem blobhash_step : Local (fork := fork) (Meter := Meter) .blobhash (blobhashStep Late.dencun) := by
  intro cd e f s h hr _
  have ctx := h.env.block
  rcases e with ⟨p,⟨_|⟨x,st⟩,hs⟩,m,k,j,g,live,msg,o,t,a,u,z⟩
  · cases hr
  dsimp only at ctx
  simp only [blobhashStep,popWord,Stack.pop,chargeGas,
    pushWord,Stack.push,bindIf,bindDif,bindOk,bindErr,Pure.pure,Except.pure] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals
    cases hr
    refine ⟨s,?_,⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
      h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
    simp only [EVM.execute,ctx,context,state,EVM.frame,view,advance,List.map_cons,word_mod,
      BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem selfbalance_step : Local (fork := fork) (Meter := Meter) .selfbalance (fun e => readFrame OPCODE_SELFBALANCE
    (fun e => (e.state.getAccount e.message.currentTarget).balance)
    (recordAccountRead e e.message.currentTarget)) := by
  intro cd e f s h hr _
  have bal := h.world.balance
  rcases e with ⟨p,⟨st,hs⟩,m,k,j,g,live,msg,o,t,a,u,z⟩
  dsimp only [state,EVM.frame] at bal
  dsimp only [recordAccountRead] at hr
  simp only [readFrame,chargeGas,bindIf,bindOk,bindErr,
    Pure.pure,Except.pure,pushWord,Stack.push,bindDif] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals
    cases hr
    refine ⟨s,?_,⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
      h.env.move rfl,⟨h.world.slot,h.world.temp,h.world.balance,h.world.logs⟩,rfl⟩,rfl,rfl⟩
    simp only [EVM.execute,state,EVM.frame,view,advance,List.map_cons,bal,word_mod]
    <;> rfl

def localOp : EVM.Instr → Option Opcode
  | .signextend => some .signextend
  | .origin => some .origin
  | .gasprice => some .gasprice
  | .blockhash => some .blockhash
  | .blobhash => some .blobhash
  | .coinbase => some .coinbase
  | .timestamp => some .timestamp
  | .number => some .number
  | .prevrandao => some .prevrandao
  | .gaslimit => some .gaslimit
  | .chainid => some .chainid
  | .selfbalance => some .selfbalance
  | .basefee => some .basefee
  | .blobbasefee => some .blobbasefee
  | .caller => some .caller
  | .address => some .address
  | .sload => some .sload
  | .sstore => some .sstore
  | .tload => some .tload
  | .tstore => some .tstore
  | .log n => if h : n < 5 then some (.log ⟨n,h⟩) else none
  | .retsize => some .returndatasize
  | .retcopy => some .returndatacopy
  | _ => none

-- Not local: Tx asks for the answer, or the frame ends.
private def tagOf : EVM.Instr → Option Opcode
  | .gas => some .gas
  | .call => some .call
  | .callcode => some .callcode
  | .delegatecall => some .delegatecall
  | .balance => some .balance
  | .extcodesize => some .extcodesize
  | .extcodehash => some .extcodehash
  | .selfdestruct => some .selfdestruct
  | .create => some .create
  | .create2 => some .create2
  | .stop => some .stop
  | op => localOp op

set_option maxHeartbeats 5000000 in
private theorem osaka_table : ∀ i : Fin 256,
    let tag := (EVM.opcode i.val).bind tagOf
    tag = none ∨ EthLib.Execution.Evm.Op.ofByte .fusaka (UInt8.ofNat i.val) = tag := by
  decide +kernel

private theorem ext_table (fork : Fork) [Late fork] (i : Fin 256) :
    let tag := (EVM.opcode i.val).bind tagOf
    tag = none ∨ EthLib.Execution.Evm.Op.ofByte fork (UInt8.ofNat i.val) = tag := by
  have base := osaka_table i
  dsimp only at base ⊢
  cases tag : (EVM.opcode i.val).bind tagOf with
  | none => exact .inl rfl
  | some op => rw [tag] at base; exact .inr (kept (base.resolve_left nofun))

/-- The byte at the counter, and what the machine reads there. -/
private theorem front_op {e : Evm fork Meter} {op : EVM.Instr} {n : Nat}
    (dec : EVM.fetch (bytes e.code) e.pc = some (op,n)) :
    ∃ hp : e.pc < e.code.size, ∃ rest, Tarn.drop e.pc (bytes e.code) = e.code[e.pc].toNat :: rest ∧
      ∃ len, EVM.decode (e.code[e.pc].toNat :: rest) = some (op,len) ∧ n = e.pc+len := by
  obtain ⟨⟨op',len⟩,read,eq⟩ := Option.map_eq_some_iff.mp dec
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  by_cases hp : e.pc < e.code.size
  · rw [front _ hp] at read
    exact ⟨hp,_,by rw [drop_eq,front _ hp],len,read,rfl⟩
  · rw [List.drop_eq_nil_of_le (by rw [length_bytes]; omega)] at read
    cases read

private theorem fetched {e : Evm fork Meter} {op : EVM.Instr} {tag : Opcode}
    (dec : Fetches e op) (supported : tagOf op = some tag) :
    ∃ hp : e.pc < e.code.size, EthLib.Execution.Evm.Op.ofByte fork e.code[e.pc] = some tag := by
  obtain ⟨hp,rest,_,len,dec,_⟩ := front_op dec
  refine ⟨hp,?_⟩
  rw [EVM.decode] at dec
  split at dec
  · dsimp only at dec
    split at dec <;> cases dec
    cases supported
  obtain ⟨op',byte,eq⟩ := Option.map_eq_some_iff.mp dec
  obtain ⟨rfl,-⟩ := Prod.mk.inj eq
  have ht := ext_table fork ⟨_,e.code[e.pc].toNat_lt⟩
  simpa only [UInt8.ofNat_toNat, byte, Option.bind_some, supported, reduceCtorEq, false_or] using ht

theorem extension_step {e : Evm fork Meter} {op : EVM.Instr} {tag : Opcode}
    (dec : Fetches e op) (supported : localOp op = some tag) :
    ∃ run, Local (fork := fork) (Meter := Meter) op run ∧ EthLib.Execution.Evm.step fork e = (.next <$> run e) := by
  obtain ⟨hp,ht⟩ := fetched dec (tag := tag) (by cases op <;> first | exact supported | cases supported)
  · simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
    cases op <;> simp only [localOp] at supported
    all_goals try split at supported
    all_goals cases supported
    all_goals first
      | exact ⟨_,signextend_step,by look_up⟩
      | exact ⟨_,origin_step,by look_up⟩
      | exact ⟨_,gasprice_step,by look_up⟩
      | exact ⟨_,blockhash_step,by look_up⟩
      | exact ⟨_,blobhash_step,by look_up⟩
      | exact ⟨_,coinbase_step,by look_up⟩
      | exact ⟨_,timestamp_step,by look_up⟩
      | exact ⟨_,number_step,by look_up⟩
      | exact ⟨_,prevrandao_step,by look_up⟩
      | exact ⟨_,gaslimit_step,by look_up⟩
      | exact ⟨_,chainid_step,by look_up⟩
      | exact ⟨_,selfbalance_step,by look_up⟩
      | exact ⟨_,basefee_step,by look_up⟩
      | exact ⟨_,blobbasefee_step,by look_up⟩
      | exact ⟨_,caller_step,by look_up⟩
      | exact ⟨_,address_step,by look_up⟩
      | exact ⟨_,sload_step,by look_up⟩
      | exact ⟨_,sstore_step,by look_up⟩
      | exact ⟨_,tload_step,by look_up⟩
      | exact ⟨_,tstore_step,by look_up⟩
      | exact ⟨_,retSize_step,by look_up⟩
      | exact ⟨_,retCopy_step,by look_up⟩
      | exact ⟨_,log_step _,by look_up⟩

/-- The opcodes that are not a step of the account alone. -/
def far : List EVM.Instr :=
  [.gas,.call,.callcode,.delegatecall,.balance,.extcodesize,.extcodehash,.selfdestruct,.create,.create2,.stop]

set_option maxHeartbeats 5000000 in
private theorem beyond : ∀ i : Fin 256, EVM.isPush i.val = false → opInstr i.val = none →
    (EVM.opcode i.val).all (fun op => far.contains op || (localOp op).isSome) = true := by
  decide +kernel

/-- Where the stock decoder has nothing, the instruction is one of these. -/
theorem op_cases {e : Evm fork Meter} {op : EVM.Instr} {n : Nat} (dec : decode (Tarn.drop e.pc (bytes e.code)) = none)
    (ext : EVM.fetch (bytes e.code) e.pc = some (op,n)) :
    Fetches e op ∧ (op ∈ far ∨ ∃ tag, localOp op = some tag) := by
  obtain ⟨hp,rest,at_,len,read,rfl⟩ := front_op ext
  rw [at_] at dec
  cases push : EVM.isPush e.code[e.pc].toNat with
  | true =>
    rw [EVM.push_bytes _ _ push,read] at dec
    rw [EVM.decode,ite_eq_left push] at read
    dsimp only at read
    split at read <;> cases read
    cases dec
  | false =>
    have none_ : opInstr e.code[e.pc].toNat = none := by
      have p := of_decide_eq_false push
      rw [decode,ite_eq_right p] at dec
      cases h : opInstr e.code[e.pc].toNat with
      | none => rfl
      | some => rw [h] at dec; cases dec
    rw [EVM.decode,ite_eq_right (by rw [push]; decide)] at read
    obtain ⟨op',byte,eq⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have all := beyond ⟨_,e.code[e.pc].toNat_lt⟩ push none_
    rw [show EVM.opcode _ = _ from byte,Option.all_some,Bool.or_eq_true,List.contains_iff_mem,
      Option.isSome_iff_exists] at all
    exact ⟨ext,all⟩

abbrev readGas := readFrame (fork := fork) (Meter := Meter) OPCODE_GAS
  fun e => BitVec.ofNat 256 (GasMeter.gasLeft e.gas)

theorem gas_dispatch {e : Evm fork Meter} (dec : Fetches e .gas) :
    EthLib.Execution.Evm.step fork e = (.next <$> readGas e) := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  look_up

theorem call_dispatch {e : Evm fork Meter} (dec : Fetches e .call) :
    EthLib.Execution.Evm.step fork e = callStep .call e := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  look_up

theorem callcode_dispatch {e : Evm fork Meter} (dec : Fetches e .callcode) :
    EthLib.Execution.Evm.step fork e = callStep .callcode e := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  look_up

theorem delegate_dispatch {e : Evm fork Meter} (dec : Fetches e .delegatecall) :
    EthLib.Execution.Evm.step fork e = callStep .delegatecall e := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  look_up

theorem create_dispatch {e : Evm fork Meter} (dec : Fetches e .create) :
    EthLib.Execution.Evm.step fork e = createStep false e := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  look_up

theorem create2_dispatch {e : Evm fork Meter} (dec : Fetches e .create2) :
    EthLib.Execution.Evm.step fork e = createStep true e := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  look_up

theorem size_dispatch {e : Evm fork Meter} (dec : Fetches e .extcodesize) :
    EthLib.Execution.Evm.step fork e = (.next <$> extcodesizeStep e) := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  look_up

theorem balance_dispatch {e : Evm fork Meter} (dec : Fetches e .balance) :
    EthLib.Execution.Evm.step fork e = (.next <$> balanceStep e) := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  look_up

theorem hash_dispatch {e : Evm fork Meter} (dec : Fetches e .extcodehash) :
    EthLib.Execution.Evm.step fork e = (.next <$> extcodehashStep e) := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  look_up

theorem destroy_dispatch {e : Evm fork Meter} (dec : Fetches e .selfdestruct) :
    EthLib.Execution.Evm.step fork e = (.next <$> selfdestructStep fork e) := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  look_up

theorem stop_dispatch {e : Evm fork Meter} (dec : Fetches e .stop) :
    EthLib.Execution.Evm.step fork e = (.next <$> stopStep e) := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  look_up

/-- STOP ends the frame with no output and keeps the account as it is. -/
theorem stop_ends {cd : TxCall} {s : Own} {e f : Evm fork Meter} (h : Rel cd (state e s) e)
    (fresh : e.output = .empty)
    (ext : Fetches e .stop)
    (hs : EthLib.Execution.Evm.step fork e = .ok (.next f)) :
    EVM.step cd (bytes e.code) (state e s) = .exit (.done (.pure [] s)) ∧
      SameOutcome (.returns []) f ∧ World e.message.currentTarget s f.state f.substate ∧
      f.message = e.message := by
  rw [stop_dispatch ext] at hs
  cases hs
  refine ⟨?_,⟨rfl,h.base.clean,?_,fun _ _ => ?_⟩,h.world,rfl⟩
  · have pc : (view e).pc = e.pc := rfl
    rw [steps ext]; rfl
  · show bytes e.output = _
    rw [fresh]; rfl
  · show _ = Outcome.returns (words e.output)
    rw [fresh]; rfl

/-- The answer to GAS is the gas left after its own charge. -/
theorem gas_step {cd : TxCall} {s : Own} {e f : Evm fork Meter} (h : Rel cd (state e s) e)
    (hr : readGas e = .ok f) :
    ∃ k, EVM.execute cd (bytes e.code) (state e s) (e.pc+1) .gas = .exit (.ask .gas s k) ∧
      k (GasMeter.gasLeft f.gas) = state f s ∧ Rel cd (state f s) f ∧ f.code = e.code ∧ f.message = e.message := by
  rcases e with ⟨p,⟨st,hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  simp only [readGas,readFrame,chargeGas,bindIf,bindOk,bindErr,
    Pure.pure,Except.pure,pushWord,Stack.push,bindDif] at hr
  generalize GasMeter.charge (Meter := Meter) _ _ = q at hr
  cases q <;> try simp only [bindIf,bindDif,bindOk,bindErr] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  refine ⟨_,rfl,?_,⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
    h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
  simp only [state,EVM.frame,view,advance,List.map_cons,BitVec.toNat_ofNat,GasMeter.gasLeft]
  rfl

theorem gas_next {cd : TxCall} {s : Own} {e : Evm fork Meter} {res : StepResult fork Meter} (h : Rel cd (state e s) e)
    (ext : Fetches e .gas)
    (hr : EthLib.Execution.Evm.step fork e = .ok res) :
    ∃ f k, res = .next f ∧
      EVM.step cd (bytes e.code) (state e s) = .exit (.ask .gas s k) ∧
      k (GasMeter.gasLeft f.gas) = state f s ∧ Rel cd (state f s) f ∧ f.code = e.code ∧ f.message = e.message := by
  rw [gas_dispatch ext] at hr
  cases he : readGas e with
  | error => rw [he] at hr; cases hr
  | ok f =>
    rw [he] at hr; cases hr
    obtain ⟨k,ask,rest⟩ := gas_step h he
    refine ⟨f,k,rfl,?_,rest⟩
    rw [steps ext]
    exact ask

theorem extension_next {cd : TxCall} {s : Own} {e : Evm fork Meter} {res : StepResult fork Meter}
    {op : EVM.Instr} {tag : Opcode} (h : Rel cd (state e s) e)
    (ext : Fetches e op)
    (supported : localOp op = some tag)
    (clean : op = .sstore → ∀ f, res = .next f → ¬ Exceptional f)
    (hr : EthLib.Execution.Evm.step fork e = .ok res) :
    ∃ f, res = .next f ∧ Advances cd e f (EVM.step cd (bytes e.code) (state e s)) := by
  obtain ⟨run,sim,eq⟩ := extension_step ext supported
  rw [eq] at hr
  cases he : run e with
  | error => rw [he] at hr; cases hr
  | ok f =>
    rw [he] at hr; cases hr
    refine ⟨f,rfl,?_⟩
    rw [steps ext]
    exact sim h he (fun hs => clean hs f rfl)

-- No extra path assumptions for these thirteen bytes, whatever follows.
theorem context_step {cd : TxCall} {s : Own} {e : Evm fork Meter} {res : StepResult fork Meter}
    {b : Nat} {rest : List Nat} (h : Rel cd (state e s) e)
    (atPC : Tarn.drop e.pc (bytes e.code) = b :: rest)
    (read : b ∈ [0x32, 0x3a, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a])
    (hr : EthLib.Execution.Evm.step fork e = .ok res) :
    ∃ f, res = .next f ∧ Advances cd e f (EVM.step cd (bytes e.code) (state e s)) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at read
  rcases read with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    exact extension_next h (by rw [Fetches,EVM.fetch,← EVM.drop_eq,atPC]; rfl) rfl
      (by intro eq; cases eq) hr

end Osaka.Tx
