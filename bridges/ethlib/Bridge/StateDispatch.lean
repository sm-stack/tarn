/- Relate the pinned extension decoder to Fusaka dispatch, including
   return-buffer operations. What Tx asks its environment is matched with
   the EthLib step here, and answered in Answer.lean. -/
import Bridge.StateStep

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm Tarn.Tx GasCosts
open Tarn hiding Address U256 Bytes32

theorem retCopy_step : Local .retCopy returndatacopyStep := by
  intro cd e f s h hr _
  rcases e with ⟨p, ⟨_|⟨x,_|⟨y,_|⟨w,st⟩⟩⟩, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  · cases hr
  · cases hr
  · cases hr
  simp only [returndatacopyStep, popWord, Stack.pop, chargeGas, GasMeter.charge,
    bindIf, bindOk, bindErr, Pure.pure, Except.pure] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  have bound : y.toNat + w.toNat ≤ t.size := by omega
  have hg := growth m [(x,w)] h.base.aligned
  obtain ⟨sz,wr⟩ := copy_eq (hg.2 (x,w) (by simp))
    (slice (show Fits t y.toNat w.toNat from .inr bound))
  refine ⟨s, ?_, ⟨⟨rfl,h.base.running,h.base.clean,sz.symm ▸ hg.1,h.base.flags⟩,
    h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
  simp only [state,view,Tarn.Tx.execute,List.map_cons,length_bytes,bound,ite_true,advance,
    asGrow,wr,mem_grow]
  unfold copyBytes
  rw [List.length_drop,length_bytes,Nat.min_eq_left (by omega)]
  congr 3
  funext i
  simp only [mem,List.getD_eq_getElem?_getD,List.getElem?_drop]
  split <;> first | rfl | exact mem_mod _ _

theorem retSize_step : Local .retSize
    (readFrame OPCODE_RETURNDATASIZE fun e => BitVec.ofNat 256 e.returnData.size) := by
  intro cd e f s h hr _
  rcases e with ⟨p, ⟨st, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  simp only [readFrame, chargeGas, GasMeter.charge, bindIf, bindOk, bindErr,
    Pure.pure, Except.pure, pushWord, Stack.push, bindDif] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  refine ⟨s, ?_, ⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
    h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
  simp only [state,view,Tarn.Tx.execute,advance,List.map_cons,length_bytes,BitVec.toNat_ofNat]
  rfl

-- EthLib's readNumber rejects overflows. A successful read pushes the
-- same word as the machine's reduction modulo W.
private theorem word_mod (x : U256) : x.toNat % W = x.toNat := Nat.mod_eq_of_lt x.isLt

local macro "prove_context_read" : tactic => `(tactic| (
  intro cd e f s h hr _
  have ctx := h.env.block
  rcases e with ⟨p,⟨st,hs⟩,m,k,j,g,live,msg,o,t,a,u,z⟩
  dsimp only at ctx
  simp only [readNumber,readFrame,chargeGas,GasMeter.charge,pushWord,Stack.push,
    bindIf,bindDif,bindOk,bindErr,Pure.pure,Except.pure] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals
    cases hr
    refine ⟨s,?_,⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
      h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
    simp only [Tarn.Tx.execute,ctx,context,state,view,advance,List.map_cons,
      BitVec.toNat_ofNat,word_mod]
    all_goals rfl))

theorem origin_step : Local .origin
    (readFrame OPCODE_ORIGIN fun e => e.message.txEnv.origin.toU256) := by
  prove_context_read

theorem gasprice_step : Local .gasprice
    (readNumber OPCODE_GASPRICE fun e => e.message.txEnv.gasPrice) := by
  prove_context_read

theorem coinbase_step : Local .coinbase
    (readFrame OPCODE_COINBASE fun e => e.message.blockEnv.coinbase.toU256) := by
  prove_context_read

theorem timestamp_step : Local .timestamp
    (readFrame OPCODE_TIMESTAMP fun e => e.message.blockEnv.timestamp) := by
  prove_context_read

theorem number_step : Local .number
    (readNumber OPCODE_NUMBER fun e => e.message.blockEnv.number) := by
  prove_context_read

theorem prevrandao_step : Local .prevrandao
    (readFrame OPCODE_PREVRANDAO fun e => U256.fromBeBytes (e.message.blockEnv.prevRandao (by decide))) := by
  prove_context_read

theorem gaslimit_step : Local .gaslimit
    (readNumber OPCODE_GASLIMIT fun e => e.message.blockEnv.gasLimit) := by
  prove_context_read

theorem chainid_step : Local .chainid
    (readFrame OPCODE_CHAINID fun e => BitVec.ofNat 256 e.message.blockEnv.chainId.toNat) := by
  prove_context_read

theorem basefee_step : Local .basefee
    (readNumber OPCODE_BASEFEE fun e => e.message.blockEnv.baseFeePerGas (by decide)) := by
  prove_context_read

theorem blobbasefee_step : Local .blobbasefee
    (readNumber OPCODE_BLOBBASEFEE fun e => e.message.blockEnv.blobBaseFee (by decide)) := by
  prove_context_read

theorem blockhash_step : Local .blockhash blockhashStep := by
  intro cd e f s h hr _
  have ctx := h.env.block
  rcases e with ⟨p,⟨_|⟨x,st⟩,hs⟩,m,k,j,g,live,msg,o,t,a,u,z⟩
  · cases hr
  dsimp only at ctx
  simp only [blockhashStep,popWord,Stack.pop,chargeGas,GasMeter.charge,
    pushWord,Stack.push,bindIf,bindDif,bindOk,bindErr,Pure.pure,Except.pure] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals
    cases hr
    refine ⟨s,?_,⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
      h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
    simp only [Tarn.Tx.execute,ctx,context,state,view,advance,List.map_cons,word_mod]

theorem blobhash_step : Local .blobhash (blobhashStep (by decide)) := by
  intro cd e f s h hr _
  have ctx := h.env.block
  rcases e with ⟨p,⟨_|⟨x,st⟩,hs⟩,m,k,j,g,live,msg,o,t,a,u,z⟩
  · cases hr
  dsimp only at ctx
  simp only [blobhashStep,popWord,Stack.pop,chargeGas,GasMeter.charge,
    pushWord,Stack.push,bindIf,bindDif,bindOk,bindErr,Pure.pure,Except.pure] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals
    cases hr
    refine ⟨s,?_,⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
      h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
    simp only [Tarn.Tx.execute,ctx,context,state,view,advance,List.map_cons,word_mod,
      BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem selfbalance_step : Local .selfbalance (fun e => readFrame OPCODE_SELFBALANCE
    (fun e => (e.state.getAccount e.message.currentTarget).balance)
    (recordAccountRead e e.message.currentTarget)) := by
  intro cd e f s h hr _
  have bal := h.world.balance
  rcases e with ⟨p,⟨st,hs⟩,m,k,j,g,live,msg,o,t,a,u,z⟩
  dsimp only [state] at bal
  dsimp only [recordAccountRead] at hr
  simp only [readFrame,chargeGas,GasMeter.charge,bindIf,bindOk,bindErr,
    Pure.pure,Except.pure,pushWord,Stack.push,bindDif] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals
    cases hr
    refine ⟨s,?_,⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
      h.env.move rfl,⟨h.world.slot,h.world.temp,h.world.balance,h.world.logs⟩,rfl⟩,rfl,rfl⟩
    simp only [Tarn.Tx.execute,state,view,advance,List.map_cons,bal,word_mod]
    <;> rfl

def localOp : Tarn.Tx.Op → Option Opcode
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
  | .retSize => some .returndatasize
  | .retCopy => some .returndatacopy
  | _ => none

-- Not local: Tx asks for the answer, or the frame ends.
private def tagOf : Tarn.Tx.Op → Option Opcode
  | .gas => some .gas
  | .call => some .call
  | .callcode => some .callcode
  | .delegate => some .delegatecall
  | .balance => some .balance
  | .codeSize => some .extcodesize
  | .codeHash => some .extcodehash
  | .selfdestruct => some .selfdestruct
  | .create => some .create
  | .create2 => some .create2
  | .stop => some .stop
  | op => localOp op

set_option maxHeartbeats 5000000 in
private theorem ext_table : ∀ i : Fin 256,
    let tag := (extension [i.val]).bind tagOf
    tag = none ∨ EthLib.Execution.Evm.Op.ofByte .fusaka (UInt8.ofNat i.val) = tag := by
  decide +kernel

private theorem fetched {e : Frame} {op : Tarn.Tx.Op} {tag : Opcode}
    (dec : extension (Tarn.drop e.pc (bytes e.code)) = some op) (supported : tagOf op = some tag) :
    ∃ hp : e.pc < e.code.size, EthLib.Execution.Evm.Op.ofByte .fusaka e.code[e.pc] = some tag := by
  rw [drop_eq] at dec
  by_cases hp : e.pc < e.code.size
  · rw [front _ hp] at dec
    have one (x : Nat) (l : List Nat) : extension (x::l) = extension [x] := by
      unfold extension; split <;> rename_i he <;> cases he <;> try rfl
      symm; split <;> rename_i he <;> cases he <;> first | rfl | contradiction
    rw [one] at dec
    have ht := ext_table ⟨_,e.code[e.pc].toNat_lt⟩
    simp only [UInt8.ofNat_toNat, dec, Option.bind_some, supported, reduceCtorEq, false_or] at ht
    exact ⟨hp,ht⟩
  · rw [List.drop_eq_nil_of_le (by rw [length_bytes]; omega)] at dec
    cases dec

theorem extension_step {e : Frame} {op : Tarn.Tx.Op} {tag : Opcode}
    (dec : extension (Tarn.drop e.pc (bytes e.code)) = some op) (supported : localOp op = some tag) :
    ∃ run, Local op run ∧ EthLib.Execution.Evm.step .fusaka e = (.next <$> run e) := by
  obtain ⟨hp,ht⟩ := fetched dec (tag := tag) (by cases op <;> first | exact supported | cases supported)
  · simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
    cases op <;> simp only [localOp] at supported
    all_goals try split at supported
    all_goals cases supported
    all_goals first
      | exact ⟨_,origin_step,rfl⟩
      | exact ⟨_,gasprice_step,rfl⟩
      | exact ⟨_,blockhash_step,rfl⟩
      | exact ⟨_,blobhash_step,rfl⟩
      | exact ⟨_,coinbase_step,rfl⟩
      | exact ⟨_,timestamp_step,rfl⟩
      | exact ⟨_,number_step,rfl⟩
      | exact ⟨_,prevrandao_step,rfl⟩
      | exact ⟨_,gaslimit_step,rfl⟩
      | exact ⟨_,chainid_step,rfl⟩
      | exact ⟨_,selfbalance_step,rfl⟩
      | exact ⟨_,basefee_step,rfl⟩
      | exact ⟨_,blobbasefee_step,rfl⟩
      | exact ⟨_,caller_step,rfl⟩
      | exact ⟨_,address_step,rfl⟩
      | exact ⟨_,sload_step,rfl⟩
      | exact ⟨_,sstore_step,rfl⟩
      | exact ⟨_,tload_step,rfl⟩
      | exact ⟨_,tstore_step,rfl⟩
      | exact ⟨_,retSize_step,rfl⟩
      | exact ⟨_,retCopy_step,rfl⟩
      | exact ⟨_,log_step _,rfl⟩

/-- The opcodes that are not a step of the account alone. -/
def far : List Tarn.Tx.Op :=
  [.gas,.call,.callcode,.delegate,.balance,.codeSize,.codeHash,.selfdestruct,.create,.create2,.stop]

theorem op_cases (op : Tarn.Tx.Op) (ext : ∃ l, extension l = some op) :
    op ∈ far ∨ ∃ tag, localOp op = some tag := by
  have low (b : Nat) (h : 0xa0 ≤ b ∧ b ≤ 0xa4) : ∃ tag, localOp (.log (b - 0xa0)) = some tag := by
    have lt : b - 0xa0 < 5 := by omega
    simp [localOp,lt]
  obtain ⟨l,ext⟩ := ext
  unfold extension at ext
  split at ext
  all_goals try (cases ext <;> first
    | exact .inr ⟨_,rfl⟩
    | (left; simp only [far,List.mem_cons,reduceCtorEq,true_or,or_true]; done))
  split at ext <;> cases ext
  rename_i h
  exact .inr (low _ h)

abbrev readGas := readFrame (fork := .fusaka) (Meter := Nat) OPCODE_GAS
  fun e => BitVec.ofNat 256 (GasMeter.gasLeft e.gas)

theorem gas_dispatch {e : Frame} (dec : extension (Tarn.drop e.pc (bytes e.code)) = some .gas) :
    EthLib.Execution.Evm.step .fusaka e = (.next <$> readGas e) := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  rfl

theorem call_dispatch {e : Frame} (dec : extension (Tarn.drop e.pc (bytes e.code)) = some .call) :
    EthLib.Execution.Evm.step .fusaka e = callStep .call e := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  rfl

theorem callcode_dispatch {e : Frame} (dec : extension (Tarn.drop e.pc (bytes e.code)) = some .callcode) :
    EthLib.Execution.Evm.step .fusaka e = callStep .callcode e := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  rfl

theorem delegate_dispatch {e : Frame} (dec : extension (Tarn.drop e.pc (bytes e.code)) = some .delegate) :
    EthLib.Execution.Evm.step .fusaka e = callStep .delegatecall e := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  rfl

theorem create_dispatch {e : Frame} (dec : extension (Tarn.drop e.pc (bytes e.code)) = some .create) :
    EthLib.Execution.Evm.step .fusaka e = createStep false e := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  rfl

theorem create2_dispatch {e : Frame} (dec : extension (Tarn.drop e.pc (bytes e.code)) = some .create2) :
    EthLib.Execution.Evm.step .fusaka e = createStep true e := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  rfl

theorem size_dispatch {e : Frame} (dec : extension (Tarn.drop e.pc (bytes e.code)) = some .codeSize) :
    EthLib.Execution.Evm.step .fusaka e = (.next <$> extcodesizeStep e) := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  rfl

theorem balance_dispatch {e : Frame} (dec : extension (Tarn.drop e.pc (bytes e.code)) = some .balance) :
    EthLib.Execution.Evm.step .fusaka e = (.next <$> balanceStep e) := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  rfl

theorem hash_dispatch {e : Frame} (dec : extension (Tarn.drop e.pc (bytes e.code)) = some .codeHash) :
    EthLib.Execution.Evm.step .fusaka e = (.next <$> extcodehashStep e) := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  rfl

theorem destroy_dispatch {e : Frame} (dec : extension (Tarn.drop e.pc (bytes e.code)) = some .selfdestruct) :
    EthLib.Execution.Evm.step .fusaka e = (.next <$> selfdestructStep .fusaka e) := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  rfl

theorem stop_dispatch {e : Frame} (dec : extension (Tarn.drop e.pc (bytes e.code)) = some .stop) :
    EthLib.Execution.Evm.step .fusaka e = (.next <$> stopStep e) := by
  obtain ⟨hp,ht⟩ := fetched dec rfl
  simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
  rfl

/-- STOP ends the frame with no output and keeps the account as it is. -/
theorem stop_ends {cd : TxCall} {s : Own} {e f : Frame} (h : Rel cd (state e s) e) (fresh : e.output = .empty)
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = none)
    (ext : extension (Tarn.drop e.pc (bytes e.code)) = some .stop)
    (hs : EthLib.Execution.Evm.step .fusaka e = .ok (.next f)) :
    Tarn.Tx.step cd (bytes e.code) (state e s) = .exit (.done (.pure [] s)) ∧
      SameOutcome (.returns []) f ∧ World e.message.currentTarget s f.state f.substate ∧
      f.message = e.message := by
  rw [stop_dispatch ext] at hs
  cases hs
  refine ⟨?_,⟨rfl,h.base.clean,?_,fun _ _ => ?_⟩,h.world,rfl⟩
  · have pc : (view e).pc = e.pc := rfl
    simp only [Tarn.Tx.step,fetch,decodeAt,pc,dec,ext,Option.map_some,state,Tarn.Tx.execute]
  · show bytes e.output = _
    rw [fresh]; rfl
  · show _ = Outcome.returns (words e.output)
    rw [fresh]; rfl

/-- The answer to GAS is the gas left after its own charge. -/
theorem gas_step {cd : TxCall} {s : Own} {e f : Frame} (h : Rel cd (state e s) e)
    (hr : readGas e = .ok f) :
    ∃ k, Tarn.Tx.execute cd (bytes e.code) (state e s) (e.pc+1) .gas = .exit (.ask .gas s k) ∧
      k f.gas = state f s ∧ Rel cd (state f s) f ∧ f.code = e.code ∧ f.message = e.message := by
  rcases e with ⟨p,⟨st,hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  simp only [readGas,readFrame,chargeGas,GasMeter.charge,bindIf,bindOk,bindErr,
    Pure.pure,Except.pure,pushWord,Stack.push,bindDif] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  refine ⟨_,rfl,?_,⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
    h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
  simp only [state,view,advance,List.map_cons,BitVec.toNat_ofNat,GasMeter.gasLeft]
  rfl

theorem gas_next {cd : TxCall} {s : Own} {e : Frame} {res : Result} (h : Rel cd (state e s) e)
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = none)
    (ext : extension (Tarn.drop e.pc (bytes e.code)) = some .gas)
    (hr : EthLib.Execution.Evm.step .fusaka e = .ok res) :
    ∃ f k, res = .next f ∧
      Tarn.Tx.step cd (bytes e.code) (state e s) = .exit (.ask .gas s k) ∧
      k f.gas = state f s ∧ Rel cd (state f s) f ∧ f.code = e.code ∧ f.message = e.message := by
  rw [gas_dispatch ext] at hr
  cases he : readGas e with
  | error => rw [he] at hr; cases hr
  | ok f =>
    rw [he] at hr; cases hr
    obtain ⟨k,ask,rest⟩ := gas_step h he
    refine ⟨f,k,rfl,?_,rest⟩
    have pc : (view e).pc = e.pc := rfl
    simp only [Tarn.Tx.step,fetch,decodeAt,pc,dec,ext,Option.map_some]
    exact ask

theorem extension_next {cd : TxCall} {s : Own} {e : Frame} {res : Result}
    {op : Tarn.Tx.Op} {tag : Opcode} (h : Rel cd (state e s) e)
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = none)
    (ext : extension (Tarn.drop e.pc (bytes e.code)) = some op)
    (supported : localOp op = some tag)
    (clean : op = .sstore → ∀ f, res = .next f → ¬ Exceptional f)
    (hr : EthLib.Execution.Evm.step .fusaka e = .ok res) :
    ∃ f, res = .next f ∧ Advances cd e f (Tarn.Tx.step cd (bytes e.code) (state e s)) := by
  obtain ⟨run,sim,eq⟩ := extension_step ext supported
  rw [eq] at hr
  cases he : run e with
  | error => rw [he] at hr; cases hr
  | ok f =>
    rw [he] at hr; cases hr
    refine ⟨f,rfl,?_⟩
    have pc : (view e).pc = e.pc := rfl
    simp only [Tarn.Tx.step,fetch,decodeAt,pc,dec,ext,Option.map_some]
    exact sim h he (fun hs => clean hs f rfl)

-- No extra path assumptions for these thirteen bytes. This also checks
-- that stock decoding cannot shadow any of them, for any suffix.
theorem context_step {cd : TxCall} {s : Own} {e : Frame} {res : Result}
    {b : Nat} {rest : List Nat} (h : Rel cd (state e s) e)
    (atPC : Tarn.drop e.pc (bytes e.code) = b :: rest)
    (read : b ∈ [0x32, 0x3a, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a])
    (hr : EthLib.Execution.Evm.step .fusaka e = .ok res) :
    ∃ f, res = .next f ∧ Advances cd e f (Tarn.Tx.step cd (bytes e.code) (state e s)) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at read
  rcases read with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    exact extension_next h (by rw [atPC]; rfl) (by rw [atPC]; rfl) rfl
      (by intro eq; cases eq) hr

end Osaka.Tx
