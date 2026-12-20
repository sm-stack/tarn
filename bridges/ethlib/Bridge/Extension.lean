/- Relate the pinned extension decoder to Fusaka dispatch, including
   return-buffer operations. Open calls are excluded. -/
import Bridge.StateStep

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm Tarn.TxProto GasCosts
open Tarn hiding Address U256 Bytes32

theorem retCopy_step : Local .retCopy returndatacopyStep := by
  intro cd e f s h hr _ _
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
  simp only [state,view,TxProto.execute,List.map_cons,length_bytes,bound,ite_true,advance,
    asGrow,wr,mem_grow]
  unfold copyBytes
  rw [List.length_drop,length_bytes,Nat.min_eq_left (by omega)]
  congr 3
  funext i
  simp only [mem,List.getD_eq_getElem?_getD,List.getElem?_drop]
  split <;> first | rfl | exact mem_mod _ _

theorem retSize_step : Local .retSize
    (readFrame OPCODE_RETURNDATASIZE fun e => BitVec.ofNat 256 e.returnData.size) := by
  intro cd e f s h hr bound _
  rcases e with ⟨p, ⟨st, hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  simp only [readFrame, chargeGas, GasMeter.charge, bindIf, bindOk, bindErr,
    Pure.pure, Except.pure, pushWord, Stack.push, bindDif] at hr
  repeat' first | (split at hr) | (cases hr; done)
  all_goals cases hr
  refine ⟨s, ?_, ⟨⟨rfl,h.base.running,h.base.clean,h.base.aligned,h.base.flags⟩,
    h.env.move rfl,h.world,rfl⟩,rfl,rfl⟩
  have lt : t.size < 2^256 := bound rfl
  simp only [state,view,TxProto.execute,advance,List.map_cons,length_bytes,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]

def localOp : TxProto.Op → Option Opcode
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

set_option maxHeartbeats 5000000 in
private theorem ext_table : ∀ i : Fin 256,
    let tag := (extension [i.val]).bind localOp
    tag = none ∨ EthLib.Execution.Evm.Op.ofByte .fusaka (UInt8.ofNat i.val) = tag := by
  decide +kernel

theorem extension_step {e : Frame} {op : TxProto.Op} {tag : Opcode}
    (dec : extension (Tarn.drop e.pc (bytes e.code)) = some op) (supported : localOp op = some tag) :
    ∃ run, Local op run ∧ EthLib.Execution.Evm.step .fusaka e = (.next <$> run e) := by
  rw [drop_eq] at dec
  by_cases hp : e.pc < e.code.size
  · rw [front _ hp] at dec
    have one (x : Nat) (l : List Nat) : extension (x::l) = extension [x] := by
      unfold extension; split <;> rename_i he <;> cases he <;> try rfl
      symm; split <;> rename_i he <;> cases he <;> first | rfl | contradiction
    rw [one] at dec
    have ht := ext_table ⟨_,e.code[e.pc].toNat_lt⟩
    simp only [UInt8.ofNat_toNat, dec, Option.bind_some, supported, reduceCtorEq, false_or] at ht
    simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_left hp,ht,id]
    cases op <;> simp only [localOp] at supported
    all_goals try split at supported
    all_goals cases supported
    all_goals first
      | exact ⟨_,caller_step,rfl⟩
      | exact ⟨_,address_step,rfl⟩
      | exact ⟨_,sload_step,rfl⟩
      | exact ⟨_,sstore_step,rfl⟩
      | exact ⟨_,tload_step,rfl⟩
      | exact ⟨_,tstore_step,rfl⟩
      | exact ⟨_,retSize_step,rfl⟩
      | exact ⟨_,retCopy_step,rfl⟩
      | exact ⟨_,log_step _,rfl⟩
  · rw [List.drop_eq_nil_of_le (by rw [length_bytes]; omega)] at dec
    cases dec

end Osaka.Tx
