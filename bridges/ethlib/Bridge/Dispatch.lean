import Bridge.Effects

namespace Osaka
open EthLib.Base EthLib.Execution.Evm Tarn GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]
variable {cd : Call} {e : Evm fork Meter} {i : Instr} {n : Nat} {r : StepResult fork Meter}

theorem liftSim {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hs : Sim cd e i n run) (hr : (StepResult.next <$> run e) = .ok r) :
    ∃ f, r = .next f ∧ Ordinary e (execI cd (bytes e.code) i (e.pc+n) (view e)) f := by
  cases he : run e with
  | error => rw [he] at hr; cases hr
  | ok f => rw [he] at hr; cases hr; exact ⟨f,rfl,hs f he⟩

set_option maxHeartbeats 4000000 in
theorem dispatch_sim (h : StateRel (view e) e) (env : Inputs cd e) (acc : i = .extcodecopy → Accounts cd e)
    {op : Opcode} (hi : translate e op = some (i,n)) (hr : dispatch op e = .ok r)
    (ordinary : i ≠ .staticcall) :
    ∃ f, r = .next f ∧ Ordinary e (execI cd (bytes e.code) i (e.pc+n) (view e)) f := by
  cases op with
  | add =>
    cases hi
    refine liftSim (binary h .add OPCODE_ADD add ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      exact BitVec.toNat_add .. |>.symm
  | mul =>
    cases hi
    refine liftSim (binary h .mul OPCODE_MUL mul ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      exact BitVec.toNat_mul .. |>.symm
  | sub =>
    cases hi
    refine liftSim (binary h .sub OPCODE_SUB sub ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      exact (sub_eq ..).symm
  | div =>
    cases hi
    refine liftSim (binary h .div OPCODE_DIV div ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      simp only [EthLib.Execution.Evm.div, zero_iff]
      split
      · rfl
      · exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)).symm
  | sdiv =>
    cases hi
    refine liftSim (binary h .sdiv OPCODE_SDIV sdiv ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      exact (sdiv_eq ..).symm
  | mod =>
    cases hi
    refine liftSim (binary h .mod OPCODE_MOD mod ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      simp only [EthLib.Execution.Evm.mod, zero_iff]
      split
      · rfl
      · rename_i hn
        have hp : 0 < y.toNat := Nat.pos_of_ne_zero (mt (zero_iff _).mp hn)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hp) y.isLt)]
  | smod =>
    cases hi
    refine liftSim (binary h .smod OPCODE_SMOD smod ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      exact (smod_eq ..).symm
  | addmod =>
    cases hi
    refine liftSim (ternary h .addmod OPCODE_ADDMOD addmod ?_) hr
    · intro x y z s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      simp only [EthLib.Execution.Evm.addmod, zero_iff]
      split
      · rfl
      · rename_i hn
        have hp : 0 < z.toNat := Nat.pos_of_ne_zero (mt (zero_iff _).mp hn)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hp) z.isLt)]
  | mulmod =>
    cases hi
    refine liftSim (ternary h .mulmod OPCODE_MULMOD mulmod ?_) hr
    · intro x y z s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      simp only [EthLib.Execution.Evm.mulmod, zero_iff]
      split
      · rfl
      · rename_i hn
        have hp : 0 < z.toNat := Nat.pos_of_ne_zero (mt (zero_iff _).mp hn)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hp) z.isLt)]
  | lt =>
    cases hi
    refine liftSim (binary h .lt OPCODE_LT lessThan ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      unfold lessThan; split <;> rfl
  | gt =>
    cases hi
    refine liftSim (binary h .gt OPCODE_GT greaterThan ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      unfold greaterThan; split <;> rfl
  | slt =>
    cases hi
    refine liftSim (binary h .slt OPCODE_SLT signedLessThan ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      exact (slt_eq ..).symm
  | sgt =>
    cases hi
    refine liftSim (binary h .sgt OPCODE_SGT signedGreaterThan ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      exact (slt_eq y x).symm
  | eq =>
    cases hi
    refine liftSim (binary h .eq OPCODE_EQ equal ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      simp only [equal, BitVec.toNat_inj]; split <;> rfl
  | iszero =>
    cases hi
    refine liftSim (unary h .iszero OPCODE_ISZERO isZero ?_) hr
    · intro x s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      simp only [isZero, zero_iff]; split <;> rfl
  | and =>
    cases hi
    refine liftSim (binary h .and OPCODE_AND bitwiseAnd ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      exact (BitVec.toNat_and ..).symm
  | or =>
    cases hi
    refine liftSim (binary h .or OPCODE_OR bitwiseOr ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      exact (BitVec.toNat_or ..).symm
  | xor =>
    cases hi
    refine liftSim (binary h .xor OPCODE_XOR bitwiseXor ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      exact (BitVec.toNat_xor ..).symm
  | not =>
    cases hi
    refine liftSim (unary h .not OPCODE_NOT bitwiseNot ?_) hr
    · intro x s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      exact BitVec.toNat_not.symm
  | byte =>
    cases hi
    refine liftSim (binary h .byte OPCODE_BYTE getByte ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      exact (byte_eq ..).symm
  | shl =>
    cases hi
    refine liftSim (binary h .shl OPCODE_SHL bitwiseShl ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      unfold bitwiseShl W; split <;> simp [Nat.shiftLeft_eq]
  | shr =>
    cases hi
    refine liftSim (binary h .shr OPCODE_SHR bitwiseShr ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      unfold bitwiseShr; split <;> simp [Nat.shiftRight_eq_div_pow]
  | sar =>
    cases hi
    refine liftSim (binary h .sar OPCODE_SAR bitwiseSar ?_) hr
    · intro x y s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      exact (sar_eq ..).symm
  | clz =>
    cases hi
    refine liftSim (unary h .clz OPCODE_CLZ countLeadingZeros ?_) hr
    · intro x s p m
      simp only [execI, Step.next.injEq, Machine.mk.injEq, List.cons.injEq, and_true, true_and]
      exact (clz_eq ..).symm
  | pop => cases hi; exact liftSim (pop_sim h) hr
  | jumpdest => cases hi; exact liftSim (jumpdest_sim h) hr
  | callvalue => cases hi; exact liftSim (callvalue_sim h env) hr
  | calldatasize => cases hi; exact liftSim (cdsize_sim h env) hr
  | calldataload => cases hi; exact liftSim (cdload_sim h env) hr
  | jump => cases hi; exact liftSim (jump_sim h) hr
  | jumpi => cases hi; exact liftSim (jumpi_sim h) hr
  | mload => cases hi; exact liftSim (mload_sim h) hr
  | mstore => cases hi; exact liftSim (mstore_sim h) hr
  | mstore8 => cases hi; exact liftSim (mstore8_sim h) hr
  | mcopy => cases hi; exact liftSim (mcopy_sim h) hr
  | codecopy => cases hi; exact liftSim (codecopy_sim h) hr
  | calldatacopy => cases hi; exact liftSim (cdcopy_sim h env) hr
  | keccak256 => cases hi; exact liftSim (keccak_sim h env) hr
  | «return» => cases hi; exact liftSim (ret_sim h) hr
  | revert => cases hi; exact liftSim (revert_sim h) (by
      simp only [dispatch,instruction,returnOpStep,Late.byzantium,ite_true] at hr; exact hr)
  | exp => cases hi; exact liftSim (exp_sim h) hr
  | extcodecopy => cases hi; exact liftSim (extcodecopy_sim h (acc rfl)) hr
  | push v => cases hi; exact liftSim (push_sim h v) hr
  | dup v => cases hi; exact liftSim (dup_sim h v) hr
  | swap v => cases hi; exact liftSim (swap_sim h v) hr
  | staticcall => cases hi; contradiction
  | _ => cases hi

end Osaka
