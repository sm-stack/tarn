import Bridge.Jump

namespace Osaka
open EthLib.Base EthLib.Execution.Evm Adder
abbrev Opcode := EthLib.Execution.Evm.Op
abbrev Frame := Evm .fusaka Nat
abbrev Result := StepResult .fusaka Nat

def fixed : Opcode → Option Instr
  | .add => some .add
  | .mul => some .mul
  | .sub => some .sub
  | .div => some .div
  | .sdiv => some .sdiv
  | .smod => some .smod
  | .exp => some .exp
  | .slt => some .slt
  | .sgt => some .sgt
  | .sar => some .sar
  | .byte => some .byte
  | .mod => some .mod
  | .addmod => some .addmod
  | .mulmod => some .mulmod
  | .lt => some .lt
  | .gt => some .gt
  | .eq => some .eq
  | .iszero => some .iszero
  | .and => some .and
  | .or => some .or
  | .xor => some .xor
  | .not => some .not
  | .shl => some .shl
  | .shr => some .shr
  | .clz => some .clz
  | .keccak256 => some .keccak
  | .callvalue => some .callvalue
  | .calldataload => some .cdload
  | .calldatasize => some .cdsize
  | .calldatacopy => some .cdcopy
  | .codecopy => some .codecopy
  | .extcodecopy => some .extcodecopy
  | .pop => some .pop
  | .mload => some .mload
  | .mstore => some .mstore
  | .mstore8 => some .mstore8
  | .jump => some .jump
  | .jumpi => some .jumpi
  | .jumpdest => some .jumpdest
  | .mcopy => some .mcopy
  | .«return» => some .ret
  | .staticcall => some .staticcall
  | .revert => some .revert
  | .dup i => some (.dup (i.val+1))
  | .swap i => some (.swap (i.val+1))
  | _ => none

def translate (e : Frame) (op : Opcode) : Option (Instr × Nat) :=
  match op with
  | .push i => some (.push (pushData e.code e.pc i.val).toNat, 1 + i.val)
  | _ => (fixed op).map (·, 1)

set_option maxHeartbeats 5000000 in
theorem table : ∀ i : Fin 256,
    let op := EthLib.Execution.Evm.Op.ofByte .fusaka (UInt8.ofNat i.val)
    if h : 95 ≤ i.val ∧ i.val ≤ 127 then
      op = some (.push ⟨i.val-95, by omega⟩)
    else op.bind fixed = opInstr i.val := by
  decide +kernel

theorem drop_eq (l : List Nat) (n : Nat) : Adder.drop n l = l.drop n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => cases l <;> simp [Adder.drop, ih]

theorem split_eq (l : List Nat) (n : Nat) {h t : List Nat} (hs : splitN n l = some (h,t)) :
    n ≤ l.length ∧ h = l.take n := by
  induction n generalizing l h with
  | zero => simp [splitN] at hs; simp [hs.1]
  | succ n ih =>
    cases l with
    | nil => simp [splitN] at hs
    | cons x l =>
      rw [splitN] at hs
      split at hs
      · rename_i a b he
        cases hs
        obtain ⟨hl, rfl⟩ := ih l he
        simp [hl]
      · cases hs

def dispatch (op : Opcode) (e : Frame) : Except EvmError Result :=
  match instruction .fusaka op with
  | some run => .next <$> run e
  | none => match messageInstruction .fusaka op with
    | some run => run e
    | none => .error (.unspecifiedOpcode op.toByte)

theorem decode_eq (e : Frame) {i : Instr} {n : Nat}
    (h : decode (Adder.drop e.pc (bytes e.code)) = some (i,n)) :
    ∃ op, translate e op = some (i,n) ∧ EthLib.Execution.Evm.step .fusaka e = dispatch op e := by
  rw [drop_eq] at h
  by_cases hp : e.pc < e.code.size
  · have ht := table ⟨_, e.code[e.pc].toNat_lt⟩
    dsimp only at ht
    rw [UInt8.ofNat_toNat] at ht
    rw [front _ hp, decode] at h
    have run (op : Opcode) (ho : EthLib.Execution.Evm.Op.ofByte .fusaka e.code[e.pc] = some op)
        (hi : translate e op = some (i,n)) :
        EthLib.Execution.Evm.step .fusaka e = dispatch op e := by
      simp only [EthLib.Execution.Evm.step, stepWith, dite_eq_left hp, ho, id]
      cases op <;> first | rfl | cases hi
    split at h
    · rename_i range
      rw [dite_eq_left range] at ht
      split at h
      · rename_i a b hs
        split at h <;> cases h
        obtain ⟨len, rfl⟩ := split_eq _ _ hs
        rw [List.length_drop, length_bytes] at len
        have hpush (n : Nat) (bound : n ≤ 32) (fits : n ≤ e.code.size - (e.pc+1)) :
            (pushData e.code e.pc n).toNat = beNat (((bytes e.code).drop (e.pc+1)).take n) 0 := by
          unfold pushData bufferRead
          rw [read_eq _ (by rw [← length_bytes, padded, len_at]; exact bound), padded]
          congr 1
          apply List.ext_getElem?
          intro j
          rw [get_at, mem_mod, List.getElem?_take, List.getElem?_drop]
          split
          · rw [mem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_bytes]; omega)]
            rfl
          · rfl
        refine ⟨_, ?_, run _ ht ?_⟩ <;> simp only [translate, hpush _ (by omega) len, Nat.add_comm 1]
      · cases h
    · rename_i range
      rw [dite_eq_right range] at ht
      split at h
      · rename_i a ha
        cases h
        rw [ha] at ht
        obtain ⟨op, ho, hi⟩ := Option.bind_eq_some_iff.mp ht
        have tr : translate e op = some (i, 1) := by
          unfold translate
          split
          · cases hi
          · rw [hi]; rfl
        exact ⟨op,tr,run op ho tr⟩
      · cases h
  · rw [List.drop_eq_nil_of_le (by rw [length_bytes]; omega), decode] at h
    cases h

end Osaka
