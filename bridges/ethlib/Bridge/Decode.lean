import Bridge.Jump

namespace Osaka
open EthLib.Base EthLib.Execution.Evm Tarn
abbrev Opcode := EthLib.Execution.Evm.Op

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

/-- Osaka, or a fork after it. -/
class Late (fork : Fork) : Prop where
  late : .fusaka ≤ fork

instance : Late .fusaka := ⟨by decide⟩
instance : Late .glamsterdam := ⟨by decide⟩

theorem Late.since {fork early : Fork} [Late fork] (h : early ≤ .fusaka) : early ≤ fork :=
  Nat.le_trans h Late.late

section
variable {fork : Fork} [Late fork]
theorem Late.homestead : .homestead ≤ fork := Late.since (by decide)
theorem Late.tangerineWhistle : .tangerineWhistle ≤ fork := Late.since (by decide)
theorem Late.spuriousDragon : .spuriousDragon ≤ fork := Late.since (by decide)
theorem Late.byzantium : .byzantium ≤ fork := Late.since (by decide)
theorem Late.constantinople : .constantinople ≤ fork := Late.since (by decide)
theorem Late.istanbul : .istanbul ≤ fork := Late.since (by decide)
theorem Late.berlin : .berlin ≤ fork := Late.since (by decide)
theorem Late.london : .london ≤ fork := Late.since (by decide)
theorem Late.paris : .paris ≤ fork := Late.since (by decide)
theorem Late.shapella : .shapella ≤ fork := Late.since (by decide)
theorem Late.dencun : .dencun ≤ fork := Late.since (by decide)
theorem Late.pectra : .pectra ≤ fork := Late.since (by decide)
theorem Late.merged : ¬ fork < .paris := Nat.not_lt_of_le Late.paris
end

/-- What the bridge asks of a meter beyond its laws: a charge of execution gas
    is paid from the gas that GAS reads. -/
class Exact (Meter : Type) [GasMeter Meter] : Prop where
  left : ∀ {m n : Meter} {a : Nat}, GasMeter.charge m a = .ok n → a ≤ GasMeter.gasLeft m

instance : Exact Nat where
  left h := by
    simp only [GasMeter.charge] at h
    split at h
    · cases h
    · exact Nat.le_of_not_lt ‹_›

instance : Exact StateGasMeter where
  left h := by
    simp only [StateGasMeter.charge,GasMeter.charge] at h
    split at h
    · cases h
    · exact Nat.le_of_not_lt ‹_›

/-- No fork after Osaka changes an opcode of Osaka. -/
theorem kept {fork : Fork} [Late fork] {b : UInt8} {op : Opcode}
    (h : EthLib.Execution.Evm.Op.ofByte .fusaka b = some op) :
    EthLib.Execution.Evm.Op.ofByte fork b = some op := by
  obtain ⟨at_,early⟩ := Option.filter_eq_some_iff.mp h
  exact Option.filter_eq_some_iff.mpr ⟨at_,decide_eq_true (Late.since (of_decide_eq_true early))⟩

/-- A new one is none that the stateless model has. -/
theorem added {fork : Fork} {b : UInt8} {op : Opcode}
    (h : EthLib.Execution.Evm.Op.ofByte fork b = some op) :
    EthLib.Execution.Evm.Op.ofByte .fusaka b = some op ∨ fixed op = none := by
  have at_ := (Option.filter_eq_some_iff.mp h).1
  by_cases early : op.since ≤ .fusaka
  · exact .inl (Option.filter_eq_some_iff.mpr ⟨at_,decide_eq_true early⟩)
  · refine .inr ?_
    cases op <;> first
      | rfl
      | exact absurd (by decide) early
      | exact absurd (show Fork.frontier ≤ .fusaka by decide) early

set_option maxHeartbeats 5000000 in
private theorem osaka_table : ∀ i : Fin 256,
    let op := EthLib.Execution.Evm.Op.ofByte .fusaka (UInt8.ofNat i.val)
    if h : 95 ≤ i.val ∧ i.val ≤ 127 then
      op = some (.push ⟨i.val-95, by omega⟩)
    else op.bind fixed = opInstr i.val := by decide +kernel

theorem table (fork : Fork) [Late fork] (i : Fin 256) :
    let op := EthLib.Execution.Evm.Op.ofByte fork (UInt8.ofNat i.val)
    if h : 95 ≤ i.val ∧ i.val ≤ 127 then
      op = some (.push ⟨i.val-95, by omega⟩)
    else op.bind fixed = opInstr i.val := by
  have base := osaka_table i
  dsimp only at base ⊢
  split at base
  · rename_i range; rw [dite_eq_left range]; exact kept base
  · rename_i range; rw [dite_eq_right range,← base]
    cases new : EthLib.Execution.Evm.Op.ofByte fork (UInt8.ofNat i.val) with
    | none =>
      cases old : EthLib.Execution.Evm.Op.ofByte .fusaka (UInt8.ofNat i.val) with
      | none => rfl
      | some => rw [kept old] at new; cases new
    | some op =>
      rcases added new with old | no
      · rw [old]
      · cases old : EthLib.Execution.Evm.Op.ofByte .fusaka (UInt8.ofNat i.val) with
        | none => exact no
        | some => rw [kept old] at new; cases new; rfl

/-- The frames, steps and messages of Osaka. -/
abbrev Frame := Evm .fusaka Nat
abbrev Result := StepResult .fusaka Nat
abbrev Msg := Message .fusaka

/-! The same under Glamsterdam, with the state gas of EIP-8037. -/
abbrev Glamsterdam.Frame := Evm .glamsterdam StateGasMeter
abbrev Glamsterdam.Msg := Message .glamsterdam

/-- The meter that a fork has. EthLib types a frame with any meter, but one of
    Glamsterdam that counts no state gas is no frame of the chain. The meter
    follows from the fork, so `start msg t u g` needs no annotation. -/
class Metered (fork : Fork) (Meter : outParam Type) : Prop where
  pair : (fork < .glamsterdam ∧ Meter = Nat) ∨ (.glamsterdam ≤ fork ∧ Meter = StateGasMeter)

instance : Metered .fusaka Nat := ⟨.inl ⟨by decide,rfl⟩⟩
instance : Metered .glamsterdam StateGasMeter := ⟨.inr ⟨by decide,rfl⟩⟩

/-- No other instance can give Glamsterdam another meter. -/
theorem Metered.glamsterdam {Meter : Type} [h : Metered .glamsterdam Meter] : Meter = StateGasMeter :=
  h.pair.elim (fun early => absurd early.1 (by decide)) (·.2)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

/-- Look up the step of an opcode, past the checks of the fork. -/
macro "look_up" : tactic => `(tactic| (
  simp only [instruction,stackOnlyStep,controlFlowStep,memoryDataStep,returnOpStep,environmentStep,
    accountStep,storageStep,transientStorageStep,logOpStep,selfdestructOpStep,messageInstruction,
    callInstruction,callInstructionFor,createInstruction,Late.homestead,Late.byzantium,
    Late.constantinople,Late.istanbul,Late.london,Late.paris,Late.dencun,↓reduceIte,↓reduceDIte]
  rfl))

def translate (e : Evm fork Meter) (op : Opcode) : Option (Instr × Nat) :=
  match op with
  | .push i => some (.push (pushData e.code e.pc i.val).toNat, 1 + i.val)
  | _ => (fixed op).map (·, 1)

theorem drop_eq (l : List Nat) (n : Nat) : Tarn.drop n l = l.drop n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => cases l <;> simp [Tarn.drop, ih]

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

def dispatch (op : Opcode) (e : Evm fork Meter) : Except EvmError (StepResult fork Meter) :=
  match instruction fork op with
  | some run => .next <$> run e
  | none => match messageInstruction fork op with
    | some run => run e
    | none => .error (.unspecifiedOpcode op.toByte)

theorem decode_eq (e : Evm fork Meter) {i : Instr} {n : Nat}
    (h : decode (Tarn.drop e.pc (bytes e.code)) = some (i,n)) :
    ∃ op, translate e op = some (i,n) ∧ EthLib.Execution.Evm.step fork e = dispatch op e := by
  rw [drop_eq] at h
  by_cases hp : e.pc < e.code.size
  · have ht := table fork ⟨_, e.code[e.pc].toNat_lt⟩
    dsimp only at ht
    rw [UInt8.ofNat_toNat] at ht
    rw [front _ hp, decode] at h
    have run (op : Opcode) (ho : EthLib.Execution.Evm.Op.ofByte fork e.code[e.pc] = some op)
        (hi : translate e op = some (i,n)) :
        EthLib.Execution.Evm.step fork e = dispatch op e := by
      simp only [EthLib.Execution.Evm.step, stepWith, dite_eq_left hp, ho, id]
      cases op <;> first | rfl | (cases hi; done) | (
        simp only [dispatch,instruction,messageInstruction,returnOpStep,callInstruction,callInstructionFor,
          Late.byzantium,ite_true]
        rfl)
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
