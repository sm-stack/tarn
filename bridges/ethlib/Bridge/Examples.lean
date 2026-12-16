import Bridge

namespace Osaka.Examples
open EthLib.Execution.Evm Adder
open EthLib.Execution.State (TransactionState)

private theorem advance_run {e f : Frame} {b : Nat} (h : e.gas ≤ b) (live : e.running = true)
    (hs : EthLib.Execution.Evm.step .fusaka e = .ok (.next f)) :
    execute b e h = execute b f
      (Nat.le_trans (gasHeld_le_of_measure_lt (step_decreases _ live hs)) h) := by
  unfold execute runFrame
  rw [runFrameWith.eq_1, dite_eq_left live]
  split
  · rename_i he; rw [hs] at he; cases he
  · rename_i he; rw [hs] at he; cases he; rfl
  · rename_i he; rw [hs] at he; cases he

private theorem end_run {e : Frame} {b : Nat} (h : e.gas ≤ b) (halted : e.running = false) :
    execute b e h = .ok e := by
  unfold execute runFrame
  rw [runFrameWith.eq_1, dite_eq_right (by simp [halted])]
  rfl

def exampleCode : ByteArray := ⟨#[0x58, 0x5f, 0x5f, 0xf3]⟩

private theorem step_at {e : Frame} {op : Opcode}
    (hp : e.pc < e.code.size)
    (ho : EthLib.Execution.Evm.Op.ofByte .fusaka e.code[e.pc] = some op)
    {run : Frame → Except EvmError Frame} (inst : instruction .fusaka op = some run)
    {f} (effect : run e = .ok f) :
    EthLib.Execution.Evm.step .fusaka e = .ok (.next f) := by
  simp only [EthLib.Execution.Evm.step, stepWith, dite_eq_left hp, ho, inst, effect]
  rfl

-- PC, PUSH0, PUSH0, RETURN. No calls and no dependence on transaction state.
set_option maxHeartbeats 250000 in
theorem coverage_needed (msg : Msg) (s : TransactionState) (u : Substate) (cd : Call) :
    (∃ z, Executes {msg with code := exampleCode} s u 6 z ∧
      z.running = false ∧ z.error = none ∧ z.output = .empty ∧ z.pc = 3) ∧
    (∀ y, ¬ Runs cd (bytes exampleCode) y) := by
  constructor
  · let a := start {msg with code := exampleCode} s u 6
    let b := {a with pc := 1, stack := ⟨[0], by decide⟩, gas := 4}
    let c := {a with pc := 2, stack := ⟨[0,0], by decide⟩, gas := 2}
    let d := {a with pc := 3, stack := ⟨[0,0,0], by decide⟩, gas := 0}
    let z := {b with pc := 3, gas := 0, running := false}
    refine ⟨z, ?_, rfl, rfl, rfl, rfl⟩
    change execute 6 a _ = .ok z
    have pc : EthLib.Execution.Evm.Op.ofByte .fusaka 0x58 = some .pc := by decide +kernel
    have push : EthLib.Execution.Evm.Op.ofByte .fusaka 0x5f = some (.push 0) := by decide +kernel
    have ret : EthLib.Execution.Evm.Op.ofByte .fusaka 0xf3 = some .«return» := by decide +kernel
    have ab := step_at (e := a) (f := b)
      (run := readFrame GasCosts.OPCODE_PC (fun e => BitVec.ofNat 256 e.pc))
      (show 0 < 4 by decide) pc rfl (by
        simp only [readFrame, chargeGas, GasMeter.charge, pushWord, Stack.push,
          bindIf, bindDif, bindOk, bindErr, Pure.pure, Except.pure, advance, b, a,
          start, startFrame, Stack.empty]
        rfl)
    have bc := step_at (e := b) (f := c) (run := pushN 0) (show 1 < 4 by decide) push rfl (by
        simp only [pushN, chargeGas, GasMeter.charge, pushWord, Stack.push,
          bindIf, bindDif, bindOk, bindErr, Pure.pure, Except.pure, advance, c, b, a,
          start, startFrame, Stack.empty]
        rfl)
    have cd' := step_at (e := c) (f := d) (run := pushN 0) (show 2 < 4 by decide) push rfl (by
        simp only [pushN, chargeGas, GasMeter.charge, pushWord, Stack.push,
          bindIf, bindDif, bindOk, bindErr, Pure.pure, Except.pure, advance, d, c, a,
          start, startFrame, Stack.empty]
        rfl)
    have dz := step_at (e := d) (f := z) (run := returnStep) (show 3 < 4 by decide) ret rfl (by
        simp only [returnStep, haltWithOutput, popWord, Stack.pop, chargeGasAndMemory,
          chargeGas, GasMeter.charge, bindIf, bindOk, bindErr, Pure.pure, Except.pure, z, d, b, a,
          start, startFrame, Stack.empty]
        rfl)
    exact (advance_run (b := 6) (Nat.le_refl _) rfl ab).trans <|
      (advance_run (b := 6) (by exact show 4 ≤ 6 by decide) rfl bc).trans <|
      (advance_run (b := 6) (by exact show 2 ≤ 6 by decide) rfl cd').trans <|
      (advance_run (b := 6) (Nat.zero_le _) rfl dz).trans (end_run (Nat.zero_le _) rfl)
  · rintro y ⟨_|fuel,h⟩
    · cases h
    · rw [exec] at h
      have fail : Adder.step cd (bytes exampleCode) fresh = .fail := rfl
      unfold fresh at fail
      rw [fail] at h
      cases h

theorem unsupported :
    [0x00,0x0b,0x3f,0x58,0xfe].map opInstr = List.replicate 5 none := by decide +kernel

theorem short_push :
    decode [0x61, 0x12] = none ∧
    (pushData ⟨#[0x61, 0x12]⟩ 0 2).toNat = 0x1200 := by decide +kernel

theorem nonbyte_push : decode [0x61, 0xff, 256] = none ∧
    decode [0x61, 0xff, 0xff] = some (.push 65535, 3) := by decide +kernel

theorem raw_return (cd : Call) :
    Runs cd [0x60, 1, 0x5f, 0xf3] (.raw [0]) ∧
    ∀ ws, ¬ Runs cd [0x60, 1, 0x5f, 0xf3] (.returns ws) := by
  refine ⟨⟨3, rfl⟩, ?_⟩
  rintro ws ⟨fuel, h⟩
  have longer := exec_more _ _ _ 3 _ _ h
  have raw := exec_more cd [0x60, 1, 0x5f, 0xf3] 3 fuel fresh (.raw [0]) rfl
  rw [Nat.add_comm] at longer
  unfold fresh at raw
  rw [raw] at longer
  cases longer

theorem precompile_table (n : Nat) :
    (Precompile.ofAddr n).isSome = Precompiles.isPrecompile .fusaka n := by
  unfold Precompile.ofAddr
  split <;> try rfl
  have absent : Precompiles.addedAt n = none := by
    unfold Precompiles.addedAt
    split <;> first | rfl | contradiction
  simp [Precompiles.isPrecompile, absent]

theorem high_address (cd : Call) (addr : Nat) (high : addr ≥ 2^160) :
    execI cd [] .staticcall 1 ⟨0,[W-1,addr,0,0,0,32],fun _ => 0⟩ = .fail ∧
    Precompile.ofAddr (2^160 + 4) = none ∧
    EthLib.Base.toAddressMasked (BitVec.ofNat 256 (2^160 + 4)) =
      EthLib.Base.toAddressMasked 4 ∧ Precompile.ofAddr 4 = some .identity := by
  constructor
  · simp [execI, high]
  · decide +kernel

-- Adder has no corresponding transition at these Osaka instructions.
theorem missing_steps (cd : Call) (e : Frame) (hp : e.pc < e.code.size)
    (op : e.code[e.pc] = 0x00 ∨ e.code[e.pc] = 0x0b ∨ e.code[e.pc] = 0x3f ∨
      e.code[e.pc] = 0xfe) :
    Adder.step cd (bytes e.code) (view e) = .fail ∧
    EthLib.Execution.Evm.step .fusaka e =
      (if e.code[e.pc] = 0x00 then StepResult.next <$> stopStep e
       else if e.code[e.pc] = 0x0b then
         StepResult.next <$> binaryOp GasCosts.OPCODE_SIGNEXTEND signextend e
       else if e.code[e.pc] = 0x3f then StepResult.next <$> extcodehashStep e
       else .error (.invalidOpcode 0xfe)) := by
  have pc : (view e).pc = e.pc := rfl
  rw [Adder.step,pc,drop_eq,front _ hp]
  simp only [EthLib.Execution.Evm.step, stepWith, dite_eq_left hp]
  rcases op with h | h | h | h <;> rw [h] <;> exact ⟨rfl,rfl⟩

theorem fallthrough (cd : Call) (e : Frame) (hp : e.code.size ≤ e.pc) :
    Adder.step cd (bytes e.code) (view e) = .fail ∧
    EthLib.Execution.Evm.step .fusaka e = (StepResult.next <$> stopStep e) := by
  have pc : (view e).pc = e.pc := rfl
  rw [Adder.step,pc,drop_eq,List.drop_eq_nil_of_le (by simpa)]
  simp only [EthLib.Execution.Evm.step, stepWith, dite_eq_right (Nat.not_lt.mpr hp)]
  exact ⟨rfl,rfl⟩

-- Compile the zero-output graph (a single line "O") with
-- adder lean empty.graph out empty. The checked runtime is 5f5ff3.
def emptyCode : ByteArray := ⟨#[0x5f, 0x5f, 0xf3]⟩
def emptyEntry (_ : Call) : May (List Nat) := .ok []

theorem emptyBytecode (cd : Call) :
    Runs cd (bytes emptyCode) (Outcome.of (emptyEntry cd)) := ⟨3, rfl⟩

def inputOf (m : Msg) : Call :=
  ⟨mem m.data, m.data.size, m.value.toNat,
    {hash := fun ns => (keccak ⟨(ns.map UInt8.ofNat).toArray⟩).toNat}⟩

private theorem input_ok (m : Msg) (s : TransactionState) (u : Substate) (g : Nat) :
    Inputs (inputOf m) (start m s u g) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro b
  have roundtrip : (bytes b).map UInt8.ofNat = b.data.toList := by
    simp [bytes, List.map_map, Function.comp_def]
  simp only [inputOf, roundtrip]
  exact Nat.mod_eq_of_lt (keccak b).isLt

-- Only ordinary steps with no account reads or children are reachable.
private inductive LocalRun : Frame → Prop where
  | halt {e} (h : e.running = false) : LocalRun e
  | next {e f} (step : EthLib.Execution.Evm.step .fusaka e = .ok (.next f))
      (localOp : ∀ n, decode (Adder.drop e.pc (bytes e.code)) ≠ some (.extcodecopy,n))
      (noCall : ¬ AtCall e) (tail : LocalRun f) : LocalRun e

private theorem LocalRun.reachable {root result e z : Frame} (run : LocalRun root)
    (vis : Visit root result e z) : LocalRun e := by
  induction vis with
  | start => exact run
  | next _ live step _ ih =>
    cases ih with
    | halt h => simp [h] at live
    | next hs _ _ tail => rw [hs] at step; cases step; exact tail
  | resume _ live step _ _ _ ih | enter _ live step _ _ _ _ _ ih =>
    cases ih with
    | halt h => simp [h] at live
    | next hs => rw [hs] at step; cases step

set_option maxHeartbeats 400000 in
theorem verified_empty (msg : Msg) (s : TransactionState) (u : Substate) :
    let m := {msg with code := emptyCode}
    ∃ z, Executes m s u 4 z ∧ z.error = none ∧
      Inputs (inputOf m) (start m s u 4) ∧ Matching (inputOf m).chain (start m s u 4) z false ∧
      Discipline (start m s u 4) z ∧
      ∃ ws, emptyEntry (inputOf m) = .ok ws ∧ Runs (inputOf m) (bytes emptyCode) (.returns ws) ∧
        bytes z.output = wordsBytes ws := by
  intro m
  let a := start m s u 4
  let b := {a with pc := 1, stack := ⟨[0], by decide⟩, gas := 2}
  let c := {a with pc := 2, stack := ⟨[0,0], by decide⟩, gas := 0}
  let z := {a with pc := 2, gas := 0, running := false}
  have push : EthLib.Execution.Evm.Op.ofByte .fusaka 0x5f = some (.push 0) := by decide +kernel
  have ret : EthLib.Execution.Evm.Op.ofByte .fusaka 0xf3 = some .«return» := by decide +kernel
  have ab := step_at (e := a) (f := b) (run := pushN 0) (show 0 < 3 by decide) push rfl (by
    simp only [pushN, chargeGas, GasMeter.charge, pushWord, Stack.push, bindDif,
      bindIf, bindOk, bindErr, Pure.pure, Except.pure, advance, b, a, start, startFrame, Stack.empty]
    rfl)
  have bc := step_at (e := b) (f := c) (run := pushN 0) (show 1 < 3 by decide) push rfl (by
    simp only [pushN, chargeGas, GasMeter.charge, pushWord, Stack.push, bindDif,
      bindIf, bindOk, bindErr, Pure.pure, Except.pure, advance, c, b, a, start, startFrame, Stack.empty]
    rfl)
  have cz := step_at (e := c) (f := z) (run := returnStep) (show 2 < 3 by decide) ret rfl (by
    simp only [returnStep, haltWithOutput, popWord, Stack.pop, chargeGasAndMemory, chargeGas, GasMeter.charge,
      bindIf, bindOk, bindErr, Pure.pure, Except.pure, c, a, z, start, startFrame, Stack.empty]
    rfl)
  have execOk : Executes m s u 4 z :=
    (advance_run (b := 4) (Nat.le_refl _) rfl ab).trans <|
    (advance_run (b := 4) (show 2 ≤ 4 by decide) rfl bc).trans <|
    (advance_run (b := 4) (Nat.zero_le _) rfl cz).trans (end_run (Nat.zero_le _) rfl)
  have trace : LocalRun a := by
    refine .next ab ?_ ?_ (.next bc ?_ ?_ (.next cz ?_ ?_ (.halt rfl)))
    all_goals simp [AtCall, c, b, a, start, startFrame, emptyCode, m, bytes, Adder.drop, decode, opInstr, splitN]
  have matchesEnv : Matching (inputOf m).chain a z false := by
    intro e t vis live _
    cases trace.reachable vis with
    | halt h => simp [h] at live
    | next _ op nc => exact ⟨fun _ _ n h => (op n h).elim, fun h => (nc h).elim⟩
  have discipline : Discipline a z := by
    intro e t f vis live call
    cases trace.reachable vis with
    | halt h => simp [h] at live
    | next _ _ nc => exact (nc call).elim
  have env := input_ok m s u 4
  exact ⟨z, execOk, rfl, env, matchesEnv, discipline,
    verified_bytecode emptyEntry emptyBytecode 4 rfl env execOk matchesEnv discipline rfl⟩

end Osaka.Examples
