/- Tarn.Machine beside the stock machine of Evm.lean, and by example.

   1. A closed call computes what `exec` does, also read the other way: where
      the callees hold stock instructions alone, its answer is one of `exec`.
   2. SIGNEXTEND, which the stock machine does not have.
   3. A stock theorem about code with a table or satellites holds in it
      under the `codeAt` equations that the theorem has today.

   Then the lines that revm runs too, and what Machine.lean imports. That a
   stock step and a stock run are its own is in Proof/Machine. -/
import Tarn.Proof.Machine
import Lean.Elab.Command

namespace Tarn.EVM
open Tx (TxCall Own Run Question)
open Kernel (wordBytes_eq bytesOf_lt)

/-! ### 1. Closed calls, the other way -/

instance (ch : Chain) (i : Tarn.Instr) (stack : List Nat) : Decidable (Opens ch i stack) := by
  unfold Opens
  split
  · exact inferInstance
  · exact match ch.codeAt _ with | [] => isTrue rfl | _ :: _ => isFalse nofun
  · exact isFalse id

/-- The instructions in the image of `ofStock`. -/
def stock : Instr → Bool
  | .stop | .signextend | .address | .balance | .origin | .caller | .gasprice | .extcodesize | .retsize
  | .retcopy | .extcodehash | .blockhash | .coinbase | .timestamp | .number | .prevrandao | .gaslimit
  | .chainid | .selfbalance | .basefee | .blobhash | .blobbasefee | .sload | .sstore | .gas | .tload
  | .tstore | .log _ | .create | .call | .callcode | .delegatecall | .create2 | .selfdestruct => false
  | _ => true

theorem stock_of (i : Tarn.Instr) : stock (ofStock i) = true := by cases i <;> rfl

/-- Only instructions that the stock machine has. -/
def OnlyStock (code : List Nat) : Prop := ∀ pc i n, fetch code pc = some (i,n) → ∃ j, i = ofStock j

theorem only_decode {code : List Nat} (only : OnlyStock code) {pc n : Nat} {i : Instr}
    (f : fetch code pc = some (i,n)) :
    ∃ j k, Tarn.decode (Tarn.drop pc code) = some (j,k) ∧ i = ofStock j ∧ n = pc+k := by
  obtain ⟨j,rfl⟩ := only pc i n f
  rw [drop_eq]
  unfold fetch at f
  cases bs : code.drop pc with
  | nil => rw [bs] at f; cases f
  | cons op rest =>
    rw [bs] at f
    cases p : isPush op with
    | true =>
      rw [push_bytes op rest p]
      simp only [decode,p,ite_true] at f ⊢
      split at f
      · rename_i c
        simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at f
        obtain ⟨e,rfl⟩ := f
        exact ⟨.push _,_,by rw [ite_eq_left c]; rfl,e.symm,rfl⟩
      · cases f
    | false =>
      have p' := of_decide_eq_false p
      simp only [decode,p,Bool.false_eq_true,ite_false,Option.map_map] at f
      simp only [Tarn.decode,p',ite_false]
      cases t : opInstr op with
      | some k =>
        rw [opcode_stock op p k t] at f
        simp only [Option.map_some,Function.comp,Option.some.injEq,Prod.mk.injEq] at f
        exact ⟨k,1,rfl,f.1.symm,f.2.symm⟩
      | none =>
        exfalso
        have table : ∀ op : Fin 256, isPush op = false → opInstr op = none →
            ∀ j, opcode op = some (ofStock j) → False := by
          have t : ∀ op : Fin 256, isPush op = false → opInstr op = none →
              (opcode op).all (fun i => !(stock i)) = true := by decide +kernel
          intro op p n j h
          have := t op p n
          rw [h] at this
          simp only [Option.all_some,Bool.not_eq_true'] at this
          rw [stock_of] at this
          cases this
        by_cases lt : op < 256
        · cases o : opcode op with
          | none => rw [o] at f; cases f
          | some i =>
            rw [o] at f
            simp only [Option.map_some,Function.comp,Option.some.injEq,Prod.mk.injEq] at f
            exact table ⟨op,lt⟩ p t j (f.1 ▸ o)
        · rw [opcode_big op (by omega)] at f; cases f

/-- And only what `exec` computes, where nothing else is run. -/
theorem closed_exec (ch : Chain) (sat : ∀ a, OnlyStock (ch.codeAt a)) : ∀ (fuel : Nat) (cd : TxCall)
    (code : List Nat) (m : State) (a : Bool × List Nat), cd.chain = ch → OnlyStock code →
    closed cd code fuel m = some a →
    ∃ out, exec cd.toCall code fuel ⟨m.pc,m.stack,m.mem⟩ = some out ∧ said out = a
  | 0, _, _, _, _, _, _, h => by cases h
  | n+1, cd, code, m, a, chain, only, h => by
    rw [closed] at h
    split at h
    · cases h
    unfold step at h
    cases f : fetch code m.pc with
    | none => rw [f] at h; cases h
    | some x =>
      obtain ⟨i,pc⟩ := x
      obtain ⟨j,k,d,rfl,rfl⟩ := only_decode only f
      simp only [f] at h
      by_cases opens : Opens cd.chain j m.stack
      · obtain ⟨q,r,e⟩ := base_asks cd code m (m.pc+k) j opens
        rw [e] at h; cases h
      have b := base_step cd code m (m.pc+k) j opens
      have s : Tarn.step cd.toCall code ⟨m.pc,m.stack,m.mem⟩ =
          execI cd.toCall code j (m.pc+k) ⟨m.pc,m.stack,m.mem⟩ := by simp only [Tarn.step,d]
      rw [exec,s]
      cases e : execI cd.toCall code j (m.pc+k) ⟨m.pc,m.stack,m.mem⟩ with
      | next m' =>
        rw [e] at b
        obtain ⟨r,_,b⟩ := b
        rw [b] at h
        exact closed_exec ch sat n cd code _ a chain only h
      | done o =>
        rw [e] at b
        rw [show execute _ _ _ _ _ = _ from b] at h
        refine ⟨o,rfl,?_⟩
        cases o <;> simp only [ended,answer,Kernel.flatMap_wordBytes,Option.some.injEq] at h <;> exact h
      | invoke input target r =>
        rw [e] at b
        obtain ⟨cd',r',b,same,back⟩ := b
        subst same
        obtain ⟨at_,chain'⟩ := invokes e
        rw [b] at h
        dsimp only at h
        cases c : closed cd' target n (start blank) with
        | none => rw [c] at h; cases h
        | some y =>
          rw [c] at h
          obtain ⟨o,ran,rfl⟩ := closed_exec ch sat n cd' target (start blank) y (chain'.trans chain)
            (by obtain ⟨w,rfl⟩ := at_; exact chain ▸ sat w) c
          dsimp only at h ⊢
          rw [show exec cd'.toCall target n ⟨0,[],fun _ => 0⟩ = some o from ran]
          rw [back o] at h
          exact closed_exec ch sat n cd code _ a chain only h
      | fail =>
        rw [e] at b
        rw [show execute _ _ _ _ _ = _ from b] at h
        cases h

/-! ### 2. SIGNEXTEND -/

/-- The same as the shifts that the compiler writes today. -/
def shifted (b x : Nat) : Nat := sarW (248 - 8*b) (wshl (248 - 8*b) x)

-- The greatest and the least number of b+1 bytes, minus one, zero, and each
-- of them under bytes that do not count.
example : ([0,1,2,15,30].all fun b =>
    let top := 2^(8*b+7)
    let junk := 0xa5 * 2^(8*b+8)
    [(top-1,top-1),(top,W-top),(2*top-1,W-1),(0,0)].all fun (x,y) =>
      signextendW b x == y && signextendW b (x+junk) == y && shifted b x == y && shifted b (x+junk) == y) = true := by
  decide +kernel
example : ([31,32,33,255,256,W-1].all fun b => [0,1,2^255-1,2^255,W-1].all fun x => signextendW b x == x) = true := by
  decide +kernel
example : signextendW 0 0x7f = 0x7f ∧ signextendW 0 0x80 = W-0x80 ∧ signextendW 0 0x17f = 0x7f ∧
    signextendW 1 0x8000 = W-0x8000 ∧ signextendW 2 0x7fffff = 0x7fffff := by decide +kernel

/-- Returns the second word of the data, extended from the byte that the
    first names. -/
def signextendCode : List Nat := [0x60,0x20,0x35,0x5f,0x35,0x0b,0x5f,0x52,0x60,0x20,0x5f,0xf3]

theorem signextend_runs (cd : TxCall) (own : Own) :
    Runs cd own signextendCode (.pure [signextendW (cd.toCall 0) (cd.toCall 0x20)] own) := by
  refine ⟨11,?_⟩
  have h : segment cd signextendCode 11 (start own) = some (.done (.pure
      [loadWord (write (fun _ => 0) 0 32 (bytesFrom (wordBytes (signextendW (cd.toCall 0) (cd.toCall 0x20))) 0)) 0] own)) := rfl
  rw [h,← storeWord_eq,Kernel.loadWord_store_same,Nat.mod_eq_of_lt (signextendW_lt ..)]



/-! ### 3. A stock theorem on a chain with its satellites

The bundle of examples/rom as `tarn build` made it: the runtime copies
two words from the account of its table. `stock` is what `tarn verify`
proves of it, `Verified.bytecode`, for the outcome `F` of the source. -/

@[irreducible] def twiddleCode : List Nat := bytesOf 144 0x600435610100811061000f575f5ffd5b604435610100811061001f575f5ffd5b9060011b61000101600290610020736bf639b5dc37f508086d90e8cab05ca7c40661fd3c6100205160f01c60243561300191099060011b61000101600290610020736bf639b5dc37f508086d90e8cab05ca7c40661fd3c6100205160f01c6064356130019109905f5260205260405ff3
def twiddleAt : Nat := 0x6bf639b5dc37f508086d90e8cab05ca7c40661fd
@[irreducible] def twiddles : List Nat := bytesOf 513 0x0000010d482094149d2f750cc72f702a611c8f23521f4b137022202f9023580ef916e40dcb2c4810000b9325252922102f0bbe203101e0267c243b0592198624a1102624391b03085f2b68113e0aab1c25139f224b2a9c2c1725462f61232d13ed0e25277f13cb2a9f23ee27000d3621890a410c72169f0976049221cd014e139420361447095c2b4a02d6296821cc240723010b9914d32c962bdb08760cd92e7b04bc0f91197a1544093e1ce221932f0f023324bd03fe24561c232910112401622d2f0bb800822e6d0ad0278318ea1cec166024d010511f4523c21eac13e426a022511a4a2f8b10f12c190fd510871c6612d527b3265d088b03bb0a900594041505c7095f23210490073d20281a5b214e2aba0a7e068929ba12c513372d280ec20c7b2e250ea42e141ce1144b0e7b1d972549273824e721c30c811dd3121819bf199900f30b152bd8109f0b1f20a50660193d1b2d2624139312ee23b424c02bd6261029f9276c07782fb01c4f01630a762c4c151f2de1179726f2134a097a09b1141a23c111642351120322dd0d83001b16910f8a1c84213d08f620b62824030529931cd82cc6094d24162a35143b2a0024622b802ff8187b2ad3067f04ec1d040519029f1eff1225066311141ce703f911ef0942220113e02181000327d801ba0dd62e5d26552e4e1f2125ac09f42de00a4f065e2eae0a062ceb14ab296124d6

theorem twiddle_runs {F : Call → Outcome}
    (stock : ∀ cd : Call, cd.chain.codeAt twiddleAt = twiddles → Tarn.Runs cd twiddleCode (F cd))
    (cd : TxCall) (rom : cd.chain.codeAt twiddleAt = twiddles) (own : Own) :
    Runs cd own twiddleCode (ended own (F cd.toCall)) :=
  runs_of_pins [(twiddleAt,twiddles)] (by decide +kernel) (List.forall_mem_singleton.mpr (by decide +kernel))
    (fun cd held => stock cd (held _ List.mem_cons_self)) cd (List.forall_mem_singleton.mpr rom) own

/-! A satellite that reads a table of its own: the code calls 0xaa, and 0xaa
returns the word that it copies from 0xcc. Only the deep `Served` covers
the copy, and the statement still has the two equations and no more. -/

def rootCode : List Nat := [0x60,0x20,0x5f,0x5f,0x5f,0x60,0xaa,0x5f,0x19,0xfa,0x60,0x20,0x5f,0xf3]
def satellite : List Nat := [0x60,0x20,0x5f,0x5f,0x60,0xcc,0x3c,0x60,0x20,0x5f,0xf3]
def table : List Nat := bytesOf 32 0x1234

open Lean Elab Tactic Meta in
theorem satellite_stock (cd : Call) (sat : cd.chain.codeAt 0xaa = satellite) (tab : cd.chain.codeAt 0xcc = table) :
    Tarn.Runs cd rootCode (.returns [0x1234]) := by
  obtain ⟨data,size,value,⟨hash,pre,codeAt⟩⟩ := cd
  have e : codeAt = fun a => if a = 0xaa then satellite else if a = 0xcc then table else codeAt a := by
    funext a
    split
    · rename_i h; rw [h]; exact sat
    split
    · rename_i h; rw [h]; exact tab
    · rfl
  rw [e]
  refine ⟨20,?_⟩
  -- By `rfl`, for the kernel alone: the elaborator is slow at it.
  run_tac do
    let goal ← getMainGoal
    let some (_,run,_) := (← whnfR (← goal.getType)).eq? | throwError "not an equation"
    goal.assign (← mkEqRefl run)

theorem satellite_runs (cd : TxCall) (sat : cd.chain.codeAt 0xaa = satellite) (tab : cd.chain.codeAt 0xcc = table)
    (own : Own) : Runs cd own rootCode (.pure [0x1234] own) :=
  runs_of_pins (F := fun _ => .returns [0x1234]) [(0xaa,satellite),(0xcc,table)] (by decide +kernel) (by decide +kernel)
    (fun cd held => satellite_stock cd (held (0xaa,_) (.head _)) (held (0xcc,_) (.tail _ (.head _))))
    cd (by simp only [List.forall_mem_cons,sat,tab,true_and]; exact nofun) own

/-- One pass over a code and over each account of its bundle. -/
def covered (l : Pins) (code : List Nat) : Bool := (code :: l.map (·.2)).all fun c => copiesKnown l.has c

-- Refused: an account that is not in the bundle, an address from the stack,
-- a PUSH that a jump goes around, and either of the first two in a satellite.
example : covered [(0xaa,satellite)] rootCode = false := by decide +kernel
example : covered [] twiddleCode = false := by decide +kernel
example : covered [(0xcc,table)] [0x60,0xcc,0x80,0x3c] = false := by decide +kernel
example : covered [(0xcc,table)] [0x60,0xcc,0x5b,0x3c] = false := by decide +kernel
example : covered [(0xaa,[0x5f,0x35,0x3c]),(0xcc,table)] rootCode = false := by decide +kernel
-- Bytes that nothing reaches may be anything, up to the next JUMPDEST. From
-- one on they may be anything again after an opcode without a stock rule.
example : covered [] [0x00,0x3c,0x3c] = true ∧ covered [] [0x00,0x5b,0x3c] = false ∧
    covered [] [0x00,0x5b,0x59,0x3c] = true := by decide +kernel

-- `passes` has the opcodes that `execI` can go on after, and no other.
example : ∀ op : Fin 256, stops op = !(isPush op || (opInstr op).any fun i => i != .jump && i != .ret && i != .revert) := by
  decide +kernel

/-! ### Closed calls by example -/

namespace Sample

/-- MSTORE at 0 and RETURN of that word. -/
def answer32 : List Nat := [0x5f,0x52,0x60,0x20,0x5f,0xf3]

/-- 0xaa returns its address. 0xbb calls it for good and returns its word.
    0xcc copies the first word of 0xaa's code. -/
def chain : Chain where
  hash _ := 0
  codeAt
    | 0xaa => 0x30 :: answer32
    | 0xbb => [0x60,0x20,0x5f,0x5f,0x5f,0x60,0xaa,0x5f,0x19,0xfa,0x60,0x20,0x5f,0xf3]
    | 0xcc => [0x60,0x20,0x5f,0x5f,0x60,0xaa,0x3c,0x60,0x20,0x5f,0xf3]
    | _ => []

def block : Tx.BlockCtx := ⟨1,2,3,4,5,6,7,8,9,10,fun _ => 0,fun _ => 0,0⟩
def frame : TxCall where
  data := fun _ => 0
  size := 0
  value := 0
  chain := chain
  caller := 1
  static := false
  self := 2
  blockCtx := block

def ask (addr : Nat) (code : List Nat) : Option (Bool × List Nat) :=
  closed (callee frame addr (fun _ => 0) 0 0) code 40 (start blank)

example : ask 0xaa (chain.codeAt 0xaa) = some (true,wordBytes 0xaa) := by decide +kernel
example : ask 0xbb (chain.codeAt 0xbb) = some (true,wordBytes 0xaa) := by decide +kernel
example : ask 0xcc (chain.codeAt 0xcc) = some (true,(0x30 :: answer32) ++ List.replicate 25 0) := by decide +kernel
-- STOP answers with no data, and the caller is the frame that calls.
example : ask 0xdd [0x00] = some (true,[]) ∧ ask 0xdd (0x33 :: answer32) = some (true,wordBytes 2) := by decide +kernel
-- No answer: SLOAD, TLOAD, SELFBALANCE, GAS, BALANCE, a call that is not
-- closed, a write of any kind, and code that the chain does not know.
example : ([[0x5f,0x54] ++ answer32,[0x5f,0x5c] ++ answer32,0x47 :: answer32,0x5a :: answer32,[0x5f,0x31] ++ answer32,
    [0x5f,0x5f,0x5f,0x5f,0x60,0xaa,0x5a,0xfa] ++ answer32,[0x5f,0x5f,0x5f,0x5f,0x5f,0x60,0xaa,0x5a,0xf1] ++ answer32,
    [0x5f,0x5f,0x55,0x00],[0x5f,0x5f,0x5d,0x00],[0x5f,0x5f,0xa0,0x00],[0x5f,0x5f,0x5f,0xf0] ++ answer32,[0x5f,0xff],
    [0x5f,0x5f,0x5f,0x60,0xee,0x3c,0x00]].all fun code => (ask 0xdd code).isNone) = true := by decide +kernel

end Sample

/-! ### The lines that revm runs

evmrun/tests/machine.rs runs each line of these files on revm and compares
the answer. Here the model answers the same lines. -/

namespace Revm

def digit (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def hex (s : String) : List Nat := go s.toList
where
  go : List Char → List Nat
    | a :: b :: rest => (16 * digit a + digit b) :: go rest
    | _ => []

/-- The fields of each line that is no comment. -/
def rows (text : String) : List (List String) :=
  ((text.splitOn "\n").filter fun l => l ≠ "" && l.front ≠ '#').map (·.splitOn " ")

/-- Calls 0x2000 with no data and `W - 1` gas. Returns whether that
    succeeded as a word, and then the whole return buffer. -/
def root : List Nat := hex "5f5f5f5f6120005f19fa5f523d5f60203e3d6020015ff3"

def call (data : List Nat) (callee : List Nat) : TxCall where
  data := fun i => data.getD i 0
  size := data.length
  value := 0
  chain := { hash := fun _ => 0, codeAt := fun a =>
    if a = 0x2000 then callee else if a = 0x3000 then hex "335f5260205ff3" else [] }
  caller := 0xabc
  static := false
  self := 0x1000
  blockCtx := { Sample.block with timestamp := 1700000000, origin := 0xabc }

/-- The bytes that the frame returns. -/
def returned (cd : TxCall) (code : List Nat) : Option (List Nat) :=
  match segment cd code 100 (start blank) with
  | some (.done r) => match answer r with
    | some (true,bytes) => some bytes
    | _ => none
  | _ => none

def signextends : List (List String) := rows (include_str "../../evmrun/tests/machine/signextend.txt")
def closeds : List (List String) := rows (include_str "../../evmrun/tests/machine/closed.txt")

#guard signextends.length = 54 ∧ closeds.length = 13
#guard signextends.all fun
  | [byte,word,extended] => returned (call (hex byte ++ hex word) []) signextendCode == some (hex extended)
  | _ => false
#guard closeds.all fun
  | [_,callee,success,bytes] =>
    returned (call [] (hex callee)) root == some (List.replicate 31 0 ++ [success.toNat!] ++ hex bytes)
  | _ => false

end Revm

/-! ### What the machine imports

Its whole closure: no other machine, no checker, and no module of Lean's
own, so no syntax and no elaborator. -/

open Lean Elab Command in
/-- info: [Init, Tarn.Lang, Tarn.Machine, Tarn.Plain, Tarn.Tx.Tree] -/
#guard_msgs in
run_cmd do
  let header := (← getEnv).header
  let mut met : NameSet := {}
  let mut left := #[`Tarn.Machine]
  while !left.isEmpty do
    let name := left.back!
    left := left.pop
    if met.contains name then continue
    met := met.insert name
    let some i := header.moduleNames.idxOf? name | throwError name
    left := left ++ header.moduleData[i]!.imports.map (·.module)
  let mut roots : NameSet := {}
  for name in met do
    roots := roots.insert (if name.getRoot == `Tarn then name else name.getRoot)
  logInfo m!"{(roots.toList.toArray.qsort (·.toString < ·.toString)).toList}"

/-! ### Axioms -/

/-- info: 'Tarn.EVM.base_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms base_step
/-- info: 'Tarn.EVM.base_asks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms base_asks
/-- info: 'Tarn.EVM.step_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms step_lift
/-- info: 'Tarn.EVM.exec_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms exec_closed
/-- info: 'Tarn.EVM.closed_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms closed_exec
/-- info: 'Tarn.EVM.closed_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms closed_own
/-- info: 'Tarn.EVM.static_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms static_keeps
/-- info: 'Tarn.EVM.signextendW_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms signextendW_bit
/-- info: 'Tarn.EVM.signextend_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms signextend_runs
/-- info: 'Tarn.EVM.step_blind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms step_blind
/-- info: 'Tarn.EVM.step_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms step_words
/-- info: 'Tarn.EVM.From.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms From.mono
/-- info: 'Tarn.EVM.Runs.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Runs.mono
/-- info: 'Tarn.EVM.served_of_copies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms served_of_copies
/-- info: 'Tarn.EVM.exec_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms exec_mono
/-- info: 'Tarn.EVM.runs_of_pins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms runs_of_pins
/-- info: 'Tarn.EVM.Runs.once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Runs.once
/-- info: 'Tarn.EVM.twiddle_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twiddle_runs
/-- info: 'Tarn.EVM.satellite_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms satellite_runs

end Tarn.EVM
