/- Tarn.Machine against the two machines it is to replace.

   1. A stock instruction does in it what `execI` says, but where a frame
      with an environment has to ask.
   2. A closed call computes what `exec` does.
   3. An instruction of Tx.Machine does the same in it, and so `Runs` is
      `Tx.Runs`.
   4. SIGNEXTEND, which neither of them has, by example.
   5. A stock theorem about code with a table or satellites holds in it
      under the `codeAt` equations that the theorem has today.

   Then the lines that revm runs too, and what Machine.lean imports. The
   proofs that stay when the old machines go are in Proof/Machine. -/
import Tarn.Proof.Machine
import Tarn.Tx.Lift

namespace Tarn.EVM
open Tx (TxCall Own Run Question BackedStep)
open Kernel (wordBytes_eq bytesOf_lt)

/-! ### 1. A step of a stock run -/

/-- One step of a frame whose next instruction is a stock one. -/
theorem step_stock (cd : TxCall) (code : List Nat) (m : Tarn.Machine) (own : Own) (ret : List Nat)
    (runs : Tarn.step cd.toCall code m ≠ .fail) (backed : BackedStep cd.toCall code m) :
    Agrees own (fun _ => True) (Tarn.step cd.toCall code m) (step cd code (lift m own ret)) ∧
    readsOwn code m.pc = false := by
  unfold Tarn.step at runs ⊢
  cases d : Tarn.decode (Tarn.drop m.pc code) with
  | none => rw [d] at runs; exact absurd rfl runs
  | some x =>
    obtain ⟨i,n⟩ := x
    simp only [d] at runs ⊢
    have f := fetch_stock d
    have shut : ¬ Opens cd.chain i m.stack := by
      intro opens
      unfold Opens at opens
      split at opens
      · rename_i eq
        exact runs (by simp only [execI,eq]; rw [ite_eq_left opens.2])
      · rename_i a _ _ _ _ eq
        have some_ := backed n d a (by rw [eq]; rfl)
        rw [show cd.toCall.chain.codeAt (a%2^160) = [] from opens] at some_
        cases some_
      · exact opens
    refine ⟨?_,by rw [readsOwn,f]; cases i <;> rfl⟩
    have b := base_step cd code (lift m own ret) (m.pc+n) i shut
    rw [step,show (lift m own ret).pc = m.pc from rfl,f]
    revert b
    show Agrees own _ (execI cd.toCall code i (m.pc+n) m) _ → Agrees own _ (execI cd.toCall code i (m.pc+n) m) _
    cases execI cd.toCall code i (m.pc+n) m with
    | next m' => exact fun ⟨r,_,h⟩ => ⟨r,trivial,h⟩
    | done | invoke | fail => exact id

/-! ### 2. Closed calls -/

/-- Along a run, in the code and in each callee, EXTCODECOPY names only
    accounts whose code the chain knows. `Tx.Backed` asks it of the code
    alone. -/
def Served (cd : Call) (code : List Nat) : Nat → Tarn.Machine → Prop
  | 0, _ => True
  | n+1, m => BackedStep cd code m ∧
    match Tarn.step cd code m with
    | .next m' => Served cd code n m'
    | .invoke input target k => Served input target n ⟨0,[],fun _ => 0⟩ ∧
        ∀ out, exec input target n ⟨0,[],fun _ => 0⟩ = some out → Served cd code n (k out)
    | _ => True

/-- What `exec` computes the closed driver computes, for any caller, block
    and account. -/
theorem exec_closed : ∀ (fuel : Nat) (cd : TxCall) (code : List Nat) (m : Tarn.Machine) (own : Own)
    (ret : List Nat) (out : Outcome), exec cd.toCall code fuel m = some out → Served cd.toCall code fuel m →
    closed cd code fuel (lift m own ret) = some (said out)
  | 0, _, _, _, _, _, _, h, _ => by cases h
  | n+1, cd, code, m, own, ret, out, h, served => by
    rw [exec] at h
    obtain ⟨here,rest⟩ := served
    have runs : Tarn.step cd.toCall code m ≠ .fail := fun f => by rw [f] at h; cases h
    obtain ⟨b,reads⟩ := step_stock cd code m own ret runs here
    rw [closed,show (lift m own ret).pc = m.pc from rfl,reads]
    cases s : Tarn.step cd.toCall code m with
    | next m' =>
      simp only [s] at h rest b
      obtain ⟨r,_,b⟩ := b
      rw [b]
      exact exec_closed n cd code m' own r out h rest
    | done o =>
      simp only [s] at h b
      cases h
      rw [show step cd code (lift m own ret) = _ from b]
      cases out <;> simp only [ended,answer,said,Kernel.flatMap_wordBytes] <;> rfl
    | invoke input target k =>
      simp only [s] at h rest b
      obtain ⟨cd',k',b,same,back⟩ := b
      subst same
      cases e : exec cd'.toCall target n ⟨0,[],fun _ => 0⟩ with
      | none => rw [e] at h; cases h
      | some o =>
        rw [e] at h
        rw [b]
        have inner := exec_closed n cd' target ⟨0,[],fun _ => 0⟩ blank [] o e rest.1
        simp only [Bool.false_eq_true,ite_false]
        rw [show start blank = lift ⟨0,[],fun _ => 0⟩ blank [] from rfl,inner]
        dsimp only
        rw [back o]
        exact exec_closed n cd code (k o) own _ out h (rest.2 o e)
    | fail => exact absurd s runs

/-- A stock run is a run of the unified machine, with the account as it was.
    With this, stateless theorems can be stated by `Runs` (13d). -/
theorem exec_segment : ∀ (fuel : Nat) (cd : TxCall) (code : List Nat) (m : Tarn.Machine) (own : Own)
    (ret : List Nat) (out : Outcome), exec cd.toCall code fuel m = some out → Served cd.toCall code fuel m →
    segment cd code fuel (lift m own ret) = some (.done (ended own out))
  | 0, _, _, _, _, _, _, h, _ => by cases h
  | n+1, cd, code, m, own, ret, out, h, served => by
    rw [exec] at h
    obtain ⟨here,rest⟩ := served
    have runs : Tarn.step cd.toCall code m ≠ .fail := fun f => by rw [f] at h; cases h
    have b := (step_stock cd code m own ret runs here).1
    rw [segment]
    cases s : Tarn.step cd.toCall code m with
    | next m' =>
      simp only [s] at h rest b
      obtain ⟨r,_,b⟩ := b
      rw [b]
      exact exec_segment n cd code m' own r out h rest
    | done o =>
      simp only [s] at h b
      cases h
      rw [show step cd code (lift m own ret) = _ from b]
    | invoke input target k =>
      simp only [s] at h rest b
      obtain ⟨cd',k',b,same,back⟩ := b
      subst same
      cases e : exec cd'.toCall target n ⟨0,[],fun _ => 0⟩ with
      | none => rw [e] at h; cases h
      | some o =>
        rw [e] at h
        rw [b]
        have inner := exec_closed n cd' target ⟨0,[],fun _ => 0⟩ blank [] o e rest.1
        dsimp only
        rw [show start blank = lift ⟨0,[],fun _ => 0⟩ blank [] from rfl,inner]
        dsimp only
        rw [back o]
        exact exec_segment n cd code (k o) own _ out h (rest.2 o e)
    | fail => exact absurd s runs

theorem lift_runs {cd : TxCall} {code : List Nat} {out : Outcome} (h : Tarn.Runs cd.toCall code out)
    (own : Own) (served : ∀ n, Served cd.toCall code n ⟨0,[],fun _ => 0⟩) :
    Runs cd own code (ended own out) := by
  obtain ⟨fuel,h⟩ := h
  have run := exec_segment fuel cd code _ own [] out h (served fuel)
  cases out <;> exact ⟨fuel,run⟩

/-- The instructions in the image of `ofStock`. -/
def stock : Instr → Bool
  | .stop | .signextend | .address | .balance | .origin | .caller | .gasprice | .extcodesize | .retsize
  | .retcopy | .extcodehash | .blockhash | .coinbase | .timestamp | .number | .prevrandao | .gaslimit
  | .chainid | .selfbalance | .basefee | .blobhash | .blobbasefee | .sload | .sstore | .gas | .tload
  | .tstore | .log _ | .create | .call | .callcode | .delegatecall | .create2 | .selfdestruct => false
  | _ => true

theorem stock_of (i : Tarn.Instr) : stock (ofStock i) = true := by cases i <;> rfl

theorem opcode_big (op : Nat) (big : 256 ≤ op) : opcode op = none := by
  unfold opcode
  split <;> first | omega | skip
  repeat (rw [ite_eq_right (by omega)])

/-- A closed call runs code of the chain, on the same chain. -/
theorem invokes {cd input : Call} {code target : List Nat} {i : Tarn.Instr} {pc : Nat} {m : Tarn.Machine}
    {k : Outcome → Tarn.Machine} (h : execI cd code i pc m = .invoke input target k) :
    (∃ a, target = cd.chain.codeAt a) ∧ input.chain = cd.chain := by
  cases i <;> simp only [execI] at h <;> repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨⟨_,rfl⟩,rfl⟩)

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

/-! ### 3. The instructions of Tx.Machine -/

def State.toTx (m : State) : Tx.State := ⟨⟨m.pc,m.stack,m.mem⟩,m.own,m.ret⟩

def toOp : Instr → Option Tx.Op
  | .signextend => none
  | .stop => some .stop
  | .address => some .address | .balance => some .balance | .origin => some .origin
  | .caller => some .caller | .gasprice => some .gasprice | .extcodesize => some .codeSize
  | .retsize => some .retSize | .retcopy => some .retCopy | .extcodehash => some .codeHash
  | .blockhash => some .blockhash | .coinbase => some .coinbase | .timestamp => some .timestamp
  | .number => some .number | .prevrandao => some .prevrandao | .gaslimit => some .gaslimit
  | .chainid => some .chainid | .selfbalance => some .selfbalance | .basefee => some .basefee
  | .blobhash => some .blobhash | .blobbasefee => some .blobbasefee
  | .sload => some .sload | .sstore => some .sstore | .tload => some .tload | .tstore => some .tstore
  | .gas => some .gas | .log n => some (.log n) | .create => some .create | .create2 => some .create2
  | .call => some .call | .callcode => some .callcode | .delegatecall => some .delegate
  | .selfdestruct => some .selfdestruct
  | .add => some (.base .add) | .mul => some (.base .mul) | .sub => some (.base .sub)
  | .div => some (.base .div) | .sdiv => some (.base .sdiv) | .mod => some (.base .mod)
  | .smod => some (.base .smod) | .addmod => some (.base .addmod) | .mulmod => some (.base .mulmod)
  | .exp => some (.base .exp) | .lt => some (.base .lt) | .gt => some (.base .gt)
  | .slt => some (.base .slt) | .sgt => some (.base .sgt) | .eq => some (.base .eq)
  | .iszero => some (.base .iszero) | .and => some (.base .and) | .or => some (.base .or)
  | .xor => some (.base .xor) | .not => some (.base .not) | .byte => some (.base .byte)
  | .shl => some (.base .shl) | .shr => some (.base .shr) | .sar => some (.base .sar)
  | .clz => some (.base .clz) | .keccak => some (.base .keccak) | .callvalue => some (.base .callvalue)
  | .cdload => some (.base .cdload) | .cdsize => some (.base .cdsize) | .cdcopy => some (.base .cdcopy)
  | .codecopy => some (.base .codecopy) | .extcodecopy => some (.base .extcodecopy)
  | .pop => some (.base .pop) | .mload => some (.base .mload) | .mstore => some (.base .mstore)
  | .mstore8 => some (.base .mstore8) | .mcopy => some (.base .mcopy) | .jump => some (.base .jump)
  | .jumpi => some (.base .jumpi) | .jumpdest => some (.base .jumpdest) | .ret => some (.base .ret)
  | .revert => some (.base .revert) | .staticcall => some (.base .staticcall)
  | .push v => some (.base (.push v)) | .dup j => some (.base (.dup j)) | .swap j => some (.base (.swap j))

/-- Every instruction but SIGNEXTEND is one of Tx.Machine. -/
theorem toOp_none {i : Instr} (h : toOp i = none) : i = .signextend := by
  cases i <;> first | rfl | cases h

deriving instance DecidableEq for Tx.Op

/-- Both machines read the same instruction at each place. -/
theorem fetch_tx (code : List Nat) (pc : Nat) :
    Tx.fetch code pc = (fetch code pc).bind fun x => (toOp x.1).map (·,x.2) := by
  have table : ∀ op : Fin 256, if isPush op = true then Tx.extension [op.val] = none else
      (match opInstr op with
        | some i => some (Tx.Op.base i)
        | none => Tx.extension [op.val]) = (opcode op).bind toOp := by decide +kernel
  rw [Tx.fetch,drop_eq,fetch]
  cases bs : code.drop pc with
  | nil => rfl
  | cons op rest =>
    have ext : Tx.extension (op :: rest) = Tx.extension [op] := by
      unfold Tx.extension
      split <;> rename_i h <;> cases h <;> first | rfl | simp_all
    rw [Tx.decodeAt,ext]
    by_cases lt : op < 256
    · have t := table ⟨op,lt⟩
      dsimp only at t
      cases p : isPush op with
      | true =>
        rw [ite_eq_left p] at t
        rw [push_bytes op rest p,t]
        simp only [decode,p,ite_true]
        by_cases c : (rest.take (dataLen op)).length = dataLen op ∧ (rest.take (dataLen op)).all (· < 256) = true
        · rw [ite_eq_left c]; rfl
        · rw [ite_eq_right c]; rfl
      | false =>
        rw [ite_eq_right (by rw [p]; decide)] at t
        simp only [Tarn.decode,decode,p,of_decide_eq_false p,Bool.false_eq_true,ite_false]
        revert t
        cases opInstr op with
        | some i =>
          intro t
          cases o : opcode op with
          | none => rw [o] at t; cases t
          | some j =>
            rw [o] at t
            simp only [Option.map_some,Option.bind_some]
            rw [← show some (Tx.Op.base i) = toOp j from t]; rfl
        | none =>
          intro t
          dsimp only
          rw [show Tx.extension [op] = (opcode op).bind toOp from t]
          cases opcode op <;> rfl
    · have p : isPush op = false := decide_eq_false (by omega)
      have st : opInstr op = none := by
        unfold opInstr
        repeat (rw [ite_eq_right (by omega)])
      have no : Tx.extension [op] = none := by
        unfold Tx.extension
        split <;> first | (rename_i h; cases h; omega) | rfl | skip
        all_goals (rename_i h; cases h; exact ite_eq_right (by omega))
      simp only [Tarn.decode,decode,p,of_decide_eq_false p,Bool.false_eq_true,ite_false,st,no,
        opcode_big op (by omega)]
      rfl

def Boundary.toTx : Boundary → Tx.Boundary
  | .done r => .done r
  | .ask q s k => .ask q s fun a => (k a).toTx

def Action.toTx : Action → Tx.Action
  | .next m => .next m.toTx
  | .exit b => .exit b.toTx
  | .invoke cd code k => .invoke cd.toCall code fun out => (k (said out)).toTx
  | .stuck => .stuck

/-- Each of them does the same in both, in every state and frame. -/
theorem execute_tx (cd : TxCall) (code : List Nat) (m : State) (pc : Nat) {i : Instr} {op : Tx.Op}
    (h : toOp i = some op) : Tx.execute cd code m.toTx pc op = (execute cd code m pc i).toTx := by
  obtain ⟨p,stack,mem,own,ret⟩ := m
  cases i <;> cases h
  case staticcall =>
    rcases stack with _|⟨gas,_|⟨a,_|⟨i,_|⟨n,_|⟨o,_|⟨l,st⟩⟩⟩⟩⟩⟩ <;> try rfl
    simp only [Tx.execute,Tx.baseStep,State.toTx,execI,execute,Tx.baseRet]
    by_cases g : gas = W-1
    · subst g
      rw [ite_eq_left rfl,ite_eq_right (not_not_intro rfl),ite_eq_right (not_not_intro rfl)]
      by_cases big : 2^160 ≤ a
      · rw [ite_eq_left (show a ≥ 2^160 from big),ite_eq_left big]
        exact ite_self Tx.Action.stuck
      · rw [ite_eq_right (show ¬ a ≥ 2^160 from big),ite_eq_right big]
        cases at_ : Precompile.ofAddr a with
        | some p =>
          rw [show Tx.isOpen cd a = false by simp only [Tx.isOpen,at_]; rfl,ite_eq_right Bool.false_ne_true]
          cases pr : cd.chain.precompile p (bytesAt mem i n) with
          | some out => simp only [Tx.liftStep,pr,reply_min,Option.getD_some]; rfl
          | none => simp only [Tx.liftStep,pr,Option.getD_none,Action.toTx,State.toTx,reply_nil]; rfl
        | none =>
          cases known : cd.chain.codeAt a with
          | nil => rw [show Tx.isOpen cd a = true by simp only [Tx.isOpen,at_,known]; rfl,ite_eq_left rfl]; rfl
          | cons b bs =>
            rw [show Tx.isOpen cd a = false by simp only [Tx.isOpen,at_,known]; rfl,ite_eq_right Bool.false_ne_true]
            simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,Tx.liftStep,Action.toTx]
            refine congrArg (Tx.Action.invoke _ _) (funext fun out => ?_)
            cases out <;> simp only [Tx.returned,said,State.toTx,reply_eq] <;> rfl
    · rw [ite_eq_right g]
      by_cases big : 2^160 ≤ a
      · rw [ite_eq_right (Nat.not_lt.mpr big),ite_eq_left big]; rfl
      · rw [ite_eq_left (Nat.not_le.mp big),ite_eq_right big,ite_eq_left g]
        simp only [Tx.resume,reply_eq]; rfl
  case extcodecopy =>
    rcases stack with _|⟨a,_|⟨dst,_|⟨off,_|⟨len,st⟩⟩⟩⟩ <;> try rfl
    simp only [Tx.execute,Tx.baseStep,State.toTx,execI,execute]
    cases cd.chain.codeAt (a%2^160) <;> rfl
  case dup j =>
    simp only [Tx.execute,Tx.baseStep,State.toTx,execI,execute,dupN,nth?_eq]
    cases stack[j-1]? <;> rfl
  case swap j =>
    cases stack with
    | nil => rfl
    | cons a st =>
      simp only [Tx.execute,Tx.baseStep,State.toTx,execI,execute,swapN,nth?_eq,setN_eq]
      cases st[j-1]? <;> rfl
  case jump =>
    rcases stack with _|⟨d,st⟩ <;> try rfl
    simp only [Tx.execute,Tx.baseStep,State.toTx,execI,execute,isDest_eq]
    split <;> rfl
  case jumpi =>
    rcases stack with _|⟨d,_|⟨c,st⟩⟩ <;> try rfl
    simp only [Tx.execute,Tx.baseStep,State.toTx,execI,execute,isDest_eq]
    repeat' split
    all_goals rfl
  case ret =>
    rcases stack with _|⟨off,_|⟨len,st⟩⟩ <;> try rfl
    simp only [Tx.execute,Tx.baseStep,State.toTx,execI,execute,readWords_eq]
    split <;> rfl
  case sub =>
    rcases stack with _|⟨a,_|⟨b,st⟩⟩ <;> try rfl
    simp only [Tx.execute,Tx.baseStep,State.toTx,execI,execute,wsub_eq]; rfl
  case mstore =>
    rcases stack with _|⟨a,_|⟨b,st⟩⟩ <;> try rfl
    simp only [Tx.execute,Tx.baseStep,State.toTx,execI,execute,storeWord_eq]; rfl
  case mstore8 =>
    rcases stack with _|⟨a,_|⟨b,st⟩⟩ <;> try rfl
    simp only [Tx.execute,Tx.baseStep,State.toTx,execI,execute,storeByte_eq]; rfl
  case retcopy =>
    rcases stack with _|⟨dst,_|⟨off,_|⟨len,st⟩⟩⟩ <;> try rfl
    simp only [Tx.execute,State.toTx,execute]
    by_cases fits : off+len ≤ ret.length
    · refine (ite_eq_left fits).trans ?_
      rw [ite_eq_left fits,reply_part _ _ _ _ _ fits]; rfl
    · refine (ite_eq_right fits).trans ?_
      rw [ite_eq_right fits]; rfl
  case log n =>
    rcases stack with _|⟨off,_|⟨len,st⟩⟩ <;> try rfl
    simp only [Tx.execute,State.toTx,execute,splitN_eq]
    by_cases fits : n ≤ st.length
    · simp only [fits,ite_true,Tx.protect]; split <;> rfl
    · simp only [fits,ite_false]; rfl
  case sstore | tstore =>
    rcases stack with _|⟨a,_|⟨b,st⟩⟩ <;> try rfl
    simp only [Tx.execute,State.toTx,execute,Tx.protect]
    split <;> rfl
  case selfdestruct =>
    rcases stack with _|⟨a,st⟩ <;> try rfl
    simp only [Tx.execute,State.toTx,execute]
    split <;> rfl
  case call =>
    rcases stack with _|⟨gas,_|⟨a,_|⟨v,_|⟨i,_|⟨n,_|⟨o,_|⟨l,st⟩⟩⟩⟩⟩⟩⟩ <;> try rfl
    simp only [Tx.execute,State.toTx,execute,Bool.and_eq_true,decide_eq_true_eq,GT.gt]
    split
    · rfl
    split
    · rfl
    refine congrArg (fun k => Tx.Action.exit (.ask _ _ k)) (funext fun r => ?_)
    cases r <;> simp only [Tx.replied,Tx.resume,reply_eq] <;> rfl
  case callcode =>
    rcases stack with _|⟨gas,_|⟨a,_|⟨v,_|⟨i,_|⟨n,_|⟨o,_|⟨l,st⟩⟩⟩⟩⟩⟩⟩ <;> try rfl
    simp only [Tx.execute,State.toTx,execute]
    split
    · rfl
    refine congrArg (fun k => Tx.Action.exit (.ask _ _ k)) (funext fun r => ?_)
    cases r <;> simp only [Tx.replied,Tx.resume,reply_eq] <;> rfl
  case delegatecall =>
    rcases stack with _|⟨gas,_|⟨a,_|⟨i,_|⟨n,_|⟨o,_|⟨l,st⟩⟩⟩⟩⟩⟩ <;> try rfl
    simp only [Tx.execute,State.toTx,execute]
    split
    · rfl
    refine congrArg (fun k => Tx.Action.exit (.ask _ _ k)) (funext fun r => ?_)
    cases r <;> simp only [Tx.replied,Tx.resume,reply_eq] <;> rfl
  case create =>
    rcases stack with _|⟨v,_|⟨off,_|⟨len,st⟩⟩⟩ <;> try rfl
    simp only [Tx.execute,State.toTx,execute]
    have same : (cd.static || decide (Tx.initLimit < len)) = true ↔ cd.static = true ∨ initLimit < len := by
      rw [Bool.or_eq_true,decide_eq_true_eq]; exact Iff.rfl
    by_cases bad : cd.static = true ∨ initLimit < len
    · refine (ite_eq_left (same.mpr bad)).trans ?_
      rw [ite_eq_left bad]; rfl
    refine (ite_eq_right (mt same.mp bad)).trans ?_
    rw [ite_eq_right bad]
    refine congrArg (fun k => Tx.Action.exit (.ask _ _ k)) (funext fun r => ?_)
    cases r <;> rfl
  case create2 =>
    rcases stack with _|⟨v,_|⟨off,_|⟨len,_|⟨salt,st⟩⟩⟩⟩ <;> try rfl
    simp only [Tx.execute,State.toTx,execute]
    have same : (cd.static || decide (Tx.initLimit < len)) = true ↔ cd.static = true ∨ initLimit < len := by
      rw [Bool.or_eq_true,decide_eq_true_eq]; exact Iff.rfl
    by_cases bad : cd.static = true ∨ initLimit < len
    · refine (ite_eq_left (same.mpr bad)).trans ?_
      rw [ite_eq_left bad]; rfl
    refine (ite_eq_right (mt same.mp bad)).trans ?_
    rw [ite_eq_right bad]
    refine congrArg (fun k => Tx.Action.exit (.ask _ _ k)) (funext fun r => ?_)
    cases r <;> rfl
  case caller => simp only [Tx.execute,State.toTx,execute,TxCall.sender,Nat.mod_mod]; rfl
  all_goals
    first
    | rfl
    | (rcases stack with _|⟨a,_|⟨b,_|⟨c,st⟩⟩⟩ <;> rfl)

theorem step_tx (cd : TxCall) (code : List Nat) (m : State) (no : ∀ n, fetch code m.pc ≠ some (.signextend,n)) :
    Tx.step cd code m.toTx = (step cd code m).toTx := by
  rw [Tx.step,step,show m.toTx.pc = m.pc from rfl,fetch_tx]
  cases f : fetch code m.pc with
  | none => rfl
  | some x =>
    obtain ⟨i,n⟩ := x
    cases o : toOp i with
    | none => exact absurd (toOp_none o ▸ f) (no n)
    | some op =>
      simp only [Option.bind_some,o,Option.map_some]
      exact execute_tx cd code m n o

/-- Tx.Machine is stuck at the one instruction that it does not have. -/
theorem step_signextend (cd : TxCall) (code : List Nat) (m : State) {n : Nat}
    (f : fetch code m.pc = some (.signextend,n)) : Tx.step cd code m.toTx = .stuck := by
  rw [Tx.step,show m.toTx.pc = m.pc from rfl,fetch_tx,f]; rfl

/-- If the action is a closed call, it is one of the chain's codes. -/
def Action.known (ch : Chain) : Action → Prop
  | .invoke cd target _ => (∃ a, target = ch.codeAt a) ∧ cd.chain = ch
  | _ => True

theorem step_known (cd : TxCall) (code : List Nat) (m : State) : (step cd code m).known cd.chain := by
  obtain ⟨p,stack,mem,own,ret⟩ := m
  unfold step
  dsimp only
  cases fetch code p with
  | none => trivial
  | some x =>
    obtain ⟨i,n⟩ := x
    dsimp only
    cases i
    case dup | swap | jump | jumpi | ret | retcopy | sstore | tstore | log | selfdestruct | extcodecopy
        | staticcall | create | create2 =>
      rcases stack with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,st⟩⟩⟩⟩⟩⟩⟩ <;> first
        | trivial
        | (simp only [execute]; repeat' split) <;> first
          | trivial
          | exact ⟨⟨_,rfl⟩,rfl⟩
    case callcode | delegatecall =>
      rcases stack with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,st⟩⟩⟩⟩⟩⟩⟩ <;> try trivial
      all_goals
        simp only [execute]
        by_cases big : 2^160 ≤ b
        · simp only [big,ite_true] <;> trivial
        · simp only [big,ite_false] <;> trivial
    case call =>
      rcases stack with _|⟨gas,_|⟨a,_|⟨v,_|⟨i,_|⟨n,_|⟨o,_|⟨l,st⟩⟩⟩⟩⟩⟩⟩ <;> try trivial
      simp only [execute]
      by_cases big : 2^160 ≤ a
      · simp only [big,ite_true] <;> trivial
      · simp only [big,ite_false]
        by_cases paid : cd.static = true ∧ 0 < v
        · simp only [paid,and_self,ite_true] <;> trivial
        · simp only [paid,ite_false] <;> trivial
    all_goals first
      | trivial
      | (rcases stack with _|⟨a,_|⟨b,_|⟨c,st⟩⟩⟩ <;> trivial)

theorem invokes_tx {cd cd' : TxCall} {code target : List Nat} {m : State} {k : Bool × List Nat → State}
    (h : step cd code m = .invoke cd' target k) :
    (∃ a, target = cd.chain.codeAt a) ∧ cd'.chain = cd.chain := by
  have known := step_known cd code m
  rwa [h] at known

/-- What the satellites of a chain run is `Served`. -/
def Satellites (ch : Chain) : Prop :=
  ∀ (cd : Call) a n, cd.chain = ch → Served cd (ch.codeAt a) n ⟨0,[],fun _ => 0⟩

theorem segment_of_tx (cd : TxCall) (code : List Nat) (sat : Satellites cd.chain) : ∀ (n : Nat) (m : State)
    (b : Tx.Boundary), Tx.segment cd code n m.toTx = some b → ∃ b', segment cd code n m = some b' ∧ b'.toTx = b
  | 0, _, _, h => by cases h
  | n+1, m, b, h => by
    rw [Tx.segment] at h
    have step_eq : Tx.step cd code m.toTx = (step cd code m).toTx := by
      cases f : fetch code m.pc with
      | none => exact step_tx cd code m fun n g => by rw [f] at g; cases g
      | some x =>
        by_cases sx : x.1 = .signextend
        · rw [step_signextend cd code m (n := x.2) (by rw [f,← sx])] at h; cases h
        · exact step_tx cd code m fun n g => sx (by rw [f] at g; cases g; rfl)
    rw [step_eq] at h
    rw [segment]
    cases s : step cd code m with
    | next m' => rw [s] at h; exact segment_of_tx cd code sat n m' b h
    | exit b' => rw [s] at h; exact ⟨b',rfl,Option.some.inj h⟩
    | stuck => rw [s] at h; cases h
    | invoke cd' target k =>
      obtain ⟨⟨a,rfl⟩,chain⟩ := invokes_tx s
      rw [s] at h
      simp only [Action.toTx] at h
      cases e : exec cd'.toCall (cd.chain.codeAt a) n ⟨0,[],fun _ => 0⟩ with
      | none => rw [e] at h; cases h
      | some o =>
        rw [e] at h
        have c := exec_closed n cd' _ ⟨0,[],fun _ => 0⟩ blank [] o e (sat cd'.toCall a n chain)
        dsimp only
        rw [show start blank = lift ⟨0,[],fun _ => 0⟩ blank [] from rfl,c]
        exact segment_of_tx cd code sat n _ b h

theorem segment_to_tx (cd : TxCall) (code : List Nat) (no : ∀ pc n, fetch code pc ≠ some (.signextend,n))
    (sat : ∀ a, OnlyStock (cd.chain.codeAt a)) : ∀ (n : Nat) (m : State) (b : Boundary),
    segment cd code n m = some b → Tx.segment cd code n m.toTx = some b.toTx
  | 0, _, _, h => by cases h
  | n+1, m, b, h => by
    rw [segment] at h
    rw [Tx.segment,step_tx cd code m (no m.pc)]
    cases s : step cd code m with
    | next m' => rw [s] at h; exact segment_to_tx cd code no sat n m' b h
    | exit b' => rw [s] at h; cases h; rfl
    | stuck => rw [s] at h; cases h
    | invoke cd' target k =>
      obtain ⟨⟨a,rfl⟩,chain⟩ := invokes_tx s
      rw [s] at h
      dsimp only at h
      cases c : closed cd' (cd.chain.codeAt a) n (start blank) with
      | none => rw [c] at h; cases h
      | some y =>
        rw [c] at h
        obtain ⟨o,ran,rfl⟩ := closed_exec cd.chain sat n cd' _ _ y chain (sat a) c
        simp only [Action.toTx]
        rw [show exec cd'.toCall (cd.chain.codeAt a) n ⟨0,[],fun _ => 0⟩ = some o from ran]
        exact segment_to_tx cd code no sat n _ b h

/-- What is proved of a code by Tx.Machine holds in the unified one. -/
theorem runs_of_tx {cd : TxCall} {code : List Nat} (sat : Satellites cd.chain) {own : Own} {r : Run}
    (h : Tx.Runs cd own code r) : Runs cd own code r := by
  have go : ∀ (r : Run) (m : State), Tx.From cd code m.toTx r → From cd code m r := by
    intro r
    induction r with
    | ask q s f ih =>
      intro m h
      rw [Tx.From] at h
      obtain ⟨n,k,run,rest⟩ := h
      obtain ⟨b,run',same⟩ := segment_of_tx cd code sat n m _ run
      cases b with
      | done r => cases same
      | ask q' s' k' =>
        simp only [Boundary.toTx,Tx.Boundary.ask.injEq] at same
        obtain ⟨rfl,rfl,same⟩ := same
        cases same
        rw [From]
        exact ⟨n,k',run',fun a => ih a (k' a) (rest a)⟩
    | pure | raw | reverts | halts | destroys =>
      intro m h
      rw [Tx.From] at h
      obtain ⟨n,run⟩ := h
      obtain ⟨b,run,same⟩ := segment_of_tx cd code sat n m _ run
      cases b with
      | done r => cases same; rw [From]; exact ⟨n,run⟩
      | ask => cases same
  exact go r (start own) h

/-- And the other way for a code without SIGNEXTEND, where the satellites
    have none of what the stock machine lacks. -/
theorem runs_to_tx {cd : TxCall} {code : List Nat} (no : ∀ pc n, fetch code pc ≠ some (.signextend,n))
    (sat : ∀ a, OnlyStock (cd.chain.codeAt a)) {own : Own} {r : Run} (h : Runs cd own code r) :
    Tx.Runs cd own code r := by
  have go : ∀ (r : Run) (m : State), From cd code m r → Tx.From cd code m.toTx r := by
    intro r
    induction r with
    | ask q s f ih =>
      intro m h
      rw [From] at h
      obtain ⟨n,k,run,rest⟩ := h
      rw [Tx.From]
      exact ⟨n,_,segment_to_tx cd code no sat n m _ run,fun a => ih a (k a) (rest a)⟩
    | pure | raw | reverts | halts | destroys =>
      intro m h
      rw [From] at h
      obtain ⟨n,run⟩ := h
      rw [Tx.From]
      exact ⟨n,segment_to_tx cd code no sat n m _ run⟩
  exact go r (start own) h

/-- Satellites of stock instructions without EXTCODECOPY meet both. A chain
    that knows no code has none, so this holds of it. -/
def Plain (ch : Chain) : Prop :=
  ∀ a pc i n, fetch (ch.codeAt a) pc = some (i,n) → ∃ j, i = ofStock j ∧ j ≠ .extcodecopy

theorem Plain.served {ch : Chain} (plain : Plain ch) : ∀ (n : Nat) (cd : Call) (code : List Nat)
    (m : Tarn.Machine), cd.chain = ch → (∃ a, code = ch.codeAt a) → Served cd code n m
  | 0, _, _, _, _, _ => trivial
  | n+1, cd, code, m, chain, ⟨a,at_⟩ => by
    subst at_
    refine ⟨fun k d => ?_,?_⟩
    · obtain ⟨j,e,ne⟩ := plain a _ _ _ (fetch_stock d)
      cases j <;> first | exact absurd rfl ne | cases e
    · cases s : Tarn.step cd (ch.codeAt a) m with
      | next m' => exact plain.served n cd _ m' chain ⟨a,rfl⟩
      | done | fail => trivial
      | invoke input target k =>
        unfold Tarn.step at s
        split at s
        · obtain ⟨⟨b,rfl⟩,same⟩ := invokes s
          exact ⟨plain.served n input _ _ (same.trans chain) ⟨b,by rw [chain]⟩,
            fun out _ => plain.served n cd _ (k out) chain ⟨a,rfl⟩⟩
        · cases s

theorem runs_tx {cd : TxCall} {code : List Nat} (no : ∀ pc n, fetch code pc ≠ some (.signextend,n))
    (plain : Plain cd.chain) {own : Own} {r : Run} : Runs cd own code r ↔ Tx.Runs cd own code r :=
  ⟨runs_to_tx no fun a pc i n f => let ⟨j,e,_⟩ := plain a pc i n f; ⟨j,e⟩,
    runs_of_tx fun cd' a n chain => plain.served n cd' _ _ chain ⟨a,rfl⟩⟩

theorem plain_blank {ch : Chain} (h : ∀ a, ch.codeAt a = []) : Plain ch := by
  intro a pc i n f
  rw [h a,fetch,List.drop_nil] at f; cases f

/-! ### 4. SIGNEXTEND -/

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

/-- And Tx.Machine says nothing of it. -/
theorem signextend_stuck (cd : TxCall) (own : Own) (r : Run) : ¬ Tx.Runs cd own signextendCode r := by
  have stuck (n : Nat) : Tx.segment cd signextendCode n ⟨⟨0,[],fun _ => 0⟩,own,[]⟩ = none := by
    match n with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | n+5 => rfl
  unfold Tx.Runs
  cases r <;> rw [Tx.From]
  case ask => intro ⟨n,_,h,_⟩; rw [stuck] at h; cases h
  all_goals intro ⟨n,h⟩; rw [stuck] at h; cases h


/-! ### 5. A stock theorem on every chain with its satellites

A theorem of today assumes `cd.chain.codeAt addr = rom` for each account of
its bundle and nothing of the others. `lift_runs` wants `Served`, which such
a chain need not give: a satellite may copy the code of an account that the
chain does not know. So take the chain that knows the bundle and nothing
else. There one pass over each code gives `Served`, and `Runs.mono` carries
the run to the chain of the call. -/

/-- Control does not reach the byte after it. -/
def ends (op : Nat) : Bool := op == 0x00 || op == 0x56 || op == 0xf3 || op == 0xfd || op == 0xfe

/-- Each EXTCODECOPY in reach comes right after the PUSH of an account in
    `known`. `dead` says that only a jump reaches this byte, and `pushed`
    that such a PUSH was the last instruction. -/
def copiesKnown (known : Nat → Bool) : (code : List Nat) → (skip : Nat := 0) → (dead pushed : Bool := false) → Bool
  | [], _, _, _ => true
  | _ :: rest, skip + 1, dead, pushed => copiesKnown known rest skip dead pushed
  | op :: rest, 0, dead, pushed =>
    (op != 0x3c || dead || pushed) &&
    copiesKnown known rest (dataLen op) ((dead && op != 0x5b) || ends op)
      (isPush op && known (beNat (rest.take (dataLen op)) 0))

variable {known : Nat → Bool}

theorem copies_skip : ∀ (code : List Nat) (skip : Nat) (dead pushed : Bool),
    copiesKnown known code skip dead pushed = copiesKnown known (code.drop skip) 0 dead pushed
  | _, 0, _, _ => rfl
  | [], _+1, _, _ => rfl
  | _ :: rest, skip+1, dead, pushed => copies_skip rest skip dead pushed

/-- A JUMPDEST is reached by jumps, whatever stood before it. -/
theorem copies_dest : ∀ (code : List Nat) (d skip : Nat) (dead pushed : Bool),
    copiesKnown known code skip dead pushed = true → isDest code d skip = true →
    copiesKnown known (code.drop d) = true
  | [], _, _, _, _, _, h => by cases h
  | _ :: rest, 0, skip+1, _, _, _, h => by
    simp only [isDest,Bool.and_eq_true] at h; cases h.1
  | op :: rest, 0, 0, dead, pushed, ok, h => by
    simp only [isDest,Bool.and_eq_true] at h
    cases Nat.eq_of_beq_eq_true h.2
    rw [List.drop_zero]
    simp only [copiesKnown,Bool.and_eq_true] at ok ⊢
    refine ⟨rfl,?_⟩
    have := ok.2
    cases dead <;> exact this
  | op :: rest, d+1, 0, dead, pushed, ok, h => by
    simp only [copiesKnown,Bool.and_eq_true] at ok
    exact copies_dest rest d _ _ _ ok.2 h
  | _ :: rest, d+1, skip+1, dead, pushed, ok, h => copies_dest rest d skip dead pushed ok h

/-- A stock machine at an instruction that the pass went over. -/
def Here (known : Nat → Bool) (code : List Nat) (m : Tarn.Machine) : Prop :=
  ∃ pushed, copiesKnown known (code.drop m.pc) 0 false pushed = true ∧
    (pushed = true → ∃ v st, m.stack = v :: st ∧ known v = true)

/-- Where a stock instruction leads: on, or to a JUMPDEST. -/
theorem goes {cd : Call} {code : List Nat} {i : Tarn.Instr} {pc : Nat} {m m' : Tarn.Machine}
    (h : execI cd code i pc m = .next m') :
    Tarn.isDest code m'.pc = true ∨ (m'.pc = pc ∧ i ≠ .jump ∧ i ≠ .ret ∧ i ≠ .revert ∧
      ∀ v, i = .push v → m'.stack = v :: m.stack) := by
  cases i <;> simp only [execI] at h <;> repeat' split at h
  all_goals first
    | contradiction
    | (cases h; exact .inr ⟨rfl,nofun,nofun,nofun,fun _ e => by first | cases e; rfl | cases e⟩)
    | (cases h; exact .inl (by assumption))

theorem calls_back {cd input : Call} {code target : List Nat} {i : Tarn.Instr} {pc : Nat} {m : Tarn.Machine}
    {k : Outcome → Tarn.Machine} (h : execI cd code i pc m = .invoke input target k) :
    i = .staticcall ∧ ∀ out, (k out).pc = pc := by
  cases i <;> simp only [execI] at h <;> repeat' split at h
  all_goals first | contradiction | (cases h; exact ⟨rfl,fun out => by cases out <;> rfl⟩)

/-- What the pass takes an opcode for is what it is. -/
theorem decode_shape {op n : Nat} {rest : List Nat} {i : Tarn.Instr} (h : Tarn.decode (op :: rest) = some (i,n)) :
    n = dataLen op + 1 ∧ (isPush op = true → i = .push (beNat (rest.take (dataLen op)) 0)) ∧
    (ends op = true → i = .jump ∨ i = .ret ∨ i = .revert) ∧ (i = .extcodecopy → op = 0x3c) := by
  cases p : isPush op with
  | true =>
    have s := decode_stock h
    simp only [decode,p,ite_true] at s
    split at s
    · simp only [Option.some.injEq,Prod.mk.injEq] at s
      obtain ⟨e,rfl⟩ := s
      have e : i = .push (beNat (rest.take (dataLen op)) 0) := by cases i <;> cases e; rfl
      refine ⟨rfl,fun _ => e,fun last => ?_,fun c => by rw [e] at c; cases c⟩
      have r := of_decide_eq_true p
      simp only [ends,Bool.or_eq_true,beq_iff_eq] at last
      exact absurd r (by omega)
    · cases s
  | false =>
    have table : ∀ op : Fin 256, isPush op = false → (opInstr op).all (fun i =>
        (!ends op || i == .jump || i == .ret || i == .revert) && (i != .extcodecopy || op.val == 0x3c)) = true := by
      decide +kernel
    have p' := of_decide_eq_false p
    simp only [Tarn.decode,p',ite_false] at h
    cases o : opInstr op with
    | none => rw [o] at h; cases h
    | some j =>
      rw [o] at h; cases h
      have lt : op < 256 := by
        refine Decidable.byContradiction fun big => ?_
        have := opcode_stock op p _ o
        rw [opcode_big op (by omega)] at this; cases this
      have t := table ⟨op,lt⟩ p
      simp only [o,Option.all_some,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,bne_iff_ne] at t
      refine ⟨by rw [dataLen,p]; rfl,nofun,fun last => ?_,fun c => ?_⟩
      · rcases t.1 with ((n | a) | a) | a
        · rw [last] at n; cases n
        · exact .inl a
        · exact .inr (.inl a)
        · exact .inr (.inr a)
      · rcases t.2 with n | a
        · exact absurd c n
        · exact a

/-- The pass goes with the machine: to the next instruction, or to a
    JUMPDEST. -/
theorem Here.on {code : List Nat} {m m' : Tarn.Machine} {i : Tarn.Instr} {n : Nat}
    (ok : copiesKnown known code = true) (here : Here known code m)
    (d : Tarn.decode (Tarn.drop m.pc code) = some (i,n))
    (to : Tarn.isDest code m'.pc = true ∨ (m'.pc = m.pc+n ∧ i ≠ .jump ∧ i ≠ .ret ∧ i ≠ .revert ∧
      ∀ v, i = .push v → m'.stack = v :: m.stack)) : Here known code m' := by
  rcases to with jump | ⟨pc,j,r,v,push⟩
  · exact ⟨false,copies_dest code _ 0 false false ok (isDest_eq code _ ▸ jump),nofun⟩
  · obtain ⟨pushed,scan,_⟩ := here
    rw [drop_eq] at d
    cases s : code.drop m.pc with
    | nil => rw [s] at d; cases d
    | cons op rest =>
      rw [s] at d scan
      obtain ⟨rfl,isPush_,last,_⟩ := decode_shape d
      simp only [copiesKnown,Bool.and_eq_true] at scan
      have go : ends op = false := by
        cases e : ends op with
        | false => rfl
        | true => rcases last e with h | h | h <;> contradiction
      have next := scan.2
      rw [copies_skip,go,Bool.false_and,Bool.false_or] at next
      have at_ : code.drop m'.pc = rest.drop (dataLen op) := by
        rw [pc,← List.drop_drop,s,List.drop_succ_cons]
      refine ⟨_,at_ ▸ next,fun h => ?_⟩
      · simp only [Bool.and_eq_true] at h
        exact ⟨_,_,push _ (isPush_ h.1),h.2⟩

/-- The accounts that a chain knows, by the word that names them. -/
def knows (ch : Chain) (v : Nat) : Bool := !(ch.codeAt (v % 2^160)).isEmpty

theorem served_of_copies (ch : Chain) (sat : ∀ a, copiesKnown (knows ch) (ch.codeAt a) = true) :
    ∀ (n : Nat) (cd : Call) (code : List Nat) (m : Tarn.Machine), cd.chain = ch →
    copiesKnown (knows ch) code = true → Here (knows ch) code m → Served cd code n m
  | 0, _, _, _, _, _, _ => trivial
  | n+1, cd, code, m, chain, ok, here => by
    refine ⟨fun k d a top => ?_,?_⟩
    · obtain ⟨pushed,scan,known⟩ := here
      rw [drop_eq] at d
      cases s : code.drop m.pc with
      | nil => rw [s] at d; cases d
      | cons op rest =>
        rw [s] at d scan
        cases (decode_shape d).2.2.2 rfl
        cases pushed with
        | false => cases scan
        | true =>
          obtain ⟨v,st,e,k⟩ := known rfl
          rw [e] at top; cases top
          rw [chain]
          exact (Bool.not_eq_true' _).mp k
    · cases s : Tarn.step cd code m with
      | done | fail => trivial
      | next m' =>
        unfold Tarn.step at s
        split at s
        · rename_i i k d
          exact served_of_copies ch sat n cd code m' chain ok (here.on ok d (goes s))
        · cases s
      | invoke input target k =>
        unfold Tarn.step at s
        split at s
        · rename_i i l d
          obtain ⟨⟨a,rfl⟩,same⟩ := invokes s
          obtain ⟨rfl,back⟩ := calls_back s
          refine ⟨served_of_copies ch sat n input _ _ (same.trans chain) (by rw [chain]; exact sat a)
            ⟨false,by rw [chain]; exact sat a,nofun⟩,fun out _ => ?_⟩
          exact served_of_copies ch sat n cd code (k out) chain ok
            (here.on ok d (.inr ⟨back out,nofun,nofun,nofun,nofun⟩))
        · cases s

/-- `Action.Moves` for the stock machine. -/
def StockMoves (A B : Chain) : Tarn.Step → Tarn.Step → Prop
  | .fail, _ => True
  | .invoke cd code k, s => cd.chain = A ∧ s = .invoke { cd with chain := B } code k
  | .next m, s => s = .next m
  | .done out, s => s = .done out

theorem stock_moves (cd : Call) (B : Chain) (ext : Extends cd.chain B) (code : List Nat) (m : Tarn.Machine)
    (backed : BackedStep cd code m) :
    StockMoves cd.chain B (Tarn.step cd code m) (Tarn.step { cd with chain := B } code m) := by
  unfold Tarn.step
  cases d : Tarn.decode (Tarn.drop m.pc code) with
  | none => trivial
  | some x =>
    obtain ⟨i,n⟩ := x
    obtain ⟨data,size,value,⟨hash,pre,codeAt⟩⟩ := cd
    obtain ⟨hash',pre',codeAt'⟩ := B
    obtain ⟨h,q,known⟩ := ext
    dsimp only at h q known ⊢
    subst h q
    by_cases copy : i = .extcodecopy
    · subst copy
      obtain ⟨p,stack,mem⟩ := m
      rcases stack with _|⟨a,_|⟨b,_|⟨c,_|⟨e,st⟩⟩⟩⟩ <;> try trivial
      have some_ : codeAt (a%2^160) ≠ [] := by
        intro none
        have : (codeAt (a%2^160)).isEmpty = false := backed n d a rfl
        rw [none] at this; cases this
      simp only [execI,known _ some_]; rfl
    by_cases call : i = .staticcall
    · subst call
      obtain ⟨p,stack,mem⟩ := m
      rcases stack with _|⟨gas,_|⟨a,_|⟨i,_|⟨l,_|⟨o,_|⟨r,st⟩⟩⟩⟩⟩⟩ <;> try trivial
      simp only [execI]
      by_cases asks : gas ≠ W-1
      · rw [ite_eq_left asks]; trivial
      rw [ite_eq_right asks,ite_eq_right asks]
      by_cases big : a ≥ 2^160
      · rw [ite_eq_left big]; trivial
      rw [ite_eq_right big,ite_eq_right big]
      cases Precompile.ofAddr a with
      | some p => dsimp only; cases pre' p (bytesAt mem i l) <;> rfl
      | none =>
        dsimp only
        cases e : codeAt a with
        | nil => trivial
        | cons b bs => rw [known _ (by rw [e]; exact List.cons_ne_nil _ _),e]; exact ⟨rfl,rfl⟩
    · have same : execI ⟨data,size,value,⟨hash',pre',codeAt'⟩⟩ code i (m.pc+n) m =
          execI ⟨data,size,value,⟨hash',pre',codeAt⟩⟩ code i (m.pc+n) m := by
        cases i <;> first | rfl | contradiction
      rw [same]
      cases s : execI ⟨data,size,value,⟨hash',pre',codeAt⟩⟩ code i (m.pc+n) m with
      | invoke => exact absurd (calls_back s).1 call
      | next | done => rfl
      | fail => trivial

/-- A stock run is one on each chain that knows more, too. -/
theorem exec_mono (B : Chain) : ∀ (fuel : Nat) (cd : Call) (code : List Nat) (m : Tarn.Machine) (out : Outcome),
    Extends cd.chain B → Served cd code fuel m → exec cd code fuel m = some out →
    exec { cd with chain := B } code fuel m = some out
  | 0, _, _, _, _, _, _, h => by cases h
  | n+1, cd, code, m, out, ext, ⟨here,rest⟩, h => by
    rw [exec] at h ⊢
    have moves := stock_moves cd B ext code m here
    revert h moves rest
    cases Tarn.step cd code m with
    | fail => intro _ h; cases h
    | next m' => intro rest h moves; rw [show Tarn.step _ code m = _ from moves]; exact exec_mono B n cd code m' out ext rest h
    | done o => intro _ h moves; rw [show Tarn.step _ code m = _ from moves]; exact h
    | invoke input target k =>
      intro rest h ⟨same,moves⟩
      rw [moves]
      dsimp only at h ⊢
      cases e : exec input target n ⟨0,[],fun _ => 0⟩ with
      | none => rw [e] at h; cases h
      | some o =>
        rw [e] at h
        rw [exec_mono B n input target _ o (same ▸ ext) rest.1 e]
        exact exec_mono B n cd code (k o) out ext (rest.2 o e) h

/-- Two runs of one call end the same. -/
theorem ends_once {cd : Call} {code : List Nat} {a b : Outcome} (ha : Tarn.Runs cd code a) (hb : Tarn.Runs cd code b) :
    a = b := by
  obtain ⟨n,ha⟩ := ha
  obtain ⟨k,hb⟩ := hb
  have ha := Kernel.exec_more cd code n k _ a ha
  have hb := Kernel.exec_more cd code k n _ b hb
  rw [Nat.add_comm] at hb
  exact Option.some.inj (ha.symm.trans hb)

/-- Accounts and their code, as a bundle lists them. -/
abbrev Pins := List (Nat × List Nat)

def Pins.codeAt (l : Pins) (a : Nat) : List Nat := ((l.find? fun p => p.1 == a).map (·.2)).getD []

/-- The chain with the bundle and nothing else. -/
def Pins.on (l : Pins) (ch : Chain) : Chain := { ch with codeAt := l.codeAt }

/-- The check of a bundle: one pass over its code and that of each account. -/
def Pins.ok (l : Pins) (code : List Nat) : Bool :=
  (code :: l.map (·.2)).all (copiesKnown fun v => !(l.codeAt (v % 2^160)).isEmpty)

theorem Pins.found (l : Pins) (a : Nat) : l.codeAt a = [] ∨ (a,l.codeAt a) ∈ l := by
  unfold Pins.codeAt
  cases f : l.find? fun p => p.1 == a with
  | none => exact .inl rfl
  | some p =>
    have e : p.1 = a := Nat.eq_of_beq_eq_true (List.find?_some (p := fun p : Nat × List Nat => p.1 == a) f)
    exact .inr (e ▸ List.mem_of_find?_eq_some f)

/-- A stock theorem holds in the unified machine under the equations that it
    has, and no more. On the chain of the bundle alone the run is `Served`,
    and both machines keep it on the chain of the call. A stock run has one
    outcome, so what `F` reads of the chain does not matter. -/
theorem runs_of_pins {code : List Nat} {F : Call → Outcome} (l : Pins) (ok : l.ok code = true)
    (stock : ∀ cd : Call, (∀ p ∈ l, cd.chain.codeAt p.1 = p.2) → Tarn.Runs cd code (F cd))
    (cd : TxCall) (pins : ∀ p ∈ l, cd.chain.codeAt p.1 = p.2) (own : Own) :
    Runs cd own code (ended own (F cd.toCall)) := by
  have ext : Extends (l.on cd.chain) cd.chain := by
    refine ⟨rfl,rfl,fun a some_ => ?_⟩
    rcases l.found a with none | mem
    · exact absurd none some_
    · exact pins _ mem
  have held : ∀ p ∈ l, l.codeAt p.1 = p.2 := by
    intro p mem
    have : ∃ q, l.find? (fun q => q.1 == p.1) = some q := by
      cases f : l.find? fun q => q.1 == p.1 with
      | some q => exact ⟨q,rfl⟩
      | none => exact absurd (Nat.beq_refl p.1) (List.find?_eq_none.mp f p mem)
    obtain ⟨q,f⟩ := this
    have e : q.1 = p.1 := Nat.eq_of_beq_eq_true (List.find?_some (p := fun q : Nat × List Nat => q.1 == p.1) f)
    rw [Pins.codeAt,f]
    exact (pins q (List.mem_of_find?_eq_some f)).symm.trans ((congrArg _ e).trans (pins p mem))
  have all := List.all_eq_true.mp ok
  have sat (a : Nat) : copiesKnown (knows (l.on cd.chain)) (l.codeAt a) = true := by
    rcases l.found a with none | mem
    · rw [none]; rfl
    · exact all _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,mem,rfl⟩))
  have root := all code List.mem_cons_self
  have served (n : Nat) : Served (onChain cd (l.on cd.chain)).toCall code n ⟨0,[],fun _ => 0⟩ :=
    served_of_copies _ sat n _ code _ rfl root ⟨false,root,nofun⟩
  have small := stock (onChain cd (l.on cd.chain)).toCall held
  have once : F (onChain cd (l.on cd.chain)).toCall = F cd.toCall := by
    obtain ⟨fuel,h⟩ := small
    exact ends_once ⟨fuel,exec_mono cd.chain fuel _ code _ _ ext (served fuel) h⟩ (stock cd.toCall pins)
  have run := lift_runs small own served
  rw [once] at run
  exact run.mono ext (by cases F cd.toCall <;> trivial)

/-- The same for one account. -/
theorem runs_of_pin {code : List Nat} {F : Call → Outcome} {a : Nat} {bs : List Nat} (ok : Pins.ok [(a,bs)] code = true)
    (stock : ∀ cd : Call, cd.chain.codeAt a = bs → Tarn.Runs cd code (F cd))
    (cd : TxCall) (pin : cd.chain.codeAt a = bs) (own : Own) : Runs cd own code (ended own (F cd.toCall)) :=
  runs_of_pins _ ok (fun cd held => stock cd (held _ List.mem_cons_self)) cd (List.forall_mem_singleton.mpr pin) own

/-! The bundle of examples/rom as `tarn build` made it: the runtime copies
two words from the account of its table. `stock` is what `tarn verify`
proves of it, `Verified.bytecode`, for the outcome `F` of the source. -/

@[irreducible] def twiddleCode : List Nat := bytesOf 144 0x600435610100811061000f575f5ffd5b604435610100811061001f575f5ffd5b9060011b61000101600290610020736bf639b5dc37f508086d90e8cab05ca7c40661fd3c6100205160f01c60243561300191099060011b61000101600290610020736bf639b5dc37f508086d90e8cab05ca7c40661fd3c6100205160f01c6064356130019109905f5260205260405ff3
def twiddleAt : Nat := 0x6bf639b5dc37f508086d90e8cab05ca7c40661fd
@[irreducible] def twiddles : List Nat := bytesOf 513 0x0000010d482094149d2f750cc72f702a611c8f23521f4b137022202f9023580ef916e40dcb2c4810000b9325252922102f0bbe203101e0267c243b0592198624a1102624391b03085f2b68113e0aab1c25139f224b2a9c2c1725462f61232d13ed0e25277f13cb2a9f23ee27000d3621890a410c72169f0976049221cd014e139420361447095c2b4a02d6296821cc240723010b9914d32c962bdb08760cd92e7b04bc0f91197a1544093e1ce221932f0f023324bd03fe24561c232910112401622d2f0bb800822e6d0ad0278318ea1cec166024d010511f4523c21eac13e426a022511a4a2f8b10f12c190fd510871c6612d527b3265d088b03bb0a900594041505c7095f23210490073d20281a5b214e2aba0a7e068929ba12c513372d280ec20c7b2e250ea42e141ce1144b0e7b1d972549273824e721c30c811dd3121819bf199900f30b152bd8109f0b1f20a50660193d1b2d2624139312ee23b424c02bd6261029f9276c07782fb01c4f01630a762c4c151f2de1179726f2134a097a09b1141a23c111642351120322dd0d83001b16910f8a1c84213d08f620b62824030529931cd82cc6094d24162a35143b2a0024622b802ff8187b2ad3067f04ec1d040519029f1eff1225066311141ce703f911ef0942220113e02181000327d801ba0dd62e5d26552e4e1f2125ac09f42de00a4f065e2eae0a062ceb14ab296124d6

theorem twiddle_runs {F : Call → Outcome}
    (stock : ∀ cd : Call, cd.chain.codeAt twiddleAt = twiddles → Tarn.Runs cd twiddleCode (F cd))
    (cd : TxCall) (rom : cd.chain.codeAt twiddleAt = twiddles) (own : Own) :
    Runs cd own twiddleCode (ended own (F cd.toCall)) :=
  runs_of_pin (by decide +kernel) stock cd rom own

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
  runs_of_pins (F := fun _ => .returns [0x1234]) [(0xaa,satellite),(0xcc,table)] (by decide +kernel)
    (fun cd held => satellite_stock cd (held (0xaa,_) (.head _)) (held (0xcc,_) (.tail _ (.head _))))
    cd (by simp only [List.forall_mem_cons,sat,tab,true_and]; exact nofun) own

-- Refused: an account that is not in the bundle, an address from the stack,
-- a PUSH that a jump goes around, and either of the first two in a satellite.
example : Pins.ok [(0xaa,satellite)] rootCode = false := by decide +kernel
example : Pins.ok [] twiddleCode = false := by decide +kernel
example : Pins.ok [(0xcc,table)] [0x60,0xcc,0x80,0x3c] = false := by decide +kernel
example : Pins.ok [(0xcc,table)] [0x60,0xcc,0x5b,0x3c] = false := by decide +kernel
example : Pins.ok [(0xaa,[0x5f,0x35,0x3c]),(0xcc,table)] rootCode = false := by decide +kernel
-- Bytes that nothing reaches may be anything, up to the next JUMPDEST.
example : Pins.ok [] [0x00,0x3c,0x3c] = true ∧ Pins.ok [] [0x00,0x5b,0x3c] = false := by decide +kernel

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
  blockCtx := { Sample.block with timestamp := 1700000000 }

/-- The bytes that the frame returns. -/
def returned (cd : TxCall) (code : List Nat) : Option (List Nat) :=
  match segment cd code 100 (start blank) with
  | some (.done r) => match answer r with
    | some (true,bytes) => some bytes
    | _ => none
  | _ => none

def signextends : List (List String) := rows (include_str "../../evmrun/tests/machine/signextend.txt")
def closeds : List (List String) := rows (include_str "../../evmrun/tests/machine/closed.txt")

#guard signextends.length = 54 ∧ closeds.length = 11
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
/-- info: 'Tarn.EVM.step_stock' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms step_stock
/-- info: 'Tarn.EVM.exec_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms exec_closed
/-- info: 'Tarn.EVM.closed_exec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms closed_exec
/-- info: 'Tarn.EVM.exec_segment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms exec_segment
/-- info: 'Tarn.EVM.lift_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lift_runs
/-- info: 'Tarn.EVM.closed_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms closed_own
/-- info: 'Tarn.EVM.static_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms static_keeps
/-- info: 'Tarn.EVM.fetch_tx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms fetch_tx
/-- info: 'Tarn.EVM.execute_tx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms execute_tx
/-- info: 'Tarn.EVM.step_tx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms step_tx
/-- info: 'Tarn.EVM.step_signextend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms step_signextend
/-- info: 'Tarn.EVM.runs_of_tx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms runs_of_tx
/-- info: 'Tarn.EVM.runs_to_tx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms runs_to_tx
/-- info: 'Tarn.EVM.runs_tx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms runs_tx
/-- info: 'Tarn.EVM.signextendW_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms signextendW_bit
/-- info: 'Tarn.EVM.signextend_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms signextend_runs
/-- info: 'Tarn.EVM.signextend_stuck' depends on axioms: [propext] -/
#guard_msgs in
#print axioms signextend_stuck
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
/-- info: 'Tarn.EVM.twiddle_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twiddle_runs
/-- info: 'Tarn.EVM.satellite_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms satellite_runs

end Tarn.EVM
