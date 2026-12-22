/- Tarn.Machine against the two machines it is to replace.

   1. A stock instruction does in it what `execI` says, but where a frame
      with an environment has to ask.
   2. A closed call computes what `exec` does.
   3. An instruction of Tx.Machine does the same in it, and so `Runs` is
      `Tx.Runs`.
   4. SIGNEXTEND, which neither of them has, bit by bit.

   The first two do not mention Tx.Machine and are what remains when it
   goes. -/
import Tarn.Machine
import Tarn.Tx.Lift
import Tarn.Proof.Sound

namespace Tarn.EVM
open Tx (TxCall Own Run Question BackedStep)
open Kernel (wordBytes_eq bytesOf_lt)

/-! ### Lists and memory -/

theorem drop_eq {α : Type} : ∀ (n : Nat) (l : List α), Tarn.drop n l = l.drop n
  | 0, _ => rfl
  | _+1, [] => rfl
  | n+1, _ :: l => drop_eq n l

theorem nth?_eq {α : Type} : ∀ (l : List α) (i : Nat), nth? l i = l[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i+1 => by rw [nth?,nth?_eq l i,List.getElem?_cons_succ]

theorem setN_eq {α : Type} : ∀ (l : List α) (i : Nat) (v : α), setN l i v = l.set i v
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: l, i+1, v => by rw [setN,setN_eq l i v,List.set_cons_succ]

theorem splitN_eq {α : Type} : ∀ (n : Nat) (l : List α),
    splitN n l = if n ≤ l.length then some (l.take n,l.drop n) else none
  | 0, _ => rfl
  | _+1, [] => rfl
  | n+1, a :: l => by
    rw [splitN,splitN_eq n l]
    by_cases h : n ≤ l.length
    · rw [ite_eq_left h,ite_eq_left (show n+1 ≤ (a :: l).length from Nat.succ_le_succ h)]; rfl
    · rw [ite_eq_right h,ite_eq_right (show ¬ n+1 ≤ (a :: l).length from fun g => h (Nat.le_of_succ_le_succ g))]

theorem readWords_eq (mem : Nat → Nat) : ∀ (n o : Nat),
    readWords mem o n = (List.range n).map fun i => loadWord mem (o + 32 * i)
  | 0, _ => rfl
  | n+1, o => by
    rw [readWords,readWords_eq mem n (o+32),List.range_succ_eq_map,List.map_cons,List.map_map]
    refine congrArg (loadWord mem o :: ·) (List.map_congr_left fun i _ => ?_)
    exact congrArg (loadWord mem) (by omega)

theorem dests_eq : ∀ (code : List Nat) (pc skip d : Nat),
    elem (pc+d) (jumpdests code pc skip) = isDest code d skip ∧
    ∀ q, q < pc → elem q (jumpdests code pc skip) = false
  | [], _, _, _ => ⟨rfl,fun _ _ => rfl⟩
  | op :: rest, pc, skip+1, d => by
    refine ⟨?_,fun q lt => (dests_eq rest (pc+1) skip 0).2 q (by omega)⟩
    cases d with
    | zero => exact (dests_eq rest (pc+1) skip 0).2 _ (by omega)
    | succ d =>
      rw [jumpdests,show pc+(d+1) = pc+1+d by omega]
      exact (dests_eq rest (pc+1) skip d).1
  | op :: rest, pc, 0, d => by
    have len : (if 0x5f ≤ op ∧ op ≤ 0x7f then op-0x5f else 0) = dataLen op := by
      simp only [dataLen,isPush,decide_eq_true_eq]
    simp only [jumpdests,len]
    constructor
    · cases d with
      | zero =>
        have none := (dests_eq rest (pc+1) (dataLen op) 0).2 pc (by omega)
        by_cases h : op = 0x5b
        · simp only [h,ite_true,Nat.add_zero,elem]; rfl
        · simp only [h,ite_false,Nat.add_zero,none]
          show false = (op == 0x5b)
          cases e : op == 0x5b with
          | true => exact absurd (Nat.eq_of_beq_eq_true e) h
          | false => rfl
      | succ d =>
        have rec_ := (dests_eq rest (pc+1) (dataLen op) d).1
        rw [show pc+1+d = pc+(d+1) by omega] at rec_
        by_cases h : op = 0x5b
        · simp only [h,ite_true,elem] at rec_ ⊢
          rw [ite_eq_right (by omega)]; exact rec_
        · simp only [h,ite_false]; exact rec_
    · intro q lt
      have none := (dests_eq rest (pc+1) (dataLen op) 0).2 q (by omega)
      by_cases h : op = 0x5b
      · simp only [h,ite_true,elem] at none ⊢
        rw [ite_eq_right (by omega)]; exact none
      · simp only [h,ite_false]; exact none

theorem isDest_eq (code : List Nat) (d : Nat) : Tarn.isDest code d = isDest code d := by
  have h := (dests_eq code 0 0 d).1
  rwa [Nat.zero_add] at h

theorem reply_eq (mem : Nat → Nat) (dest len : Nat) (data : List Nat) :
    copyBytes data dest len mem = writeReply mem dest len data := by
  funext k
  simp only [copyBytes,writeReply,write,bytesFrom,Nat.zero_add]

theorem reply_nil (mem : Nat → Nat) (dest len : Nat) : writeReply mem dest len [] = mem := by
  funext k
  simp only [writeReply,write,List.length_nil,Nat.min_zero,Nat.add_zero]
  exact ite_eq_right (by omega)

theorem reply_min (mem : Nat → Nat) (dest len : Nat) (data : List Nat) :
    copyBytes data dest (min len data.length) mem = writeReply mem dest len data := by
  rw [reply_eq,writeReply,writeReply,Nat.min_assoc,Nat.min_self]

theorem reply_part (mem : Nat → Nat) (dest off len : Nat) (data : List Nat) (h : off + len ≤ data.length) :
    copyBytes (data.drop off) dest len mem = write mem dest len (bytesFrom data off) := by
  funext k
  simp only [copyBytes,write,bytesFrom,List.length_drop,show min len (data.length-off) = len by omega]
  split
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]
  · rfl

theorem storeWord_eq (mem : Nat → Nat) (o v : Nat) :
    storeWord mem o v = write mem o 32 (bytesFrom (wordBytes v) 0) := by
  funext k
  simp only [storeWord,write,bytesFrom,Nat.zero_add,wordBytes_eq]
  split
  · refine (Nat.mod_eq_of_lt ?_).symm
    rw [List.getD_eq_getElem?_getD]
    cases h : (bytesOf 32 v)[k-o]? with
    | none => decide
    | some b => exact bytesOf_lt 32 v b (List.mem_of_getElem? h)
  · rfl

theorem storeByte_eq (mem : Nat → Nat) (o v : Nat) :
    storeByte mem o v = write mem o 1 fun _ => v % 256 := by
  funext k
  simp only [storeByte,write]
  by_cases h : k = o
  · rw [ite_eq_left h,ite_eq_left ⟨by omega,by omega⟩]
  · rw [ite_eq_right h,ite_eq_right fun ⟨a,b⟩ => h (Nat.le_antisymm (Nat.le_of_lt_succ b) a)]

theorem wsub_eq (a b : Nat) : (a+W-b)%W = wsub a b := by
  rw [Nat.add_comm]; rfl

/-! ### 1. The stock instructions -/

def ofStock : Tarn.Instr → Instr
  | .staticcall => .staticcall | .gt => .gt | .sgt => .sgt | .clz => .clz | .mcopy => .mcopy
  | .extcodecopy => .extcodecopy | .add => .add | .mul => .mul | .sub => .sub | .div => .div
  | .mod => .mod | .addmod => .addmod | .mulmod => .mulmod | .lt => .lt | .eq => .eq
  | .iszero => .iszero | .and => .and | .or => .or | .xor => .xor | .not => .not | .shl => .shl
  | .shr => .shr | .sdiv => .sdiv | .smod => .smod | .slt => .slt | .sar => .sar | .exp => .exp
  | .byte => .byte | .cdload => .cdload | .cdsize => .cdsize | .callvalue => .callvalue
  | .keccak => .keccak | .pop => .pop | .mload => .mload | .mstore => .mstore | .mstore8 => .mstore8
  | .codecopy => .codecopy | .cdcopy => .cdcopy | .jump => .jump | .jumpi => .jumpi
  | .jumpdest => .jumpdest | .ret => .ret | .revert => .revert
  | .push v => .push v | .dup j => .dup j | .swap j => .swap j

theorem opcode_stock (op : Nat) (np : isPush op = false) (i : Tarn.Instr) (h : opInstr op = some i) :
    opcode op = some (ofStock i) := by
  have table : ∀ op : Fin 256, isPush op = false →
      (opInstr op).all (fun i => opcode op == some (ofStock i)) = true := by decide +kernel
  by_cases lt : op < 256
  · have t := table ⟨op,lt⟩ np
    simp only [h,Option.all_some,beq_iff_eq] at t
    exact t
  · exfalso
    unfold opInstr at h
    repeat (rw [ite_eq_right (by omega)] at h)
    cases h

theorem push_bytes (op : Nat) (rest : List Nat) (p : isPush op = true) :
    Tarn.decode (op :: rest) = (decode (op :: rest)).bind fun (i,n) =>
      match i with | .push v => some (.push v,n) | _ => none := by
  have p' := of_decide_eq_true p
  simp only [Tarn.decode,decode,p,p',ite_true,splitN_eq,dataLen]
  by_cases h : op-0x5f ≤ rest.length
  · simp only [h,ite_true,List.length_take,Nat.min_eq_left h,true_and]
    split <;> rfl
  · have short : ¬ min (op-0x5f) rest.length = op-0x5f := by omega
    simp only [h,ite_false,List.length_take,short,false_and,Option.bind_none,and_self,ite_true]

theorem decode_stock {bytes : List Nat} {i : Tarn.Instr} {n : Nat} (h : Tarn.decode bytes = some (i,n)) :
    decode bytes = some (ofStock i,n) := by
  cases bytes with
  | nil => cases h
  | cons op rest =>
    cases p : isPush op with
    | true =>
      rw [push_bytes op rest p] at h
      cases d : decode (op :: rest) with
      | none => rw [d] at h; cases h
      | some x =>
        obtain ⟨j,k⟩ := x
        rw [d] at h
        cases j <;> simp only [Option.bind_some] at h <;> cases h
        rfl
    | false =>
      have p' := of_decide_eq_false p
      simp only [Tarn.decode,p',ite_false] at h
      simp only [decode,p,Bool.false_eq_true,ite_false]
      cases t : opInstr op with
      | none => rw [t] at h; cases h
      | some j =>
        rw [t] at h; cases h
        rw [opcode_stock op p _ t]; rfl

/-- A stock machine inside a frame. -/
def lift (m : Tarn.Machine) (own : Own) (ret : List Nat) : State := ⟨m.pc,m.stack,m.mem,own,ret⟩

/-- What a caller sees of a stock outcome. -/
def said : Outcome → Bool × List Nat
  | .returns ws => (true,wordsBytes ws)
  | .raw d => (true,d)
  | .reverts d => (false,d)

def ended (own : Own) : Outcome → Run
  | .returns ws => .pure ws own
  | .raw d => .raw d own
  | .reverts d => .reverts d

/-- The action is the stock step, in a frame whose account it leaves alone.
    `buffer` is what RETURNDATACOPY reads after it. -/
def Agrees (own : Own) (buffer : List Nat → Prop) : Tarn.Step → Action → Prop
  | .next m, a => ∃ ret, buffer ret ∧ a = .next (lift m own ret)
  | .done out, a => a = .exit (.done (ended own out))
  | .invoke input target k, a => ∃ cd k', a = .invoke cd target k' ∧ cd.toCall = input ∧
      ∀ out, k' (said out) = lift (k out) own (said out).2
  | .fail, a => a = .stuck

/-- Where a frame asks its environment and the stock machine cannot: a
    STATICCALL whose gas is not `W - 1`, and an EXTCODECOPY of an account
    whose code the chain does not know. -/
def Opens (ch : Chain) (i : Tarn.Instr) (stack : List Nat) : Prop :=
  match i, stack with
  | .staticcall, gas :: a :: _ :: _ :: _ :: _ :: _ => a < 2^160 ∧ gas ≠ W-1
  | .extcodecopy, a :: _ :: _ :: _ :: _ => ch.codeAt (a%2^160) = []
  | _, _ => False

instance (ch : Chain) (i : Tarn.Instr) (stack : List Nat) : Decidable (Opens ch i stack) := by
  unfold Opens
  split
  · exact inferInstance
  · exact match ch.codeAt _ with | [] => isTrue rfl | _ :: _ => isFalse nofun
  · exact isFalse id

/-- Everywhere else each stock instruction does what `execI` says. -/
theorem base_step (cd : TxCall) (code : List Nat) (m : State) (pc : Nat) (i : Tarn.Instr)
    (shut : ¬ Opens cd.chain i m.stack) :
    Agrees m.own (fun ret => i ≠ .staticcall → ret = m.ret)
      (execI cd.toCall code i pc ⟨m.pc,m.stack,m.mem⟩) (execute cd code m pc (ofStock i)) := by
  obtain ⟨p,stack,mem,own,ret⟩ := m
  cases i
  case staticcall =>
    rcases stack with _|⟨gas,_|⟨a,_|⟨i,_|⟨n,_|⟨o,_|⟨l,st⟩⟩⟩⟩⟩⟩ <;> try rfl
    simp only [ofStock,execI,execute]
    by_cases big : 2^160 ≤ a
    · rw [ite_eq_left big]
      split <;> rfl
    · have g : gas = W-1 := Decidable.byContradiction fun g => shut ⟨Nat.not_le.mp big,g⟩
      rw [ite_eq_right (not_not_intro g),ite_eq_right (show ¬ a ≥ 2^160 from big),ite_eq_right big,ite_eq_right (not_not_intro g)]
      cases Precompile.ofAddr a with
      | some p =>
        dsimp only
        cases cd.chain.precompile p (bytesAt mem i n) with
        | some out => exact ⟨out,fun h => absurd rfl h,by rw [reply_min]; rfl⟩
        | none => exact ⟨[],fun h => absurd rfl h,by dsimp only; rw [reply_nil]; rfl⟩
      | none =>
        dsimp only
        cases cd.chain.codeAt a with
        | nil => rfl
        | cons b bs =>
          refine ⟨_,_,rfl,rfl,fun out => ?_⟩
          cases out <;> simp only [said,reply_eq,lift] <;> rfl
  case extcodecopy =>
    rcases stack with _|⟨a,_|⟨dst,_|⟨off,_|⟨len,st⟩⟩⟩⟩ <;> try rfl
    simp only [ofStock,execI,execute]
    cases h : cd.chain.codeAt (a%2^160) with
    | nil => exact absurd h shut
    | cons b bs => exact ⟨ret,fun _ => rfl,rfl⟩
  case dup j =>
    simp only [ofStock,execI,execute,dupN,nth?_eq]
    cases stack[j-1]? with
    | none => rfl
    | some v => exact ⟨ret,fun _ => rfl,rfl⟩
  case swap j =>
    cases stack with
    | nil => rfl
    | cons a st =>
      simp only [ofStock,execI,execute,swapN,nth?_eq,setN_eq]
      cases st[j-1]? with
      | none => rfl
      | some v => exact ⟨ret,fun _ => rfl,rfl⟩
  case jump =>
    rcases stack with _|⟨d,st⟩ <;> try rfl
    simp only [ofStock,execI,execute,isDest_eq]
    split
    · exact ⟨ret,fun _ => rfl,rfl⟩
    · rfl
  case jumpi =>
    rcases stack with _|⟨d,_|⟨c,st⟩⟩ <;> try rfl
    simp only [ofStock,execI,execute,isDest_eq]
    split
    · exact ⟨ret,fun _ => rfl,rfl⟩
    split
    · exact ⟨ret,fun _ => rfl,rfl⟩
    · rfl
  case ret =>
    rcases stack with _|⟨off,_|⟨len,st⟩⟩ <;> try rfl
    simp only [ofStock,execI,execute,readWords_eq]
    split <;> rfl
  case sub =>
    rcases stack with _|⟨a,_|⟨b,st⟩⟩ <;> try rfl
    exact ⟨ret,fun _ => rfl,by simp only [ofStock,execute,wsub_eq]; rfl⟩
  case mstore =>
    rcases stack with _|⟨a,_|⟨b,st⟩⟩ <;> try rfl
    exact ⟨ret,fun _ => rfl,by simp only [ofStock,execute,storeWord_eq]; rfl⟩
  case mstore8 =>
    rcases stack with _|⟨a,_|⟨b,st⟩⟩ <;> try rfl
    exact ⟨ret,fun _ => rfl,by simp only [ofStock,execute,storeByte_eq]; rfl⟩
  all_goals
    first
    | exact ⟨ret,fun _ => rfl,rfl⟩
    | (rcases stack with _|⟨a,_|⟨b,_|⟨c,st⟩⟩⟩ <;> first | rfl | exact ⟨ret,fun _ => rfl,rfl⟩)

/-- And there the frame asks. -/
theorem base_asks (cd : TxCall) (code : List Nat) (m : State) (pc : Nat) (i : Tarn.Instr)
    (opens : Opens cd.chain i m.stack) :
    ∃ q k, execute cd code m pc (ofStock i) = .exit (.ask q m.own k) := by
  obtain ⟨p,stack,mem,own,ret⟩ := m
  unfold Opens at opens
  split at opens
  · rename_i eq
    dsimp only at eq
    subst eq
    simp only [ofStock,execute,ite_eq_right (Nat.not_le.mpr opens.1),ite_eq_left opens.2]
    exact ⟨_,_,rfl⟩
  · rename_i eq
    dsimp only at eq
    subst eq
    simp only [ofStock,execute,opens]
    exact ⟨_,_,rfl⟩
  · exact opens.elim

theorem fetch_stock {code : List Nat} {pc : Nat} {i : Tarn.Instr} {n : Nat}
    (h : Tarn.decode (Tarn.drop pc code) = some (i,n)) : fetch code pc = some (ofStock i,pc+n) := by
  rw [drop_eq] at h
  rw [fetch,decode_stock h]; rfl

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

/-! What the driver says of itself. The first shows that the list in
`readsOwn` is complete, and the second that a callee cannot write. -/

/-- An action without the state of the account. -/
inductive Seen where
  | next (pc : Nat) (stack : List Nat) (mem : Nat → Nat) (ret : List Nat)
  | done (a : Option (Bool × List Nat))
  | ask | stuck
  | invoke (cd : TxCall) (code : List Nat) (resume : Bool × List Nat → Seen)

def seen (m : State) : Seen := .next m.pc m.stack m.mem m.ret

def Action.seen : Action → Seen
  | .next m => EVM.seen m
  | .exit (.done r) => .done (answer r)
  | .exit (.ask ..) => .ask
  | .invoke cd code k => .invoke cd code fun a => EVM.seen (k a)
  | .stuck => .stuck

theorem step_blind (cd : TxCall) (code : List Nat) (m : State) (own : Own)
    (h : readsOwn code m.pc = false) : (step cd code { m with own }).seen = (step cd code m).seen := by
  obtain ⟨p,stack,mem,own₀,ret⟩ := m
  unfold readsOwn at h
  unfold step
  dsimp only at h ⊢
  cases f : fetch code p with
  | none => rfl
  | some x =>
    obtain ⟨i,n⟩ := x
    rw [f] at h
    cases i
    case sload | tload | selfbalance => cases h
    case dup | swap | jump | jumpi | ret | retcopy | sstore | tstore | log | selfdestruct | extcodecopy
        | staticcall | create | create2 =>
      rcases stack with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,st⟩⟩⟩⟩⟩⟩⟩ <;> first
        | rfl
        | (simp only [execute]; repeat' split) <;> rfl
    -- `split` would enter the function that takes the reply.
    case callcode | delegatecall =>
      rcases stack with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,st⟩⟩⟩⟩⟩⟩⟩ <;> try rfl
      all_goals
        simp only [execute]
        by_cases big : 2^160 ≤ b
        · simp only [big,ite_true] <;> rfl
        · simp only [big,ite_false] <;> rfl
    case call =>
      rcases stack with _|⟨gas,_|⟨a,_|⟨v,_|⟨i,_|⟨n,_|⟨o,_|⟨l,st⟩⟩⟩⟩⟩⟩⟩ <;> try rfl
      simp only [execute]
      by_cases big : 2^160 ≤ a
      · simp only [big,ite_true] <;> rfl
      · simp only [big,ite_false]
        by_cases paid : cd.static = true ∧ 0 < v
        · simp only [paid,and_self,ite_true] <;> rfl
        · simp only [paid,ite_false] <;> rfl
    all_goals first
      | rfl
      | (rcases stack with _|⟨a,_|⟨b,_|⟨c,st⟩⟩⟩ <;> rfl)

theorem closed_blind : ∀ (fuel : Nat) (cd : TxCall) (code : List Nat) (m m' : State),
    seen m = seen m' → closed cd code fuel m = closed cd code fuel m'
  | 0, _, _, _, _, _ => rfl
  | n+1, cd, code, ⟨p,stack,mem,own,ret⟩, ⟨p',stack',mem',own',ret'⟩, same => by
    cases same
    rw [closed,closed]
    dsimp only
    cases r : readsOwn code p with
    | true => rfl
    | false =>
      have b := step_blind cd code ⟨p,stack,mem,own',ret⟩ own r
      dsimp only at b
      simp only [Bool.false_eq_true,ite_false]
      revert b
      cases step cd code ⟨p,stack,mem,own,ret⟩ with
      | next a =>
        cases step cd code ⟨p,stack,mem,own',ret⟩ with
        | next b => exact fun h => closed_blind n cd code a b h
        | exit b => cases b <;> exact fun h => by cases h
        | invoke | stuck => exact fun h => by cases h
      | stuck =>
        cases step cd code ⟨p,stack,mem,own',ret⟩ with
        | exit b => cases b <;> exact fun h => by cases h
        | stuck => exact fun _ => rfl
        | invoke | next => exact fun h => by cases h
      | exit a =>
        cases step cd code ⟨p,stack,mem,own',ret⟩ with
        | exit b =>
          cases a <;> cases b <;> intro h <;> first | rfl | (cases h; done) | skip
          exact Seen.done.inj h
        | invoke | stuck | next => cases a <;> exact fun h => by cases h
      | invoke c t k =>
        cases step cd code ⟨p,stack,mem,own',ret⟩ with
        | invoke c' t' k' =>
          intro h
          obtain ⟨rfl,rfl,h'⟩ := Seen.invoke.inj h
          have h' : ∀ a, seen (k a) = seen (k' a) := congrFun h'
          dsimp only
          split
          · rename_i a _
            exact closed_blind n cd code (k a) (k' a) (h' a)
          · rfl
        | exit b => cases b <;> exact fun h => by cases h
        | next | stuck => exact fun h => by cases h

/-- Whatever the account of the callee holds, the answer is the same. -/
theorem closed_own (cd : TxCall) (code : List Nat) (fuel : Nat) (own own' : Own) :
    closed cd code fuel (start own) = closed cd code fuel (start own') := closed_blind fuel cd code _ _ rfl

/-- The action leaves the account at `own`, and so does what it calls. -/
def Action.keeps (own : Own) : Action → Prop
  | .next m => m.own = own
  | .invoke cd _ k => cd.static = true ∧ ∀ a, (k a).own = own
  | .exit _ | .stuck => True

/-- A static frame leaves its account as it is, until an answer changes it. -/
theorem static_keeps (cd : TxCall) (code : List Nat) (m : State) (static : cd.static = true) :
    (step cd code m).keeps m.own := by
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
          | rfl
          | exact ⟨rfl,fun _ => rfl⟩
          | exact absurd static (by assumption)
    -- `split` would enter the function that takes the reply.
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
      | rfl
      | (rcases stack with _|⟨a,_|⟨b,_|⟨c,st⟩⟩⟩ <;> first | trivial | rfl)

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

theorem signextendW_low (b x : Nat) : (x % 2^(8*b+8)).testBit (8*b+7) =
    decide (2^(8*b+7) ≤ x % 2^(8*b+8)) := by
  have lt := Nat.mod_lt x (Nat.two_pow_pos (8*b+8))
  rw [show 8*b+8 = 8*b+7+1 from rfl,Nat.pow_succ] at lt ⊢
  generalize x % (2^(8*b+7)*2) = y at lt ⊢
  by_cases le : 2^(8*b+7) ≤ y
  · rw [decide_eq_true le,Nat.testBit_eq_decide_div_mod_eq]
    have : y / 2^(8*b+7) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [this]; rfl
  · rw [decide_eq_false le]
    exact Nat.testBit_lt_two_pow (Nat.not_le.mp le)

theorem ones : ∀ n i : Nat, (2^n-1).testBit i = decide (i < n)
  | 0, i => by rw [show 2^0-1 = 0 from rfl,Nat.zero_testBit]; rfl
  | n+1, 0 => by
    have := Nat.two_pow_pos n
    rw [Nat.testBit_zero,Nat.pow_succ,show (2^n*2-1)%2 = 1 by omega]; rfl
  | n+1, i+1 => by
    have := Nat.two_pow_pos n
    rw [Nat.testBit_succ,Nat.pow_succ,show (2^n*2-1)/2 = 2^n-1 by omega,ones n i]
    exact decide_eq_decide.mpr Nat.succ_lt_succ_iff.symm

/-- The Yellow Paper: below the sign the bits stay, and from the sign up
    each is the sign. -/
theorem signextendW_bit {b x i : Nat} (h : b < 31) (lt : i < 256) :
    (signextendW b x).testBit i = x.testBit (if i < 8*b+7 then i else 8*b+7) := by
  have sign := signextendW_low b x
  have low (j : Nat) (hj : j < 8*b+8) : (x % 2^(8*b+8)).testBit j = x.testBit j := by
    rw [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and]
  have below := Nat.mod_lt x (Nat.two_pow_pos (8*b+8))
  rw [low _ (by omega)] at sign
  rw [signextendW,ite_eq_left h]
  dsimp only
  by_cases neg : 2^(8*b+7) ≤ x % 2^(8*b+8)
  · rw [decide_eq_true neg] at sign
    have top : W - 2^(8*b+8) = 2^(8*b+8) * (2^(256-(8*b+8)) - 1) := by
      rw [Nat.mul_sub,Nat.mul_one,← Nat.pow_add,show 8*b+8+(256-(8*b+8)) = 256 by omega]; rfl
    rw [ite_eq_left neg,top,Nat.testBit_two_pow_mul_add _ below]
    by_cases inside : i < 8*b+8
    · rw [ite_eq_left inside,low i inside]
      split
      · rfl
      · rw [show i = 8*b+7 by omega]
    · rw [ite_eq_right inside,ite_eq_right (by omega),sign,ones]
      exact decide_eq_true (by omega)
  · rw [decide_eq_false neg] at sign
    rw [ite_eq_right neg,Nat.testBit_mod_two_pow]
    split
    · rw [decide_eq_true (by omega),Bool.true_and]
    · rw [sign]
      by_cases inside : i < 8*b+8
      · rw [show i = 8*b+7 by omega,sign,Bool.and_false]
      · rw [decide_eq_false inside,Bool.false_and]

theorem signextendW_lt (b x : Nat) : signextendW b x < W := by
  unfold signextendW
  split
  · rename_i h
    have below := Nat.mod_lt x (Nat.two_pow_pos (8*b+8))
    have fits : 2^(8*b+8) ≤ W := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only
    split <;> omega
  · exact Nat.mod_lt _ (Nat.two_pow_pos 256)

/-- From byte 31 on it is the word itself. -/
theorem signextendW_all {b x : Nat} (h : 31 ≤ b) (lt : x < W) : signextendW b x = x := by
  rw [signextendW,ite_eq_right (Nat.not_lt.mpr h),Nat.mod_eq_of_lt lt]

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

/-! ### What the definitions rest on -/

open Lean Elab Command in
/-- info: [Tarn.Lang, Tarn.Machine, Tarn.Plain, Tarn.Tx.Tree] -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  let mut met : NameSet := {}
  let mut left := #[``Runs]
  let mut modules : NameSet := {}
  while !left.isEmpty do
    let name := left.back!
    left := left.pop
    if met.contains name then continue
    met := met.insert name
    let some info := env.find? name | throwError name
    if let some i := env.getModuleIdxFor? name then
      let m := env.header.moduleNames[i.toNat]!
      if m.getRoot == `Tarn then modules := modules.insert m
    left := left ++ info.type.getUsedConstants ++ (info.value?.map (·.getUsedConstants)).getD #[]
    if let .inductInfo v := info then left := left ++ v.ctors
  logInfo m!"{(modules.toList.toArray.qsort (·.toString < ·.toString)).toList}"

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

end Tarn.EVM
