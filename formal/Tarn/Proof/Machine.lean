/- What Machine.lean says of itself, and that it does what Evm.lean says.

   - A stock instruction does what `execI` says (`base_step`), but where a
     frame with an environment has to ask.
   - What a callee answers does not depend on its account, and a static
     frame leaves the account as it is.
   - Every stack item stays below 2^256 (`step_words`).
   - A run that asks for no code stays a run on a chain that knows more
     (`Runs.mono`).
   - SIGNEXTEND, bit by bit.

   Tx/Lift takes runs of the stock machine over with these. -/
import Tarn.Machine
import Tarn.Proof.Sound

namespace Tarn.EVM
open Tx (TxCall Own Run Question)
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

/-! ### The stock instructions -/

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
def frame (m : Tarn.Machine) (own : Own) (ret : List Nat) : State := ⟨m.pc,m.stack,m.mem,own,ret⟩

/-- What a caller sees of a stock outcome. -/
def said : Outcome → Bool × List Nat
  | .returns ws => (true,wordsBytes ws)
  | .raw d => (true,d)
  | .reverts d => (false,d)

/-- The action is the stock step, in a frame whose account it leaves alone.
    `buffer` is what RETURNDATACOPY reads after it. -/
def Agrees (own : Own) (buffer : List Nat → Prop) : Tarn.Step → Action → Prop
  | .next m, a => ∃ ret, buffer ret ∧ a = .next (frame m own ret)
  | .done out, a => a = .exit (.done (ended own out))
  | .invoke input target k, a => ∃ cd k', a = .invoke cd target k' ∧ cd.toCall = input ∧
      ∀ out, k' (said out) = frame (k out) own (said out).2
  | .fail, a => a = .stuck

/-- Where a frame asks its environment and the stock machine cannot: a
    STATICCALL whose gas is not `W - 1`, and an EXTCODECOPY of an account
    whose code the chain does not know. -/
def Opens (ch : Chain) (i : Tarn.Instr) (stack : List Nat) : Prop :=
  match i, stack with
  | .staticcall, gas :: a :: _ :: _ :: _ :: _ :: _ => a < 2^160 ∧ gas ≠ W-1
  | .extcodecopy, a :: _ :: _ :: _ :: _ => ch.codeAt (a%2^160) = []
  | _, _ => False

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
          cases out <;> simp only [said,reply_eq,frame] <;> rfl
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

/-! ### The account of a callee

What the driver says of itself. The first shows that the list in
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

/-! ### SIGNEXTEND -/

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

/-! ### Words on the stack -/

/-- Every stack item is a word. -/
def Words (m : State) : Prop := ∀ x ∈ m.stack, x < W

/-- Wherever the frame goes on after the action, whatever it is answered. -/
def Action.words : Action → Prop
  | .next m => Words m
  | .exit (.ask q _ k) => ∀ a : q.Answer, Words (k a)
  | .invoke _ _ k => ∀ a, Words (k a)
  | .exit (.done _) | .stuck => True

theorem words_cons {x : Nat} {st : List Nat} (h : x < W) (t : ∀ y ∈ st, y < W) : ∀ y ∈ x :: st, y < W :=
  List.forall_mem_cons.mpr ⟨h,t⟩
private theorem rest {l : List Nat} (n : Nat) (h : ∀ x ∈ l, x < W) : ∀ x ∈ l.drop n, x < W :=
  fun x m => h x (List.mem_of_mem_drop m)
private theorem item {l : List Nat} {a : Nat} (n : Nat) (h : ∀ x ∈ l, x < W) (e : l[n]? = some a) : a < W :=
  h a (List.mem_of_getElem? e)

private theorem mod_word (x : Nat) : x % W < W := Nat.mod_lt _ (Nat.two_pow_pos 256)
private theorem addr_word (x : Nat) : x % 2^160 < W :=
  Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 160)) (Nat.pow_le_pow_right (by decide) (by decide))
private theorem bit_word (p : Prop) [Decidable p] : (if p then 1 else 0) < W := by split <;> decide

private theorem div_word {a : Nat} (b : Nat) (h : a < W) : wdiv a b < W := by
  unfold wdiv; split
  · decide
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h
private theorem rem_word {a : Nat} (b : Nat) (h : a < W) : wmod a b < W := by
  unfold wmod; split
  · decide
  · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h
/-- A remainder, or 0 modulo zero: ADDMOD and MULMOD. -/
private theorem below_word {n : Nat} (x : Nat) (h : n < W) : (if n = 0 then 0 else x % n) < W := by
  split
  · decide
  · rename_i z; exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero z)) h
private theorem byte_word (i a : Nat) : wbyte i a < W := by
  unfold wbyte; split
  · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  · decide
private theorem shl_word (s a : Nat) : wshl s a < W := by
  unfold wshl; split
  · exact mod_word _
  · decide
private theorem shr_word (s : Nat) {a : Nat} (h : a < W) : wshr s a < W := by
  unfold wshr; split
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h
  · decide
private theorem clz_word (a : Nat) : wclz a < W := by
  unfold wclz clzW; dsimp only; split
  · decide
  · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)

/-- The words that a PUSH leaves. -/
theorem push_word {bytes : List Nat} {v n : Nat} (h : decode bytes = some (.push v,n)) : v < W := by
  cases bytes with
  | nil => cases h
  | cons op rest =>
    rw [decode] at h
    by_cases p : isPush op = true
    · rw [ite_eq_left p] at h
      dsimp only at h
      have p := of_decide_eq_true p
      split at h
      · rename_i c
        cases h
        have all : ∀ b ∈ rest.take (dataLen op), b < 256 := fun b hb =>
          of_decide_eq_true (List.all_eq_true.mp c.2 b hb)
        have lt := Kernel.beNat_lt _ 0 0 all (by decide)
        have len : dataLen op ≤ 32 := by rw [dataLen]; split <;> omega
        rw [c.1,Nat.zero_add] at lt
        exact Nat.lt_of_lt_of_le lt (Nat.le_trans (Nat.pow_le_pow_right (by decide) len) (by decide))
      · cases h
    · rw [ite_eq_right p] at h
      exfalso
      cases o : opcode op with
      | none => rw [o] at h; cases h
      | some i =>
        rw [o] at h
        cases h
        unfold opcode at o
        split at o <;> first | (cases o; done) | skip
        repeat' split at o
        all_goals cases o

/-- An instruction leaves words where it finds words. -/
theorem execute_words (cd : TxCall) (code : List Nat) (m : State) (pc : Nat) (i : Instr) (words : Words m)
    (push : ∀ v, i = .push v → v < W) : (execute cd code m pc i).words := by
  obtain ⟨p,stack,mem,own,ret⟩ := m
  have words : ∀ x ∈ stack, x < W := words
  cases i
  case push v => exact words_cons (push v rfl) words
  case dup j =>
    simp only [execute]
    cases e : stack[j-1]? with
    | none => trivial
    | some v => exact words_cons (words v (List.mem_of_getElem? e)) words
  case swap j =>
    cases stack with
    | nil => trivial
    | cons a st =>
      have ⟨ha,hs⟩ := List.forall_mem_cons.mp words
      simp only [execute]
      cases e : st[j-1]? with
      | none => trivial
      | some b =>
        refine words_cons (hs b (List.mem_of_getElem? e)) fun y hy => ?_
        rcases List.mem_or_eq_of_mem_set hy with h | h
        · exact hs y h
        · exact h ▸ ha
  case log n =>
    rcases stack with _|⟨a,_|⟨b,st⟩⟩ <;> try trivial
    simp only [execute]
    repeat' split
    all_goals first | trivial | exact rest n (rest 2 words :)
  -- `split` would enter the function that takes the reply.
  case callcode | delegatecall =>
    rcases stack with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,st⟩⟩⟩⟩⟩⟩⟩ <;> try trivial
    all_goals
      simp only [execute]
      by_cases big : 2^160 ≤ b
      · simp only [big,ite_true] <;> trivial
      · simp only [big,ite_false]
        first
        | trivial
        | exact fun | .failed _ => words_cons (bit_word _) (rest 6 words :)
                    | .ok .. => words_cons (bit_word _) (rest 6 words :)
        | exact fun | .failed _ => words_cons (bit_word _) (rest 7 words :)
                    | .ok .. => words_cons (bit_word _) (rest 7 words :)
  case call =>
    rcases stack with _|⟨gas,_|⟨a,_|⟨v,_|⟨i,_|⟨n,_|⟨o,_|⟨l,st⟩⟩⟩⟩⟩⟩⟩ <;> try trivial
    simp only [execute]
    by_cases big : 2^160 ≤ a
    · simp only [big,ite_true] <;> trivial
    · simp only [big,ite_false]
      by_cases paid : cd.static = true ∧ 0 < v
      · simp only [paid,and_self,ite_true] <;> trivial
      · simp only [paid,ite_false]
        exact fun | .failed _ => words_cons (bit_word _) (rest 7 words :)
                  | .ok .. => words_cons (bit_word _) (rest 7 words :)
  case create | create2 =>
    rcases stack with _|⟨a,_|⟨b,_|⟨c,_|⟨d,st⟩⟩⟩⟩ <;> try trivial
    all_goals
      simp only [execute]
      by_cases halts : cd.static = true ∨ initLimit < c
      · simp only [halts,ite_true] <;> trivial
      · simp only [halts,ite_false]
        first
        | trivial
        | exact fun | .failed _ => words_cons (Nat.two_pow_pos 256) (rest 3 words :)
                    | .ok .. => words_cons (addr_word _) (rest 3 words :)
        | exact fun | .failed _ => words_cons (Nat.two_pow_pos 256) (rest 4 words :)
                    | .ok .. => words_cons (addr_word _) (rest 4 words :)
  case staticcall =>
    rcases stack with _|⟨gas,_|⟨a,_|⟨i,_|⟨n,_|⟨o,_|⟨l,st⟩⟩⟩⟩⟩⟩ <;> try trivial
    have back (b : Bool) : ∀ y ∈ (if b then 1 else 0) :: st, y < W := words_cons (bit_word _) (rest 6 words :)
    simp only [execute]
    repeat' split
    all_goals first | trivial | exact fun a => back a.1 | exact back true | exact back false
  case extcodecopy =>
    rcases stack with _|⟨a,_|⟨b,_|⟨c,_|⟨d,st⟩⟩⟩⟩ <;> try trivial
    simp only [execute]
    split
    · exact fun _ => (rest 4 words :)
    · exact (rest 4 words :)
  case gas => exact fun _ => words_cons (mod_word _) words
  case balance | extcodesize | extcodehash =>
    cases stack with
    | nil => trivial
    | cons a st => exact fun _ => words_cons (mod_word _) (rest 1 words :)
  all_goals
    rcases stack with _|⟨a,_|⟨b,_|⟨c,st⟩⟩⟩ <;> try trivial
    all_goals
      simp only [execute]
      repeat' split
      all_goals first
        | trivial
        | exact words
        | exact (rest 1 words :)
        | exact (rest 2 words :)
        | exact (rest 3 words :)
        | refine words_cons ?_ (by first
            | exact words | exact (rest 1 words :) | exact (rest 2 words :) | exact (rest 3 words :))
      all_goals first
        | exact mod_word _
        | exact addr_word _
        | exact bit_word _
        | exact Kernel.loadWord_lt _ _
        | exact signextendW_lt _ _
        | exact Kernel.sdivW_lt _ _
        | exact Kernel.smodW_lt _ _
        | exact Kernel.sltW_lt _ _
        | exact Kernel.sarW_lt _ (item 1 words rfl)
        | exact Nat.and_lt_two_pow _ (item 1 words rfl)
        | exact Nat.or_lt_two_pow (item 0 words rfl) (item 1 words rfl)
        | exact Nat.xor_lt_two_pow (item 0 words rfl) (item 1 words rfl)
        | exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
        | exact div_word _ (item 0 words rfl)
        | exact rem_word _ (item 0 words rfl)
        | exact below_word _ (item 2 words rfl)
        | exact byte_word _ _
        | exact shl_word _ _
        | exact shr_word _ (item 1 words rfl)
        | exact clz_word _

/-- A step keeps every stack item a word, whatever each answer is. -/
theorem step_words (cd : TxCall) (code : List Nat) (m : State) (words : Words m) : (step cd code m).words := by
  unfold step
  cases f : fetch code m.pc with
  | none => trivial
  | some x =>
    obtain ⟨i,n⟩ := x
    refine execute_words cd code m n i words fun v e => ?_
    subst e
    unfold fetch at f
    cases d : decode (code.drop m.pc) with
    | none => rw [d] at f; cases f
    | some y =>
      obtain ⟨j,l⟩ := y
      rw [d] at f
      simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at f
      exact push_word (f.1 ▸ d)

theorem start_words (own : Own) : Words (start own) := nofun

/-! ### A chain that knows more -/

/-- The same call on another chain. -/
def onChain (cd : TxCall) (B : Chain) : TxCall := { cd with chain := B }

/-- `B` has the hash and the precompiles of `A`, and the code that `A` knows. -/
structure Extends (A B : Chain) : Prop where
  hash : B.hash = A.hash
  precompile : B.precompile = A.precompile
  code : ∀ a, A.codeAt a ≠ [] → B.codeAt a = A.codeAt a

/-- What an action on `A` becomes on `B`. Where `A` does not know a code,
    `B` may, so a stuck action and the question of a code may become any. -/
def Action.Moves (A B : Chain) : Action → Action → Prop
  | .stuck, _ | .exit (.ask (.code _) _ _), _ => True
  | .invoke cd code k, a => cd.chain = A ∧ a = .invoke (onChain cd B) code k
  | .next m, a => a = .next m
  | .exit b, a => a = .exit b

/-- An action that neither calls nor asks. -/
def Action.Quiet : Action → Prop
  | .invoke .. | .exit (.ask ..) => False
  | _ => True

theorem same {A B : Chain} : ∀ a : Action, a.Quiet → ∀ b, b = a → a.Moves A B b
  | .next _, _, _, h | .exit (.done _), _, _, h => h
  | .stuck, _, _, _ => trivial

theorem step_moves (cd : TxCall) (B : Chain) (ext : Extends cd.chain B) (code : List Nat) (m : State) :
    (step cd code m).Moves cd.chain B (step (onChain cd B) code m) := by
  obtain ⟨p,stack,mem,own,ret⟩ := m
  obtain ⟨⟨data,size,value,⟨hash,pre,codeAt⟩⟩,caller,static,self,block⟩ := cd
  obtain ⟨hash',pre',codeAt'⟩ := B
  obtain ⟨h,q,known⟩ := ext
  dsimp only at h q known
  subst h q
  unfold step
  dsimp only
  cases fetch code p with
  | none => trivial
  | some x =>
    obtain ⟨i,n⟩ := x
    dsimp only
    cases i
    case extcodecopy =>
      rcases stack with _|⟨a,_|⟨b,_|⟨c,_|⟨d,st⟩⟩⟩⟩ <;> try trivial
      simp only [execute,onChain]
      cases e : codeAt (a%2^160) with
      | nil => trivial
      | cons b bs => rw [known _ (by rw [e]; exact List.cons_ne_nil _ _),e]; rfl
    case staticcall =>
      rcases stack with _|⟨gas,_|⟨a,_|⟨i,_|⟨n,_|⟨o,_|⟨l,st⟩⟩⟩⟩⟩⟩ <;> try trivial
      simp only [execute,onChain]
      by_cases big : 2^160 ≤ a
      · simp only [big,ite_true] <;> trivial
      · simp only [big,ite_false]
        by_cases asks : gas ≠ W-1
        · rw [ite_eq_left asks,ite_eq_left asks]; rfl
        · rw [ite_eq_right asks,ite_eq_right asks]
          cases Precompile.ofAddr a with
          | some p => dsimp only; cases pre' p (bytesAt mem i n) <;> rfl
          | none =>
            dsimp only
            cases e : codeAt a with
            | nil => trivial
            | cons b bs => rw [known _ (by rw [e]; exact List.cons_ne_nil _ _),e]; exact ⟨rfl,rfl⟩
    case callcode | delegatecall =>
      rcases stack with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,st⟩⟩⟩⟩⟩⟩⟩ <;> try trivial
      all_goals
        simp only [execute]
        by_cases big : 2^160 ≤ b
        · simp only [big,ite_true] <;> trivial
        · simp only [big,ite_false] <;> first | trivial | rfl
    case call =>
      rcases stack with _|⟨gas,_|⟨a,_|⟨v,_|⟨i,_|⟨n,_|⟨o,_|⟨l,st⟩⟩⟩⟩⟩⟩⟩ <;> try trivial
      simp only [execute,onChain]
      by_cases big : 2^160 ≤ a
      · simp only [big,ite_true] <;> trivial
      · simp only [big,ite_false]
        by_cases paid : static = true ∧ 0 < v
        · simp only [paid,and_self,ite_true] <;> rfl
        · simp only [paid,ite_false] <;> rfl
    case dup | swap | jump | jumpi | ret | retcopy | sstore | tstore | log | selfdestruct =>
      rcases stack with _|⟨a,_|⟨b,_|⟨c,_|⟨d,st⟩⟩⟩⟩ <;> first
        | trivial
        | rfl
        | (refine same _ ?_ _ rfl; simp only [execute]; repeat' split) <;> trivial
    case create | create2 =>
      rcases stack with _|⟨a,_|⟨b,_|⟨c,_|⟨d,st⟩⟩⟩⟩ <;> try trivial
      all_goals
        simp only [execute,onChain]
        by_cases halts : static = true ∨ initLimit < c
        · simp only [halts,ite_true] <;> first | trivial | rfl
        · simp only [halts,ite_false] <;> first | trivial | rfl
    all_goals first
      | trivial
      | rfl
      | (rcases stack with _|⟨a,_|⟨b,_|⟨c,st⟩⟩⟩ <;> first | trivial | rfl)

/-- An answer of the driver stays when the chain knows more. -/
theorem closed_mono (B : Chain) : ∀ (fuel : Nat) (cd : TxCall) (code : List Nat) (m : State)
    (a : Bool × List Nat), Extends cd.chain B → closed cd code fuel m = some a →
    closed (onChain cd B) code fuel m = some a
  | 0, _, _, _, _, _, h => by cases h
  | n+1, cd, code, m, a, ext, h => by
    rw [closed] at h ⊢
    have moves := step_moves cd B ext code m
    split
    · rename_i r; rw [ite_eq_left r] at h; cases h
    rename_i r
    rw [ite_eq_right r] at h
    revert moves h
    cases step cd code m with
    | next m' => intro h moves; rw [show step _ code m = _ from moves]; exact closed_mono B n cd code m' a ext h
    | stuck => intro h; cases h
    | exit b =>
      cases b with
      | done r => intro h moves; rw [show step _ code m = _ from moves]; exact h
      | ask => intro h; cases h
    | invoke cd' code' k =>
      intro h ⟨same,moves⟩
      rw [moves]
      dsimp only at h ⊢
      cases e : closed cd' code' n (start blank) with
      | none => rw [e] at h; cases h
      | some b =>
        rw [e] at h
        rw [closed_mono B n cd' code' _ b (same ▸ ext) e]
        exact closed_mono B n cd code (k b) a ext h

/-- The question of a code, which a chain that knows more may not ask. -/
def Boundary.AsksCode : Boundary → Prop
  | .ask (.code _) _ _ => True
  | _ => False

theorem segment_mono (B : Chain) : ∀ (fuel : Nat) (cd : TxCall) (code : List Nat) (m : State)
    (b : Boundary), Extends cd.chain B → ¬ b.AsksCode → segment cd code fuel m = some b →
    segment (onChain cd B) code fuel m = some b
  | 0, _, _, _, _, _, _, h => by cases h
  | n+1, cd, code, m, b, ext, no, h => by
    rw [segment] at h ⊢
    have moves := step_moves cd B ext code m
    revert moves h
    cases step cd code m with
    | next m' => intro h moves; rw [show step _ code m = _ from moves]; exact segment_mono B n cd code m' b ext no h
    | stuck => intro h; cases h
    | exit b' =>
      intro h moves
      cases h
      cases b with
      | done r => rw [show step _ code m = _ from moves]
      | ask q s k => cases q <;> first | exact absurd trivial no | rw [show step _ code m = _ from moves]
    | invoke cd' code' k =>
      intro h ⟨same,moves⟩
      rw [moves]
      dsimp only at h ⊢
      cases e : closed cd' code' n (start blank) with
      | none => rw [e] at h; cases h
      | some a =>
        rw [e] at h
        rw [closed_mono B n cd' code' _ a (same ▸ ext) e]
        exact segment_mono B n cd code (k a) b ext no h

/-- The tree asks for no code. A tree without questions is one. -/
def AsksNoCode : Run → Prop
  | .ask q _ f => (∀ a, q ≠ .code a) ∧ ∀ a, AsksNoCode (f a)
  | _ => True

theorem From.mono {cd : TxCall} {code : List Nat} {B : Chain} (ext : Extends cd.chain B) : ∀ (r : Run)
    (m : State), AsksNoCode r → From cd code m r → From (onChain cd B) code m r := by
  intro r
  induction r with
  | ask q s f ih =>
    intro m ⟨no,rest⟩ ⟨fuel,k,h,go⟩
    refine ⟨fuel,k,segment_mono B fuel cd code m _ ext ?_ h,fun a => ih a (k a) (rest a) (go a)⟩
    cases q <;> first | exact id | exact absurd rfl (no _)
  | pure | raw | reverts | halts | destroys => exact fun m _ ⟨fuel,h⟩ => ⟨fuel,segment_mono B fuel cd code m _ ext id h⟩

/-- A run on a chain is a run on each chain that knows more. The tree may
    ask, but for no code: there the larger chain has the answer. -/
theorem Runs.mono {cd : TxCall} {own : Own} {code : List Nat} {r : Run} {B : Chain}
    (h : Runs cd own code r) (ext : Extends cd.chain B) (no : AsksNoCode r) :
    Runs (onChain cd B) own code r := From.mono ext r _ no h

/-! ### Runs of the stock machine -/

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

/-- An EXTCODECOPY in this step names an account with code. -/
def BackedStep (cd : Call) (code : List Nat) (m : Tarn.Machine) : Prop :=
  ∀ n, Tarn.decode (Tarn.drop m.pc code) = some (.extcodecopy,n) → ∀ a, m.stack.head? = some a →
    (cd.chain.codeAt (a % 2^160)).isEmpty = false

/-- One step of a frame whose next instruction is a stock one. -/
theorem step_lift (cd : TxCall) (code : List Nat) (m : Tarn.Machine) (own : Own) (ret : List Nat)
    (runs : Tarn.step cd.toCall code m ≠ .fail) (backed : BackedStep cd.toCall code m) :
    Agrees own (fun _ => True) (Tarn.step cd.toCall code m) (step cd code (frame m own ret)) ∧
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
    have b := base_step cd code (frame m own ret) (m.pc+n) i shut
    rw [step,show (frame m own ret).pc = m.pc from rfl,f]
    revert b
    show Agrees own _ (execI cd.toCall code i (m.pc+n) m) _ → Agrees own _ (execI cd.toCall code i (m.pc+n) m) _
    cases execI cd.toCall code i (m.pc+n) m with
    | next m' => exact fun ⟨r,_,h⟩ => ⟨r,trivial,h⟩
    | done | invoke | fail => exact id

/-! ### A run -/

/-- Along a run, in the code and in each callee, EXTCODECOPY names only
    accounts whose code the chain knows. -/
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
    closed cd code fuel (frame m own ret) = some (said out)
  | 0, _, _, _, _, _, _, h, _ => by cases h
  | n+1, cd, code, m, own, ret, out, h, served => by
    rw [exec] at h
    obtain ⟨here,rest⟩ := served
    have runs : Tarn.step cd.toCall code m ≠ .fail := fun f => by rw [f] at h; cases h
    obtain ⟨b,reads⟩ := step_lift cd code m own ret runs here
    rw [closed,show (frame m own ret).pc = m.pc from rfl,reads]
    cases s : Tarn.step cd.toCall code m with
    | next m' =>
      simp only [s] at h rest b
      obtain ⟨r,_,b⟩ := b
      rw [b]
      exact exec_closed n cd code m' own r out h rest
    | done o =>
      simp only [s] at h b
      cases h
      rw [show step cd code (frame m own ret) = _ from b]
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
        rw [show start blank = frame ⟨0,[],fun _ => 0⟩ blank [] from rfl,inner]
        dsimp only
        rw [back o]
        exact exec_closed n cd code (k o) own _ out h (rest.2 o e)
    | fail => exact absurd s runs

/-- A stock run is a run of the unified machine, with the account as it was.
    With this, stateless theorems can be stated by `Runs` (13d). -/
theorem lift_exec : ∀ (fuel : Nat) (cd : TxCall) (code : List Nat) (m : Tarn.Machine) (own : Own)
    (ret : List Nat) (out : Outcome), exec cd.toCall code fuel m = some out → Served cd.toCall code fuel m →
    segment cd code fuel (frame m own ret) = some (.done (ended own out))
  | 0, _, _, _, _, _, _, h, _ => by cases h
  | n+1, cd, code, m, own, ret, out, h, served => by
    rw [exec] at h
    obtain ⟨here,rest⟩ := served
    have runs : Tarn.step cd.toCall code m ≠ .fail := fun f => by rw [f] at h; cases h
    have b := (step_lift cd code m own ret runs here).1
    rw [segment]
    cases s : Tarn.step cd.toCall code m with
    | next m' =>
      simp only [s] at h rest b
      obtain ⟨r,_,b⟩ := b
      rw [b]
      exact lift_exec n cd code m' own r out h rest
    | done o =>
      simp only [s] at h b
      cases h
      rw [show step cd code (frame m own ret) = _ from b]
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
        rw [show start blank = frame ⟨0,[],fun _ => 0⟩ blank [] from rfl,inner]
        dsimp only
        rw [back o]
        exact lift_exec n cd code (k o) own _ out h (rest.2 o e)
    | fail => exact absurd s runs

theorem lift_runs {cd : TxCall} {code : List Nat} {out : Outcome} (h : Tarn.Runs cd.toCall code out)
    (own : Own) (served : ∀ n, Served cd.toCall code n ⟨0,[],fun _ => 0⟩) :
    Runs cd own code (ended own out) := by
  obtain ⟨fuel,h⟩ := h
  have run := lift_exec fuel cd code _ own [] out h (served fuel)
  cases out <;> exact ⟨fuel,run⟩

/-! ### A stock theorem on every chain with its satellites

A stock theorem assumes `cd.chain.codeAt addr = rom` for each account of its
bundle and nothing of the others. `lift_runs` wants `Served`, which such a
chain need not give: a satellite may copy the code of an account that the
chain does not know. So take the chain that knows the bundle and nothing
else. There one pass over each code gives `Served`, and `Runs.mono` carries
the run to the chain of the call. -/

/-- A bit for each opcode after which a stock run goes on to the next
    instruction: the stock opcodes but JUMP, RETURN and REVERT. One number,
    so that the kernel looks a bit up at once. -/
def passes : Nat := 0x40000000000000000000000ffffffffffffffffc88f000012f000017fff07fe

/-- Control does not reach the byte after it. The machine fails at an opcode
    without a rule, so a run that ends well meets none. Data read as code,
    after a table's byte 0x5b, soon has one. -/
def stops (op : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight passes op) 1) 0

/-- Each EXTCODECOPY in reach comes right after the PUSH of an account in
    `known`. `dead` says that only a jump reaches this byte, and `pushed`
    that such a PUSH was the last instruction. `cond` computes `dead` at each
    byte: left as a term it would grow with the code. -/
def copiesKnown (known : Nat → Bool) : (code : List Nat) → (skip : Nat := 0) → (dead pushed : Bool := false) → Bool
  | [], _, _, _ => true
  | _ :: rest, skip + 1, dead, pushed => copiesKnown known rest skip dead pushed
  | op :: rest, 0, dead, pushed =>
    cond (Nat.beq op 0x3c && !(dead || pushed)) false <|
    cond (stops op || (dead && !Nat.beq op 0x5b))
      (copiesKnown known rest (dataLen op) true (isPush op && known (beNat (rest.take (dataLen op)) 0)))
      (copiesKnown known rest (dataLen op) false (isPush op && known (beNat (rest.take (dataLen op)) 0)))

variable {known : Nat → Bool}

theorem copies_cons (op : Nat) (rest : List Nat) (dead pushed : Bool) :
    copiesKnown known (op :: rest) 0 dead pushed = ((!Nat.beq op 0x3c || dead || pushed) &&
      copiesKnown known rest (dataLen op) (stops op || (dead && !Nat.beq op 0x5b))
        (isPush op && known (beNat (rest.take (dataLen op)) 0))) := by
  rw [copiesKnown]
  cases Nat.beq op 0x3c <;> cases dead <;> cases pushed <;> cases stops op <;> cases Nat.beq op 0x5b <;> rfl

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
    rw [copies_cons,Bool.and_eq_true] at ok ⊢
    refine ⟨rfl,?_⟩
    have := ok.2
    cases dead <;> exact this
  | op :: rest, d+1, 0, dead, pushed, ok, h => by
    rw [copies_cons,Bool.and_eq_true] at ok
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

theorem push_passes : ∀ op, isPush op = true → stops op = false := by
  have table : ∀ op : Fin 256, isPush op = true → stops op = false := by decide +kernel
  exact fun op p => table ⟨op,Nat.lt_of_le_of_lt (of_decide_eq_true p).2 (by decide)⟩ p

/-- What the pass takes an opcode for is what it is. -/
theorem decode_shape {op n : Nat} {rest : List Nat} {i : Tarn.Instr} (h : Tarn.decode (op :: rest) = some (i,n)) :
    n = dataLen op + 1 ∧ (isPush op = true → i = .push (beNat (rest.take (dataLen op)) 0)) ∧
    (stops op = true → i = .jump ∨ i = .ret ∨ i = .revert) ∧ (i = .extcodecopy → op = 0x3c) := by
  cases p : isPush op with
  | true =>
    have s := decode_stock h
    simp only [decode,p,ite_true] at s
    split at s
    · simp only [Option.some.injEq,Prod.mk.injEq] at s
      obtain ⟨e,rfl⟩ := s
      have e : i = .push (beNat (rest.take (dataLen op)) 0) := by cases i <;> cases e; rfl
      refine ⟨rfl,fun _ => e,fun last => ?_,fun c => by rw [e] at c; cases c⟩
      rw [push_passes op p] at last; cases last
    · cases s
  | false =>
    have table : ∀ op : Fin 256, isPush op = false → (opInstr op).all (fun i =>
        (!stops op || i == .jump || i == .ret || i == .revert) && (i != .extcodecopy || op.val == 0x3c)) = true := by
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
      rw [copies_cons,Bool.and_eq_true] at scan
      have go : stops op = false := by
        cases e : stops op with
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

/-- STOP has no stock rule, so code that starts with it takes no step. -/
theorem served_of_stop {code : List Nat} (first : code.headD 0 = 0) (cd : Call) :
    ∀ n, Served cd code n ⟨0,[],fun _ => 0⟩
  | 0 => trivial
  | n+1 => by
    have none_ : Tarn.decode (Tarn.drop 0 code) = none := by
      cases code with
      | nil => rfl
      | cons op rest => cases first; rfl
    refine ⟨fun _ d => (nomatch none_.symm.trans d),?_⟩
    unfold Tarn.step
    rw [none_]
    trivial

/-- The pass over a code, or its first byte, says that a call of it is `Served`. -/
theorem served_of_copies (ch : Chain)
    (sat : ∀ a, copiesKnown (knows ch) (ch.codeAt a) = true ∨ (ch.codeAt a).headD 0 = 0) :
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
        | false => rw [copies_cons,Bool.and_eq_true] at scan; cases scan.1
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
          refine ⟨?_,fun out _ => served_of_copies ch sat n cd code (k out) chain ok
            (here.on ok d (.inr ⟨back out,nofun,nofun,nofun,nofun⟩))⟩
          rw [chain]
          rcases sat a with scan | first
          · exact served_of_copies ch sat n input _ _ (same.trans chain) scan ⟨false,scan,nofun⟩
          · exact served_of_stop first input n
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

/-- The accounts that a bundle has the code of, by the word that names them. -/
def Pins.has (l : Pins) (v : Nat) : Bool := !(l.codeAt (v % 2^160)).isEmpty

theorem Pins.found (l : Pins) (a : Nat) : l.codeAt a = [] ∨ (a,l.codeAt a) ∈ l := by
  unfold Pins.codeAt
  cases f : l.find? fun p => p.1 == a with
  | none => exact .inl rfl
  | some p =>
    have e : p.1 = a := Nat.eq_of_beq_eq_true (List.find?_some (p := fun p : Nat × List Nat => p.1 == a) f)
    exact .inr (e ▸ List.mem_of_find?_eq_some f)

/-- A stock theorem holds in the unified machine under the equations that it
    has, and no more. `root` and `sats` are one pass over each code, a theorem
    each, since the kernel keeps what it computes in one. On the chain of the bundle alone the run is `Served`,
    and both machines keep it on the chain of the call. A stock run has one
    outcome, so what `F` reads of the chain does not matter. -/
theorem runs_of_bundle {code : List Nat} {F : Call → Outcome} (l : Pins)
    (root : copiesKnown l.has code = true) (sats : ∀ p ∈ l, copiesKnown l.has p.2 = true ∨ p.2.headD 0 = 0)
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
  have sat (a : Nat) : copiesKnown (knows (l.on cd.chain)) (l.codeAt a) = true ∨ (l.codeAt a).headD 0 = 0 := by
    rcases l.found a with none | mem
    · rw [none]; exact .inr rfl
    · exact sats _ mem
  have served (n : Nat) : Served (onChain cd (l.on cd.chain)).toCall code n ⟨0,[],fun _ => 0⟩ :=
    served_of_copies _ sat n _ code _ rfl root ⟨false,root,nofun⟩
  have small := stock (onChain cd (l.on cd.chain)).toCall held
  have once : F (onChain cd (l.on cd.chain)).toCall = F cd.toCall := by
    obtain ⟨fuel,h⟩ := small
    exact ends_once ⟨fuel,exec_mono cd.chain fuel _ code _ _ ext (served fuel) h⟩ (stock cd.toCall pins)
  have run := lift_runs small own served
  rw [once] at run
  exact run.mono ext (by cases F cd.toCall <;> trivial)

/-- `runs_of_bundle` for satellites, which run. -/
theorem runs_of_pins {code : List Nat} {F : Call → Outcome} (l : Pins)
    (root : copiesKnown l.has code = true) (sats : ∀ p ∈ l, copiesKnown l.has p.2 = true)
    (stock : ∀ cd : Call, (∀ p ∈ l, cd.chain.codeAt p.1 = p.2) → Tarn.Runs cd code (F cd))
    (cd : TxCall) (pins : ∀ p ∈ l, cd.chain.codeAt p.1 = p.2) (own : Own) :
    Runs cd own code (ended own (F cd.toCall)) :=
  runs_of_bundle l root (fun p mem => .inl (sats p mem)) stock cd pins own

/-- `runs_of_bundle` for one ROM. Its first byte is STOP, so its bytes need no
    pass: data there may look like an EXTCODECOPY. -/
theorem runs_of_rom {code rom : List Nat} {addr : Nat} {F : Call → Outcome} (first : rom.headD 0 = 0)
    (root : copiesKnown (Pins.has [(addr,rom)]) code = true)
    (stock : ∀ cd : Call, cd.chain.codeAt addr = rom → Tarn.Runs cd code (F cd))
    (cd : TxCall) (pin : cd.chain.codeAt addr = rom) (own : Own) :
    Runs cd own code (ended own (F cd.toCall)) :=
  runs_of_bundle [(addr,rom)] root (List.forall_mem_singleton.mpr (.inr first))
    (fun cd held => stock cd (held _ (.head _))) cd (List.forall_mem_singleton.mpr pin) own

/-- The same for a code that names no account. -/
theorem runs_of_stock {code : List Nat} {F : Call → Outcome} (root : copiesKnown (fun _ => false) code = true)
    (stock : ∀ cd : Call, Tarn.Runs cd code (F cd)) (cd : TxCall) (own : Own) :
    Runs cd own code (ended own (F cd.toCall)) :=
  runs_of_pins [] root nofun (fun cd _ => stock cd) cd nofun own

/-! ### A run has one outcome -/

theorem closed_more : ∀ (fuel k : Nat) (cd : TxCall) (code : List Nat) (m : State) (a : Bool × List Nat),
    closed cd code fuel m = some a → closed cd code (fuel+k) m = some a
  | 0, _, _, _, _, _, h => by cases h
  | n+1, k, cd, code, m, a, h => by
    rw [show n+1+k = n+k+1 by omega]
    rw [closed] at h ⊢
    split
    · rename_i r; rw [ite_eq_left r] at h; cases h
    rename_i r
    rw [ite_eq_right r] at h
    revert h
    cases step cd code m with
    | next m' => exact closed_more n k cd code m' a
    | stuck => exact nofun
    | exit b => cases b <;> exact id
    | invoke cd' code' r =>
      dsimp only
      cases e : closed cd' code' n (start blank) with
      | none => exact nofun
      | some b => rw [closed_more n k cd' code' _ b e]; exact closed_more n k cd code (r b) a

theorem segment_more : ∀ (fuel k : Nat) (cd : TxCall) (code : List Nat) (m : State) (b : Boundary),
    segment cd code fuel m = some b → segment cd code (fuel+k) m = some b
  | 0, _, _, _, _, _, h => by cases h
  | n+1, k, cd, code, m, b, h => by
    rw [show n+1+k = n+k+1 by omega]
    rw [segment] at h ⊢
    revert h
    cases step cd code m with
    | next m' => exact segment_more n k cd code m' b
    | stuck => exact nofun
    | exit b' => exact id
    | invoke cd' code' r =>
      dsimp only
      cases e : closed cd' code' n (start blank) with
      | none => exact nofun
      | some a => rw [closed_more n k cd' code' _ a e]; exact segment_more n k cd code (r a) b

/-- A code that does what a pure function says does nothing else. -/
theorem Runs.once {cd : TxCall} {own : Own} {code : List Nat} {out : Outcome} {r : Run}
    (h : Runs cd own code (ended own out)) (run : Runs cd own code r) : r = ended own out := by
  have h : ∃ fuel, segment cd code fuel (start own) = some (.done (ended own out)) := by cases out <;> exact h
  obtain ⟨a,h⟩ := h
  have same {b x} (g : segment cd code b (start own) = some x) : x = .done (ended own out) := by
    have h := segment_more a b cd code _ _ h
    have g := segment_more b a cd code _ _ g
    rw [Nat.add_comm] at g
    exact Option.some.inj (g.symm.trans h)
  cases r with
  | ask => obtain ⟨_,_,g,_⟩ := run; cases same g
  | pure | raw | reverts | halts | destroys => obtain ⟨_,g⟩ := run; exact Boundary.done.inj (same g)

end Tarn.EVM
