/- What any code can do to an account. The other files follow one contract.
   This one covers every opcode of the fork, since the callee of an open call may
   be anything. The balance of an account is not followed: anyone can raise
   it. Nothing is said about gas, termination or what a frame returns. -/
import Bridge.World

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

/-- A transaction state without its records of reads and creations. -/
def world (t : TransactionState) :=
  (t.parent,t.accountWrites,t.storageWrites,t.codeWrites,t.storageClears,t.transientStorage)

/-- A frame that goes on has set no output. -/
def Mute (e f : Evm fork Meter) : Prop := f.running = true → e.running = true ∧ f.output = e.output

theorem Mute.trans {e f g : Evm fork Meter} (h : Mute e f) (k : Mute f g) : Mute e g := fun r =>
  ⟨(h (k r).1).1,(k r).2.trans (h (k r).1).2⟩

/-- A step that changes no account, no code and no log. -/
structure Held (e f : Evm fork Meter) : Prop where
  state : world f.state = world e.state
  logs : f.substate.logs = e.substate.logs
  msg : f.message = e.message
  code : f.code = e.code
  mute : Mute e f

theorem Held.refl {e : Evm fork Meter} : Held e e := ⟨rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩
theorem Held.trans {e f g : Evm fork Meter} (h : Held e f) (k : Held f g) : Held e g :=
  ⟨k.state.trans h.state,k.logs.trans h.logs,k.msg.trans h.msg,k.code.trans h.code,h.mute.trans k.mute⟩

private theorem either {α : Type} {a b : Option α} {x : α} (h : (a <|> b) = some x) :
    a = some x ∨ b = some x := by
  cases a with
  | none => exact .inr h
  | some => exact .inl h

/-- The opcodes that write, apart from the ones that send a message. -/
def writes : Opcode → Bool
  | .sstore | .tstore | .log _ | .selfdestruct => true
  | _ => false

set_option maxHeartbeats 8000000 in
theorem held {op : Opcode} {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {e f : Evm fork Meter}
    (at_ : instruction fork op = some run) (pure_ : writes op = false)
    (h : run e = .ok f) : Held e f := by
  have firstSome {α : Type} (x : α) (y : Option α) : (some x <|> y) = some x := rfl
  have skipNone {α : Type} (y : Option α) : (none <|> y) = y := rfl
  cases op <;> cases pure_
  all_goals
    simp only [instruction,stackOnlyStep,controlFlowStep,memoryDataStep,returnOpStep,
      environmentStep,accountStep,storageStep,transientStorageStep,logOpStep,selfdestructOpStep,
      firstSome,skipNone] at at_
    repeat' split at at_
    all_goals cases at_
  all_goals
    try simp only [binaryOp,unaryOp,ternaryOp,expStep,keccak256Step,popStep,pushN,
      EthLib.Execution.Evm.dupN,EthLib.Execution.Evm.swapN,dupnStep,swapnStep,exchangeStep,
      accessAddress,accessStorageKey,Late.berlin,↓reduceIte,jumpStep,jumpiStep,jumpdestStep,
      readFrame,readNumber,calldataloadStep,mloadStep,mstoreStep,mstore8Step,mcopyStep,copyToMemory,
      extcodecopyStep,returnStep,revertStep,haltWithOutput,chargeGasAndMemory,chargeGas,
      popWord,pushWord,returndatacopyStep,balanceStep,extcodesizeStep,extcodehashStep,sloadStep,
      tloadStep,blockhashStep,blobhashStep,stopStep,bind_assoc,pure_bind] at h
    repeat' first
      | (obtain ⟨_, -, h⟩ := bind_ok_iff.mp h; try dsimp only at h)
      | split at h
      | (cases h <;> first | exact ⟨rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩ | exact ⟨rfl,rfl,rfl,rfl,nofun⟩)

/-- An account that a change of balance cannot delete. A contract has a
    nonce from its creation on. -/
def Occupied (b : Address) (t : TransactionState) : Prop :=
  (t.getAccount b).nonce ≠ 0 ∨ (t.getAccount b).codeHash ≠ EMPTY_CODE_HASH

/-- Both kinds of storage of `b` read the same. -/
structure Unmoved (b : Address) (t p : TransactionState) : Prop where
  slot : ∀ k, p.getStorage b k = t.getStorage b k
  temp : ∀ k, p.getTransientStorage b k = t.getTransientStorage b k

theorem Unmoved.refl {b : Address} {t : TransactionState} : Unmoved b t t := ⟨fun _ => rfl,fun _ => rfl⟩
theorem Unmoved.trans {b : Address} {t p q : TransactionState} (h : Unmoved b t p)
    (k : Unmoved b p q) : Unmoved b t q :=
  ⟨fun x => (k.slot x).trans (h.slot x),fun x => (k.temp x).trans (h.temp x)⟩

/-- What a frame of `a` can do to the state in one step. -/
structure Shift (a : Address) (t p : TransactionState) : Prop where
  parent : p.parent = t.parent
  occupied : ∀ {b}, Occupied b t → Occupied b p
  other : ∀ {b}, Occupied b t → b ≠ a → Unmoved b t p

theorem Shift.refl {a : Address} {t : TransactionState} : Shift a t t := ⟨rfl,id,fun _ _ => .refl⟩
theorem Shift.trans {a : Address} {t p q : TransactionState} (h : Shift a t p) (k : Shift a p q) :
    Shift a t q :=
  ⟨k.parent.trans h.parent,k.occupied ∘ h.occupied,
    fun o ne => (h.other o ne).trans (k.other (h.occupied o) ne)⟩

variable {a b : Address} {t p q : TransactionState}

theorem same_account (h : world p = world t) (b : Address) : p.getAccount b = t.getAccount b := by
  simp only [world,Prod.mk.injEq] at h
  simp only [TransactionState.getAccount,TransactionState.getAccountOptional,h.1,h.2.1]

theorem Unmoved.of_world (h : world p = world t) : Unmoved b t p := by
  simp only [world,Prod.mk.injEq] at h
  obtain ⟨hp,_,hs,_,hc,ht⟩ := h
  constructor <;> intro k
  · simp only [TransactionState.getStorage,hp,hs,hc]
  · simp only [TransactionState.getTransientStorage,ht]

theorem Occupied.of_world (h : world p = world t) (o : Occupied b t) : Occupied b p := by
  unfold Occupied; rw [same_account h]; exact o

theorem Shift.of_world (h : world p = world t) : Shift a t p :=
  ⟨congrArg Prod.fst h,.of_world h,fun _ _ => .of_world h⟩

private theorem set_same (x : Account) : ((t.recordAccountRead a).setAccount a (some x)).getAccount a = x := by
  simp [TransactionState.getAccount,TransactionState.getAccountOptional,TransactionState.setAccount]

private theorem set_other {x : Option Account} (ne : b ≠ a) :
    ((t.recordAccountRead a).setAccount a x).getAccount b = t.getAccount b := by
  simp only [TransactionState.getAccount,TransactionState.getAccountOptional,TransactionState.setAccount,
    TransactionState.recordAccountRead,Std.ExtTreeMap.getElem?_insert,Std.compare_eq_iff_eq,
    ite_eq_right (Ne.symm ne)]

private theorem reads {k : Bytes32} (parent : p.parent = t.parent)
    (word : p.storageWrites.slot b k = t.storageWrites.slot b k)
    (clear : b ∈ p.storageClears ↔ b ∈ t.storageClears) : p.getStorage b k = t.getStorage b k := by
  unfold TransactionState.getStorage
  rw [word,parent]
  simp only [clear]

theorem mapped {α : Type} {x : Except StateError α} {y : α}
    (h : x.mapError EvmError.state = .ok y) : x = .ok y := by
  cases x <;> cases h; rfl

/-- A change of another account keeps `b`, occupied or not. -/
theorem modified_other {f : Account → Except StateError Account} (ne : b ≠ a)
    (h : t.modifyState fork a f = .ok p) :
    p.parent = t.parent ∧ p.getAccount b = t.getAccount b ∧ Unmoved b t p := by
  obtain ⟨y,hy,h⟩ := bind_ok_iff.mp h
  dsimp only at h
  split at h <;> cases h
  · refine ⟨rfl,?_,fun k => ?_,fun _ => rfl⟩
    · simp only [TransactionState.destroyAccount,TransactionState.destroyStorage,
        TransactionState.getAccount,TransactionState.getAccountOptional,TransactionState.setAccount,
        TransactionState.recordAccountRead,Std.ExtTreeMap.getElem?_insert,Std.compare_eq_iff_eq,
        ite_eq_right (Ne.symm ne)]
    · refine reads rfl ?_ ?_
      · simp only [TransactionState.destroyAccount,TransactionState.destroyStorage,
          TransactionState.setAccount,TransactionState.recordAccountRead,StorageMap.slot,
          Std.ExtTreeMap.getElem?_erase,Std.compare_eq_iff_eq,Ne.symm ne,ite_false]
      · simp only [TransactionState.destroyAccount,TransactionState.destroyStorage,
          TransactionState.setAccount,TransactionState.recordAccountRead,Std.ExtTreeSet.mem_insert,
          Std.compare_eq_iff_eq,Ne.symm ne,false_or]
  · exact ⟨rfl,set_other ne,fun _ => rfl,fun _ => rfl⟩

theorem code_other {code : ByteArray} (ne : b ≠ a) (h : t.setCode fork a code = .ok p) :
    p.parent = t.parent ∧ p.getAccount b = t.getAccount b ∧ Unmoved b t p := by
  unfold TransactionState.setCode at h
  dsimp only at h
  split at h
  · exact modified_other ne h
  · have keep := modified_other (t := {t with codeWrites := t.codeWrites.insert _ code}) ne h
    exact ⟨keep.1,keep.2.1,keep.2.2.slot,keep.2.2.temp⟩

theorem prepared_other (ne : b ≠ a) (h : prepareCreation fork t a = .ok p) :
    p.parent = t.parent ∧ p.getAccount b = t.getAccount b ∧ Unmoved b t p := by
  unfold prepareCreation at h
  simp only [Late.spuriousDragon,ite_true] at h
  obtain ⟨hp,ha,hm⟩ := modified_other ne (mapped h)
  refine ⟨hp,ha,fun k => (hm.slot k).trans (reads rfl ?_ ?_),hm.temp⟩
  · simp only [TransactionState.markAccountCreated,TransactionState.destroyStorage,StorageMap.slot,
      Std.ExtTreeMap.getElem?_erase,Std.compare_eq_iff_eq,Ne.symm ne,ite_false]
  · simp only [TransactionState.markAccountCreated,TransactionState.destroyStorage,
      Std.ExtTreeSet.mem_insert,Std.compare_eq_iff_eq,Ne.symm ne,false_or]

/-- A change of one account keeps every storage of an occupied one. -/
theorem modified_shift {f : Account → Except StateError Account}
    (keeps : ∀ y, f (t.getAccount a) = .ok y → Occupied a t →
      (y.nonce ≠ 0 ∨ y.codeHash ≠ EMPTY_CODE_HASH))
    (h : t.modifyState fork a f = .ok p) :
    p.parent = t.parent ∧ ∀ {b}, Occupied b t → Occupied b p ∧ Unmoved b t p := by
  have parent : p.parent = t.parent := by
    obtain ⟨y,_,h⟩ := bind_ok_iff.mp h
    dsimp only at h
    split at h <;> cases h <;> rfl
  refine ⟨parent,fun {b} o => ?_⟩
  by_cases ne : b = a
  case neg =>
    obtain ⟨_,same,un⟩ := modified_other ne h
    exact ⟨by unfold Occupied; rw [same]; exact o,un⟩
  subst ne
  obtain ⟨y,hy,h⟩ := bind_ok_iff.mp h
  change f (t.getAccount b) = .ok y at hy
  have alive := keeps _ hy o
  dsimp only at h
  split at h <;> cases h
  · rename_i empty
    simp only [Late.paris,decide_true,Bool.true_and,
      TransactionState.accountExistsAndIsEmpty,TransactionState.getAccountOptional,
      TransactionState.setAccount,Std.ExtTreeMap.getElem?_insert_self,Bool.and_eq_true,
      decide_eq_true_eq] at empty
    rcases alive with bad | bad
    · exact absurd empty.1.1 bad
    · exact absurd empty.1.2 bad
  · refine ⟨?_,fun _ => rfl,fun _ => rfl⟩
    unfold Occupied; rw [set_same]; exact alive

private theorem debit_keeps {n : U256} {x y : Account} (h : Account.debit a n x = .ok y) :
    y.nonce = x.nonce ∧ y.codeHash = x.codeHash := by
  unfold Account.debit at h; split at h <;> cases h; exact ⟨rfl,rfl⟩
private theorem credit_keeps {n : U256} {x y : Account} (h : Account.credit a n x = .ok y) :
    y.nonce = x.nonce ∧ y.codeHash = x.codeHash := by
  unfold Account.credit at h; split at h <;> cases h; exact ⟨rfl,rfl⟩

theorem moved_shift {n : U256} (h : t.moveEther fork a b n = .ok p) :
    p.parent = t.parent ∧ ∀ {c}, Occupied c t → Occupied c p ∧ Unmoved c t p := by
  obtain ⟨m,h1,h2⟩ := bind_ok_iff.mp h
  have s1 := modified_shift (fun _ e o => by rw [(debit_keeps e).1,(debit_keeps e).2]; exact o) h1
  have s2 := modified_shift (fun _ e o => by rw [(credit_keeps e).1,(credit_keeps e).2]; exact o) h2
  refine ⟨s2.1.trans s1.1,fun o => ?_⟩
  have o1 := s1.2 o
  have o2 := s2.2 o1.1
  exact ⟨o2.1,o1.2.trans o2.2⟩

theorem nonce_shift (h : t.incrementNonce fork a = .ok p) :
    p.parent = t.parent ∧ ∀ {c}, Occupied c t → Occupied c p ∧ Unmoved c t p :=
  modified_shift (fun _ e _ => by cases e; exact .inl (by simp)) h

theorem balance_shift {n : U256} (h : t.setAccountBalance fork a n = .ok p) :
    p.parent = t.parent ∧ ∀ {c}, Occupied c t → Occupied c p ∧ Unmoved c t p :=
  modified_shift (fun _ e o => by cases e; exact o) h


/-- Who emits a log that a frame of `a` adds: the account, or the system address
    for a move of ether, which EIP-7708 logs from Glamsterdam on. -/
def Emitted (fork : Fork) (a : Address) (l : EthLib.Execution.Blocks.Log) : Prop :=
  l.address = a ∨ .glamsterdam ≤ fork ∧ l.address = SYSTEM_ADDRESS

/-- The logs of `b` are its own: no move of ether adds one. -/
class Apart (fork : Fork) (b : Address) : Prop where
  apart : .glamsterdam ≤ fork → b ≠ SYSTEM_ADDRESS

instance {b : Address} : Apart .fusaka b := ⟨fun late => absurd late (by decide)⟩

theorem Emitted.other {l : EthLib.Execution.Blocks.Log} (h : Emitted fork a l) [Apart fork b]
    (ne : b ≠ a) : l.address ≠ b := by
  rcases h with h | ⟨late,h⟩ <;> rw [h]
  · exact Ne.symm ne
  · exact (Apart.apart late).symm

theorem transfer_logs (logs : Array EthLib.Execution.Blocks.Log) (n : EthLib.Base.U256) :
    ∃ l, (pushTransferLog fork logs a b n).toList = logs.toList ++ l ∧
      ∀ x ∈ l, .glamsterdam ≤ fork ∧ x.address = SYSTEM_ADDRESS := by
  unfold pushTransferLog
  split
  · rename_i h
    exact ⟨_,Array.toList_push ..,by simpa [transferLog] using h.1⟩
  · exact ⟨[],by simp,by simp⟩

/-- One step of a frame, or one call and its way back. `added` holds what
    the frame itself logged. -/
structure Moves (e f : Evm fork Meter) (added : List EthLib.Execution.Blocks.Log) : Prop where
  state : Shift e.message.currentTarget e.state f.state
  logs : f.substate.logs.toList = e.substate.logs.toList ++ added
  msg : f.message = e.message
  own : ∀ l ∈ added, Emitted fork e.message.currentTarget l
  code : f.code = e.code
  mute : Mute e f

theorem Held.moves {e f : Evm fork Meter} (h : Held e f) : Moves e f [] :=
  ⟨.of_world h.state,by simp [h.logs],h.msg,by simp,h.code,h.mute⟩

theorem Held.then {e f g : Evm fork Meter} {l} (h : Held e f) (k : Moves f g l) : Moves e g l :=
  ⟨Shift.trans (.of_world h.state) (h.msg ▸ k.state),by rw [k.logs,h.logs],k.msg.trans h.msg,
    by rw [← h.msg]; exact k.own,k.code.trans h.code,h.mute.trans k.mute⟩

theorem Shift.of_all (h : p.parent = t.parent ∧ ∀ {c}, Occupied c t → Occupied c p ∧ Unmoved c t p) :
    Shift a t p := ⟨h.1,fun o => (h.2 o).1,fun o _ => (h.2 o).2⟩

theorem popped {e f : Evm fork Meter} {x : U256} (h : popWord e = .ok (x,f)) : Held e f := by
  obtain ⟨_,-,h⟩ := bind_ok_iff.mp h; cases h; exact ⟨rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩
theorem charged {e f : Evm fork Meter} {n : Nat} (h : chargeGas e n = .ok f) : Held e f := by
  obtain ⟨_,-,h⟩ := bind_ok_iff.mp h; cases h; exact ⟨rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩
theorem state_charged {e f : Evm fork Meter} {n : Nat} (h : chargeStateGas e n = .ok f) : Held e f := by
  obtain ⟨_,-,h⟩ := bind_ok_iff.mp h; cases h; exact ⟨rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩
theorem refilled {e : Evm fork Meter} {n : Nat} : Held e (refillStateGas e n) := ⟨rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩
theorem grown {e f : Evm fork Meter} {n : Nat} {rs} (h : chargeGasAndMemory e n rs = .ok f) : Held e f := by
  obtain ⟨_,h1,h⟩ := bind_ok_iff.mp h; cases h
  have := charged h1
  exact ⟨this.state,this.logs,this.msg,this.code,this.mute⟩
theorem accessed {e : Evm fork Meter} {x : Address} : Held e (accessAddress e x).2 := by
  unfold accessAddress; split <;> exact ⟨rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩
theorem touched {e : Evm fork Meter}
    {x : Address} : Held e (recordAccountRead e x) := ⟨rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩
theorem halted {e : Evm fork Meter} {err} : Held e (exceptionalHalt e err) := ⟨rfl,rfl,rfl,rfl,nofun⟩

private theorem topped {e f : Evm fork Meter} {ts : List Hash32} {n : Nat}
    (h : popTopics e n = .ok (ts,f)) : Held e f := by
  induction n generalizing e ts with
  | zero => cases h; exact ⟨rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩
  | succ n ih =>
    obtain ⟨⟨_,_⟩,hx,h⟩ := bind_ok_iff.mp h
    obtain ⟨⟨_,_⟩,ht,h⟩ := bind_ok_iff.mp h
    cases h
    exact (popped hx).trans (ih ht)

private theorem lookup (m : StorageMap) (a : Address) (q : Bytes32) :
    ((m.getD a ∅)[q]?) = m.slot a q := by
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, StorageMap.slot]
  cases m[a]? <;> simp

private theorem sstored {k : Bytes32} {v : U256} (h : t.setStorage a k v = .ok p) : Shift a t p := by
  unfold TransactionState.setStorage at h
  split at h <;> cases h
  refine ⟨rfl,id,fun {b} _ ne => ⟨fun q => ?_,fun _ => rfl⟩⟩
  refine reads rfl ?_ Iff.rfl
  simp only [StorageMap.slot,TransactionState.recordAccountRead,
    Std.ExtTreeMap.getElem?_insert,Std.compare_eq_iff_eq,Ne.symm ne,ite_false]

private theorem tstored {k : Bytes32} {v : U256} : Shift a t (t.setTransientStorage a k v) := by
  refine ⟨rfl,id,fun {b} _ ne => ⟨fun _ => rfl,fun q => ?_⟩⟩
  simp only [TransactionState.getTransientStorage,StorageMap.slot,TransactionState.setTransientStorage,
    Std.ExtTreeMap.getElem?_insert,Std.compare_eq_iff_eq,Ne.symm ne,ite_false]

theorem moves {op : Opcode} {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {e f : Evm fork Meter}
    (at_ : instruction fork op = some run) (h : run e = .ok f) :
    ∃ l, Moves e f l ∧ (e.message.isStatic = true → Held e f) := by
  cases w : writes op with
  | false => exact ⟨[],(held at_ w h).moves,fun _ => held at_ w h⟩
  | true =>
    cases op <;> try contradiction
    case sstore =>
      cases at_
      obtain ⟨_,x,e1,y,e2,hx,hy,_,rest⟩ := sstoreStep_eq_ok h
      have start := (popped hx).trans (popped hy)
      have read (k) : Held e2 (recordStorageRead (accessStorageKey e2 e2.message.currentTarget k).2
          e2.message.currentTarget k) := by
        unfold accessStorageKey; split <;> exact ⟨rfl,rfl,rfl,rfl,fun r => ⟨r,rfl⟩⟩
      rcases rest with ⟨e4,e5,t',gas,cost,live,write,rfl⟩ | ⟨err,_,rfl⟩
      · have all := ((start.trans (read _)).trans (refilled.trans (charged gas))).trans
          (state_charged cost)
        have s := sstored (mapped write)
        refine ⟨[],Held.then all ⟨?_,by simp [advance],rfl,by simp,rfl,fun r => ⟨r,rfl⟩⟩,fun s => ?_⟩
        case refine_2 => rw [← all.msg,live] at s; cases s
        have eq : e5.message = e2.message := all.msg.trans start.msg.symm
        rw [eq]; exact s
      · have all := (start.trans (read (U256.toBeBytes x))).trans (halted (err := err))
        exact ⟨[],all.moves,fun _ => all⟩
    case tstore =>
      cases at_.symm.trans (show instruction fork .tstore =
        some (tstoreStep (fork := fork) (Meter := Meter)) by look_up)
      obtain ⟨⟨_,_⟩,h1,h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_,_⟩,h2,h⟩ := bind_ok_iff.mp h
      obtain ⟨_,h3,h⟩ := bind_ok_iff.mp h
      have all := ((popped h1).trans (popped h2)).trans (charged h3)
      split at h <;> cases h
      exact ⟨[],Held.then all ⟨tstored,by simp [advance],rfl,by simp,rfl,fun r => ⟨r,rfl⟩⟩,
        fun s => by rw [← all.msg] at s; contradiction⟩
    case log =>
      cases at_
      obtain ⟨⟨_,_⟩,h1,h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_,_⟩,h2,h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_,_⟩,h3,h⟩ := bind_ok_iff.mp h
      obtain ⟨_,h4,h⟩ := bind_ok_iff.mp h
      have all := (((popped h1).trans (popped h2)).trans (topped h3)).trans (grown h4)
      split at h <;> cases h
      exact ⟨_,Held.then all ⟨.refl,Array.toList_push ..,rfl,by simp [Emitted],rfl,fun r => ⟨r,rfl⟩⟩,
        fun s => by rw [← all.msg] at s; contradiction⟩
    case selfdestruct =>
      cases at_
      unfold selfdestructStep at h
      split at h
      · cases h
      obtain ⟨⟨w,e1⟩,h1,h⟩ := bind_ok_iff.mp h
      obtain ⟨_,-,h⟩ := bind_ok_iff.mp h
      have start := ((popped h1).trans (accessed (x := toAddressMasked w))).trans (touched (x := toAddressMasked w))
      rcases keepReads_eq_ok h with h | ⟨_,rfl⟩
      · obtain ⟨_,h2,h⟩ := bind_ok_iff.mp h
        obtain ⟨_,h3,h⟩ := bind_ok_iff.mp h
        unfold finishSelfdestruct at h
        have all := (start.trans (charged h2)).trans (state_charged h3)
        split at h
        · cases h
        obtain ⟨s,hs,h⟩ := bind_ok_iff.mp h
        cases h
        have hs := mapped hs
        obtain ⟨l,logs,sys⟩ := transfer_logs (fork := fork) _ _
        refine ⟨l,Held.then all ⟨?_,logs,rfl,fun x hx => .inr (sys x hx),rfl,nofun⟩,
          fun s => by rw [← all.msg] at s; contradiction⟩
        · unfold selfdestructTransfer at hs
          simp only [Late.dencun,ite_true] at hs
          obtain ⟨m,hm,hs⟩ := bind_ok_iff.mp hs
          have one := moved_shift hm
          split at hs
          · have two := balance_shift hs
            exact (Shift.of_all one).trans (.of_all two)
          · cases hs; exact .of_all one
      · exact ⟨[],(start.trans halted).moves,fun _ => start.trans halted⟩

end Osaka.Tx
