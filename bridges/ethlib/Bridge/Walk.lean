/- Where one step of any code goes on in EthLib, the way back of a message
   included: after its instruction and the data of a PUSH, or at the JUMPDEST
   that it jumps to. `Scan` and `Labels` read a bytecode along these steps.
   What a step does to the stack is in `Labels`. -/
import Bridge.Reentry
import Bridge.Factory

namespace Osaka.Tx.Walk
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

/-- The word that the instruction pushes. -/
def putWord (l : List Nat) : Option Nat :=
  match decode l with
  | some (.push v, _) => some v
  | _ => none

/-- STOP, JUMP, RETURN, REVERT, INVALID and SELFDESTRUCT do not fall through. -/
def stops (b : Nat) : Bool := b == 0 || b == 0x56 || b == 0xf3 || b == 0xfd || b == 0xfe || b == 0xff

/-- DUPN, SWAPN and EXCHANGE, once the fork has them. -/
def deep (fork : Fork) (b : Nat) : Bool := Nat.ble 0xe6 b && Nat.ble b 0xe8 && decide (.glamsterdam ≤ fork)

theorem dest_ge {d : Nat} {l : List Nat} {p k : Nat} (hit : elem d (jumpdests l p k) = true) : p ≤ d := by
  induction l generalizing p k with
  | nil => cases k <;> cases hit
  | cons b t ih =>
    cases k with
    | succ k => exact Nat.le_of_succ_le (ih hit)
    | zero =>
      rw [jumpdests] at hit
      split at hit
      · rw [elem] at hit
        split at hit
        · rename_i eq; exact Nat.le_of_eq eq
        · exact Nat.le_of_succ_le (ih hit)
      · exact Nat.le_of_succ_le (ih hit)

theorem dest_lt {d : Nat} {l : List Nat} (hit : isDest l d = true) : d < l.length := by
  suffices ∀ p k, elem d (jumpdests l p k) = true → d < p + l.length by simpa using this 0 0 hit
  clear hit
  induction l with
  | nil => intro p k hit; cases k <;> cases hit
  | cons b t ih =>
    intro p k hit
    rw [List.length_cons]
    cases k with
    | succ k => have := ih _ _ hit; omega
    | zero =>
      rw [jumpdests] at hit
      split at hit
      · rw [elem] at hit
        split at hit
        · omega
        · have := ih _ _ hit; omega
      · have := ih _ _ hit; omega

theorem split_append {n : Nat} {l h r t : List Nat} (hs : splitN n l = some (h,r)) :
    splitN n (l ++ t) = some (h,r ++ t) := by
  induction n generalizing l h with
  | zero => simp [splitN] at hs ⊢; exact ⟨hs.1,by rw [hs.2]⟩
  | succ n ih =>
    cases l with
    | nil => simp [splitN] at hs
    | cons x l =>
      rw [splitN] at hs
      split at hs
      · rename_i he
        cases hs
        rw [List.cons_append,splitN,ih he]
      · cases hs

theorem word_append {l t : List Nat} {v : Nat} (h : putWord l = some v) :
    ∃ n, decode (l ++ t) = some (.push v,n) := by
  unfold putWord at h
  split at h
  case h_2 => cases h
  rename_i w n dec
  cases h
  cases l with
  | nil => cases dec
  | cons b l =>
    rw [decode] at dec
    rw [List.cons_append,decode]
    split at dec
    · rename_i range
      rw [ite_eq_left range]
      split at dec
      · rename_i hs
        rw [split_append hs]
        exact ⟨n,dec⟩
      · cases dec
    · rename_i range
      rw [ite_eq_right range]
      exact ⟨n,dec⟩

/-- A frame that goes on at the same place. -/
structure Stays (e f : Evm fork Meter) : Prop where
  pc : f.pc = e.pc
  code : f.code = e.code
  flags : f.validJumpDestinations = e.validJumpDestinations

theorem Stays.trans {e f g : Evm fork Meter} (h : Stays e f) (k : Stays f g) : Stays e g :=
  ⟨k.pc.trans h.pc,k.code.trans h.code,k.flags.trans h.flags⟩

def data : Opcode → Nat
  | .push i => i.val
  | .dupn | .swapn | .exchange => 1
  | _ => 0

def ends : Opcode → Bool
  | .stop | .jump | .return | .revert | .selfdestruct => true
  | _ => false

def leaps : Opcode → Bool
  | .jump | .jumpi => true
  | _ => false

/-- Where a step goes on: after its instruction and the data, or at the
    JUMPDEST that the top of the stack names. -/
structure Goes (e f : Evm fork Meter) (n : Nat) (stop leap : Bool) : Prop where
  code : f.code = e.code
  flags : f.validJumpDestinations = e.validJumpDestinations
  pc : f.running = true → (stop = false ∧ f.pc = e.pc + 1 + n) ∨
    (leap = true ∧ isValidJumpDest e.validJumpDestinations f.pc = true ∧
      e.stack.val.head?.map BitVec.toNat = some f.pc)

theorem Stays.then {e f g : Evm fork Meter} {n : Nat} {stop : Bool} (h : Stays e f)
    (k : Goes f g n stop false) :
    Goes e g n stop false :=
  ⟨k.code.trans h.code,k.flags.trans h.flags,fun live =>
    .inl ((k.pc live).elim (fun ⟨a,b⟩ => ⟨a,h.pc ▸ b⟩) fun ⟨bad,_⟩ => by cases bad)⟩

theorem popped' {e f : Evm fork Meter} {x : U256} (h : popWord e = .ok (x,f)) : Stays e f := by
  obtain ⟨_,-,h⟩ := bind_ok_iff.mp h; cases h; exact ⟨rfl,rfl,rfl⟩
theorem charged' {e f : Evm fork Meter} {n : Nat} (h : chargeGas e n = .ok f) : Stays e f := by
  obtain ⟨_,-,h⟩ := bind_ok_iff.mp h; cases h; exact ⟨rfl,rfl,rfl⟩
theorem state_charged' {e f : Evm fork Meter} {n : Nat} (h : chargeStateGas e n = .ok f) : Stays e f := by
  obtain ⟨_,-,h⟩ := bind_ok_iff.mp h; cases h; exact ⟨rfl,rfl,rfl⟩
theorem refilled' {e : Evm fork Meter} {n : Nat} : Stays e (refillStateGas e n) := ⟨rfl,rfl,rfl⟩
theorem grown' {e f : Evm fork Meter} {n : Nat} {rs} (h : chargeGasAndMemory e n rs = .ok f) : Stays e f := by
  obtain ⟨_,h1,h⟩ := bind_ok_iff.mp h; cases h
  exact ⟨(charged' h1).pc,(charged' h1).code,(charged' h1).flags⟩
theorem topped' {e f : Evm fork Meter} {ts : List Hash32} {n : Nat}
    (h : popTopics e n = .ok (ts,f)) : Stays e f := by
  induction n generalizing e ts with
  | zero => cases h; exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨⟨_,_⟩,hx,h⟩ := bind_ok_iff.mp h
    obtain ⟨⟨_,_⟩,ht,h⟩ := bind_ok_iff.mp h
    cases h
    exact (popped' hx).trans (ih ht)
theorem top_of {e f : Evm fork Meter} {x : U256}
    (h : popWord e = .ok (x,f)) : e.stack.val.head? = some x := by
  rcases e with ⟨p,⟨st,hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  rcases st with _|⟨y,st⟩ <;> cases h
  rfl

theorem leapt {op : Opcode} {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {e f : Evm fork Meter} (jump : leaps op = true)
    (at_ : instruction fork op = some run) (h : run e = .ok f) : Goes e f 0 (ends op) true := by
  cases op <;> cases jump <;> cases at_
  · obtain ⟨⟨x,e1⟩,h1,h⟩ := bind_ok_iff.mp h
    obtain ⟨e2,h2,h⟩ := bind_ok_iff.mp h
    have all := (popped' h1).trans (charged' h2)
    split at h <;> cases h
    exact ⟨all.code,all.flags,fun _ => .inr ⟨rfl,all.flags ▸ ‹_›,by rw [top_of h1]; rfl⟩⟩
  · obtain ⟨⟨x,e1⟩,h1,h⟩ := bind_ok_iff.mp h
    obtain ⟨⟨y,e2⟩,h2,h⟩ := bind_ok_iff.mp h
    obtain ⟨e3,h3,h⟩ := bind_ok_iff.mp h
    have all := ((popped' h1).trans (popped' h2)).trans (charged' h3)
    split at h
    · cases h
      exact ⟨all.code,all.flags,fun _ => .inl ⟨rfl,congrArg (· + 1) all.pc⟩⟩
    split at h <;> cases h
    exact ⟨all.code,all.flags,fun _ => .inr ⟨rfl,all.flags ▸ ‹_›,by rw [top_of h1]; rfl⟩⟩

set_option maxHeartbeats 8000000 in
theorem goes {op : Opcode} {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {e f : Evm fork Meter}
    (at_ : instruction fork op = some run) (h : run e = .ok f) :
    Goes e f (data op) (ends op) (leaps op) := by
  cases jump : leaps op with
  | true =>
    have := leapt jump at_ h
    cases op <;> first | exact this | cases jump
  | false =>
    have firstSome {α : Type} (x : α) (y : Option α) : (some x <|> y) = some x := rfl
    have skipNone {α : Type} (y : Option α) : (none <|> y) = y := rfl
    cases w : writes op with
    | false =>
      cases op <;> cases w <;> try cases jump
      all_goals
        simp only [instruction,stackOnlyStep,controlFlowStep,memoryDataStep,returnOpStep,
          environmentStep,accountStep,storageStep,transientStorageStep,logOpStep,selfdestructOpStep,
          firstSome,skipNone] at at_
        repeat' split at at_
        all_goals cases at_
      all_goals
        try simp only [binaryOp,unaryOp,ternaryOp,expStep,keccak256Step,popStep,pushN,
          EthLib.Execution.Evm.dupN,EthLib.Execution.Evm.swapN,jumpdestStep,
          readFrame,readNumber,calldataloadStep,mloadStep,mstoreStep,mstore8Step,mcopyStep,copyToMemory,
          extcodecopyStep,returnStep,revertStep,haltWithOutput,chargeGasAndMemory,chargeGas,
          popWord,pushWord,returndatacopyStep,balanceStep,extcodesizeStep,extcodehashStep,sloadStep,
          tloadStep,blockhashStep,blobhashStep,stopStep,dupnStep,swapnStep,exchangeStep,accessAddress,
          accessStorageKey,show fork ≥ .berlin from Late.berlin,↓reduceIte,bind_assoc,pure_bind] at h
        repeat' first
          | (obtain ⟨_, -, h⟩ := bind_ok_iff.mp h; try dsimp only at h)
          | split at h
          | (cases h <;> first
              | exact ⟨rfl,rfl,fun _ => .inl ⟨rfl,rfl⟩⟩
              | exact ⟨rfl,rfl,fun _ => .inl ⟨rfl,(Nat.add_assoc ..).symm⟩⟩
              | exact ⟨rfl,rfl,nofun⟩)
    | true =>
      cases op <;> try contradiction
      case sstore =>
        cases at_
        obtain ⟨_,x,e1,y,e2,hx,hy,_,rest⟩ := sstoreStep_eq_ok h
        have start := (popped' hx).trans (popped' hy)
        have read (k) : Stays e2 (recordStorageRead (accessStorageKey e2 e2.message.currentTarget k).2
            e2.message.currentTarget k) := by
          unfold accessStorageKey; split <;> exact ⟨rfl,rfl,rfl⟩
        rcases rest with ⟨e4,e5,t',gas,cost,live,write,rfl⟩ | ⟨err,_,rfl⟩
        · have all := ((start.trans (read _)).trans (refilled'.trans (charged' gas))).trans
            (state_charged' cost)
          exact all.then ⟨rfl,rfl,fun _ => .inl ⟨rfl,rfl⟩⟩
        · exact (start.trans (read (U256.toBeBytes x))).then ⟨rfl,rfl,nofun⟩
      case tstore =>
        cases at_.symm.trans (show instruction fork .tstore =
          some (tstoreStep (fork := fork) (Meter := Meter)) by look_up)
        obtain ⟨⟨_,_⟩,h1,h⟩ := bind_ok_iff.mp h
        obtain ⟨⟨_,_⟩,h2,h⟩ := bind_ok_iff.mp h
        obtain ⟨_,h3,h⟩ := bind_ok_iff.mp h
        have all := ((popped' h1).trans (popped' h2)).trans (charged' h3)
        split at h <;> cases h
        exact all.then ⟨rfl,rfl,fun _ => .inl ⟨rfl,rfl⟩⟩
      case log =>
        cases at_
        obtain ⟨⟨_,_⟩,h1,h⟩ := bind_ok_iff.mp h
        obtain ⟨⟨_,_⟩,h2,h⟩ := bind_ok_iff.mp h
        obtain ⟨⟨_,_⟩,h3,h⟩ := bind_ok_iff.mp h
        obtain ⟨_,h4,h⟩ := bind_ok_iff.mp h
        have all := (((popped' h1).trans (popped' h2)).trans (topped' h3)).trans (grown' h4)
        split at h <;> cases h
        exact all.then ⟨rfl,rfl,fun _ => .inl ⟨rfl,rfl⟩⟩
      case selfdestruct =>
        cases at_
        unfold selfdestructStep at h
        by_cases early : fork ≥ .glamsterdam ∧ e.message.isStatic = true
        · simp only [early,and_self,↓reduceIte] at h; cases h
        simp only [early,↓reduceIte] at h
        obtain ⟨⟨w,e1⟩,h1,h⟩ := bind_ok_iff.mp h
        obtain ⟨_,-,h⟩ := bind_ok_iff.mp h
        have start : Stays e (recordAccountRead (accessAddress e1 (toAddressMasked w)).2 (toAddressMasked w)) :=
          (popped' h1).trans (by unfold accessAddress; split <;> exact ⟨rfl,rfl,rfl⟩)
        rcases keepReads_eq_ok h with h | ⟨_,rfl⟩
        · obtain ⟨_,h2,h⟩ := bind_ok_iff.mp h
          obtain ⟨_,h3,h⟩ := bind_ok_iff.mp h
          unfold finishSelfdestruct at h
          have all := (start.trans (charged' h2)).trans (state_charged' h3)
          split at h
          · cases h
          obtain ⟨s,hs,h⟩ := bind_ok_iff.mp h
          cases h
          exact all.then ⟨rfl,rfl,nofun⟩
        · exact start.then ⟨rfl,rfl,nofun⟩

@[irreducible] def tame (b : UInt8) : Bool :=
  (EthLib.Execution.Evm.Op.decode b).all fun op =>
    (op.since == .glamsterdam && Nat.ble 0xe6 b.toNat && Nat.ble b.toNat 0xe8) ||
    (data op == width b.toNat && (!stops b.toNat || ends op) &&
      leaps op == (b.toNat == 0x56 || b.toNat == 0x57))

theorem all_tame : ∀ i : Fin 256, tame (UInt8.ofNat i.val) = true := by decide +kernel

theorem byte_eq {b : UInt8} {op : Opcode} (h : EthLib.Execution.Evm.Op.ofByte fork b = some op)
    (plain : deep fork b.toNat = false) :
    data op = width b.toNat ∧ (stops b.toNat = true → ends op = true) ∧
      leaps op = (b.toNat == 0x56 || b.toNat == 0x57) := by
  obtain ⟨at_,since⟩ := Option.filter_eq_some_iff.mp h
  have all := all_tame ⟨b.toNat,b.toNat_lt⟩
  rw [UInt8.ofNat_toNat] at all
  unfold tame at all
  rw [at_] at all
  simp only [Option.all_some,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true'] at all
  rcases all with ⟨⟨new,low⟩,high⟩ | all
  · have since := of_decide_eq_true since
    rw [new] at since
    simp [deep,low,high,since] at plain
  · exact ⟨all.1.1,fun s => all.1.2.resolve_left (by rw [s]; exact nofun),by simpa using all.2⟩

/-- `Goes` for the byte at the frame's place. -/
def Walks (e f : Evm fork Meter) : Prop := ∃ h : e.pc < e.code.size,
  Goes e f (width e.code[e.pc].toNat) (stops e.code[e.pc].toNat)
    (e.code[e.pc].toNat == 0x56 || e.code[e.pc].toNat == 0x57)

theorem core_goes {e f : Evm fork Meter} {st m} {leap : Bool}
    (h : core f = (e.pc+1,st,m,e.running,e.error,e.validJumpDestinations,e.code,e.message)) :
    Goes e f 0 false leap := by
  simp only [core,Prod.mk.injEq] at h
  exact ⟨h.2.2.2.2.2.2.1,h.2.2.2.2.2.1,fun _ => .inl ⟨rfl,h.1⟩⟩

theorem no_child {f c : Evm fork Meter} {msg : Message fork} {k} {p : Prop}
    (h : (.next f : StepResult fork Meter) = .child c msg k) : p := by
  cases h

set_option maxHeartbeats 1000000 in
/-- Where any step of any code goes on, the way back of a message included. -/
theorem step_goes {e : Evm fork Meter} {r : StepResult fork Meter}
    (h : EthLib.Execution.Evm.step fork e = .ok r)
    (plain : ∀ h : e.pc < e.code.size, deep fork e.code[e.pc].toNat = false) :
    (∀ f, r = .next f → f.running = true → Walks e f) ∧
    ∀ c msg k child f, r = .child c msg k → k child = .ok f → Walks e f := by
  simp only [EthLib.Execution.Evm.step,stepWith] at h
  split at h
  case isFalse =>
    have : ∃ f, r = .next f ∧ f.running = false := ⟨_,(Except.ok.inj h).symm,rfl⟩
    obtain ⟨f,rfl,stop⟩ := this
    exact ⟨fun _ eq live => (by cases eq; rw [stop] at live; cases live),fun _ _ _ _ _ eq => no_child eq⟩
  rename_i inside
  split at h
  · cases h
  rename_i op at_op
  obtain ⟨size,stop,leap⟩ := byte_eq at_op (plain inside)
  have moves {f : Evm fork Meter} (g : Goes e f (data op) (ends op) (leaps op)) : Walks e f := by
    refine ⟨inside,g.code,g.flags,fun live => ?_⟩
    rw [← size,← leap]
    refine (g.pc live).imp_left fun ⟨falls,pc⟩ => ⟨?_,pc⟩
    cases hs : stops e.code[e.pc].toNat with
    | false => rfl
    | true => rw [stop hs] at falls; cases falls
  split at h
  · rename_i run at_
    cases hr : run e with
    | error => rw [hr] at h; cases h
    | ok f =>
      rw [hr] at h; cases h
      exact ⟨fun _ eq _ => (by cases eq; exact moves (goes at_ hr)),fun _ _ _ _ _ eq => no_child eq⟩
  split at h
  · rename_i run at_
    rcases messageInstruction_eq_some at_ with ⟨kind,rfl⟩ | ⟨two,rfl⟩
    all_goals
      have none : data op = 0 ∧ ends op = false := by cases op <;> first | exact ⟨rfl,rfl⟩ | cases at_
      rw [none.1,none.2] at moves
    · rcases call_cases h with ⟨f,rfl,held,stop,_⟩ | ⟨f,o,rfl,why,_⟩ | ⟨c,msg,k,o,rfl,l⟩
      · exact ⟨fun _ eq live => (by cases eq; rw [stop] at live; cases live),fun _ _ _ _ _ eq => no_child eq⟩
      · exact ⟨fun _ eq _ => (by cases eq; exact moves (core_goes why.after)),fun _ _ _ _ _ eq => no_child eq⟩
      · refine ⟨fun _ eq => no_child eq.symm,fun _ _ _ _ f eq back => ?_⟩
        cases eq
        obtain ⟨_,rfl⟩ := l.back
        have hc := l.caller
        simp only [core,Prod.mk.injEq] at hc
        obtain ⟨pc,_,_,run,err,flags,code,msg⟩ := hc
        have hf := (resumed back).1
        rw [pc,run,err,flags,code,msg] at hf
        exact moves (core_goes hf)
    · rcases make_cases h with ⟨f,rfl,stop,_⟩ | ⟨f,o,rfl,why,_⟩ | ⟨c,msg,k,o,rfl,l,_⟩
      · exact ⟨fun _ eq live => (by cases eq; rw [stop] at live; cases live),fun _ _ _ _ _ eq => no_child eq⟩
      · exact ⟨fun _ eq _ => (by cases eq; exact moves (core_goes why.after)),fun _ _ _ _ _ eq => no_child eq⟩
      · refine ⟨fun _ eq => no_child eq.symm,fun _ _ _ _ f eq back => ?_⟩
        cases eq
        obtain ⟨_,rfl⟩ := l.back
        have hc := l.caller
        simp only [core,Prod.mk.injEq] at hc
        obtain ⟨pc,_,_,run,err,flags,code,msg⟩ := hc
        have hf := (remade back).1
        rw [pc,run,err,flags,code,msg] at hf
        exact moves (core_goes hf)
  · cases h

/-- After a PUSH the frame goes on with the word on top. -/
theorem push_top {e : Evm fork Meter} {r : StepResult fork Meter} {v n : Nat}
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = some (.push v,n))
    (h : EthLib.Execution.Evm.step fork e = .ok r) :
    ∃ f, r = .next f ∧ f.stack.val.head?.map BitVec.toNat = some v := by
  obtain ⟨op,tr,eq⟩ := decode_eq e dec
  rw [eq] at h
  cases op <;> cases tr
  rename_i i
  have h : (.next <$> pushN i e : Except EvmError (StepResult fork Meter)) = .ok r := h
  cases hr : pushN i e with
  | error => rw [hr] at h; cases h
  | ok f =>
    rw [hr] at h
    refine ⟨f,(Except.ok.inj h).symm,?_⟩
    obtain ⟨_,paid,hr⟩ := bind_ok_iff.mp hr
    obtain ⟨g,hp,hr⟩ := bind_ok_iff.mp hr
    obtain ⟨q,hq,hp⟩ := bind_ok_iff.mp hp
    cases hp; cases hr
    unfold Stack.push at hq
    split at hq <;> cases hq
    rw [← (charged' paid).code,← (charged' paid).pc]
    rfl

end Osaka.Tx.Walk
