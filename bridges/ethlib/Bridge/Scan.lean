/- What a bytecode without a closed call needs no assumption for: `Matches`
   and `Discipline` hold of every run of it. One pass over the code decides
   it. It skips the data of a PUSH, as the search for JUMPDEST does, and
   takes a STATICCALL (0xfa) only right after a PUSH of a gas other than
   `W - 1`, which makes the call a question. An EXTCODECOPY (0x3c) is one
   too where the chain function has no code. The scan says nothing about the
   code that the frame calls or creates. -/
import Bridge.Reentry
import Bridge.Factory

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx
open Tarn hiding Address U256 Bytes32

/-- The instruction pushes a gas that no closed call has. -/
def opens (l : List Nat) : Bool :=
  match decode l with
  | some (.push v, _) => !(v == W - 1)
  | _ => false

/-- The scan. `n` bytes of PUSH data are still to skip, and `gas` says that
    the instruction before them `opens` a call. -/
def plainFrom (copies : Bool) : List Nat → (n : Nat) → (gas : Bool) → Bool
  | [], _, _ => true
  | _ :: t, n+1, gas => plainFrom copies t n gas
  | b :: t, 0, gas => (!(b == 0xfa) || gas) && (!(b == 0x3c) || copies) &&
      plainFrom copies t (width b) (opens (b :: t))

/-- No instruction is a closed STATICCALL, nor an EXTCODECOPY unless `copies`. -/
def plainCode (copies : Bool) (l : List Nat) : Bool := plainFrom copies l 0 false

example : plainCode true [0xfa] = false := by decide +kernel
example : plainCode false [0x60,1,0x3c] = false := by decide +kernel
example : plainCode true [0x60,1,0x3c] = true := by decide +kernel
example : plainCode false [0x61,0xfa,0x3c,0x00] = true := by decide +kernel
-- The gas of a closed call, one from the stack, and one that a jump skips.
example : plainCode true (0x7f :: bytesOf 32 (W-1) ++ [0xfa]) = false := by decide +kernel
example : plainCode true [0x60,1,0x80,0xfa] = false := by decide +kernel
example : plainCode true [0x60,1,0x5b,0xfa] = false := by decide +kernel
example : plainCode true (0x7f :: bytesOf 32 (W-2) ++ [0xfa]) = true := by decide +kernel

variable {copies : Bool}

private theorem skipped (l : List Nat) (n : Nat) (gas : Bool) :
    plainFrom copies l n gas = plainFrom copies (l.drop n) 0 gas := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => cases l <;> simp [plainFrom, ih]

private theorem jump_scan (l : List Nat) (p k d : Nat) (gas : Bool)
    (ok : plainFrom copies l k gas = true) (hit : elem d (jumpdests l p k) = true) :
    ∃ n, d = p+n ∧ plainFrom copies (l.drop n) 0 false = true := by
  induction l generalizing p k gas with
  | nil => cases k <;> cases hit
  | cons b t ih =>
    have next (w : Nat) (g : Bool) (h : plainFrom copies t w g = true)
        (hd : elem d (jumpdests t (p+1) w) = true) :
        ∃ n, d = p+n ∧ plainFrom copies ((b :: t).drop n) 0 false = true := by
      obtain ⟨n,eq,hs⟩ := ih _ _ _ h hd
      exact ⟨n+1, by omega, hs⟩
    cases k with
    | succ k => exact next k _ ok hit
    | zero =>
      have tail := (Bool.and_eq_true_iff.mp ok).2
      rw [jumpdests] at hit
      split at hit
      · rename_i dest
        rw [elem] at hit
        split at hit
        · refine ⟨0,by omega,?_⟩
          subst dest
          exact ok
        · exact next _ _ tail hit
      · exact next _ _ tail hit

/-- A frame that goes on at the same place. -/
private structure Stays (e f : Frame) : Prop where
  pc : f.pc = e.pc
  code : f.code = e.code
  flags : f.validJumpDestinations = e.validJumpDestinations

private theorem Stays.trans {e f g : Frame} (h : Stays e f) (k : Stays f g) : Stays e g :=
  ⟨k.pc.trans h.pc,k.code.trans h.code,k.flags.trans h.flags⟩

/-- Where a step goes on: after its instruction and `n` bytes of data, or at
    a JUMPDEST. -/
private structure Goes (e f : Frame) (n : Nat) : Prop where
  code : f.code = e.code
  flags : f.validJumpDestinations = e.validJumpDestinations
  pc : f.running = true → f.pc = e.pc + 1 + n ∨ isValidJumpDest e.validJumpDestinations f.pc = true

private theorem Stays.then {e f g : Frame} {n : Nat} (h : Stays e f) (k : Goes f g n) : Goes e g n :=
  ⟨k.code.trans h.code,k.flags.trans h.flags,h.pc ▸ h.flags ▸ k.pc⟩

private def data : Opcode → Nat
  | .push i => i.val
  | _ => 0

private theorem popped' {e f : Frame} {x : U256} (h : popWord e = .ok (x,f)) : Stays e f := by
  obtain ⟨_,-,h⟩ := bind_ok_iff.mp h; cases h; exact ⟨rfl,rfl,rfl⟩
private theorem charged' {e f : Frame} {n : Nat} (h : chargeGas e n = .ok f) : Stays e f := by
  obtain ⟨_,-,h⟩ := bind_ok_iff.mp h; cases h; exact ⟨rfl,rfl,rfl⟩
private theorem state_charged' {e f : Frame} {n : Nat} (h : chargeStateGas e n = .ok f) : Stays e f := by
  obtain ⟨_,-,h⟩ := bind_ok_iff.mp h; cases h; exact ⟨rfl,rfl,rfl⟩
private theorem grown' {e f : Frame} {n : Nat} {rs} (h : chargeGasAndMemory e n rs = .ok f) : Stays e f := by
  obtain ⟨_,h1,h⟩ := bind_ok_iff.mp h; cases h
  exact ⟨(charged' h1).pc,(charged' h1).code,(charged' h1).flags⟩
private theorem topped' {e f : Frame} {ts : List Hash32} {n : Nat}
    (h : popTopics e n = .ok (ts,f)) : Stays e f := by
  induction n generalizing e ts with
  | zero => cases h; exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨⟨_,_⟩,hx,h⟩ := bind_ok_iff.mp h
    obtain ⟨⟨_,_⟩,ht,h⟩ := bind_ok_iff.mp h
    cases h
    exact (popped' hx).trans (ih ht)

set_option maxHeartbeats 8000000 in
private theorem goes {op : Opcode} {run : Frame → Except EvmError Frame} {e f : Frame}
    (at_ : instruction .fusaka op = some run) (h : run e = .ok f) : Goes e f (data op) := by
  have firstSome {α : Type} (x : α) (y : Option α) : (some x <|> y) = some x := rfl
  have skipNone {α : Type} (y : Option α) : (none <|> y) = y := rfl
  cases w : writes op with
  | false =>
    cases op <;> cases w
    all_goals
      simp only [instruction,stackOnlyStep,controlFlowStep,memoryDataStep,returnOpStep,
        environmentStep,accountStep,storageStep,transientStorageStep,logOpStep,selfdestructOpStep,
        firstSome,skipNone] at at_
      repeat' split at at_
      all_goals cases at_
    all_goals try exact absurd ‹Fork.glamsterdam ≤ Fork.fusaka› (by decide)
    all_goals
      try simp only [binaryOp,unaryOp,ternaryOp,expStep,keccak256Step,popStep,pushN,
        EthLib.Execution.Evm.dupN,EthLib.Execution.Evm.swapN,jumpStep,jumpiStep,jumpdestStep,
        readFrame,readNumber,calldataloadStep,mloadStep,mstoreStep,mstore8Step,mcopyStep,copyToMemory,
        extcodecopyStep,returnStep,revertStep,haltWithOutput,chargeGasAndMemory,chargeGas,
        popWord,pushWord,returndatacopyStep,balanceStep,extcodesizeStep,extcodehashStep,sloadStep,
        tloadStep,blockhashStep,blobhashStep,stopStep,bind_assoc,pure_bind] at h
      repeat' first
        | (obtain ⟨_, -, h⟩ := bind_ok_iff.mp h; try dsimp only at h)
        | split at h
        | (cases h <;> first
            | exact ⟨rfl,rfl,fun _ => .inl rfl⟩
            | exact ⟨rfl,rfl,fun _ => .inl (Nat.add_assoc ..).symm⟩
            | exact ⟨rfl,rfl,fun _ => .inr (by assumption)⟩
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
      · have all := ((start.trans (read _)).trans ((show Stays _ _ from ⟨rfl,rfl,rfl⟩).trans (charged' gas))).trans
          (state_charged' cost)
        exact all.then ⟨rfl,rfl,fun _ => .inl rfl⟩
      · exact (start.trans (read (U256.toBeBytes x))).then ⟨rfl,rfl,nofun⟩
    case tstore =>
      cases at_
      obtain ⟨⟨_,_⟩,h1,h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_,_⟩,h2,h⟩ := bind_ok_iff.mp h
      obtain ⟨_,h3,h⟩ := bind_ok_iff.mp h
      have all := ((popped' h1).trans (popped' h2)).trans (charged' h3)
      split at h <;> cases h
      exact all.then ⟨rfl,rfl,fun _ => .inl rfl⟩
    case log =>
      cases at_
      obtain ⟨⟨_,_⟩,h1,h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_,_⟩,h2,h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_,_⟩,h3,h⟩ := bind_ok_iff.mp h
      obtain ⟨_,h4,h⟩ := bind_ok_iff.mp h
      have all := (((popped' h1).trans (popped' h2)).trans (topped' h3)).trans (grown' h4)
      split at h <;> cases h
      exact all.then ⟨rfl,rfl,fun _ => .inl rfl⟩
    case selfdestruct =>
      cases at_
      unfold selfdestructStep at h
      simp only [show ¬ Fork.fusaka ≥ .glamsterdam by decide,false_and,ite_false] at h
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

/-- The bytes of data after the instruction at the frame's place. -/
private def ahead (e : Frame) : Nat := width ((bytes e.code).getD e.pc 0)

@[irreducible] private def tame (b : UInt8) : Bool :=
  (EthLib.Execution.Evm.Op.ofByte .fusaka b).all fun op => data op == width b.toNat

private theorem all_tame : ∀ i : Fin 256, tame (UInt8.ofNat i.val) = true := by decide +kernel

private theorem data_eq {b : UInt8} {op : Opcode}
    (h : EthLib.Execution.Evm.Op.ofByte .fusaka b = some op) : data op = width b.toNat := by
  have all := all_tame ⟨b.toNat,b.toNat_lt⟩
  rw [UInt8.ofNat_toNat] at all
  unfold tame at all
  rw [h] at all
  simpa using all

private theorem ahead_eq {e : Frame} (h : e.pc < e.code.size) : ahead e = width e.code[e.pc].toNat := by
  unfold ahead
  congr 1
  have get := congrArg List.head? (front e.code h)
  rw [List.head?_drop] at get
  rw [List.getD_eq_getElem?_getD,get]
  rfl

private theorem core_goes {e f : Frame} {n : Nat} {st m}
    (h : core f = (e.pc+1,st,m,e.running,e.error,e.validJumpDestinations,e.code,e.message))
    (none : n = 0) : Goes e f n := by
  simp only [core,Prod.mk.injEq] at h
  subst none
  exact ⟨h.2.2.2.2.2.2.1,h.2.2.2.2.2.1,fun _ => .inl h.1⟩

private theorem no_child {f c : Frame} {msg : Msg} {k} {p : Prop} (h : (.next f : Result) = .child c msg k) : p := by
  cases h

set_option maxHeartbeats 1000000 in
/-- Where any step of any code goes on, the way back of a message included. -/
private theorem step_goes {e : Frame} {r : Result} (h : EthLib.Execution.Evm.step .fusaka e = .ok r) :
    (∀ f, r = .next f → f.running = true → Goes e f (ahead e)) ∧
    ∀ c msg k child f, r = .child c msg k → k child = .ok f → Goes e f (ahead e) := by
  simp only [EthLib.Execution.Evm.step,stepWith] at h
  split at h
  case isFalse =>
    have : ∃ f, r = .next f ∧ f.running = false := ⟨_,(Except.ok.inj h).symm,rfl⟩
    obtain ⟨f,rfl,stop⟩ := this
    exact ⟨fun _ eq live => (by cases eq; rw [stop] at live; cases live),fun _ _ _ _ _ eq => no_child eq⟩
  rename_i inside
  rw [ahead_eq inside]
  split at h
  · cases h
  rename_i op at_op
  have eq : data op = _ := data_eq at_op
  rw [← eq]
  split at h
  · rename_i run at_
    cases hr : run e with
    | error => rw [hr] at h; cases h
    | ok f =>
      rw [hr] at h; cases h
      exact ⟨fun _ eq _ => (by cases eq; exact goes at_ hr),fun _ _ _ _ _ eq => no_child eq⟩
  split at h
  · rename_i run at_
    rcases messageInstruction_eq_some at_ with ⟨kind,rfl⟩ | ⟨two,rfl⟩
    all_goals have none : data op = 0 := by cases op <;> first | rfl | cases at_
    · rcases call_cases h with ⟨f,rfl,held,stop,_⟩ | ⟨f,o,rfl,why,_⟩ | ⟨c,msg,k,o,rfl,l⟩
      · exact ⟨fun _ eq live => (by cases eq; rw [stop] at live; cases live),fun _ _ _ _ _ eq => no_child eq⟩
      · exact ⟨fun _ eq _ => (by cases eq; exact core_goes why.after none),fun _ _ _ _ _ eq => no_child eq⟩
      · refine ⟨fun _ eq => no_child eq.symm,fun _ _ _ _ f eq back => ?_⟩
        cases eq
        obtain ⟨_,rfl⟩ := l.back
        have hc := l.caller
        simp only [core,Prod.mk.injEq] at hc
        obtain ⟨pc,_,_,run,err,flags,code,msg⟩ := hc
        have hf := (resumed back).1
        rw [pc,run,err,flags,code,msg] at hf
        exact core_goes hf none
    · rcases make_cases h with ⟨f,rfl,stop,_⟩ | ⟨f,o,rfl,why,_⟩ | ⟨c,msg,k,o,rfl,l,_⟩
      · exact ⟨fun _ eq live => (by cases eq; rw [stop] at live; cases live),fun _ _ _ _ _ eq => no_child eq⟩
      · exact ⟨fun _ eq _ => (by cases eq; exact core_goes why.after none),fun _ _ _ _ _ eq => no_child eq⟩
      · refine ⟨fun _ eq => no_child eq.symm,fun _ _ _ _ f eq back => ?_⟩
        cases eq
        obtain ⟨_,rfl⟩ := l.back
        have hc := l.caller
        simp only [core,Prod.mk.injEq] at hc
        obtain ⟨pc,_,_,run,err,flags,code,msg⟩ := hc
        have hf := (remade back).1
        rw [pc,run,err,flags,code,msg] at hf
        exact core_goes hf none
  · cases h

/-- After a PUSH the frame goes on with the word on top. -/
private theorem push_top {e : Frame} {r : Result} {v n : Nat}
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = some (.push v,n))
    (h : EthLib.Execution.Evm.step .fusaka e = .ok r) :
    ∃ f, r = .next f ∧ f.stack.val.head?.map BitVec.toNat = some v := by
  obtain ⟨op,tr,eq⟩ := decode_eq e dec
  rw [eq] at h
  cases op <;> cases tr
  rename_i i
  have h : (.next <$> pushN i e : Except EvmError Result) = .ok r := h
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

/-- A running frame of plain code stands at one of its instructions. `gas`
    is what the scan knows of the top of the stack there. -/
private structure Along (copies : Bool) (e : Frame) : Prop where
  flags : e.validJumpDestinations = validJumpDestinations e.code
  full : plainCode copies (bytes e.code) = true
  here : ∃ gas, plainFrom copies ((bytes e.code).drop e.pc) 0 gas = true ∧
    (gas = true → e.stack.val.head?.map BitVec.toNat ≠ some (W-1))

private theorem Along.next {e f : Frame} {r : Result} (h : Along copies e)
    (hs : EthLib.Execution.Evm.step .fusaka e = .ok r) (from_ : r = .next f ∨ ∀ g, r ≠ .next g)
    (g : Goes e f (ahead e)) (live : f.running = true) : Along copies f := by
  refine ⟨by rw [g.flags,g.code,h.flags],by rw [g.code]; exact h.full,?_⟩
  rw [g.code]
  rcases g.pc live with pc | dest
  · rw [pc]
    by_cases hp : e.pc < e.code.size
    · obtain ⟨_,ok,_⟩ := h.here
      rw [front _ hp,plainFrom] at ok
      have tail := (Bool.and_eq_true_iff.mp ok).2
      rw [skipped,List.drop_drop,← ahead_eq hp] at tail
      refine ⟨_,tail,fun top => ?_⟩
      rw [← front _ hp,← drop_eq,opens] at top
      split at top
      · rename_i v n dec
        obtain ⟨f',eq,head⟩ := push_top dec hs
        rcases from_ with eq' | none
        · cases eq.symm.trans eq'
          rw [head]
          intro same
          cases same
          simp at top
        · exact absurd eq (none _)
      · cases top
    · exact ⟨false,by rw [List.drop_eq_nil_of_le (by rw [length_bytes]; omega)]; rfl,nofun⟩
  · rw [h.flags,← dest_eq] at dest
    obtain ⟨k,hk,safe⟩ := jump_scan _ 0 0 _ _ h.full dest
    exact ⟨false,by rwa [hk,Nat.zero_add],nofun⟩

private theorem calls_at : ∀ i : Fin 256, (opInstr i.val = some .staticcall → i.val = 0xfa) ∧
    (opInstr i.val = some .extcodecopy → i.val = 0x3c) := by decide +kernel

private theorem byte_of {b n : Nat} {t : List Nat} {i : Instr} (lt : b < 256)
    (dec : decode (b :: t) = some (i,n)) : (i = .staticcall → b = 0xfa) ∧ (i = .extcodecopy → b = 0x3c) := by
  have table := calls_at ⟨b,lt⟩
  dsimp only at table
  rw [decode] at dec
  split at dec
  · split at dec
    · split at dec <;> cases dec
      exact ⟨nofun,nofun⟩
    · cases dec
  · split at dec <;> cases dec
    rename_i ho
    exact ⟨fun eq => table.1 (eq ▸ ho),fun eq => table.2 (eq ▸ ho)⟩

private theorem Along.no_call {e : Frame} (h : Along copies e) : ¬ Sealed e := by
  intro ⟨dec,top⟩
  obtain ⟨gas,ok,other⟩ := h.here
  unfold AtCall at dec
  rw [drop_eq] at dec
  by_cases hp : e.pc < e.code.size
  · rw [front _ hp] at ok dec
    have call := (byte_of e.code[e.pc].toNat_lt dec).1 rfl
    rw [plainFrom,call] at ok
    cases gas with
    | false => simp at ok
    | true => exact other rfl top
  · rw [List.drop_eq_nil_of_le (by rw [length_bytes]; omega)] at dec
    cases dec

private theorem Along.no_copy {e : Frame} (h : Along copies e) {n : Nat}
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = some (.extcodecopy,n)) : copies = true := by
  obtain ⟨gas,ok,_⟩ := h.here
  rw [drop_eq] at dec
  by_cases hp : e.pc < e.code.size
  · rw [front _ hp] at ok dec
    have copy := (byte_of e.code[e.pc].toNat_lt dec).2 rfl
    rw [plainFrom,copy] at ok
    cases copies <;> simp_all
  · rw [List.drop_eq_nil_of_le (by rw [length_bytes]; omega)] at dec
    cases dec

variable {msg : Msg} {t : TransactionState} {u : Substate} {g : Nat} {z : Frame}

private theorem along {e y : Frame} (ok : plainCode copies (bytes msg.code) = true)
    (vis : Visit (start msg t u g) z e y) (live : e.running = true) : Along copies e := by
  induction vis with
  | start => exact ⟨rfl,ok,false,ok,nofun⟩
  | next _ running hs _ ih => exact (ih running).next hs (.inl rfl) ((step_goes hs).1 _ rfl live) live
  | resume _ running hs _ back _ ih =>
    exact (ih running).next hs (.inr fun _ eq => no_child eq.symm) ((step_goes hs).2 _ _ _ _ _ rfl back) live
  | enter _ running closed _ _ _ _ _ _ ih => exact absurd closed (ih running).no_call

/-- Plain code makes no closed call, so none can fail unnoticed. -/
theorem plain_discipline (ok : plainCode copies (bytes msg.code) = true) : Discipline (start msg t u g) z :=
  fun _ _ _ vis live closed => absurd closed (along ok vis live).no_call

/-- Plain code asks nothing of the chain function, except that it has no code
    for an account that is copied. -/
theorem plain_matches {ch : Chain} {mode : Bool} (ok : plainCode copies (bytes msg.code) = true)
    (blank : copies = true → ∀ a, ch.codeAt a = []) : Matches ch (start msg t u g) z mode := fun e vis live _ =>
  ⟨fun _ _ _ dec => by
      have none := blank ((along ok vis live).no_copy dec)
      cases top : e.stack.val.head? with
      | some x => exact .inl ⟨x,top,none _⟩
      | none => exact .inr fun _ _ some => absurd (top.symm.trans some) nofun,
    fun closed => absurd closed (along ok vis live).no_call⟩

/-! The environment of any message, and the premises of the other files
    filled in for plain code. -/

/-- The Tx environment of a message. -/
def callOf (msg : Msg) : TxCall :=
  ⟨inputOf msg,msg.caller.toU256.toNat,msg.isStatic,msg.currentTarget.toU256.toNat,context msg⟩

private theorem narrow (a : Address) : a.toU256.toNat % 2^160 = a.toU256.toNat := by
  have low := Kernel.beNat_lt (a.toList.map UInt8.toNat) 0 0 (by
    intro b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
    exact x.toNat_lt) (by decide)
  have len : (a.toList.map UInt8.toNat).length = 20 := by simp
  rw [len,← ofBE_eq] at low
  have low : ByteOrder.ofBE a.toList < 2^160 := low
  unfold Address.toU256
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans low (by decide))]
  exact Nat.mod_eq_of_lt low

theorem env (msg : Msg) (t : TransactionState) (u : Substate) (g : Nat) :
    Env (callOf msg) (start msg t u g) :=
  ⟨input_ok msg t u g,narrow _,(Nat.mod_mod ..).trans (narrow _),rfl,rfl⟩

/-- A message runs `code` itself, and no precompile. -/
def Carries (code : List Nat) (msg : Msg) : Prop :=
  precompileAddress .fusaka msg = none ∧ code = bytes msg.code

theorem plain_faithful {code : List Nat} {c : Frame} (ok : plainCode copies code = true) (h : Carries code msg) :
    Faithful code c msg :=
  ⟨h.1,h.2,fun _ enters => by
    have ok := h.2 ▸ ok
    cases enters <;> exact ⟨callOf msg,env ..,fun _ _ => ⟨plain_matches ok fun _ _ => rfl,plain_discipline ok⟩⟩⟩

/-- No instruction is STATICCALL or EXTCODECOPY at all. -/
def bareCode : List Nat → Nat → Bool
  | [], _ => true
  | _ :: t, n+1 => bareCode t n
  | b :: t, 0 => !(b == 0xfa) && !(b == 0x3c) && bareCode t (width b)

theorem bare_plain {l : List Nat} (ok : bareCode l 0 = true) : plainCode false l = true := by
  suffices ∀ n gas, bareCode l n = true → plainFrom false l n gas = true from this 0 false ok
  clear ok
  induction l with
  | nil => intro n _ _; cases n <;> rfl
  | cons b t ih =>
    intro n gas ok
    cases n with
    | succ n => exact ih n gas ok
    | zero =>
      rw [bareCode,Bool.and_eq_true_iff,Bool.and_eq_true_iff] at ok
      rw [plainFrom,ok.1.1,ok.1.2,ih _ _ ok.2]
      rfl

/-- Two codes one after the other, where the first ends with an instruction. -/
theorem bare_append {a b : List Nat} (ok : bareCode a 0 = true) (whole : bareCode (a ++ [0xfa]) 0 = false)
    (rest : bareCode b 0 = true) : bareCode (a ++ b) 0 = true := by
  suffices ∀ k, bareCode a k = true → bareCode (a ++ [0xfa]) k = false → bareCode (a ++ b) k = true from
    this 0 ok whole
  clear ok whole
  induction a with
  | nil => intro k _ whole; cases k with
    | zero => exact rest
    | succ => cases whole
  | cons x a ih =>
    intro k ok whole
    cases k with
    | succ k => exact ih k ok whole
    | zero =>
      simp only [List.cons_append,bareCode] at ok whole ⊢
      rw [Bool.and_eq_true_iff] at ok ⊢
      rw [ok.1,Bool.true_and] at whole
      exact ⟨ok.1,ih _ ok.2 whole⟩

theorem plain_builds {c : Frame} (ok : plainCode copies (bytes msg.code) = true) : Builds c msg :=
  fun _ _ => ⟨callOf msg,env ..,fun _ _ => ⟨plain_matches ok fun _ _ => rfl,plain_discipline ok⟩⟩

/-- `Execution` without what it asks of the chain function. -/
structure Started (cd : TxCall) (s : Own) (code : List Nat) (msg : Msg)
    (t : TransactionState) (u : Substate) (g : Nat) (z : Frame) : Prop where
  bytesEq : code = bytes msg.code
  env : Env cd (start msg t u g)
  world : World msg.currentTarget s t u
  eth : Executes msg t u g z
  alive : Occupied msg.currentTarget t

theorem Started.execution {code : List Nat} {cd : TxCall} {s : Own} {mode : Bool} (ok : plainCode copies code = true)
    (blank : copies = true → ∀ a, cd.chain.codeAt a = [])
    (h : Started cd s code msg t u g z) : Execution cd s code msg t u g z mode :=
  ⟨h.bytesEq,h.env,h.world,h.eth,plain_matches (h.bytesEq ▸ ok) blank,h.alive⟩

theorem Started.guarded {code : List Nat} {cd : TxCall} {s : Own} (ok : plainCode copies code = true)
    (h : Started cd s code msg t u g z) : Discipline (start msg t u g) z :=
  plain_discipline (h.bytesEq ▸ ok)

/-- For plain code `Outer` asks only that the messages back to the contract
    run its code. -/
theorem Started.outer {code : List Nat} {cd : TxCall} {s : Own} (ok : plainCode copies code = true)
    (blank : copies = true → ∀ a, cd.chain.codeAt a = [])
    (h : Started cd s code msg t u g z)
    (back : ∀ {c m c' m'}, Sent (start msg t u g) c m → Inner c m c' m' →
      Aimed msg.currentTarget c' m' → Carries code m') : Outer code cd s msg t u g z where
  toExecution := h.execution ok blank
  guarded := h.guarded ok
  faithful sent inner aim := plain_faithful ok (back sent inner aim)

end Osaka.Tx
