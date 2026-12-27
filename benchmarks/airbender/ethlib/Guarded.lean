/- A code whose closed calls all go to one satellite, and that reverts where
   such a call answers zero.

   `Labels` of the bridge follows literals through a whole code and takes a
   closed call of address 1 alone. This pass reads bytes in a row instead: the
   compiler writes each call of a satellite as

     PUSH20 satellite  PUSH0  NOT  STATICCALL  PUSH2 on  JUMPI  PUSH0  PUSH0  REVERT

   so both facts stand beside the call, and no table is needed. A code that
   writes its calls in another way is refused, not misread. -/
import Bridge.Recover

namespace AirFrame
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State
open Tarn hiding Address U256 Bytes32
open Osaka Osaka.Tx Osaka.Tx.Walk

/-- `PUSH2 on, JUMPI, PUSH0, PUSH0, REVERT` behind the call. -/
def refuses : List Nat → Bool
  | a :: _ :: _ :: b :: c :: d :: e :: _ =>
    Nat.beq a 0x61 && Nat.beq b 0x57 && Nat.beq c 0x5f && Nat.beq d 0x5f && Nat.beq e 0xfd
  | _ => false

def pushes (sat : Nat) (l : List Nat) : Bool :=
  match decode l with
  | some (.push v,_) => Nat.beq v sat
  | _ => false

/-- How much of `PUSH20 satellite, PUSH0, NOT` has just run. -/
def stage (sat k b : Nat) (l : List Nat) : Nat :=
  cond (Nat.beq b 0x73 && pushes sat l) 1 <|
  cond (Nat.beq b 0x5f && Nat.beq k 1) 2 <|
  cond (Nat.beq b 0x19 && Nat.beq k 2) 3 0

/-- `n` bytes of PUSH data are still to skip, only a jump reaches a `dead`
    byte, and `k` is the `stage` before this one. -/
def guarded (sat : Nat) : List Nat → (n : Nat) → (dead : Bool) → (k : Nat) → Bool
  | [], _, _, _ => true
  | _ :: t, n+1, dead, k => guarded sat t n dead k
  | b :: t, 0, dead, k =>
    cond (dead && !Nat.beq b 0x5b) (guarded sat t (width b) true 0) <|
      !Nat.beq b 0x3c && !(Nat.ble 0xe6 b && Nat.ble b 0xe8) &&
      (!Nat.beq b 0xfa || (Nat.beq k 3 && refuses t)) &&
      guarded sat t (width b) (stops b) (stage sat k b (b :: t))

/-- The word on the stack that each `stage` stands for. -/
def Top (sat k : Nat) (st : List U256) : Prop :=
  (k = 1 → st[0]?.map BitVec.toNat = some sat) ∧
  (k = 2 → st[0]?.map BitVec.toNat = some 0 ∧ st[1]?.map BitVec.toNat = some sat) ∧
  (k = 3 → st[1]?.map BitVec.toNat = some sat)

variable {sat : Nat}

theorem Top.none {st : List U256} : Top sat 0 st := ⟨nofun,nofun,nofun⟩

theorem guarded_skip (l : List Nat) (n k : Nat) (dead : Bool) :
    guarded sat l n dead k = guarded sat (l.drop n) 0 dead k := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => cases l <;> simp [guarded,ih]

/-- What the pass has checked at an instruction in reach. -/
theorem guarded_here {b k : Nat} {t : List Nat} (ok : guarded sat (b :: t) 0 false k = true) :
    b ≠ 0x3c ∧ (Nat.ble 0xe6 b && Nat.ble b 0xe8) = false ∧ (b = 0xfa → k = 3 ∧ refuses t = true) ∧
      guarded sat (t.drop (width b)) 0 (stops b) (stage sat k b (b :: t)) = true := by
  rw [guarded,Bool.false_and,Bool.cond_false] at ok
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨copy,new⟩,call⟩,rest⟩ := ok
  refine ⟨fun eq => ?_,new,fun eq => ?_,by rw [← guarded_skip]; exact rest⟩
  · subst eq; cases copy
  · subst eq
    obtain ⟨three,after⟩ := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp call).resolve_left nofun)
    exact ⟨Nat.eq_of_beq_eq_true three,after⟩

/-- Every JUMPDEST is in reach, whatever stood before it. -/
theorem guarded_dest (l : List Nat) (p n d k : Nat) (dead : Bool) (ok : guarded sat l n dead k = true)
    (hit : elem d (jumpdests l p n) = true) :
    ∃ m, d = p+m ∧ guarded sat (l.drop m) 0 false 0 = true := by
  induction l generalizing p n dead k with
  | nil => cases n <;> cases hit
  | cons b t ih =>
    have next {q w : Nat} {dead' : Bool} (h : guarded sat t w dead' q = true)
        (hd : elem d (jumpdests t (p+1) w) = true) :
        ∃ m, d = p+m ∧ guarded sat ((b :: t).drop m) 0 false 0 = true := by
      obtain ⟨m,eq,hs⟩ := ih _ _ _ _ h hd
      exact ⟨m+1,by omega,hs⟩
    cases n with
    | succ n => exact next ok hit
    | zero =>
      have tail : ∃ dead' q, guarded sat t (width b) dead' q = true := by
        rw [guarded] at ok
        cases c : dead && !Nat.beq b 0x5b with
        | true => rw [c] at ok; exact ⟨_,_,ok⟩
        | false => rw [c] at ok; exact ⟨_,_,(Bool.and_eq_true_iff.mp ok).2⟩
      obtain ⟨_,_,tail⟩ := tail
      rw [jumpdests] at hit
      split at hit
      · rename_i dest
        rw [elem] at hit
        split at hit
        · refine ⟨0,by omega,?_⟩
          have dest : b = 0x5b := by simpa using dest
          subst dest
          rw [guarded] at ok
          rw [show (dead && !Nat.beq 0x5b 0x5b) = false by cases dead <;> rfl] at ok
          exact ok
        · exact next tail hit
      · exact next tail hit

/-! ### Along a run -/

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]
set_option linter.unusedSectionVars false
variable {code : List Nat} {e f c child root z : Evm fork Meter} {msg : Message fork} {k : Resume fork Meter}

/-- A frame of the code, at an instruction in reach. -/
structure Here (sat : Nat) (code : List Nat) (e : Evm fork Meter) : Prop where
  flags : e.validJumpDestinations = validJumpDestinations e.code
  same : bytes e.code = code
  here : ∃ k, guarded sat (code.drop e.pc) 0 false k = true ∧ Top sat k e.stack.val

/-- `f` is where the frame goes on after the step `r`. -/
def From (r : StepResult fork Meter) (f : Evm fork Meter) : Prop :=
  r = .next f ∨ ∃ c msg k child, r = .child c msg k ∧ k child = .ok f

theorem op_of {b : UInt8} {op o : Opcode} (at_ : EthLib.Execution.Evm.Op.ofByte fork b = some op)
    (is : EthLib.Execution.Evm.Op.decode b = some o) : op = o :=
  Option.some.inj ((Option.filter_eq_some_iff.mp at_).1.symm.trans is)

/-- One step inside the code: what the opcode did, and where it went. -/
theorem moved {r : StepResult fork Meter} (live : e.running = true) (inside : e.pc < e.code.size)
    (plain : (Nat.ble 0xe6 e.code[e.pc].toNat && Nat.ble e.code[e.pc].toNat 0xe8) = false)
    (hs : EthLib.Execution.Evm.step fork e = .ok r) (from_ : From r f) (on : f.running = true) :
    ∃ op, EthLib.Execution.Evm.Op.ofByte fork e.code[e.pc] = some op ∧ Moved op e f ∧ Walks e f := by
  obtain ⟨op,at_,nexts,backs⟩ := strides live hs inside
  have goes := step_goes hs fun _ => by rw [deep,plain]; rfl
  refine ⟨op,at_,?_⟩
  rcases from_ with eq | ⟨_,_,_,_,eq,back⟩
  · exact ⟨((nexts _ eq).resolve_right fun off => by rw [on] at off; cases off.1).2,goes.1 _ eq on⟩
  · exact ⟨(backs _ _ _ _ _ eq back).2,goes.2 _ _ _ _ _ eq back⟩

theorem byte_at (inside : e.pc < e.code.size) {b : Nat} {t : List Nat} (same : (bytes e.code).drop e.pc = b :: t) :
    e.code[e.pc].toNat = b ∧ (bytes e.code).drop (e.pc+1) = t :=
  List.cons.inj ((Osaka.front _ inside).symm.trans same)

theorem Here.next {r : StepResult fork Meter} (full : guarded sat code 0 false 0 = true) (h : Here sat code e)
    (live : e.running = true) (hs : EthLib.Execution.Evm.step fork e = .ok r) (from_ : From r f)
    (on : f.running = true) : Here sat code f := by
  obtain ⟨flags,same,q,ok,top⟩ := h
  by_cases inside : e.pc < e.code.size
  case neg =>
    -- The end of the code is a STOP.
    simp only [EthLib.Execution.Evm.step,stepWith,dite_eq_right inside] at hs
    cases hs
    rcases from_ with eq | ⟨_,_,_,_,eq,_⟩ <;> cases eq
    cases on
  have byte := Osaka.front _ inside
  rw [same] at byte
  rw [byte] at ok
  obtain ⟨_,plain,_,rest⟩ := guarded_here ok
  obtain ⟨op,at_,move,_,go⟩ := moved live inside plain hs from_ on
  have code' : bytes f.code = code := by rw [go.code]; exact same
  have flags' : f.validJumpDestinations = validJumpDestinations f.code := by rw [go.flags,go.code]; exact flags
  rcases go.pc on with ⟨falls,pc⟩ | ⟨_,dest,_⟩
  · refine ⟨flags',code',stage sat q e.code[e.pc].toNat (e.code[e.pc].toNat :: code.drop (e.pc+1)),?_,?_⟩
    · rw [pc,← List.drop_drop]
      rw [falls] at rest
      exact rest
    · unfold stage
      cases one : Nat.beq e.code[e.pc].toNat 0x73 && pushes sat (e.code[e.pc].toNat :: code.drop (e.pc+1)) with
      | true =>
        refine ⟨fun _ => ?_,nofun,nofun⟩
        have one := (Bool.and_eq_true_iff.mp one).2
        unfold pushes at one
        split at one
        · rename_i v n dec
          have dec' : decode (Tarn.drop e.pc (bytes e.code)) = some (.push v,n) := by
            rw [drop_eq,same,byte]; exact dec
          obtain ⟨g,eq,head⟩ := push_top dec' hs
          rcases from_ with eq' | ⟨_,_,_,_,eq',_⟩ <;> rw [eq] at eq' <;> cases eq'
          rw [← List.head?_eq_getElem?,head,Nat.eq_of_beq_eq_true one]
        · cases one
      | false =>
        rw [Bool.cond_false]
        cases two : Nat.beq e.code[e.pc].toNat 0x5f && Nat.beq q 1 with
        | true =>
          obtain ⟨b,was⟩ := Bool.and_eq_true_iff.mp two
          have b := Nat.eq_of_beq_eq_true b
          have was := top.1 (Nat.eq_of_beq_eq_true was)
          have dec : decode (Tarn.drop e.pc (bytes e.code)) = some (.push 0,1) := by
            rw [drop_eq,same,byte,b]; rfl
          obtain ⟨g,eq,head⟩ := push_top dec hs
          rcases from_ with eq' | ⟨_,_,_,_,eq',_⟩ <;> rw [eq] at eq' <;> cases eq'
          cases op_of at_ (by rw [show e.code[e.pc] = 0x5f from UInt8.toNat_inj.mp b]; rfl :
            EthLib.Execution.Evm.Op.decode e.code[e.pc] = some (.push 0))
          obtain ⟨x,stack⟩ := move
          refine ⟨nofun,fun _ => ⟨by rw [← List.head?_eq_getElem?]; exact head,?_⟩,nofun⟩
          rw [stack]; exact was
        | false =>
          rw [Bool.cond_false]
          cases three : Nat.beq e.code[e.pc].toNat 0x19 && Nat.beq q 2 with
          | true =>
            obtain ⟨b,was⟩ := Bool.and_eq_true_iff.mp three
            have b := Nat.eq_of_beq_eq_true b
            have was := (top.2.1 (Nat.eq_of_beq_eq_true was)).2
            cases op_of at_ (by rw [show e.code[e.pc] = 0x19 from UInt8.toNat_inj.mp b]; rfl :
              EthLib.Execution.Evm.Op.decode e.code[e.pc] = some .not)
            obtain ⟨x,st,old,stack⟩ := move
            refine ⟨nofun,nofun,fun _ => ?_⟩
            rw [stack]; rw [old] at was; exact was
          | false => exact .none
  · rw [flags,← dest_eq,same] at dest
    obtain ⟨m,eq,ok⟩ := guarded_dest code 0 0 _ _ _ full dest
    rw [Nat.zero_add] at eq
    exact ⟨flags',code',0,by rw [eq]; exact ok,.none⟩

/-- At a closed call the satellite is on the stack, and the code after it
    reverts on a zero. -/
theorem Here.closed (h : Here sat code e) (shut : Sealed e) :
    e.stack.val[1]?.map BitVec.toNat = some sat ∧
    ∃ inside : e.pc < e.code.size, e.code[e.pc].toNat = 0xfa ∧ refuses ((bytes e.code).drop (e.pc+1)) = true := by
  obtain ⟨_,same,q,ok,top⟩ := h
  have dec := shut.1
  unfold AtCall at dec
  rw [drop_eq] at dec
  have inside : e.pc < e.code.size := by
    refine Decidable.byContradiction fun out => ?_
    rw [List.drop_eq_nil_of_le (by rw [length_bytes]; omega)] at dec
    cases dec
  have byte := Osaka.front _ inside
  rw [byte] at dec
  have table : ∀ i : Fin 256, opInstr i.val = some .staticcall → i.val = 0xfa := by decide +kernel
  have is : e.code[e.pc].toNat = 0xfa := by
    rw [decode] at dec
    split at dec
    · split at dec
      · split at dec <;> cases dec
      · cases dec
    · split at dec <;> cases dec
      exact table ⟨_,e.code[e.pc].toNat_lt⟩ ‹_›
  rw [← same,byte] at ok
  obtain ⟨three,after⟩ := (guarded_here ok).2.2.1 is
  exact ⟨top.2.2 three,inside,is,after⟩

theorem Here.no_copy (h : Here sat code e) {n : Nat}
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = some (.extcodecopy,n)) : False := by
  obtain ⟨_,same,q,ok,_⟩ := h
  rw [drop_eq] at dec
  by_cases inside : e.pc < e.code.size
  case neg =>
    rw [List.drop_eq_nil_of_le (by rw [length_bytes]; omega)] at dec
    cases dec
  rw [← same] at ok
  rw [Osaka.front _ inside] at dec ok
  have table : ∀ i : Fin 256, opInstr i.val = some .extcodecopy → i.val = 0x3c := by decide +kernel
  refine (guarded_here ok).1 ?_
  rw [decode] at dec
  split at dec
  · split at dec
    · split at dec <;> cases dec
    · cases dec
  · split at dec <;> cases dec
    exact table ⟨_,e.code[e.pc].toNat_lt⟩ ‹_›

/-! ### After a zero -/

/-- A frame that ends well took a step and goes on from there. -/
theorem ticks (run : RunsFrame e z) (live : e.running = true) (good : z.error = none) :
    ∃ r f, EthLib.Execution.Evm.step fork e = .ok r ∧ From r f ∧ RunsFrame f z := by
  cases unroll run live with
  | error _ eq | resumeError _ _ _ eq => subst eq; cases good
  | next hs tail => exact ⟨_,_,hs,.inl rfl,tail⟩
  | child hs _ back tail => exact ⟨_,_,hs,.inr ⟨_,_,_,_,rfl,back⟩,tail⟩

/-- One such step at a known byte `b`, which halts no frame. -/
theorem passes_on {b : Nat} {o : Opcode} {t : List Nat} (run : RunsFrame e z) (live : e.running = true)
    (good : z.error = none) (at_ : (bytes e.code).drop e.pc = b :: t)
    (is : EthLib.Execution.Evm.Op.decode (UInt8.ofNat b) = some o)
    (plain : (Nat.ble 0xe6 b && Nat.ble b 0xe8) = false)
    (quiet : o ≠ .stop ∧ o ≠ .«return» ∧ o ≠ .selfdestruct ∧ o ≠ .revert ∧ loud o = false) :
    ∃ f, RunsFrame f z ∧ f.running = true ∧ Moved o e f ∧ f.code = e.code ∧
      ((stops b = false ∧ f.pc = e.pc + 1 + width b) ∨ (b = 0x56 ∨ b = 0x57)) := by
  obtain ⟨r,f,hs,from_,tail⟩ := ticks run live good
  have inside : e.pc < e.code.size := by
    refine Decidable.byContradiction fun out => ?_
    rw [List.drop_eq_nil_of_le (by rw [length_bytes]; omega)] at at_
    cases at_
  have byte := (byte_at inside at_).1
  have byte8 : e.code[e.pc] = UInt8.ofNat b := by
    rw [← byte,UInt8.ofNat_toNat]
  obtain ⟨op,which,nexts,backs⟩ := strides live hs inside
  cases op_of which (byte8 ▸ is)
  have on : f.running = true := by
    rcases from_ with eq | ⟨_,_,_,_,eq,back⟩
    · refine ((nexts _ eq).resolve_right fun ⟨_,ends⟩ => ?_).1
      rcases ends with h | h | h | h | h
      · exact quiet.1 h
      · exact quiet.2.1 h
      · exact quiet.2.2.1 h
      · exact quiet.2.2.2.1 h.1
      · rw [quiet.2.2.2.2] at h; cases h.1
    · exact (backs _ _ _ _ _ eq back).1
  obtain ⟨op',which',move,_,go⟩ := moved live inside (by rw [byte]; exact plain) hs from_ on
  cases op_of which' (byte8 ▸ is)
  refine ⟨f,tail,on,move,go.code,?_⟩
  rcases go.pc on with ⟨falls,pc⟩ | ⟨leaps,_⟩
  · rw [byte] at falls pc; exact .inl ⟨falls,pc⟩
  · rw [byte] at leaps; right; simpa using leaps

/-- REVERT ends a frame with an error. -/
theorem reverts {t : List Nat} (run : RunsFrame e z) (live : e.running = true)
    (at_ : (bytes e.code).drop e.pc = 0xfd :: t) : z.error ≠ none := by
  intro good
  obtain ⟨r,f,hs,from_,tail⟩ := ticks run live good
  have inside : e.pc < e.code.size := by
    refine Decidable.byContradiction fun out => ?_
    rw [List.drop_eq_nil_of_le (by rw [length_bytes]; omega)] at at_
    cases at_
  have byte := (byte_at inside at_).1
  have byte8 : e.code[e.pc] = 0xfd := UInt8.toNat_inj.mp byte
  cases on : f.running with
  | true =>
    obtain ⟨_,_,_,_,go⟩ := moved live inside (by rw [byte]; rfl) hs from_ on
    rcases go.pc on with ⟨falls,_⟩ | ⟨leaps,_⟩
    · rw [byte] at falls; cases falls
    · rw [byte] at leaps; cases leaps
  | false =>
    obtain ⟨op,which,nexts,backs⟩ := strides live hs inside
    cases op_of which (by rw [byte8]; rfl : EthLib.Execution.Evm.Op.decode e.code[e.pc] = some .revert)
    rw [stopped tail on] at good
    rcases from_ with eq | ⟨_,_,_,_,eq,back⟩
    · rcases nexts _ eq with ⟨on',_⟩ | ⟨_,ends⟩
      · rw [on] at on'; cases on'
      · rcases ends with h | h | h | h | h
        · cases h
        · cases h
        · cases h
        · rw [h.2.1] at good; cases good
        · cases h.1
    · rw [(backs _ _ _ _ _ eq back).1] at on; cases on

/-- `PUSH2 on, JUMPI, PUSH0, PUSH0, REVERT` over a zero. -/
theorem refused {l : List Nat} (run : RunsFrame e z) (live : e.running = true)
    (at_ : (bytes e.code).drop e.pc = l) (ok : refuses l = true) (zero : e.stack.val.head? = some 0) :
    z.error ≠ none := by
  intro good
  unfold refuses at ok
  split at ok
  case h_2 => cases ok
  rename_i a x y b c d r t
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,hr⟩ := ok
  cases Nat.eq_of_beq_eq_true ha; cases Nat.eq_of_beq_eq_true hb; cases Nat.eq_of_beq_eq_true hc
  cases Nat.eq_of_beq_eq_true hd; cases Nat.eq_of_beq_eq_true hr
  have front_ {g : Evm fork Meter} {m : Nat} (same : g.code = e.code) (pc : g.pc = e.pc + m) :
      (bytes g.code).drop g.pc = List.drop m (0x61 :: x :: y :: 0x57 :: 0x5f :: 0x5f :: 0xfd :: t) := by
    rw [same,pc,← List.drop_drop,at_]
  obtain ⟨g1,run1,on1,⟨u,st1⟩,code1,way1⟩ := passes_on (o := .push 2) run live good at_ rfl rfl
    ⟨nofun,nofun,nofun,nofun,rfl⟩
  have pc1 : g1.pc = e.pc + 3 := by
    rcases way1 with ⟨_,pc⟩ | bad
    · exact pc
    · rcases bad with bad | bad <;> cases bad
  obtain ⟨g2,run2,on2,move2,code2,_⟩ := passes_on (o := .jumpi) run1 on1 good (front_ code1 pc1) rfl rfl
    ⟨nofun,nofun,nofun,nofun,rfl⟩
  have pc2 : g2.pc = e.pc + 4 := by
    obtain ⟨d,c,s,old,_,way⟩ := move2
    rw [st1] at old
    obtain ⟨_,old⟩ := List.cons.inj old
    rw [old] at zero
    cases Option.some.inj zero
    rcases way with ⟨_,pc⟩ | ⟨bad,_⟩
    · rw [pc,pc1]
    · exact absurd rfl bad
  obtain ⟨g3,run3,on3,_,code3,way3⟩ := passes_on (o := .push 0) run2 on2 good
    (front_ (code2.trans code1) pc2) rfl rfl ⟨nofun,nofun,nofun,nofun,rfl⟩
  have pc3 : g3.pc = e.pc + 5 := by
    rcases way3 with ⟨_,pc⟩ | bad
    · rw [pc,pc2]; rfl
    · rcases bad with bad | bad <;> cases bad
  obtain ⟨g4,run4,on4,_,code4,way4⟩ := passes_on (o := .push 0) run3 on3 good
    (front_ (code3.trans (code2.trans code1)) pc3) rfl rfl ⟨nofun,nofun,nofun,nofun,rfl⟩
  have pc4 : g4.pc = e.pc + 6 := by
    rcases way4 with ⟨_,pc⟩ | bad
    · rw [pc,pc3]; rfl
    · rcases bad with bad | bad <;> cases bad
  exact reverts run4 on4 (front_ (code4.trans (code3.trans (code2.trans code1))) pc4) good

theorem call_step (shut : Sealed e) : EthLib.Execution.Evm.step fork e = callStep .staticcall e := by
  obtain ⟨op,tr,eq⟩ := decode_eq e shut.1
  cases op <;> cases tr
  simp only [Osaka.dispatch,instruction,messageInstruction,returnOpStep,callInstruction,callInstructionFor,
    Late.byzantium,ite_true] at eq
  exact eq

/-- The frame does not succeed once the satellite has failed. -/
theorem Here.disciplined (h : Here sat code e) (live : e.running = true) (shut : Sealed e)
    (after : AfterCall e f) (tail : RunsFrame f z) (zero : f.stack.val.head? = some 0) : z.error ≠ none := by
  obtain ⟨_,inside,byte,ok⟩ := h.closed shut
  have byte8 : e.code[e.pc] = 0xfa := UInt8.toNat_inj.mp byte
  obtain ⟨r,hs,from_⟩ : ∃ r, EthLib.Execution.Evm.step fork e = .ok r ∧ From r f := by
    cases after with
    | direct hc => exact ⟨_,(call_step shut).trans hc,.inl rfl⟩
    | resumed hc _ back => exact ⟨_,(call_step shut).trans hc,.inr ⟨_,_,_,_,rfl,back⟩⟩
  obtain ⟨op,which,nexts,backs⟩ := strides live hs inside
  cases op_of which (by rw [byte8]; rfl : EthLib.Execution.Evm.Op.decode e.code[e.pc] = some .staticcall)
  cases on : f.running with
  | false =>
    rw [stopped tail on]
    rcases from_ with eq | ⟨_,_,_,_,eq,back⟩
    · rcases nexts _ eq with ⟨on',_⟩ | ⟨_,ends⟩
      · rw [on] at on'; cases on'
      · rcases ends with h | h | h | h | h
        · cases h
        · cases h
        · cases h
        · cases h.1
        · exact h.2
    · rw [(backs _ _ _ _ _ eq back).1] at on; cases on
  | true =>
    obtain ⟨_,_,_,_,go⟩ := moved live inside (by rw [byte]; rfl) hs from_ on
    have pc : f.pc = e.pc + 1 := by
      rcases go.pc on with ⟨_,pc⟩ | ⟨leaps,_⟩
      · rw [byte] at pc; exact pc
      · rw [byte] at leaps; cases leaps
    exact refused tail on (by rw [go.code,pc]) ok zero

end AirFrame
