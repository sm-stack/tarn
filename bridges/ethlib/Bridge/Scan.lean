/- What a bytecode without a closed call needs no assumption for: `Matches`
   and `Discipline` hold of every run of it. One pass over the code decides
   it. It skips the data of a PUSH, as the search for JUMPDEST does, and
   takes a STATICCALL (0xfa) only right after a PUSH of a gas other than
   `W - 1`, which makes the call a question. An EXTCODECOPY (0x3c) is one
   too where the chain function has no code. The scan says nothing about the
   code that the frame calls or creates.

   The pass follows control flow in two ways. After an instruction that does
   not fall through it reads nothing until the next JUMPDEST. And where each
   jump of a code goes to a PUSH before it that names a place inside, and the
   last instruction does not fall through, no run leaves the code: whatever
   is appended to it, immutable words, an owner or the image of a child, may
   have any bytes (`tightCode`). A jump whose place comes from deeper in the
   stack is not followed. A code with one has only `plainCode`, for which a
   JUMPDEST in the appended bytes counts as reached.

   From Glamsterdam on 0xe6 to 0xe8 are DUPN, SWAPN and EXCHANGE of EIP-8024,
   which have a byte of data that the search for JUMPDEST does not skip. The
   model has no rule for them and Tarn emits none, so for that fork the scan
   takes none that can run. The scan can also exclude CREATE and CREATE2
   (`makes := false`). `SmallInit` then holds of every run (`plain_small`),
   and `Scanned.any` gives the other theorems the scan that they ask for. -/
import Bridge.Reentry
import Bridge.Factory

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

/-- What the scan knows at a byte: no run gets there, or one may, and `top`
    is the word that a PUSH right before it left on the stack. -/
inductive Spot where
  | dead
  | live (top : Option Nat)

/-- The word that the instruction pushes. -/
def putWord (l : List Nat) : Option Nat :=
  match decode l with
  | some (.push v, _) => some v
  | _ => none

/-- STOP, JUMP, RETURN, REVERT, INVALID and SELFDESTRUCT do not fall through. -/
def stops (b : Nat) : Bool := b == 0 || b == 0x56 || b == 0xf3 || b == 0xfd || b == 0xfe || b == 0xff

/-- DUPN, SWAPN and EXCHANGE, once the fork has them. -/
def deep (fork : Fork) (b : Nat) : Bool := Nat.ble 0xe6 b && Nat.ble b 0xe8 && decide (.glamsterdam ≤ fork)

/-- No closed STATICCALL, no EXTCODECOPY unless `copies`, no CREATE or CREATE2
    unless `makes`, and with a `size` no jump except to a known place below it. -/
def allowed (fork : Fork) (copies makes : Bool) (size : Option Nat) (b : Nat) (top : Option Nat) : Bool :=
  (!deep fork b && (!(b == 0xf0 || b == 0xf5) || makes)) &&
  ((!(b == 0xfa) || top.any fun v => !(v == W - 1)) && (!(b == 0x3c) || copies) &&
    (!(b == 0x56 || b == 0x57) || size.all fun n => top.any fun v => Nat.blt v n))

/-- The scan. `n` bytes of PUSH data are still to skip. With a `size` the
    code must end where nothing falls through. -/
def scan (fork : Fork) (copies makes : Bool) (size : Option Nat) : List Nat → (n : Nat) → Spot → Bool
  | [], _, .live _ => size.isNone
  | [], n, .dead => size.isNone || n == 0
  | _ :: t, n+1, s => scan fork copies makes size t n s
  | b :: t, 0, .live top => allowed fork copies makes size b top &&
      scan fork copies makes size t (width b) (bif stops b then .dead else .live (putWord (b :: t)))
  | b :: t, 0, .dead => bif b == 0x5b then scan fork copies makes size t 0 (.live none)
      else scan fork copies makes size t (width b) .dead

/-- No instruction that can run is a closed STATICCALL, nor an EXTCODECOPY
    unless `copies`, nor a CREATE or CREATE2 unless `makes`. This is a test of
    the account's whole code. -/
def plainCode (copies : Bool) (l : List Nat) (fork : Fork := .fusaka) (makes : Bool := true) : Bool :=
  scan fork copies makes none l 0 (.live none)

/-- The same, and no run leaves `l`. This is a test of the front of a code. -/
def tightCode (copies : Bool) (l : List Nat) (fork : Fork := .fusaka) (makes : Bool := true) : Bool :=
  scan fork copies makes (some l.length) l 0 (.live none)

example : plainCode true [0xfa] = false := by decide +kernel
example : plainCode false [0x60,1,0x3c] = false := by decide +kernel
example : plainCode true [0x60,1,0x3c] = true := by decide +kernel
example : plainCode false [0x61,0xfa,0x3c,0x00] = true := by decide +kernel
-- The gas of a closed call, one from the stack, and one that a jump skips.
example : plainCode true (0x7f :: bytesOf 32 (W-1) ++ [0xfa]) = false := by decide +kernel
example : plainCode true [0x60,1,0x80,0xfa] = false := by decide +kernel
example : plainCode true [0x60,1,0x5b,0xfa] = false := by decide +kernel
example : plainCode true (0x7f :: bytesOf 32 (W-2) ++ [0xfa]) = true := by decide +kernel
-- Behind a STOP nothing runs before the next JUMPDEST, in no PUSH data.
example : plainCode false [0x00,0xfa,0x3c] = true := by decide +kernel
example : plainCode false [0x00,0x60,0x5b,0xfa] = true := by decide +kernel
example : plainCode false [0x00,0x5b,0xfa] = false := by decide +kernel
example : plainCode false [0x01,0xfa] = false := by decide +kernel
-- `tightCode` refuses a jump out of the code, one to a place it does not
-- know, a code that falls out of its end and one that ends in PUSH data.
example : tightCode false [0x60,3,0x56,0x5b,0x00] = true := by decide +kernel
example : tightCode false [0x60,5,0x56,0x5b,0x00] = false := by decide +kernel
example : tightCode false [0x60,3,0x80,0x56,0x5b,0x00] = false := by decide +kernel
example : tightCode false [0x60,3,0x60,1,0x80,0x57,0x00] = false := by decide +kernel
example : tightCode false [0x60,3,0x56,0x5b] = false := by decide +kernel
example : tightCode false [0x00,0x61,0] = false := by decide +kernel
example : tightCode false [0x60,3,0x56,0x5b,0xfa,0x00] = false := by decide +kernel

-- Glamsterdam gives three bytes a meaning. Before, one that runs is a halt.
example : tightCode false [0x60,1,0xe6,0x5b,0x00] .glamsterdam = false := by decide +kernel
example : tightCode false [0x60,1,0xe7,0,0x00] .glamsterdam = false := by decide +kernel
example : tightCode false [0x60,1,0xe8,0,0x00] .glamsterdam = false := by decide +kernel
example : tightCode false [0x60,1,0xe6,0,0x00] = true := by decide +kernel
example : tightCode false [0x61,0xe6,0xe7,0xe8,0x00] .glamsterdam = false := by decide +kernel
example : tightCode false [0x61,0xe6,0xe7,0x00] .glamsterdam = true := by decide +kernel
example : plainCode false [0x00,0xe8] .glamsterdam = true := by decide +kernel
example : plainCode false [0xe9,0x00] .glamsterdam = true := by decide +kernel

-- A creation, where the scan is to exclude it. Its byte may stand in data,
-- and behind an instruction that does not fall through.
example : tightCode false [0x5f,0x5f,0x5f,0xf0,0x00] .glamsterdam = true := by decide +kernel
example : tightCode false [0x5f,0x5f,0x5f,0xf0,0x00] .glamsterdam (makes := false) = false := by decide +kernel
example : tightCode false [0x5f,0x5f,0x5f,0x5f,0xf5,0x00] .glamsterdam (makes := false) = false := by decide +kernel
example : tightCode false [0x61,0xf0,0xf5,0x00,0xf0] .glamsterdam (makes := false) = true := by decide +kernel
example : plainCode false [0x00,0x5b,0xf5] .fusaka (makes := false) = false := by decide +kernel

/-- What the theorems below ask of the code of an account: all of it passes
    `plainCode`, or a front of it passes `tightCode`. -/
def Scanned (copies : Bool) (code : List Nat) (fork : Fork := .fusaka) (makes : Bool := true) : Prop :=
  plainCode copies code fork makes = true ∨
    ∃ front tail, code = front ++ tail ∧ tightCode copies front fork makes = true

theorem Scanned.whole {copies makes : Bool} {code : List Nat} (ok : plainCode copies code fork makes = true) :
    Scanned copies code fork makes := .inl ok

/-- The bytes behind a tight code are free. -/
theorem Scanned.front {copies makes : Bool} {code : List Nat} (ok : tightCode copies code fork makes = true)
    (tail : List Nat) : Scanned copies (code ++ tail) fork makes := .inr ⟨_,_,rfl,ok⟩

private theorem allowed_any {copies makes : Bool} {size : Option Nat} {b : Nat} {top : Option Nat}
    (ok : allowed fork copies makes size b top = true) : allowed fork copies true size b top = true := by
  cases makes
  · simp only [allowed,Bool.or_true,Bool.and_true,Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1.1,ok.2⟩
  · exact ok

private theorem scan_any {copies makes : Bool} {size : Option Nat} (l : List Nat) (n : Nat) (s : Spot)
    (ok : scan fork copies makes size l n s = true) : scan fork copies true size l n s = true := by
  induction l generalizing n s with
  | nil => cases s <;> exact ok
  | cons b t ih =>
    cases n with
    | succ n => exact ih _ _ ok
    | zero =>
      cases s with
      | live top =>
        have ok := Bool.and_eq_true_iff.mp ok
        exact Bool.and_eq_true_iff.mpr ⟨allowed_any ok.1,ih _ _ ok.2⟩
      | dead =>
        rw [scan] at ok ⊢
        cases eq : b == 0x5b <;> rw [eq] at ok <;> exact ih _ _ ok

/-- What the other theorems ask, which take code with creations too. -/
theorem Scanned.any {copies makes : Bool} {code : List Nat} (ok : Scanned copies code fork makes) :
    Scanned copies code fork :=
  ok.imp (scan_any _ _ _) fun ⟨front,tail,eq,ok⟩ => ⟨front,tail,eq,scan_any _ _ _ ok⟩

/-- `Scanned` as one scan of a front `l`. Without a `size` it is everything. -/
private structure Read (fork : Fork) (copies makes : Bool) (size : Option Nat) (l tail : List Nat) : Prop where
  full : scan fork copies makes size l 0 (.live none) = true
  bound : size = some l.length ∨ (size = none ∧ tail = [])

private theorem Scanned.read {copies makes : Bool} {code : List Nat} (h : Scanned copies code fork makes) :
    ∃ size l tail, code = l ++ tail ∧ Read fork copies makes size l tail := by
  rcases h with ok | ⟨l,tail,eq,ok⟩
  · exact ⟨none,code,[],(List.append_nil _).symm,ok,.inr ⟨rfl,rfl⟩⟩
  · exact ⟨_,l,tail,eq,ok,.inl rfl⟩

variable {copies makes : Bool} {size : Option Nat}

private theorem skipped (l : List Nat) (n : Nat) (s : Spot) (ok : scan fork copies makes size l n s = true) :
    scan fork copies makes size (l.drop n) 0 s = true := by
  induction n generalizing l with
  | zero => exact ok
  | succ n ih =>
    cases l with
    | nil => cases s <;> cases size <;> first | rfl | cases ok
    | cons b t => exact ih t ok

private theorem lands {t : List Nat} {s : Spot} (ok : scan fork copies makes size (0x5b :: t) 0 s = true) :
    scan fork copies makes size (0x5b :: t) 0 (.live none) = true := by
  cases s with
  | dead => exact ok
  | live top => exact ok

private theorem dest_ge {d : Nat} {l : List Nat} {p k : Nat} (hit : elem d (jumpdests l p k) = true) : p ≤ d := by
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

private theorem dest_lt {d : Nat} {l : List Nat} (hit : isDest l d = true) : d < l.length := by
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

private theorem jump_scan (l tail : List Nat) (p k d : Nat) (s : Spot)
    (ok : scan fork copies makes size l k s = true) (hit : elem d (jumpdests (l ++ tail) p k) = true)
    (inside : d < p + l.length) :
    ∃ n, d = p+n ∧ scan fork copies makes size (l.drop n) 0 (.live none) = true := by
  induction l generalizing p k s with
  | nil => exact absurd (dest_ge hit) (Nat.not_le.mpr inside)
  | cons b t ih =>
    have inside : d < p + 1 + t.length := by rw [List.length_cons] at inside; omega
    have next (w : Nat) (s : Spot) (h : scan fork copies makes size t w s = true)
        (hd : elem d (jumpdests (t ++ tail) (p+1) w) = true) :
        ∃ n, d = p+n ∧ scan fork copies makes size ((b :: t).drop n) 0 (.live none) = true := by
      obtain ⟨n,eq,hs⟩ := ih _ _ _ h hd inside
      exact ⟨n+1, by omega, hs⟩
    cases k with
    | succ k => exact next k _ ok hit
    | zero =>
      rw [List.cons_append,jumpdests] at hit
      have tail_ : ∃ s, scan fork copies makes size t (width b) s = true := by
        cases s with
        | live top => exact ⟨_,(Bool.and_eq_true_iff.mp ok).2⟩
        | dead =>
          rw [scan] at ok
          cases dest : b == 0x5b with
          | false => rw [dest] at ok; exact ⟨_,ok⟩
          | true => rw [dest] at ok; rw [show b = 0x5b by simpa using dest]; exact ⟨_,ok⟩
      obtain ⟨s',tail_⟩ := tail_
      split at hit
      · rename_i dest
        rw [elem] at hit
        split at hit
        · refine ⟨0,by omega,?_⟩
          subst dest
          exact lands ok
        · exact next _ _ tail_ hit
      · exact next _ _ tail_ hit

private theorem split_append {n : Nat} {l h r t : List Nat} (hs : splitN n l = some (h,r)) :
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

private theorem word_append {l t : List Nat} {v : Nat} (h : putWord l = some v) :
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
private structure Stays (e f : Evm fork Meter) : Prop where
  pc : f.pc = e.pc
  code : f.code = e.code
  flags : f.validJumpDestinations = e.validJumpDestinations

private theorem Stays.trans {e f g : Evm fork Meter} (h : Stays e f) (k : Stays f g) : Stays e g :=
  ⟨k.pc.trans h.pc,k.code.trans h.code,k.flags.trans h.flags⟩

private def data : Opcode → Nat
  | .push i => i.val
  | .dupn | .swapn | .exchange => 1
  | _ => 0

private def ends : Opcode → Bool
  | .stop | .jump | .return | .revert | .selfdestruct => true
  | _ => false

private def leaps : Opcode → Bool
  | .jump | .jumpi => true
  | _ => false

/-- Where a step goes on: after its instruction and the data, or at the
    JUMPDEST that the top of the stack names. -/
private structure Goes (e f : Evm fork Meter) (n : Nat) (stop leap : Bool) : Prop where
  code : f.code = e.code
  flags : f.validJumpDestinations = e.validJumpDestinations
  pc : f.running = true → (stop = false ∧ f.pc = e.pc + 1 + n) ∨
    (leap = true ∧ isValidJumpDest e.validJumpDestinations f.pc = true ∧
      e.stack.val.head?.map BitVec.toNat = some f.pc)

private theorem Stays.then {e f g : Evm fork Meter} {n : Nat} {stop : Bool} (h : Stays e f)
    (k : Goes f g n stop false) :
    Goes e g n stop false :=
  ⟨k.code.trans h.code,k.flags.trans h.flags,fun live =>
    .inl ((k.pc live).elim (fun ⟨a,b⟩ => ⟨a,h.pc ▸ b⟩) fun ⟨bad,_⟩ => by cases bad)⟩

private theorem popped' {e f : Evm fork Meter} {x : U256} (h : popWord e = .ok (x,f)) : Stays e f := by
  obtain ⟨_,-,h⟩ := bind_ok_iff.mp h; cases h; exact ⟨rfl,rfl,rfl⟩
private theorem charged' {e f : Evm fork Meter} {n : Nat} (h : chargeGas e n = .ok f) : Stays e f := by
  obtain ⟨_,-,h⟩ := bind_ok_iff.mp h; cases h; exact ⟨rfl,rfl,rfl⟩
private theorem state_charged' {e f : Evm fork Meter} {n : Nat} (h : chargeStateGas e n = .ok f) : Stays e f := by
  obtain ⟨_,-,h⟩ := bind_ok_iff.mp h; cases h; exact ⟨rfl,rfl,rfl⟩
private theorem refilled' {e : Evm fork Meter} {n : Nat} : Stays e (refillStateGas e n) := ⟨rfl,rfl,rfl⟩
private theorem grown' {e f : Evm fork Meter} {n : Nat} {rs} (h : chargeGasAndMemory e n rs = .ok f) : Stays e f := by
  obtain ⟨_,h1,h⟩ := bind_ok_iff.mp h; cases h
  exact ⟨(charged' h1).pc,(charged' h1).code,(charged' h1).flags⟩
private theorem topped' {e f : Evm fork Meter} {ts : List Hash32} {n : Nat}
    (h : popTopics e n = .ok (ts,f)) : Stays e f := by
  induction n generalizing e ts with
  | zero => cases h; exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨⟨_,_⟩,hx,h⟩ := bind_ok_iff.mp h
    obtain ⟨⟨_,_⟩,ht,h⟩ := bind_ok_iff.mp h
    cases h
    exact (popped' hx).trans (ih ht)
private theorem top_of {e f : Evm fork Meter} {x : U256}
    (h : popWord e = .ok (x,f)) : e.stack.val.head? = some x := by
  rcases e with ⟨p,⟨st,hs⟩,m,k,j,g,r,msg,o,t,a,u,z⟩
  rcases st with _|⟨y,st⟩ <;> cases h
  rfl

private theorem leapt {op : Opcode} {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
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
private theorem goes {op : Opcode} {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {e f : Evm fork Meter}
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

@[irreducible] private def tame (b : UInt8) : Bool :=
  (EthLib.Execution.Evm.Op.decode b).all fun op =>
    (op.since == .glamsterdam && Nat.ble 0xe6 b.toNat && Nat.ble b.toNat 0xe8) ||
    (data op == width b.toNat && (!stops b.toNat || ends op) &&
      leaps op == (b.toNat == 0x56 || b.toNat == 0x57))

private theorem all_tame : ∀ i : Fin 256, tame (UInt8.ofNat i.val) = true := by decide +kernel

private theorem byte_eq {b : UInt8} {op : Opcode} (h : EthLib.Execution.Evm.Op.ofByte fork b = some op)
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
private def Walks (e f : Evm fork Meter) : Prop := ∃ h : e.pc < e.code.size,
  Goes e f (width e.code[e.pc].toNat) (stops e.code[e.pc].toNat)
    (e.code[e.pc].toNat == 0x56 || e.code[e.pc].toNat == 0x57)

private theorem core_goes {e f : Evm fork Meter} {st m} {leap : Bool}
    (h : core f = (e.pc+1,st,m,e.running,e.error,e.validJumpDestinations,e.code,e.message)) :
    Goes e f 0 false leap := by
  simp only [core,Prod.mk.injEq] at h
  exact ⟨h.2.2.2.2.2.2.1,h.2.2.2.2.2.1,fun _ => .inl ⟨rfl,h.1⟩⟩

private theorem no_child {f c : Evm fork Meter} {msg : Message fork} {k} {p : Prop}
    (h : (.next f : StepResult fork Meter) = .child c msg k) : p := by
  cases h

set_option maxHeartbeats 1000000 in
/-- Where any step of any code goes on, the way back of a message included. -/
private theorem step_goes {e : Evm fork Meter} {r : StepResult fork Meter}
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
private theorem push_top {e : Evm fork Meter} {r : StepResult fork Meter} {v n : Nat}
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

/-- A running frame of scanned code stands at a live instruction of the
    front. The scan knows `top` of its stack. -/
private structure Along (copies makes : Bool) (size : Option Nat) (l tail : List Nat) (e : Evm fork Meter) : Prop where
  flags : e.validJumpDestinations = validJumpDestinations e.code
  code : bytes e.code = l ++ tail
  here : ∃ top, scan fork copies makes size (l.drop e.pc) 0 (.live top) = true ∧
    ∀ v, top = some v → e.stack.val.head?.map BitVec.toNat = some v

variable {l tail : List Nat}

/-- The instruction there, in the front and in the code. -/
private theorem Along.at_ {e : Evm fork Meter} (h : Along copies makes size l tail e)
    (read : Read fork copies makes size l tail)
    (hp : e.pc < e.code.size) : e.pc < l.length ∧ l.drop e.pc = e.code[e.pc].toNat :: l.drop (e.pc+1) := by
  have total : l.length + tail.length = e.code.size := by
    rw [← List.length_append,← h.code,length_bytes]
  have low : e.pc < l.length := by
    refine Decidable.byContradiction fun out => ?_
    obtain ⟨_,ok,_⟩ := h.here
    rw [List.drop_eq_nil_of_le (by omega)] at ok
    rcases read.bound with eq | ⟨_,eq⟩
    · rw [eq] at ok; cases ok
    · rw [eq] at total; simp at total; omega
  refine ⟨low,?_⟩
  have get := front _ hp
  rw [h.code,List.drop_append_of_le_length (by omega),List.drop_append_of_le_length (by omega),
    List.drop_eq_getElem_cons low,List.cons_append] at get
  rw [List.drop_eq_getElem_cons low,(List.cons.inj get).1]

/-- The scan takes no instruction of EIP-8024. -/
private theorem Along.plain {e : Evm fork Meter} (h : Along copies makes size l tail e)
    (read : Read fork copies makes size l tail)
    (hp : e.pc < e.code.size) : deep fork e.code[e.pc].toNat = false := by
  obtain ⟨_,ok,_⟩ := h.here
  rw [(h.at_ read hp).2,scan,Bool.and_eq_true_iff] at ok
  simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok.1).1).1

private theorem Along.next {e f : Evm fork Meter} {r : StepResult fork Meter} (h : Along copies makes size l tail e)
    (read : Read fork copies makes size l tail)
    (hs : EthLib.Execution.Evm.step fork e = .ok r) (from_ : r = .next f ∨ ∀ g, r ≠ .next g)
    (g : Walks e f) (live : f.running = true) : Along copies makes size l tail f := by
  obtain ⟨hp,g⟩ := g
  obtain ⟨low,byte⟩ := h.at_ read hp
  obtain ⟨top,ok,known⟩ := h.here
  refine ⟨by rw [g.flags,g.code,h.flags],by rw [g.code]; exact h.code,?_⟩
  rw [byte,scan,Bool.and_eq_true_iff] at ok
  rcases g.pc live with ⟨falls,pc⟩ | ⟨leap,dest,to_⟩
  · have rest := ok.2
    rw [falls] at rest
    have rest := skipped _ _ _ rest
    rw [List.drop_drop,← pc] at rest
    refine ⟨_,rest,fun v push => ?_⟩
    rw [← byte] at push
    obtain ⟨n,dec⟩ := word_append (t := tail) push
    rw [← List.drop_append_of_le_length (Nat.le_of_lt low),← h.code,← drop_eq] at dec
    obtain ⟨f',eq,head⟩ := push_top dec hs
    rcases from_ with eq' | none
    · cases eq.symm.trans eq'; exact head
    · exact absurd eq (none _)
  · rw [h.flags,← dest_eq,h.code] at dest
    have inside : f.pc < 0 + l.length := by
      rw [Nat.zero_add]
      rcases read.bound with eq | ⟨_,eq⟩
      · have jump := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok.1).2).2
        rw [leap,eq] at jump
        cases top with
        | none => cases jump
        | some v =>
          rw [known v rfl] at to_
          cases to_
          exact Nat.le_of_ble_eq_true jump
      · rw [eq,List.append_nil] at dest
        exact dest_lt dest
    obtain ⟨k,hk,safe⟩ := jump_scan _ _ 0 0 _ _ read.full dest inside
    exact ⟨none,by rwa [hk,Nat.zero_add],nofun⟩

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

private theorem Along.no_call {e : Evm fork Meter} (h : Along copies makes size l tail e)
    (read : Read fork copies makes size l tail) :
    ¬ Sealed e := by
  intro ⟨dec,head⟩
  unfold AtCall at dec
  rw [drop_eq] at dec
  by_cases hp : e.pc < e.code.size
  · obtain ⟨top,ok,known⟩ := h.here
    rw [front _ hp] at dec
    have call := (byte_of e.code[e.pc].toNat_lt dec).1 rfl
    rw [(h.at_ read hp).2,call] at ok
    have gas := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp ok).1).2).1).1
    cases top with
    | none => cases gas
    | some v =>
      rw [known v rfl] at head
      cases head
      simp at gas
  · rw [List.drop_eq_nil_of_le (by rw [length_bytes]; omega)] at dec
    cases dec

private theorem Along.no_copy {e : Evm fork Meter} (h : Along copies makes size l tail e)
    (read : Read fork copies makes size l tail)
    {n : Nat} (dec : decode (Tarn.drop e.pc (bytes e.code)) = some (.extcodecopy,n)) : copies = true := by
  rw [drop_eq] at dec
  by_cases hp : e.pc < e.code.size
  · obtain ⟨top,ok,_⟩ := h.here
    rw [front _ hp] at dec
    have copy := (byte_of e.code[e.pc].toNat_lt dec).2 rfl
    rw [(h.at_ read hp).2,copy] at ok
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp ok).1).2).1).2
  · rw [List.drop_eq_nil_of_le (by rw [length_bytes]; omega)] at dec
    cases dec

private theorem makes_at : ∀ i : Fin 256, EVM.opcode i.val = some .create ∨ EVM.opcode i.val = some .create2 →
    (i.val == 0xf0 || i.val == 0xf5) = true := by decide +kernel

private theorem Along.no_make {e : Evm fork Meter} (h : Along copies makes size l tail e)
    (read : Read fork copies makes size l tail) (at_ : Fetches e .create ∨ Fetches e .create2) : makes = true := by
  by_cases hp : e.pc < e.code.size
  · obtain ⟨top,ok,_⟩ := h.here
    have code : EVM.opcode e.code[e.pc].toNat = some .create ∨ EVM.opcode e.code[e.pc].toNat = some .create2 := by
      unfold Fetches EVM.fetch at at_
      rw [front _ hp,EVM.decode] at at_
      split at at_
      · dsimp only at at_
        split at at_ <;> rcases at_ with bad | bad <;> cases bad
      · cases eq : EVM.opcode e.code[e.pc].toNat <;> rw [eq] at at_ <;> rcases at_ with one | one <;> cases one <;>
          first | exact .inl rfl | exact .inr rfl
    have make := makes_at ⟨_,e.code[e.pc].toNat_lt⟩ code
    dsimp only at make
    rw [(h.at_ read hp).2,scan,Bool.and_eq_true_iff,allowed,make] at ok
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok.1).1).2
  · unfold Fetches EVM.fetch at at_
    rw [List.drop_eq_nil_of_le (by rw [length_bytes]; omega)] at at_
    rcases at_ with bad | bad <;> cases bad

variable {msg : Message fork} {t : TransactionState} {u : Substate} {g : Nat} {z : Evm fork Meter}

private theorem along {e y : Evm fork Meter} (same : bytes msg.code = l ++ tail)
    (read : Read fork copies makes size l tail)
    (vis : Visit (start msg t u g) z e y) (live : e.running = true) : Along copies makes size l tail e := by
  induction vis with
  | start => exact ⟨rfl,same,none,read.full,nofun⟩
  | next _ running hs _ ih =>
    exact (ih running).next read hs (.inl rfl)
      ((step_goes hs ((ih running).plain read)).1 _ rfl live) live
  | resume _ running hs _ back _ ih =>
    exact (ih running).next read hs (.inr fun _ eq => no_child eq.symm)
      ((step_goes hs ((ih running).plain read)).2 _ _ _ _ _ rfl back) live
  | enter _ running closed _ _ _ _ _ _ ih => exact absurd closed ((ih running).no_call read)

/-- Scanned code makes no closed call, so none can fail unnoticed. -/
theorem plain_discipline (ok : Scanned copies (bytes msg.code) fork) : Discipline (start msg t u g) z := by
  obtain ⟨_,_,_,same,read⟩ := ok.read
  exact fun _ _ _ vis live closed => absurd closed ((along same read vis live).no_call read)

/-- Scanned code without CREATE and CREATE2 makes no creation, so none is
    above the limit of the model. -/
theorem plain_small (ok : Scanned copies (bytes msg.code) fork (makes := false)) : SmallInit (start msg t u g) z := by
  obtain ⟨_,_,_,same,read⟩ := ok.read
  exact fun _ _ vis live at_ => nomatch (along same read vis live).no_make read at_

/-- Scanned code asks nothing of the chain function, except that it has no
    code for an account that is copied. -/
theorem plain_matches {ch : Chain} {mode : Bool} (ok : Scanned copies (bytes msg.code) fork)
    (blank : copies = true → ∀ a, ch.codeAt a = []) : Matches ch (start msg t u g) z mode := by
  obtain ⟨_,_,_,same,read⟩ := ok.read
  exact fun e vis live _ =>
    ⟨fun _ _ _ dec => by
      have none := blank ((along same read vis live).no_copy read dec)
      cases top : e.stack.val.head? with
      | some x => exact .inl ⟨x,top,none _⟩
      | none => exact .inr fun _ _ some => absurd (top.symm.trans some) nofun,
    fun closed => absurd closed ((along same read vis live).no_call read)⟩

/-! The environment of any message, and the premises of the other files
    filled in for scanned code. -/

/-- The Tx environment of a message. -/
def callOf (msg : Message fork) : TxCall :=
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

/-- Every run of this code makes only creations within the limit of the model
    (`SmallInit`). It asks nothing before Glamsterdam. Afterwards it is an
    assumption about each frame of the code, not only about the first. -/
class Modest (fork : Fork) (Meter : Type) [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
    [Late fork] [Metered fork Meter] (code : List Nat) : Prop where
  small : ∀ {msg : Message fork} {t u g} {z : Evm fork Meter}, code = bytes msg.code →
    RunsFrame (start msg t u g) z → SmallInit (start msg t u g) z

instance {code : List Nat} : Modest .fusaka Nat code := ⟨fun _ _ => .osaka⟩

/-- At any fork it holds of scanned code that has no CREATE or CREATE2. -/
theorem Scanned.modest {code : List Nat} (ok : Scanned copies code fork (makes := false)) : Modest fork Meter code :=
  ⟨fun same _ => plain_small (same ▸ ok)⟩

theorem env (msg : Message fork) (t : TransactionState) (u : Substate) (g : Nat) :
    Env (callOf msg) (start (Meter := Meter) msg t u g) :=
  ⟨input_ok msg t u g,narrow _,(Nat.mod_mod ..).trans (narrow _),rfl,rfl⟩

/-- The same, where the chain function has the code of the account itself. A
    contract with immutables reads that. -/
def heldOf (msg : Message fork) : TxCall :=
  let cd := callOf msg
  {cd with chain := {cd.chain with codeAt := fun a => if a = cd.self then bytes msg.code else []}}

theorem held_env (msg : Message fork) (t : TransactionState) (u : Substate) (g : Nat) :
    Env (heldOf msg) (start (Meter := Meter) msg t u g) :=
  have h := env msg t u g
  ⟨⟨h.data,h.size,h.value,h.hash⟩,h.self,h.sender,h.static,h.block⟩

/-- A message runs `code` itself, and no precompile. -/
def Carries (code : List Nat) (msg : Message fork) : Prop :=
  precompileAddress fork msg = none ∧ code = bytes msg.code

/-- A bytecode theorem may ask that `codeAt` has the code of the account,
    unless the code copies an account's. -/
theorem plain_faithful {code : List Nat} {c : Evm fork Meter} {fits : TxCall → Prop} [Modest fork Meter code]
    (ok : Scanned copies code fork)
    (fit : ∀ cd : TxCall, (copies = false → cd.chain.codeAt (cd.self % 2^160) = code) → fits cd)
    (h : Carries code msg) : Faithful fits code c msg := by
  refine ⟨h.1,h.2,fun _ enters => ?_⟩
  have ok := h.2 ▸ ok
  cases copies with
  | true => cases enters <;> exact ⟨callOf msg,env ..,fit _ nofun,
      fun _ run => ⟨plain_matches ok fun _ _ => rfl,plain_discipline ok,Modest.small h.2 run⟩⟩
  | false =>
    have own : (heldOf msg).chain.codeAt ((heldOf msg).self % 2^160) = code := by
      rw [h.2]; exact ite_eq_left (narrow msg.currentTarget)
    cases enters <;> exact ⟨heldOf msg,held_env ..,fit _ fun _ => own,
      fun _ run => ⟨plain_matches ok nofun,plain_discipline ok,Modest.small h.2 run⟩⟩

theorem plain_builds {c : Evm fork Meter} [Modest fork Meter (bytes msg.code)]
    (ok : Scanned copies (bytes msg.code) fork) : Builds c msg :=
  fun _ _ => ⟨callOf msg,env ..,fun _ run =>
    ⟨plain_matches ok fun _ _ => rfl,plain_discipline ok,Modest.small rfl run⟩⟩

/-- `Execution` without what it asks of the chain function. -/
structure Started (cd : TxCall) (s : Own) (code : List Nat) (msg : Message fork)
    (t : TransactionState) (u : Substate) (g : Nat) (z : Evm fork Meter) : Prop where
  bytesEq : code = bytes msg.code
  env : Env cd (start (Meter := Meter) msg t u g)
  world : World msg.currentTarget s t u
  eth : Executes msg t u g z
  alive : Occupied msg.currentTarget t

theorem Started.execution {code : List Nat} {cd : TxCall} {s : Own} {mode : Bool} (ok : Scanned copies code fork)
    (blank : copies = true → ∀ a, cd.chain.codeAt a = [])
    (h : Started cd s code msg t u g z) : Execution cd s code msg t u g z mode :=
  ⟨h.bytesEq,h.env,h.world,h.eth,plain_matches (h.bytesEq ▸ ok) blank,h.alive⟩

theorem Started.guarded {code : List Nat} {cd : TxCall} {s : Own} (ok : Scanned copies code fork)
    (h : Started cd s code msg t u g z) : Discipline (start msg t u g) z :=
  plain_discipline (h.bytesEq ▸ ok)

theorem Execution.small {code : List Nat} {cd : TxCall} {s : Own} {mode : Bool}
    (ok : Scanned copies code fork (makes := false))
    (ex : Execution cd s code msg t u g z mode) : SmallInit (start msg t u g) z :=
  plain_small (ex.bytesEq ▸ ok)

theorem Started.small {code : List Nat} {cd : TxCall} {s : Own} (ok : Scanned copies code fork (makes := false))
    (h : Started cd s code msg t u g z) : SmallInit (start msg t u g) z :=
  plain_small (h.bytesEq ▸ ok)

/-- For scanned code `Outer` asks only that the messages back to the contract
    run its code. -/
theorem Started.outer {code : List Nat} {cd : TxCall} {s : Own} {fits : TxCall → Prop} [Modest fork Meter code]
    (ok : Scanned copies code fork)
    (blank : copies = true → ∀ a, cd.chain.codeAt a = [])
    (fit : ∀ cd : TxCall, (copies = false → cd.chain.codeAt (cd.self % 2^160) = code) → fits cd)
    (h : Started cd s code msg t u g z) (covered : fits cd)
    (back : ∀ {c m c' m'}, Sent (start (Meter := Meter) msg t u g) c m → Inner c m c' m' →
      Aimed msg.currentTarget c' m' → Carries code m') : Outer fits code cd s msg t u g z where
  toExecution := h.execution ok blank
  guarded := h.guarded ok
  covered := covered
  faithful sent inner aim := plain_faithful ok fit (back sent inner aim)
  small := Modest.small h.bytesEq ⟨g,start_held ..,h.eth⟩

end Osaka.Tx
