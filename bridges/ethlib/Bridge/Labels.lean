/- The flow of literals through a bytecode, for one that makes closed calls.
   `Scan.lean` reads only the word pushed right before an instruction, so it
   refuses every closed STATICCALL and every jump that returns. Here one pass
   over the bytes carries what each run that reaches an instruction is known
   to have on top of its stack, a list of literals and unknown words, and a
   table names what is known at each JUMPDEST.

   A label is such a prefix of the stack, and whether the run is doomed: a
   closed call of its frame has answered zero. The pass asks four things.

   - Each jump goes to a literal place of the front, whose entry in the
     table holds of the frame that jumps. So no run leaves the front.
   - The gas of each STATICCALL is a literal, and where it is `W - 1` the
     address is the literal 1.
   - Behind a closed call the pass goes on twice: with an unknown status, and
     doomed with the status zero.
   - A doomed run ends in `REVERT` of no bytes and makes no closed call.

   The table is a certificate and is not trusted. Nothing here says that a
   jump goes where the source means it to go, or that a stack is deep enough:
   EthLib halts a frame that jumps to no JUMPDEST or pops too much. -/
import Bridge.Walk
import EthLib.Execution.Evm.OpTables
import Tarn.Trie

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State
open Tarn hiding Address U256 Bytes32
open Walk

/-- The words known on top of a stack, `none` for one that is not. Below its
    end nothing is known. -/
abbrev Known := List (Option Nat)

/-- What is known of a run at an instruction, and whether it is doomed. -/
abbrev Label := Known × Bool

abbrev Labels := Trie (List Label)

namespace Known

def nth : Known → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => x
  | _ :: t, n+1 => nth t n

def put : Known → Nat → Option Nat → Known
  | [], 0, x => [x]
  | [], n+1, x => none :: put [] n x
  | _ :: t, 0, x => x :: t
  | y :: t, n+1, x => y :: put t n x

/-- The top word and the word `n` below it change places. -/
def swap (s : Known) (n : Nat) : Known := nth s n :: put (s.drop 1) (n-1) (nth s 0)

def is (x : Option Nat) (n : Nat) : Bool :=
  match x with
  | some v => Nat.beq v n
  | none => false

/-- `a` holds of every stack of which `b` does. -/
def below : Known → Known → Bool
  | [], _ => true
  | none :: a, b => below a (b.drop 1)
  | some v :: a, b => is (nth b 0) v && below a (b.drop 1)

end Known

open Known

/-- What the pass does at a byte. -/
inductive Act where
  /-- It takes `pops` words and leaves an unknown one, or none. -/
  | plain (pops : Nat) (puts : Bool)
  | push | dup (n : Nat) | swap (n : Nat) | not
  | jump | jumpi | call
  /-- STOP, RETURN and SELFDESTRUCT. -/
  | quit | revert
  /-- An opcode that the pass does not know. -/
  | bad
  deriving DecidableEq

/-- Four bits for each byte: the words that it takes, and 8 more if it leaves
    one. The bits are 7 for a byte that `act` names, or that no code here has.
    The kernel reads a number faster than it finds a case of a `match`. -/
def arities : Nat :=
  0x7777777777ce7ffb777777777777777777777777777777777777777777777777777777777777777777777777777654327777777777777777777777777777777777777777777777777777777777777777732908777729229177777898888888899384983738988898777777777777777a79aaaa7aaa9aaaaa7777aabbaaaaaaa7

def act (b : Nat) : Act :=
  bif Nat.ble 0x5f b && Nat.ble b 0x9f then
    bif Nat.ble b 0x7f then .push else bif Nat.ble b 0x8f then .dup (b - 0x80) else .swap (b - 0x8f)
  else
    let n := Nat.land (Nat.shiftRight arities (4*b)) 15
    bif Nat.beq n 7 then
      bif Nat.beq b 0x57 then .jumpi else bif Nat.beq b 0x56 then .jump else
      bif Nat.beq b 0x19 then .not else bif Nat.beq b 0xfd then .revert else
      bif Nat.beq b 0xfa then .call else
      bif Nat.beq b 0 || Nat.beq b 0xf3 || Nat.beq b 0xff then .quit else .bad
    else .plain (n % 8) (Nat.ble 8 n)

/-- A label of the table at `d` holds of a run that gets there with `l`. -/
def lands (t : Labels) (d : Nat) (l : Label) : Bool :=
  ((t.get d).getD []).any fun a => (a.2 == l.2) && below a.1 l.1

/-- The same for a jump, which has to stay below `size`. -/
def leads (t : Labels) (size : Nat) (d : Option Nat) (l : Label) : Bool :=
  match d with
  | some d => Nat.blt d size && lands t d l
  | none => false

/-- The labels behind an instruction, or `none` where the pass refuses it.
    `word` is what a PUSH there pushes. -/
def flow (t : Labels) (size : Nat) (word : Option Nat) (a : Act) (l : Label) : Option (List Label) :=
  let s := l.1
  let doomed := l.2
  match a with
  | .plain k puts => some [(bif puts then none :: s.drop k else s.drop k,doomed)]
  | .push => some [(word :: s,doomed)]
  | .dup n => some [(nth s n :: s,doomed)]
  | .swap n => some [(Known.swap s n,doomed)]
  | .not => some [((nth s 0).map (W - 1 - ·) :: s.drop 1,doomed)]
  | .jump => bif leads t size (nth s 0) (s.drop 1,doomed) then some [] else none
  | .jumpi =>
    let r := (s.drop 2,doomed)
    bif is (nth s 1) 0 then some [r] else
    bif leads t size (nth s 0) r then (bif (nth s 1).isSome then some [] else some [r]) else none
  | .call =>
    match nth s 0 with
    | none => none
    | some g => bif Nat.beq g (W - 1) then
        bif !doomed && is (nth s 1) 1 then some [(none :: s.drop 6,false),(some 0 :: s.drop 6,true)] else none
      else some [(none :: s.drop 6,doomed)]
  | .quit => bif doomed then none else some []
  | .revert => bif doomed && !is (nth s 1) 0 then none else some []
  | .bad => none

def flows (t : Labels) (size : Nat) (word : Option Nat) (a : Act) : List Label → Option (List Label)
  | [] => some []
  | l :: ls =>
    match flow t size word a l with
    | none => none
    | some x =>
      match flows t size word a ls with
      | none => none
      | some y => some (x ++ y)

/-- The gas is not the `W - 1` of a closed call. -/
def opens (l : Label) : Bool := !is (nth l.1 0) (W - 1)

/-- The pass, from byte `p` on. `n` bytes of PUSH data are still to skip. No
    run gets to an instruction without a label. -/
def pass (t : Labels) (size : Nat) (copies makes calls : Bool) : List Nat → (p n : Nat) → List Label → Bool
  | [], _, _, live => live.isEmpty
  | _ :: l, p, n+1, live => pass t size copies makes calls l (p+1) n live
  | b :: l, p, 0, live =>
    bif Nat.beq b 0x5b then
      live.all (lands t p) && pass t size copies makes calls l (p+1) 0 ((t.get p).getD [])
    else match live with
      | [] => pass t size copies makes calls l (p+1) (width b) []
      | _ :: _ =>
        (!Nat.beq b 0x3c || copies) && (!(Nat.beq b 0xf0 || Nat.beq b 0xf5) || makes) &&
        (!Nat.beq b 0xfa || calls || live.all opens) &&
        match flows t size (putWord (b :: l)) (act b) live with
        | none => false
        | some next => pass t size copies makes calls l (p+1) (width b) next

/-- `front` makes no closed call but to address 1, and none at all without
    `calls`. It reverts with no data where such a call answers zero, and no
    run leaves it. -/
def flowCode (t : Labels) (copies : Bool) (front : List Nat) (makes : Bool := true) (calls : Bool := true) : Bool :=
  pass t front.length copies makes calls front 0 0 [([],false)]

/-! A routine at 7 that calls ecrecover and returns to 5, by the word below
    its own. Every change of one step is refused, with the same table. -/
section
private def routine : List Nat :=
  [0x60,5,0x60,7,0x56,0x5b,0x00,0x5b,0x5f,0x5f,0x5f,0x5f,0x60,1,0x5f,0x19,0xfa,0x60,23,0x57,0x5f,0x5f,0xfd,0x5b,0x56]

/-- The labels at 5, 7 and 23. -/
private def table (a b c : List Label) : Labels :=
  .node none (.node none (.node none (.node (some b) .nil (.node (some c) .nil .nil)) .nil)
    (.node (some a) .nil .nil)) .nil

private def known : Labels := table [([],false)] [([some 5],false)] [([some 5],false)]

example : flowCode known false routine = true := by decide +kernel
example : flowCode known false routine (makes := false) = true := by decide +kernel
-- Without `calls` no closed call, but one of the gas `W - 2` with any status.
example : flowCode known false routine (calls := false) = false := by decide +kernel
example : flowCode known false (routine.take 12 ++ [0x5f,0x60,1,0x19] ++ routine.drop 16) (calls := false) = true := by
  decide +kernel
-- The return address: no JUMPDEST, another JUMPDEST, a place outside.
example : flowCode known false (routine.set 1 6) = false := by decide +kernel
example : flowCode known false (routine.set 1 7) = false := by decide +kernel
example : flowCode known false (routine.set 1 25) = false := by decide +kernel
-- Without the branch on the status, also where the table admits such a run.
example : flowCode known false (routine.take 17 ++ [0x50,0x60,23,0x56,0,0,0x5b,0x56]) = false := by decide +kernel
example : flowCode (table [([],false),([],true)] [([some 5],false)] [([some 5],false),([some 5],true)]) false
    (routine.take 17 ++ [0x50,0x60,23,0x56,0,0,0x5b,0x56]) = false := by decide +kernel
-- With status zero: RETURN, STOP, and a REVERT of some bytes.
example : flowCode known false (routine.set 22 0xf3) = false := by decide +kernel
example : flowCode known false (routine.set 22 0x00) = false := by decide +kernel
example : flowCode known false (routine.set 20 0x36) = false := by decide +kernel
-- A closed call of another address, and of one from the stack.
example : flowCode known false (routine.set 13 2) = false := by decide +kernel
example : flowCode known false ((routine.set 12 0x36).set 13 0x35) = false := by decide +kernel
-- Any address with the gas `W - 2`, but none with a gas that is not known.
example : flowCode known false (routine.take 12 ++ [0x5f,0x60,1,0x19] ++ routine.drop 16) = true := by decide +kernel
example : flowCode known false (routine.set 14 0x5a) = false := by decide +kernel
-- A jump out of the front, and a front that falls out of its end.
example : flowCode known false (routine.take 23) = false := by decide +kernel
example : flowCode known false (routine.take 24) = false := by decide +kernel
-- A table that forgets the return address, one that makes one up, and none.
example : flowCode (table [([],false)] [([some 5],false)] [([],false)]) false routine = false := by decide +kernel
example : flowCode (table [([],false)] [([some 5],false)] [([some 7],false)]) false routine = false := by decide +kernel
example : flowCode .nil false routine = false := by decide +kernel
-- Copies and creations, only where the pass is to take them, and bytes that
-- it does not know. None is refused where no run gets.
example : [0x3c,0xf0,0xf5,0xe6,0xe7,0xe8,0xfe].map (flowCode .nil false [0x5f,·,0x00] (makes := false)) =
    List.replicate 7 false := by decide +kernel
example : [0x3c,0xf0,0xf5].map (flowCode .nil true [0x5f,·,0x00]) = [true,true,true] := by decide +kernel
example : [0x3c,0xf0,0xe6].map (flowCode .nil false [0x00,·] (makes := false)) = [true,true,true] := by decide +kernel
end

/-! ### What a step does to the stack -/

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

/-- What the step of `op` from `e` to a running frame `f` does to the stack. -/
def Moved (op : Opcode) (e f : Evm fork Meter) : Prop :=
  match op with
  | .push _ => ∃ x, f.stack.val = x :: e.stack.val
  | .dup i => ∃ x, e.stack.val[i.val]? = some x ∧ f.stack.val = x :: e.stack.val
  | .swap i => ∃ x y s, e.stack.val = x :: s ∧ s[i.val]? = some y ∧ f.stack.val = y :: s.set i.val x
  | .not => ∃ x s, e.stack.val = x :: s ∧ f.stack.val = (~~~ x) :: s
  | .jump => ∃ d s, e.stack.val = d :: s ∧ f.stack.val = s ∧ f.pc = d.toNat ∧
      isValidJumpDest e.validJumpDestinations f.pc = true
  | .jumpi => ∃ d c s, e.stack.val = d :: c :: s ∧ f.stack.val = s ∧
      (c = 0 ∧ f.pc = e.pc + 1 ∨ c ≠ 0 ∧ f.pc = d.toNat ∧ isValidJumpDest e.validJumpDestinations f.pc = true)
  | .dupn | .swapn | .exchange => True
  | op => ∀ k n, op.stackWords 0 = some (k,n) → ∃ xs, xs.length = n ∧ f.stack.val = xs ++ e.stack.val.drop k

/-- The opcodes whose step can halt a frame without an error of its own. -/
def loud : Opcode → Bool
  | .sstore | .call | .callcode | .delegatecall | .staticcall | .create | .create2 => true
  | _ => false

/-- How a step of `op` ends a frame that was running. -/
def Halted (op : Opcode) (e f : Evm fork Meter) : Prop :=
  op = .stop ∨ op = .«return» ∨ op = .selfdestruct ∨
  (op = .revert ∧ f.error = some .revert ∧ (e.stack.val[1]? = some 0 → f.output = .empty)) ∨
  (loud op = true ∧ f.error ≠ none)

private def Post (P : Evm fork Meter → Prop) (r : Except EvmError (Evm fork Meter)) : Prop :=
  ∀ f, r = .ok f → P f

section
variable {P : Evm fork Meter → Prop} {e : Evm fork Meter}

private theorem Post.pop {k : U256 × Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : ∀ x f, e.stack.val = x :: f.stack.val → f.running = e.running → Post P (k (x,f))) :
    Post P (popWord e >>= k) := by
  rcases e with ⟨p,⟨st,hs⟩,m,cd,j,g,r,msg,o,t,a,u,z⟩
  rcases st with _|⟨y,st⟩
  · intro f bad; cases bad
  · exact h y _ rfl rfl

private theorem Post.charge {n : Nat} {k : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : ∀ f, f.stack.val = e.stack.val → f.running = e.running → Post P (k f)) :
    Post P (chargeGas e n >>= k) := by
  intro f hr
  obtain ⟨g,hg,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨_,-,hg⟩ := bind_ok_iff.mp hg
  cases hg
  refine h _ ?_ ?_ f hr <;> rfl

private theorem Post.grow {n : Nat} {rs} {k : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : ∀ f, f.stack.val = e.stack.val → f.running = e.running → Post P (k f)) :
    Post P (chargeGasAndMemory e n rs >>= k) := by
  intro f hr
  obtain ⟨g,hg,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨_,hc,hg⟩ := bind_ok_iff.mp hg
  obtain ⟨_,-,hc⟩ := bind_ok_iff.mp hc
  cases hc; cases hg
  refine h _ ?_ ?_ f hr <;> rfl

private theorem Post.push {x : U256} {k : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : ∀ f, f.stack.val = x :: e.stack.val → f.running = e.running → Post P (k f)) :
    Post P (pushWord e x >>= k) := by
  intro f hr
  obtain ⟨g,hg,hr⟩ := bind_ok_iff.mp hr
  obtain ⟨q,hq,hg⟩ := bind_ok_iff.mp hg
  unfold Stack.push at hq
  split at hq <;> cases hq
  cases hg
  refine h _ ?_ ?_ f hr <;> rfl

private theorem Post.any {α : Type} {x : Except EvmError α} {k : α → Except EvmError (Evm fork Meter)}
    (h : ∀ a, Post P (k a)) : Post P (x >>= k) := by
  intro f hr
  obtain ⟨a,_,hr⟩ := bind_ok_iff.mp hr
  exact h a f hr

private theorem Post.ok {f : Evm fork Meter} (h : P f) : Post P (.ok f) := by
  intro g eq; cases eq; exact h

private theorem Post.pure {f : Evm fork Meter} (h : P f) : Post P (Pure.pure f) := .ok h

private theorem Post.error {err : EvmError} : Post P (.error err) := by
  intro f h; cases h
end

local macro "follow" : tactic => `(tactic| repeat' first
  | (refine Post.pop fun _ _ _ _ => ?_; dsimp only)
  | refine Post.charge fun _ _ _ => ?_
  | refine Post.grow fun _ _ _ => ?_
  | refine Post.push fun _ _ _ => ?_
  | refine Post.pure ?_
  | refine Post.ok ?_
  | exact Post.error
  | refine Post.any fun _ => ?_
  | split)

private theorem popped_stack {e f : Evm fork Meter} {x : U256} (h : popWord e = .ok (x,f)) :
    e.stack.val = x :: f.stack.val := by
  rcases e with ⟨p,⟨st,hs⟩,m,cd,j,g,r,msg,o,t,a,u,z⟩
  rcases st with _|⟨y,st⟩ <;> cases h
  rfl

private theorem popped_run {e f : Evm fork Meter} {x : U256} (h : popWord e = .ok (x,f)) :
    f.running = e.running := by
  obtain ⟨_,-,h⟩ := bind_ok_iff.mp h; cases h; rfl

private theorem topped_stack {e f : Evm fork Meter} {ts : List Hash32} {n : Nat}
    (h : popTopics e n = .ok (ts,f)) : f.stack.val = e.stack.val.drop n ∧ f.running = e.running := by
  induction n generalizing e ts with
  | zero => cases h; exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨⟨x,g⟩,hx,h⟩ := bind_ok_iff.mp h
    obtain ⟨⟨_,_⟩,ht,h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨st,run⟩ := ih ht
    rcases e with ⟨p,⟨s,hs⟩,m,cd,j,g,r,msg,o,t,a,u,z⟩
    rcases s with _|⟨y,s⟩ <;> cases hx
    exact ⟨st,run⟩

private theorem read_none {m : ByteArray} {a : Nat} :
    memoryReadBytes m a (BitVec.toNat (0 : U256)) = .empty := by
  exact ite_eq_left rfl

/-- What one step of `op` does to a running frame, other than a message. -/
private abbrev Acts (op : Opcode) (e f : Evm fork Meter) : Prop :=
  (f.running = true ∧ Moved op e f) ∨ (f.running = false ∧ Halted op e f)

private theorem acts_jump {e f : Evm fork Meter} (live : e.running = true) (h : jumpStep e = .ok f) :
    f.running = true ∧ Moved .jump e f := by
  obtain ⟨⟨x,e1⟩,h1,h⟩ := bind_ok_iff.mp h
  obtain ⟨e2,h2,h⟩ := bind_ok_iff.mp h
  obtain ⟨_,-,h2⟩ := bind_ok_iff.mp h2
  cases h2
  rcases e with ⟨p,⟨s,hs⟩,m,cd,j,g,r,msg,o,t,a,u,z⟩
  rcases s with _|⟨y,s⟩ <;> cases h1
  dsimp only at h
  split at h <;> cases h
  exact ⟨live,x,s,rfl,rfl,rfl,‹_›⟩

private theorem acts_jumpi {e f : Evm fork Meter} (live : e.running = true) (h : jumpiStep e = .ok f) :
    f.running = true ∧ Moved .jumpi e f := by
  obtain ⟨⟨x,e1⟩,h1,h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨c,e2⟩,h2,h⟩ := bind_ok_iff.mp h
  obtain ⟨e3,h3,h⟩ := bind_ok_iff.mp h
  obtain ⟨_,-,h3⟩ := bind_ok_iff.mp h3
  cases h3
  rcases e with ⟨p,⟨s,hs⟩,m,cd,j,g,r,msg,o,t,a,u,z⟩
  rcases s with _|⟨y,_|⟨w,s⟩⟩ <;> cases h1 <;> cases h2
  dsimp only at h
  split at h
  · cases h
    exact ⟨live,x,c,s,rfl,rfl,.inl ⟨‹_›,rfl⟩⟩
  split at h <;> cases h
  exact ⟨live,x,c,s,rfl,rfl,.inr ⟨‹_›,rfl,‹_›⟩⟩

set_option maxHeartbeats 8000000 in
private theorem acts {op : Opcode} {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {e f : Evm fork Meter}
    (live : e.running = true) (at_ : instruction fork op = some run) (h : run e = .ok f) : Acts op e f := by
  cases jump : leaps op with
  | true =>
    cases op <;> cases jump <;> cases at_
    · exact .inl (acts_jump live h)
    · exact .inl (acts_jumpi live h)
  | false =>
  suffices Post (Acts op e) (run e) from this f h
  clear h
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
        extcodecopyStep,stopStep,returnStep,revertStep,haltWithOutput,bind_assoc,
        returndatacopyStep,balanceStep,extcodesizeStep,extcodehashStep,sloadStep,
        tloadStep,blockhashStep,blobhashStep,dupnStep,swapnStep,exchangeStep,accessAddress,
        accessStorageKey,show fork ≥ .berlin from Late.berlin,↓reduceIte]
      follow
      have live := live
      first
        | exact .inr ⟨rfl,.inl rfl⟩
        | exact .inr ⟨rfl,.inr (.inl rfl)⟩
        | refine .inr ⟨rfl,.inr (.inr (.inr (.inl ⟨rfl,rfl,fun nil => ?_⟩)))⟩
        | refine .inl ⟨by simp only [*,advance,recordAccountRead,recordStorageRead],?_⟩
      all_goals first
        | exact trivial
        | exact fun _ _ eq => by cases eq; exact ⟨[],rfl,by simp only [*,advance,recordAccountRead,recordStorageRead]; rfl⟩
        | exact fun _ _ eq => by cases eq; exact ⟨[_],rfl,by simp only [*,advance,recordAccountRead,recordStorageRead]; rfl⟩
        | exact ⟨_,_,‹_›,by simp only [*,advance]; rfl⟩
        | (rename_i a sa _ b sb _
           exact ⟨_,(show b.stack.val = _ :: a.stack.val from sb).trans (by rw [sa])⟩)
        | (rename_i a sa _ _ _ top b sb _
           exact ⟨_,sa ▸ top,(show b.stack.val = _ by rw [sb,sa])⟩)
        | (rename_i a sa _ _ _ _ _ st _ _ top
           exact ⟨_,_,_,by rw [← sa,st],top,rfl⟩)
        | (rename_i x a sx _ y b sy _ c _ _
           have zero : y = 0 := by rw [sx,sy] at nil; exact Option.some.inj nil
           subst zero
           exact read_none (m := c.memory) (a := x.toNat))
  | true =>
    cases op <;> try contradiction
    case sstore =>
      cases at_
      intro f h
      obtain ⟨_,x,e1,y,e2,hx,hy,_,rest⟩ := sstoreStep_eq_ok h
      have s1 : e.stack.val = x :: e1.stack.val := popped_stack hx
      have s2 : e1.stack.val = y :: e2.stack.val := popped_stack hy
      have read (k) : (recordStorageRead (accessStorageKey e2 e2.message.currentTarget k).2
          e2.message.currentTarget k).stack = e2.stack ∧ (recordStorageRead (accessStorageKey e2 e2.message.currentTarget k).2
          e2.message.currentTarget k).running = e2.running := by
        unfold accessStorageKey; split <;> exact ⟨rfl,rfl⟩
      rcases rest with ⟨e4,e5,t',gas,cost,-,-,rfl⟩ | ⟨err,_,rfl⟩
      · obtain ⟨_,-,gas⟩ := bind_ok_iff.mp gas
        cases gas
        obtain ⟨_,-,cost⟩ := bind_ok_iff.mp cost
        cases cost
        refine .inl ⟨?_,fun _ _ eq => by
          cases eq
          refine ⟨[],rfl,?_⟩
          rw [s1,s2]
          exact congrArg Subtype.val (read x.toBeBytes).1⟩
        exact (read x.toBeBytes).2.trans ((popped_run hy).trans ((popped_run hx).trans live))
      · exact .inr ⟨rfl,.inr (.inr (.inr (.inr ⟨rfl,nofun⟩)))⟩
    case tstore =>
      cases at_.symm.trans (show instruction fork .tstore =
        some (tstoreStep (fork := fork) (Meter := Meter)) by look_up)
      unfold tstoreStep
      follow
      exact .inl ⟨by simp only [*,advance],fun _ _ eq => by cases eq; exact ⟨[],rfl,by simp only [*,advance]; rfl⟩⟩
    case log n =>
      cases at_
      intro f h
      obtain ⟨⟨a,e1⟩,h1,h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨b,e2⟩,h2,h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_,e3⟩,h3,h⟩ := bind_ok_iff.mp h
      obtain ⟨_,h4,h⟩ := bind_ok_iff.mp h
      obtain ⟨_,h4,h5⟩ := bind_ok_iff.mp h4
      obtain ⟨_,-,h4⟩ := bind_ok_iff.mp h4
      cases h4; cases h5
      have s1 := popped_stack h1
      have s2 := popped_stack h2
      obtain ⟨s3,r3⟩ := topped_stack h3
      split at h <;> cases h
      refine .inl ⟨r3.trans ((popped_run h2).trans ((popped_run h1).trans live)),fun k m eq => ?_⟩
      cases eq
      refine ⟨[],rfl,?_⟩
      rw [s1,s2]
      exact s3
    case selfdestruct =>
      cases at_
      intro f h
      unfold selfdestructStep at h
      by_cases early : fork ≥ .glamsterdam ∧ e.message.isStatic = true
      · simp only [early,and_self,↓reduceIte] at h; cases h
      simp only [early,↓reduceIte] at h
      obtain ⟨⟨_,_⟩,_,h⟩ := bind_ok_iff.mp h
      obtain ⟨_,-,h⟩ := bind_ok_iff.mp h
      rcases keepReads_eq_ok h with h | ⟨_,rfl⟩
      · obtain ⟨_,_,h⟩ := bind_ok_iff.mp h
        obtain ⟨_,_,h⟩ := bind_ok_iff.mp h
        unfold finishSelfdestruct at h
        split at h
        · cases h
        obtain ⟨_,_,h⟩ := bind_ok_iff.mp h
        cases h
        exact .inr ⟨rfl,.inr (.inr (.inl rfl))⟩
      · exact .inr ⟨rfl,.inr (.inr (.inl rfl))⟩

private theorem sends {op : Opcode} {run : Evm fork Meter → Except EvmError (StepResult fork Meter)}
    (at_ : messageInstruction fork op = some run) : loud op = true ∧
    ((∃ kind, run = callStep kind ∧ ∀ (o : Operands) (x : U256) (e f : Evm fork Meter),
        e.stack.val = o.stack kind → f.stack.val = x :: o.rest → Moved op e f) ∨
      ∃ two, run = createStep two ∧ ∀ (o : Making) (x : U256) (e f : Evm fork Meter),
        e.stack.val = o.stack → o.salt.isSome = two → f.stack.val = x :: o.rest → Moved op e f) := by
  cases op <;> try cases at_
  all_goals
    try
      simp only [messageInstruction,callInstruction,callInstructionFor,createInstruction,
        show Fork.homestead ≤ fork from Late.homestead,Late.byzantium,Late.constantinople,ite_true] at at_
      cases at_
    refine ⟨rfl,?_⟩
    first
      | exact .inl ⟨_,rfl,fun o x e f he hf => fun _ _ eq => by cases eq; exact ⟨[x],rfl,by rw [he,hf]; rfl⟩⟩
      | (refine .inr ⟨_,rfl,fun o x e f he salt hf => fun _ _ eq => ?_⟩
         cases eq
         refine ⟨[x],rfl,?_⟩
         rw [he,hf]
         rcases o with ⟨_,_,_,_|_,_⟩ <;> first | rfl | cases salt)

/-- What any step of a running frame does to the stack, the way back of a
    message included, and how it ends the frame. -/
theorem strides {e : Evm fork Meter} {r : StepResult fork Meter} (live : e.running = true)
    (h : EthLib.Execution.Evm.step fork e = .ok r) (inside : e.pc < e.code.size) :
    ∃ op, EthLib.Execution.Evm.Op.ofByte fork e.code[e.pc] = some op ∧
      (∀ f, r = .next f → (f.running = true ∧ Moved op e f) ∨ (f.running = false ∧ Halted op e f)) ∧
      ∀ c msg k child f, r = .child c msg k → k child = .ok f → f.running = true ∧ Moved op e f := by
  simp only [EthLib.Execution.Evm.step, stepWith, dite_eq_left inside] at h
  split at h
  · cases h
  rename_i op at_op
  refine ⟨op,at_op,?_⟩
  split at h
  · rename_i run at_
    cases hr : run e with
    | error => rw [hr] at h; cases h
    | ok f =>
      rw [hr] at h; cases h
      exact ⟨fun _ eq => (by cases eq; exact acts live at_ hr),fun _ _ _ _ _ eq => no_child eq⟩
  split at h
  · rename_i run at_
    obtain ⟨noisy,⟨kind,rfl,moves⟩ | ⟨two,rfl,moves⟩⟩ := sends at_
    · rcases call_cases h with ⟨f,rfl,held,stop,bad⟩ | ⟨f,o,rfl,why,_⟩ | ⟨c,msg,k,o,rfl,l⟩
      · exact ⟨fun _ eq => (by cases eq; exact .inr ⟨stop,.inr (.inr (.inr (.inr ⟨noisy,bad⟩)))⟩),
          fun _ _ _ _ _ eq => no_child eq⟩
      · have hc := why.after
        simp only [core,Prod.mk.injEq] at hc
        exact ⟨fun _ eq => (by cases eq; exact .inl ⟨hc.2.2.2.1.trans live,moves o _ _ _ why.stack hc.2.1⟩),
          fun _ _ _ _ _ eq => no_child eq⟩
      · refine ⟨fun _ eq => no_child eq.symm,fun _ _ _ _ f eq back => ?_⟩
        cases eq
        obtain ⟨_,rfl⟩ := l.back
        have hc := l.caller
        simp only [core,Prod.mk.injEq] at hc
        have hf := (resumed back).1
        simp only [core,Prod.mk.injEq] at hf
        exact ⟨(hf.2.2.2.1.trans hc.2.2.2.1).trans live,moves o _ _ _ l.stack (hf.2.1.trans (by rw [hc.2.1]))⟩
    · rcases make_cases h with ⟨f,rfl,stop,bad⟩ | ⟨f,o,rfl,why,salt⟩ | ⟨c,msg,k,o,rfl,l,salt⟩
      · exact ⟨fun _ eq => (by cases eq; exact .inr ⟨stop,.inr (.inr (.inr (.inr ⟨noisy,bad⟩)))⟩),
          fun _ _ _ _ _ eq => no_child eq⟩
      · have hc := why.after
        simp only [core,Prod.mk.injEq] at hc
        exact ⟨fun _ eq => (by cases eq; exact .inl ⟨hc.2.2.2.1.trans live,moves o _ _ _ why.stack salt hc.2.1⟩),
          fun _ _ _ _ _ eq => no_child eq⟩
      · refine ⟨fun _ eq => no_child eq.symm,fun _ _ _ _ f eq back => ?_⟩
        cases eq
        obtain ⟨_,rfl⟩ := l.back
        have hc := l.caller
        simp only [core,Prod.mk.injEq] at hc
        have hf := (remade back).1
        simp only [core,Prod.mk.injEq] at hf
        exact ⟨(hf.2.2.2.1.trans hc.2.2.2.1).trans live,moves o _ _ _ l.stack salt (hf.2.1.trans (by rw [hc.2.1]))⟩
  · cases h

/-! ### What the pass knows of a run -/

/-- The stack has the known words on top. -/
def Knows : Known → List U256 → Prop
  | [], _ => True
  | none :: s, st => Knows s st.tail
  | some v :: s, st => st.head?.map BitVec.toNat = some v ∧ Knows s st.tail

private theorem Knows.tail {x : Option Nat} {s : Known} {st : List U256} (h : Knows (x :: s) st) :
    Knows s st.tail := by
  cases x
  · exact h
  · exact h.2

private theorem Knows.cons {x : Option Nat} {s : Known} {y : U256} {st : List U256}
    (top : ∀ v, x = some v → y.toNat = v) (h : Knows s st) : Knows (x :: s) (y :: st) := by
  cases x with
  | none => exact h
  | some v => exact ⟨congrArg some (top v rfl),h⟩

private theorem Knows.drop {s : Known} {st : List U256} (h : Knows s st) (k : Nat) :
    Knows (s.drop k) (st.drop k) := by
  induction k generalizing s st with
  | zero => exact h
  | succ k ih =>
    cases s with
    | nil => exact trivial
    | cons x s =>
      cases st with
      | nil => simpa only [List.drop_nil,List.tail_nil,List.drop_succ_cons] using ih h.tail
      | cons => exact ih h.tail

private theorem Knows.nth {s : Known} {st : List U256} (h : Knows s st) {n v : Nat}
    (eq : Known.nth s n = some v) : st[n]?.map BitVec.toNat = some v := by
  induction n generalizing s st with
  | zero =>
    rcases s with _|⟨_|w,s⟩ <;> cases eq
    rw [← List.head?_eq_getElem?]; exact h.1
  | succ n ih =>
    cases s with
    | nil => cases eq
    | cons x s =>
      have := ih h.tail eq
      cases st with
      | nil => exact this
      | cons => exact this

private theorem Knows.put {s : Known} {st : List U256} (h : Knows s st) {n : Nat} {x : Option Nat} {y : U256}
    (top : ∀ v, x = some v → y.toNat = v) (lt : n < st.length) : Knows (Known.put s n x) (st.set n y) := by
  induction n generalizing s st with
  | zero =>
    rcases st with _|⟨z,st⟩
    · cases lt
    cases s with
    | nil => exact Knows.cons top trivial
    | cons w s => exact Knows.cons top h.tail
  | succ n ih =>
    rcases st with _|⟨z,st⟩
    · cases lt
    have lt := Nat.lt_of_succ_lt_succ lt
    cases s with
    | nil => exact ih (s := []) trivial lt
    | cons w s =>
      refine Knows.cons (fun v eq => ?_) (ih h.tail lt)
      subst eq
      exact Option.some.inj h.1

private theorem is_iff {x : Option Nat} {n : Nat} : Known.is x n = true ↔ x = some n := by
  cases x with
  | none => exact ⟨nofun,nofun⟩
  | some v => exact ⟨fun h => congrArg some (Nat.eq_of_beq_eq_true h),fun h => by cases h; exact Nat.beq_refl _⟩

private theorem Knows.below {a b : Known} {st : List U256} (h : Knows b st) (le : Known.below a b = true) :
    Knows a st := by
  induction a generalizing b st with
  | nil => exact trivial
  | cons x a ih =>
    have rest : Knows (b.drop 1) st.tail := by
      have := h.drop 1
      rwa [List.drop_one (l := st)] at this
    cases x with
    | none => exact ih rest le
    | some v =>
      obtain ⟨top,le⟩ := Bool.and_eq_true_iff.mp le
      exact ⟨by rw [List.head?_eq_getElem?]; exact h.nth (is_iff.mp top),ih rest le⟩

private theorem below_self (a : Known) : Known.below a a = true := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    cases x with
    | none => exact ih
    | some v => exact Bool.and_eq_true_iff.mpr ⟨is_iff.mpr rfl,ih⟩

variable {t : Labels} {size : Nat} {copies makes calls : Bool}

private theorem lands_iff {d : Nat} {s : Known} {doomed : Bool} (h : lands t d (s,doomed) = true) :
    ∃ a, (a,doomed) ∈ (t.get d).getD [] ∧ Known.below a s = true := by
  obtain ⟨⟨a,c⟩,mem,h⟩ := List.any_eq_true.mp h
  obtain ⟨same,le⟩ := Bool.and_eq_true_iff.mp h
  cases eq_of_beq same
  exact ⟨a,mem,le⟩

private theorem lands_self (d : Nat) : ((t.get d).getD []).all (lands t d) = true :=
  List.all_eq_true.mpr fun ⟨a,c⟩ mem => List.any_eq_true.mpr
    ⟨(a,c),mem,Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true c,below_self a⟩⟩

private theorem flows_mem {word : Option Nat} {a : Act} {live next : List Label} {l : Label}
    (ok : flows t size word a live = some next) (mem : l ∈ live) :
    ∃ x, flow t size word a l = some x ∧ ∀ y ∈ x, y ∈ next := by
  induction live generalizing next with
  | nil => cases mem
  | cons m live ih =>
    rw [flows] at ok
    split at ok
    · cases ok
    rename_i x hx
    split at ok
    · cases ok
    rename_i y hy
    cases ok
    cases mem with
    | head => exact ⟨x,hx,fun _ h => List.mem_append_left _ h⟩
    | tail _ mem =>
      obtain ⟨z,hz,sub⟩ := ih hy mem
      exact ⟨z,hz,fun _ h => List.mem_append_right _ (sub _ h)⟩

private theorem pass_skip (l : List Nat) (p n : Nat) (live : List Label)
    (ok : pass t size copies makes calls l p n live = true) :
    pass t size copies makes calls (l.drop n) (p+n) 0 live = true := by
  induction n generalizing l p with
  | zero => exact ok
  | succ n ih =>
    cases l with
    | nil => exact ok
    | cons b l =>
      have := ih l (p+1) ok
      rwa [show p+1+n = p+(n+1) by omega] at this

/-- What the pass has checked behind the byte `b` at `p`. -/
private theorem pass_step {b p : Nat} {l : List Nat} {live : List Label}
    (ok : pass t size copies makes calls (b :: l) p 0 live = true) :
    (b = 0x5b ∧ live.all (lands t p) = true ∧ pass t size copies makes calls l (p+1) 0 ((t.get p).getD []) = true) ∨
    (b ≠ 0x5b ∧ (live = [] ∨ ((b = 0x3c → copies = true) ∧ (b = 0xf0 ∨ b = 0xf5 → makes = true) ∧
        (b = 0xfa → calls = true ∨ live.all opens = true))) ∧
      ∃ next, flows t size (putWord (b :: l)) (act b) live = some next ∧
        pass t size copies makes calls l (p+1) (width b) next = true) := by
  unfold pass at ok
  cases dest : Nat.beq b 0x5b with
  | true =>
    rw [dest] at ok
    exact .inl ⟨Nat.eq_of_beq_eq_true dest,Bool.and_eq_true_iff.mp ok⟩
  | false =>
    rw [dest] at ok
    refine .inr ⟨fun eq => by (rw [eq] at dest; cases dest),?_⟩
    cases live with
    | nil => exact ⟨.inl rfl,[],rfl,ok⟩
    | cons m live =>
      dsimp only [Bool.cond_false] at ok
      obtain ⟨able,ok⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨able,call⟩ := Bool.and_eq_true_iff.mp able
      obtain ⟨copy,make⟩ := Bool.and_eq_true_iff.mp able
      split at ok
      · cases ok
      rename_i next flown
      refine ⟨.inr ⟨fun eq => ?_,fun eq => ?_,fun eq => ?_⟩,next,flown,ok⟩
      · subst eq; exact copy
      · rcases eq with eq | eq <;> subst eq <;> exact make
      · subst eq; exact Bool.or_eq_true_iff.mp call

private theorem pass_any (l : List Nat) (p n : Nat) (live : List Label)
    (ok : pass t size copies makes calls l p n live = true) : pass t size copies true calls l p n live = true := by
  induction l generalizing p n live with
  | nil => exact ok
  | cons b l ih =>
    cases n with
    | succ n => exact ih _ _ _ ok
    | zero =>
      unfold pass at ok ⊢
      cases dest : Nat.beq b 0x5b with
      | true =>
        rw [dest] at ok
        obtain ⟨cover,ok⟩ := Bool.and_eq_true_iff.mp ok
        exact Bool.and_eq_true_iff.mpr ⟨cover,ih _ _ _ ok⟩
      | false =>
        rw [dest] at ok
        cases live with
        | nil => exact ih _ _ _ ok
        | cons m live =>
          dsimp only [Bool.cond_false] at ok ⊢
          obtain ⟨able,ok⟩ := Bool.and_eq_true_iff.mp ok
          obtain ⟨able,call⟩ := Bool.and_eq_true_iff.mp able
          rw [(Bool.and_eq_true_iff.mp able).1,Bool.or_true,Bool.true_and,Bool.true_and,call,Bool.true_and]
          split at ok
          · cases ok
          · exact ih _ _ _ ok

/-- A pass that takes no creation is one that would. -/
theorem flow_any {l : List Nat} (ok : flowCode t copies l makes calls = true) :
    flowCode t copies l (calls := calls) = true := pass_any _ _ _ _ ok

/-- The pass of a front gets to each JUMPDEST in it. -/
private theorem pass_at (l tail : List Nat) (p k d : Nat) (live : List Label)
    (ok : pass t size copies makes calls l p k live = true) (hit : elem d (jumpdests (l ++ tail) p k) = true)
    (inside : d < p + l.length) :
    ∃ n rest, d = p+n ∧ l.drop n = 0x5b :: rest ∧
      pass t size copies makes calls rest (d+1) 0 ((t.get d).getD []) = true := by
  induction l generalizing p k live with
  | nil => exact absurd (dest_ge hit) (Nat.not_le.mpr inside)
  | cons b l ih =>
    have inside : d < p + 1 + l.length := by rw [List.length_cons] at inside; omega
    have next (w : Nat) (live : List Label) (h : pass t size copies makes calls l (p+1) w live = true)
        (hd : elem d (jumpdests (l ++ tail) (p+1) w) = true) :
        ∃ n rest, d = p+n ∧ (b :: l).drop n = 0x5b :: rest ∧
          pass t size copies makes calls rest (d+1) 0 ((t.get d).getD []) = true := by
      obtain ⟨n,rest,eq,hs⟩ := ih _ _ _ h hd inside
      exact ⟨n+1,rest,by omega,hs⟩
    cases k with
    | succ k => exact next k _ ok hit
    | zero =>
      rw [List.cons_append,jumpdests] at hit
      rcases pass_step ok with ⟨dest,_,rest⟩ | ⟨other,_,_,_,rest⟩
      · subst dest
        rw [ite_eq_left rfl,elem] at hit
        split at hit
        · rename_i eq
          subst eq
          exact ⟨0,l,rfl,rfl,rest⟩
        · exact next _ _ rest hit
      · rw [ite_eq_right other] at hit
        exact next _ _ rest hit

/-! ### One step of a run -/

/-- An opcode that only takes words and leaves unknown ones. -/
private def loose : Opcode → Bool
  | .push _ | .dup _ | .swap _ | .not | .jump | .jumpi | .staticcall | .dupn | .swapn | .exchange
  | .stop | .return | .revert | .selfdestruct => false
  | _ => true

private def fits : Act → Opcode → Bool
  | .bad, _ | .push, .push _ | .not, .not | .jump, .jump | .jumpi, .jumpi | .call, .staticcall
  | .revert, .revert | .quit, .stop | .quit, .return | .quit, .selfdestruct => true
  | .dup n, .dup i => n == i.val
  | .swap n, .swap i => n == i.val + 1
  | .plain k puts, op => loose op && op.stackWords 0 == some (k,puts.toNat)
  | _, _ => false

@[irreducible] private def suits (b : Nat) : Bool :=
  (!(Nat.ble 0xe6 b && Nat.ble b 0xe8) || match act b with | .bad => true | _ => false) &&
  (EthLib.Execution.Evm.Op.decode (UInt8.ofNat b)).all fun op => fits (act b) op &&
    (!ends op || stops b) &&
    (!loud op || (Nat.ble 0x5f b && Nat.ble b 0x7f) == false && ((opInstr b).isNone || b == 0xfa))

private theorem all_suit : ∀ i : Fin 256, suits i.val = true := by decide +kernel

private theorem suited {b : UInt8} :
    ((Nat.ble 0xe6 b.toNat && Nat.ble b.toNat 0xe8) = true → act b.toNat = .bad) ∧
    ∀ op, EthLib.Execution.Evm.Op.ofByte fork b = some op → fits (act b.toNat) op = true ∧
      (ends op = true → stops b.toNat = true) ∧ (loud op = true → ∀ l, (decode (b.toNat :: l) = none ∨ b.toNat = 0xfa)) := by
  have all := all_suit ⟨b.toNat,b.toNat_lt⟩
  dsimp only at all
  unfold suits at all
  rw [UInt8.ofNat_toNat] at all
  obtain ⟨new,all⟩ := Bool.and_eq_true_iff.mp all
  refine ⟨fun range => ?_,fun op h => ?_⟩
  · rw [range] at new
    cases eq : act b.toNat <;> rw [eq] at new <;> first | rfl | cases new
  obtain ⟨at_,-⟩ := Option.filter_eq_some_iff.mp h
  rw [at_] at all
  simp only [Option.all_some,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at all
  refine ⟨all.1.1,fun e => all.1.2.resolve_left (by rw [e]; exact nofun),fun noisy l => ?_⟩
  obtain ⟨range,none⟩ := all.2.resolve_left (by rw [noisy]; exact nofun)
  refine none.imp_left fun none => ?_
  have out : ¬ (0x5f ≤ b.toNat ∧ b.toNat ≤ 0x7f) := fun ⟨lo,hi⟩ => by
    rw [Nat.ble_eq_true_of_le lo,Nat.ble_eq_true_of_le hi] at range; cases range
  rw [decode,ite_eq_right out]
  cases eq : opInstr b.toNat with
  | none => rfl
  | some => rw [eq] at none; cases none

private theorem loose_moved {op : Opcode} {e f : Evm fork Meter} (h : loose op = true) (moved : Moved op e f)
    {k n : Nat} (words : op.stackWords 0 = some (k,n)) :
    ∃ xs : List U256, xs.length = n ∧ f.stack.val = xs ++ e.stack.val.drop k := by
  cases op <;> first | exact moved k n words | cases h

private theorem loose_leaps {op : Opcode} (h : loose op = true) : leaps op = false := by
  cases op <;> first | rfl | cases h

/-- A frame of a code with this front, at an instruction where the pass has a
    label that holds of its stack. -/
structure Labelled (t : Labels) (copies makes calls : Bool) (front tail : List Nat) (doomed : Bool)
    (e : Evm fork Meter) : Prop where
  flags : e.validJumpDestinations = validJumpDestinations e.code
  code : bytes e.code = front ++ tail
  here : ∃ live s, pass t front.length copies makes calls (front.drop e.pc) e.pc 0 live = true ∧
    (s,doomed) ∈ live ∧ Knows s e.stack.val

variable {front tail : List Nat} {doomed : Bool} {e f : Evm fork Meter}

theorem Labelled.byte (h : Labelled t copies makes calls front tail doomed e) :
    e.pc < front.length ∧ ∃ hp : e.pc < e.code.size,
      front.drop e.pc = e.code[e.pc].toNat :: front.drop (e.pc+1) := by
  have total : front.length + tail.length = e.code.size := by
    rw [← List.length_append,← h.code,length_bytes]
  have low : e.pc < front.length := by
    refine Decidable.byContradiction fun out => ?_
    obtain ⟨live,s,ok,mem,_⟩ := h.here
    rw [List.drop_eq_nil_of_le (by omega)] at ok
    cases List.isEmpty_iff.mp ok
    cases mem
  have hp : e.pc < e.code.size := by omega
  refine ⟨low,hp,?_⟩
  have get := Osaka.front _ hp
  rw [h.code,List.drop_append_of_le_length (by omega),List.drop_append_of_le_length (by omega),
    List.drop_eq_getElem_cons low,List.cons_append] at get
  rw [List.drop_eq_getElem_cons low,(List.cons.inj get).1]

private theorem Labelled.land (read : flowCode t copies front makes calls = true)
    (flags : f.validJumpDestinations = validJumpDestinations f.code) (code : bytes f.code = front ++ tail)
    (dest : isValidJumpDest f.validJumpDestinations f.pc = true) (inside : f.pc < front.length)
    {s : Known} (lands : lands t f.pc (s,doomed) = true) (knows : Knows s f.stack.val) :
    Labelled t copies makes calls front tail doomed f := by
  rw [flags,← dest_eq,code] at dest
  obtain ⟨n,rest,eq,here,ok⟩ := pass_at front tail 0 0 f.pc _ read dest (by omega)
  rw [Nat.zero_add] at eq
  obtain ⟨a,mem,le⟩ := lands_iff lands
  refine ⟨flags,code,(t.get f.pc).getD [],a,?_,mem,knows.below le⟩
  rw [eq] at ok ⊢
  rw [here]
  unfold pass
  exact Bool.and_eq_true_iff.mpr ⟨lands_self _,ok⟩

private theorem calls_byte {l : List Nat} {b : Nat} (lt : b < 256)
    (dec : decode (b :: l) = some (.staticcall,1)) : b = 0xfa := by
  have table : ∀ i : Fin 256, opInstr i.val = some .staticcall → i.val = 0xfa := by decide +kernel
  rw [decode] at dec
  split at dec
  · split at dec
    · split at dec <;> cases dec
    · cases dec
  · split at dec <;> cases dec
    exact table ⟨b,lt⟩ ‹_›

/-- At a closed call the byte is STATICCALL and the gas `W - 1`. -/
private theorem sealed_byte (hp : e.pc < e.code.size) (h : Sealed e) : e.code[e.pc].toNat = 0xfa := by
  have dec := h.1
  unfold AtCall at dec
  rw [drop_eq,Osaka.front _ hp] at dec
  exact calls_byte e.code[e.pc].toNat_lt dec

private theorem act_call : act 0xfa = .call := by decide +kernel

/-- At a closed call the run is not doomed and the address is 1. A pass
    without `calls` has taken none. -/
theorem Labelled.closed (h : Labelled t copies makes calls front tail doomed e) (shut : Sealed e) :
    calls = true ∧ doomed = false ∧ e.stack.val[1]?.map BitVec.toNat = some 1 := by
  obtain ⟨_,hp,byte⟩ := h.byte
  obtain ⟨live,s,ok,mem,knows⟩ := h.here
  rw [byte,sealed_byte hp shut] at ok
  rcases pass_step ok with ⟨bad,_⟩ | ⟨_,able,next,flown,_⟩
  · cases bad
  obtain ⟨x,hx,_⟩ := flows_mem flown mem
  rw [act_call] at hx
  simp only [flow] at hx
  split at hx
  · cases hx
  rename_i g gas
  have eq := knows.nth gas
  rw [← List.head?_eq_getElem?,shut.2] at eq
  cases eq
  have on : calls = true := by
    rcases able with none | ⟨_,_,able⟩
    · subst none; cases mem
    refine (able rfl).resolve_right fun all => ?_
    have open_ := List.all_eq_true.mp all _ mem
    rw [opens,gas,is_iff.mpr rfl] at open_
    cases open_
  rw [Nat.beq_refl,Bool.cond_true] at hx
  cases able : !doomed && Known.is (Known.nth s 1) 1 with
  | false => rw [able] at hx; cases hx
  | true =>
    obtain ⟨safe,one⟩ := Bool.and_eq_true_iff.mp able
    exact ⟨on,by simpa using safe,knows.nth (is_iff.mp one)⟩

private theorem act_live {word : Option Nat} {a : Act} {l : Label} {x : List Label}
    (h : flow t size word a l = some x) : a ≠ .bad := by
  intro eq; subst eq; cases h

private theorem Labelled.plain (h : Labelled t copies makes calls front tail doomed e) (hp : e.pc < e.code.size) :
    deep fork e.code[e.pc].toNat = false := by
  cases new : deep fork e.code[e.pc].toNat with
  | false => rfl
  | true =>
    have bad := (suited (fork := fork) (b := e.code[e.pc])).1 (Bool.and_eq_true_iff.mp new).1
    obtain ⟨_,_,byte⟩ := h.byte
    obtain ⟨live,s,ok,mem,_⟩ := h.here
    rw [byte] at ok
    rcases pass_step ok with ⟨dest,_⟩ | ⟨_,_,next,flown,_⟩
    · rw [dest] at bad; revert bad; decide +kernel
    · obtain ⟨x,hx,_⟩ := flows_mem flown mem
      exact absurd bad (act_live hx)

private theorem leads_iff {d : Option Nat} {l : Label} (h : leads t size d l = true) :
    ∃ v, d = some v ∧ v < size ∧ lands t v l = true := by
  cases d with
  | none => cases h
  | some v =>
    obtain ⟨lt,h⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨v,rfl,Nat.le_of_ble_eq_true lt,h⟩

/-- Where the label of a run goes in one step: behind the instruction, or to
    a JUMPDEST whose labels in the table cover it. -/
private theorem flow_step {op : Opcode} {word : Option Nat} {a : Act} {s : Known} {next : List Label}
    (fit : fits a op = true) (moved : Moved op e f) (knows : Knows s e.stack.val)
    (ok : flow t size word a (s,doomed) = some next)
    (falls : leaps op = true ∨ f.pc = e.pc + 1 + n) (goes : ends op = true → leaps op = true)
    (none_ : leaps op = true → n = 0)
    (push : ∀ i, op = .push i → ∀ v, word = some v → f.stack.val.head?.map BitVec.toNat = some v) :
    (f.pc = e.pc + 1 + n ∧ (∃ s', (s',doomed) ∈ next ∧ Knows s' f.stack.val) ∧
      (a = .call → e.stack.val.head?.map BitVec.toNat = some (W-1) → f.stack.val.head? = some 0 →
        ∃ s', (s',true) ∈ next ∧ Knows s' f.stack.val)) ∨
    (a ≠ .call ∧ f.pc < size ∧ isValidJumpDest e.validJumpDestinations f.pc = true ∧
      ∃ s', lands t f.pc (s',doomed) = true ∧ Knows s' f.stack.val) := by
  cases a with
  | bad => cases ok
  | plain k puts =>
    obtain ⟨free,words⟩ := Bool.and_eq_true_iff.mp fit
    obtain ⟨xs,len,stack⟩ := loose_moved free moved (eq_of_beq words)
    cases ok
    refine .inl ⟨falls.resolve_left (by rw [loose_leaps free]; exact nofun),⟨_,List.mem_singleton_self _,?_⟩,nofun⟩
    rw [stack]
    cases puts with
    | false => rw [List.length_eq_zero_iff.mp len]; exact knows.drop k
    | true =>
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
      exact Knows.cons nofun (knows.drop k)
  | push =>
    cases op <;> try cases fit
    obtain ⟨x,stack⟩ := moved
    cases ok
    refine .inl ⟨falls.resolve_left nofun,⟨_,List.mem_singleton_self _,?_⟩,nofun⟩
    have top := push _ rfl
    rw [stack] at top ⊢
    exact knows.cons fun v eq => Option.some.inj (top v eq)
  | dup k =>
    cases op <;> try cases fit
    cases eq_of_beq fit
    obtain ⟨x,top,stack⟩ := moved
    cases ok
    refine .inl ⟨falls.resolve_left nofun,⟨_,List.mem_singleton_self _,?_⟩,nofun⟩
    rw [stack]
    refine knows.cons fun v eq => ?_
    have := knows.nth eq
    rw [top] at this
    exact Option.some.inj this
  | swap k =>
    cases op <;> try cases fit
    cases eq_of_beq fit
    obtain ⟨x,y,st,old,top,stack⟩ := moved
    cases ok
    refine .inl ⟨falls.resolve_left nofun,⟨_,List.mem_singleton_self _,?_⟩,nofun⟩
    rw [stack]
    rw [old] at knows
    refine Knows.cons (fun v eq => ?_) (Knows.put (knows.drop 1) (fun v eq => ?_) ?_)
    · have := knows.nth eq
      rw [List.getElem?_cons_succ,top] at this
      exact Option.some.inj this
    · exact Option.some.inj (knows.nth eq)
    · exact (List.getElem?_eq_some_iff.mp top).1
  | not =>
    cases op <;> try cases fit
    obtain ⟨x,st,old,stack⟩ := moved
    cases ok
    refine .inl ⟨falls.resolve_left nofun,⟨_,List.mem_singleton_self _,?_⟩,nofun⟩
    rw [stack]
    rw [old] at knows
    refine Knows.cons (fun v eq => ?_) (knows.drop 1)
    obtain ⟨w,top,rfl⟩ := Option.map_eq_some_iff.mp eq
    have := Option.some.inj (knows.nth top)
    rw [BitVec.toNat_not]
    exact congrArg (W - 1 - ·) this
  | jump =>
    cases op <;> try cases fit
    obtain ⟨d,st,old,stack,pc,dest⟩ := moved
    rw [old] at knows
    simp only [flow] at ok
    cases way : leads t size (Known.nth s 0) (s.drop 1,doomed) with
    | false => rw [way] at ok; cases ok
    | true =>
      obtain ⟨v,top,lt,lands⟩ := leads_iff way
      have : d.toNat = v := Option.some.inj (knows.nth top)
      rw [← this,← pc] at lt lands
      exact .inr ⟨nofun,lt,dest,_,lands,stack ▸ knows.drop 1⟩
  | jumpi =>
    cases op <;> try cases fit
    obtain ⟨d,c,st,old,stack,way⟩ := moved
    rw [old] at knows
    have rest : Knows (s.drop 2) f.stack.val := stack ▸ knows.drop 2
    have cond {v : Nat} (h : Known.nth s 1 = some v) : c.toNat = v := Option.some.inj (knows.nth h)
    simp only [flow] at ok
    cases zero : Known.is (Known.nth s 1) 0 with
    | true =>
      rw [zero] at ok; cases ok
      rcases way with ⟨_,pc⟩ | ⟨bad,_⟩
      · exact .inl ⟨by rw [pc,none_ rfl],⟨_,List.mem_singleton_self _,rest⟩,nofun⟩
      · exact absurd (BitVec.eq_of_toNat_eq (y := 0) (cond (v := 0) (is_iff.mp zero))) bad
    | false =>
      rw [zero,Bool.cond_false] at ok
      cases lead : leads t size (Known.nth s 0) (s.drop 2,doomed) with
      | false => rw [lead] at ok; cases ok
      | true =>
        rw [lead,Bool.cond_true] at ok
        rcases way with ⟨c0,pc⟩ | ⟨_,pc,dest⟩
        · cases known : Known.nth s 1 with
          | some v =>
            have eq : v = 0 := by have := cond known; rw [c0] at this; exact this.symm
            rw [known,eq] at zero
            cases zero
          | none =>
            rw [known] at ok; cases ok
            exact .inl ⟨by rw [pc,none_ rfl],⟨_,List.mem_singleton_self _,rest⟩,nofun⟩
        · obtain ⟨v,top,lt,lands⟩ := leads_iff lead
          have : d.toNat = v := Option.some.inj (knows.nth top)
          rw [← this,← pc] at lt lands
          exact .inr ⟨nofun,lt,dest,_,lands,rest⟩
  | call =>
    cases op <;> try cases fit
    obtain ⟨xs,len,stack⟩ := moved 6 1 rfl
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    have rest := knows.drop 6
    simp only [flow] at ok
    split at ok
    · cases ok
    rename_i g gas
    refine .inl ⟨falls.resolve_left nofun,?_⟩
    rw [stack]
    cases full : Nat.beq g (W-1) with
    | false =>
      rw [full] at ok; cases ok
      refine ⟨⟨_,List.mem_singleton_self _,Knows.cons nofun rest⟩,fun _ shut _ => ?_⟩
      have eq := knows.nth gas
      rw [← List.head?_eq_getElem?,shut] at eq
      cases eq
      rw [Nat.beq_refl] at full; cases full
    | true =>
      rw [full,Bool.cond_true] at ok
      cases able : !doomed && Known.is (Known.nth s 1) 1 with
      | false => rw [able] at ok; cases ok
      | true =>
        rw [able] at ok; cases ok
        cases doomed
        · refine ⟨⟨_,List.mem_cons_self,Knows.cons nofun rest⟩,fun _ _ zero =>
            ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _),Knows.cons (fun v eq => ?_) rest⟩⟩
          cases Option.some.inj zero; cases eq; rfl
        · cases able
  | quit =>
    cases op <;> try cases fit
    all_goals exact absurd (goes rfl) nofun
  | revert =>
    cases op <;> try cases fit
    exact absurd (goes rfl) nofun

/-- The label goes along with a step, the way back of a message included.
    Behind a closed call that answered zero the frame is doomed too. -/
theorem Labelled.next {r : StepResult fork Meter} (read : flowCode t copies front makes calls = true)
    (h : Labelled t copies makes calls front tail doomed e) (live : e.running = true)
    (hs : EthLib.Execution.Evm.step fork e = .ok r)
    (from_ : r = .next f ∨ ∃ c msg k child, r = .child c msg k ∧ k child = .ok f) (on : f.running = true) :
    Labelled t copies makes calls front tail doomed f ∧
      (Sealed e → f.stack.val.head? = some 0 → Labelled t copies makes calls front tail true f) := by
  obtain ⟨low,hp,byte⟩ := h.byte
  obtain ⟨op,at_,nexts,backs⟩ := strides live hs hp
  have moved : Moved op e f := by
    rcases from_ with eq | ⟨_,_,_,_,eq,back⟩
    · exact ((nexts _ eq).resolve_right fun off => by rw [on] at off; cases off.1).2
    · exact (backs _ _ _ _ _ eq back).2
  have plain := h.plain hp
  have walks : Walks e f := by
    have both := step_goes hs fun _ => plain
    rcases from_ with eq | ⟨_,_,_,_,eq,back⟩
    · exact both.1 _ eq on
    · exact both.2 _ _ _ _ _ eq back
  obtain ⟨_,g⟩ := walks
  obtain ⟨_,_,leap⟩ := Walk.byte_eq at_ plain
  obtain ⟨fit,stop,_⟩ := suited.2 op at_
  have flags : f.validJumpDestinations = validJumpDestinations f.code := by rw [g.flags,g.code,h.flags]
  have code : bytes f.code = front ++ tail := by rw [g.code]; exact h.code
  have falls : leaps op = true ∨ f.pc = e.pc + 1 + width e.code[e.pc].toNat :=
    (g.pc on).elim (fun ⟨_,pc⟩ => .inr pc) fun ⟨jump,_⟩ => .inl (leap.trans jump)
  have goes : ends op = true → leaps op = true := fun last =>
    (g.pc on).elim (fun ⟨falls,_⟩ => by rw [stop last] at falls; cases falls) fun ⟨jump,_⟩ => leap.trans jump
  have fall {d : Bool} {next : List Label} (pc : f.pc = e.pc + 1 + width e.code[e.pc].toNat)
      (ok : pass t front.length copies makes calls (front.drop (e.pc+1)) (e.pc+1) (width e.code[e.pc].toNat) next = true)
      {s : Known} (mem : (s,d) ∈ next) (knows : Knows s f.stack.val) :
      Labelled t copies makes calls front tail d f := by
    have := pass_skip _ _ _ _ ok
    rw [List.drop_drop,← pc] at this
    exact ⟨flags,code,next,s,this,mem,knows⟩
  obtain ⟨labels,s,ok,mem,knows⟩ := h.here
  rw [byte] at ok
  rcases pass_step ok with ⟨dest,cover,ok⟩ | ⟨other,_,next,flown,ok⟩
  · have not_ : ¬ Sealed e := fun shut => by rw [sealed_byte hp shut] at dest; cases dest
    rw [dest] at fit leap falls fall
    rw [show act 0x5b = .plain 0 false by decide +kernel] at fit
    obtain ⟨free,words⟩ := Bool.and_eq_true_iff.mp fit
    obtain ⟨xs,len,stack⟩ := loose_moved free moved (eq_of_beq words)
    rw [List.length_eq_zero_iff.mp len] at stack
    obtain ⟨a,mem,le⟩ := lands_iff (List.all_eq_true.mp cover _ mem)
    refine ⟨fall (falls.resolve_left (by rw [loose_leaps free]; exact nofun)) ok mem ?_,fun shut => absurd shut not_⟩
    rw [stack]
    exact knows.below le
  · obtain ⟨x,hx,sub⟩ := flows_mem flown mem
    have none_ : leaps op = true → width e.code[e.pc].toNat = 0 := fun jump => by
      rw [jump,eq_comm,Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at leap
      rcases leap with eq | eq <;> rw [eq] <;> rfl
    have push : ∀ i, op = .push i → ∀ v, putWord (e.code[e.pc].toNat :: front.drop (e.pc+1)) = some v →
        f.stack.val.head?.map BitVec.toNat = some v := fun i _ v eq => by
      rw [← byte] at eq
      obtain ⟨n,dec⟩ := word_append (t := tail) eq
      rw [← List.drop_append_of_le_length (Nat.le_of_lt low),← h.code,← drop_eq] at dec
      obtain ⟨f',eq,head⟩ := push_top dec hs
      rcases from_ with eq' | ⟨_,_,_,_,eq',_⟩
      · cases eq.symm.trans eq'; exact head
      · exact no_child (eq.symm.trans eq')
    rcases flow_step fit moved knows hx falls goes none_ push with
      ⟨pc,⟨s',mem,knows⟩,zero⟩ | ⟨other,lt,dest,s',lands,knows⟩
    · refine ⟨fall pc ok (sub _ mem) knows,fun shut top => ?_⟩
      obtain ⟨s',mem,knows⟩ := zero (by rw [sealed_byte hp shut]; exact act_call) shut.2 top
      exact fall pc ok (sub _ mem) knows
    · refine ⟨.land read flags code (g.flags ▸ dest) lt lands knows,fun shut => absurd ?_ other⟩
      rw [sealed_byte hp shut]; exact act_call

/-- A doomed frame that ends does so in a REVERT without data, or halts. -/
private theorem Labelled.ends (h : Labelled t copies makes calls front tail true e) (live : e.running = true)
    (hs : EthLib.Execution.Evm.step fork e = .ok (.next f)) (off : f.running = false) :
    (f.error = some .revert ∧ f.output = .empty) ∨
    (f.error ≠ none ∧ (decode (Tarn.drop e.pc (bytes e.code)) = none ∨ AtCall e)) := by
  obtain ⟨low,hp,byte⟩ := h.byte
  obtain ⟨op,at_,nexts,_⟩ := strides live hs hp
  obtain ⟨fit,_,noisy⟩ := suited.2 op at_
  have halted : Halted op e f := ((nexts _ rfl).resolve_left fun on => by rw [off] at on; cases on.1).2
  obtain ⟨labels,s,ok,mem,knows⟩ := h.here
  rw [byte] at ok
  have quits (at_ : act e.code[e.pc].toNat = .quit) : False := by
    rcases pass_step ok with ⟨dest,_⟩ | ⟨_,_,next,flown,_⟩
    · rw [dest] at at_; revert at_; decide +kernel
    · obtain ⟨x,hx,_⟩ := flows_mem flown mem
      rw [at_] at hx; cases hx
  have known : act e.code[e.pc].toNat ≠ .bad := by
    rcases pass_step ok with ⟨dest,_⟩ | ⟨_,_,next,flown,_⟩
    · rw [dest]; decide +kernel
    · obtain ⟨x,hx,_⟩ := flows_mem flown mem
      exact act_live hx
  have last (stop : op = .stop ∨ op = .return ∨ op = .selfdestruct) : False := by
    refine quits ?_
    rcases stop with rfl | rfl | rfl <;> cases eq : act e.code[e.pc].toNat <;> rw [eq] at fit <;>
      first | rfl | exact absurd eq known | cases fit
  rcases halted with stop | stop | stop | ⟨rfl,err,out⟩ | ⟨loud,err⟩
  · exact (last (.inl stop)).elim
  · exact (last (.inr (.inl stop))).elim
  · exact (last (.inr (.inr stop))).elim
  · refine .inl ⟨err,out ?_⟩
    have at_ : act e.code[e.pc].toNat = .revert := by
      cases eq : act e.code[e.pc].toNat <;> rw [eq] at fit <;>
        first | rfl | exact absurd eq known | cases fit
    rcases pass_step ok with ⟨dest,_⟩ | ⟨_,_,next,flown,_⟩
    · rw [dest] at at_; exact absurd at_ (by decide +kernel)
    obtain ⟨x,hx,_⟩ := flows_mem flown mem
    rw [at_] at hx
    simp only [flow,Bool.true_and] at hx
    cases zero : Known.is (Known.nth s 1) 0 with
    | false => rw [zero] at hx; cases hx
    | true =>
      obtain ⟨y,hy,eq⟩ := Option.map_eq_some_iff.mp (knows.nth (is_iff.mp zero))
      rw [hy,BitVec.eq_of_toNat_eq (y := 0) eq]
  · refine .inr ⟨err,?_⟩
    have dec : Tarn.drop e.pc (bytes e.code) = e.code[e.pc].toNat :: (bytes e.code).drop (e.pc+1) := by
      rw [drop_eq,Osaka.front _ hp]
    unfold AtCall
    rw [dec]
    refine (noisy loud _).imp_right fun eq => ?_
    rw [eq]; rfl

theorem Labelled.copy_ok (h : Labelled t copies makes calls front tail doomed e) {n : Nat}
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = some (.extcodecopy,n)) : copies = true := by
  obtain ⟨_,hp,byte⟩ := h.byte
  obtain ⟨live,s,ok,mem,_⟩ := h.here
  rw [drop_eq,Osaka.front _ hp] at dec
  have at_ : e.code[e.pc].toNat = 0x3c := by
    have table : ∀ i : Fin 256, opInstr i.val = some .extcodecopy → i.val = 0x3c := by decide +kernel
    rw [decode] at dec
    split at dec
    · split at dec
      · split at dec <;> cases dec
      · cases dec
    · split at dec <;> cases dec
      exact table ⟨_,e.code[e.pc].toNat_lt⟩ ‹_›
  rw [byte] at ok
  rcases pass_step ok with ⟨bad,_⟩ | ⟨_,none | able,_⟩
  · rw [at_] at bad; cases bad
  · subst none; cases mem
  · exact able.1 at_

theorem Labelled.make_ok (h : Labelled t copies makes calls front tail doomed e)
    (at_ : Fetches e .create ∨ Fetches e .create2) : makes = true := by
  obtain ⟨_,hp,byte⟩ := h.byte
  obtain ⟨live,s,ok,mem,_⟩ := h.here
  have make : e.code[e.pc].toNat = 0xf0 ∨ e.code[e.pc].toNat = 0xf5 := by
    have table : ∀ i : Fin 256, EVM.opcode i.val = some .create ∨ EVM.opcode i.val = some .create2 →
      i.val = 0xf0 ∨ i.val = 0xf5 := by decide +kernel
    refine table ⟨_,e.code[e.pc].toNat_lt⟩ ?_
    unfold Fetches EVM.fetch at at_
    rw [Osaka.front _ hp,EVM.decode] at at_
    split at at_
    · dsimp only at at_
      split at at_ <;> rcases at_ with bad | bad <;> cases bad
    · cases eq : EVM.opcode e.code[e.pc].toNat <;> rw [eq] at at_ <;> rcases at_ with one | one <;> cases one <;>
        first | exact .inl rfl | exact .inr rfl
  rw [byte] at ok
  rcases pass_step ok with ⟨bad,_⟩ | ⟨_,none | able,_⟩
  · rcases make with eq | eq <;> rw [eq] at bad <;> cases bad
  · subst none; cases mem
  · exact able.2.1 make

/-- Each step of the frame itself, and each return to it, is paid for. This
    is `Funded` without what `Paid` asks of the closed calls that start no
    callee: here such a call may push zero. -/
def Fuelled (root result : Evm fork Meter) : Prop :=
  ∀ ⦃e⦄, Visit root result e result → e.running = true →
    (∀ err, EthLib.Execution.Evm.step fork e ≠ .error err) ∧
    (∀ ⦃c msg k child err⦄, EthLib.Execution.Evm.step fork e = .ok (.child c msg k) →
      ChildRun c msg child → k child ≠ .error err) ∧
    ∀ f, (decode (Tarn.drop e.pc (bytes e.code)) = none ∨ AtCall e) →
      EthLib.Execution.Evm.step fork e = .ok (.next f) → f.error = none

theorem Funded.fuelled {root result : Evm fork Meter} (h : Funded root result) : Fuelled root result :=
  fun _ vis live => ⟨(h.1 vis live).1,(h.1 vis live).2.1,fun _ => h.2 vis live⟩

/-- A doomed frame does not succeed. If its gas lasts it reverts without data. -/
theorem Labelled.reverts {root z : Evm fork Meter} (read : flowCode t copies front makes calls = true)
    {e : Evm fork Meter} (h : Labelled t copies makes calls front tail true e) (live : e.running = true)
    (run : RunsFrame e z) :
    z.error ≠ none ∧ (Fuelled root z → Visit root z e z → SameOutcome (.reverts []) z) := by
  have next {f : Evm fork Meter} {r : StepResult fork Meter} (hs : EthLib.Execution.Evm.step fork e = .ok r)
      (from_ : r = .next f ∨ ∃ c msg k child, r = .child c msg k ∧ k child = .ok f) (on : f.running = true) :=
    (h.next read live hs from_ on).1
  cases unroll run live with
  | error bad eq =>
    exact ⟨by rw [eq]; exact nofun,fun paid vis => absurd bad ((paid vis live).1 _)⟩
  | resumeError hs body back eq =>
    exact ⟨by rw [eq]; exact nofun,fun paid vis => absurd back ((paid vis live).2.1 hs body)⟩
  | @next f hs tail =>
    have lower : measure f < measure e := step_decreases _ live hs
    cases on : f.running with
    | true =>
      obtain ⟨bad,rest⟩ := reverts (root := root) read (next hs (.inl rfl) on) on tail
      exact ⟨bad,fun paid vis => rest paid (.next vis live hs tail)⟩
    | false =>
      cases stopped tail on
      rcases h.ends live hs on with ⟨err,out⟩ | ⟨bad,at_⟩
      · exact ⟨by rw [err]; exact nofun,fun _ _ =>
          ⟨on,err,by rw [out]; rfl,fun none => by rw [err] at none; cases none⟩⟩
      · exact ⟨bad,fun paid vis => absurd ((paid vis live).2.2 _ at_ hs) bad⟩
  | @child c msg k child f hs body back tail =>
    have lower : measure f < measure e := (step_decreases _ live hs).2 child f body.gas back
    cases on : f.running with
    | true =>
      obtain ⟨bad,rest⟩ := reverts (root := root) read (next hs (.inr ⟨_,_,_,_,rfl,back⟩) on) on tail
      exact ⟨bad,fun paid vis => rest paid (.resume vis live hs body back tail)⟩
    | false =>
      obtain ⟨_,hp,_⟩ := h.byte
      obtain ⟨_,_,_,backs⟩ := strides live hs hp
      rw [(backs _ _ _ _ _ rfl back).1] at on; cases on
termination_by measure e

end Osaka.Tx
