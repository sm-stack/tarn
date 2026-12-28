/- A revert with no data told apart from the end of a code that took all of its
   gas along. Both answer a DELEGATECALL alike, and only the source of a facet
   knows which it was. So a facet that reverts with no data returns one byte,
   and the router reverts then: what the facet did goes with it. Any other
   revert goes through as it is, also one of all that a call answered.

   `mark` puts that into a code after it was proved, where three zeros follow
   each REVERT: the four bytes become a jump to `stub`, which comes after the
   last byte and either reverts or returns the byte. No other instruction moves
   or changes, so where the old code does what a tree says the new one does what
   `Run.Told` makes of it (`Runs.mark`).

   `marks` is the pass over the code that this rests on. It refuses CODECOPY,
   since the two codes differ.

   Proofs and what they are about, in no statement. -/
import Tarn.Tx.Facet

namespace Tarn.Tx

/-- The second tree is that of the first in a facet: with one byte returned in
    place of a revert with no data. The state there is what the facet leaves,
    which the first tree does not say and the router undoes. -/
inductive Run.Told : Run → Run → Prop
  | quiet {d : List Nat} {s : Own} (one : d.length = 1) : Told (.reverts []) (.raw d s)
  | loud {d : List Nat} (some_ : d ≠ []) : Told (.reverts d) (.reverts d)
  | pure (ws : List Nat) (s : Own) : Told (.pure ws s) (.pure ws s)
  | raw (d : List Nat) (s : Own) : Told (.raw d s) (.raw d s)
  | halts : Told .halts .halts
  | destroys (to : Nat) (s : Own) : Told (.destroys to s) (.destroys to s)
  | ask (q : Question) (s : Own) {k k' : q.Answer → Run} (on : ∀ a, Told (k a) (k' a)) : Told (.ask q s k) (.ask q s k')

end Tarn.Tx

namespace Tarn.EVM
open Tx

/-- Called with where the data lies on top of its length. This code is at byte
    `t`. -/
def stub (t : Nat) : List Nat := [
  0x5b,0x81,0x61,(t+10)/256,(t+10)%256,0x57, -- JUMPDEST DUP2 PUSH2 JUMPI
  0x60,1,0x5f,0xf3,                         -- PUSH1 1 PUSH0 RETURN
  0x5b,0xfd]                                -- JUMPDEST REVERT

/-- The new code. `skip` bytes are data of a PUSH, and `win` bytes are left of
    the three after a REVERT. The stub is at byte `256 * hi + lo`. -/
def mark (hi lo : Nat) : List Nat → (skip win : Nat) → List Nat
  | [],_,_ => stub (256*hi+lo)
  | _::r,_,3 => hi :: mark hi lo r 0 2
  | _::r,_,2 => lo :: mark hi lo r 0 1
  | _::r,_,w+1 => 0x56 :: mark hi lo r 0 w
  | a::r,k+1,0 => a :: mark hi lo r k 0
  | a::r,0,0 => cond (Nat.beq a 0xfd) (0x61 :: mark hi lo r 0 3) (a :: mark hi lo r (dataLen a) 0)

/-- Three zeros follow each REVERT, no instruction is cut off and none is
    CODECOPY. -/
def marks : List Nat → (skip win : Nat) → Bool
  | [],k,w => Nat.beq k 0 && Nat.beq w 0
  | a::r,_,w+1 => Nat.beq a 0 && marks r 0 w
  | _::r,k+1,0 => marks r k 0
  | a::r,0,0 => cond (Nat.beq a 0xfd) (marks r 0 3) (!Nat.beq a 0x39 && marks r (dataLen a) 0)

variable {hi lo : Nat}

private theorem marks_skip : ∀ (k : Nat) (r : List Nat), marks r k 0 = true →
    k ≤ r.length ∧ marks (r.drop k) 0 0 = true ∧ mark hi lo r k 0 = r.take k ++ mark hi lo (r.drop k) 0 0
  | 0,_,h => ⟨Nat.zero_le _,h,rfl⟩
  | _+1,[],h => by cases h
  | k+1,_::r,h => by
    obtain ⟨a,b,c⟩ := marks_skip k r h
    exact ⟨Nat.succ_le_succ a,b,by rw [mark,c]; rfl⟩

/-- The pass is at an instruction here, in both codes. -/
private structure Stands (hi lo : Nat) (code new : List Nat) (pc : Nat) : Prop where
  ok : marks (code.drop pc) 0 0 = true
  new_ : new.drop pc = mark hi lo (code.drop pc) 0 0

/-- The data that a PUSH of the new code skips where the old one has zeros. -/
private def under (skip : Nat) : Nat → Nat
  | 0 => skip
  | w+1 => w

private theorem mark_dest : ∀ (code : List Nat) (d skip win : Nat), win ≤ 3 → (win ≠ 0 → skip = 0) →
    marks code skip win = true → isDest code d skip = true →
    isDest (mark hi lo code skip win) d (under skip win) = true ∧
      marks (code.drop d) 0 0 = true ∧ (mark hi lo code skip win).drop d = mark hi lo (code.drop d) 0 0
  | [],_,_,_,_,_,_,h => by cases h
  | a::r,0,skip,win+1,_,_,ok,h => by
    simp only [isDest,Bool.and_eq_true] at h
    simp only [marks,Bool.and_eq_true] at ok
    have := Nat.eq_of_beq_eq_true ok.1
    subst this
    exact absurd h.2 (by decide)
  | a::r,0,skip+1,0,_,_,_,h => by simp only [isDest,Bool.and_eq_true] at h; cases h.1
  | a::r,0,0,0,_,_,ok,h => by
    simp only [isDest,Bool.and_eq_true] at h
    cases eq_of_beq h.2
    exact ⟨rfl,ok,rfl⟩
  | a::r,d+1,skip,win+1,le,z,ok,h => by
    cases z (Nat.succ_ne_zero _)
    simp only [marks,Bool.and_eq_true] at ok
    cases Nat.eq_of_beq_eq_true ok.1
    have on := mark_dest r d 0 win (by omega) (fun _ => rfl) ok.2 h
    match win,le,on with
    | 0,_,on => exact on
    | 1,_,on => exact on
    | 2,_,on => exact on
  | a::r,d+1,skip+1,0,_,_,ok,h => mark_dest r d skip 0 (by decide) (fun n => absurd rfl n) ok h
  | a::r,d+1,0,0,_,_,ok,h => by
    rw [marks] at ok
    rw [mark]
    cases e : Nat.beq a 0xfd <;> rw [e] at ok
    · simp only [Bool.cond_false,Bool.and_eq_true] at ok ⊢
      exact mark_dest r d (dataLen a) 0 (by decide) (fun n => absurd rfl n) ok.2 h
    · cases Nat.eq_of_beq_eq_true e
      exact mark_dest r d 0 3 (by decide) (fun _ => rfl) ok h

private theorem mark_end (j : Nat) : ∀ (code : List Nat) (skip win : Nat), win ≤ 3 → (win ≠ 0 → skip = 0) →
    marks code skip win = true → isDest (mark hi lo code skip win) (j+code.length) (under skip win) = isDest (stub (256*hi+lo)) j ∧
      (mark hi lo code skip win).drop code.length = stub (256*hi+lo)
  | [],skip,win,_,_,ok => by
    simp only [marks,Bool.and_eq_true] at ok
    cases Nat.eq_of_beq_eq_true ok.1
    cases Nat.eq_of_beq_eq_true ok.2
    exact ⟨rfl,rfl⟩
  | a::r,skip,win+1,le,z,ok => by
    cases z (Nat.succ_ne_zero _)
    simp only [marks,Bool.and_eq_true] at ok
    have on := mark_end j r 0 win (by omega) (fun _ => rfl) ok.2
    match win,le,on with
    | 0,_,on => exact on
    | 1,_,on => exact on
    | 2,_,on => exact on
  | a::r,skip+1,0,_,_,ok => mark_end j r skip 0 (by decide) (fun n => absurd rfl n) ok
  | a::r,0,0,_,_,ok => by
    rw [marks] at ok
    rw [mark]
    cases e : Nat.beq a 0xfd <;> rw [e] at ok
    · simp only [Bool.cond_false,Bool.and_eq_true] at ok ⊢
      exact mark_end j r (dataLen a) 0 (by decide) (fun n => absurd rfl n) ok.2
    · exact mark_end j r 0 3 (by decide) (fun _ => rfl) ok

/-! ### Where an instruction leads -/

/-- On to `pc`, or to a JUMPDEST of the code. Only REVERT reverts. -/
private def Action.Leads (code : List Nat) (pc : Nat) (i : Instr) : Action → Prop
  | .next m => m.pc = pc ∨ isDest code m.pc = true
  | .invoke _ _ k => ∀ a, (k a).pc = pc
  | .exit (.ask _ _ k) => ∀ a, (k a).pc = pc
  | .exit (.done (.reverts _)) => i = .revert
  | _ => True

private theorem execute_leads (cd : TxCall) (code : List Nat) (m : State) (pc : Nat) (i : Instr) :
    (execute cd code m pc i).Leads code pc i := by
  obtain ⟨p,stack,mem,own,ret⟩ := m
  cases i
  case extcodecopy =>
    rcases stack with _|⟨a,_|⟨b,_|⟨c,_|⟨d,st⟩⟩⟩⟩ <;> try trivial
    simp only [execute]
    cases cd.chain.codeAt (a%2^160) with
    | nil => exact fun _ => rfl
    | cons b bs => exact .inl rfl
  case staticcall =>
    rcases stack with _|⟨gas,_|⟨a,_|⟨i,_|⟨n,_|⟨o,_|⟨l,st⟩⟩⟩⟩⟩⟩ <;> try trivial
    simp only [execute]
    by_cases big : 2^160 ≤ a
    · simp only [big,ite_true] <;> trivial
    · simp only [big,ite_false]
      by_cases asks : gas ≠ W-1
      · rw [ite_eq_left asks]; exact fun _ => rfl
      · rw [ite_eq_right asks]
        cases Precompile.ofAddr a with
        | some q => dsimp only; cases cd.chain.precompile q (bytesAt mem i n) <;> exact .inl rfl
        | none =>
          dsimp only
          cases cd.chain.codeAt a with
          | nil => trivial
          | cons b bs => exact fun _ => rfl
  -- `split` would enter the function that takes the reply.
  case callcode | delegatecall =>
    rcases stack with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,st⟩⟩⟩⟩⟩⟩⟩ <;> try trivial
    all_goals
      simp only [execute]
      by_cases big : 2^160 ≤ b
      · simp only [big,ite_true] <;> trivial
      · simp only [big,ite_false] <;> first | trivial | exact fun a => by cases a <;> rfl
  case call =>
    rcases stack with _|⟨gas,_|⟨a,_|⟨v,_|⟨i,_|⟨n,_|⟨o,_|⟨l,st⟩⟩⟩⟩⟩⟩⟩ <;> try trivial
    simp only [execute]
    by_cases big : 2^160 ≤ a
    · simp only [big,ite_true] <;> trivial
    · simp only [big,ite_false]
      by_cases paid : cd.static = true ∧ 0 < v
      · simp only [paid,and_self,ite_true] <;> trivial
      · simp only [paid,ite_false] <;> exact fun a => by cases a <;> rfl
  case create | create2 =>
    rcases stack with _|⟨a,_|⟨b,_|⟨c,_|⟨d,st⟩⟩⟩⟩ <;> try trivial
    all_goals
      simp only [execute]
      by_cases halts : cd.static = true ∨ initLimit < c
      · simp only [halts,ite_true] <;> first | trivial | exact fun a => by cases a <;> rfl
      · simp only [halts,ite_false] <;> first | trivial | exact fun a => by cases a <;> rfl
  case dup | swap | jump | jumpi | ret | retcopy | sstore | tstore | log | selfdestruct =>
    rcases stack with _|⟨a,_|⟨b,_|⟨c,_|⟨d,st⟩⟩⟩⟩ <;> first
      | trivial
      | exact .inl rfl
      | (simp only [execute]; repeat' split) <;> first | trivial | exact .inl rfl | exact .inr (by assumption)
  case revert => rcases stack with _|⟨a,_|⟨b,st⟩⟩ <;> first | trivial | rfl
  all_goals first
    | trivial
    | exact .inl rfl
    | exact fun _ => rfl
    | (rcases stack with _|⟨a,_|⟨b,_|⟨c,st⟩⟩⟩ <;> first | trivial | exact .inl rfl | exact fun _ => rfl)

/-- The code itself is read by CODECOPY and the jumps alone. -/
private theorem execute_same (cd : TxCall) (code new : List Nat) (m : State) (pc : Nat) (i : Instr)
    (copy : i ≠ .codecopy) (dest : ∀ d, isDest code d = true → isDest new d = true)
    (goes : execute cd code m pc i ≠ .stuck) : execute cd new m pc i = execute cd code m pc i := by
  obtain ⟨p,stack,mem,own,ret⟩ := m
  cases i
  case codecopy => exact absurd rfl copy
  case jump =>
    rcases stack with _|⟨d,st⟩
    · rfl
    · simp only [execute] at goes ⊢
      by_cases h : isDest code d = true
      · rw [ite_eq_left h,ite_eq_left (dest d h)]
      · rw [ite_eq_right h] at goes; exact absurd rfl goes
  case jumpi =>
    rcases stack with _|⟨d,_|⟨c,st⟩⟩ <;> try rfl
    simp only [execute] at goes ⊢
    by_cases z : c = 0
    · rw [ite_eq_left z,ite_eq_left z]
    · rw [ite_eq_right z] at goes ⊢
      rw [ite_eq_right z]
      by_cases h : isDest code d = true
      · rw [ite_eq_left h,ite_eq_left (dest d h)]
      · rw [ite_eq_right h] at goes; exact absurd rfl goes
  all_goals first
    | rfl
    | (rcases stack with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,st⟩⟩⟩⟩⟩⟩⟩ <;> rfl)

private theorem opcode_only : ∀ op, (opcode op = some .revert → op = 0xfd) ∧ (opcode op = some .codecopy → op = 0x39) := by
  have table : ∀ op : Fin 256, (opcode op = some .revert → op.val = 0xfd) ∧ (opcode op = some .codecopy → op.val = 0x39) := by
    decide +kernel
  intro op
  by_cases big : 256 ≤ op
  · rw [opcode_big op big]; exact ⟨nofun,nofun⟩
  · exact table ⟨op,Nat.lt_of_not_le big⟩

private theorem decode_front {op : Nat} {r r' : List Nat} (same : r.take (dataLen op) = r'.take (dataLen op)) :
    decode (op :: r) = decode (op :: r') := by
  simp only [decode,same]

private theorem decode_size {op n : Nat} {r : List Nat} {i : Instr} (h : decode (op :: r) = some (i,n)) :
    n = dataLen op + 1 ∧ (i = .revert → op = 0xfd) ∧ (i = .codecopy → op = 0x39) := by
  unfold decode at h
  cases p : isPush op <;> simp only [p,ite_true,Bool.false_eq_true,ite_false] at h
  · cases o : opcode op with
    | none => rw [o] at h; cases h
    | some j =>
      rw [o] at h; cases h
      exact ⟨by rw [dataLen,p]; rfl,fun e => (opcode_only op).1 (e ▸ o),fun e => (opcode_only op).2 (e ▸ o)⟩
  · split at h
    · cases h; exact ⟨rfl,nofun,nofun⟩
    · cases h

/-- Any instruction but REVERT is where it was. -/
private theorem Stands.on {code new : List Nat} {pc pc' : Nat} {i : Instr} (at_ : Stands hi lo code new pc)
    (h : fetch code pc = some (i,pc')) (r : i ≠ .revert) :
    fetch new pc = some (i,pc') ∧ i ≠ .codecopy ∧ Stands hi lo code new pc' := by
  obtain ⟨ok,new_⟩ := at_
  unfold EVM.fetch at h ⊢
  rw [new_]
  cases s : code.drop pc with
  | nil => rw [s] at h; cases h
  | cons op rest =>
    rw [s] at h ok new_
    cases d : decode (op :: rest) with
    | none => rw [d] at h; cases h
    | some x =>
      obtain ⟨j,n⟩ := x
      rw [d] at h; cases h
      obtain ⟨rfl,isRevert,isCopy⟩ := decode_size d
      rw [marks] at ok
      rw [mark] at new_ ⊢
      cases e : Nat.beq op 0xfd <;> rw [e] at ok new_
      · simp only [Bool.cond_false,Bool.and_eq_true,Bool.not_eq_true'] at ok new_ ⊢
        obtain ⟨le,on,eq⟩ := marks_skip (hi := hi) (lo := lo) _ rest ok.2
        have front : (mark hi lo rest (dataLen op) 0).take (dataLen op) = rest.take (dataLen op) := by
          rw [eq,List.take_append_of_le_length (by rw [List.length_take]; omega),List.take_take,Nat.min_self]
        refine ⟨by rw [decode_front front,d]; rfl,fun c => ?_,?_,?_⟩
        · cases isCopy c; cases ok.1
        · rw [← List.drop_drop,s,List.drop_succ_cons]; exact on
        · have on (c : List Nat) : c.drop (pc+(dataLen op+1)) = (c.drop pc).drop (dataLen op+1) := (List.drop_drop ..).symm
          rw [on,on,new_,s,List.drop_succ_cons,List.drop_succ_cons,eq]
          exact List.drop_left' (by rw [List.length_take]; omega)
      · cases Nat.eq_of_beq_eq_true e
        exact absurd (Prod.mk.inj (Option.some.inj d)).1.symm r

/-- In place of REVERT there is a jump to the stub. -/
private theorem Stands.jumps {code new : List Nat} {pc pc' : Nat} (at_ : Stands hi lo code new pc)
    (h : fetch code pc = some (.revert,pc')) (small : hi < 256 ∧ lo < 256) :
    fetch new pc = some (.push (256*hi+lo),pc+3) ∧ fetch new (pc+3) = some (.jump,pc+4) := by
  obtain ⟨ok,new_⟩ := at_
  unfold EVM.fetch at h ⊢
  rw [← List.drop_drop,new_]
  cases s : code.drop pc with
  | nil => rw [s] at h; cases h
  | cons op rest =>
    rw [s] at h ok
    cases d : decode (op :: rest) with
    | none => rw [d] at h; cases h
    | some x =>
      obtain ⟨j,n⟩ := x
      rw [d] at h; cases h
      cases (decode_size d).2.1 rfl
      have ok : marks rest 0 3 = true := ok
      match rest,ok with
      | [],ok => cases ok
      | [_],ok => simp [marks] at ok
      | [_,_],ok => simp [marks] at ok
      | a::b::c::r,_ =>
        refine ⟨?_,rfl⟩
        show (decode (0x61 :: hi :: lo :: 0x56 :: mark hi lo r 0 0)).map _ = _
        have two : dataLen 0x61 = 2 := rfl
        have push : isPush 0x61 = true := rfl
        simp only [decode,push,two,ite_true,List.take_succ_cons,List.take_zero,List.length_cons,List.length_nil,List.all_cons,
          List.all_nil,small,decide_true,Bool.and_true,and_self,Option.map_some,beNat]
        congr 3
        all_goals omega

/-- What the stub does. -/
private theorem stub_does (cd : TxCall) {new : List Nat} {t off len : Nat} {st : List Nat} {mem : Nat → Nat} {own : Own} {ret : List Nat}
    (here : new.drop t = stub t) (dest : isDest new (t+10) = true) (small : t + 10 < 65536) :
    ∃ n, segment cd new n ⟨t,off::len::st,mem,own,ret⟩ =
      some (.done (if len = 0 then .raw (bytesAt mem 0 1) own else .reverts (bytesAt mem off len))) := by
  have at_ (j : Nat) : EVM.fetch new (t+j) = (decode ((stub t).drop j)).map fun (i,n) => (i,t+j+n) := by
    rw [EVM.fetch,← List.drop_drop,here]
  have f0 : EVM.fetch new t = some (.jumpdest,t+1) := at_ 0
  have f1 : EVM.fetch new (t+1) = some (.dup 2,t+2) := at_ 1
  have f2 : EVM.fetch new (t+2) = some (.push (t+10),t+5) := by
    refine (at_ 2).trans ?_
    show (decode (0x61 :: (t+10)/256 :: (t+10)%256 :: [0x57,0x60,1,0x5f,0xf3,0x5b,0xfd])).map _ = _
    have two : dataLen 0x61 = 2 := rfl
    have push : isPush 0x61 = true := rfl
    have hi : (t+10)/256 < 256 := by omega
    have lo : (t+10)%256 < 256 := by omega
    simp only [decode,push,two,ite_true,List.take_succ_cons,List.take_zero,List.length_cons,List.length_nil,List.all_cons,
      List.all_nil,hi,lo,decide_true,Bool.and_true,and_self,Option.map_some,beNat]
    congr 3
    all_goals omega
  have f5 : EVM.fetch new (t+5) = some (.jumpi,t+6) := at_ 5
  have f6 : EVM.fetch new (t+6) = some (.push 1,t+8) := at_ 6
  have f8 : EVM.fetch new (t+8) = some (.push 0,t+9) := at_ 8
  have f9 : EVM.fetch new (t+9) = some (.ret,t+10) := at_ 9
  have f10 : EVM.fetch new (t+10) = some (.jumpdest,t+11) := at_ 10
  have f11 : EVM.fetch new (t+11) = some (.revert,t+12) := at_ 11
  refine ⟨8,?_⟩
  by_cases z : len = 0
  · subst z
    simp only [segment,step,f0,f1,f2,f5,f6,f8,f9,execute,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Nat.add_one_sub_one,ite_true]
    rfl
  · simp only [segment,step,f0,f1,f2,f5,f10,f11,execute,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Nat.add_one_sub_one,z,ite_false,dest,ite_true]

/-! ### The whole run -/

/-- Where a stretch of the old code ends, the new one ends from `m` on. -/
private def Ends (cd : TxCall) (hi lo : Nat) (code new : List Nat) (m : State) : Boundary → Prop
  | .ask q s k => (∃ n, segment cd new n m = some (.ask q s k)) ∧ ∀ a, Stands hi lo code new (k a).pc
  | .done (.reverts []) => ∃ n d s, segment cd new n m = some (.done (.raw d s)) ∧ d.length = 1
  | .done r => ∃ n, segment cd new n m = some (.done r)

private theorem Ends.after {cd : TxCall} {code new : List Nat} {m m' : State}
    (go : ∀ n b, segment cd new n m' = some b → ∃ k, segment cd new k m = some b) :
    ∀ {b : Boundary}, Ends cd hi lo code new m' b → Ends cd hi lo code new m b
  | .ask .., ⟨⟨n,h⟩,on⟩ => ⟨go n _ h,on⟩
  | .done (.reverts []), ⟨n,d,s,h,one⟩ => (go n _ h).elim fun k e => ⟨k,d,s,e,one⟩
  | .done (.reverts (_::_)), ⟨n,h⟩ | .done (.pure ..), ⟨n,h⟩ | .done (.raw ..), ⟨n,h⟩ | .done .halts, ⟨n,h⟩ | .done (.destroys ..), ⟨n,h⟩
  | .done (.ask ..), ⟨n,h⟩ => go n _ h

private theorem segment_mark {cd : TxCall} {code new : List Nat} (ok : marks code 0 0 = true) (eq : new = mark hi lo code 0 0)
    (size : code.length = 256*hi+lo) (small : hi < 256 ∧ lo < 256) (room : 256*hi+lo+10 < 65536) :
    ∀ (n : Nat) (m : State) (b : Boundary), Stands hi lo code new m.pc → segment cd code n m = some b → Ends cd hi lo code new m b
  | 0,_,_,_,h => by cases h
  | n+1,m,b,at_,h => by
    have dest (d : Nat) (h : isDest code d = true) : isDest new d = true ∧ Stands hi lo code new d := by
      obtain ⟨a,b,c⟩ := mark_dest (hi := hi) (lo := lo) code d 0 0 (by decide) (fun n => absurd rfl n) ok h
      exact ⟨eq ▸ a,b,eq ▸ c⟩
    unfold segment step at h
    cases f : EVM.fetch code m.pc with
    | none => rw [f] at h; cases h
    | some x =>
      obtain ⟨i,pc⟩ := x
      rw [f] at h
      dsimp only at h
      by_cases r : i = .revert
      · subst r
        obtain ⟨push,jump⟩ := at_.jumps f small
        obtain ⟨p,stack,mem,own,ret⟩ := m
        rcases stack with _|⟨off,_|⟨len,st⟩⟩
        · cases h
        · cases h
        cases h
        obtain ⟨last,stands⟩ := mark_end (hi := hi) (lo := lo) 0 code 0 0 (by decide) (fun n => absurd rfl n) ok
        have inner := (mark_end (hi := hi) (lo := lo) 10 code 0 0 (by decide) (fun n => absurd rfl n) ok).1
        rw [← eq,size] at last stands inner
        have last : isDest new (256*hi+lo) = true := by rw [Nat.zero_add] at last; exact last
        have inner : isDest new (256*hi+lo+10) = true := by rw [Nat.add_comm] at inner; exact inner
        obtain ⟨n',does⟩ := stub_does cd (off := off) (len := len) (st := st) (mem := mem) (own := own) (ret := ret) stands inner room
        have go : segment cd new (n'+2) ⟨p,off::len::st,mem,own,ret⟩ = segment cd new n' ⟨256*hi+lo,off::len::st,mem,own,ret⟩ := by
          rw [segment,step,push]
          dsimp only [execute]
          rw [segment,step,jump]
          simp only [execute,last,ite_true]
        cases len with
        | zero => exact ⟨n'+2,_,_,go.trans does,rfl⟩
        | succ len => exact ⟨n'+2,go.trans does⟩
      · obtain ⟨f',copy,next⟩ := at_.on f r
        have leads := execute_leads cd code m pc i
        have same := execute_same cd code new m pc i copy fun d h => (dest d h).1
        cases s : execute cd code m pc i with
        | stuck => rw [s] at h; cases h
        | next m' =>
          rw [s] at h leads same
          have same := same nofun
          refine Ends.after (m' := m') (fun k b e => ⟨k+1,?_⟩) (segment_mark ok eq size small room n m' b ?_ h)
          · rw [segment,step,f']; dsimp only; rw [same]; exact e
          · rcases leads with e | e
            · rw [e]; exact next
            · exact (dest _ e).2
        | invoke cd' code' k =>
          rw [s] at h leads same
          have same := same nofun
          dsimp only at h
          cases c : closed cd' code' n (start blank) with
          | none => rw [c] at h; cases h
          | some a =>
            rw [c] at h
            refine Ends.after (m' := k a) (fun j b e => ⟨n+j+1,?_⟩) (segment_mark ok eq size small room n (k a) b ?_ h)
            · rw [segment,step,f']; dsimp only; rw [same]; dsimp only
              rw [closed_more n j _ _ _ _ c]
              dsimp only
              rw [Nat.add_comm]
              exact segment_more j n _ _ _ _ e
            · rw [leads a]; exact next
        | exit b' =>
          rw [s] at h leads same
          have same := same nofun
          cases h
          have now : segment cd new 1 m = some b := by rw [segment,step,f']; dsimp only; rw [same]
          match b,leads,now with
          | .ask _ _ k,leads,now => exact ⟨⟨1,now⟩,fun a => by rw [leads a]; exact next⟩
          | .done (.reverts _),leads,_ => exact absurd leads r
          | .done (.pure ..),_,now | .done (.raw ..),_,now | .done .halts,_,now | .done (.destroys ..),_,now
          | .done (.ask ..),_,now => exact ⟨1,now⟩

/-! The tree of the new code has states that that of the old one does not have.
They are what the code leaves, which is the one end that it has. `seek` runs it
to there without `Classical.choice`. -/

private def seek {α : Type} (f : Nat → Option α) (h : ∃ n, (f n).isSome) : {b : α // ∃ n, f n = some b} :=
  let rel (b a : Nat) : Prop := b = a+1 ∧ f a = none
  have start : Acc rel 0 := by
    obtain ⟨n,h⟩ := h
    have down : ∀ k, k ≤ n → Acc rel (n-k) := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨_,fun b ⟨_,no⟩ => by rw [Nat.sub_zero] at no; rw [no] at h; cases h⟩
      | succ k ih => exact fun le => ⟨_,fun b ⟨eq,_⟩ => by rw [eq,show n-(k+1)+1 = n-k by omega]; exact ih (by omega)⟩
    exact Nat.sub_self n ▸ down n (Nat.le_refl _)
  Acc.rec (motive := fun _ _ => {b : α // ∃ n, f n = some b})
    (fun n _ next => match e : f n with
      | some b => ⟨b,n,e⟩
      | none => next (n+1) ⟨rfl,e⟩) start

private theorem segment_one {cd : TxCall} {code : List Nat} {m : State} {n n' : Nat} {b b' : Boundary}
    (h : segment cd code n m = some b) (h' : segment cd code n' m = some b') : b = b' := by
  have one := segment_more n n' _ _ _ _ h
  rw [Nat.add_comm,segment_more n' n _ _ _ _ h'] at one
  exact (Option.some.inj one).symm

private noncomputable def tell {cd : TxCall} {code new : List Nat} (ok : marks code 0 0 = true) (eq : new = EVM.mark hi lo code 0 0)
    (size : code.length = 256*hi+lo) (small : hi < 256 ∧ lo < 256) (room : 256*hi+lo+10 < 65536) :
    ∀ (r : Run) (m : State), Stands hi lo code new m.pc → From cd code m r → {r' : Run // From cd new m r' ∧ r.Told r'}
  | .ask q s f,m,at_,h =>
    have ends : ∃ k, (∃ n, segment cd new n m = some (.ask q s k)) ∧ (∀ a, Stands hi lo code new (k a).pc) ∧ ∀ a, From cd code (k a) (f a) := by
      obtain ⟨n,k,h,next⟩ := h
      exact ⟨k,(segment_mark ok eq size small room n m _ at_ h).1,(segment_mark ok eq size small room n m _ at_ h).2,next⟩
    match seek (fun n => segment cd new n m) (ends.elim fun _ x => x.1.elim fun n h => ⟨n,by rw [h]; rfl⟩) with
    | ⟨.done _,h'⟩ => False.elim (by
        obtain ⟨_,⟨_,h⟩,_⟩ := ends
        obtain ⟨_,h'⟩ := h'
        cases segment_one h h')
    | ⟨.ask q' s' k,h'⟩ =>
      have same : ∃ e : q' = q, s' = s ∧ (∀ a, Stands hi lo code new (k (e ▸ a)).pc) ∧ ∀ a, From cd code (k (e ▸ a)) (f a) := by
        obtain ⟨_,⟨_,h⟩,x⟩ := ends
        obtain ⟨_,h'⟩ := h'
        cases segment_one h h'
        exact ⟨rfl,rfl,x⟩
      have e : q' = q := same.1
      have go (a : q.Answer) := tell ok eq size small room (f a) (k (e ▸ a)) (same.2.2.1 a) (same.2.2.2 a)
      ⟨.ask q s fun a => (go a).1,by
        obtain ⟨n,h'⟩ := h'
        obtain ⟨_,rfl,_⟩ := same
        cases e
        exact ⟨⟨n,k,h',fun a => (go a).2.1⟩,.ask q s' fun a => (go a).2.2⟩⟩
  | .reverts [],m,at_,h =>
    have ends : ∃ n d s, segment cd new n m = some (.done (.raw d s)) ∧ d.length = 1 := by
      obtain ⟨n,h⟩ := h
      exact segment_mark ok eq size small room n m _ at_ h
    match seek (fun n => segment cd new n m) (ends.elim fun n x => ⟨n,by obtain ⟨_,_,h,_⟩ := x; rw [h]; rfl⟩) with
    | ⟨.ask .., h'⟩ => False.elim (by
        obtain ⟨_,_,_,h,_⟩ := ends
        obtain ⟨_,h'⟩ := h'
        cases segment_one h h')
    | ⟨.done r,h'⟩ => ⟨r,by
        obtain ⟨n,d,s,h,one⟩ := ends
        obtain ⟨_,h'⟩ := h'
        cases segment_one h h'
        exact ⟨⟨n,h⟩,.quiet one⟩⟩
  | .reverts (b::d),m,at_,h => ⟨.reverts (b::d),h.elim fun n h => segment_mark ok eq size small room n m _ at_ h,.loud (List.cons_ne_nil b d)⟩
  | .pure ws s,m,at_,h => ⟨.pure ws s,h.elim fun n h => segment_mark ok eq size small room n m _ at_ h,.pure ws s⟩
  | .raw d s,m,at_,h => ⟨.raw d s,h.elim fun n h => segment_mark ok eq size small room n m _ at_ h,.raw d s⟩
  | .halts,m,at_,h => ⟨.halts,h.elim fun n h => segment_mark ok eq size small room n m _ at_ h,.halts⟩
  | .destroys to s,m,at_,h => ⟨.destroys to s,h.elim fun n h => segment_mark ok eq size small room n m _ at_ h,.destroys to s⟩

/-- The new code does what the old one does, and tells of a revert with no
    data. -/
theorem Runs.mark {cd : TxCall} {own : Own} {code : List Nat} {r : Run} (ok : marks code 0 0 = true)
    (size : code.length = 256*hi+lo) (small : hi < 256 ∧ lo < 256) (room : 256*hi+lo+10 < 65536) (h : Runs cd own code r) :
    ∃ r', Runs cd own (EVM.mark hi lo code 0 0) r' ∧ r.Told r' :=
  let x := tell ok rfl size small room r (start own) ⟨ok,rfl⟩ h
  ⟨x.1,x.2⟩

/-- info: 'Tarn.EVM.Runs.mark' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Runs.mark

end Tarn.EVM

/-! ### Behind the router -/

namespace Tarn.Tx
open EVM (Runs RunsBundle Shaped)

/-- Ways that end as a facet may end: not in SELFDESTRUCT, and never with one
    byte returned, which says something else. -/
def Fine : Run → Prop
  | .destroys .. => False
  | .raw d _ => d.length ≠ 1
  | .ask _ _ k => ∀ a, Fine (k a)
  | _ => True

/-- Behind a router that reads what `Told` says, the facet's tree is the
    source's again. -/
private theorem graft_told {own : Own} {next : Reply → Run}
    (failed : ∀ d, d ≠ [] → d.length < W → (∀ b ∈ d, b < 256) → next (.failed d) = .reverts d)
    (halted : next (.failed []) = .halts)
    (quiet : ∀ d st added, d.length = 1 → next (.ok d st added) = .reverts [])
    (ok : ∀ d st added, d.length < W → d.length ≠ 1 → next (.ok d st added) = output (replyBytes d) (own.afterCall st added))
    {t t' : Run} (told : t.Told t') : ∀ {ls : List Log}, own.logs <+: ls → Fine t → Shaped t' → t'.KeepsLogs ls → t'.Graft own next t := by
  induction told with
  | quiet one => intro _ _ _ _ _; exact (quiet _ _ _ one).symm
  | loud some_ => intro _ _ _ shaped _; exact (failed _ some_ shaped.1 shaped.2).symm
  | pure ws s =>
    intro _ before _ ⟨short,small⟩ logs
    have short' : (wordsBytes ws).length < W := by rw [wordsBytes_length]; exact short
    simp only [Run.Graft]
    rw [Kernel.flatMap_wordBytes,ok _ _ _ short' (by rw [wordsBytes_length]; omega),heard (before.trans logs),
      replyBytes_same short' (wordsBytes_lt ws),output_words small]
  | raw d s =>
    intro _ before fine ⟨short,odd,bytes⟩ logs
    simp only [Run.Graft]
    rw [ok _ _ _ short fine,heard (before.trans logs),replyBytes_same short bytes,output,ite_eq_right odd]
  | halts => intro _ _ _ _ _; exact halted.symm
  | destroys => intro _ _ fine; exact fine.elim
  | ask q s on ih => intro _ before fine shaped logs; exact ⟨_,rfl,fun a => ih a (before.trans logs.1) (fine a) (shaped a) (logs.2 a)⟩

/-- A router that sends a call on whole, before a facet that tells of a revert
    with no data: together they do what the facet's source says, on every real
    call. -/
theorem facet_told {cd : TxCall} {pre : Own} {router facet : List Nat} {addr : Nat} {source callee : Run} {next : Reply → Run}
    (real : cd.Padded) (plain : Precompile.ofAddr addr = none)
    (held : cd.chain.codeAt addr = facet) (code : facet ≠ [])
    (enters : Runs cd pre router (.ask (.delegate addr (W-1) (bytesAt cd.data 0 cd.size)) pre next))
    (failed : ∀ d, d ≠ [] → d.length < W → (∀ b ∈ d, b < 256) → next (.failed d) = .reverts d)
    (halted : next (.failed []) = .halts) (fails : ∀ d, (next (.failed d)).Fails)
    (quiet : ∀ d st added, d.length = 1 → next (.ok d st added) = .reverts [])
    (ok : ∀ d st added, d.length < W → d.length ≠ 1 → next (.ok d st added) = output (replyBytes d) (pre.afterCall st added))
    (runs : Runs cd pre facet callee) (told : source.Told callee) (fine : Fine source) : RunsBundle cd pre router source := by
  obtain ⟨n,k,h,on⟩ := enters
  refine .enter n k h plain (held ▸ code) (callee := callee) ?_ (fun a => (on a).enters) fails ?_
  · rw [delegated_self real,held]; exact EVM.From.enters runs
  · exact graft_told failed halted quiet ok told (List.prefix_refl _) fine
      (EVM.From.shaped (m := EVM.start pre) (List.forall_mem_nil _) runs) (From.keepsLogs runs _ (List.prefix_refl _))

/-- info: 'Tarn.Tx.facet_told' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms facet_told

end Tarn.Tx
