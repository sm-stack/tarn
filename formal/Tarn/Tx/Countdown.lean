/- A checked back edge. The only loop-carried stack word is the runtime
   counter. Each iteration is universally quantified over its frame. -/
import Tarn.Tx.Flow
import Tarn.Proof.WordBounds

namespace Tarn.Tx.DAG
open Kernel
open EVM (ofStock From frame fetch)

structure Loop where
  turn : Flow
  after : Entry

def rebase (n : Nat) : Kernel.Env := {Kernel.noEnv with kept := fun _ => n}

def Loop.iter (a : Loop) (cd : TxCall) : Nat → Own → Run
  | 0 => a.after.run cd
  | n+1 => a.turn.run a.after.nodes cd {} (fun _ => a.iter cd n) (rebase (n+1))

def Loop.run (a : Loop) : Tx (List Nat) := fun cd => a.iter cd (cd.toCall 0)

def border (code : List Nat) (b : Nat) := decide (
  fetch code 0 = some (ofStock (.push 0),1) ∧
  fetch code 1 = some (ofStock .cdload,2) ∧
  fetch code 2 = some (ofStock .jumpdest,3) ∧
  fetch code 3 = some (ofStock (.dup 1),4) ∧
  fetch code 4 = some (ofStock .iszero,5) ∧
  fetch code 5 = some (ofStock (.push (b+7)),8) ∧
  fetch code 8 = some (ofStock .jumpi,9) ∧
  fetch code b = some (ofStock (.push 1),b+2) ∧
  fetch code (b+2) = some (ofStock (.swap 1),b+3) ∧
  fetch code (b+3) = some (ofStock .sub,b+4) ∧
  fetch code (b+4) = some (ofStock (.push 2),b+6) ∧
  fetch code (b+6) = some (ofStock .jump,b+7) ∧
  fetch code (b+7) = some (ofStock .jumpdest,b+8) ∧
  fetch code (b+8) = some (ofStock .pop,b+9) ∧
  isDest code 2 = true ∧ isDest code (b+7) = true)

def Loop.accepts (a : Loop) (w : Witness) (l : Layout) (code : List Nat) (b : Nat) :=
  upper a.after.nodes w && border code b &&
    check a.after.nodes w l code a.turn (cut 9 [.kept 0]) (some (cut b [.kept 0])) &&
    check a.after.nodes w l code a.after.body (cut (b+9) []) none && decide (l.image = 0) &&
    -- Every turn starts with the empty buffer of the frame.
    a.turn.still

private theorem move {cd code own mem pc st pc' st' out}
    (h : EVM.step cd code (frame ⟨pc,st,mem⟩ own []) = .next (frame ⟨pc',st',mem⟩ own []))
    (tail : From cd code (frame ⟨pc',st',mem⟩ own []) out) :
    From cd code (frame ⟨pc,st,mem⟩ own []) out := onward h tail

theorem Loop.verified {a w l code b} (ok : Loop.accepts a w l code b = true) (cd pre) :
    Runs cd pre code (a.run cd pre) := by
  simp only [Loop.accepts,Bool.and_eq_true,border,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨up,h⟩,body⟩,done⟩,size⟩,quiet⟩ := ok
  obtain ⟨p0,p1,p2,p3,p4,p5,p8,h0,h2,h3,h4,h6,h7,h8,d2,de⟩ := h
  have v := upper_ok up
  have full := Extra.full_ret code []
  have start {p s goal} {z : Kernel.Env → Prop} {k} (h : check a.after.nodes w l code p s goal = true) hk e own m hz he hm :
      From cd code (frame m own []) _ := full ▸ check_ok v cd {} size.symm p s goal z k h hk e own m hz he hm
  have header_ok (n : Nat) (lt : n < W) (own : Own) (mem : Nat → Nat) :
      From cd code (frame ⟨2,[n],mem⟩ own []) (a.iter cd n own) := by
    induction n generalizing own mem with
    | zero =>
      refine move (pc' := 3) (st' := [0]) ?_ <|
        move (pc' := 4) (st' := [0,0]) ?_ <|
        move (pc' := 5) (st' := [1,0]) ?_ <|
        move (pc' := 8) (st' := [b+7,1,0]) ?_ <|
        move (pc' := b+7) (st' := [0]) ?_ <|
        move (pc' := b+8) (st' := [0]) ?_ <|
        move (pc' := b+9) (st' := []) ?_ <|
        start (z := fun _ => True) (k := fun _ _ => .halts) done (by simp) Kernel.noEnv
          own ⟨b+9,[],mem⟩ trivial (fun _ => Nat.zero_lt_succ _) ⟨rfl,trivial,memOk_nil' _⟩
      all_goals first
        | exact step_next p2 rfl | exact step_next p3 rfl | exact step_next p4 rfl
        | exact step_next p5 rfl | exact step_next p8 (by simp only [execI,de]; rfl)
        | exact step_next h7 rfl | exact step_next h8 rfl
    | succ n ih =>
      have back : Resume w.low code cd {} (cut b [.kept 0])
          (Reach a.turn.binds fun e => e.kept 0 = n+1) (fun _ => a.iter cd n) := by
        rintro _ s m ⟨e,hz,_,rfl,_⟩ he hm
        rw [full]
        obtain ⟨pc,st,r⟩ := m
        obtain ⟨hp,hs,_⟩ := hm
        change pc = b at hp
        subst pc
        obtain ⟨x,xs,eq,hx,ht⟩ := rel_cons hs
        have ex : x = n+1 := hx.1.trans hz
        cases xs <;> try contradiction
        change st = x :: [] at eq
        subst st x
        have dec : (n+1+W-1)%W = n := by
          rw [show n+1+W-1 = n+W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
        refine move (pc' := b+2) (st' := [1,n+1]) ?_ <|
          move (pc' := b+3) (st' := [n+1,1]) ?_ <|
          move (pc' := b+4) (st' := [n]) ?_ <|
          move (pc' := b+6) (st' := [2,n]) ?_ <|
          move (pc' := 2) (st' := [n]) ?_ (ih (by omega) s r)
        all_goals first
          | exact step_next h0 rfl | exact step_next h2 rfl
          | exact step_next h3 (by simp only [execI,dec]) | exact step_next h4 rfl
          | exact step_next h6 (by simp only [execI,d2]; rfl)
      refine move (pc' := 3) (st' := [n+1]) ?_ <|
        move (pc' := 4) (st' := [n+1,n+1]) ?_ <|
        move (pc' := 5) (st' := [0,n+1]) ?_ <|
        move (pc' := 8) (st' := [b+7,0,n+1]) ?_ <|
        move (pc' := 9) (st' := [n+1]) ?_ <|
        start (z := fun e => e.kept 0 = n+1) (k := fun _ => a.iter cd n) body
          (by rintro d _ ⟨⟩ same; rw [same quiet]; exact back) (rebase (n+1)) own ⟨9,[n+1],mem⟩ rfl (fun _ => Nat.zero_lt_succ _)
          ⟨rfl,⟨⟨rfl,lt⟩,trivial⟩,memOk_nil' _⟩
      all_goals first
        | exact step_next p2 rfl | exact step_next p3 rfl | exact step_next p4 rfl
        | exact step_next p5 rfl | exact step_next p8 rfl
  refine move (pc' := 1) (st' := [0]) ?_ <| move (pc' := 2) (st' := [cd.toCall 0]) ?_
    (header_ok _ (cd.toCall.word_lt 0) pre (fun _ => 0))
  all_goals first
    | exact step_next p0 rfl | exact step_next p1 rfl

end Tarn.Tx.DAG
