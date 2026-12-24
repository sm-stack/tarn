/- A program as a flat list of blocks. A block runs a `Flow` and then leaves
   by its exit to blocks that stand after it in the list, so what a program
   does is a recursion on the list and needs no fuel.

   Each block is checked by itself against what `Info` proposes for its label
   and for the labels that it names. Nothing trusts the proposal. The rules for
   a body are those of `Flow.checkFrom`, and only the exits are new here.

   A label has one entry state, and the return address in shared code is part
   of it. So a region that is called from two places needs a label for each,
   over the same bytes. `Follows` ties a program to the entry of a source. -/
import Tarn.Tx.Flow

namespace Tarn.Tx.DAG
open Kernel

/-- How a block ends. A label is the number of blocks that stand after it. -/
inductive Exit where
  /-- Each path of the body has ended by itself. -/
  | stop
  | goto (to : Nat)
  | branch (cond : Nat) (yes no : Nat)
  /-- Run `region` until it goes back, and then go on at `ret`. -/
  | call (region ret : Nat)
  /-- Leave the region. -/
  | back

/-- The body goes on to the exit where it has a `pass` or a `next`. -/
structure Block where
  body : Flow
  exit : Exit

structure Program where
  nodes : Nodes
  blocks : List Block

/-! ### What a program does -/

def Exit.eval (v : Kernel.Env → Nat → Nat) (below : Nat → Tail → Tail) : Exit → Tail → Tail
  | .stop,_ => fun _ _ => .halts
  | .goto t,k => below t k
  | .branch i a b,k => fun e s => if v e i = 0 then below b k e s else below a k e s
  | .call f r,k => below f (below r k)
  | .back,k => k

/-- From label `n` on. `k` is what follows the region. A label that no block
    has halts, and the checker refuses it. -/
def evalFrom (v : Kernel.Env → Nat → Nat) (cd : TxCall) (ex : Extra) : List Block → Nat → Tail → Tail
  | [],_,_ => fun _ _ => .halts
  | b::bs,n,k =>
    if n = bs.length then b.body.eval v cd ex (b.exit.eval v (evalFrom v cd ex bs) k)
    else evalFrom v cd ex bs n k

/-- A program starts at its first block. -/
def Program.runWith (p : Program) (image args : List Nat) : Tx (List Nat) := fun cd s =>
  evalFrom (value p.nodes cd) cd ⟨[],image,args⟩ p.blocks (p.blocks.length-1) (fun _ _ => .halts) Kernel.noEnv s

/-- A program whose code is all of the account's. -/
def Program.run (p : Program) : Tx (List Nat) := p.runWith [] []

/-- An entry is a program of one block. -/
def Entry.program (a : Entry) : Program := ⟨a.nodes,[⟨a.body,.stop⟩]⟩

theorem Program.of_entry (a : Entry) : a.program.runWith = a.runWith := rfl

/-! ### The check -/

/-- What is proposed for a label. -/
structure Info where
  entry : CState
  /-- Where the body goes on to the exit, if it does. A branch is at its JUMPI. -/
  out : Option CState := none
  /-- Where the region that the block is in goes back to. -/
  goal : Option CState := none
  /-- Nodes below 2^160 at the entry. They come from the tests of branches:
      what a body learns by itself does not pass its exit. -/
  low : List Nat := []
  /-- Nothing from here on reads the return buffer from before. -/
  deaf : Bool := false

/-- The code may go on at label `t` from state `s` with the facts `fs`. The
    label is below `n`, so its block stands after this one. `still` says that
    the return buffer is as it was where this block started. -/
def leads (info : Trie Info) (n : Nat) (goal : Option CState) (still : Bool) (s : CState) (fs : List Nat) (t : Nat) :
    Bool :=
  Nat.blt t n && (info.get t).any fun j =>
    decide (j.entry = s) && decide (j.goal = goal) && (still || j.deaf) && j.low.all (elem · fs)

def Exit.targets : Exit → List Nat
  | .stop | .back => []
  | .goto t => [t]
  | .branch _ a b => [a,b]
  | .call f r => [f,r]

/-- A region may bind words and make calls, and its `Info` does not say which.
    So where a `call` goes on nothing is known of the words and the buffer. -/
def Exit.ok (g : Nodes) (w : Witness) (code : List Nat) (info : Trie Info) (n : Nat) (i : Info) (still : Bool)
    (fs : List Nat) : Exit → Bool
  | .stop => i.out.isNone
  | .goto t => i.out.any fun s => leads info n i.goal still s fs t
  | .branch c a b => i.out.any fun s => (fork g w code s c).any fun (u,v) =>
      leads info n i.goal still u (learn (bare g) 16 true c fs) a &&
      leads info n i.goal still v (learn (bare g) 16 false c fs) b
  | .call f r => i.out.any fun s => (info.get r).any fun j =>
      leads info n (some j.entry) still s fs f && leads info n i.goal false j.entry [] r
  | .back => i.out.isSome && decide (i.out = i.goal)

/-- The block with `n` blocks after it. -/
def blockOk (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (info : Trie Info) (n : Nat) (b : Block) : Bool :=
  (info.get n).any fun i =>
    checkFrom none g w l code b.body i.low i.entry i.out &&
    Exit.ok g w code info n i b.body.still (kept g b.body.binds i.low) b.exit &&
    (!i.deaf || (b.body.deaf && b.exit.targets.all fun t => (info.get t).any (·.deaf)))

/-- Blocks that stand next to each other, the first with label `n-1`. This is
    what one `decide +kernel` checks. -/
def stretchOk (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (info : Trie Info) : List Block → Nat → Bool
  | [],_ => true
  | _::_,0 => false
  | b::bs,n+1 => blockOk g w l code info n b && stretchOk g w l code info bs n

/-- The first block is entered as the code is. -/
def Program.starts (p : Program) (info : Trie Info) : Bool :=
  !p.blocks.isEmpty && (info.get (p.blocks.length-1)).any fun i =>
    decide (i.entry = ⟨0,[],[]⟩) && i.goal.isNone && i.low.isEmpty

/-- For a code with `l.image` bytes of image after it and any words after those. -/
def Program.acceptsWith (p : Program) (w : Witness) (l : Layout) (info : Trie Info) (code : List Nat) : Bool :=
  upper p.nodes w && p.starts info && stretchOk p.nodes w l code info p.blocks p.blocks.length

def Program.accepts (p : Program) (w : Witness) (l : Layout) (info : Trie Info) (code : List Nat) : Bool :=
  decide (l.image = 0) && p.acceptsWith w l info code

/-! ### Soundness -/

variable {g : Nodes} {w : Witness} {l : Layout} {code : List Nat} {info : Trie Info}

/-- Two checks of neighbours are one of both. -/
theorem stretch_join : ∀ {bs : List Block} (m : Nat) {n : Nat}, stretchOk g w l code info (bs.take m) (n+m) = true →
    stretchOk g w l code info (bs.drop m) n = true → stretchOk g w l code info bs (n+m) = true
  | [],_,_,_,_ => rfl
  | _::_,0,_,_,h => h
  | b::bs,m+1,n,h,h' => by
    simp only [List.take_succ_cons,← Nat.add_assoc,stretchOk,Bool.and_eq_true] at h ⊢
    exact ⟨h.1,stretch_join m h.2 h'⟩

/-- One block and then the others. -/
theorem stretch_cons {b : Block} {bs n} (h : blockOk g w l code info n b = true)
    (rest : stretchOk g w l code info bs n = true) : stretchOk g w l code info (b::bs) (n+1) = true := by
  simp only [stretchOk,h,rest,Bool.and_self]

/-- A block whose three checks are declarations of their own. That of the body
    may be in the parts of `Parts`, which lose nothing where they meet. -/
theorem block_of {b : Block} {n i} (at_ : info.get n = some i)
    (body : checkFrom none g w l code b.body i.low i.entry i.out = true)
    (exit : Exit.ok g w code info n i b.body.still (kept g b.body.binds i.low) b.exit = true)
    (quiet : (!i.deaf || (b.body.deaf && b.exit.targets.all fun t => (info.get t).any (·.deaf))) = true) :
    blockOk g w l code info n b = true := by
  simp only [blockOk,at_,Option.any_some,body,exit,quiet,Bool.and_self]

private theorem all_low {cd e} {fs xs : List Nat} (h : xs.all (elem · fs) = true) (lo : Low g cd e fs) :
    Low g cd e xs := by
  have mem {x : Nat} : ∀ {ys : List Nat}, elem x ys = true → x ∈ ys := by
    intro ys
    induction ys with
    | nil => intro h; cases h
    | cons y ys ih =>
      intro h
      unfold elem at h
      split at h
      · subst x; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)
  exact fun i m => lo i (mem (List.all_eq_true.mp h i m))

/-- From a label that is `deaf` the buffer at the start does not matter. -/
theorem deaf_from (v cd) (ex : Extra) (d : List Nat) : ∀ (bs : List Block),
    stretchOk g w l code info bs bs.length = true → ∀ n i k, info.get n = some i → i.deaf = true →
      evalFrom v cd {ex with ret := d} bs n k = evalFrom v cd ex bs n k
  | [],_,_,_,_,_,_ => rfl
  | b::bs,h,n,i,k,hi,quiet => by
    simp only [List.length_cons,stretchOk,Bool.and_eq_true] at h
    have rest := deaf_from v cd ex d bs h.2
    unfold evalFrom
    split
    · rename_i eq
      subst eq
      simp only [blockOk,hi,Option.any_some,Bool.and_eq_true,quiet,Bool.not_true,Bool.false_or,List.all_eq_true,
        Option.any_eq_true] at h
      obtain ⟨⟨_,body,all⟩,_⟩ := h
      have to (t) (m : t ∈ b.exit.targets) (k) : evalFrom v cd {ex with ret := d} bs t k = evalFrom v cd ex bs t k :=
        let ⟨j,hj,q⟩ := all t m; rest t j k hj q
      have same : b.exit.eval v (evalFrom v cd {ex with ret := d} bs) k = b.exit.eval v (evalFrom v cd ex bs) k := by
        cases hx : b.exit <;> rw [hx] at to <;> simp only [Exit.targets,List.mem_cons,List.not_mem_nil,or_false,
          forall_eq_or_imp,forall_eq] at to <;> simp only [Exit.eval,to]
      rw [same]
      exact deaf_eval v cd ex d b.body _ body
    · exact rest n i k hi quiet

/-- The code does from label `n` on what the blocks say, if it does what `k`
    says where the region goes back, whatever is in the return buffer there. -/
def Follows (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (cd : TxCall) (bs : List Block) (n : Nat)
    (i : Info) : Prop :=
  ∀ (ex : Extra) k, ex.image.length = l.image →
    (∀ d t, i.goal = some t → Resume w.low code cd {ex with ret := d} t (fun _ => True) k) →
    Resume w.low code cd ex i.entry (fun e => Low g cd e i.low) (evalFrom (value g cd) cd ex bs n k)

private theorem leads_ok {cd bs} (ok : stretchOk g w l code info bs bs.length = true)
    (ih : ∀ n i, n < bs.length → info.get n = some i → Follows g w l code cd bs n i)
    {ex : Extra} (size : ex.image.length = l.image) {goal still s fs t d k} {z : Kernel.Env → Prop}
    (h : leads info bs.length goal still s fs t = true) (hd : still = true → d = ex.ret)
    (lo : ∀ e, z e → Low g cd e fs)
    (hk : ∀ d u, goal = some u → Resume w.low code cd {ex with ret := d} u (fun _ => True) k) :
    Resume w.low code cd {ex with ret := d} s z (evalFrom (value g cd) cd ex bs t k) := by
  simp only [leads,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨lt,j,hj,⟨⟨rfl,rfl⟩,quiet⟩,all⟩ := h
  have run := (ih t j (Nat.blt_eq.mp lt) hj {ex with ret := d} k size hk).mono fun e hz => all_low all (lo e hz)
  have same : evalFrom (value g cd) cd {ex with ret := d} bs t k = evalFrom (value g cd) cd ex bs t k :=
    (Bool.or_eq_true_iff.mp quiet).elim (fun h => by rw [hd h]) (deaf_from _ cd ex d bs ok t j k hj)
  rwa [same] at run

theorem blocks_ok (v : Valid g w) (cd) : ∀ (bs : List Block), stretchOk g w l code info bs bs.length = true →
    ∀ n i, n < bs.length → info.get n = some i → Follows g w l code cd bs n i
  | [],_,_,_,lt,_ => absurd lt (Nat.not_lt_zero _)
  | b::bs,h,n,i,lt,hi => by
    simp only [List.length_cons,stretchOk,Bool.and_eq_true] at h
    have ih := blocks_ok v cd bs h.2
    intro ex k size hk
    unfold evalFrom
    split
    · rename_i eq
      subst eq
      simp only [blockOk,hi,Option.any_some,Bool.and_eq_true] at h
      obtain ⟨⟨⟨body,exit⟩,_⟩,rest⟩ := h
      refine checkFrom_ok v cd ex size (by simp) b.body i.low i.entry i.out _ _ body (fun _ h => h) fun d s hs st => ?_
      have lo (e) (r : Reach b.body.binds (fun e => Low g cd e i.low) e) : Low g cd e (kept g b.body.binds i.low) :=
        let ⟨_,ha,s⟩ := r; kept_ok ha s
      cases hx : b.exit with
      | stop => rw [hx,Exit.ok,hs] at exit; cases exit
      | goto t =>
        simp only [hx,Exit.ok,hs,Option.any_some] at exit
        exact leads_ok rest ih size exit st lo hk
      | branch c a b =>
        simp only [hx,Exit.ok,hs,Option.any_some,Option.any_eq_true,Bool.and_eq_true] at exit
        obtain ⟨⟨x,y⟩,hf,ha,hb⟩ := exit
        exact fork_ok v hf
          (leads_ok rest ih size ha st (fun e h => learn_ok v.given 16 _ c _ (lo e h.1) (by simp [h.2])) hk)
          (leads_ok rest ih size hb st (fun e h => learn_ok v.given 16 _ c _ (lo e h.1) (by simp [h.2])) hk)
      | call f r =>
        simp only [hx,Exit.ok,hs,Option.any_some,Option.any_eq_true,Bool.and_eq_true] at exit
        obtain ⟨j,_,hf,hr⟩ := exit
        refine leads_ok rest ih size hf st lo fun d u hu => ?_
        cases hu
        exact leads_ok rest ih size hr nofun (fun _ _ => .nil) hk
      | back =>
        simp only [hx,Exit.ok,Bool.and_eq_true,decide_eq_true_eq] at exit
        exact (hk d s (exit.2 ▸ hs)).mono fun _ _ => trivial
    · rename_i ne
      exact ih n i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) ne) hi ex k size hk

/-- The code with any image of the given length and any words after it. -/
theorem Program.runs_of {p : Program} (v : Valid p.nodes w) (start : p.starts info = true)
    (ok : stretchOk p.nodes w l code info p.blocks p.blocks.length = true)
    (image args : List Nat) (size : image.length = l.image) (cd pre) :
    Runs cd pre (code ++ (image ++ args)) (p.runWith image args cd pre) := by
  simp only [starts,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,Option.isNone_iff_eq_none,
    List.isEmpty_iff,Bool.not_eq_true',List.isEmpty_eq_false_iff] at start
  obtain ⟨some,i,hi,⟨entry,goal⟩,low⟩ := start
  exact blocks_ok v cd p.blocks ok _ i (Nat.sub_lt (List.length_pos_iff.mpr some) Nat.one_pos) hi ⟨[],image,args⟩
    (fun _ _ => .halts) size (by simp [goal]) Kernel.noEnv pre ⟨0,[],fun _ => 0⟩ (low ▸ .nil)
    (fun _ => Nat.zero_lt_succ _) (entry ▸ ⟨rfl,trivial,memOk_nil' _⟩)

theorem Program.verifiedWith {p : Program} (h : p.acceptsWith w l info code = true)
    (image args : List Nat) (size : image.length = l.image) (cd pre) :
    Runs cd pre (code ++ (image ++ args)) (p.runWith image args cd pre) := by
  simp only [acceptsWith,Bool.and_eq_true] at h
  exact p.runs_of (upper_ok h.1.1) h.1.2 h.2 image args size cd pre

/-- Whatever the caller, the block and its state, `code` does what `p` says. -/
theorem Program.verified {p : Program} (h : p.accepts w l info code = true) (cd pre) :
    Runs cd pre code (p.run cd pre) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  have run := p.verifiedWith h.2 [] [] h.1.symm cd pre
  rwa [List.append_nil,List.append_nil] at run

/-- `DAG.verified` once more: the check of a whole entry is that of a program
    of one block. -/
theorem Program.verified_entry {a : Entry} (h : DAG.accepts a w l code = true) (cd pre) :
    Runs cd pre code (a.run cd pre) := by
  simp only [DAG.accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  refine Program.verified (p := a.program) (w := w) (l := l) (info := .node (some {entry := ⟨0,[],[]⟩}) .nil .nil) ?_ cd pre
  have body : checkFrom none a.nodes w l code a.body [] ⟨0,[],[]⟩ none = true := h.2
  simp [accepts,acceptsWith,starts,stretchOk,blockOk,Exit.ok,Entry.program,Trie.get,h.1.1,h.1.2,body]

end Tarn.Tx.DAG
