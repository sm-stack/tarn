/- A program as a flat list of blocks. A block runs a `Flow` and then leaves
   by its exit to blocks that stand after it in the list, so what a program
   does is a recursion on the list and needs no fuel.

   Each block is checked by itself against what `Info` proposes for its label
   and for the labels that it names. Nothing trusts the proposal. The rules for
   a body are those of `Flow.checkFrom`, and only the exits are new here.

   A region is checked once for all its calls, as `Proof/Call` does it for a
   function of words. Its parameters are words of the environment: the
   arguments, the return address and whatever the caller has on the stack
   below them. A call binds them all at once. How many there are is the depth of
   the stack, so a region has a label for each depth it is called at, over the
   same bytes. `Follows` ties a program to the entry of a source. -/
import Tarn.Tx.Flow

namespace Tarn.Tx.DAG
open Kernel
open EVM (ofStock From frame)

/-- How a block ends. A label is the number of blocks that stand after it. -/
inductive Exit where
  /-- Each path of the body has ended by itself. -/
  | stop
  | goto (to : Nat)
  | branch (cond : Nat) (yes no : Nat)
  /-- Bind words `params` to the values of nodes `args`, as `alias` binds one,
      run `region` until it goes back, and then go on at `ret`. What the region
      bound stays bound. -/
  | call (region ret : Nat) (params args : List Nat)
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

/-- The words that a call binds. -/
def handed (v : Nat → Nat) (xs : List Nat) : List Nat := xs.map fun x => v x % W

def Exit.eval (v : Kernel.Env → Nat → Nat) (below : Nat → Tail → Tail) : Exit → Tail → Tail
  | .stop,_ => fun _ _ => .halts
  | .goto t,k => below t k
  | .branch i a b,k => fun e s => if v e i = 0 then below b k e s else below a k e s
  | .call f r ps xs,k => fun e => below f (below r k) (assign e ps (handed (v e) xs))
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

/-- What is proposed for a label. In a region it is said for every caller: of
    the words `params`, and not of the literals of one call. -/
structure Info where
  entry : CState
  /-- Where the body goes on to the exit, if it does. A branch is at its JUMPI,
      a call and a `back` at their JUMP. -/
  out : Option CState := none
  /-- The stack and the memory where the region that the block is in goes back. -/
  goal : Option (List Tag × List Seg) := none
  /-- The word that has the address where it goes back to. -/
  link : Nat := 0
  /-- At the first label of a region, the words that a call binds. -/
  params : List Nat := []
  /-- In a region, the words that may be bound from here until it goes back. -/
  binds : List Nat := []
  /-- In a region, nothing from here until it goes back writes the return
      buffer. -/
  still : Bool := false
  /-- Nodes below 2^160 at the entry. They come from the tests of branches and
      from those that a body starts with (`Flow.learnt`). -/
  low : List Nat := []
  /-- Nothing from here on reads the return buffer from before. -/
  deaf : Bool := false
  /-- The joins of the body where they are not those of the layout. A layout
      has one for a PC, and a region has another stack there at each depth. -/
  joins : Option (Trie CState) := none

/-- The layout for the body of this label. -/
def Info.layout (i : Info) (l : Layout) : Layout :=
  match i.joins with
  | none => l
  | some js => {l with joins := js}

/-- `j` is of a later label in the same region as `i`, or in none as `i`. -/
def Info.leads (i j : Info) : Bool :=
  decide (j.goal = i.goal) &&
    (i.goal.isNone || (Nat.beq j.link i.link && j.binds.all (elem · i.binds) && (!i.still || j.still)))

/-- What a block of a region binds and does to the return buffer is what its
    `Info` says, and the return address is not bound again. -/
def Info.holds (i : Info) (p : Flow) : Bool :=
  i.goal.isNone || (!elem i.link i.binds && p.binds.all (elem · i.binds) && (!i.still || p.still))

/-- The code may go on at label `t` from state `s` with the facts `fs`. The
    label is below `n`, so its block stands after this one. `still` says that
    the return buffer is as it was where this block started. -/
def leads (info : Trie Info) (n : Nat) (i : Info) (still : Bool) (s : CState) (fs : List Nat) (t : Nat) : Bool :=
  Nat.blt t n && (info.get t).any fun j =>
    decide (j.entry = s) && i.leads j && (still || j.deaf) && j.low.all (elem · fs)

def Exit.targets : Exit → List Nat
  | .stop | .back => []
  | .goto t => [t]
  | .branch _ a b => [a,b]
  | .call f r _ _ => [f,r]

/-- The nodes known to be below 2^160 after a body: those of `fs` and what the
    tests that it starts with say, less those that read a word it binds later.
    What it learns after its first step of another kind does not pass its exit. -/
def Flow.learnt (g : Nodes) : Flow → List Nat → List Nat
  | .require i _ p,fs => p.learnt g (learn (bare g) 16 true i fs)
  | p,fs => kept g p.binds fs

/-! ### Values are words

A call binds the values of its arguments as they are, so they have to be
words. `wordy` of `Loop` says so of each node. -/

/-- Whether a block calls a region. -/
def Exit.calls : Exit → Bool
  | .call .. => true
  | _ => false

/-- What the calls of a program ask of its nodes, once for all of them. -/
def sound (g : Nodes) (bs : List Block) : Bool := bs.all (!·.exit.calls) || g.all wordy

/-! ### A call of a region

The shape is that of `Proof/Call`: `enters` and `returns` are its `callOk`,
`backs` its `retOk`, and `Follows` of the first label is its `FnCode`.

The exit checks the entire stack, including suspended caller words.
Stable stack and memory tags can cross a call without becoming formal
parameters. Each stack depth still has a separate label. -/

/-- No node up to `i` reads one of the words `ids`. -/
def lasts (g : Nodes) (ids : List Nat) (i : Nat) : Bool := below (fun k => !elem k ids) (i+1) (words g 0)

/-- Memory tags that survive the simultaneous assignment of arguments.
    A hidden write must still shadow every earlier store at that address. -/
def acrossCall (g : Nodes) (ps : List Nat) : Tag → Bool
  | .lit _ | .word _ => true
  | .is i | .val i _ => lasts g ps i
  | _ => false

/-- A procedure can use a caller word unchanged, or recover the
    number of a literal pushed by the caller. -/
def retains (g : Nodes) (ps : List Nat) (a b : Tag) : Bool :=
  (decide (a = b) && acrossCall g ps a) || match a,b with
  | .lit c,.is i => decide (c < W ∧ (bare g).node i = some (.num c))
  | .word o,.is i => decide ((bare g).node i = some (.word o))
  | _,_ => false

/-- Every remaining slot receives its declared argument. -/
def seats (g : Nodes) (w : Witness) (ps xs : List Nat) : List Tag → List Tag → Bool
  | [],[] => true
  | a::as,b::bs => (retains w.low ps a b || (ps.zip xs).any (fun (p,x) => decide (b = .is (w.atN p)) &&
      decide ((bare w.low).node (w.atN p) = some (.wvar p)) && operands g w [a] [x])) && seats g w ps xs as bs
  | _,_ => false

/-- A slot where the region goes back, for the caller. It is what the region
    says of it, or the caller's own argument where nothing up to that was bound
    again. An argument that was keeps the name of the parameter. -/
def unseats (g : Nodes) (w : Witness) (ids ps xs : List Nat) : List Tag → List Tag → Bool
  | [],[] => true
  | a::as,b::bs => (decide (b = a) || (ps.zip xs).any fun (p,x) => decide (a = .is (w.atN p)) &&
      decide ((bare w.low).node (w.atN p) = some (.wvar p)) && Nat.blt x g.length && match b with
        | .is r => Nat.beq r (w.atN x) && lasts w.low ids r
        | .lit c => decide ((bare w.low).node (w.atN x) = some (.num c))
        | .word o => decide ((bare w.low).node (w.atN x) = some (.word o))
        | _ => false) && unseats g w ids ps xs as bs
  | _,_ => false

/-- The JUMP to the first label `f` of a region. The parameters are different
    words, the region binds none of them again, and it may keep memory
    independent of the new bindings. `fs` are the nodes known to be below 2^160. -/
def enters (g : Nodes) (w : Witness) (code : List Nat) (f : Info) (ps xs fs : List Nat) (s : CState) : Bool :=
  match s.tags with
  | .lit d :: ts =>
    decide (opcode code s.pc = some (ofStock .jump,s.pc+1) ∧ isDest code d = true ∧ f.entry.pc = d ∧
      (f.entry.mem = [] ∨ f.entry.mem = remember (acrossCall w.low ps) s.mem) ∧ f.params = ps ∧ ps.Nodup ∧ ps.length = xs.length) &&
    ps.all (fun p => !elem p f.binds) &&
    seats g w ps xs ts f.entry.tags &&
    f.low.all fun i => elem i (kept g ps fs) || (ps.zip xs).any fun (p,x) => Nat.beq i p && elem x fs &&
      Nat.blt p g.length && !isTest (bare g) p && decide ((bare w.low).node (w.atN p) = some (.wvar p))
  | _ => false

/-- State `s` is where region `f` goes back to: at the number that is the
    argument for the return address, which has to be a JUMPDEST. -/
def returns (g : Nodes) (w : Witness) (code : List Nat) (f : Info) (ps xs : List Nat) (s : CState) : Bool :=
  isDest code s.pc &&
  (ps.zip xs).any (fun (p,x) => Nat.beq p f.link && Nat.blt x g.length &&
    decide ((bare w.low).node (w.atN x) = some (.num s.pc))) &&
  f.goal.any fun t => decide (s.mem = t.2) && unseats g w (ps ++ f.binds) ps xs t.1 s.tags

/-- The JUMP out of a region, to whatever word `link` is. -/
def backs (w : Witness) (code : List Nat) (link : Nat) (s : CState) (t : List Tag × List Seg) : Bool :=
  match s.tags with
  | .is r :: ts => decide (opcode code s.pc = some (ofStock .jump,s.pc+1) ∧
      (bare w.low).node r = some (.wvar link) ∧ t = (ts,s.mem))
  | _ => false

def Exit.ok (g : Nodes) (w : Witness) (code : List Nat) (info : Trie Info) (n : Nat) (i : Info) (still : Bool)
    (fs : List Nat) : Exit → Bool
  | .stop => i.out.isNone
  | .goto t => i.out.any fun s => leads info n i still s fs t
  | .branch c a b => i.out.any fun s => (fork g w code s c).any fun (u,v) =>
      leads info n i still u (learn (bare g) 16 true c fs) a &&
      leads info n i still v (learn (bare g) 16 false c fs) b
  | .call f r ps xs => i.out.any fun s => (info.get f).any fun j => (info.get r).any fun t =>
      Nat.blt f n && (still || j.deaf) && enters g w code j ps xs fs s && returns g w code j ps xs t.entry &&
      leads info n i (still && j.still) t.entry (kept g (ps ++ j.binds) fs) r &&
      (i.goal.isNone || ((ps ++ j.binds).all (elem · i.binds) && (!i.still || j.still)))
  | .back => i.out.any fun s => i.goal.any (backs w code i.link s)

/-- The block with `n` blocks after it. -/
def blockOk (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (info : Trie Info) (n : Nat) (b : Block) : Bool :=
  (info.get n).any fun i =>
    checkFrom none g w (i.layout l) code b.body i.low i.entry i.out &&
    Exit.ok g w code info n i b.body.still (b.body.learnt g i.low) b.exit &&
    ((!i.deaf || (b.body.deaf && b.exit.targets.all fun t => (info.get t).any (·.deaf))) && i.holds b.body)

/-- Blocks that stand next to each other, the first with label `n-1`. This is
    what one `decide +kernel` checks. -/
def stretchOk (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (info : Trie Info) : List Block → Nat → Bool
  | [],_ => true
  | _::_,0 => false
  | b::bs,n+1 => blockOk g w l code info n b && stretchOk g w l code info bs n

/-- The first block is entered as the code is. -/
def Program.starts (p : Program) (info : Trie Info) : Bool :=
  sound p.nodes p.blocks && !p.blocks.isEmpty && (info.get (p.blocks.length-1)).any fun i =>
    decide (i.entry = ⟨0,[],[]⟩) && i.goal.isNone && i.low.isEmpty

/-- For a code with `l.image` bytes of image after it and the data length it specifies. -/
def Program.acceptsWith (p : Program) (w : Witness) (l : Layout) (info : Trie Info) (code : List Nat) : Bool :=
  upper p.nodes w && p.starts info && stretchOk p.nodes w l code info p.blocks p.blocks.length

def Program.accepts (p : Program) (w : Witness) (l : Layout) (info : Trie Info) (code : List Nat) : Bool :=
  decide (l.image = 0 ∧ FitsData l.data 0) && p.acceptsWith w l info code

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
    (body : checkFrom none g w (i.layout l) code b.body i.low i.entry i.out = true)
    (exit : Exit.ok g w code info n i b.body.still (b.body.learnt g i.low) b.exit = true)
    (quiet : ((!i.deaf || (b.body.deaf && b.exit.targets.all fun t => (info.get t).any (·.deaf))) &&
      i.holds b.body) = true) :
    blockOk g w l code info n b = true := by
  simp only [blockOk,at_,Option.any_some,body,exit,quiet,Bool.and_self]

private theorem elem_iff {x : Nat} : ∀ {ys : List Nat}, elem x ys = true ↔ x ∈ ys
  | [] => by simp [elem]
  | y::ys => by
    have ih := @elem_iff x ys
    unfold elem
    split
    · subst x; simp
    · rename_i ne; simp [ih,Ne.symm ne]

private theorem all_mem {xs ys : List Nat} (h : xs.all (elem · ys) = true) : ∀ j ∈ xs, j ∈ ys :=
  fun j m => elem_iff.mp (List.all_eq_true.mp h j m)

private theorem all_low {cd e} {fs xs : List Nat} (h : xs.all (elem · fs) = true) (lo : Low g cd e fs) :
    Low g cd e xs := ⟨fun i m => lo.small i (all_mem h i m),fun i m => lo.tests i (all_mem h i m)⟩

/-- The code does from label `n` on what the blocks say. In a region that
    is said for every address `r` that word `link` may be, if the code does what
    `k` says from there, whatever is in the return buffer unless `still`. -/
def Follows (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (cd : TxCall) (bs : List Block) (n : Nat)
    (i : Info) : Prop :=
  ∀ (ex : Extra) k r (z : Kernel.Env → Prop), ex.image.length = l.image → FitsData l.data ex.args.length → (∀ e, z e → Low g cd e i.low) →
    (i.goal.isSome = true → isDest code r = true ∧ ∀ e, z e → e.word i.link = r) →
    (∀ d t, i.goal = some t → (i.still = true → d = ex.ret) →
      Resume w.low code cd {ex with ret := d} ⟨r,t.1,t.2⟩ (Reach i.binds z) k) →
    Resume w.low code cd ex i.entry z (evalFrom (value g cd) cd ex bs n k)

/-- Local blocks use the ordinary checker. A returning procedure may
    instead supply its own proof at this label. Its proof must accept
    every continuation allowed by the same stack and memory interface. -/
inductive Checked (g : Nodes) (w : Witness) (l : Layout) (code : List Nat)
    (info : Trie Info) (cd : TxCall) : List Block → Prop where
  | nil : Checked g w l code info cd []
  | cons {b : Block} {bs : List Block} (head : blockOk g w l code info bs.length b = true)
      (tail : Checked g w l code info cd bs) : Checked g w l code info cd (b::bs)
  | procedure {p : Flow} {bs : List Block} (quiet : p.deaf = true)
      (body : ∀ i, info.get bs.length = some i →
        Follows g w l code cd (⟨p,.back⟩::bs) bs.length i)
      (tail : Checked g w l code info cd bs) : Checked g w l code info cd (⟨p,.back⟩::bs)

namespace Checked

variable {cd : TxCall} {b : Block} {bs : List Block}

theorem localBlocks (ok : stretchOk g w l code info bs bs.length = true) :
    Checked g w l code info cd bs := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    simp only [List.length_cons,stretchOk,Bool.and_eq_true] at ok
    exact .cons ok.1 (ih ok.2)

theorem tail (h : Checked g w l code info cd (b::bs)) : Checked g w l code info cd bs := by
  cases h <;> assumption

private theorem head (h : Checked g w l code info cd (b::bs)) {i : Info}
    (hi : info.get bs.length = some i) :
    blockOk g w l code info bs.length b = true ∨ Follows g w l code cd (b::bs) bs.length i := by
  cases h with
  | cons ok _ => exact .inl ok
  | procedure _ proof _ => exact .inr (proof i hi)

private theorem silent (h : Checked g w l code info cd (b::bs)) {i : Info}
    (hi : info.get bs.length = some i) (quiet : i.deaf = true) :
    b.body.deaf = true ∧ ∀ t ∈ b.exit.targets, ∃ j, info.get t = some j ∧ j.deaf = true := by
  cases h with
  | cons ok _ =>
    simp only [blockOk,hi,Option.any_some,Bool.and_eq_true,quiet,Bool.not_true,Bool.false_or,List.all_eq_true,
      Option.any_eq_true] at ok
    exact ok.2.1
  | procedure deaf _ _ => exact ⟨deaf,by simp [Exit.targets]⟩

end Checked

/-- From a label that is `deaf` the buffer at the start does not matter. -/
theorem deaf_from (v cd) (ex : Extra) (d : List Nat) : ∀ (bs : List Block),
    Checked g w l code info cd bs → ∀ n i k, info.get n = some i → i.deaf = true →
      evalFrom v cd {ex with ret := d} bs n k = evalFrom v cd ex bs n k
  | [],_,_,_,_,_,_ => rfl
  | b::bs,h,n,i,k,hi,quiet => by
    have rest := deaf_from v cd ex d bs h.tail
    unfold evalFrom
    split
    · rename_i eq
      subst eq
      obtain ⟨body,all⟩ := h.silent hi quiet
      have to (t) (m : t ∈ b.exit.targets) (k) : evalFrom v cd {ex with ret := d} bs t k = evalFrom v cd ex bs t k :=
        let ⟨j,hj,q⟩ := all t m; rest t j k hj q
      have same : b.exit.eval v (evalFrom v cd {ex with ret := d} bs) k = b.exit.eval v (evalFrom v cd ex bs) k := by
        cases hx : b.exit <;> rw [hx] at to <;> simp only [Exit.targets,List.mem_cons,List.not_mem_nil,or_false,
          forall_eq_or_imp,forall_eq] at to <;> simp only [Exit.eval,to]
      rw [same]
      exact deaf_eval v cd ex d b.body _ body
    · exact rest n i k hi quiet

private theorem lasts_ok {ids i cd e e'} (h : lasts g ids i = true) (s : Same ids e e') :
    value g cd e' i = value g cd e i := by
  rw [lasts,below_words (q := avoids ids) (fun nd => by cases nd <;> rfl)] at h
  exact steady h (Nat.lt_succ_self i) s

private theorem stableTag {ids e e' t x} {cd : TxCall} (same : Same ids e e')
    (keep : acrossCall g ids t = true) (hx : TagOk P cd.toCall noLoops e g t x) :
    TagOk P cd.toCall noLoops e' g t x := by
  cases t <;> try contradiction
  · exact hx
  · exact ⟨hx.1.trans (lasts_ok (cd := cd) keep same).symm,hx.2⟩
  · exact ⟨hx.1.trans (lasts_ok (cd := cd) keep same).symm,hx.2⟩
  · exact hx

theorem acrossCall_ok {ids cd e e' ws mem} (same : Same ids e e')
    (h : Holding g cd e ws mem) : Holding g cd e' (remember (acrossCall g ids) ws) mem := by
  exact remember_ok (fun _ _ => stableTag (cd := cd) same) h

/-- The parameters in the slots of the region have the values of the arguments. -/
private theorem seats_ok {ps xs cd e e'} (v : Valid g w) (he : Bounded e) (he' : Bounded e')
    (same : Same ps e e') (is : ∀ p ∈ ps.zip xs, e'.word p.1 = value g cd e p.2) :
    ∀ {as bs st}, seats g w ps xs as bs = true → Stack w.low cd e as st → Stack w.low cd e' bs st
  | [],[],st,_,h => by cases st <;> first | trivial | contradiction
  | [],_::_,_,h,_ | _::_,[],_,h,_ => by cases h
  | a::as,b::bs,st,h,hs => by
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨x,r,rfl,hx,ht⟩ := rel_cons hs
    refine ⟨?_,seats_ok v he he' same is h2 ht⟩
    rcases Bool.or_eq_true_iff.mp h1 with stable|h1
    · unfold retains at stable
      rcases Bool.or_eq_true_iff.mp stable with kept|lit
      · obtain ⟨eq,keep⟩ := Bool.and_eq_true_iff.mp kept
        cases of_decide_eq_true eq
        exact stableTag (cd := cd) same keep hx
      split at lit <;> try contradiction
      · obtain ⟨small,node⟩ := of_decide_eq_true lit
        exact ⟨hx.trans (den_num _ _ _ _ _ (ctx_node v.low node)).symm,hx ▸ small⟩
      · exact ⟨hx.trans (den_word _ _ _ _ _ (ctx_node v.low (of_decide_eq_true lit))).symm,
          hx ▸ loadWord_lt _ _⟩
    obtain ⟨p,mem,h⟩ := List.any_eq_true.mp h1
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,node⟩,ok⟩ := h
    have one : Stack w.low cd e [a] [x] := ⟨hx,trivial⟩
    obtain ⟨rest,eq,_⟩ := pop v ok he one
    have val : x = e'.word p.1 := (List.cons.inj eq).1.trans (is p mem).symm
    exact ⟨val.trans (Kernel.den_wvar _ _ _ _ _ (ctx_node v.low node)).symm,val ▸ he' _⟩

/-- `e` is before the call and `e'` where the region goes back. -/
private theorem unseats_ok {ids ps xs cd e e'} (v : Valid g w) (he : Bounded e) (same : Same ids e e')
    (is : ∀ p ∈ ps.zip xs, e'.word p.1 = value g cd e p.2) :
    ∀ {as bs st}, unseats g w ids ps xs as bs = true → Stack w.low cd e' as st → Stack w.low cd e' bs st
  | [],[],st,_,h => h
  | [],_::_,_,h,_ | _::_,[],_,h,_ => by cases h
  | a::as,b::bs,st,h,hs => by
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨x,r,rfl,hx,ht⟩ := rel_cons hs
    refine ⟨?_,unseats_ok v he same is h2 ht⟩
    rcases Bool.or_eq_true_iff.mp h1 with h | h
    · cases of_decide_eq_true h
      exact hx
    obtain ⟨p,mem,own⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at own
    obtain ⟨⟨⟨rfl,node⟩,lt⟩,own⟩ := own
    have val : x = value w.low cd e (w.atN p.2) := by
      rw [v.refines cd e p.2 he (Nat.blt_eq.mp lt),← is p mem]
      exact hx.1.trans (Kernel.den_wvar _ _ _ _ _ (ctx_node v.low node))
    split at own
    · obtain ⟨eq,all⟩ := Bool.and_eq_true_iff.mp own
      cases Nat.eq_of_beq_eq_true eq
      exact ⟨val.trans (lasts_ok all same).symm,hx.2⟩
    · exact val.trans (Kernel.den_num _ _ _ _ _ (ctx_node v.low (of_decide_eq_true own)))
    · exact val.trans (Kernel.den_word _ _ _ _ _ (ctx_node v.low (of_decide_eq_true own)))
    · cases own

/-- The word of a parameter is what its node is worth. -/
private theorem own_word {p cd} {e : Kernel.Env} (v : Valid g w) (he : Bounded e) (lt : p < g.length)
    (node : (bare w.low).node (w.atN p) = some (.wvar p)) : value g cd e p = e.word p :=
  (v.refines cd e p he lt).symm.trans (Kernel.den_wvar _ _ _ _ _ (ctx_node v.low node))

private theorem args_lt {ps xs : List Nat} {v} {e : Kernel.Env} (he : Bounded e) :
    Bounded (assign e ps (handed v xs)) := assign_lt _ _ he fun x hx => by
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact Nat.mod_lt _ (by decide)

private theorem bound_to {ps xs cd} {e : Kernel.Env} (sm : g.all wordy = true) (he : Bounded e) (nd : ps.Nodup)
    (len : ps.length = xs.length) :
    ∀ p ∈ ps.zip xs, (assign e ps (handed (value g cd e) xs)).word p.1 = value g cd e p.2 := fun p m =>
  (assigned e ps _ nd (by simpa [handed] using len) (p.1,value g cd e p.2 % W)
    (by rw [handed,List.zip_map_right]; exact List.mem_map.mpr ⟨p,m,rfl⟩)).trans
    (Nat.mod_eq_of_lt (value_lt sm he cd _))

/-- What a call says of the environment of the region. -/
private structure Bound (g : Nodes) (w : Witness) (f : Info) (ps xs fs : List Nat) : Prop where
  is : ∀ {cd} {e : Kernel.Env}, Bounded e → ∀ p ∈ ps.zip xs, (assign e ps (handed (value g cd e) xs)).word p.1 = value g cd e p.2
  free : ∀ p ∈ ps.zip xs, p.1 ∉ f.binds
  low : ∀ {cd} {e : Kernel.Env}, Valid g w → Bounded e → Low g cd e fs →
    Low g cd (assign e ps (handed (value g cd e) xs)) f.low

private theorem enters_facts {f : Info} {ps xs fs s} (sm : g.all wordy = true)
    (h : enters g w code f ps xs fs s = true) : Bound g w f ps xs fs := by
  unfold enters at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨_,_,_,_,_,nd,len⟩,vars⟩,_⟩,low⟩ := h
  refine ⟨fun he => bound_to sm he nd len,fun p m h => ?_,fun {cd e} v he lo => ⟨fun i m => ?_,fun i m t => ?_⟩⟩
  · simpa [elem_iff.mpr h] using vars p.1 (List.of_mem_zip m).1
  · rcases Bool.or_eq_true_iff.mp (low i m) with h | h
    · exact (kept_ok lo (same_assign e ps _)).small i (elem_iff.mp h)
    · obtain ⟨p,at_,h⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨eq,said⟩,lt⟩,_⟩,node⟩ := h
      cases Nat.eq_of_beq_eq_true eq
      rw [own_word v (args_lt he) (Nat.blt_eq.mp lt) node,bound_to sm he nd len p at_]
      exact lo.small _ (elem_iff.mp said)
  · rcases Bool.or_eq_true_iff.mp (low i m) with h | h
    · exact (kept_ok lo (same_assign e ps _)).tests i (elem_iff.mp h) t
    · obtain ⟨p,_,h⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
      cases Nat.eq_of_beq_eq_true h.1.1.1.1
      exact absurd t (by rw [h.1.2]; nofun)

/-- CALL. What the region does for every caller, it does for this one: all
    parameters are bound at once, to what the arguments are here. -/
theorem enters_ok {cd} {ex : Extra} {f : Info} {ps xs fs s z k} (v : Valid g w) (sm : g.all wordy = true)
    (h : enters g w code f ps xs fs s = true)
    (next : Resume w.low code cd ex f.entry
      (fun e' => ∃ e, z e ∧ Bounded e ∧ e' = assign e ps (handed (value g cd e) xs)) k) :
    Resume w.low code cd ex s z fun e => k (assign e ps (handed (value g cd e) xs)) := by
  intro e own m hz he hm
  simp only [enters,opcode_eq] at h
  split at h <;> try contradiction
  rename_i d ts tags
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨dec,dest,pc,mem,_,nd,len⟩,_⟩,slots⟩,_⟩ := h
  replace dec := ex.fetch dec
  replace dest := ex.dest dest
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨x,r,eq,hx,hs⟩ := rel_cons stack
  change x = d at hx
  subst x
  have lt : Bounded (assign e ps (handed (value g cd e) xs)) := args_lt he
  refine onward ?_ (next _ own ⟨d,r,m.mem⟩ ⟨e,hz,he,rfl⟩ lt ⟨pc.symm,?_,?_⟩)
  · exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,dest])
  · exact seats_ok v he lt (same_assign e ps _) (bound_to sm he nd len) slots hs
  · rcases mem with clean | kept
    · rw [clean]; exact memOk_nil' _
    · rw [kept]; exact acrossCall_ok (same_assign e ps _) hm.2.2

/-- RETURN. The code of a region ends at a JUMP to word `link`, for every value
    of it that is a JUMPDEST. -/
theorem backs_ok {cd} {ex : Extra} {link r s t} {z : Kernel.Env → Prop} {k} (v : Valid g w)
    (h : backs w code link s t = true) (dest : isDest code r = true) (is : ∀ e, z e → e.word link = r)
    (next : Resume w.low code cd ex ⟨r,t.1,t.2⟩ z k) : Resume w.low code cd ex s z k := by
  intro e own m hz he hm
  simp only [backs,opcode_eq] at h
  split at h <;> try contradiction
  rename_i i ts tags
  obtain ⟨dec,node,rfl⟩ := of_decide_eq_true h
  replace dec := ex.fetch dec
  replace dest := ex.dest dest
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨x,rest,eq,hx,hs⟩ := rel_cons stack
  have : x = r := (hx.1.trans (Kernel.den_wvar _ _ _ _ _ (ctx_node v.low node))).trans (is e hz)
  subst x
  refine onward ?_ (next e own ⟨r,rest,m.mem⟩ hz he ⟨rfl,hs,hm.2.2⟩)
  exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,dest])

/-- On to label `t` of the same region. `ids` are bound on the way there, and
    `d` is in the return buffer. -/
private theorem leads_ok {cd bs} (ok : Checked g w l code info cd bs)
    (ih : ∀ n i, n < bs.length → info.get n = some i → Follows g w l code cd bs n i)
    {ex : Extra} (size : ex.image.length = l.image) (dataSize : FitsData l.data ex.args.length) {i : Info} {still s fs t d k r ids} {z z' : Kernel.Env → Prop}
    (h : leads info bs.length i still s fs t = true) (hd : still = true → d = ex.ret)
    (hs : i.goal.isSome = true → i.still = true → still = true)
    (hi : i.goal.isSome = true → ∀ j ∈ ids, j ∈ i.binds) (out : i.goal.isSome = true → i.link ∉ i.binds)
    (from_ : ∀ e, z' e → Reach ids z e) (lo : ∀ e, z' e → Low g cd e fs)
    (hr : i.goal.isSome = true → isDest code r = true ∧ ∀ e, z e → e.word i.link = r)
    (hk : ∀ d t, i.goal = some t → (i.still = true → d = ex.ret) →
      Resume w.low code cd {ex with ret := d} ⟨r,t.1,t.2⟩ (Reach i.binds z) k) :
    Resume w.low code cd {ex with ret := d} s z' (evalFrom (value g cd) cd ex bs t k) := by
  simp only [leads,Info.leads,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨lt,j,hj,⟨⟨rfl,goal,same⟩,quiet⟩,all⟩ := h
  have same (h : i.goal.isSome = true) :
      j.link = i.link ∧ (∀ x ∈ j.binds, x ∈ i.binds) ∧ (i.still = true → j.still = true) := by
    rw [Option.isNone_eq_false_iff.mpr h,Bool.false_or,Bool.and_eq_true,Bool.and_eq_true] at same
    exact ⟨Nat.eq_of_beq_eq_true same.1.1,all_mem same.1.2,fun q => by simpa [q] using same.2⟩
  have run := ih t j (Nat.blt_eq.mp lt) hj {ex with ret := d} k r z' size dataSize (fun e hz => all_low all (lo e hz))
    (fun h => by
      rw [goal] at h
      refine ⟨(hr h).1,fun e hz => ?_⟩
      obtain ⟨a,ha,s⟩ := from_ e hz
      rw [(same h).1,s.word fun m => out h (hi h _ m)]
      exact (hr h).2 a ha)
    (fun d' t ht st => by
      have some_ : i.goal.isSome = true := by rw [← goal,ht]; rfl
      refine (hk d' t (goal ▸ ht) fun q => (st ((same some_).2.2 q)).trans (hd (hs some_ q))).mono fun e h => ?_
      obtain ⟨b,hb,s⟩ := h
      exact reach_reach (hi some_) (same some_).2.1 e ⟨b,from_ b hb,s⟩)
  have same : evalFrom (value g cd) cd {ex with ret := d} bs t k = evalFrom (value g cd) cd ex bs t k :=
    (Bool.or_eq_true_iff.mp quiet).elim (fun h => by rw [hd h]) (deaf_from _ cd ex d bs ok t j k hj)
  rwa [same] at run

/-- `checkFrom_ok` with what `learnt` says of the state after the body. -/
private theorem learnt_ok (v : Valid g w) (cd) (ex : Extra) (size : ex.image.length = l.image) (dataSize : FitsData l.data ex.args.length) :
    ∀ (p : Flow) fs s goal (z : Kernel.Env → Prop) k, checkFrom none g w l code p fs s goal = true →
      (∀ e, z e → Low g cd e fs) →
      (∀ d t, goal = some t → (p.still = true → d = ex.ret) →
        Resume w.low code cd {ex with ret := d} t (fun e => Reach p.binds z e ∧ Low g cd e (p.learnt g fs)) k) →
      Resume w.low code cd ex s z (p.run g cd ex k) := by
  intro p
  have rest (q : Flow) (fs s goal) (z : Kernel.Env → Prop) (k) (h : checkFrom none g w l code q fs s goal = true)
      (lo : ∀ e, z e → Low g cd e fs)
      (hk : ∀ d t, goal = some t → (q.still = true → d = ex.ret) →
        Resume w.low code cd {ex with ret := d} t (fun e => Reach q.binds z e ∧ Low g cd e (kept g q.binds fs)) k) :
      Resume w.low code cd ex s z (q.run g cd ex k) :=
    checkFrom_ok v cd ex size dataSize (by simp) q fs s goal z k h lo fun d t ht st => (hk d t ht st).mono fun e r =>
      ⟨r,let ⟨a,ha,s⟩ := r; kept_ok (lo a ha) s⟩
  induction p with
  | require i data p ih =>
    intro fs s goal z k h lo hk
    simp only [checkFrom,checkIn,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨t,hs,⟨u,r⟩,hf,⟨f,hv,hf'⟩,hp⟩ := h
    exact next_ok v hs (fork_ok v hf (ih _ u goal _ k hp
        (fun e h => learn_ok v.given 16 _ i fs (lo e h.1) (by simp [h.2]))
        fun d t ht st => (hk d t ht st).mono fun e r => ⟨let ⟨a,ha,s⟩ := r.1; ⟨a,ha.1,s⟩,r.2⟩)
      (next_ok v hv (reverts_ok v hf' cd ex _)))
  | _ => exact fun fs s goal z k h lo hk => rest _ fs s goal z k h lo hk

theorem checked_blocks (v : Valid g w) (cd) : ∀ (bs : List Block), sound g bs = true →
    Checked g w l code info cd bs →
    ∀ n i, n < bs.length → info.get n = some i → Follows g w l code cd bs n i
  | [],_,_,_,_,lt,_ => absurd lt (Nat.not_lt_zero _)
  | b::bs,sd,h,n,i,lt,hi => by
    have rest := h.tail
    simp only [sound,List.all_cons,Bool.or_eq_true,Bool.and_eq_true] at sd
    have ih := checked_blocks v cd bs (Bool.or_eq_true_iff.mpr (sd.imp_left And.right)) rest
    by_cases eq : n = bs.length
    · subst n
      rcases h.head hi with localOk | direct
      case inr => exact direct
      intro ex k ρ z size dataSize low hr hk
      rw [evalFrom,ite_eq_left rfl]
      simp only [blockOk,hi,Option.any_some,Bool.and_eq_true] at localOk
      obtain ⟨⟨body,exit⟩,_,holds⟩ := localOk
      have holds (h : i.goal.isSome = true) :
          i.link ∉ i.binds ∧ (∀ x ∈ b.body.binds, x ∈ i.binds) ∧ (i.still = true → b.body.still = true) := by
        rw [Info.holds,Option.isNone_eq_false_iff.mpr h,Bool.false_or,Bool.and_eq_true,Bool.and_eq_true] at holds
        exact ⟨fun m => by simp [elem_iff.mpr m] at holds,all_mem holds.1.2,fun q => by simpa [q] using holds.2⟩
      have data : (i.layout l).data = l.data := by unfold Info.layout; split <;> rfl
      refine learnt_ok v cd ex (size.trans (by unfold Info.layout; split <;> rfl)) (data ▸ dataSize) b.body i.low i.entry i.out z _
        body low fun d s hs st => ?_
      let Z' : Kernel.Env → Prop := fun e => Reach b.body.binds z e ∧ Low g cd e (b.body.learnt g i.low)
      have lo (e) (r : Z' e) : Low g cd e (b.body.learnt g i.low) := r.2
      cases hx : b.exit with
      | stop => rw [hx,Exit.ok,hs] at exit; cases exit
      | goto t =>
        simp only [hx,Exit.ok,hs,Option.any_some] at exit
        exact leads_ok rest ih size dataSize exit st (fun h => (holds h).2.2) (fun h => (holds h).2.1) (fun h => (holds h).1)
          (fun _ h => h.1) lo hr hk
      | branch c a b =>
        simp only [hx,Exit.ok,hs,Option.any_some,Option.any_eq_true,Bool.and_eq_true] at exit
        obtain ⟨⟨x,y⟩,hf,ha,hb⟩ := exit
        exact fork_ok v hf
          (leads_ok rest ih size dataSize ha st (fun h => (holds h).2.2) (fun h => (holds h).2.1) (fun h => (holds h).1)
            (fun _ h => h.1.1) (fun e h => learn_ok v.given 16 _ c _ (lo e h.1) (by simp [h.2])) hr hk)
          (leads_ok rest ih size dataSize hb st (fun h => (holds h).2.2) (fun h => (holds h).2.1) (fun h => (holds h).1)
            (fun _ h => h.1.1) (fun e h => learn_ok v.given 16 _ c _ (lo e h.1) (by simp [h.2])) hr hk)
      | call f r ps xs =>
        have sm : g.all wordy = true := sd.elim (fun h => by have := h.1; rw [hx] at this; cases this) id
        simp only [hx,Exit.ok,hs,Option.any_some,Option.any_eq_true,Bool.and_eq_true] at exit
        obtain ⟨j,hj,t,_,⟨⟨⟨⟨lt,quiet⟩,enter⟩,back⟩,on⟩,inner⟩ := exit
        have inner (h : i.goal.isSome = true) :
            (∀ x ∈ ps ++ j.binds, x ∈ i.binds) ∧ (i.still = true → j.still = true) := by
          rw [Option.isNone_eq_false_iff.mpr h,Bool.false_or,Bool.and_eq_true] at inner
          exact ⟨all_mem inner.1,fun q => by simpa [q] using inner.2⟩
        have facts := enters_facts sm enter
        simp only [returns,Bool.and_eq_true,Option.any_eq_true,List.any_eq_true,decide_eq_true_eq] at back
        obtain ⟨⟨dest,⟨p,mem,⟨link,lt'⟩,num⟩⟩,u,hu,same,slots⟩ := back
        have same_mem := same
        have link := Nat.eq_of_beq_eq_true link
        -- The environments of the region, each with the one before its call.
        let Z : Kernel.Env → Prop := fun e' =>
          ∃ e, Z' e ∧ Bounded e ∧ e' = assign e ps (handed (value g cd e) xs)
        have both {a u : Kernel.Env} (s : Same j.binds (assign a ps (handed (value g cd a) xs)) u) : Same (ps ++ j.binds) a u :=
          (same_assign a ps _).trans s (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)
        refine enters_ok v sm enter ?_
        have run := ih f j (Nat.blt_eq.mp lt) hj {ex with ret := d} (evalFrom (value g cd) cd ex bs r k) t.entry.pc Z size dataSize
          (by
            rintro _ ⟨e,he,bd,rfl⟩
            exact facts.low v bd (lo e he))
          (fun _ => ⟨dest,by
            rintro _ ⟨e,_,bd,rfl⟩
            exact (link ▸ facts.is bd _ mem).trans ((v.refines cd e p.2 bd (Nat.blt_eq.mp lt')).symm.trans
              (Kernel.den_num _ _ _ _ _ (ctx_node v.low num)))⟩)
          (fun d' u' hu' st' => by
            cases hu.symm.trans hu'
            have next := leads_ok (d := d') (k := k) (r := ρ) (ids := b.body.binds ++ (ps ++ j.binds)) (z := z)
              (z' := Reach j.binds Z) rest ih size dataSize on
              (fun q => (st' (Bool.and_eq_true_iff.mp q).2).trans (st (Bool.and_eq_true_iff.mp q).1))
              (fun h q => Bool.and_eq_true_iff.mpr ⟨(holds h).2.2 q,(inner h).2 q⟩)
              (fun h x m => (List.mem_append.mp m).elim ((holds h).2.1 x) ((inner h).1 x)) (fun h => (holds h).1)
              (by
                rintro e ⟨_,⟨a,ha,_,rfl⟩,s⟩
                exact reach_reach (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) e
                  ⟨a,ha.1,both s⟩)
              (by
                rintro e ⟨_,⟨a,ha,_,rfl⟩,s⟩
                exact kept_ok (lo a ha) (both s))
              hr hk
            rintro e own m ⟨_,⟨a,ha,bd,rfl⟩,s⟩ he hm
            refine next e own m ⟨_,⟨a,ha,bd,rfl⟩,s⟩ he ⟨hm.1,?_,same_mem ▸ hm.2.2⟩
            exact unseats_ok v bd (both s)
              (fun p m => (s.word (facts.free p m)).trans (facts.is bd p m)) slots hm.2.1)
        have same : evalFrom (value g cd) cd {ex with ret := d} bs f (evalFrom (value g cd) cd ex bs r k) =
            evalFrom (value g cd) cd ex bs f (evalFrom (value g cd) cd ex bs r k) :=
          (Bool.or_eq_true_iff.mp quiet).elim (fun h => by rw [st h]) (deaf_from _ cd ex d bs rest f j _ hj)
        rwa [same] at run
      | back =>
        simp only [hx,Exit.ok,hs,Option.any_some,Option.any_eq_true] at exit
        obtain ⟨t,ht,exit⟩ := exit
        have some_ : i.goal.isSome = true := by rw [ht]; rfl
        obtain ⟨out,all,quiet⟩ := holds some_
        refine backs_ok v exit (hr some_).1 (fun e h => ?_) ((hk d t ht fun q => st (quiet q)).mono fun e h => reach_more all e h.1)
        obtain ⟨a,ha,s⟩ := h.1
        exact (s.word fun m => out (all _ m)).trans ((hr some_).2 a ha)
    · intro ex k ρ z size dataSize low hr hk
      rw [evalFrom,ite_eq_right eq]
      exact ih n i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) eq) hi ex k ρ z size dataSize low hr hk

theorem blocks_ok (v : Valid g w) (cd) (bs : List Block) (sd : sound g bs = true)
    (ok : stretchOk g w l code info bs bs.length = true) :
    ∀ n i, n < bs.length → info.get n = some i → Follows g w l code cd bs n i :=
  checked_blocks v cd bs sd (.localBlocks ok)

/-- The code with the image and data lengths of its layout. -/
theorem Program.runs_checked {p : Program} (v : Valid p.nodes w) (start : p.starts info = true)
    (image args : List Nat) (size : image.length = l.image) (dataSize : FitsData l.data args.length) (cd pre)
    (ok : Checked p.nodes w l code info cd p.blocks) :
    Runs cd pre (code ++ (image ++ args)) (p.runWith image args cd pre) := by
  simp only [starts,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,Option.isNone_iff_eq_none,
    List.isEmpty_iff,Bool.not_eq_true',List.isEmpty_eq_false_iff] at start
  obtain ⟨⟨sd,some⟩,i,hi,⟨entry,goal⟩,low⟩ := start
  exact checked_blocks v cd p.blocks sd ok _ i (Nat.sub_lt (List.length_pos_iff.mpr some) Nat.one_pos) hi ⟨[],image,args⟩
    (fun _ _ => .halts) 0 (fun _ => True) size dataSize (fun _ _ => low ▸ .nil) (by simp [goal]) (by simp [goal])
    Kernel.noEnv pre ⟨0,[],fun _ => 0⟩ trivial
    (fun _ => Nat.zero_lt_succ _) (entry ▸ ⟨rfl,trivial,memOk_nil' _⟩)

theorem Program.runs_of {p : Program} (v : Valid p.nodes w) (start : p.starts info = true)
    (ok : stretchOk p.nodes w l code info p.blocks p.blocks.length = true)
    (image args : List Nat) (size : image.length = l.image) (dataSize : FitsData l.data args.length) (cd pre) :
    Runs cd pre (code ++ (image ++ args)) (p.runWith image args cd pre) := by
  exact p.runs_checked v start image args size dataSize cd pre (.localBlocks ok)

theorem Program.verifiedWith {p : Program} (h : p.acceptsWith w l info code = true)
    (image args : List Nat) (size : image.length = l.image) (dataSize : FitsData l.data args.length) (cd pre) :
    Runs cd pre (code ++ (image ++ args)) (p.runWith image args cd pre) := by
  simp only [acceptsWith,Bool.and_eq_true] at h
  exact p.runs_of (upper_ok h.1.1) h.1.2 h.2 image args size dataSize cd pre

/-- Whatever the caller, the block and its state, `code` does what `p` says. -/
theorem Program.verified {p : Program} (h : p.accepts w l info code = true) (cd pre) :
    Runs cd pre code (p.run cd pre) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  have run := p.verifiedWith h.2 [] [] h.1.1.symm h.1.2 cd pre
  rwa [List.append_nil,List.append_nil] at run

/-- `DAG.verified` once more: the check of a whole entry is that of a program
    of one block. -/
theorem Program.verified_entry {a : Entry} (h : DAG.accepts a w l code = true) (cd pre) :
    Runs cd pre code (a.run cd pre) := by
  simp only [DAG.accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  refine Program.verified (p := a.program) (w := w) (l := {l with data := none}) (info := .node (some {entry := ⟨0,[],[]⟩}) .nil .nil) ?_ cd pre
  have body : checkFrom none a.nodes w {l with data := none} code a.body [] ⟨0,[],[]⟩ none = true := h.2
  simp only [h.1.2] at body
  simp [accepts,FitsData,acceptsWith,starts,sound,Exit.calls,stretchOk,blockOk,Info.layout,Info.holds,Exit.ok,Entry.program,Trie.get,h.1.1,h.1.2,body]

end Tarn.Tx.DAG
