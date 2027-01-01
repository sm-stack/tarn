/- Closed ordered entries. A span is a proposal indexed by the absolute
   start PC. The source carries no layout or witness information. -/
import Tarn.Tx.Control
import Tarn.Tx.Counted
import Tarn.Tx.Copy
import Tarn.Tx.Buffer
import Tarn.Tx.Probe
import Tarn.Tx.Create
import Tarn.Tx.Code

namespace Tarn.Tx.DAG
open Kernel
open EVM (ofStock From frame segment)

private local instance : Modulus P := ⟨by decide, by decide⟩

inductive Flow where
  | read (q : Read) (id : Nat) (next : Flow)
  | write (temp : Bool) (key val : Nat) (next : Flow)
  | log (data topics : List Nat) (next : Flow)
  | branch (cond : Nat) (yes no rest : Flow)
  | require (cond : Nat) (data : List Nat) (next : Flow)
  /-- Revert with these bytes, an error and its words. -/
  | revert (data : Input)
  | choose (cond : Nat) (yes no : Flow)
  | method (body : Flow)
  | pass
  | buffer (dyn : Bool) (xs : List Nat)
  | finish (xs : List Nat)
  /-- Word `i` after the code and the image becomes word `j`. -/
  | arg (i j : Nat) (next : Flow)
  /-- Return the image and then words `xs`. -/
  | deploy (xs : List Nat)
  /-- Closed precompile. A probe exposes its status and padded reply. -/
  | closed (pc : Closed) (xs : List Nat) (id : Nat) (next : Flow)
  /-- A call of unknown code. Its status becomes word `id`. -/
  | ask (q : Ask) (input : Input) (id : Nat) (next : Flow)
  | look (q : Look) (id : Nat) (next : Flow)
  /-- Words of an account's code from the offset in node `off` on. -/
  | code (addr off : Nat) (ids : List Nat) (next : Flow)
  /-- CREATE, or CREATE2 with a salt. The address becomes word `id`. -/
  | create (value : Nat) (salt : Option Nat) (init : Init) (id : Nat) (next : Flow)
  /-- SELFDESTRUCT to the account in node `to`. -/
  | destroys (to : Nat)
  /-- The word of the last reply at the offset in node `off`. -/
  | reply (off id : Nat) (next : Flow)
  /-- Return the last reply, or revert with it. -/
  | relay (ok : Bool)
  | loop (h : Head) (body rest : Flow)
  /-- The end of a turn: words `js` become the values of nodes `ys`. -/
  | next (js ys : List Nat)
  /-- Word `j` becomes the value of node `y`. No instruction does it. -/
  | alias (y j : Nat) (next : Flow)
  /-- Bytes of any length: words `lead`, and after them what `steps` leave in
      memory from `base` on. Node `start` is `base`, and `out` takes them. -/
  | built (base start : Nat) (steps : Grow) (lead : Lead) (out : Out) (next : Flow)
  deriving Repr, DecidableEq

structure Entry where
  nodes : Nodes
  body : Flow

def Flow.eval (v : Kernel.Env → Nat → Nat) (cd : TxCall) (ex : Extra) : Flow → Tail → Tail
  | .read q j p,k => fun e s =>
    eval v cd ex p k (bindWord e j (q.get cd s ex (v e))) s
  | .write temp x y p,k => fun e s =>
    if cd.static then .halts else eval v cd ex p k e (update temp s (v e x) (v e y))
  | .log d ts p,k => fun e s =>
    if cd.static then .halts else eval v cd ex p k e
      (s.emit ⟨ts.map (v e),wordsBytes (d.map (v e))⟩)
  | .branch i a b p,k => fun e s =>
    let next := eval v cd ex p k
    if v e i = 0 then eval v cd ex b next e s else eval v cd ex a next e s
  | .require i data p,k => fun e s =>
    if v e i = 0 then .reverts data else eval v cd ex p k e s
  | .revert x,_ => fun e _ => .reverts (x.bytes cd.toCall (v e))
  | .choose i a b,k => fun e s =>
    if v e i = 0 then eval v cd ex b k e s else eval v cd ex a k e s
  | .method p,k => eval v cd ex p k
  | .pass,k => k
  | .buffer dyn xs,_ => fun e s => .pure (response dyn cd.toCall (xs.map (v e))) s
  | .finish xs,_ => fun e s => .pure (xs.map (v e)) s
  | .arg i j p,k => fun e s => eval v cd ex p k (bindWord e j (wordAt ex.args i)) s
  | .deploy xs,_ => fun e s => Tx.deploy ex.image (xs.map (v e)) cd s
  | .closed pc xs j p,k => fun e s =>
    closedRun cd pc (xs.map (v e)) fun d a => eval v cd {ex with ret := d} p k (bindWord e j a) s
  | .ask q x j p,k => fun e s =>
    q.eval cd (v e) s (x.bytes cd.toCall (v e)) fun d a s =>
      eval v cd {ex with ret := d} p k (bindWord e j a) s
  | .look q j p,k => fun e s => q.eval (v e) s fun n => eval v cd ex p k (bindWord e j n) s
  | .code a off js p,k => fun e s => withCode cd (v e a) s fun bs =>
    eval v cd ex p k (assign e js (pick (codeWord bs (v e off)) js.length 0)) s
  | .create a salt x j p,k => fun e s =>
    creates cd s (v e a) (salt.map (v e)) (x.bytes ex.image cd.toCall (v e)) fun d a s =>
      eval v cd {ex with ret := d} p k (bindWord e j a) s
  | .destroys to,_ => fun e s => if cd.static then .halts else .destroys (v e to % 2^160) s
  | .reply off j p,k => fun e s =>
    if v e off + 32 ≤ ex.ret.length then
      eval v cd ex p k (bindWord e j (replyAt ex.ret (v e off))) s else .halts
  | .relay ok,_ => fun _ s => if ok then output (replyBytes ex.ret) s else .reverts (replyBytes ex.ret)
  | .loop h body rest,k => h.eval v (eval v cd ex body) (eval v cd ex rest k)
  | .next js ys,k => fun e => k (assign e js (ys.map (v e)))
  | .alias y j p,k => fun e s => eval v cd ex p k (bindWord e j (v e y % W)) s
  -- The bytes are no part of what follows.
  | .built _ _ b l o p,k => fun e => b.eval v cd ex (o.eval v cd ex (fun e => l.bytes (v e) ++ contents e)
      fun d e2 => eval v cd {ex with ret := d} p k (refill e2 e.arr)) (fill e [])

/-- The words a flow may bind before it goes on. -/
def Flow.binds : Flow → List Nat
  | .read _ j p | .arg _ j p | .closed _ _ j p | .ask _ _ j p | .look _ j p | .reply _ j p
  | .create _ _ _ j p | .alias _ j p => j :: p.binds
  | .code _ _ js p => js ++ p.binds
  | .write _ _ _ p | .log _ _ p | .require _ _ p | .method p => p.binds
  | .branch _ a b p => a.binds ++ b.binds ++ p.binds
  | .choose _ a b => a.binds ++ b.binds
  | .loop h _ rest => h.ids ++ rest.binds
  | .next js _ => js
  | .built _ _ b _ o p => b.binds ++ o.binds ++ p.binds
  | _ => []

/-! ### The return buffer where paths meet

A join and the head of a loop stand for whatever the paths to them left in
the return buffer. `eval` goes on with the buffer from before, so what is read
of it there would be stale. The checker asks that the paths make no call, or
that nothing after the cut reads the buffer before the next call. -/

/-- The buffer at the start does not matter. -/
def Flow.deaf : Flow → Bool
  | .read .retSize _ _ | .read (.padded _) _ _ | .reply _ _ _ | .relay _ => false
  | .read _ _ p | .write _ _ _ p | .log _ _ p | .require _ _ p | .method p | .arg _ _ p | .look _ _ p
  | .code _ _ _ p | .alias _ _ p => p.deaf
  | .branch _ a b p => a.deaf && b.deaf && p.deaf
  | .choose _ a b => a.deaf && b.deaf
  | .loop _ body rest => body.deaf && rest.deaf
  | .built _ _ b _ o p => b.deaf && (!o.still || p.deaf)
  | _ => true

/-- No instruction here writes the buffer. -/
def Flow.still : Flow → Bool
  | .closed _ _ _ _ | .ask _ _ _ _ | .create _ _ _ _ _ => false
  | .read _ _ p | .write _ _ _ p | .log _ _ p | .require _ _ p | .method p | .arg _ _ p | .look _ _ p
  | .code _ _ _ p | .reply _ _ p | .alias _ _ p => p.still
  | .branch _ a b p => a.still && b.still && p.still
  | .choose _ a b => a.still && b.still
  | .loop _ body rest => body.still && rest.still
  | .built _ _ b _ o p => b.still && o.still && p.still
  | _ => true

theorem deaf_eval (v cd) (ex : Extra) (d : List Nat) : ∀ (p : Flow) (k : Tail), p.deaf = true →
    p.eval v cd {ex with ret := d} k = p.eval v cd ex k
  | .read q j p,k,h => by
    cases q <;> first
      | cases h
      | (funext e s; simp only [Flow.eval,Read.get]; rw [deaf_eval v cd ex d p k h])
  | .write _ _ _ p,k,h | .log _ _ p,k,h | .require _ _ p,k,h | .arg _ _ p,k,h | .look _ _ p,k,h
  | .code _ _ _ p,k,h | .alias _ _ p,k,h => by
    funext e s; simp only [Flow.eval]; rw [deaf_eval v cd ex d p k h]
  | .method p,k,h => by simp only [Flow.eval]; exact deaf_eval v cd ex d p k h
  | .branch _ a b p,k,h => by
    simp only [Flow.deaf,Bool.and_eq_true] at h
    funext e s; simp only [Flow.eval]
    rw [deaf_eval v cd ex d p k h.2,deaf_eval v cd ex d a _ h.1.1,deaf_eval v cd ex d b _ h.1.2]
  | .choose _ a b,k,h => by
    simp only [Flow.deaf,Bool.and_eq_true] at h
    funext e s; simp only [Flow.eval]
    rw [deaf_eval v cd ex d a k h.1,deaf_eval v cd ex d b k h.2]
  | .loop _ a p,k,h => by
    simp only [Flow.deaf,Bool.and_eq_true] at h
    simp only [Flow.eval]
    rw [deaf_eval v cd ex d p k h.2,funext fun k => deaf_eval v cd ex d a k h.1]
  | .built _ _ b _ o p,k,h => by
    simp only [Flow.deaf,Bool.and_eq_true] at h
    funext e s; simp only [Flow.eval]
    rw [Grow.deaf_eval v cd ex d b _ h.1]
    congr 1; funext e1 s1
    cases o <;> simp only [Out.eval,Out.still,Bool.not_true,Bool.not_false,Bool.false_or] at h ⊢
    all_goals rw [deaf_eval v cd ex d p k h.2,deaf_eval v cd ex ex.ret p k h.2]
  | .reply _ _ _,_,h | .relay _,_,h => by cases h
  | .revert _,_,_ | .pass,_,_ | .buffer _ _,_,_ | .finish _,_,_ | .deploy _,_,_ | .closed _ _ _ _,_,_
  | .ask _ _ _ _,_,_ | .create _ _ _ _ _,_,_ | .destroys _,_,_ | .next _ _,_,_ => rfl

def Flow.run (g : Nodes) (cd : TxCall) := Flow.eval (value g cd) cd

def Entry.runWith (a : Entry) (image args : List Nat) : Tx (List Nat) := fun cd s =>
  a.body.run a.nodes cd ⟨[],image,args⟩ (fun _ _ => .halts) Kernel.noEnv s

/-- An entry whose code is all of the account's. -/
def Entry.run (a : Entry) : Tx (List Nat) := a.runWith [] []

structure Layout where
  spans : Trie Span
  joins : Trie CState := .nil
  /-- How many bytes of image follow the code. -/
  image : Nat := 0
  /-- For code that is shared: how many words lie above the return address
      where a span starts in it, a JUMPI splits or a JUMP stands. None do at a
      JUMP out of it, which has 0, as one into it does. A JUMP to a place in
      the same body has more. -/
  sites : Trie Nat := .nil
  /-- Immutable bytes after the image. Only a runtime has a fixed end. -/
  data : Option Nat := none

abbrev Spans := List (Nat × Span)

abbrev Joins := List (Nat × CState)

def layout (xs : Spans) (js : Joins := []) (image : Nat := 0) (sites : List (Nat × Nat) := [])
    (data : Option Nat := none) : Layout :=
  ⟨xs.foldl (fun t x => t.put (x.1+1) x.1 x.2) .nil,
   js.foldl (fun t x => t.put (x.1+1) x.1 x.2) .nil,image,
   sites.foldl (fun t x => t.put (x.1+1) x.1 x.2) .nil,data⟩

/-- When a shared instruction calls another body, its return label
    identifies the inner site but several callers can reach that site.
    Keep the enclosing literal addresses as part of the lookup key. The
    low 16 bits remain the PC for the layout writer. -/
private def Layout.context (l : Layout) (s : CState) (back : Nat) : Nat :=
  if (l.sites.get back).isNone then back else
  s.tags.foldl (fun key t => match t with
    | .lit r => if r < 65536 then key * 65537 + r + 1 else key
    | _ => key) back

/-- What the layout says of a state goes by its PC. In shared code it goes by
    the literal at the return address too: each use has words of its own. -/
def Layout.key (l : Layout) (s : CState) : Nat :=
  match l.sites.get s.pc with
  | none => s.pc
  | some n => match s.tags.drop n with
    | .lit r :: _ => l.context s r * 65536 + s.pc
    | _ => s.pc

/-- Long straight-line runs are checked with small local instruction tables.
    Each cut carries the exact unused suffix of the stock witness. -/
abbrev Cursor := CState × List Nat

def runTo : Ctx → Nat → Cursor → Option Cursor
  | _,0,u => some u
  | c,n+1,(s,ids) => match cstep P c s ids with
    | .next t rest => runTo c n (t,rest)
    | _ => none

theorem runTo_ok {c n u v} (h : runTo c n u = some v) :
    crun P c n u.1 u.2 = .at v.1 := by
  induction n generalizing u with
  | zero => cases h; rfl
  | succ n ih =>
    obtain ⟨s,ids⟩ := u
    rw [runTo] at h
    simp only [crun]
    split at h <;> try contradiction
    rename_i t rest step
    rw [step]
    exact ih h

def portionAt (x : Graph) (code : List Nat) (n : Nat) (u : Cursor) : Option Cursor :=
  let bs := suffixAt code u.1.pc
  let len := width n bs
  if piece x bs len then
    (runTo (context x bs len) n ({u.1 with pc := 0},u.2)).map fun (t,ids) =>
      ({t with pc := u.1.pc+t.pc},ids)
  else none

theorem portionAt_ok {x code n u v} (h : portionAt x code n u = some v) :
    advance x code u.1 ⟨n,u.2⟩ = some v.1 := by
  unfold portionAt at h
  unfold advance
  dsimp only at h ⊢
  split at h <;> try contradiction
  rename_i ok
  obtain ⟨⟨t,ids⟩,run,rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [ok,ite_true,runTo_ok run]

def strideSize := 160

def series (x : Graph) (code : List Nat) (last : Nat) : Nat → Cursor → Option CState
  | 0,u => advance x code u.1 ⟨last,u.2⟩
  | n+1,u => (portionAt x code strideSize u).bind (series x code last n)

def replay (x : Graph) (code : List Nat) (s : CState) (b : Span) : Option CState :=
  series x code (b.steps % strideSize) (b.steps / strideSize) (s,b.witness)

theorem series_ok {g w code last n u t k cd ex z} (v : Valid g w)
    (h : series w.graph code last n u = some t) (next : Resume w.low code cd ex t z k) :
    Resume w.low code cd ex u.1 z k := by
  induction n generalizing u with
  | zero => exact fun e own m hz he hm => advance_ok (x := w.graph) (g := w.low) v.low.graph h _ hm (fun _ => next e own _ hz he)
  | succ n ih =>
    obtain ⟨r,step,rest⟩ := Option.bind_eq_some_iff.mp h
    exact fun e own m hz he hm => advance_ok (x := w.graph) (g := w.low) v.low.graph (portionAt_ok step) _ hm (fun _ => ih rest e own _ hz he)

/-- The span of a state, and on through at most `n` JUMPs into shared code and
    out of it. It ends at any other JUMP, such as one to a join. -/
def Layout.along (l : Layout) (w : Witness) (code : List Nat) : Nat → CState → Option CState
  | 0,_ => none
  | n+1,s => ((l.spans.get (l.key s)).bind (replay w.graph code s)).bind fun t =>
    match l.sites.get t.pc with
    | some 0 => match hop code t with
      | none => some t
      | some u => l.along w code n u
    | _ => some t

/-- How many JUMPs of shared code lie between two steps of a flow, at most. -/
def hops := 512

def Layout.next (l : Layout) (w : Witness) (code : List Nat) (s : CState) : Option CState :=
  l.along w code hops s

/-- In an open buffer, carry the unused witness across the same short
    instruction tables as replay. Every cut must preserve the buffer. -/
def heldSeries (w : Witness) (code : List Nat) (base last : Nat) : Nat → Cursor → Option CState
  | 0,(s,ids) => hold w code base s ⟨last,ids⟩
  | n+1,(s,ids) => (portionAt w.graph code strideSize ({s with mem := tableScratch s.mem},ids)).bind fun (t,rest) =>
      if beneath base t.mem then
        heldSeries w code base last n (withTable t (fixedTable s.mem),rest)
      else none

def heldReplay (w : Witness) (code : List Nat) (base : Nat) (s : CState) (b : Span) :=
  heldSeries w code base (b.steps % strideSize) (b.steps / strideSize) (s,b.witness)

theorem heldSeries_ok {I : (Nat → Nat) → Prop} {g w} {gr : Regions} {stop code cd ex last n u t z k} (v : Valid g w)
    (h : heldSeries w code gr.lit last n u = some t)
    (stable : ∀ (m m' : Nat → Nat), (∀ i, gr.lit ≤ i → m' i = m i) → I m → I m')
    (next : GoingWith I g w gr stop code cd ex t z k) : GoingWith I g w gr stop code cd ex u.1 z k := by
  induction n generalizing u with
  | zero =>
    obtain ⟨s,ids⟩ := u
    exact hold_ok v h stable next
  | succ n ih =>
    obtain ⟨s,ids⟩ := u
    rw [heldSeries] at h
    obtain ⟨⟨r,rest⟩,step,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h <;> try contradiction
    rename_i ok
    apply hold_ok (b := ⟨strideSize,ids⟩) v _ stable (ih h)
    simp only [hold,portionAt_ok step,Option.bind_some,ok,Bool.cond_true]

/-- `along` while a buffer is open from `base` on, which no write here reaches. -/
def Layout.below (l : Layout) (w : Witness) (code : List Nat) (base : Nat) : Nat → CState → Option CState
  | 0,_ => none
  | n+1,s => ((l.spans.get (l.key s)).bind (heldReplay w code base s)).bind fun t =>
    match l.sites.get t.pc with
    | some 0 => match hop code t with
      | none => some t
      | some u => l.below w code base n u
    | _ => some t

/-- The state where the ways from this JUMPI meet. -/
def Layout.join (l : Layout) (t : CState) : Option CState := l.joins.get (l.key t)

/-- RETURN of the words from memory. Without words a STOP does. -/
def finish (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (xs : List Nat) :=
  (xs.isEmpty && decide (opcode code s.pc = some (.stop,s.pc+1))) || match s.tags with
  | .lit off :: .lit len :: _ =>
    decide (opcode code s.pc = some (ofStock .ret,s.pc+1) ∧ len = 32 * xs.length) &&
    allBelowB g.length xs && checkOuts P (bare w.low) s.mem off (xs.map w.atN)
  | _ => false

theorem finish_ok {g w code s xs} (v : Valid g w)
    (h : finish g w code s xs = true) (cd ex z) :
    Resume w.low code cd ex s z fun e own => .pure (xs.map (value g cd e)) own := by
  intro e own m _ he hm
  simp only [finish,opcode_eq,Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at h
    obtain ⟨rfl,dec⟩ := h
    replace dec := ex.fetch dec
    exact ⟨1,by simp only [segment,EVM.step,frame,hm.1,dec,EVM.execute,List.map_nil]⟩
  split at h <;> try contradiction
  rename_i off len ts tags
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨dec,rfl⟩,lt⟩,ok⟩ := h
  replace dec := ex.fetch dec
  have mem := checkOuts_sound v.low hm.2.2 _ _ ok
  rw [List.length_map,refs v cd e he xs lt] at mem
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨a,as,eq,ha,hs⟩ := rel_cons stack
  obtain ⟨b,bs,rfl,hb,_⟩ := rel_cons hs
  change a = off at ha
  change b = 32 * xs.length at hb
  subst a b
  refine ⟨1,step_done (out := .returns _) (hm.1.symm ▸ dec) ?_⟩
  simp only [execI,eq]
  rw [Nat.mul_mod_right,ite_eq_left rfl,Nat.mul_div_cancel_left _ (by decide : 0 < 32),mem]

-- The stock revert checker reads the literal bytes from the actual
-- memory tags, including unaligned tails such as Panic(uint256).
def reverts (w : Witness) (code : List Nat) (s : CState) (data : List Nat) :=
  decide (opcode code s.pc = some (ofStock .revert,s.pc+1) ∧
    crevert (context w.graph [0xfd] 1) {s with pc := 0} = some data)

theorem reverts_ok {g w code s data} (v : Valid g w)
    (h : reverts w code s data = true) (cd ex z) :
    Resume w.low code cd ex s z fun _ _ => .reverts data := by
  intro e own m _ _ hm
  obtain ⟨dec,hc⟩ := of_decide_eq_true h
  rw [opcode_eq] at dec
  replace dec := ex.fetch dec
  have valid : CtxOk w.low (context w.graph [0xfd] 1) := ⟨v.low.graph,rfl⟩
  have last := crevert_sound (s := {s with pc := 0}) (m := {m with pc := 0}) (μ := P) (cd := cd.toCall)
    (L := Kernel.noLoops) (env := e) valid ⟨rfl,hm.2⟩ hc
  change execI cd.toCall [0xfd] .revert 1 {m with pc := 0} = _ at last
  exact ⟨1,step_done (i := .revert) (out := .reverts data) (hm.1.symm ▸ dec) last⟩

/-- What a layout gives while a buffer is open. -/
def Layout.way (l : Layout) (w : Witness) (code : List Nat) (base : Nat) : Way where
  suffix := l.data.map (l.image + ·)
  go := l.below w code base hops
  join := l.join
  bad s data := (l.next w code s).any fun r => reverts w code r data

-- A terminal arm may jump to the common return. Keep the complete
-- incoming stack, dropping just the destination and scratch memory.
def jump (s : CState) : Option CState :=
  match s.tags with
  | .lit d :: ts => some (cut d ts)
  | _ => none

def exitOk (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (t : CState) (xs : List Nat) :=
  finish g w code t xs || (jump t).any fun j =>
    pass code t j && (l.next w code j).any fun r => finish g w code r xs

/-- The stacks in which one slot of node `y` is that of node `r` instead. -/
def retag (c : Ctx) (y r : Nat) : List Tag → List (List Tag)
  | [] => []
  | t::ts => cond (exactIs P c t y && ts.all (live r)) [.is r :: ts] [] ++
      cond (live r t) ((retag c y r ts).map (t :: ·)) []

/-- A slot with node `y` is word `j` from here on. Any slot will do, and
    what follows says which. -/
def rename (g : Nodes) (w : Witness) (s : CState) (y j : Nat) : List CState :=
  let r := w.atN j
  cond (Nat.blt y g.length && decide ((bare w.low).node r = some (.wvar j)) && fresh w.low j r [])
    ((retag (bare w.low) (w.atN y) r s.tags).map fun ts => ⟨s.pc,ts,remember (live r) s.mem⟩) []

private theorem retag_ok {g : Nodes} {cd e y j r} (hc : CtxOk g (bare g)) (node : (bare g).node r = some (.wvar j))
    (fr : fresh g j r [] = true) :
    ∀ ts st, Stack g cd e ts st → ∀ us ∈ retag (bare g) y r ts,
      value g cd e y < W ∧ Stack g cd (bindWord e j (value g cd e y)) us st
  | [],_,_,_,h => by cases h
  | t::ts,st,hs,us,h => by
    obtain ⟨x,xs,rfl,hx,ht⟩ := rel_cons hs
    have more {ts} (h : ts.all (live r) = true) : fresh g j r ts = true := by
      simp only [fresh,List.all_nil,Bool.and_true] at fr
      simp only [fresh,fr,h,Bool.and_self]
    rcases List.mem_append.mp h with h | h
    · cases ok : exactIs P (bare g) t y && ts.all (live r) <;> rw [ok] at h
      · cases h
      obtain ⟨is,all⟩ := Bool.and_eq_true_iff.mp ok
      cases List.mem_singleton.mp h
      obtain ⟨eq,lt⟩ := exactIs_sound hc hx is
      refine ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm) lt,⟨?_,lt⟩,rebind (more all) _ ht⟩
      rw [Kernel.den_wvar _ _ _ _ _ (ctx_node hc node),eq]
      simp [bindWord_eq,put]
    · cases ok : live r t <;> rw [ok] at h
      · cases h
      obtain ⟨vs,mem,rfl⟩ := List.mem_map.mp h
      obtain ⟨lt,rest⟩ := retag_ok hc node fr ts xs ht vs mem
      exact ⟨lt,(rebind (ts := [t]) (st := [x]) (more (by simp [ok])) _ ⟨hx,trivial⟩).1,rest⟩

theorem rename_ok {z g w code cd ex s y j t k} (v : Valid g w) (h : t ∈ rename g w s y j)
    (next : Resume w.low code cd ex t (Reach [j] z) k) :
    Resume w.low code cd ex s z fun e own => k (bindWord e j (value g cd e y % W)) own := by
  intro e own m hz he hm
  unfold rename at h
  dsimp only at h
  cases ok : Nat.blt y g.length && decide ((bare w.low).node (w.atN j) = some (.wvar j)) &&
      fresh w.low j (w.atN j) [] <;> rw [ok] at h
  · cases h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨below,node⟩,fr⟩ := ok
  obtain ⟨ts,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨lt,hs⟩ := retag_ok v.low node fr _ _ hm.2.1 ts mem
  rw [v.refines cd e y he (Nat.blt_eq.mp below)] at lt hs
  show From _ _ _ (k (bindWord e j (value g cd e y % W)) own)
  rw [Nat.mod_eq_of_lt lt]
  have bound : Bounded (bindWord e j (value g cd e y)) := by
    intro k
    simp only [bindWord_eq,put]
    split <;> first | exact lt | exact he k
  exact next _ _ m (reach_bind hz j _) bound ⟨hm.1,hs,rebind_mem fr _ hm.2.2⟩

abbrev Arm := Flow × CState

def methodOk (arms : Option (List Arm)) (p : Flow) (s : CState) (goal : Option CState)
    (body : Unit → Bool) : Bool :=
  match arms with
  | none => body ()
  | some as => goal.isNone && decide ((p,s) ∈ as)

/-- The steps of an open buffer and the instruction that takes the bytes. `go`
    checks what follows them. -/
def builtOk (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (base start : Nat) (b : Grow) (xs : Lead) (o : Out)
    (fs : List Nat) (s : CState) (go : List Nat → CState → Bool) : Bool :=
  g.all wordy && w.low.all wordy && (begin g base start s).any fun t =>
    b.check g w code base (l.way w code base) (fun fs stop size t =>
      o.check g w code (atLit (xs.lies g w base stop size t)) (elem · fs) t fun r => (shut r).any (go (kept g o.binds fs)))
      ⟨none,base+1,[]⟩ fs start (base+1) t none

/-- A probe and the projections of its response form one checked step. -/
def Flow.projected : Flow → Option (List Nat × Flow)
  | .read (.padded 0) a (.read (.padded 1) b (.read (.padded 2) c (.read (.padded 3) d rest))) => some ([a,b,c,d],rest)
  | _ => none

def callStep (g : Nodes) (w : Witness) (code : List Nat) (s : CState)
    (pc : Closed) (xs : List Nat) (j : Nat) (p : Flow) : Option (List Nat × CState) :=
  match pc with
  | .probe q len => p.projected.bind fun (js,_) =>
      (checkProbe g w code s q len xs j js).map (j::js,·)
  | _ => (checkCall g w code s pc xs j).map ([j],·)

def afterClosed (pc : Closed) (p : Flow) : Flow :=
  match pc with
  | .probe .. => (p.projected.map Prod.snd).getD p
  | _ => p

/-- Replay under one immutable interval. The complete writes of each
    straight span must end before the first byte of the resident table. -/
def Layout.underTable (l : Layout) (w : Witness) (code : List Nat) (r : Resident) (s : CState) : Option CState := do
  let b ← l.spans.get (l.key s)
  let t ← advance w.graph code s b
  if beneath r.dst t.mem then some t else none

private theorem underTable_ok {g w code cd ex s t z k l} {r : Resident} (v : Valid g w)
    (h : Layout.underTable l w code r s = some t)
    (next : Framed (r.holds code) w.low code cd ex t z k) :
    Framed (r.holds code) w.low code cd ex s z k := by
  intro e own m hz he hm hr
  simp only [Layout.underTable,bind,Option.bind_eq_some_iff] at h
  obtain ⟨b,_,u,step,h⟩ := h
  split at h <;> try contradiction
  rename_i ok
  cases h
  refine advance_kept (x := w.graph) (g := w.low) (R := [(0,r.dst)]) v.low.graph step _ hm ok fun m' hm' kept =>
    next e own m' hz he hm' ?_
  intro i hi
  rw [kept _ ?_]
  · exact hr i hi
  rintro ⟨p,hp,lo,lt⟩
  cases List.mem_singleton.mp hp
  simp only at lt
  omega

/-- A table loop can read any number of entries before the back edge.
    Other effects require the ordinary rule. -/
def tableTurn (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (r : Resident) (back : CState) :
    Flow → List Nat → CState → Bool
  | .read (.data xs i) j p,fs,s =>
    ((l.underTable w code r s).bind (fun t => residentAt g w code t fs xs i j r)).any
      (tableTurn g w l code r back p (kept g [j] fs))
  | .next js ys,_,s => (l.underTable w code r s).any fun t => ends g w code t back js ys
  | _,_,_ => false

def tableLoop (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (h : Head) (body : Flow)
    (fs : List Nat) (s : CState) : Option CState :=
  (residentCopy code s).bind fun (r,t) => (l.join t).bind fun j =>
    (l.underTable w code r j).bind fun u => (loopFork g w code u h.test).bind fun (a,b) =>
      if h.flag = none ∧ headOk g w h body.binds t j = true ∧
          tableTurn g w l code r (turned w h j) body (kept g h.ids fs) a = true then some b else none

/-- `fs` are nodes below 2^160 on the way here. Only a call looks at them,
    for its address and for the length of bytes it sends on. `past` is there in
    a turn that can leave its loop: the word that says so, and the state after
    the loop. A loop in a turn has its own, and what follows that loop goes on
    with the one around, so loops lie in each other to any depth. -/
def checkIn (arms : Option (List Arm)) (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) :
    Flow → List Nat → CState → Option CState → Option (Nat × CState) → Bool
  | .require i data p, fs, s, goal, past => (l.next w code s).any fun t =>
      (fork g w code t i).any fun (u,v) =>
        ((l.next w code v).any fun r => reverts w code r data) && checkIn arms g w l code p (learn (bare g) 16 true i fs) u goal past
  | .revert x, _, s, _, _ => (l.next w code s).any fun t => raises g w code t x
  | .choose i a b, fs, s, goal, past => (l.next w code s).any fun t =>
      (fork g w code t i).any fun (u,v) =>
        checkIn arms g w l code a (learn (bare g) 16 true i fs) u goal past && checkIn arms g w l code b (learn (bare g) 16 false i fs) v goal past
  | .method p, _, s, goal, past => methodOk arms p s goal fun _ => checkIn arms g w l code p [] s goal past
  | .read q j p, fs, s, goal, past => ((l.next w code s).bind fun t => reads g w code t fs q j).any (checkIn arms g w l code p (cond q.narrow (address (bare g) j (kept g [j] fs)) (kept g [j] fs)) · goal past)
  | .write temp x y p, fs, s, goal, past =>
    ((l.next w code s).bind fun t => store g w code t temp x y).any (checkIn arms g w l code p fs · goal past)
  | .log d ts p, fs, s, goal, past =>
    ((l.next w code s).bind fun t => record g w code t d ts).any (checkIn arms g w l code p fs · goal past)
  | .branch i a b p, fs, s, goal, past =>
    (l.next w code s).any fun t =>
      (fork g w code t i).any fun (u,v) =>
        ((a.still && b.still) || p.deaf) && (l.join t).any fun j =>
          checkIn arms g w l code a (learn (bare g) 16 true i fs) u (some j) none && checkIn arms g w l code b (learn (bare g) 16 false i fs) v (some j) none &&
          checkIn arms g w l code p (kept g (a.binds ++ b.binds) fs) j goal past
  -- The code may be at the join already, or at the JUMP to it, with no span left.
  | .pass, _, s, goal, past => past.isNone && goal.any fun j => pass code s j || (l.next w code s).any fun t => pass code t j
  | .buffer dyn xs, _, s, _, _ => (l.next w code s).any fun t => counted g w code t dyn xs
  | .finish xs, _, s, _, _ => (l.next w code s).any fun t => exitOk g w l code t xs
  | .arg i j p, fs, s, goal, past =>
    ((l.next w code s).bind fun t => arg w code t l.image i j).any (checkIn arms g w l code p (kept g [j] fs) · goal past)
  | .deploy xs, _, s, _, _ => (l.next w code s).any fun t => installs g w code t l.image xs
  | .closed pc xs j p, fs, s, goal, past =>
    ((l.next w code s).bind fun t => callStep g w code t pc xs j p).any fun (ids,u) =>
      match pc,p with
      | .probe ..,.read (.padded 0) _ (.read (.padded 1) _ (.read (.padded 2) _ (.read (.padded 3) _ rest))) => checkIn arms g w l code rest (kept g ids fs) u goal past
      | _,rest => checkIn arms g w l code rest (kept g ids fs) u goal past
  | .ask q x j p, fs, s, goal, past =>
    ((l.next w code s).bind fun t => ask g w code t q x j (elem · fs)).any (checkIn arms g w l code p (kept g [j] fs) · goal past)
  | .create a salt x j p, fs, s, goal, past =>
    ((l.next w code s).bind fun t => make g w code l.image t a salt x j).any (checkIn arms g w l code p (address (bare g) j (kept g [j] fs)) · goal past)
  | .look q j p, fs, s, goal, past =>
    ((l.next w code s).bind fun t => look g w code t q j).any (checkIn arms g w l code p (kept g [j] fs) · goal past)
  | .code a off js p, fs, s, goal, past =>
    ((l.next w code s).bind fun t => codeCopy g w code t a off js).any (checkIn arms g w l code p (kept g js fs) · goal past)
  | .destroys to, _, s, _, _ => (l.next w code s).any fun t => destroys g w code t to
  | .reply off j p, fs, s, goal, past =>
    ((l.next w code s).bind fun t => copy g w code t off j).any (checkIn arms g w l code p (kept g [j] fs) · goal past)
  | .relay ok, _, s, _, _ => (l.next w code s).any fun t => relays code t ok
  | .loop h body rest, fs, s, goal, past => (l.next w code s).any fun t =>
      ((l.join t).any fun j =>
      headOk g w h body.binds t j && (body.still || (body.deaf && rest.deaf)) && (l.next w code j).any fun u =>
        (loopFork g w code u h.test).any fun (a,b) =>
          (h.flag.isNone || unbound w h.js body.binds b) &&
          checkIn arms g w l code body (kept g h.ids fs) a (some (turned w h j)) (h.flag.map (·,b)) && checkIn arms g w l code rest (kept g h.ids fs) b goal past) ||
      (tableLoop g w l code h body fs t).any (checkIn arms g w l code rest (kept g h.ids fs) · goal past)
  | .next js ys, _, s, goal, past => (l.next w code s).any fun t => match past with
    | none => goal.any fun j => ends g w code t j js ys
    | some (f,b) => js.head? == some f && ((isNum (bare g) (ys.headD 0) 1 && ends g w code t b js ys) ||
        (isNum (bare g) (ys.headD 0) 0 && goal.any fun j => ends g w code t j js ys))
  | .built base start b xs o p, fs, s, goal, past => (b.still || !o.still || p.deaf) &&
      builtOk g w l code base start b xs o fs s fun fs r => checkIn arms g w l code p fs r goal past
  -- A span leads to it only where the slot is not there yet.
  | .alias y j p, fs, s, goal, past => (rename g w s y j).any (checkIn arms g w l code p (kept g [j] fs) · goal past) ||
    (l.next w code s).any fun t => (rename g w t y j).any (checkIn arms g w l code p (kept g [j] fs) · goal past)

/-- The same outside of any loop. -/
def checkFrom (arms : Option (List Arm)) (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (p : Flow) (fs : List Nat)
    (s : CState) (goal : Option CState) : Bool := checkIn arms g w l code p fs s goal none

def checkWith (arms : Option (List Arm)) (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (p : Flow) :
    CState → Option CState → Bool := checkFrom arms g w l code p []

theorem next_ok {g w l code s t k cd ex z} (v : Valid g w)
    (h : Layout.next l w code s = some t) (next : Resume w.low code cd ex t z k) :
    Resume w.low code cd ex s z k := by
  unfold Layout.next at h
  generalize hops = n at h
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    obtain ⟨r,h',h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,_,hb⟩ := Option.bind_eq_some_iff.mp h'
    have on : Resume w.low code cd ex r z k := by
      split at h
      · split at h
        · cases h; exact next
        · rename_i hu; exact hop_ok hu (ih h)
      · cases h; exact next
    exact series_ok (u := (s,b.witness)) (last := b.steps % strideSize) (n := b.steps / strideSize) v hb on

theorem below_framed {I : (Nat → Nat) → Prop} {g w} {l : Layout} {code cd ex} {gr : Regions} {s t stop z k}
    (v : Valid g w) (h : (l.way w code gr.lit).go s = some t)
    (stable : ∀ (m m' : Nat → Nat), (∀ i, gr.lit ≤ i → m' i = m i) → I m → I m')
    (next : GoingWith I g w gr stop code cd ex t z k) : GoingWith I g w gr stop code cd ex s z k := by
  change Layout.below l w code gr.lit hops s = some t at h
  generalize hops = n at h
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    obtain ⟨r,h',h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,_,hb⟩ := Option.bind_eq_some_iff.mp h'
    refine heldSeries_ok v hb stable ?_
    split at h
    · split at h
      · cases h; exact next
      · rename_i hu; exact hop_open hu (ih h)
    · cases h; exact next

theorem way_ok {g w} {l : Layout} {code base cd} (v : Valid g w) : Way.Ok (l.way w code base) g w base code cd where
  go {ex gr s t stop z k} hb h next := by
    subst hb
    intro e own m hz he hm hh
    exact below_framed (I := fun _ => True) (l := l) v h (fun _ _ _ => id)
      (fun a o u ha be hu held _ => next a o u ha be hu held) e own m hz he hm hh trivial
  bad {ex s data z} h := by
    obtain ⟨r,hr,h⟩ := Option.any_eq_true _ _ |>.mp h
    exact next_ok v hr (reverts_ok v h cd ex z)

/-- The whole-entry check also serves creation code. Arbitrary arguments
    can follow its image, even if a witness proposes a fixed length. -/
abbrev check (g : Nodes) (w : Witness) (l : Layout) :=
  checkWith none g w {l with data := none}

/-- Without a fixed suffix any number of arguments may follow the image. -/
abbrev FitsData (bound : Option Nat) (n : Nat) : Prop := bound.getD n = n

private theorem elem_mem {x : Nat} {xs : List Nat} (h : elem x xs = true) : x ∈ xs := elem_in h

private theorem reach_le {ids} {z z' : Kernel.Env → Prop} (h : ∀ e, z' e → z e) (e) (r : Reach ids z' e) :
    Reach ids z e := let ⟨a,ha,s⟩ := r; ⟨a,h a ha,s⟩

private theorem lows {g cd ids fs} {z : Kernel.Env → Prop} (lo : ∀ e, z e → Low g cd e fs) (e)
    (r : Reach ids z e) : Low g cd e (kept g ids fs) := let ⟨a,ha,s⟩ := r; kept_ok (lo a ha) s

private theorem learned {g w cd n i fs} {z : Kernel.Env → Prop} (v : Valid g w) (lo : ∀ e, z e → Low g cd e fs) (e)
    (h : z e ∧ value g cd e i ≠ 0) : Low g cd e (learn (bare g) n true i fs) :=
  learn_ok v.given n _ i fs (lo e h.1) (by simp [h.2])

private theorem unlearned {g w cd n i fs} {z : Kernel.Env → Prop} (v : Valid g w) (lo : ∀ e, z e → Low g cd e fs) (e)
    (h : z e ∧ value g cd e i = 0) : Low g cd e (learn (bare g) n false i fs) :=
  learn_ok v.given n _ i fs (lo e h.1) (by simp [h.2])

/-- Where the words of `e` lead at the end of `p`, and the state there. -/
def Leads (goal : Option CState) (past : Option (Nat × CState)) (t : CState) (e : Kernel.Env) : Prop :=
  match past with
  | none => goal = some t
  | some (f,b) => (goal = some t ∧ e.word f = 0) ∨ (t = b ∧ e.word f = 1)

private theorem tableTurn_ok {g w l code cd ex back} {r : Resident} (v : Valid g w) :
    ∀ p fs s z k, tableTurn g w l code r back p fs s = true → (∀ e, z e → Low g cd e fs) →
      Framed (r.holds code) w.low code cd ex back (Reach p.binds z) k →
      Framed (r.holds code) w.low code cd ex s z (p.run g cd ex k)
  := by
  intro p
  induction p with
  | read q j p ih =>
    intro fs s z k h lo next
    cases q <;> try cases h
    rename_i xs i
    simp only [tableTurn,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    refine underTable_ok v hs (residentAt_ok v ht lo (ih _ u (Reach [j] z) k hp (lows lo) ?_))
    exact fun e own m hz => next e own m (reach_reach (by simp) (fun _ h => List.mem_cons_of_mem _ h) e hz)
  | next js ys =>
    intro fs s z k h _ next
    simp only [tableTurn,Option.any_eq_true] at h
    obtain ⟨t,hs,ht⟩ := h
    exact underTable_ok v hs (ends_framed v ht fun e o m ⟨a,ha,_,eq⟩ =>
      next e o m ⟨a,ha,eq ▸ same_assign ..⟩)
  | _ => intros _ _ _ _ h; cases h

private theorem tableLoop_ok {g w l code cd ex h body fs s b z k} (v : Valid g w)
    (ok : tableLoop g w l code h body fs s = some b) (lo : ∀ e, z e → Low g cd e fs)
    (last : Resume w.low code cd ex b (Reach h.ids z) k) :
    Resume w.low code cd ex s z (h.eval (value g cd) (body.run g cd ex) k) := by
  simp only [tableLoop,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨r,t⟩,copy,j,_,u,hu,⟨a,b'⟩,hf,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i facts
  cases ok
  obtain ⟨none,head,checked⟩ := facts
  refine residentCopy_ok copy (loop_framed (a := a) (R := fun d => d = ex.ret) v head rfl
    (fun d z k ha hb => underTable_ok v hu (loopFork_framed v hf ha hb)) ?_ ?_ rfl)
  · rintro d rfl y hy k back _
    refine tableTurn_ok v body _ a y k checked (fun e he => lows lo e (hy e he)) ?_
    exact fun e o m hz => back _ rfl e o m ⟨hz,by simp [Head.left,none]⟩
  · rintro d rfl
    exact last.framed _

theorem checkIn_ok {arms g w l code} (v : Valid g w) (cd) (ex : Extra) (size : ex.image.length = l.image)
    (dataSize : FitsData l.data ex.args.length) (known : ∀ as, arms = some as → ∀ a ∈ as, ∀ d z k,
      Resume w.low code cd {ex with ret := d} a.2 z (a.1.run g cd {ex with ret := d} k)) :
    ∀ p fs s goal past z k, checkIn arms g w l code p fs s goal past = true → (∀ e, z e → Low g cd e fs) →
      (∀ d t, (p.still = true → d = ex.ret) →
        Resume w.low code cd {ex with ret := d} t (fun e => Reach p.binds z e ∧ Leads goal past t e) k) →
      Resume w.low code cd ex s z (p.run g cd ex k)
  | .require i data p,fs,s,goal,past,z,k,h,lo,hk => by
    simp only [checkIn,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨t,hs,⟨u,r⟩,hf,⟨f,hv,hf'⟩,hp⟩ := h
    exact next_ok v hs (fork_ok v hf (checkIn_ok v cd ex size dataSize known p _ u goal past _ k hp (learned v lo)
        fun d t st => (hk d t st).mono fun e r => ⟨reach_le (fun _ h => h.1) e r.1,r.2⟩)
      (next_ok v hv (reverts_ok v hf' cd ex _)))
  | .revert x,_,s,_,_,z,_,h,_,_ => by
    simp only [checkIn,Option.any_eq_true] at h
    obtain ⟨t,hs,ht⟩ := h
    exact next_ok v hs (raises_ok v ht)
  | .choose i a b,fs,s,goal,past,z,k,h,lo,hk => by
    simp only [checkIn,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨t,hs,⟨u,r⟩,hf,ha,hb⟩ := h
    exact next_ok v hs (fork_ok v hf (checkIn_ok v cd ex size dataSize known a _ u goal past _ k ha (learned v lo)
        fun d t st => (hk d t fun h => st (Bool.and_eq_true_iff.mp h).1).mono fun e r =>
          ⟨reach_more (fun _ h => List.mem_append_left _ h) e (reach_le (fun _ h => h.1) e r.1),r.2⟩)
      (checkIn_ok v cd ex size dataSize known b _ r goal past _ k hb (unlearned v lo)
        fun d t st => (hk d t fun h => st (Bool.and_eq_true_iff.mp h).2).mono fun e r =>
          ⟨reach_more (fun _ h => List.mem_append_right _ h) e (reach_le (fun _ h => h.1) e r.1),r.2⟩))
  | .method p,fs,s,goal,past,z,k,h,lo,hk => by
    rw [checkIn] at h
    unfold methodOk at h
    split at h
    · exact checkIn_ok v cd ex size dataSize known p [] s goal past z k h (fun _ _ => .nil) hk
    · rename_i as
      exact known as rfl (p,s) (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2) ex.ret z k
  | .read q j p,fs,s,goal,past,z,k,h,lo,hk => by
    simp only [checkIn,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (reads_ok v ht lo (checkIn_ok v cd ex size dataSize known p _ u goal past _ k hp (fun e h => by
      have l := lows lo e h.1
      cases n : q.narrow
      · exact l
      · exact address_ok v.given l (h.2 n))
      fun d t st => (hk d t st).mono fun e r => ⟨reach_step e (reach_le (fun _ h => h.1) e r.1),r.2⟩))
  | .write temp x y p,fs,s,goal,past,z,k,h,lo,hk => by
    simp only [checkIn,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (store_ok v ht (checkIn_ok v cd ex size dataSize known p _ u goal past z k hp lo hk))
  | .log d ts p,fs,s,goal,past,z,k,h,lo,hk => by
    simp only [checkIn,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (record_ok v ht (checkIn_ok v cd ex size dataSize known p _ u goal past z k hp lo hk))
  | .branch i a b p,fs,s,goal,past,z,k,h,lo,hk => by
    simp only [checkIn,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨t,hs,⟨u,r⟩,hf,quiet,j,_,⟨ha,hb⟩,hp⟩ := h
    have join (d) (hd : (a.still && b.still) = true → d = ex.ret) :
        Resume w.low code cd {ex with ret := d} j (Reach (a.binds ++ b.binds) z) (p.run g cd ex k) := by
      have run := checkIn_ok v cd {ex with ret := d} size dataSize known p _ j goal past (Reach (a.binds ++ b.binds) z) k hp (lows lo)
        fun d' t st => (hk d' t fun h =>
          (st (Bool.and_eq_true_iff.mp h).2).trans (hd (Bool.and_eq_true_iff.mp h).1)).mono fun e r =>
            ⟨reach_reach (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) e r.1,r.2⟩
      have same : p.run g cd {ex with ret := d} k = p.run g cd ex k :=
        (Bool.or_eq_true_iff.mp quiet).elim (fun h => by rw [hd h]) (deaf_eval _ _ _ _ p k)
      rwa [same] at run
    exact next_ok v hs (fork_ok v hf
      (checkIn_ok v cd ex size dataSize known a _ u (some j) none _ _ ha (learned v lo) (by
        rintro d t st e own m ⟨r,⟨⟩⟩
        exact join d (fun h => st (Bool.and_eq_true_iff.mp h).1) e own m
          (reach_more (fun _ h => List.mem_append_left _ h) e (reach_le (fun _ h => h.1) e r))))
      (checkIn_ok v cd ex size dataSize known b _ r (some j) none _ _ hb (unlearned v lo) (by
        rintro d t st e own m ⟨r,⟨⟩⟩
        exact join d (fun h => st (Bool.and_eq_true_iff.mp h).2) e own m
          (reach_more (fun _ h => List.mem_append_right _ h) e (reach_le (fun _ h => h.1) e r)))))
  | .pass,_,s,goal,past,z,k,h,_,hk => by
    simp only [checkIn,Option.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none] at h
    obtain ⟨rfl,j,hj,h⟩ := h
    have next := (hk ex.ret j fun _ => rfl).mono fun _ r => ⟨reach_self _ r,hj⟩
    rcases h with here|⟨t,hs,ht⟩
    · exact pass_ok here next
    · exact next_ok v hs (pass_ok ht next)
  | .buffer dyn xs,_,s,_,_,z,_,h,_,_ => by
    simp only [checkIn,Option.any_eq_true] at h
    obtain ⟨t,hs,ht⟩ := h
    exact next_ok v hs (counted_ok v ht cd ex)
  | .finish xs,_,s,_,_,z,_,h,_,_ => by
    simp only [checkIn,Option.any_eq_true] at h
    obtain ⟨t,hs,ht⟩ := h
    simp only [exitOk,Bool.or_eq_true,Option.any_eq_true,Bool.and_eq_true] at ht
    rcases ht with ok|⟨j,_,hj,r,hr',ok⟩
    · exact next_ok v hs (finish_ok v ok cd ex z)
    · exact next_ok v hs (pass_ok hj (next_ok v hr' (finish_ok v ok cd ex z)))
  | .arg i j p,fs,s,goal,past,z,k,h,lo,hk => by
    simp only [checkIn,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (arg_ok v size ht (checkIn_ok v cd ex size dataSize known p _ u goal past _ k hp (lows lo)
      fun d t st => (hk d t st).mono fun e r => ⟨reach_step e r.1,r.2⟩))
  | .deploy xs,_,s,_,_,z,_,h,_,_ => by
    simp only [checkIn,Option.any_eq_true] at h
    obtain ⟨t,hs,ht⟩ := h
    exact next_ok v hs (installs_ok v size ht)
  | .closed pc xs j p,fs,s,goal,past,z,k,h,lo,hk => by
    simp only [checkIn,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨⟨ids,u⟩,⟨t,hs,ht⟩,hp⟩ := h
    cases pc with
    | words q | slice q =>
      obtain ⟨_,ht,eq⟩ := Option.map_eq_some_iff.mp ht
      cases eq
      exact next_ok v hs (checkedCall_ok v ht fun d =>
        checkIn_ok v cd {ex with ret := d} size dataSize known p _ _ goal past _ k hp (lows lo) fun d t _ => (hk d t nofun).mono fun e r => ⟨reach_step e r.1,r.2⟩)
    | probe q len =>
      simp only [callStep,Flow.projected] at ht
      split at ht <;> try contradiction
      rename_i a b c d rest
      obtain ⟨_,ht,eq⟩ := Option.map_eq_some_iff.mp ht
      cases eq
      exact next_ok v hs (probe_ok v ht fun bs =>
        checkIn_ok v cd {ex with ret := bs} size dataSize known rest _ _ goal past _ k hp (lows lo) fun ret t _ =>
          (hk ret t nofun).mono fun e r => ⟨reach_reach (zs := [j,a,b,c,d] ++ rest.binds)
            (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) e r.1,r.2⟩)
  | .ask q x j p,fs,s,goal,past,z,k,h,lo,hk => by
    simp only [checkIn,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (ask_ok v ht (fun e hz _ m => lo e hz _ (elem_mem m)) fun d =>
      checkIn_ok v cd {ex with ret := d} size dataSize known p _ u goal past _ k hp (lows lo) fun d t _ => (hk d t nofun).mono fun e r => ⟨reach_step e r.1,r.2⟩)
  | .create a salt x j p,fs,s,goal,past,z,k,h,lo,hk => by
    simp only [checkIn,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (make_ok v size ht fun d =>
      checkIn_ok v cd {ex with ret := d} size dataSize known p _ u goal past _ k hp
        (fun e h => address_ok v.given (lows lo e h.1) h.2)
        fun d t _ => (hk d t nofun).mono fun e r => ⟨reach_step e (reach_le (fun _ h => h.1) e r.1),r.2⟩)
  | .look q j p,fs,s,goal,past,z,k,h,lo,hk => by
    simp only [checkIn,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (look_ok v ht (checkIn_ok v cd ex size dataSize known p _ u goal past _ k hp (lows lo)
      fun d t st => (hk d t st).mono fun e r => ⟨reach_step e r.1,r.2⟩))
  | .code a off js p,fs,s,goal,past,z,k,h,lo,hk => by
    simp only [checkIn,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (codeCopy_ok v ht (checkIn_ok v cd ex size dataSize known p _ u goal past _ k hp (lows lo)
      fun d t st => (hk d t st).mono fun e r => ⟨reach_reach (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) e r.1,r.2⟩))
  | .destroys to,_,s,_,_,z,_,h,_,_ => by
    simp only [checkIn,Option.any_eq_true] at h
    obtain ⟨t,hs,ht⟩ := h
    exact next_ok v hs (destroys_ok v ht)
  | .reply off j p,fs,s,goal,past,z,k,h,lo,hk => by
    simp only [checkIn,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,hs,ht⟩,hp⟩ := h
    exact next_ok v hs (copy_ok v ht (checkIn_ok v cd ex size dataSize known p _ u goal past _ k hp (lows lo)
      fun d t st => (hk d t st).mono fun e r => ⟨reach_step e r.1,r.2⟩))
  | .relay ok,_,s,_,_,z,_,h,_,_ => by
    simp only [checkIn,Option.any_eq_true] at h
    obtain ⟨t,hs,ht⟩ := h
    exact next_ok v hs (relays_ok ht)
  | .loop h body rest,fs,s,goal,past,z,k,c,lo,hk => by
    simp only [checkIn,Option.any_eq_true] at c
    obtain ⟨t,hs,c⟩ := c
    rcases Bool.or_eq_true_iff.mp c with c|c
    case inr =>
      obtain ⟨b,hb,hr⟩ := Option.any_eq_true _ _ |>.mp c
      exact next_ok v hs (tableLoop_ok v hb lo (checkIn_ok v cd ex size dataSize known rest _ b goal past _ k hr (lows lo)
        fun d t st => (hk d t fun a => st (Bool.and_eq_true_iff.mp a).2).mono fun e r =>
          ⟨reach_reach (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) e r.1,r.2⟩))
    simp only [Option.any_eq_true,Bool.and_eq_true] at c
    obtain ⟨j,_,⟨ok,quiet⟩,u,hu,⟨a,b⟩,hf,⟨free,hb⟩,hr⟩ := c
    have quiet := (Bool.or_eq_true_iff.mp quiet).imp_right Bool.and_eq_true_iff.mp
    refine next_ok v hs (loop_ok v (R := fun d => body.still = true → d = ex.ret) ok rfl
      (fun d z k ha hb => next_ok v hu (loopFork_to v hf ha hb)) (fun d hd z' from_ k back off => ?_) (fun d hd => ?_) fun _ => rfl)
    · have run := checkIn_ok v cd {ex with ret := d} size dataSize known body _ a _ _ z' k hb (fun e he => lows lo e (from_ e he)) (by
        intro d' t st e own m ⟨r,leads⟩
        have on := back d' fun h => (st h).trans (hd h)
        have out (u) := off u d' fun h => (st h).trans (hd h)
        unfold Head.left at on out
        cases f : h.flag <;> rw [f] at leads on out free
        · cases leads
          exact on e own m ⟨r,rfl⟩
        · rcases leads with ⟨⟨⟩,zero⟩ | ⟨rfl,one⟩
          · exact on e own m ⟨r,by simp only [zero]; rfl⟩
          · exact out (by simpa using free) e own m ⟨r,by simp only [one]; rfl⟩)
      have same : body.run g cd {ex with ret := d} k = body.run g cd ex k :=
        quiet.elim (fun h => by rw [hd h]) fun h => deaf_eval _ _ _ _ body k h.1
      rwa [same] at run
    · have run := checkIn_ok v cd {ex with ret := d} size dataSize known rest _ b goal past (Reach h.ids z) k hr (lows lo)
        fun d' t st => (hk d' t fun h =>
          (st (Bool.and_eq_true_iff.mp h).2).trans (hd (Bool.and_eq_true_iff.mp h).1)).mono fun e r =>
            ⟨reach_reach (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) e r.1,r.2⟩
      have same : rest.run g cd {ex with ret := d} k = rest.run g cd ex k :=
        quiet.elim (fun h => by rw [hd h]) fun h => deaf_eval _ _ _ _ rest k h.2
      rwa [same] at run

  | .next js ys,_,s,goal,none,z,k,h,_,hk => by
    simp only [checkIn,Option.any_eq_true] at h
    obtain ⟨t,hs,j,hj,ht⟩ := h
    exact next_ok v hs (ends_ok v ht ((hk ex.ret j fun _ => rfl).mono fun _ r => ⟨r,hj⟩))
  | .next js ys,_,s,goal,some (f,b),z,k,h,_,hk => by
    simp only [checkIn,Option.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    obtain ⟨t,hs,first,h⟩ := h
    have flag {j n e} (ht : ends g w code t j js ys = true) (num : isNum (bare g) (ys.headD 0) n = true) :
        (assign e js (ys.map (value g cd e))).word f = n := by
      obtain ⟨nd,len⟩ := ends_names ht
      match js,ys,first,len with
      | _::js,y::ys,rfl,len =>
        exact (assigned e _ _ nd (by simpa using len) (f,value g cd e y) List.mem_cons_self).trans (isNum_ok v.given num)
    have on {j n} (ht : ends g w code t j js ys = true) (num : isNum (bare g) (ys.headD 0) n = true)
        (to : ∀ e : Kernel.Env, e.word f = n → Leads goal (some (f,b)) j e) :=
      ends_at (z := z) v ht ((hk ex.ret j fun _ => rfl).mono fun e ⟨a,ha,_,eq⟩ => ⟨⟨a,ha,eq ▸ same_assign ..⟩,to e (eq ▸ flag ht num)⟩)
    refine next_ok v hs ?_
    rcases h with ⟨num,ht⟩ | ⟨num,j,hj,ht⟩
    · exact on ht num fun _ is => .inr ⟨rfl,is⟩
    · exact on ht num fun _ is => .inl ⟨hj,is⟩
  | .alias y j p,fs,s,goal,past,z,k,h,lo,hk => by
    have after {t} (hp : checkIn arms g w l code p (kept g [j] fs) t goal past = true) :=
      checkIn_ok v cd ex size dataSize known p _ t goal past (Reach [j] z) k hp (lows lo) fun d t st => (hk d t st).mono fun e r => ⟨reach_step e r.1,r.2⟩
    simp only [checkIn,Bool.or_eq_true,Option.any_eq_true,List.any_eq_true] at h
    rcases h with ⟨u,hu,hp⟩ | ⟨t,hs,u,hu,hp⟩
    · exact rename_ok v hu (after hp)
    · exact next_ok v hs (rename_ok v hu (after hp))

  | .built base start b xs o p,fs,s,goal,past,z,k,h,lo,hk => by
    simp only [checkIn,builtOk,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨quiet,⟨gw,lw⟩,t,ht,h⟩ := h
    intro e own m hz he hm
    refine begin_ok v gw lw ht (z := (e = ·)) (k := b.eval (value g cd) cd ex _) ?_ e own m rfl he hm
    have tail : ∀ n, (l.way w code base).suffix = some n → ex.image.length + ex.args.length = n := by
      intro n h
      obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [FitsData,hd,Option.getD_some] at dataSize
      rw [size,dataSize]
    refine Grow.check_ok v gw lw (way_ok v) b fs start (base+1) t _ _ h ?_ (fun d0 hd fs' stop n t z' hf le => ?_) tail
    · rintro _ ⟨_,rfl,rfl⟩
      exact ⟨low_fill gw (lo e hz),Nat.lt_succ_self _⟩
    rw [← Out.eval_ret _ cd ex d0 _ o (fun d e2 => p.eval (value g cd) cd {ex with ret := d} k (refill e2 e.arr)) _ (fun st => ?_) fun _ => rfl]
    · intro e1 own1 m1 h1 he1 hm1 hh
      obtain ⟨⟨low,_⟩,_,bs,⟨_,rfl,rfl⟩,s'⟩ := le e1 h1
      refine Out.check_ok (ex := {ex with ret := d0}) v hf (fun _ m => low _ (elem_mem m)) he1 hm1 (fun off len a n lies ho hn => ?_)
        fun d r hr st e2 own2 m2 s he2 hm2 _ => ?_
      · cases off <;> try contradiction
        cases ho
        exact Lead.lies_ok v gw lies he1 hm1 hh.1.1 hh.2.1 hn
      obtain ⟨u,hu,hp⟩ := Option.any_eq_true _ _ |>.mp hr
      refine shut_ok (z := (e2 = ·)) (a := e.arr) lw hu (z' := fun e => Reach (b.binds ++ o.binds) z e ∧ Low g cd e (kept g o.binds fs')) ?_
        (checkIn_ok v cd {ex with ret := d} size dataSize known p _ u goal past _ k hp (fun _ h => h.2) fun d' t st' =>
          (hk d' t fun h => by
            obtain ⟨h,h3⟩ := Bool.and_eq_true_iff.mp h
            obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
            exact ((st' h3).trans (st h2)).trans (hd h1)).mono fun e r =>
            ⟨reach_reach (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) e (reach_le (fun _ h => h.1) e r.1),r.2⟩)
        e2 own2 m2 rfl he2 hm2
      rintro _ rfl
      exact ⟨⟨e,hz,(same_refill s' e.arr).trans (same_refill s e.arr) (fun _ h => List.mem_append_left _ h)
        fun _ h => List.mem_append_right _ h⟩,low_fill gw (kept_ok low s)⟩
    · funext e2
      simp only [st,Bool.not_true,Bool.or_false,Bool.or_eq_true] at quiet
      rcases quiet with q | q
      · rw [hd q]
      · rw [deaf_eval _ _ _ _ p k q,deaf_eval _ _ _ _ p k q]

theorem checkFrom_ok {arms g w l code} (v : Valid g w) (cd) (ex : Extra) (size : ex.image.length = l.image)
    (dataSize : FitsData l.data ex.args.length) (known : ∀ as, arms = some as → ∀ a ∈ as, ∀ d z k,
      Resume w.low code cd {ex with ret := d} a.2 z (a.1.run g cd {ex with ret := d} k)) (p fs s goal z k)
    (h : checkFrom arms g w l code p fs s goal = true) (lo : ∀ e, z e → Low g cd e fs)
    (hk : ∀ d t, goal = some t → (p.still = true → d = ex.ret) →
      Resume w.low code cd {ex with ret := d} t (Reach p.binds z) k) :
    Resume w.low code cd ex s z (p.run g cd ex k) :=
  checkIn_ok v cd ex size dataSize known p fs s goal none z k h lo fun d t st e own m r => hk d t r.2 st e own m r.1

theorem checkWith_ok {arms g w l code} (v : Valid g w) (cd) (ex : Extra) (size : ex.image.length = l.image)
    (dataSize : FitsData l.data ex.args.length) (known : ∀ as, arms = some as → ∀ a ∈ as, ∀ d z k,
      Resume w.low code cd {ex with ret := d} a.2 z (a.1.run g cd {ex with ret := d} k)) (p s goal z k)
    (h : checkWith arms g w l code p s goal = true)
    (hk : ∀ d t, goal = some t → (p.still = true → d = ex.ret) →
      Resume w.low code cd {ex with ret := d} t (Reach p.binds z) k) :
    Resume w.low code cd ex s z (p.run g cd ex k) :=
  checkFrom_ok v cd ex size dataSize known p [] s goal z k h (fun _ _ => .nil) hk

theorem check_ok {g w l code} (v : Valid g w) (cd) (ex : Extra) (size : ex.image.length = l.image) :
    ∀ p s goal z k, check g w l code p s goal = true →
      (∀ d t, goal = some t → (p.still = true → d = ex.ret) →
        Resume w.low code cd {ex with ret := d} t (Reach p.binds z) k) →
      Resume w.low code cd ex s z (p.run g cd ex k) :=
  checkWith_ok (l := {l with data := none}) v cd ex size rfl (by simp)

def accepts (a : Entry) (w : Witness) (l : Layout) (code : List Nat) :=
  upper a.nodes w && decide (l.image = 0) && check a.nodes w l code a.body ⟨0,[],[]⟩ none

theorem verified {a w l code} (h : accepts a w l code = true) (cd pre) :
    Runs cd pre code (a.run cd pre) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨u,size⟩,c⟩ := h
  have run := check_ok (upper_ok u) cd {} size.symm _ _ none (fun _ => True) (fun _ _ => .halts) c (by simp) Kernel.noEnv pre
    ⟨0,[],fun _ => 0⟩ trivial (fun _ => Nat.zero_lt_succ _) ⟨rfl,trivial,memOk_nil' _⟩
  rwa [Extra.full_ret] at run

theorem verifiedSource {f : Tx (List Nat)} {a : Entry} {w l code} (eq : f = a.run)
    (ok : accepts a w l code = true) (cd pre) : Runs cd pre code (f cd pre) := by
  subst f
  exact verified ok cd pre

end Tarn.Tx.DAG
