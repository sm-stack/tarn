/- That a program of blocks runs as the entry of a source does. The blocks are
   put together to one `Flow` again, each exit in the place of the `pass` it
   stands for, and that has to be the entry without its `method` marks. So a
   witness proposes where to cut and nothing trusts it.

   A program that calls a region is no such `Flow` and `follows` refuses it.
   What ties it to an entry has to be another proof that both run alike, and
   `Program.does_of` takes any. -/
import Tarn.Tx.Cfg
import Tarn.Tx.Tidy

namespace Tarn.Tx.DAG

/-- What follows a step that has one way on. -/
def Flow.rest? : Flow → Option Flow
  | .branch _ _ _ p | .read _ _ p | .write _ _ _ p | .log _ _ p | .require _ _ p | .method p | .arg _ _ p | .closed _ _ _ p
  | .ask _ _ _ p | .look _ _ p | .code _ _ _ p | .create _ _ _ _ p | .reply _ _ p | .loop _ _ p | .alias _ _ p
  | .built _ _ _ _ _ p => some p
  | _ => none

/-- `p` with `rest` where it goes on. An arm of a `branch` and a turn of a
    loop end where they did, and nothing goes on after bytes that end the
    call. The marks on the way are left out. -/
def Flow.splice : Flow → Flow → Flow
  | .pass,rest => rest
  | .method p,rest => p.splice rest
  | .choose i a b,rest => .choose i (a.splice rest) (b.splice rest)
  | .branch i a b p,rest => .branch i a b (p.splice rest)
  | .loop h a p,rest => .loop h a (p.splice rest)
  | .read q j p,rest => .read q j (p.splice rest)
  | .write t x y p,rest => .write t x y (p.splice rest)
  | .log d ts p,rest => .log d ts (p.splice rest)
  | .require i d p,rest => .require i d (p.splice rest)
  | .arg i j p,rest => .arg i j (p.splice rest)
  | .closed pc xs j p,rest => .closed pc xs j (p.splice rest)
  | .ask q x j p,rest => .ask q x j (p.splice rest)
  | .look q j p,rest => .look q j (p.splice rest)
  | .code a off js p,rest => .code a off js (p.splice rest)
  | .create a salt x j p,rest => .create a salt x j (p.splice rest)
  | .reply off j p,rest => .reply off j (p.splice rest)
  | .alias y j p,rest => .alias y j (p.splice rest)
  | .built b i s l o p,rest => .built b i s l o (cond o.ends .pass (p.splice rest))
  | p,_ => p

/-- What stands in the place of a `pass` may follow. A block goes on with the
    return buffer that it started with, so after a call the rest has to be
    `deaf`. A turn of a loop ends inside it. -/
def Flow.hands (deaf : Bool) : Flow → Bool
  | .next _ _ => false
  | .closed _ _ _ p | .ask _ _ _ p | .create _ _ _ _ p => deaf && p.hands deaf
  | .choose _ a b => a.hands deaf && b.hands deaf
  | .built _ _ _ _ o p => (o.still || deaf) && p.hands deaf
  | .read _ _ p | .write _ _ _ p | .log _ _ p | .require _ _ p | .method p | .arg _ _ p | .look _ _ p | .code _ _ _ p
  | .reply _ _ p | .alias _ _ p | .branch _ _ _ p | .loop _ _ p => p.hands deaf
  | _ => true

theorem splice_eval (v cd) (rest : Flow) (k : Tail) : ∀ (p : Flow) (ex : Extra), p.hands rest.deaf = true →
    (p.splice rest).eval v cd ex k = p.eval v cd ex (rest.eval v cd ex k)
  | .pass,_,_ => rfl
  | .method p,ex,h => splice_eval v cd rest k p ex h
  | .choose _ a b,ex,h => by
    simp only [Flow.hands,Bool.and_eq_true] at h
    simp only [Flow.splice,Flow.eval,splice_eval v cd rest k a ex h.1,splice_eval v cd rest k b ex h.2]
  | .branch _ _ _ p,ex,h | .loop _ _ p,ex,h | .read _ _ p,ex,h | .write _ _ _ p,ex,h | .log _ _ p,ex,h
  | .require _ _ p,ex,h | .arg _ _ p,ex,h | .look _ _ p,ex,h | .code _ _ _ p,ex,h | .reply _ _ p,ex,h
  | .alias _ _ p,ex,h => by
    simp only [Flow.splice,Flow.eval,splice_eval v cd rest k p ex h]
  | .closed _ _ _ p,ex,h | .ask _ _ _ p,ex,h | .create _ _ _ _ p,ex,h => by
    simp only [Flow.hands,Bool.and_eq_true] at h
    have on (d) := (splice_eval v cd rest k p {ex with ret := d} h.2).trans
      (congrArg (p.eval v cd {ex with ret := d}) (deaf_eval v cd ex d rest k h.1))
    simp only [Flow.splice,Flow.eval,on]
  | .built _ _ b _ o p,ex,h => by
    simp only [Flow.hands,Bool.and_eq_true] at h
    simp only [Flow.splice,Flow.eval]
    funext e s
    congr 1; funext e1 s1
    cases o <;> simp only [Out.eval,Out.ends,Out.still,Bool.true_or,Bool.false_or,Bool.cond_false] at h ⊢
    case ask =>
      have on (d) := (splice_eval v cd rest k p {ex with ret := d} h.2).trans
        (congrArg (p.eval v cd {ex with ret := d}) (deaf_eval v cd ex d rest k h.1))
      simp only [on]
    all_goals simp only [splice_eval v cd rest k p _ h.2]
  | .next _ _,_,h => by cases h
  | .revert _,_,_ | .buffer _ _,_,_ | .finish _,_,_ | .deploy _,_,_ | .destroys _,_,_ | .relay _,_,_ => rfl

/-! ### A fallback that is there once

A table in the order of a build (`Asking`) finds in several places that no
method is meant. It is a `branch` then, with the fallback after it, and each
such place is a `pass`. As a flow of blocks the fallback follows each of them,
over the same nodes, and one block can serve for all. -/

/-- The parts of a flow with a mark. -/
def Flow.methods : Flow → List Flow
  | .method p => p :: p.methods
  | .choose _ a b => a.methods ++ b.methods
  | .branch _ a b p => a.methods ++ b.methods ++ p.methods
  | .require _ _ p | .read _ _ p | .write _ _ _ p | .log _ _ p | .arg _ _ p | .closed _ _ _ p | .ask _ _ _ p | .look _ _ p
  | .create _ _ _ _ p
  | .built _ _ _ _ _ p
  | .code _ _ _ p | .reply _ _ p | .alias _ _ p => p.methods
  | .loop _ a p => a.methods ++ p.methods
  | _ => []

/-- The table `p` with `q` for each `pass`. The last one keeps the marks. -/
def Flow.refill (q bare : Flow) : (last : Bool) → Flow → Flow
  | last,.choose i a b => .choose i (refill q bare false a) (refill q bare last b)
  | last,.pass => cond last q bare
  | _,p => p

def Flow.opened : Flow → Flow
  | .choose i a p => .choose i a p.opened
  | .branch i a b q => .choose i (Flow.refill q (q.splice .pass) false a) (Flow.refill q (q.splice .pass) true b)
  | p => p

/-- `opened` does the same. -/
def Flow.opens : Flow → Bool
  | .choose _ _ p => p.opens
  | .branch _ a b q =>
    let bare := q.splice .pass
    let side (p : Flow) (last : Bool) :=
      let to := Flow.refill q bare last p
      to.hands true && p.hands bare.deaf && decide (to.splice .pass = p.splice bare)
    q.hands true && side a false && side b true
  | _ => true

theorem opened_eval (v cd) (ex : Extra) (k : Tail) : ∀ p : Flow, p.opens = true → p.opened.eval v cd ex k = p.eval v cd ex k
  | .choose _ _ p,h => by simp only [Flow.opened,Flow.eval,opened_eval v cd ex k p h]
  | .branch _ a b q,h => by
    simp only [Flow.opens,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hq,⟨ha,ha'⟩,ea⟩,⟨hb,hb'⟩,eb⟩ := h
    have rest : (q.splice .pass).eval v cd ex k = q.eval v cd ex k := splice_eval v cd .pass k q ex hq
    have side {p to : Flow} (h : to.hands true = true) (h' : p.hands (q.splice .pass).deaf = true)
        (e : to.splice .pass = p.splice (q.splice .pass)) : to.eval v cd ex k = p.eval v cd ex (q.eval v cd ex k) := by
      rw [← rest,← splice_eval v cd (q.splice .pass) k p ex h',← e]
      exact (splice_eval v cd .pass k to ex h).symm
    simp only [Flow.opened,Flow.eval,side ha ha' ea,side hb hb' eb]
  | .read _ _ _,_ | .write _ _ _ _,_ | .log _ _ _,_ | .require _ _ _,_ | .method _,_ | .arg _ _ _,_ | .closed _ _ _ _,_
  | .ask _ _ _ _,_ | .look _ _ _,_ | .code _ _ _ _,_ | .create _ _ _ _ _,_ | .reply _ _ _,_ | .alias _ _ _,_ | .loop _ _ _,_
  | .built _ _ _ _ _ _,_ | .next _ _,_ | .pass,_ | .revert _,_ | .buffer _ _,_ | .finish _,_ | .deploy _,_ | .destroys _,_ | .relay _,_ => rfl

/-- The entry whose blocks are those of `a`. -/
def Entry.opened (a : Entry) : Entry := ⟨a.nodes,a.body.opened⟩

theorem Entry.opened_same {a : Entry} (h : a.body.opens = true) : a.opened.Same a := by
  intro image args
  funext cd s
  unfold Entry.runWith Flow.run
  exact congrFun (congrFun (opened_eval _ _ _ _ a.body h) _) _

/-- Whether the table has such a fallback. -/
def Flow.shut : Flow → Bool
  | .choose _ _ p => p.shut
  | .branch _ a b _ => !(a.methods.isEmpty && b.methods.isEmpty)
  | _ => false

/-! ### The blocks as one flow -/

/-- What an exit stands for. Nothing follows a `stop`. -/
def Exit.flow (below : Nat → Flow) : Exit → Flow
  | .goto t => below t
  | .branch i a b => .choose i (below a) (below b)
  | _ => .pass

/-- All that a program does from label `n` on. -/
def flowFrom : List Block → Nat → Flow
  | [],_ => .pass
  | b::bs,n => cond (Nat.beq n bs.length) (b.body.splice (b.exit.flow (flowFrom bs))) (flowFrom bs n)

/-- No block calls a region, and each hands on what its exit goes on with. -/
def joined : List Block → Bool
  | [] => true
  | b::bs => (match b.exit with | .call _ _ _ _ => false | _ => true) &&
      b.body.hands (b.exit.flow (flowFrom bs)).deaf && joined bs

theorem flow_eval (v cd) : ∀ (bs : List Block), joined bs = true → ∀ n (ex : Extra),
    evalFrom v cd ex bs n (fun _ _ => .halts) = (flowFrom bs n).eval v cd ex fun _ _ => .halts
  | [],_,_,_ => rfl
  | b::bs,h,n,ex => by
    simp only [joined,Bool.and_eq_true] at h
    have rest n := flow_eval v cd bs h.2 n ex
    unfold evalFrom flowFrom
    split
    · rename_i eq
      rw [show Nat.beq n bs.length = true from Nat.beq_eq.mpr eq,Bool.cond_true,splice_eval v cd _ _ _ ex h.1.2]
      refine congrArg _ ?_
      cases hx : b.exit with
      | call => rw [hx] at h; cases h.1.1
      | stop | back => rfl
      | goto t => exact rest t
      | branch i x y => simp only [Exit.eval,Exit.flow,Flow.eval,rest]
    · rename_i ne
      rw [show Nat.beq n bs.length = false from Bool.eq_false_iff.mpr fun h => ne (Nat.beq_eq.mp h),Bool.cond_false]
      exact rest n

/-- The blocks, over the nodes of the entry, are the entry. -/
def follows (bs : List Block) (a : Entry) : Bool :=
  decide (flowFrom bs (bs.length-1) = a.body.splice .pass) && joined bs && a.body.hands true

theorem Program.same_entry {bs : List Block} {a : Entry} (h : follows bs a = true) (image args : List Nat) :
    (⟨a.nodes,bs⟩ : Program).runWith image args = a.runWith image args := by
  simp only [follows,Bool.and_eq_true,decide_eq_true_eq] at h
  funext cd s
  unfold Program.runWith Entry.runWith Flow.run
  dsimp only
  rw [flow_eval _ _ bs h.1.2,h.1.1,splice_eval _ _ .pass _ _ _ h.2]
  rfl

/-- The code, with an image of `n` bytes and the specified suffix, does what the
    entry says. No definition: the elaborator would unfold it and run the entry. -/
structure Does (code : List Nat) (n : Nat) (bound : Option Nat) (a : Entry) : Prop where
  runs (image args : List Nat) : image.length = n → FitsData bound args.length → ∀ cd pre,
    Runs cd pre (code ++ (image ++ args)) (a.runWith image args cd pre)

/-- The code of a program that is known to run as the entry. -/
theorem Program.does_of {p : Program} {a : Entry} {w l code info} (runs : p.runWith = a.runWith) (v : Valid p.nodes w)
    (start : p.starts info = true) (ok : stretchOk p.nodes w l code info p.blocks p.blocks.length = true) :
    Does code l.image l.data a :=
  ⟨fun image args size dataSize cd pre => runs ▸ p.runs_of v start ok image args size dataSize cd pre⟩

/-- The check is of `b`, a simpler entry that runs as `a` does. -/
theorem Program.does {a b : Entry} {bs : List Block} {w l code info n} (same : b.Same a) (v : Valid b.nodes w)
    (is : follows bs b = true) (start : (⟨b.nodes,bs⟩ : Program).starts info = true) (count : bs.length = n)
    (ok : stretchOk b.nodes w l code info bs n = true) : Does code l.image l.data a := by
  subst count
  exact Program.does_of (funext fun image => funext fun args => (Program.same_entry is image args).trans (same image args))
    v start ok

/-! ### Where to cut

Nothing here is proved: a wrong cut is refused. -/

/-- What comes before the first `choose` between methods, with a `pass` in its
    place, and then its word and its two ways. After a `branch` between methods
    the fallback follows them. -/
def Flow.door : Flow → Option (Flow × Nat × Flow × Flow × Option Flow)
  | .choose i a b => cond (a.methods.isEmpty && b.methods.isEmpty) none (some (.pass,i,a,b,none))
  | .method p => p.door
  | .branch i a b p => cond (a.methods.isEmpty && b.methods.isEmpty)
      (p.door.map fun (x,d) => (.branch i a b x,d)) (some (.pass,i,a,b,some p))
  | .loop h a p => p.door.map fun (x,d) => (.loop h a x,d)
  | .read q j p => p.door.map fun (x,d) => (.read q j x,d)
  | .write t x y p => p.door.map fun (z,d) => (.write t x y z,d)
  | .log d ts p => p.door.map fun (x,e) => (.log d ts x,e)
  | .require i d p => p.door.map fun (x,e) => (.require i d x,e)
  | .arg i j p => p.door.map fun (x,d) => (.arg i j x,d)
  | .closed pc xs j p => p.door.map fun (x,d) => (.closed pc xs j x,d)
  | .ask q y j p => p.door.map fun (x,d) => (.ask q y j x,d)
  | .look q j p => p.door.map fun (x,d) => (.look q j x,d)
  | .code a off js p => p.door.map fun (x,d) => (.code a off js x,d)
  | .create a salt y j p => p.door.map fun (x,d) => (.create a salt y j x,d)
  | .reply off j p => p.door.map fun (x,d) => (.reply off j x,d)
  | .alias y j p => p.door.map fun (x,d) => (.alias y j x,d)
  | .built b i s l o p => p.door.map fun (x,d) => (.built b i s l o x,d)
  | _ => none

/-- The bodies of the blocks with these exits, and the exits that are left. A
    block stands before those that it leads to, the way for a true test first. -/
partial def Flow.bodies : List Exit → Flow → List Flow × List Exit
  | [],_ => ([],[])
  | x::xs,p => match x,p.door with
    | .branch _ _ _,some (body,_,a,b,c) =>
      let (yes,xs) := a.bodies xs
      let (no,xs) := b.bodies xs
      let (rest,xs) := (c.map (·.bodies xs)).getD ([],xs)
      (body :: yes ++ no ++ rest,xs)
    | _,_ => ([p.splice .pass],xs)

/-- For each of `methods`, in that order, the block that it lies in, counted
    from `k`, and whether the block starts there. -/
partial def Flow.marks (xs : List Exit) (p : Flow) (k := 0) : List (Nat × Bool) :=
  let inside (p : Flow) (n : Nat) : List (Nat × Bool) := match p with
    | .method _ => (k,true) :: .replicate (n-1) (k,false)
    | _ => .replicate n (k,false)
  match xs,p.door with
  | .branch _ _ _::xs,some (_,_,a,b,c) =>
    let (yes,xs') := a.bodies xs
    let (no,rest) := b.bodies xs'
    let (x,y) := (a.marks xs (k+1),b.marks xs' (k+1+yes.length))
    let z := (c.map fun c => c.marks rest (k+1+yes.length+no.length)).getD []
    inside p (p.methods.length-x.length-y.length-z.length) ++ x ++ y ++ z
  | _,_ => inside p p.methods.length

/-- The blocks with these exits, if they are the entry. -/
def Entry.blocks (a : Entry) (xs : List (Exit × Info)) : Option (List Block) :=
  let bs := ((a.body.bodies (xs.map (·.1))).1.zip xs).map fun (p,x,_) => ⟨p,x⟩
  if bs.length == xs.length && follows bs a.opened then some bs else none

/-- The first proposal whose blocks are the entry. -/
def Entry.firstBlocks (a : Entry) (xss : List (List (Exit × Info))) : Option (List (Exit × Info)) :=
  xss.find? fun xs => (a.blocks xs).isSome

/-- info: 'Tarn.Tx.DAG.Entry.opened_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Entry.opened_same

/-- info: 'Tarn.Tx.DAG.Program.same_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Program.same_entry

/-- info: 'Tarn.Tx.DAG.Program.does_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Program.does_of

/-- info: 'Tarn.Tx.DAG.Program.does' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Program.does

end Tarn.Tx.DAG
