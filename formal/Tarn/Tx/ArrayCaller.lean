import Tarn.Tx.LocalCall

namespace Tarn.Tx.Procedure.ArrayCall
open DAG Kernel

/-- The child owns its code and a compact graph. The
    caller supplies the original Grow interval, never a proposed body. -/
structure Site where
  target : List Nat
  addr : Nat
  pc : Nat
  back : Nat
  count : Nat
  params : List Nat
  copy : Bool
  reuse : Bool
  home : Nat
  start : Nat
  done_ : Nat
  nodes : Nodes
  words : Witness
  used : List Nat
  layout : Layout
  names : Numbering

def Site.header (r : Site) := 32*r.count + 32*r.params.length

def Site.boundary (r : Site) (g : Nodes) (code : List Nat) (base top slot : Nat) (body : Grow) :=
  (Length.mk slot r.count).safe body &&
  crossing code r.target r.pc base r.count r.addr r.copy r.params.length r.reuse &&
  EVM.isDest code r.pc && EVM.isDest code r.back &&
  (g.take (top+1)).all (avoids body.binds)

def Site.projection (r : Site) (g : Nodes) (slot : Nat) (body : Grow) :=
  let m := r.names
  (operands body).any (fun ids => projected ⟨slot,r.count⟩ g r.nodes r.copy r.header r.used (ids ++ r.params) m)

def Site.carries (r : Site) (slot : Nat) (body : Grow) :=
  let m := r.names
  body.copies (pairing ⟨slot,r.count⟩ m r.used) (fun _ => true) (body.map m.move) none () &&
  allBelowB r.nodes.length (r.params.map m.move)

def Site.valid (r : Site) (g : Nodes) (code : List Nat) (base top slot : Nat) (body : Grow) :=
  let m := r.names
  r.boundary g code base top slot body && r.projection g slot body && r.carries slot body &&
  check r.nodes r.words r.layout r.target
    r.home r.count (m.move top) r.start r.done_ (body.map m.move) ((r.params.map m.move).map r.words.atN)

/-- Never keep a fact about memory overwritten by the returned words. -/
def Site.after (r : Site) (g : Nodes) (w : Witness) (code : List Nat) (body : Grow)
    (s : CState) : Option CState :=
  match s.tags with
  | .lit pc :: .lit back :: ts =>
    let tail := drop r.params.length ts
    let n := (w.low.takeWhile (avoids body.binds)).length
    if pc = r.pc ∧ back = r.back ∧ DAG.opcode code s.pc = some (.jump,s.pc+1) ∧
        DAG.operands g w ts r.params = true ∧ tail.all DAG.flat = true ∧ tail.all (lasting n) = true then
      some ⟨back,tail,[]⟩
    else none
  | _ => none

/-- A complete returning update, from the original buffer and saved
    scalar words through the child's checked loop to the continuation. -/
private theorem resumeUpdate {len : Length} {m : Numbering} {g f cd code target} {base addr pc stop back start done_ count home cursor : Nat}
    {copy reuse : Bool} {mem : Nat → Nat} {xs st ret params : List Nat} {own} {e : Env} {l body ids used}
    {ex : Extra} {k : Tail}
    (stub : crossing code target pc base count addr copy xs.length reuse = true)
    (saved : reuse = true → Cached cd (base+(32*count+32*xs.length)) mem)
    (pin : cd.chain.codeAt addr = target) (real : cd.Padded)
    (room : 32*count + 32*xs.length + (if copy then cd.size else 0) < W)
    (to_ : EVM.isDest code back = true)
    (gw : g.all wordy = true) (ops : operands body = some ids)
    (safe : len.safe body = true) (live : len.holds e)
    (projection : projected len g f copy (32*count + 32*xs.length) used ids m = true)
    (same : body.copies (pairing len m used) (fun _ => true) (body.map m.move) none () = true)
    {words : Witness} (localOk : Valid f words)
    (ok : check f words l target home count cursor start done_ (body.map m.move) (params.map words.atN) = true)
    (small : ∀ x ∈ xs, x < W)
    (args : Rel (TagOk P (input copy cd mem base (32*count) addr xs).toCall noLoops (m.start e) words.low) ((params.map words.atN).map Tag.is) xs)
    (bounded : Bounded e) (held : Held g cd (.first base) (stop : Nat) e mem)
    (size : (contents e).length = 32*count)
    (stable : (g.take (stop+1)).all (avoids body.binds) = true)
    (next : ∀ u ys m, Updated body.binds e u → contents u = wordsBytes ys →
      Held g cd (.first base) (stop : Nat) u m → (∀ i, i < base → m i = mem i) →
      (copy = true → Cached cd (base+(32*count+32*xs.length)) m) →
      EVM.From cd code (EVM.frame ⟨back,st,m⟩ own (wordsBytes ys)) (k u own)) :
    EVM.From cd code (EVM.frame ⟨pc,back::(xs ++ st),mem⟩ own ret)
      (body.eval (value g cd) cd ex k e own) := by
  have bytes : Bytes (contents e) := by
    intro b h
    have data := held.2.1
    rw [← data] at h
    exact bytesAt_lt _ _ _ _ h
  have eq : Agrees len m g f cd (input copy cd mem base (32*count) addr xs) used :=
    projected_ok gw projection real room
  have equiv := local_eval gw eq bounded live same
  obtain ⟨u,ys,hu,rfl,words,parent,child⟩ := run_update (cd := cd) gw ops safe live bounded bytes size
  unfold Grow.eval
  rw [parent cd rfl]
  have top : value g cd u stop = base + 32 * ys.length := by
    have old : value g cd e stop = base + (contents e).length := held.1.1
    rw [← size,← old,← fill_value gw cd e u.arr stop]
    exact steady stable (Nat.lt_succ_self _) hu.same
  have data := argument held copy addr xs
  rw [size] at data
  have runs := check_ok localOk ok (slots _ _ _ _ _ _ small) args (fun j => bounded (m.back j)) size data
  rw [← equiv,child (input copy cd mem base (32*ys.length) addr xs) rfl] at runs
  exact crossing_ok (failure := none) stub saved pin room to_ runs top words (next u ys · hu words)

private theorem parameters {g f cd call e ids n m} (eq : Agrees n m g f cd call ids) (live : n.holds e)
    (gw : g.all wordy = true) (he : Bounded e) (params : List Nat)
    (mem : ∀ i ∈ params, i ∈ ids)
    {words : Witness} (v : Valid f words) (bound : allBelowB f.length (params.map m.move) = true) :
    Rel (TagOk P call.toCall noLoops (m.start e) words.low) (((params.map m.move).map words.atN).map Tag.is)
      (params.map (value g cd e)) := by
  induction params with
  | nil => trivial
  | cons i xs ih =>
    obtain ⟨lt,rest⟩ := Bool.and_eq_true_iff.mp bound
    have same := eq e _ (m.initial he live) i (mem _ List.mem_cons_self)
    exact ⟨⟨same.trans (v.refines call (m.start e) (m.move i) (fun j => he (m.back j)) (of_decide_eq_true lt)).symm,
      value_lt gw he cd i⟩,ih (fun _ h => mem _ (List.mem_cons_of_mem _ h)) rest⟩

theorem Site.call {g w code base top slot body s t cd} {r : Site} {ex : Extra}
    (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (valid : r.valid g code base top slot body = true)
    (jump : r.after g w code body s = some t)
    (localOk : Valid r.nodes r.words) (pin : cd.chain.codeAt r.addr = r.target) (real : cd.Padded)
    (room : r.header + (if r.copy then cd.size else 0) < W)
    (free : slot ∉ body.binds) (empty : ex.image = []) (args : ex.args = [])
    (fs : List Nat) (z : Env → Prop) (k : Tail)
    (fit : ∀ e, z e → Low g cd e fs ∧ (contents e).length = 32*r.count ∧ e.word slot = r.count)
    (next : ∀ d, GoingWith (fun mem => r.copy = true → Cached cd (base+r.header) mem) g w (.first base) top code cd {ex with ret := d} t
      (fun e => Low g cd e (kept g body.binds fs) ∧ (contents e).length = 32*r.count ∧ e.word slot = r.count) k) :
    GoingWith (fun mem => r.reuse = true → Cached cd (base+r.header) mem) g w (.first base) top code cd ex s z (body.eval (value g cd) cd ex k) := by
  intro e own m hz he hm hh cached
  simp only [Site.valid,Site.boundary,Site.projection,Site.carries,Bool.and_eq_true,Option.any_eq_true] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨safe,stub⟩,dest⟩,back⟩,stable⟩,ids,ops,proj⟩,same,bound⟩,checked⟩ := valid
  unfold Site.after at jump
  split at jump <;> try contradiction
  rename_i pc ret ts tags
  dsimp only at jump
  split at jump <;> try contradiction
  rename_i tests
  obtain ⟨rfl,rfl,j,inputs,flat_,steady_⟩ := tests
  cases jump
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨x,xs,hx,first,rest⟩ := rel_cons stack
  obtain ⟨y,ys,hy,second,words⟩ := rel_cons rest
  change x = r.pc at first
  change y = r.back at second
  obtain ⟨st,hy',tail⟩ := pop v inputs he words
  rw [hy,hy',first,second] at hx
  rw [DAG.opcode_eq] at j
  rw [Extra.full,empty,args,List.append_nil,List.append_nil]
  refine onward (m' := EVM.frame ⟨r.pc,r.back :: (r.params.map (value g cd e) ++ st),m.mem⟩ own ex.ret) ?_ ?_
  · simp [EVM.step,EVM.frame,hm.1,j,hx,EVM.execute,dest]
  let names := r.names
  have projection : projected ⟨slot,r.count⟩ g r.nodes r.copy r.header r.used ids names = true := by
    simp only [projected,projectedAt,List.all_append,Bool.and_eq_true] at proj ⊢
    exact ⟨proj.1.1,proj.2⟩
  have member : ∀ i ∈ r.params, i ∈ r.used := by
    simp only [projected,projectedAt,List.all_append,Bool.and_eq_true] at proj
    exact fun i h => usedBy_mem (List.all_eq_true.mp proj.1.2 i h)
  obtain ⟨low,len,live⟩ := fit e hz
  refine resumeUpdate (m := names) (cursor := names.move top) (l := r.layout) (home := r.home)
    (start := r.start) (done_ := r.done_) (params := r.params.map names.move)
    (reuse := r.reuse) (by rw [List.length_map]; exact stub) (by rw [List.length_map]; exact cached) pin real (by rw [List.length_map]; exact room) back gw ops safe live
    (by rw [List.length_map]; exact projection) same localOk checked ?_ ?_ he hh len stable ?_
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact value_lt gw he cd i
  · unfold input
    rw [List.length_map]
    exact parameters (projected_ok gw proj real room) live gw he _ member localOk bound
  intro u ans mem update _ held _ fresh
  rw [List.length_map] at fresh
  have kept_ := kept_ok (low_fill gw low) update.same
  have st' := lasting_stack (taken _ _) update.same steady_ (flat_stack lw flat_ tail)
  have runs := next (wordsBytes ans) u own ⟨r.back,st,mem⟩ ⟨kept_,(update.len rfl).trans len,
    Length.keep (n := ⟨slot,r.count⟩) (e := refill e u.arr) live update.same free⟩
    update.bounded ⟨rfl,st',memOk_nil' _⟩ held fresh
  simpa only [Extra.full,empty,args,List.append_nil] using runs

def finishFlow (g : Nodes) (w : Witness) (l : Layout) (code : List Nat)
    (base : Nat) (xs : Lead) (o : DAG.Out) (p : Flow) (fs : List Nat) (stop : Stop) (size : Nat) (s : CState) :=
  o.check g w code (atLit (xs.lies g w base stop size s)) (elem · fs) s fun r =>
    (shut r).any fun t => checkFrom none g w l code p (kept g o.binds fs) t none

private def following (g : Nodes) (cd : TxCall) (xs : Lead) (o : DAG.Out) (p : Flow) (k : Tail) (e : Env) :=
  o.eval (value g cd) cd {} (fun a => xs.bytes (value g cd a) ++ contents a)
    fun d u => p.eval (value g cd) cd {ret := d} k (refill u e.arr)

private theorem finishFlow_ok {g w code base xs o fs stop size s cd d} {l : Layout} {p : Flow}
    (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (image : l.image = 0) (data : l.data = some 0) (quiet : p.deaf = true)
    (ok : finishFlow g w l code base xs o p fs stop size s = true)
    (z : Env → Prop) (low : ∀ a, z a → Low g cd a fs) (k e) :
    Going g w (.first base) stop code cd {ret := d} s z (following g cd xs o p k e) := by
  unfold following
  rw [← Out.eval_ret _ cd {} d _ o (fun d u => p.eval (value g cd) cd {ret := d} k (refill u e.arr)) _
    (fun _ => by funext a; rw [deaf_eval _ _ {} d p k quiet]) (fun _ => rfl)]
  intro a own m hz he hm hh
  refine Out.check_ok (ex := {ret := d}) v ok (fun _ h => low a hz _ (elem_in h)) he hm
    (fun off len x n lies ho hn => ?_) fun ret t h _ u own' m' same hu ht _ => ?_
  · cases off <;> try contradiction
    cases ho
    exact Lead.lies_ok v gw lies he hm hh.1.1 hh.2.1 hn
  obtain ⟨t',exit,rest⟩ := Option.any_eq_true _ _ |>.mp h
  exact shut_ok (z := (u = ·)) (a := e.arr) (z' := fun a => Low g cd a (kept g o.binds fs)) lw exit
    (by rintro _ rfl; exact low_fill gw (kept_ok (low a hz) same))
    (checkFrom_ok v cd {ret := ret} image.symm (by rw [data]; rfl) (by simp) p _ t' none _ k rest
      (fun _ h => h) (by simp)) u own' m' rfl hu ht

/-- Each distance counts complete source operations after the previous
    return, or after the zero fill for the first call. -/
structure Interval where
  site : Site
  skip : Nat
  steps : Nat

def deployed (cd : TxCall) : List Interval → Prop
  | [] => True
  | c::cs => Valid c.site.nodes c.site.words ∧ cd.chain.codeAt c.site.addr = c.site.target ∧ deployed cd cs

def largest : List Interval → Nat
  | [] => 0
  | c::cs => max (if c.site.copy then c.site.header else 0) (largest cs)

/-- A suffix can pass through argument setup below the buffer. Any
    intervening Grow step invalidates it, as does a different header. -/
def copies : Bool → Nat → List Interval → Bool
  | _,_,[] => true
  | saved,header,c::cs =>
    decide (c.site.reuse = true → saved = true ∧ c.site.copy = true ∧
      c.skip = 0 ∧ header = c.site.header) &&
    copies c.site.copy c.site.header cs

namespace Local

/-- The site points at a definition shared by all calls of this helper. -/
inductive Route where
  | last
  | call (skip steps : Nat) (site : Site) (next : Route)

  | before (steps : Nat) (next : Route)
  | round (steps : Nat) (inside next : Route)

def Route.children : Route → List Child
  | .last => []
  | .call _ _ r next => r.child :: next.children
  | .before _ next => next.children
  | .round _ inner next => inner.children ++ next.children

def AllChecked (code : List Nat) : List Child → Prop
  | [] => True
  | c::cs => Proven c code ∧ Valid c.nodes c.words ∧ AllChecked code cs

def Evidence (code : List Nat) (r : Route) := AllChecked code r.children

private theorem all_append {code xs ys} (h : AllChecked code (xs ++ ys)) :
    AllChecked code xs ∧ AllChecked code ys := by
  induction xs with
  | nil => exact ⟨trivial,h⟩
  | cons a xs ih =>
    obtain ⟨ok,v,rest⟩ := h
    exact ⟨⟨ok,v,(ih rest).1⟩,(ih rest).2⟩

structure Window where
  base : Nat
  top : Nat
  count : Nat
  slot : Nat

def Window.bound (a : Window) := a.base + 32*a.count + 1

structure Cut where
  before : Grow
  body : Grow
  after : Grow

def Cut.arrive (b : Cut) (a : Window) (r : Site) (g : Nodes) (w : Witness) (code : List Nat)
    (fs : List Nat) (stop : Stop) (_ : Nat) (t : CState) : Option Spot := do
  if stop = (a.top : Stop) then
    return (kept g b.body.binds fs,← r.after g w code b.body t)
  else none

def Cut.safe (b : Cut) (a : Window) (r : Site) (g : Nodes) (l : Layout) (rest : Grow) :=
  decide (a.count = r.child.count ∧ a.slot ∉ b.before.binds ∧
    rest.binds = b.before.binds ++ (b.body.binds ++ b.after.binds) ∧
    (rest.still = true → b.after.still = true) ∧
    r.child.layout.data.map (r.child.layout.image + ·) = l.data.map (l.image + ·)) &&
  b.before.still && b.body.still && (g.take (a.top+1)).all (avoids b.before.binds)

def backEdge (g : Nodes) (w : Witness) (code : List Nat) (a : Window) (back : CState)
    (js ys : List Nat) : Last := fun _ stop _ t =>
  decide (stop = (a.top : Stop)) && endsB g w stop a.top code t back js ys

def windows (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) (a : Window) (fin : Last) :
    Route → Grow → List Nat → CState → Bool
  | .last,p,fs,s =>
    p.check g w code a.base (l.way w code a.base) fin ⟨none,a.bound,[]⟩ fs a.top a.bound s none
  | .call skip steps r more,p,fs,s =>
    (p.splitAt a.top skip).any fun (before,mid) =>
      (mid.splitAt a.top steps).any fun (body,after) =>
        let b : Cut := ⟨before,body,after⟩
        b.safe a r g l p && r.valid g code a.base a.top a.slot body &&
        before.check g w code a.base (l.way w code a.base) (fun facts stop size t =>
          (b.arrive a r g w code facts stop size t).any fun y =>
            windows g w l code a fin more after y.1 y.2)
          ⟨none,a.bound,[]⟩ fs a.top a.bound s none

  | .before n more,p,fs,s =>
    (p.splitAt a.top n).any fun (pre,rest) =>
      pre.still && (g.take (a.top+1)).all (avoids pre.binds) &&
      decide (a.slot ∉ pre.binds ∧ p.binds = pre.binds ++ rest.binds ∧
        (p.still = true → rest.still = true)) &&
      pre.check g w code a.base (l.way w code a.base) (fun facts stop _ t =>
        decide (stop = (a.top : Stop)) && windows g w l code a fin more rest facts t)
        ⟨none,a.bound,[]⟩ fs a.top a.bound s none
  | .round n inner more,p,fs,s =>
    match p with
    | .loop h top (.bytes 0) body rest =>
      (body.splitAt a.top n).any fun (part,end_) =>
        match end_ with
        | .next js ys =>
          decide (top = a.top ∧ a.slot ∉ h.ids ∧ body.binds = part.binds ++ js) && part.still &&
          (g.take (a.top+1)).all (avoids part.binds) &&
          (p.round g w l code a.base ⟨none,a.bound,[]⟩ ⟨fs,a.top,a.bound,s⟩).any fun r =>
            let known := tallied g h (kept g h.ids fs)
            windows g w l code a (backEdge g w code a r.2.2.head js ys)
              inner part (h.test :: known) r.1.1.s &&
            windows g w l code a fin more rest known r.1.2.s
        | _ => false
    | _ => false

theorem reach_append {xs ys : List Nat} {z y : Env → Prop} {e}
    (h : ∀ b, y b → ReachB xs z b) (k : ReachB ys y e) : ReachB (xs ++ ys) z e := by
  obtain ⟨b,bs,hb,t⟩ := k
  obtain ⟨a,_,ha,s⟩ := h b hb
  exact ⟨a,bs,ha,(same_refill s bs).trans t (fun _ => List.mem_append_left _) (fun _ => List.mem_append_right _)⟩

-- The uninterrupted buffer checker proves this internally. A local
-- window splits that run, so re-establish the same fact at both exits
-- of loop_open, using only tests that survived the head bindings.
private theorem indexLow {g cd e fs} {h : Head} (low : Low g cd e fs)
    (le : value g cd e h.i ≤ value g cd e h.count) (lt : ∀ i, value g cd e i < W) :
    Low g cd e (tallied g h fs) := by
  unfold tallied
  cases few_ : few (bare g) fs h.count
  · exact low
  apply low.note
  refine Nat.lt_of_le_of_lt le ?_
  rcases Bool.or_eq_true_iff.mp few_ with mem | bound
  · exact low.small _ (elem_in mem)
  refine Nat.lt_of_le_of_lt ?_ (Nat.blt_eq.mp bound)
  generalize h.count = n
  have stated_ : value g cd e n ≤ stated (bare g) fs n := by
    unfold stated
    split
    · rename_i m nd
      exact Nat.le_of_eq (Kernel.den_num _ _ _ _ _ (ctx_node (bare_ok g) nd))
    refine List.foldlRecOn (motive := (value g cd e n ≤ ·)) fs _ ?_ ?_
    · cases mem : elem n fs
      · exact Nat.le_of_lt (lt n)
      · exact Nat.le_of_lt (low.small _ (elem_in mem))
    intro b prev t mem
    have yes := low.tests t mem
    unfold limit
    dsimp only
    split
    · rename_i p q test
      split
      · rename_i m num
        cases hit : Nat.beq p n && Nat.blt p t && Nat.blt q t
        · exact prev
        simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at hit
        obtain ⟨⟨rfl,lp⟩,lq⟩ := hit
        refine Bounds.le_least ?_ prev
        have eq : value g cd e t = if value g cd e p < value g cd e q then 1 else 0 :=
          Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node (bare_ok g) test)
            (⟨lp,lq,trivial⟩ : allBelow _ [_,_])
        specialize yes (by unfold DAG.isTest; rw [test])
        rw [eq,show value g cd e q = m from Kernel.den_num _ _ _ _ _ (ctx_node (bare_ok g) num)] at yes
        split at yes <;> omega
      · exact prev
    · rename_i y test
      split
      · rename_i p q cmp
        split
        · rename_i m num
          cases hit : Nat.beq q n && Nat.blt y t && Nat.blt p y && Nat.blt q y
          · exact prev
          simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at hit
          obtain ⟨⟨⟨rfl,ly⟩,lp⟩,lq⟩ := hit
          refine Bounds.le_least ?_ prev
          have eq : value g cd e t = if value g cd e y = 0 then 1 else 0 :=
            Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node (bare_ok g) test)
              (⟨ly,trivial⟩ : allBelow _ [_])
          have cmp' : value g cd e y = if value g cd e p < value g cd e q then 1 else 0 :=
            Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node (bare_ok g) cmp)
              (⟨lp,lq,trivial⟩ : allBelow _ [_,_])
          specialize yes (by unfold DAG.isTest; rw [test])
          rw [eq,cmp',show value g cd e p = m from Kernel.den_num _ _ _ _ _ (ctx_node (bare_ok g) num)] at yes
          split at yes <;> split at yes <;> omega
        · exact prev
      · exact prev
    · exact prev
  unfold atMost
  dsimp only
  cases Nat.ble (stated (bare g) fs n) (2^64)
  · cases Nat.ble (bounds (bare g) fs 8 n).hi (2^160)
    · cases Nat.blt (Bounds.rounded (bare g) (bounds (bare g) fs 6) 5 n) (2^160)
      · exact stated_
      · exact Bounds.le_least stated_ (Bounds.rounded_ok (bounds_ok low lt 6) lt 5 n)
    · exact Bounds.le_least stated_ (bounds_ok low lt 8 n).2
  · exact stated_

theorem windows_ok {g w l code a fin route p fs s}
    (proof : Evidence code route) (ok : windows g w l code a fin route p fs s = true) :
    Windows g w l code a.base a.top a.count (some a.slot) fin p fs s := by
  induction route generalizing fin p fs s with
  | last => exact Windows.last ok
  | call skip steps r more ih =>
    simp only [windows,Option.any_eq_true,Prod.exists,Bool.and_eq_true,decide_eq_true_eq,Cut.safe] at ok
    obtain ⟨before,mid,left,body,after,right,⟨⟨⟨⟨⟨count,free,ids,quiet,data⟩,still⟩,unchanged⟩,stable⟩,valid⟩,pre⟩ := ok
    obtain ⟨child,cert,post⟩ := proof
    intro cd ex v gw lw suffix z k fit last
    intro init own state hi bound at_ filled
    rw [← Grow.splitAt_eval left _ _ _ _ (by simp [still]),
      ← Grow.splitAt_eval right _ _ _ _ (by simp [unchanged])]
    refine Windows.last (l := l) (count := a.count) (slot := some a.slot) (top := a.top)
      pre cd ex v gw lw suffix (init = ·) _
      (by rintro _ rfl; exact fit init hi) ?_ init own state rfl bound at_ filled
    intro d hd facts stop size t y exit seen
    rw [hd still]
    obtain ⟨spot,jump,run⟩ := (Option.any_eq_true _ _).mp exit
    unfold Cut.arrive at jump
    split at jump <;> try contradiction
    rename_i eq
    subst stop
    obtain ⟨u,arrive,jump⟩ := Option.bind_eq_some_iff.mp jump
    cases jump
    intro b owner m hb he hm held
    obtain ⟨low,orig,arr,hz,changed⟩ := seen b hb
    subst orig
    have len : (contents b).length = 32*r.child.count := by
      have cur := steady (cd := cd) stable (Nat.lt_succ_self _) changed
      rw [fill_value gw] at cur
      have top : value g cd init a.top = a.base + 32*a.count := by
        rw [← (fit init hi).2.1]; exact filled.1.1
      rw [top,count] at cur
      exact Nat.add_left_cancel ((show value g cd b a.top = a.base + (contents b).length from held.1.1).symm.trans cur)
    have live := Length.keep (n := ⟨a.slot,a.count⟩) (e := refill init arr)
      ((fit init hi).2.2 a.slot rfl) changed free
    refine Site.invoke v gw lw child cert (data.trans suffix) valid arrive facts (b = ·) _
      (by rintro _ rfl; exact ⟨low,len,Eq.trans live count⟩) ?_ b owner m rfl he hm held
    refine ih post run cd ex v gw lw suffix _ k ?_ ?_
    · intro e h
      rw [count]
      exact ⟨h.1,h.2.1,by rintro _ h'; cases h'; exact h.2.2.1⟩
    intro d hd f stop n t y ok' got
    refine last d (fun h => hd (quiet h)) f stop n t y ok' ?_
    intro e hy
    obtain ⟨low,u,bs,hu,change⟩ := got e hy
    refine ⟨low,?_⟩
    rw [ids]
    exact reach_append (y := (b = ·)) (by rintro _ rfl; exact ⟨init,arr,hi,changed⟩)
      (reach_append (y := (u = ·)) (by rintro _ rfl; exact hu.2.2.2) ⟨u,bs,rfl,change⟩)

  | before n more ih =>
    simp only [windows,Option.any_eq_true,Prod.exists,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨pre,rest,split,⟨⟨still,stable⟩,free,ids,quiet⟩,run⟩ := ok
    intro cd ex v gw lw suffix z k fit last init own m hi bound at_ filled
    rw [← Grow.splitAt_eval split _ _ _ _ (by simp [still])]
    refine Windows.last (l := l) (count := a.count) (slot := some a.slot) (top := a.top)
      run cd ex v gw lw suffix (init = ·) _ (by rintro _ rfl; exact fit init hi) ?_ init own m rfl bound at_ filled
    intro d hd facts stop size t y exit seen
    rw [hd still]
    obtain ⟨eq,h⟩ := Bool.and_eq_true_iff.mp exit
    cases of_decide_eq_true eq
    intro b owner state hb he hm held
    obtain ⟨low,orig,arr,rfl,changed⟩ := seen b hb
    have len : (contents b).length = 32*a.count := by
      have cur := steady (cd := cd) stable (Nat.lt_succ_self _) changed
      rw [fill_value gw,show value g cd init a.top = a.base + 32*a.count by
        rw [← (fit init hi).2.1]; exact filled.1.1] at cur
      exact Nat.add_left_cancel ((show value g cd b a.top = a.base + (contents b).length from held.1.1).symm.trans cur)
    refine ih proof h cd ex v gw lw suffix (b = ·) k ?_ ?_ b owner state rfl he hm held
    · rintro _ rfl
      refine ⟨low,len,?_⟩
      rintro _ ⟨⟩
      exact Length.keep (n := ⟨a.slot,a.count⟩) (e := refill init arr) ((fit init hi).2.2 _ rfl) changed free
    intro d hd f stop n t y h got
    refine last d (fun h => hd (quiet h)) f stop n t y h ?_
    intro e hy
    rw [ids]
    exact ⟨(got e hy).1,reach_append (by rintro _ rfl; exact ⟨init,arr,hi,changed⟩) (got e hy).2⟩
  | round n inner more turn tail =>
    unfold windows at ok
    split at ok <;> try contradiction
    rename_i h top body rest
    obtain ⟨⟨part,end_⟩,split,ok⟩ := (Option.any_eq_true _ _).mp ok
    cases end_ <;> try contradiction
    rename_i js ys
    obtain ⟨pre,ok⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨pre,stable⟩ := Bool.and_eq_true_iff.mp pre
    obtain ⟨safe,still⟩ := Bool.and_eq_true_iff.mp pre
    obtain ⟨rfl,free,ids⟩ := of_decide_eq_true safe
    obtain ⟨r,step,both⟩ := (Option.any_eq_true _ _).mp ok
    obtain ⟨inside,after⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨t,j,u,ht,head,pace,flat_,mem,hu,fork,back⟩ := Grow.fixedRound step
    obtain ⟨kids,post⟩ := all_append (xs := inner.children) (ys := more.children) proof
    intro cd ex v gw lw suffix z k fit last
    let way := way_ok (l := l) (code := code) (base := a.base) (cd := cd) v
    let fixed := fun (arr : Nat → List Nat) => (arr 0).length = 32*a.count
    have facts {e} (hr : ReachB h.ids z e) :
        Low g cd e (kept g h.ids fs) ∧ ∀ i, some a.slot = some i → e.word i = a.count := by
      obtain ⟨a',bs,ha,same⟩ := hr
      refine ⟨kept_ok (low_fill gw (fit a' ha).1) same,?_⟩
      rintro _ ⟨⟩
      exact same.word free |>.trans ((fit a' ha).2.2 _ rfl)
    unfold Grow.eval
    rw [Grow.run]
    refine way.go rfl ht (loop_open (R := (ex.ret = ·)) (I := fun _ _ => fixed) (J := fixed)
      v head pace ⟨flat_,mem,lw⟩ back (fun _ _ _ => .inl rfl)
      (fun e he _ => (fit e he).2.1) (fun _ _ => id)
      (fun d z k ha hb => way.go rfl hu (loopFork_open v fork ha hb)) ?_ ?_ rfl)
    · rintro d rfl count m lt y out next known _ on
      rw [← Grow.splitAt_run split _ _ _ out next (by simp [still]) (by intros; rfl)]
      intro init own state hi bound here filled
      refine turn kids inside cd ex v gw lw suffix (init = ·) _ ?_ ?_ init own state rfl bound here filled
      · rintro e rfl
        obtain ⟨hr,len,test,le,lt⟩ := known init hi
        have low := indexLow (h := h) (facts hr).1 le (value_lt gw lt cd)
        exact ⟨low.test (Grow.testBound head) test,len,(facts hr).2⟩
      intro d hd f stop size t z' edge seen
      rw [hd still]
      obtain ⟨eq,ends⟩ := Bool.and_eq_true_iff.mp edge
      cases of_decide_eq_true eq
      intro state' owner m' hz he hm held
      refine ends_open v ends (Going.mono (z' := Reach js (state' = ·)) ?_ (on ex.ret rfl))
        state' owner m' rfl he hm held
      rintro b ⟨a',rfl,same⟩
      obtain ⟨_,e,bs,rfl,change⟩ := seen state' hz
      have reached : ReachB body.binds y b := by
        rw [ids]
        exact ⟨init,bs,hi,change.trans same (fun _ => List.mem_append_left _) (fun _ => List.mem_append_right _)⟩
      refine ⟨reached,?_⟩
      unfold fixed
      rw [same_arr same]
      have cur := steady (cd := cd) stable (Nat.lt_succ_self _) change
      rw [fill_value gw,show value g cd init a.top = a.base + (contents init).length from filled.1.1] at cur
      exact (Nat.add_left_cancel ((show value g cd state' a.top = a.base + (contents state').length from
        held.1.1).symm.trans cur)).trans (known init hi).2.1
    · rintro d rfl
      refine tail post after cd ex v gw lw suffix _ k ?_ ?_
      · intro e he
        obtain ⟨hr,len,le,lt⟩ := he
        exact ⟨indexLow (facts hr).1 le (value_lt gw lt cd),len,(facts hr).2⟩
      intro d hd f stop size t y ok' seen
      refine last d (fun ok => hd (Bool.and_eq_true_iff.mp ok).2) f stop size t y ok' ?_
      intro e he
      exact ⟨(seen e he).1,reach_append (fun _ h => h.1) (seen e he).2⟩

end Local

/-- Keep every crossing in the same open array. Only the current
    interval may change the live words of the caller. -/
def passages (g : Nodes) (w : Witness) (l : Layout) (code : List Nat)
    (base top slot count : Nat) (xs : Lead) (o : DAG.Out) (p : Flow) :
    List Interval → List Local.Route → Grow → List Nat → CState → Bool
  | [],paths,rest,fs,s =>
    p.deaf && Local.windows g w l code ⟨base,top,count,slot⟩ (finishFlow g w l code base xs o p)
      (paths.headD .last) rest fs s
  | c::cs,paths,rest,fs,s =>
    (rest.splitAt top c.skip).any fun (before,mid) =>
      (mid.splitAt top c.steps).any fun (body,after) =>
        decide (count = c.site.count ∧ c.site.header < W ∧ slot ∉ before.binds ∧ slot ∉ body.binds) &&
        before.still && after.deaf && (g.take (top+1)).all (avoids before.binds) &&
        c.site.valid g code base top slot body &&
        Local.windows g w l code ⟨base,top,count,slot⟩ (fun facts stop _ t =>
          decide (stop = (top : Stop)) && (c.site.after g w code body t).any fun u =>
            passages g w l code base top slot count xs o p cs paths.tail after (kept g body.binds facts) u)
          (if c.site.reuse then .last else paths.headD .last) before fs s

def windows (g : Nodes) (w : Witness) (l : Layout) (code : List Nat)
    (base top slot count : Nat) (xs : Lead) (o : DAG.Out) (p : Flow) (cs : List Interval) :=
  passages g w l code base top slot count xs o p cs []

def Routes (code : List Nat) (paths : List Local.Route) :=
  Local.AllChecked code (paths.flatMap Local.Route.children)

private theorem routes_split {code paths} (h : Routes code paths) :
    Local.Evidence code (paths.headD .last) ∧ Routes code paths.tail := by
  cases paths with
  | nil => exact ⟨trivial,trivial⟩
  | cons a b => exact Local.all_append (xs := a.children) (ys := b.flatMap Local.Route.children) h

private theorem noCache {g w gr stop code cd ex s z k} {I : (Nat → Nat) → Prop} (init : ∀ mem, I mem)
    (go : GoingWith I g w gr stop code cd ex s z k) : Going g w gr stop code cd ex s z k :=
  fun e own m hz he hm hh => go e own m hz he hm hh (init _)

theorem passages_ok {g w code base top slot count fs s cs} {rest : Grow} {xs : Lead} {o : DAG.Out}
    {p : Flow} {cd : TxCall} {l : Layout} (d : List Nat)
    (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (image : l.image = 0) (data : l.data = some 0)
    (pin : deployed cd cs) (real : cd.Padded) (room : cd.size + largest cs < W)
    {saved : Bool} {header : Nat} (schedule : copies saved header cs = true)
    {paths} (kids : Routes code paths)
    (ok : passages g w l code base top slot count xs o p cs paths rest fs s = true)
    (z : Env → Prop) (fit : ∀ a, z a → Low g cd a fs ∧ (contents a).length = 32*count ∧ a.word slot = count) (k e) :
    GoingWith (fun mem => saved = true → Cached cd (base+header) mem) g w (.first base) top code cd {ret := d} s z
      (rest.eval (value g cd) cd {ret := d} (following g cd xs o p k e)) := by

  induction cs generalizing d rest fs s z saved header paths with
  | nil =>
    obtain ⟨quiet,post⟩ := Bool.and_eq_true_iff.mp ok
    intro a own m hz he hm held _
    refine Local.windows_ok (routes_split kids).1 post cd {ret := d} v gw lw (by simp [image,data]) z _
      ?_ ?_ a own m hz he hm held
    · intro b hb
      exact ⟨(fit b hb).1,(fit b hb).2.1,by rintro _ ⟨⟩; exact (fit b hb).2.2⟩
    exact fun _ _ _ _ _ _ z h seen => finishFlow_ok v gw lw image data quiet h z (fun b hb => (seen b hb).1) k e
  | cons c cs ih =>
    simp only [passages,Option.any_eq_true,Prod.exists,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨before,mid,first,body,after,second,⟨⟨⟨⟨⟨same,small,preFree,bodyFree⟩,still⟩,deaf⟩,stable⟩,valid⟩,stepsOk⟩ := ok
    rw [largest] at room
    have tailRoom : cd.size + largest cs < W := by omega
    have fits : c.site.header + (if c.site.copy then cd.size else 0) < W := by
      split <;> rename_i h <;> simp [h] at room ⊢ <;> omega
    rw [deployed] at pin
    simp only [copies,Bool.and_eq_true,decide_eq_true_eq] at schedule
    obtain ⟨available,tail⟩ := schedule
    intro a own m hz he hm held fresh
    have enter (facts : List Nat) (t u : CState)
        (jump : c.site.after g w code body t = some u)
        (post : passages g w l code base top slot count xs o p cs paths.tail after (kept g body.binds facts) u = true)
        (b : Env) (fit' : Low g cd b facts ∧ (contents b).length = 32*c.site.count ∧ b.word slot = c.site.count) :
        GoingWith (fun mem => c.site.reuse = true → Cached cd (base+c.site.header) mem)
          g w (.first base) top code cd {ret := d} t (b = ·)
          (mid.eval (value g cd) cd {ret := d} (following g cd xs o p k e)) := by
      rw [← Grow.splitAt_eval second _ _ _ _ (by simp [deaf])]
      refine c.site.call v gw lw valid jump pin.1 pin.2.1 real fits bodyFree rfl rfl facts (b = ·) _ ?_ ?_
      · rintro _ rfl; exact fit'
      intro ret
      rw [← Grow.deaf_eval _ _ {ret := d} ret _ _ deaf]
      exact ih ret pin.2.2 tailRoom tail (routes_split kids).2 post _ (fun _ h => ⟨h.1,by rw [same]; exact h.2⟩)
    by_cases reuse : c.site.reuse = true
    · obtain ⟨yes,_,zero,eq⟩ := available reuse
      rw [zero,Grow.splitAt] at first
      cases first
      have suffix_ := fresh yes
      rw [eq] at suffix_
      have start (t : CState)
          (h : (c.site.after g w code body t).any (fun u =>
            passages g w l code base top slot count xs o p cs paths.tail after (kept g body.binds fs) u) = true) :
          GoingWith (fun mem => c.site.reuse = true → Cached cd (base+c.site.header) mem)
            g w (.first base) top code cd {ret := d} t (a = ·)
            (rest.eval (value g cd) cd {ret := d} (following g cd xs o p k e)) := by
        obtain ⟨u,jump,post⟩ := (Option.any_eq_true _ _).mp h
        exact enter fs t u jump post a (by rw [← same]; exact fit a hz)
      simp only [reuse,ite_true,Local.windows, Grow.check,Option.isNone_none,Bool.true_and,decide_true,Bool.or_eq_true] at stepsOk
      rcases stepsOk with h | h
      · obtain ⟨t,go,h⟩ := (Option.any_eq_true _ _).mp h
        refine below_framed (l := l) v go ?_ (start t h) a own m rfl he hm held (fun _ => suffix_)
        intro m₁ m₂ high old need i lo hi
        rw [high i (show base ≤ i by omega)]
        exact old need i lo hi
      · exact start s h a own m rfl he hm held (fun _ => suffix_)
    have topEq : value g cd a top = base + 32*count := by rw [← (fit a hz).2.1]; exact held.1.1
    rw [ite_eq_right reuse] at stepsOk
    rw [← Grow.splitAt_eval first _ _ _ _ (by simp [still])]
    refine Local.windows_ok (routes_split kids).1 stepsOk cd {ret := d} v gw lw
      (by simp [image,data]) (a = ·) _ ?_ ?_ a own m rfl he hm held
    · rintro _ rfl
      exact ⟨(fit a hz).1,(fit a hz).2.1,by rintro _ ⟨⟩; exact (fit a hz).2.2⟩
    intro reply eq facts stop size t z' h seen
    rw [eq still]
    simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at h
    obtain ⟨rfl,u,jump,post⟩ := h
    intro b own' m' hb he' hm' held'
    refine enter facts _ u jump post b ?_ b own' m' rfl he' hm' held' (fun h => False.elim (reuse h))
    obtain ⟨low,_,arr,rfl,changed⟩ := seen b hb
    have live := Length.keep (n := ⟨slot,count⟩) (e := refill a arr) (fit a hz).2.2 changed preFree
    refine ⟨low,?_,Eq.trans live same⟩
    have t := steady (cd := cd) stable (Nat.lt_succ_self _) changed
    rw [fill_value gw,topEq,same] at t
    exact Nat.add_left_cancel ((show value g cd b top = base + (contents b).length from held'.1.1).symm.trans t)

structure Plan where
  count : Nat
  prefixSteps : Nat
  entry : CState
  calls : List Interval

def Plan.openingWith (plan : Plan) (paths : List Local.Route) (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) : Flow → Bool
  | .built base start (.loop h top pace turn rest) xs o p =>
    decide (nodeAt g h.count = some (.num plan.count)) &&
    (begin g base start plan.entry).any fun s =>
      (zeroLoop g w code base (l.way w code base) h top pace turn ⟨none,base+1,[]⟩ [] start (base+1) s).any
        (passages g w l code base top h.i plan.count xs o p plan.calls paths rest (filledFacts g h []))
  | _ => false

def Plan.opening (plan : Plan) := plan.openingWith []

theorem Plan.opening_ok {g w code} {cd : TxCall} {l : Layout} {plan : Plan} {flow}
    (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (image : l.image = 0) (data : l.data = some 0)
    (pin : deployed cd plan.calls) (real : cd.Padded)
    (room : cd.size + largest plan.calls < W)
    (schedule : copies false 0 plan.calls = true)
    {paths} (kids : Routes code paths) (ok : plan.openingWith paths g w l code flow = true) (z : Env → Prop) (k : Tail) :
    Resume w.low code cd {} plan.entry z (flow.run g cd {} k) := by
  unfold Plan.openingWith at ok
  split at ok <;> try contradiction
  rename_i base start h top pace turn rest xs o p
  simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨num,s,init,t,copy,window⟩ := ok
  obtain ⟨pre,step⟩ := of_cond copy
  simp only [Bool.and_eq_true] at pre
  obtain ⟨⟨⟨⟨⟨_,zero⟩,small⟩,few_⟩,calm⟩,free⟩ := pre
  obtain ⟨u,hu,copy⟩ := Option.bind_eq_some_iff.mp step
  intro e own m hz he hm
  let way := l.way w code base
  have size : ∀ n, way.suffix = some n → 0 + 0 = n := by simp [way,Layout.way,image,data]
  let result := following g cd xs o p k e
  refine begin_ok v gw lw init (z := (e = ·))
    (k := h.evalB (value g cd) (turn.run (value g cd) cd {}) (rest.eval (value g cd) cd {} result))
    ?_ e own m rfl he hm
  refine (way_ok (l := l) v).go rfl hu
    (zeroCopy_ok (t0 := 0) (u0 := 0) v gw lw size zero small few_ calm free copy ?_ ?_)
  · rintro _ ⟨_,rfl,rfl⟩
    exact ⟨.nil,Nat.lt_succ_self _,Nat.lt_succ_self _,⟨rfl,by simp⟩,nofun⟩
  refine noCache (by intro; nofun) (passages_ok [] v gw lw image data pin real room schedule kids window _ ?_ k e)
  rintro a ⟨⟨b,⟨_,rfl,rfl⟩,live,len⟩,_,inside⟩
  rw [show value g cd (fill e []) h.count = plan.count from den_num _ _ _ _ _ num] at len live
  exact ⟨inside.1,len.trans (Nat.zero_add _),live⟩

def Plan.largest (plan : Plan) := ArrayCall.largest plan.calls

def Plan.mixed (plan : Plan) (paths : List Local.Route) (a : DAG.Entry) (w : Witness) (l : Layout) (code : List Nat) :=
  let front := a.body.take plan.prefixSteps
  decide (l.image = 0 ∧ l.data = some 0) &&
  a.nodes.all wordy && w.low.all wordy && front.still && copies false 0 plan.calls &&
  checkWith none a.nodes w l code front (cut 0 []) (some plan.entry) &&
  plan.openingWith paths a.nodes w l code (a.body.drop plan.prefixSteps)

def Plan.check (plan : Plan) := plan.mixed []

theorem Plan.runsMixed {a b : DAG.Entry} {source : Tx (List Nat)} {w : Witness} {l : Layout}
    {code : List Nat} {cd : TxCall} {plan : Plan}
    (eq : source = a.run) (same : b.Same a) (v : Valid b.nodes w)
    {paths} (kids : Routes code paths) (ok : plan.mixed paths b w l code = true) (pin : deployed cd plan.calls)
    (real : cd.Padded) (room : cd.size + plan.largest < W) (pre : Own) :
    Runs cd pre code (source cd pre) := by
  simp only [Plan.mixed,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨image,data⟩,gw⟩,lw⟩,still⟩,schedule⟩,front⟩,body⟩ := ok
  have run : Runs cd pre code (b.run cd pre) := by
    unfold DAG.Entry.run DAG.Entry.runWith Flow.run
    rw [← take_eval _ _ _ plan.prefixSteps _ _ (by simp [still])]
    have ready := checkWith_ok v cd {} image.symm (by rw [data]; rfl) (by simp) _ _ _
      (fun _ => True) ((b.body.drop plan.prefixSteps).run b.nodes cd {} (fun _ _ => .halts)) front
      (by
        intro d t h hd
        cases h
        rw [hd still]
        exact opening_ok v gw lw image data pin real room schedule kids body _ _)
      noEnv pre ⟨0,[],fun _ => 0⟩ trivial (fun _ => Nat.zero_lt_succ _) ⟨rfl,trivial,memOk_nil' _⟩
    rwa [Extra.full_ret] at ready
  rw [eq]
  unfold DAG.Entry.run at run ⊢
  rwa [same [] []] at run


theorem Plan.runs {a b : DAG.Entry} {source : Tx (List Nat)} {w : Witness} {l : Layout}
    {code : List Nat} {cd : TxCall} {plan : Plan}
    (eq : source = a.run) (same : b.Same a) (v : Valid b.nodes w)
    (ok : plan.check b w l code = true) (pin : deployed cd plan.calls)
    (real : cd.Padded) (room : cd.size + plan.largest < W) (pre : Own) :
    Runs cd pre code (source cd pre) := by
  exact runsMixed eq same v (paths := []) True.intro ok pin real room pre

namespace Local

structure Plan where
  count : Nat
  prefixSteps : Nat
  entry : CState
  route : Route

def Plan.opening (plan : Plan) (g : Nodes) (w : Witness) (l : Layout) (code : List Nat) : Flow → Bool
  | .built base start (.loop h top pace turn rest) xs o p =>
    decide (nodeAt g h.count = some (.num plan.count)) && p.deaf &&
    (begin g base start plan.entry).any fun s =>
      (zeroLoop g w code base (l.way w code base) h top pace turn ⟨none,base+1,[]⟩ [] start (base+1) s).any
        (windows g w l code ⟨base,top,plan.count,h.i⟩ (finishFlow g w l code base xs o p) plan.route rest (filledFacts g h []))
  | _ => false

theorem Plan.opening_ok {g w code} {cd : TxCall} {l : Layout} {plan : Plan} {flow}
    (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (image : l.image = 0) (data : l.data = some 0)
    (proof : Evidence code plan.route)
    (ok : plan.opening g w l code flow = true) (z : Env → Prop) (k : Tail) :
    Resume w.low code cd {} plan.entry z (flow.run g cd {} k) := by
  unfold Plan.opening at ok
  split at ok <;> try contradiction
  rename_i base start h top pace turn rest xs o p
  simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨⟨num,deaf⟩,s,init,t,copy,window⟩ := ok
  obtain ⟨pre,step⟩ := of_cond copy
  simp only [Bool.and_eq_true] at pre
  obtain ⟨⟨⟨⟨⟨_,zero⟩,small⟩,few_⟩,calm⟩,free⟩ := pre
  obtain ⟨u,hu,copy⟩ := Option.bind_eq_some_iff.mp step
  intro e own m hz he hm
  let way := l.way w code base
  have size : ∀ n, way.suffix = some n → 0 + 0 = n := by simp [way,Layout.way,image,data]
  let result := following g cd xs o p k e
  refine begin_ok v gw lw init (z := (e = ·))
    (k := h.evalB (value g cd) (turn.run (value g cd) cd {}) (rest.eval (value g cd) cd {} result))
    ?_ e own m rfl he hm
  refine (way_ok (l := l) v).go rfl hu
    (zeroCopy_ok (t0 := 0) (u0 := 0) v gw lw size zero small few_ calm free copy ?_ ?_)
  · rintro _ ⟨_,rfl,rfl⟩
    exact ⟨.nil,Nat.lt_succ_self _,Nat.lt_succ_self _,⟨rfl,by simp⟩,nofun⟩
  refine windows_ok proof window cd {} v gw lw (by simp [data,image]) _ _ ?_ ?_
  · rintro a ⟨⟨b,⟨_,rfl,rfl⟩,live,len⟩,_,inside⟩
    rw [show value g cd (fill e []) h.count = plan.count from den_num _ _ _ _ _ num] at len live
    exact ⟨inside.1,len.trans (Nat.zero_add _),by rintro _ h'; cases h'; exact live⟩
  intro d _ f stop size t y h seen
  exact finishFlow_ok v gw lw image data deaf h y (fun b hb => (seen b hb).1) k e

def Plan.check (plan : Plan) (a : DAG.Entry) (w : Witness) (l : Layout) (code : List Nat) :=
  let front := a.body.take plan.prefixSteps
  decide (l.image = 0 ∧ l.data = some 0) &&
  a.nodes.all wordy && w.low.all wordy && front.still &&
  checkWith none a.nodes w l code front (cut 0 []) (some plan.entry) &&
  plan.opening a.nodes w l code (a.body.drop plan.prefixSteps)

theorem Plan.runs {a b : DAG.Entry} {source : Tx (List Nat)} {w : Witness} {l : Layout}
    {code : List Nat} {cd : TxCall} {plan : Plan}
    (eq : source = a.run) (same : b.Same a) (v : Valid b.nodes w)
    (ok : plan.check b w l code = true) (proof : Evidence code plan.route) (pre : Own) :
    Runs cd pre code (source cd pre) := by
  simp only [Plan.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨image,data⟩,gw⟩,lw⟩,still⟩,front⟩,body⟩ := ok
  have run : Runs cd pre code (b.run cd pre) := by
    unfold DAG.Entry.run DAG.Entry.runWith Flow.run
    rw [← take_eval _ _ _ plan.prefixSteps _ _ (by simp [still])]
    have ready := checkWith_ok v cd {} image.symm (by rw [data]; rfl) (by simp) _ _ _
      (fun _ => True) ((b.body.drop plan.prefixSteps).run b.nodes cd {} (fun _ _ => .halts)) front
      (by
        intro d t h hd
        cases h
        rw [hd still]
        exact opening_ok v gw lw image data proof body _ _)
      noEnv pre ⟨0,[],fun _ => 0⟩ trivial (fun _ => Nat.zero_lt_succ _) ⟨rfl,trivial,memOk_nil' _⟩
    rwa [Extra.full_ret] at ready
  rw [eq]
  unfold DAG.Entry.run at run ⊢
  rwa [same [] []] at run


end Local

end Tarn.Tx.Procedure.ArrayCall
