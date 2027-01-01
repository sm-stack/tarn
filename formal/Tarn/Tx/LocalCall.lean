/- A shared in-account update of a caller-owned fixed buffer. The
   symbolic run belongs to the child, independent of the calling PC. -/
import Tarn.Tx.ArrayProjection

namespace Tarn.Tx.Procedure.ArrayCall.Local
open DAG Kernel
open EVM (From frame)

/-- One instantiation per literal layout and suspended stack depth. -/
structure Child where
  nodes : Nodes
  words : Witness
  layout : Layout
  base : Nat
  count : Nat
  cursor : Nat
  start : Nat
  link : Nat
  params : List Nat
  quiet : List Nat
  body : Grow
  lengthSlot : Option Nat := none
  results : List Nat := []

def Child.slots (c : Child) := c.link :: (c.params ++ c.quiet)
def Child.saved (c : Child) := c.link :: c.quiet
def Child.returns (c : Child) := c.link :: (c.results ++ c.quiet)
def Child.tags (c : Child) (ids : List Nat) := (ids.map c.words.atN).map Tag.is

def finish (c : Child) (code : List Nat) (_ : List Nat) (last : Stop) (_ : Nat) (t : CState) : Bool :=
  decide (last = (c.cursor : Stop) ∧ t.tags = c.tags c.returns ∧
    DAG.opcode code t.pc = some (.jump,t.pc+1))

def wrapper (c : Child) (code : List Nat) : Bool :=
  decide (c.cursor < c.nodes.length ∧
    nodeAt c.words.low (c.words.atN c.cursor) = some (.num (c.base+32*c.count)) ∧
    c.slots.Nodup ∧ c.results.Nodup ∧ (∀ j ∈ c.results, j ∈ c.body.binds ∧ j ∉ c.slots)) && Tarn.isDest code c.start &&
  c.slots.all (fun i => decide (nodeAt c.words.low (c.words.atN i) = some (.wvar i))) &&
  c.returns.all (fun i => decide (nodeAt c.words.low (c.words.atN i) = some (.wvar i))) &&
  c.saved.all (fun i => decide (i ∉ c.body.binds)) &&
  c.nodes.all wordy && c.words.low.all wordy && c.body.still

def check (c : Child) (code : List Nat) : Bool :=
  wrapper c code &&
    c.body.check c.nodes c.words code c.base (c.layout.way c.words code c.base) (finish c code)
      ⟨none,c.base+32*c.count+1,[]⟩ [] c.cursor (c.base+32*c.count+1)
      (cut c.start (c.tags c.slots)) none

variable {c : Child} {code : List Nat} {cd : TxCall} {e : Env}

private theorem tagged (he : Bounded e) {ids : List Nat}
    (nodes : ids.all (fun i => decide (nodeAt c.words.low (c.words.atN i) = some (.wvar i))) = true) :
    ∀ xs, Stack c.words.low cd e (c.tags ids) xs ↔ xs = ids.map e.word := by
  induction ids with
  | nil => intro xs; cases xs <;> simp [Child.tags,Stack,Rel]
  | cons i ids ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp nodes
    intro xs
    cases xs with
    | nil => simp [Child.tags,Stack,Rel]
    | cons x xs =>
      change (TagOk P cd.toCall noLoops e c.words.low (.is (c.words.atN i)) x ∧
        Stack c.words.low cd e (c.tags ids) xs) ↔ _
      rw [ih t,TagOk,den_wvar _ _ _ _ _ (of_decide_eq_true h)]
      simp only [List.map_cons,List.cons.injEq]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.1.symm ▸ he i⟩,h.2⟩⟩

abbrev Last := List Nat → Stop → Nat → CState → Bool

/-- Semantic interface of a checked window. Its continuation gets the
    effect footprint of the original source interval, even across calls. -/
def Windows (g : Nodes) (w : Witness) (l : Layout) (code : List Nat)
    (base top count : Nat) (slot : Option Nat) (fin : Last)
    (p : Grow) (fs : List Nat) (s : CState) : Prop :=
  ∀ (cd : TxCall) (ex : Extra), Valid g w → g.all wordy = true → w.low.all wordy = true →
    l.data.map (l.image + ·) = some (ex.image.length + ex.args.length) →
    ∀ (z : Env → Prop) (k : Tail),
    (∀ e, z e → Low g cd e fs ∧ (contents e).length = 32*count ∧ ∀ j, slot = some j → e.word j = count) →
    (∀ d, (p.still = true → d = ex.ret) → ∀ facts stop size t y, fin facts stop size t = true →
      (∀ e, y e → Low g cd e facts ∧ ReachB p.binds z e) →
      Going g w (.first base) stop code cd {ex with ret := d} t y k) →
    Going g w (.first base) top code cd ex s z (p.eval (value g cd) cd ex k)

theorem Windows.last {g w l code base} {top : Nat} {count slot fin p fs s}
    (ok : Grow.check g w code base (Layout.way l w code base) p fin
      ⟨none,base+32*count+1,[]⟩ fs top (base+32*count+1) s none = true) :
    Windows g w l code base top count slot fin p fs s := by
  intro cd ex v gw lw suffix z k fit last
  refine Grow.check_ok (o := l.way w code base) (fin := fin) v gw lw (way_ok v) p fs top _ s z k ok ?_ ?_ ?_
  · intro e h
    exact ⟨(fit e h).1,by rw [(fit e h).2.1]; exact Nat.lt_succ_self _⟩
  · intro d hd f stop size t y h seen
    exact last d hd f stop size t y h fun e he => ⟨(seen e he).1.1,(seen e he).2⟩
  · simp [Layout.way,suffix]

structure Proven (c : Child) (code : List Nat) : Prop where
  header : wrapper c code = true
  run : Windows c.nodes c.words c.layout code c.base c.cursor c.count c.lengthSlot
    (finish c code) c.body [] (cut c.start (c.tags c.slots))

theorem proven (h : check c code = true) : Proven c code :=
  let a := Bool.and_eq_true_iff.mp h
  ⟨a.1,Windows.last a.2⟩

/-- The return jump checks the original link and every suspended word.
    No scratch fact survives the call. -/
theorem check_ok {back : Nat} {own : Own} {mem : Nat → Nat} {ex : Extra} {xs st : List Nat} {k : Tail}
    (v : Valid c.nodes c.words) (proof : Proven c code)
    (live : ∀ j, c.lengthSlot = some j → e.word j = c.count)
    (suffix : c.layout.data.map (c.layout.image + ·) = some (ex.image.length + ex.args.length))
    (dest : Tarn.isDest code back = true) (he : Bounded e)
    (link : e.word c.link = back) (params : c.params.map e.word = xs)
    (tail : c.quiet.map e.word = st) (len : (contents e).length = 32*c.count)
    (input : bytesAt mem c.base (contents e).length = contents e)
    (next : ∀ u own' mem', Bounded u → Same c.body.binds (refill e u.arr) u →
      (contents u).length = 32*c.count → bytesAt mem' c.base (contents u).length = contents u →
      From cd (ex.full code) (frame ⟨back,c.results.map u.word ++ st,mem'⟩ own' ex.ret) (k u own')) :
    From cd (ex.full code) (frame ⟨c.start,back :: (xs ++ st),mem⟩ own ex.ret)
      (c.body.eval (value c.nodes cd) cd ex k e own) := by
  have ok := proof.header
  simp only [wrapper,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨lt,top,_⟩,_⟩,nodes⟩,retNodes⟩,free⟩,gw⟩,lw⟩,still⟩ := ok
  have endAt : ∀ a, Bounded a → value c.nodes cd a c.cursor = c.base + 32*c.count :=
    fun a ha => (v.refines cd a c.cursor ha lt).symm.trans (den_num _ _ _ _ _ top)
  have held : Held c.nodes cd (.first c.base) (c.cursor : Nat) e mem := by
    refine ⟨⟨?_,nofun⟩,input,fun _ => nofun,nofun⟩
    change value c.nodes cd e c.cursor = c.base + (contents e).length
    rw [endAt _ he,len]
  have enter := (tagged (cd := cd) (c := c) he nodes _).mpr
    (show back :: (xs ++ st) = c.slots.map e.word by simp [Child.slots,link,params,tail])
  exact proof.run cd ex v gw lw suffix (e = ·) k
    (by rintro _ rfl; exact ⟨Low.nil,len,live⟩)
    (by
      intro reply unchanged fs stop size t z done reached u own' m hu bound at_ filled
      obtain ⟨rfl,tags,j⟩ := of_decide_eq_true done
      obtain ⟨_,_,a,rfl,same⟩ := reached u hu
      have saved : c.saved.map u.word = c.saved.map e.word :=
        List.map_congr_left fun i h => same.word (of_decide_eq_true (List.all_eq_true.mp free i h))
      simp only [Child.saved,List.map_cons,List.cons.injEq] at saved
      have stack : Stack c.words.low cd u t.tags m.stack := at_.2.1
      rw [tags,(tagged (cd := cd) (c := c) bound retNodes _),Child.returns,List.map_cons,List.map_append,
        saved.1,saved.2,link,tail] at stack
      have eq : value c.nodes cd u c.cursor = c.base + (contents u).length := filled.1.1
      rw [endAt _ bound,Nat.add_left_cancel_iff] at eq
      rw [DAG.opcode_eq] at j
      rw [unchanged still]
      replace j := ex.fetch j
      replace dest := (EVM.isDest_eq _ _).symm.trans (ex.dest dest)
      refine onward (m' := frame ⟨back,c.results.map u.word ++ st,m.mem⟩ own' ex.ret) ?_ (next u own' m.mem bound ?_ eq.symm filled.2.1)
      · simp [EVM.step,frame,at_.1,j,stack,EVM.execute,dest]
      · rw [same_arr same]; exact same)
    e own ⟨c.start,back :: (xs ++ st),mem⟩ rfl he ⟨rfl,enter,memOk_nil' _⟩ held

/-- The generator resolves a child index to the same Child at every site.
    pc names the JUMP, back the JUMPDEST in the caller. -/
structure Site where
  child : Child
  pc : Nat
  back : Nat
  params : List Nat
  names : Numbering
  used : List Nat
  /-- Caller parameters lie in this stable prefix. Newly bound words start above it. -/
  limit : Nat
  results : List Nat := []

-- Index the binders once for all the row lookups at a site.
private def independent (set : Nat) : Kernel.Node → Bool
  | .wvar i | .var i | .pick _ _ i => !usedBy set i
  | _ => true

private theorem independent_eq (ids : List Nat) : independent (members ids) = avoids ids := by
  have lookup (i : Nat) : usedBy (members ids) i = elem i ids := by
    induction ids with
    | nil => simp [members,usedBy,elem]
    | cons j ids ih =>
      change (2^j ||| members ids).testBit i = _
      rw [Nat.testBit_or,Nat.testBit_two_pow,elem]
      split
      · subst j; simp
      · rename_i h; simp [h]; exact ih
  funext x
  cases x <;> simp only [independent,avoids,lookup]

def Site.boundary (r : Site) (g : Nodes) (code : List Nat) (base top slot : Nat) (body : Grow) :=
  decide (DAG.opcode code r.pc = some (.jump,r.pc+1) ∧ r.child.base = base ∧ r.back < W ∧ slot ∉ body.binds ∧
    r.child.params = r.params.map r.names.move ∧
    (∀ j ∈ r.child.lengthSlot.toList, r.names.back j = slot ∧ j ∉ r.child.slots) ∧
    r.child.results = r.results.map r.names.move ∧
    (∀ i ∈ r.results, r.names.back (r.names.move i) = i ∧ r.names.move i ∉ r.child.slots ∧
      i ∈ body.binds ∧ i ∈ r.used ∧ nodeAt g i = some (.wvar i))) &&
  Tarn.isDest code r.child.start && Tarn.isDest code r.back &&
  (g.take (top+1)).all (independent (members body.binds)) &&
  (g.take r.limit).all (frozen r.limit) && r.params.all (fun i => decide (i < r.limit))

def Site.projection (r : Site) (g : Nodes) (slot : Nat) :=
  Local.projection ⟨slot,r.child.count⟩ r.names g r.child.nodes r.child.slots r.params r.used

def Site.carries (r : Site) (slot : Nat) (body : Grow) :=
  let bound := members body.binds
  decide (body.map r.names.move = r.child.body) &&
  r.child.body.binds.all (fun j => usedBy bound (r.names.back j)) &&
  body.copies (Local.pairing ⟨slot,r.child.count⟩ r.names r.child.slots r.used r.limit)
    (fun _ => true) r.child.body none ()

/-- No span of the child is checked here. -/
def Site.valid (r : Site) (g : Nodes) (code : List Nat) (base top slot : Nat) (body : Grow) :=
  r.boundary g code base top slot body && r.projection g slot && r.carries slot body

private def suspend : Tag → Bool
  | .lit n => decide (n < W)
  | .is _ | .word _ => true
  | _ => false

def Site.after (r : Site) (g : Nodes) (w : Witness) (code : List Nat) (body : Grow)
    (s : CState) : Option CState :=
  match s.tags with
  | .lit pc :: .lit back :: ts =>
    let tail := drop r.params.length ts
    let n := (w.low.takeWhile (independent (members body.binds))).length
    if pc = r.child.start ∧ back = r.back ∧ s.pc = r.pc ∧
        DAG.opcode code s.pc = some (.jump,s.pc+1) ∧ DAG.operands g w ts r.params = true ∧
        tail.length = r.child.quiet.length ∧ tail.all suspend = true ∧ tail.all (lasting n) = true ∧
        r.results.all (fun i => decide (nodeAt w.low (w.atN i) = some (.wvar i))) = true then
      some ⟨back,(r.results.map w.atN).map Tag.is ++ tail,[]⟩
    else none
  | _ => none

private theorem suspended {g : Nodes} {ts st} (safe : List.all ts suspend = true) (h : Stack g cd e ts st) :
    ts.length = st.length ∧ ts.all DAG.flat = true ∧ ∀ x ∈ st, x < W := by
  induction ts generalizing st with
  | nil => cases st <;> first | contradiction | simp
  | cons t ts ih =>
    obtain ⟨x,xs,rfl,hx,rest⟩ := rel_cons h
    obtain ⟨first,more⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨len,ok,small⟩ := ih more rest
    have ht : DAG.flat t = true ∧ x < W := by
      cases t <;> simp only [suspend] at first <;> try contradiction
      · exact ⟨rfl,(show x = _ from hx).symm ▸ of_decide_eq_true first⟩
      · exact ⟨rfl,hx.2⟩
      · rename_i off
        exact ⟨rfl,(show x = _ from hx).symm ▸ cd.toCall.word_lt off⟩
    simp [len,ht,ok]; exact small

private theorem assigned_map {ids xs : List Nat} (e : Env) (nd : ids.Nodup) (len : ids.length = xs.length) :
    ids.map (assign e ids xs).word = xs := by
  have each := assigned e ids xs nd len
  generalize (assign e ids xs).word = f at each ⊢
  clear nd
  induction ids generalizing xs with
  | nil => simpa using len.symm
  | cons i ids ih =>
    cases xs with
    | nil => cases len
    | cons x xs =>
      rw [List.map_cons]
      exact congr (congrArg List.cons (show f i = x from each (i,x) List.mem_cons_self))
        (ih (Nat.succ.inj len) fun p h => each p (List.mem_cons_of_mem _ h))

private theorem outputs {w : Witness} {ids : List Nat} {ts st}
    (he : Bounded e) (ok : ids.all (fun i => decide (nodeAt w.low (w.atN i) = some (.wvar i))) = true)
    (tail : Stack w.low cd e ts st) :
    Stack w.low cd e ((ids.map w.atN).map Tag.is ++ ts) (ids.map e.word ++ st) := by
  induction ids with
  | nil => exact tail
  | cons i ids ih =>
    obtain ⟨x,more⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨⟨(den_wvar _ _ _ _ _ (of_decide_eq_true x)).symm,he i⟩,ih more⟩

/-- Check the child once and instantiate it at a caller boundary. The
    continuation can depend on the changed array and all caller bindings. -/
theorem Site.invoke {r : Site} {g w base top slot body s t} {ex : Extra}
    (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (child : Proven r.child code) (localOk : Valid r.child.nodes r.child.words)
    (suffix : r.child.layout.data.map (r.child.layout.image + ·) = some (ex.image.length + ex.args.length))
    (valid : r.valid g code base top slot body = true)
    (jump : r.after g w code body s = some t)
    (fs : List Nat) (z : Env → Prop) (k : Tail)
    (fit : ∀ e, z e → Low g cd e fs ∧ (contents e).length = 32*r.child.count ∧ e.word slot = r.child.count)
    (next : Going g w (.first base) top code cd ex t
      (fun e => Low g cd e (kept g body.binds fs) ∧ (contents e).length = 32*r.child.count ∧ e.word slot = r.child.count ∧ ReachB body.binds z e) k) :
    Going g w (.first base) top code cd ex s z (body.eval (value g cd) cd ex k) := by
  intro e own m hz he hm held
  simp only [Site.valid,Site.boundary,Site.carries,independent_eq,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,rfl,small,free,params,access,results,invResults⟩,dest⟩,back⟩,stable⟩,frozen_⟩,early⟩,proj⟩,⟨_,inv⟩,paired⟩ := valid
  simp only [Site.after,independent_eq] at jump
  split at jump <;> try contradiction
  rename_i pc ret ts tags
  split at jump <;> try contradiction
  rename_i tests
  obtain ⟨rfl,rfl,_,j,inputs,length,safe,lasts,outs⟩ := tests
  cases jump
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨x,xs,hx,first,rest⟩ := rel_cons stack
  obtain ⟨y,ys,hy,second,words⟩ := rel_cons rest
  change x = r.child.start at first
  change y = r.back at second
  obtain ⟨st,hy',tail⟩ := pop v inputs he words
  rw [hy,hy',first,second] at hx
  rw [DAG.opcode_eq] at j
  replace j := ex.fetch j
  replace dest := (EVM.isDest_eq _ _).symm.trans (ex.dest dest)
  refine onward (m' := frame ⟨r.child.start,r.back :: (r.params.map (value g cd e) ++ st),m.mem⟩ own ex.ret) ?_ ?_
  · simp [EVM.step,frame,hm.1,j,hx,EVM.execute,dest]
  obtain ⟨sl,flat_,bounded⟩ := suspended safe tail
  obtain ⟨low,len,live⟩ := fit e hz
  have nodup : r.child.slots.Nodup := by
    have ok := child.header
    simp only [wrapper,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,_,nd,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ok
    exact nd
  let vals := r.back :: (r.params.map (value g cd e) ++ st)
  let u := r.names.start e r.child.slots vals
  have ub : Bounded u := by
    refine assign_lt _ _ (fun j => he (r.names.back j)) ?_
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · exact small
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact value_lt gw he cd i
    exact bounded _ h
  have seating : r.child.slots.map u.word = vals :=
    assigned_map (r.names.start e) nodup (by simp [vals,Child.slots,params,← length,sl])
  simp only [vals,Child.slots,List.map_cons,List.map_append,List.cons.injEq] at seating
  obtain ⟨ps,quiet⟩ := List.append_inj seating.2 (by simp [params])
  have lock : ∀ i ∈ r.params, r.names.move i ∈ r.child.slots := by
    intro i h
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (params.symm ▸ List.mem_map_of_mem h))
  have matches_ : Matches ⟨slot,r.child.count⟩ r.names e u r.child.slots r.params (value g cd e) := by
    refine ⟨he,live,?_,?_⟩
    · intro i eq out
      exact (congrArg e.word eq.symm).trans ((same_assign (r.names.start e) r.child.slots vals).word out).symm
    · rw [params,List.map_map] at ps
      exact fun i h => (List.map_inj_left.mp ps i h).symm
  have init := restore_start r.names r.child.slots vals e
  change restore r.names r.child.slots e u = e at init
  rw [local_eval gw proj frozen_ early lock matches_ init paired]
  have arr : e.arr = u.arr := by have := congrArg Env.arr init.symm; exact this
  have data : bytesAt m.mem r.child.base (contents u).length = contents u := by
    simp only [contents,← arr]
    exact held.2.1
  have access' : ∀ j, r.child.lengthSlot = some j → u.word j = r.child.count := by
    intro j hj
    obtain ⟨rev,out⟩ := access j (by simp [hj])
    exact ((same_assign (r.names.start e) r.child.slots vals).word out).trans
      ((congrArg e.word rev).trans live)
  refine check_ok localOk child access' suffix back ub seating.1 ps quiet (by simp only [contents,← arr]; exact len) data ?_
  intro a own' mem ha same size bytes
  have changed := restore_same same inv
  have b : Bounded (restore r.names r.child.slots e a) := by
    intro i
    simp only [restore]
    split <;> first | exact he i | exact ha _
  have cursor : value g cd (restore r.names r.child.slots e a) top = r.child.base + (contents a).length := by
    rw [steady stable (Nat.lt_succ_self _) changed,fill_value gw]
    rw [size,← len]
    exact held.1.1
  have tail' := lasting_stack (taken _ _) changed lasts (flat_stack lw flat_ tail)
  have returned : r.child.results.map a.word = r.results.map (restore r.names r.child.slots e a).word := by
    rw [results,List.map_map]
    apply List.map_congr_left
    intro i h
    obtain ⟨rev,out,_⟩ := invResults i h
    simp [restore,rev,out]
  have stack' := outputs (w := w) b outs tail'
  rw [← returned] at stack'
  exact next _ own' ⟨r.back,r.child.results.map a.word ++ st,mem⟩
    ⟨kept_ok (low_fill gw low) changed,size,
      Length.keep (n := ⟨slot,r.child.count⟩) (e := refill e a.arr) live changed free,⟨e,_,hz,changed⟩⟩
    b ⟨rfl,stack',memOk_nil' _⟩ ⟨⟨cursor,nofun⟩,bytes,fun _ => nofun,nofun⟩

theorem Site.call {r : Site} {g w base top slot body s t} {ex : Extra}
    (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (child : check r.child code = true) (localOk : Valid r.child.nodes r.child.words)
    (suffix : r.child.layout.data.map (r.child.layout.image + ·) = some (ex.image.length + ex.args.length))
    (valid : r.valid g code base top slot body = true)
    (jump : r.after g w code body s = some t)
    (fs : List Nat) (z : Env → Prop) (k : Tail)
    (fit : ∀ e, z e → Low g cd e fs ∧ (contents e).length = 32*r.child.count ∧ e.word slot = r.child.count)
    (next : Going g w (.first base) top code cd ex t
      (fun e => Low g cd e (kept g body.binds fs) ∧ (contents e).length = 32*r.child.count ∧ e.word slot = r.child.count) k) :
    Going g w (.first base) top code cd ex s z (body.eval (value g cd) cd ex k) := by
  refine Site.invoke v gw lw (proven child) localOk suffix valid jump fs z k fit ?_
  exact fun e o m h => next e o m ⟨h.1,h.2.1,h.2.2.1⟩

end Tarn.Tx.Procedure.ArrayCall.Local
