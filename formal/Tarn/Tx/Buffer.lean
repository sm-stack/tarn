/- Open regions of memory, whose lengths a proof knows only as nodes.

   The first region lies from the literal `base` on, and another can start
   where the one under it ends or some words past that. The bytes of the one on
   top are ghost array 0 of the environment, which no node of a Tx graph reads.
   Where they end is a node of the graph, `stop`. Every write that the checker
   remembers lies below `base`, so a span that keeps to that cannot touch them.
   A rule here writes at `stop`, or in the room before a region, and nowhere
   else past `base`, or hands the bytes over: to RETURN, a LOG, KECCAK256 or a
   call. So a region under the one on top does not change while that is open.

   `Grow` is what a flow does while a region is open and `Out` who takes the
   bytes. The end at the head of a loop follows from the index where each turn
   adds one word. Elsewhere it is a word that the loop carries. No region grows
   in the turns of two loops at once. -/
import Tarn.Tx.Open
import Tarn.Tx.Narrow

namespace Tarn.Tx.DAG
open Kernel
open EVM (ofStock From frame segment)

private local instance : Modulus P := ⟨by decide, by decide⟩

/-- A JUMP to the literal on top. It writes nothing. -/
def hop (code : List Nat) (s : CState) : Option CState :=
  match s.tags with
  | .lit d :: ts => cond (decide (opcode code s.pc = some (ofStock .jump,s.pc+1)) && isDest code d) (some ⟨d,ts,s.mem⟩) none
  | _ => none

theorem hop_ok {g code cd ex s t z k} (h : hop code s = some t)
    (next : Resume g code cd ex t z k) : Resume g code cd ex s z k := by
  intro e own m hz he hm
  simp only [hop,opcode_eq] at h
  split at h <;> try contradiction
  rename_i d ts tags
  cases ok : decide (EVM.fetch code s.pc = some (ofStock .jump,s.pc+1)) && isDest code d <;> rw [ok] at h <;> cases h
  obtain ⟨dec,dest⟩ := Bool.and_eq_true_iff.mp ok
  replace dec := ex.fetch (of_decide_eq_true dec)
  replace dest := ex.dest dest
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨x,r,eq,hx,hs⟩ := rel_cons stack
  change x = d at hx
  subst x
  refine onward ?_ (next e own ⟨d,r,m.mem⟩ hz he ⟨rfl,hs,hm.2.2⟩)
  exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,dest])

/-! ### The ghost -/

/-- An environment with other arrays. -/
def refill (e : Kernel.Env) (a : Nat → List Nat) : Kernel.Env := {e with arr := a}

abbrev fill (e : Kernel.Env) (bs : List Nat) : Kernel.Env := refill e fun _ => bs
abbrev contents (e : Kernel.Env) : List Nat := e.arr 0

theorem same_refill {ids e e'} (h : Same ids e e') (a) : Same ids (refill e a) (refill e' a) := by
  obtain ⟨f,rfl,hf⟩ := h
  exact ⟨f,rfl,hf⟩

/-- No node of a Tx graph reads the ghost. -/
theorem fill_value {g : Nodes} (h : g.all wordy = true) (cd : TxCall) (e : Kernel.Env) (a) (i : Nat) :
    value g cd (refill e a) i = value g cd e i := by
  have go : ∀ (g : Nodes) v av, g.all wordy = true →
      Kernel.evalFrom P cd.toCall Kernel.noLoops (refill e a) g v av = Kernel.evalFrom P cd.toCall Kernel.noLoops e g v av := by
    intro g
    induction g with
    | nil => intros; rfl
    | cons nd g ih =>
      intro v av h
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      have same : Kernel.evalNode P cd.toCall Kernel.noLoops (refill e a) v av nd =
          Kernel.evalNode P cd.toCall Kernel.noLoops e v av nd := by
        cases nd <;> first | rfl | (simp only [wordy] at h1; contradiction)
      rw [Kernel.evalFrom,Kernel.evalFrom,same,ih _ _ h2]
  show nth (Kernel.evalFrom _ _ _ _ g [] []).1 i = nth (Kernel.evalFrom _ _ _ _ g [] []).1 i
  rw [go g [] [] h]

/-- Tags that say nothing of an array. -/
def flat : Tag → Bool
  | .lit _ | .word _ | .is _ => true
  | _ => false

theorem flat_ok {g : Nodes} (h : g.all wordy = true) {cd : TxCall} {e : Kernel.Env} {a t x} (f : flat t = true)
    (ok : TagOk P cd.toCall Kernel.noLoops e g t x) : TagOk P cd.toCall Kernel.noLoops (refill e a) g t x := by
  cases t <;> simp only [flat] at f <;> try contradiction
  · exact ok
  · exact ⟨ok.1.trans (fill_value h cd e a _).symm,ok.2⟩
  · exact ok

theorem flat_stack {g : Nodes} (h : g.all wordy = true) {cd : TxCall} {e : Kernel.Env} {a} : ∀ {ts st}, ts.all flat = true →
    Stack g cd e ts st → Stack g cd (refill e a) ts st
  | [],[],_,_ => trivial
  | [],_::_,_,s => by cases s
  | _::_,[],_,s => by cases s
  | _::_,_::_,f,s => by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp f
    exact ⟨flat_ok h a s.1,flat_stack h b s.2⟩

theorem of_cond {α : Type} {b : Bool} {x : Option α} {t : α} (h : cond b x none = some t) : b = true ∧ x = some t := by
  cases b
  · cases h
  · exact ⟨rfl,h⟩

/-! ### Memory below the buffer -/

/-- All that is remembered of memory lies below `base`. -/
def beneath (base : Nat) (ws : List Seg) : Bool := ws.all (segIn [(0,base)] [])

private theorem within_le {base off len} (h : within [(0,base)] off len = true) : off + len ≤ base := by
  simpa [within] using h

private theorem beneath_here {base : Nat} {w : Seg} {asm off} (h : segIn [(0,base)] [] w = true)
    (r : w.place.reach asm = .here off) : off + w.len ≤ base := by
  unfold segIn at h
  obtain ⟨place,len,tag,start⟩ := w
  cases place <;> simp only at h
  · cases r; exact within_le h
  · simp [withinPast] at h
  · rename_i b v o
    unfold Place.reach at r
    dsimp only at r
    split at r
    · split at r
      · split at r <;> cases r
        exact within_le h
      · cases r
    · cases r
  · cases r
  · cases h

private theorem word_below {base asm} : ∀ {ws : List Seg} {o t}, beneath base ws = true → wordTag asm ws o = some t → o + 32 ≤ base
  | [],_,_,_,h => by cases h
  | w::ws,o,t,b,h => by
    obtain ⟨b1,b2⟩ := Bool.and_eq_true_iff.mp b
    rw [wordTag] at h
    split at h
    · rename_i off r
      split at h
      · rename_i at_
        have := beneath_here b1 r
        omega
      · split at h
        · exact word_below b2 h
        · cases h
    · split at h
      · exact word_below b2 h
      · cases h
    · exact word_below b2 h
    · split at h
      · exact word_below b2 h
      · cases h

private theorem byte_below {base asm} : ∀ {ws : List Seg} {k t i}, beneath base ws = true → byteTag asm ws k = some (t,i) → k < base
  | [],_,_,_,_,h => by cases h
  | w::ws,k,t,i,b,h => by
    obtain ⟨b1,b2⟩ := Bool.and_eq_true_iff.mp b
    rw [byteTag] at h
    split at h
    · rename_i off r
      split at h
      · rename_i in_
        have := beneath_here b1 r
        omega
      · exact byte_below b2 h
    · split at h
      · cases h
      · exact byte_below b2 h
    · exact byte_below b2 h
    · split at h
      · exact byte_below b2 h
      · cases h

/-- What is known of memory below `base` survives a write past it. -/
theorem beneath_ok {base : Nat} {g : Nodes} {cd e ws mem mem'} (b : beneath base ws = true)
    (same : ∀ k, k < base → mem' k = mem k) (h : Holding g cd e ws mem) : Holding g cd e ws mem' := by
  intro asm ha
  obtain ⟨word,byte⟩ := h asm ha
  refine ⟨fun o t ht => ?_,fun k t i ht => ?_⟩
  · have := word_below b ht
    rw [loadWord_congr fun j hj => same (o+j) (by omega)]
    exact word o t ht
  · rw [same k (byte_below b ht)]
    exact byte k t i ht

/-! ### The open state -/

/-- Where an open region starts, `at_`, and what lies below it. All that is
    remembered of memory is below the literal `lit`. From there to `keep` are
    the bytes of the regions under this one, which `old` has, and from `keep`
    on is room for the words that go before this region. -/
structure Ground where
  lit : Nat
  keep : Nat
  at_ : Nat
  old : Nat → Nat
  le : lit ≤ keep
  room : keep ≤ at_

/-- A region with none under it. -/
def Ground.first (base : Nat) : Ground := ⟨base,base,base,fun _ => 0,Nat.le_refl _,Nat.le_refl _⟩

theorem Ground.low (gr : Ground) : gr.lit ≤ gr.at_ := Nat.le_trans gr.le gr.room

/-- The region lies in memory from its start on, node `stop` is where it ends,
    and what is under it is as it was. -/
def Held (g : Nodes) (cd : TxCall) (gr : Ground) (stop : Nat) (e : Kernel.Env) (mem : Nat → Nat) : Prop :=
  value g cd e stop = gr.at_ + (contents e).length ∧ bytesAt mem gr.at_ (contents e).length = contents e ∧
    ∀ k, gr.lit ≤ k → k < gr.keep → mem k = gr.old k

/-- `Resume` with the buffer open. -/
def Going (g : Nodes) (w : Witness) (gr : Ground) (stop : Nat) (code : List Nat) (cd : TxCall) (ex : Extra) (s : CState)
    (z : Kernel.Env → Prop) (k : Tail) :=
  ∀ (e : Kernel.Env) own m, z e → Bounded e → At w.low cd e s m → Held g cd gr stop e m.mem →
    From cd (ex.full code) (frame m own ex.ret) (k e own)

/-- The environments of `z` with other bytes in the buffer. -/
def Grown (z : Kernel.Env → Prop) (f : Kernel.Env → List Nat) (e' : Kernel.Env) : Prop := ∃ e, z e ∧ e' = fill e (f e)

theorem Going.mono {g w gr stop code cd ex s k} {z z' : Kernel.Env → Prop} (h : ∀ e, z' e → z e)
    (r : Going g w gr stop code cd ex s z k) : Going g w gr stop code cd ex s z' k :=
  fun e own m hz => r e own m (h e hz)

/-- A rule that ends the frame needs nothing of the buffer. -/
theorem Resume.going {g w gr stop code cd ex s z k} (r : Resume w.low code cd ex s z k) :
    Going g w gr stop code cd ex s z k := fun e own m hz he hm _ => r e own m hz he hm

theorem held_kept {g cd gr stop e mem mem'} (same : ∀ k, gr.lit ≤ k → mem' k = mem k) (h : Held g cd gr stop e mem) :
    Held g cd gr stop e mem' :=
  ⟨h.1,(bytesAt_congr _ _ _ fun i _ => by rw [same _ (Nat.le_trans gr.low (Nat.le_add_right _ _))]).trans h.2.1,
    fun k a b => (same k a).trans (h.2.2 k a b)⟩

/-- Open an empty buffer. The words that memory holds are remembered where all
    of them lie below it. -/
def begin (g : Nodes) (base stop : Nat) (s : CState) : Option CState :=
  let mem := remember flat s.mem
  cond (isNum (bare g) stop base && s.tags.all flat) (some {s with mem := cond (beneath base mem) mem []}) none

theorem begin_ok {g w base stop code cd ex s t z k} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (h : begin g base stop s = some t) (next : Going g w (.first base) stop code cd ex t (Grown z fun _ => []) k) :
    Resume w.low code cd ex s z fun e own => k (fill e []) own := by
  intro e own m hz he hm
  obtain ⟨ok,h⟩ := of_cond h
  cases h
  obtain ⟨num,ts⟩ := Bool.and_eq_true_iff.mp ok
  refine next _ own m ⟨e,hz,rfl⟩ he ⟨hm.1,flat_stack lw ts hm.2.1,?_⟩ ⟨?_,rfl,fun k a b => absurd a (Nat.not_le_of_lt b)⟩
  · dsimp only
    cases beneath base (remember flat s.mem)
    · exact memOk_nil' _
    · exact remember_ok (fun t x f h => flat_ok lw f h) hm.2.2
  rw [fill_value gw]
  exact isNum_ok v.given num

/-- Close it. What is known of the stack and of memory holds with the arrays
    from before, too. -/
def shut (s : CState) : Option CState := cond (s.tags.all flat) (some {s with mem := remember flat s.mem}) none

theorem shut_ok {g : Nodes} {code cd} {ex : Extra} {s t a k} {z z' : Kernel.Env → Prop} (lw : g.all wordy = true)
    (h : shut s = some t) (to : ∀ e, z e → z' (refill e a)) (next : Resume g code cd ex t z' k) :
    Resume g code cd ex s z fun e => k (refill e a) := by
  intro e own m hz he hm
  obtain ⟨ts,h⟩ := of_cond h
  cases h
  exact next _ own m (to e hz) he ⟨hm.1,flat_stack lw ts hm.2.1,remember_ok (fun t x f h => flat_ok lw f h) hm.2.2⟩

/-! ### Rules that write nothing past `base` -/

/-- A span with every write below the buffer. -/
def hold (w : Witness) (code : List Nat) (base : Nat) (s : CState) (b : Span) : Option CState :=
  (advance w.graph code s b).bind fun t => cond (beneath base t.mem) (some t) none

theorem hold_ok {g w gr stop code cd ex s b t z k} (v : Valid g w) (h : hold w code gr.lit s b = some t)
    (next : Going g w gr stop code cd ex t z k) : Going g w gr stop code cd ex s z k := by
  intro e own m hz he hm hh
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  cases ok : beneath gr.lit u.mem <;> rw [ok] at h <;> cases h
  refine advance_kept (x := w.graph) (g := w.low) (R := [(0,gr.lit)]) v.low.graph hu _ hm ok fun m' hm' kept => ?_
  refine next e own m' hz he hm' (held_kept (fun k hk => kept k ?_) hh)
  rintro ⟨p,hp,lo,hi⟩
  cases List.mem_singleton.mp hp
  simp only at hi
  omega

theorem jumps_open {g w gr stop code cd ex s ok a b k} {z : Kernel.Env → Prop} {n : Kernel.Env → Nat}
    (h : jumps code s ok = some (a,b))
    (top : ∀ ts st e, ok ts = true → Bounded e → Stack w.low cd e ts st → ∃ r, st = n e :: r ∧ Stack w.low cd e (drop 1 ts) r)
    (ha : Going g w gr stop code cd ex a (fun e => z e ∧ n e ≠ 0) k)
    (hb : Going g w gr stop code cd ex b (fun e => z e ∧ n e = 0) k) :
    Going g w gr stop code cd ex s z k := by
  intro e own m hz he hm hh
  simp only [jumps,opcode_eq] at h
  split at h <;> try contradiction
  rename_i d ts tags
  split at h <;> try contradiction
  rename_i ok
  simp only [Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨dec,dest,args⟩ := ok
  replace dec := ex.fetch dec
  replace dest := ex.dest dest
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨x,xs,eq,hx,tail⟩ := rel_cons stack
  change x = d at hx
  obtain ⟨r,rfl,hs⟩ := top ts xs e args he tail
  subst x
  by_cases zero : n e = 0
  · refine onward ?_ (hb e own ⟨s.pc+1,r,m.mem⟩ ⟨hz,zero⟩ he ⟨rfl,hs,hm.2.2⟩ hh)
    exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,zero,hm.1])
  · refine onward ?_ (ha e own ⟨d,r,m.mem⟩ ⟨hz,zero⟩ he ⟨rfl,hs,hm.2.2⟩ hh)
    exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,zero,dest])

/-- `zeroOf` names what is zero just where node `i` is not. `Control` keeps its
    own proof of this to itself. -/
private theorem zero_of {g : Nodes} {c : Ctx} {ts i r} {cd : TxCall} {e : Kernel.Env}
    (hc : CtxOk g c) (h : zeroOf c ts i = some r) :
    value g cd e i = 0 ↔ value g cd e r ≠ 0 := by
  unfold zeroOf at h
  split at h
  · rename_i q hq
    cases h
    unfold negatedTest at hq
    split at hq <;> try contradiction
    rename_i hn
    split at hq <;> try contradiction
    rename_i below
    cases hq
    have den := Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc hn) (⟨below,trivial⟩ : allBelow _ [_])
    simp only [List.map_cons,List.map_nil,Op.eval] at den
    change value g cd e i = if value g cd e r = 0 then 1 else 0 at den
    rw [den]
    split <;> simp [*]
  · split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i x y a b hi hr
    split at h <;> try contradiction
    rename_i ok
    obtain ⟨hx,hy,ha,hb,rfl,rfl⟩ := ok
    cases h
    have di := Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc hi) (⟨hx,hy,trivial⟩ : allBelow _ [_,_])
    have dr := Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc hr) (⟨ha,hb,trivial⟩ : allBelow _ [_,_])
    simp only [List.map_cons,List.map_nil,Op.eval] at di dr
    change value g cd e i = if value g cd e x = value g cd e y then 1 else 0 at di
    change value g cd e r = value g cd e x ^^^ value g cd e y at dr
    rw [di,dr]
    by_cases eq : value g cd e x = value g cd e y
    · simp [eq]
    · have ne : value g cd e x ^^^ value g cd e y ≠ 0 := fun h => eq (by
        have h := congrArg (· ^^^ value g cd e y) h
        simpa [Nat.xor_assoc] using h)
      simp [eq,ne]

/-- `fork_to` with the buffer open. -/
theorem fork_open {g w gr stop code cd ex s i a b k} {z : Kernel.Env → Prop} (v : Valid g w)
    (h : fork g w code s i = some (a,b))
    (ha : Going g w gr stop code cd ex a (fun e => z e ∧ value g cd e i ≠ 0) k)
    (hb : Going g w gr stop code cd ex b (fun e => z e ∧ value g cd e i = 0) k) :
    Going g w gr stop code cd ex s z k := by
  unfold fork at h
  split at h
  · rename_i ways hj
    cases h
    exact jumps_open hj (fun _ _ _ ok he hs => pop v ok he hs) ha hb
  split at h <;> try contradiction
  rename_i r hr
  obtain ⟨⟨u,t⟩,hj,eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  have lt : i < g.length := by
    apply Decidable.byContradiction
    intro no
    unfold jumps at hj
    split at hj <;> simp [no] at hj
  have flips : ∀ e, Bounded e → (value g cd e i = 0 ↔ value w.low cd e r ≠ 0) := by
    intro e he
    rw [← v.refines cd e i he lt]
    exact zero_of v.low hr
  refine jumps_open (n := fun e => value w.low cd e r) hj (fun ts st e ok he hs => ?_) ?_ ?_
  · obtain ⟨rest,eq,_,tail⟩ := exactAll_sound v.low _ _ _ (Bool.and_eq_true_iff.mp ok).2 hs
    exact ⟨rest,eq,tail⟩
  · exact fun e own m hz he hm => hb e own m ⟨hz.1,(flips e he).mpr hz.2⟩ he hm
  · exact fun e own m hz he hm => ha e own m ⟨hz.1,fun h => (flips e he).mp h hz.2⟩ he hm

/-- The end of the buffer keeps its value when words `ids` are bound. -/
theorem held_same {g : Nodes} {cd gr stop ids e e' mem} (fr : (g.take (stop+1)).all (avoids ids) = true)
    (s : Same ids e e') (hh : Held g cd gr stop e mem) : Held g cd gr stop e' mem := by
  have eq := steady (cd := cd) fr (Nat.lt_succ_self _) s
  obtain ⟨f,rfl,_⟩ := s
  exact ⟨eq.trans hh.1,hh.2⟩

def loadB (g : Nodes) (w : Witness) (stop : Nat) (code : List Nat) (s : CState) (q : Read) (j : Nat) : Option CState :=
  cond ((g.take (stop+1)).all (avoids [j])) (load g w code s q j) none

theorem load_open {z g w gr stop code cd ex s q j t k} (v : Valid g w) (h : loadB g w stop code s q j = some t)
    (next : Going g w gr stop code cd ex t (Reach [j] z) k) :
    Going g w gr stop code cd ex s z fun e own => k (bindWord e j (q.get cd own ex (value g cd e))) own := by
  intro e own m hz he hm hh
  obtain ⟨fs,h⟩ := of_cond h
  simp only [load,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨dec,args,node,fr⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  let a := q.get cd own ex (value g cd e)
  have ha : a < W := by
    cases q <;> first
      | exact Nat.mod_lt _ (by decide)
      | exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2^160)) (by decide : 2^160 < W)
  refine onward (m' := frame ⟨s.pc+1,a::rest,m.mem⟩ own ex.ret) ?_
    (next _ _ _ (reach_bind hz j a) (bounded he ha) ⟨rfl,bound v ha node fr hs,rebind_mem fr a hm.2.2⟩ (held_same fs (same_bind _ _ _) hh))
  rw [EVM.step,show (frame m own ex.ret).pc = s.pc from hm.1,dec]
  obtain ⟨pc,st,mem⟩ := m
  simp only at eq
  subst st
  cases q <;> first | rfl | exact congrArg (fun a => EVM.Action.next ⟨_,a :: rest,mem,own,ex.ret⟩) (Nat.mod_mod _ _).symm

def lookB (g : Nodes) (w : Witness) (stop : Nat) (code : List Nat) (s : CState) (q : Look) (j : Nat) : Option CState :=
  cond ((g.take (stop+1)).all (avoids [j])) (look g w code s q j) none

theorem look_open {z g w gr stop code cd ex s q j t k} (v : Valid g w) (h : lookB g w stop code s q j = some t)
    (next : Going g w gr stop code cd ex t (Reach [j] z) k) :
    Going g w gr stop code cd ex s z fun e own => q.eval (value g cd e) own fun n => k (bindWord e j n) own := by
  intro e own m hz he hm hh
  obtain ⟨fs,h'⟩ := of_cond h
  simp only [look,opcode_eq] at h'
  split at h' <;> try contradiction
  rename_i ok
  cases h'
  obtain ⟨dec,args,node,fr⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  obtain ⟨pc,st,mem⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  simp only at eq
  subst eq
  have go (n : Nat) : From cd (ex.full code) (frame ⟨s.pc+1,n % W :: rest,mem⟩ own ex.ret) (k (bindWord e j (n % W)) own) :=
    have lt : n % W < W := Nat.mod_lt _ (by decide)
    next _ _ _ (reach_bind hz j _) (bounded he lt) ⟨rfl,bound v lt node fr hs,rebind_mem fr _ hm.2.2⟩ (held_same fs (same_bind _ _ _) hh)
  cases q <;> simp only [Look.eval] <;> rw [From] <;>
    exact ⟨1,_,by simp only [segment,EVM.step,frame,dec,Look.op,Look.args,EVM.execute,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append],go⟩

/-! ### Rules that write at the end -/

/-- Node `i` is node `a` and `n` more. Where both are numbers so is the sum:
    the tags of the check know it as such. -/
def plus (c : Ctx) (i a n : Nat) : Bool :=
  match c.node i with
  | some (.op .add [x,y]) => decide (x = a ∧ x < i ∧ y < i) && isNum c y n
  | some (.num b) => match c.node a with
    | some (.num x) => Nat.beq b (wadd x n)
    | _ => false
  | _ => false

theorem plus_ok {g cd e i a n} (hc : CtxOk g (bare g)) (h : plus (bare g) i a n = true) :
    value g cd e i = wadd (value g cd e a) n := by
  unfold plus at h
  split at h
  · rename_i x y nd
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,lx,ly⟩,hy⟩ := h
    have d : value g cd e i = wadd (value g cd e x) (value g cd e y) :=
      Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])
    rw [d,isNum_ok hc hy]
  · rename_i b nd
    split at h
    · rename_i x na
      rw [show value g cd e i = b from Kernel.den_num _ _ _ _ _ (ctx_node hc nd),
        show value g cd e a = x from Kernel.den_num _ _ _ _ _ (ctx_node hc na)]
      exact Nat.eq_of_beq_eq_true h
    · cases h
  · cases h

/-- What the rules below ask of what is left on the stack and of memory. -/
def tidy (base : Nat) (ts : List Tag) (mem : List Seg) : Bool :=
  ts.all flat && beneath base (remember flat mem)

private theorem filled_state {w : Witness} {base cd e bs ts st mem mem' ws pc} (lw : w.low.all wordy = true) (ok : tidy base ts ws = true)
    (hs : Stack w.low cd e ts st) (hm : Holding w.low cd e ws mem) (same : ∀ k, k < base → mem' k = mem k) :
    At w.low cd (fill e bs) ⟨pc,ts,remember flat ws⟩ ⟨pc,st,mem'⟩ := by
  simp only [tidy,Bool.and_eq_true] at ok
  obtain ⟨f,b⟩ := ok
  exact ⟨rfl,flat_stack lw f hs,beneath_ok b same (remember_ok (fun t x f h => flat_ok lw f h) hm)⟩

/-- MSTORE of node `x` at the end. -/
def putWord (g : Nodes) (w : Witness) (code : List Nat) (base stop stop' x : Nat) (s : CState) : Option CState :=
  let ts := drop 2 s.tags
  if opcode code s.pc = some (ofStock .mstore,s.pc+1) ∧ operands g w s.tags [stop,x] = true ∧
      plus (bare g) stop' stop 32 = true ∧ tidy base ts s.mem = true then
    some ⟨s.pc+1,ts,remember flat s.mem⟩ else none

theorem putWord_ok {g w gr stop stop' x code cd ex s t z k} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (h : putWord g w code gr.lit stop stop' x s = some t)
    (small : ∀ e, z e → gr.at_ + (contents e).length + 32 < W)
    (next : Going g w gr stop' code cd ex t (Grown z fun e => contents e ++ bytesOf 32 (value g cd e x)) k) :
    Going g w gr stop code cd ex s z fun e own => k (fill e (contents e ++ bytesOf 32 (value g cd e x))) own := by
  intro e own m hz he hm ⟨hstop,hmem,under⟩
  have lo := gr.low
  have ro := gr.room
  simp only [putWord,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨dec,args,more,tid⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  have small := small e hz
  obtain ⟨pc,st,mem⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append] at eq
  subst eq
  have len : (bytesOf 32 (value g cd e x)).length = 32 := bytesOf_length _ _
  refine onward (m' := frame ⟨s.pc+1,rest,storeWord mem (value g cd e stop) (value g cd e x)⟩ own ex.ret) (step_next dec rfl)
    (next _ own _ ⟨e,hz,rfl⟩ he (filled_state lw tid hs hm.2.2 fun k hk => ?_) ⟨?_,?_,fun k a b => (storeWord_out _ _ _ (.inl ?_)).trans (under k a b)⟩)
  · exact storeWord_out _ _ _ (.inl (by rw [hstop]; omega))
  rotate_left 2
  · rw [hstop]; omega
  · rw [fill_value gw,plus_ok v.given more,hstop]
    show wadd _ 32 = gr.at_ + (contents e ++ _).length
    rw [List.length_append,len]
    exact (Nat.mod_eq_of_lt (show gr.at_ + (contents e).length + 32 < W by omega) : wadd (gr.at_ + (contents e).length) 32 = _).trans (Nat.add_assoc ..)
  · show bytesAt _ gr.at_ (contents e ++ _).length = contents e ++ _
    rw [List.length_append,len,bytesAt_add]
    congr 1
    · refine (bytesAt_congr _ _ _ fun i hi => ?_).trans hmem
      exact congrArg (· % 256) (storeWord_out _ _ _ (.inl (by rw [hstop]; omega)))
    · show bytesAt (storeWord mem _ _) _ 32 = _
      rw [← hstop,bytesAt_word,loadWord_store_same,Nat.mod_eq_of_lt (value_lt gw he cd x)]

/-- `stop'` is past `len` bytes from `stop` on and the zeros that fill them. -/
def padded (c : Ctx) (i a len : Nat) : Bool :=
  match c.node i with
  | some (.op .add [x,y]) => decide (x = a ∧ x < i ∧ y < i) && filled c y len
  | _ => false

/-- Node `i` is `a + b`. -/
def sumOf (c : Ctx) (i a b : Nat) : Bool :=
  match c.node i with
  | some (.op .add [x,y]) => decide (x = a ∧ y = b ∧ x < i ∧ y < i)
  | _ => false

/-- MSTORE of a zero where `len` bytes will end, then CALLDATACOPY of them to
    the end of the buffer. Padding of the caller is not copied. -/
def putBytes (g : Nodes) (w : Witness) (code : List Nat) (base stop stop' off len last : Nat) (s : CState) : Option CState :=
  match s.tags with
  | a :: .lit z :: b :: c :: d :: ts =>
    if (opcode code s.pc = some (ofStock .mstore,s.pc+1) ∧ opcode code (s.pc+1) = some (ofStock .cdcopy,s.pc+2) ∧ z = 0) ∧
        operands g w [a,b,c,d] [last,stop,off,len] = true ∧ sumOf (bare g) last stop len = true ∧
        padded (bare g) stop' stop len = true ∧ tidy base ts s.mem = true then
      some ⟨s.pc+2,ts,remember flat s.mem⟩ else none
  | _ => none

theorem zeros (f : Nat → Nat) : ∀ n o, (∀ i, i < n → f (o+i) = 0) → bytesAt f o n = List.replicate n 0
  | 0,_,_ => rfl
  | n+1,o,h => by
    simp only [bytesAt,List.replicate_succ]
    rw [zeros f n (o+1) fun i hi => by rw [Nat.add_assoc,Nat.add_comm 1 i]; exact h (i+1) (by omega)]
    rw [show f o = 0 from h 0 (by omega)]

theorem putBytes_ok {g w gr stop stop' off len last code cd ex s t z k} (v : Valid g w) (gw : g.all wordy = true)
    (lw : w.low.all wordy = true) (h : putBytes g w code gr.lit stop stop' off len last s = some t)
    (near : ∀ e, z e → value g cd e len < 2^160) (small : ∀ e, z e → gr.at_ + (contents e).length < 2^241)
    (next : Going g w gr stop' code cd ex t (Grown z fun e => contents e ++
      (bytesAt cd.data (value g cd e off) (value g cd e len) ++ Tx.padding (value g cd e len))) k) :
    Going g w gr stop code cd ex s z fun e own => k (fill e (contents e ++
      (bytesAt cd.data (value g cd e off) (value g cd e len) ++ Tx.padding (value g cd e len)))) own := by
  intro e own m hz he hm ⟨hstop,hmem,under⟩
  have lo := gr.low
  have ro := gr.room
  unfold putBytes at h
  split at h <;> try contradiction
  rename_i a z0 b c d ts tags
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨⟨p0,p1,rfl⟩,args,hlast,more,tid⟩ := ok
  rw [opcode_eq] at p0 p1
  replace p0 := ex.fetch p0
  replace p1 := ex.fetch p1
  have near := near e hz
  have small := small e hz
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨x0,_,eq,h0,s1⟩ := rel_cons stack
  obtain ⟨x1,_,rfl,h1,s2⟩ := rel_cons s1
  obtain ⟨x2,_,rfl,h2,s3⟩ := rel_cons s2
  obtain ⟨x3,_,rfl,h3,s4⟩ := rel_cons s3
  obtain ⟨x4,rest,rfl,h4,s5⟩ := rel_cons s4
  cases h1
  obtain ⟨_,vals,_⟩ := pop v args he (st := [x0,x2,x3,x4]) ⟨h0,h2,h3,h4,trivial⟩
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.cons.injEq] at vals
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := vals
  have big : 2^241 + 2^161 < W := by decide
  have vlast : value g cd e last = value g cd e stop + value g cd e len := by
    unfold sumOf at hlast
    split at hlast <;> try contradiction
    rename_i x y nd
    obtain ⟨rfl,rfl,lx,ly⟩ := of_decide_eq_true hlast
    have d : value g cd e last = wadd (value g cd e x) (value g cd e y) :=
      Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node v.given nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])
    rw [d]; exact Nat.mod_eq_of_lt (by omega)
  have pad : (32 - value g cd e len % 32) % 32 < 32 := Nat.mod_lt _ (by decide)
  have vstop : value g cd e stop' = value g cd e stop + (value g cd e len + (32 - value g cd e len % 32) % 32) := by
    unfold padded at more
    split at more <;> try contradiction
    rename_i x y nd
    simp only [Bool.and_eq_true,decide_eq_true_eq] at more
    obtain ⟨⟨rfl,lx,ly⟩,hy⟩ := more
    have d : value g cd e stop' = wadd (value g cd e x) (value g cd e y) :=
      Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node v.given nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])
    rw [d,filled_ok v.given near hy]; exact Nat.mod_eq_of_lt (by omega)
  rw [hstop] at vlast vstop
  obtain ⟨pc,st,mem⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  simp only at eq
  subst eq
  have low : ∀ k, k < gr.at_ + (contents e).length → copyData cd.data (value g cd e off) (value g cd e stop) (value g cd e len) (storeWord mem (value g cd e last) 0) k = mem k := by
    intro k hk
    simp only [copyData]
    rw [ite_eq_right (by omega),storeWord_out _ _ _ (.inl (by omega))]
  have padLen : (Tx.padding (value g cd e len)).length = (32 - value g cd e len % 32) % 32 := List.length_replicate ..
  refine onward (m' := frame ⟨s.pc+1,_,storeWord mem (value g cd e last) 0⟩ own ex.ret) (step_next p0 rfl) <|
    onward (m' := frame ⟨s.pc+2,rest,copyData cd.data (value g cd e off) (value g cd e stop) (value g cd e len) (storeWord mem (value g cd e last) 0)⟩ own ex.ret) (step_next p1 rfl)
      (next _ own _ ⟨e,hz,rfl⟩ he (filled_state lw tid s5 hm.2.2 fun k hk => low k (by omega)) ⟨?_,?_,fun k a b => (low k (by omega)).trans (under k a b)⟩)
  · rw [fill_value gw,vstop]
    show _ = gr.at_ + (contents e ++ _).length
    rw [List.length_append,List.length_append,bytesAt_length,padLen]; omega
  · show bytesAt _ gr.at_ (contents e ++ _).length = contents e ++ _
    rw [List.length_append,List.length_append,bytesAt_length,padLen,bytesAt_add,bytesAt_add _ (value g cd e len)]
    congr 1
    · refine (bytesAt_congr _ _ _ fun i hi => ?_).trans hmem
      exact congrArg (· % 256) (low _ (by omega))
    congr 1
    · refine bytesAt_congr _ _ _ fun i hi => ?_
      simp only [copyData]
      rw [ite_eq_left ⟨by omega,by omega⟩,Nat.mod_mod,hstop]
      congr 2; omega
    · refine zeros _ _ _ fun i hi => ?_
      simp only [copyData]
      rw [ite_eq_right (by omega),storeWord_in _ _ _ (by omega) (by omega)]
      have all : ∀ i : Fin 32, (bytesOf 32 0).getD i.val 0 = 0 := by decide
      exact all ⟨_,by omega⟩

/-- CALLDATACOPY of `len` bytes to the end, with nothing after them. -/
def putRaw (g : Nodes) (w : Witness) (code : List Nat) (base stop stop' off len : Nat) (s : CState) : Option CState :=
  let ts := drop 3 s.tags
  if opcode code s.pc = some (ofStock .cdcopy,s.pc+1) ∧ operands g w s.tags [stop,off,len] = true ∧
      sumOf (bare g) stop' stop len = true ∧ tidy base ts s.mem = true then
    some ⟨s.pc+1,ts,remember flat s.mem⟩ else none

theorem putRaw_ok {g w gr stop stop' off len code cd ex s t z k} (v : Valid g w) (gw : g.all wordy = true)
    (lw : w.low.all wordy = true) (h : putRaw g w code gr.lit stop stop' off len s = some t)
    (small : ∀ e, z e → gr.at_ + (contents e).length + value g cd e len < W)
    (next : Going g w gr stop' code cd ex t
      (Grown z fun e => contents e ++ bytesAt cd.data (value g cd e off) (value g cd e len)) k) :
    Going g w gr stop code cd ex s z fun e own =>
      k (fill e (contents e ++ bytesAt cd.data (value g cd e off) (value g cd e len))) own := by
  intro e own m hz he hm ⟨hstop,hmem,under⟩
  have lo := gr.low
  have ro := gr.room
  simp only [putRaw,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨dec,args,more,tid⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  have small := small e hz
  have vstop : value g cd e stop' = gr.at_ + (contents e).length + value g cd e len := by
    unfold sumOf at more
    split at more <;> try contradiction
    rename_i x y nd
    obtain ⟨rfl,rfl,lx,ly⟩ := of_decide_eq_true more
    have d : value g cd e stop' = wadd (value g cd e x) (value g cd e y) :=
      Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node v.given nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])
    rw [d,hstop]; exact Nat.mod_eq_of_lt small
  obtain ⟨pc,st,mem⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append] at eq
  subst eq
  have low : ∀ k, k < gr.at_ + (contents e).length →
      copyData cd.data (value g cd e off) (value g cd e stop) (value g cd e len) mem k = mem k := by
    intro k hk
    simp only [copyData]
    rw [ite_eq_right (by omega)]
  refine onward (m' := frame ⟨s.pc+1,rest,copyData cd.data (value g cd e off) (value g cd e stop) (value g cd e len) mem⟩ own ex.ret)
    (step_next dec rfl) (next _ own _ ⟨e,hz,rfl⟩ he (filled_state lw tid hs hm.2.2 fun k hk => low k (by omega)) ⟨?_,?_,fun k a b => (low k (by omega)).trans (under k a b)⟩)
  · rw [fill_value gw,vstop]
    show _ = gr.at_ + (contents e ++ _).length
    rw [List.length_append,bytesAt_length]; omega
  · show bytesAt _ gr.at_ (contents e ++ _).length = contents e ++ _
    rw [List.length_append,bytesAt_length,bytesAt_add]
    congr 1
    · refine (bytesAt_congr _ _ _ fun i hi => ?_).trans hmem
      exact congrArg (· % 256) (low _ (by omega))
    · refine bytesAt_congr _ _ _ fun i hi => ?_
      simp only [copyData]
      rw [ite_eq_left ⟨by omega,by omega⟩,Nat.mod_mod,hstop]
      congr 2; omega

/-- Node `y` has the last `n` bytes of node `x` as its first ones, and zeros
    after them. -/
def raised (c : Ctx) (y x n : Nat) : Bool :=
  match c.node y with
  | some (.op .shl [f,z]) => decide (z = x ∧ f < y ∧ z < y) && isNum c f (8*(32-n))
  | some (.num b) => match c.node x with
    | some (.num a) => Nat.beq b (wshl (8*(32-n)) a)
    | _ => false
  | _ => false

theorem raised_ok {g cd e y x n} (hc : CtxOk g (bare g)) (h : raised (bare g) y x n = true) :
    value g cd e y = wshl (8*(32-n)) (value g cd e x) := by
  unfold raised at h
  split at h
  · rename_i f z nd
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,lf,lz⟩,hf⟩ := h
    have d : value g cd e y = wshl (value g cd e f) (value g cd e z) :=
      Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lf,lz,trivial⟩ : allBelow _ [_,_])
    rw [d,isNum_ok hc hf]
  · rename_i b nd
    split at h
    · rename_i a na
      rw [show value g cd e y = b from Kernel.den_num _ _ _ _ _ (ctx_node hc nd),
        show value g cd e x = a from Kernel.den_num _ _ _ _ _ (ctx_node hc na)]
      exact Nat.eq_of_beq_eq_true h
    · cases h
  · cases h

/-- The first `n` bytes of a word that was beyond so far to the left. -/
theorem raised_bytes {n : Nat} (x : Nat) (pos : 0 < n) (le : n ≤ 32) :
    (bytesOf 32 (wshl (8*(32-n)) x)).take n = bytesOf n x := by
  have cut : bytesOf 32 (wshl (8*(32-n)) x) = bytesOf n (wshl (8*(32-n)) x >>> (8*(32-n))) ++ bytesOf (32-n) (wshl (8*(32-n)) x) := by
    have := Kernel.bytesOf_split n (32-n) (wshl (8*(32-n)) x)
    rwa [show n + (32-n) = 32 by omega] at this
  have mod (v : Nat) : bytesOf n (v % 256^n) = bytesOf n v := by
    have := Kernel.bytesOf_beNat (bytesOf n v) (fun b hb => Kernel.bytesOf_lt n v b hb)
    rwa [bytesOf_length,Kernel.beNat_bytesOf] at this
  have low : wshl (8*(32-n)) x >>> (8*(32-n)) = x % 256^n := by
    show (if 8*(32-n) < 256 then x * 2^(8*(32-n)) % W else 0) >>> _ = _
    rw [ite_eq_left (by omega),Nat.shiftRight_eq_div_pow,show W = 2^(8*(32-n)) * 256^n by
      rw [show (256 : Nat)^n = 2^(8*n) by rw [show (256 : Nat) = 2^8 by decide,← Nat.pow_mul],← Nat.pow_add,
        show 8*(32-n) + 8*n = 256 by omega]; rfl,
      Nat.mul_comm x,Nat.mul_mod_mul_left,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  rw [cut,low,mod]
  exact List.take_left' (bytesOf_length _ _)

/-- MSTORE of node `y` at the end, whose first `n` bytes are kept: the last
    ones of node `x`. -/
def putPart (g : Nodes) (w : Witness) (code : List Nat) (base stop stop' n x y : Nat) (s : CState) : Option CState :=
  let ts := drop 2 s.tags
  if (0 < n ∧ n < 32) ∧ opcode code s.pc = some (ofStock .mstore,s.pc+1) ∧ operands g w s.tags [stop,y] = true ∧
      raised (bare g) y x n = true ∧ plus (bare g) stop' stop n = true ∧ tidy base ts s.mem = true then
    some ⟨s.pc+1,ts,remember flat s.mem⟩ else none

theorem putPart_ok {g w gr stop stop' n x y code cd ex s t z k} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (h : putPart g w code gr.lit stop stop' n x y s = some t)
    (small : ∀ e, z e → gr.at_ + (contents e).length + 32 < W)
    (next : Going g w gr stop' code cd ex t (Grown z fun e => contents e ++ bytesOf n (value g cd e x)) k) :
    Going g w gr stop code cd ex s z fun e own => k (fill e (contents e ++ bytesOf n (value g cd e x))) own := by
  intro e own m hz he hm ⟨hstop,hmem,under⟩
  have lo := gr.low
  have ro := gr.room
  simp only [putPart,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨⟨pos,lt⟩,dec,args,up,more,tid⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  have small := small e hz
  obtain ⟨pc,st,mem⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append] at eq
  subst eq
  have len : (bytesOf n (value g cd e x)).length = n := bytesOf_length _ _
  refine onward (m' := frame ⟨s.pc+1,rest,storeWord mem (value g cd e stop) (value g cd e y)⟩ own ex.ret) (step_next dec rfl)
    (next _ own _ ⟨e,hz,rfl⟩ he (filled_state lw tid hs hm.2.2 fun k hk => ?_) ⟨?_,?_,fun k a b => (storeWord_out _ _ _ (.inl ?_)).trans (under k a b)⟩)
  · exact storeWord_out _ _ _ (.inl (by rw [hstop]; omega))
  rotate_left 2
  · rw [hstop]; omega
  · rw [fill_value gw,plus_ok v.given more,hstop]
    show wadd _ n = gr.at_ + (contents e ++ _).length
    rw [List.length_append,len]
    exact (Nat.mod_eq_of_lt (show gr.at_ + (contents e).length + n < W by omega) : wadd (gr.at_ + (contents e).length) n = _).trans (Nat.add_assoc ..)
  · show bytesAt _ gr.at_ (contents e ++ _).length = contents e ++ _
    rw [List.length_append,len,bytesAt_add]
    congr 1
    · refine (bytesAt_congr _ _ _ fun i hi => ?_).trans hmem
      exact congrArg (· % 256) (storeWord_out _ _ _ (.inl (by rw [hstop]; omega)))
    · show bytesAt (storeWord mem _ _) _ n = _
      rw [← hstop,← bytesAt_take _ _ (Nat.le_of_lt lt),bytesAt_word,loadWord_store_same,Nat.mod_eq_of_lt (value_lt gw he cd y),
        raised_ok v.given up]
      exact raised_bytes _ pos (Nat.le_of_lt lt)

/-- The first `n` bytes of a reply. -/
def replied (n : Nat) (data : List Nat) : List Nat := (data.take n).map (· % 256)

/-- RETURNDATACOPY of the first `len` bytes of the last reply to the end. With
    `full` a zero goes where they will end before that, and the buffer then
    ends after a whole word, as for `putBytes`. -/
def putReply (g : Nodes) (w : Witness) (code : List Nat) (base stop stop' : Nat) (full : Bool) (len last : Nat) (s : CState) : Option CState :=
  match full,s.tags with
  | true,a :: .lit z :: b :: .lit o :: d :: ts =>
    if (opcode code s.pc = some (ofStock .mstore,s.pc+1) ∧ opcode code (s.pc+1) = some (EVM.Instr.retcopy,s.pc+2) ∧ z = 0 ∧ o = 0) ∧
        operands g w [a,b,d] [last,stop,len] = true ∧ sumOf (bare g) last stop len = true ∧
        padded (bare g) stop' stop len = true ∧ tidy base ts s.mem = true then
      some ⟨s.pc+2,ts,remember flat s.mem⟩ else none
  | false,b :: .lit o :: d :: ts =>
    if (opcode code s.pc = some (EVM.Instr.retcopy,s.pc+1) ∧ o = 0) ∧ operands g w [b,d] [stop,len] = true ∧
        sumOf (bare g) stop' stop len = true ∧ tidy base ts s.mem = true then
      some ⟨s.pc+1,ts,remember flat s.mem⟩ else none
  | _,_ => none

private theorem sumOf_ok {g cd e i a b} (hc : CtxOk g (bare g)) (h : sumOf (bare g) i a b = true) :
    value g cd e i = wadd (value g cd e a) (value g cd e b) := by
  unfold sumOf at h
  split at h <;> try contradiction
  rename_i x y nd
  obtain ⟨rfl,rfl,lx,ly⟩ := of_decide_eq_true h
  exact Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])

/-- What `putReply` appends. -/
def Replied (full : Bool) (n : Nat) (data : List Nat) : List Nat := replied n data ++ cond full (Tx.padding n) []

theorem putReply_ok {g w gr stop stop' full len last code cd} {ex : Extra} {s t z k} (v : Valid g w) (gw : g.all wordy = true)
    (lw : w.low.all wordy = true) (h : putReply g w code gr.lit stop stop' full len last s = some t)
    (near : ∀ e, z e → value g cd e len < 2^160) (small : ∀ e, z e → gr.at_ + (contents e).length < 2^241)
    (next : Going g w gr stop' code cd ex t (Grown (fun e => z e ∧ value g cd e len ≤ ex.ret.length)
      fun e => contents e ++ Replied full (value g cd e len) ex.ret) k) :
    Going g w gr stop code cd ex s z fun e own => if value g cd e len ≤ ex.ret.length then
      k (fill e (contents e ++ Replied full (value g cd e len) ex.ret)) own else .halts := by
  intro e own m hz he hm ⟨hstop,hmem,under⟩
  have lo := gr.low
  have ro := gr.room
  have near := near e hz
  have small := small e hz
  have big : 2^241 + 2^161 < W := by decide
  have stack := hm.2.1
  have pad : (32 - value g cd e len % 32) % 32 < 32 := Nat.mod_lt _ (by decide)
  -- The copy itself, over a memory that is the old one below the end.
  have copied (μ : Nat → Nat) (fits : value g cd e len ≤ ex.ret.length) (low : ∀ k, k < gr.at_ + (contents e).length → μ k = m.mem k) :
      bytesAt (copyBytes (ex.ret.drop 0) (value g cd e stop) (value g cd e len) μ) gr.at_ ((contents e).length + value g cd e len) =
        contents e ++ replied (value g cd e len) ex.ret := by
    have least : min (value g cd e len) ex.ret.length = value g cd e len := Nat.min_eq_left fits
    rw [bytesAt_add]
    congr 1
    · refine (bytesAt_congr _ _ _ fun i hi => ?_).trans hmem
      simp only [copyBytes,List.drop_zero,least]
      rw [ite_eq_right (by omega),low _ (by omega)]
    · have cut := bytesAt_cut (copyBytes (ex.ret.drop 0) (value g cd e stop) (value g cd e len) μ) (ex.ret.map (· % 256))
        (value g cd e len) (gr.at_ + (contents e).length) 0 (by simpa using fits) (fun i hi => by
          simp only [copyBytes,List.drop_zero,least]
          rw [ite_eq_left ⟨by omega,by omega⟩,Nat.mod_mod,hstop,Nat.add_sub_cancel_left,Nat.zero_add]
          have lt : i < ex.ret.length := by omega
          rw [getD_of_lt _ lt,getD_of_lt _ (show i < (ex.ret.map (· % 256)).length by simpa using lt),List.getElem_map])
      rw [cut,List.drop_zero,replied,List.map_take]
  have length (fits : value g cd e len ≤ ex.ret.length) : (replied (value g cd e len) ex.ret).length = value g cd e len := by
    rw [replied,List.length_map,List.length_take,Nat.min_eq_left fits]
  have below (μ : Nat → Nat) (k : Nat) (hk : k < gr.at_ + (contents e).length) :
      copyBytes (ex.ret.drop 0) (value g cd e stop) (value g cd e len) μ k = μ k := by
    simp only [copyBytes]
    rw [ite_eq_right (by omega)]
  obtain ⟨pc,st,mem⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  unfold putReply at h
  split at h <;> try contradiction
  · rename_i a z0 b o d ts tags
    split at h <;> try contradiction
    rename_i ok
    cases h
    obtain ⟨⟨p0,p1,rfl,rfl⟩,args,hlast,more,tid⟩ := ok
    rw [opcode_eq] at p0 p1
    replace p0 := ex.fetch p0
    replace p1 := ex.fetch p1
    rw [tags] at stack
    obtain ⟨x0,_,eq,h0,s1⟩ := rel_cons stack
    obtain ⟨x1,_,rfl,h1,s2⟩ := rel_cons s1
    obtain ⟨x2,_,rfl,h2,s3⟩ := rel_cons s2
    obtain ⟨x3,_,rfl,h3,s4⟩ := rel_cons s3
    obtain ⟨x4,rest,rfl,h4,s5⟩ := rel_cons s4
    cases h1; cases h3
    obtain ⟨_,vals,_⟩ := pop v args he (st := [x0,x2,x4]) ⟨h0,h2,h4,trivial⟩
    simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.cons.injEq] at vals
    obtain ⟨rfl,rfl,rfl,_⟩ := vals
    simp only at eq
    subst eq
    have vlast : value g cd e last = value g cd e stop + value g cd e len := by
      rw [sumOf_ok v.given hlast]; exact Nat.mod_eq_of_lt (by omega)
    have vstop : value g cd e stop' = value g cd e stop + (value g cd e len + (32 - value g cd e len % 32) % 32) := by
      unfold padded at more
      split at more <;> try contradiction
      rename_i x y nd
      simp only [Bool.and_eq_true,decide_eq_true_eq] at more
      obtain ⟨⟨rfl,lx,ly⟩,hy⟩ := more
      have d : value g cd e stop' = wadd (value g cd e x) (value g cd e y) :=
        Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node v.given nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])
      rw [d,filled_ok v.given near hy]; exact Nat.mod_eq_of_lt (by omega)
    refine onward (m' := frame ⟨s.pc+1,_,storeWord mem (value g cd e last) 0⟩ own ex.ret) (step_next p0 rfl) ?_
    dsimp only
    split
    · rename_i fits
      have padLen : (Tx.padding (value g cd e len)).length = (32 - value g cd e len % 32) % 32 := List.length_replicate ..
      have low : ∀ k, k < gr.at_ + (contents e).length → storeWord mem (value g cd e last) 0 k = mem k :=
        fun k hk => storeWord_out _ _ _ (.inl (by omega))
      refine onward (m' := frame ⟨s.pc+2,rest,copyBytes (ex.ret.drop 0) (value g cd e stop) (value g cd e len) (storeWord mem (value g cd e last) 0)⟩ own ex.ret)
        (by simp only [EVM.step,frame,p1,EVM.execute,EVM.reply_part _ _ 0 _ _ (by omega : 0 + value g cd e len ≤ ex.ret.length)]
            exact ite_eq_left (by omega))
        (next _ own _ ⟨e,⟨hz,fits⟩,rfl⟩ he (filled_state lw tid s5 hm.2.2 fun k hk => by rw [below _ _ (by omega),low _ (by omega)]) ⟨?_,?_,
          fun k a b => ((below _ _ (by omega)).trans (low _ (by omega))).trans (under k a b)⟩)
      · rw [fill_value gw,vstop,hstop]
        show _ = gr.at_ + (contents e ++ (replied _ _ ++ Tx.padding _)).length
        rw [List.length_append,List.length_append,length fits,padLen]; omega
      · show bytesAt _ gr.at_ (contents e ++ (replied _ _ ++ Tx.padding _)).length = contents e ++ (replied _ _ ++ Tx.padding _)
        rw [List.length_append,List.length_append,length fits,padLen,← Nat.add_assoc,bytesAt_add,copied _ fits low,← List.append_assoc]
        congr 1
        refine zeros _ _ _ fun i hi => ?_
        simp only [copyBytes,List.drop_zero,Nat.min_eq_left fits]
        rw [ite_eq_right (by omega),storeWord_in _ _ _ (by omega) (by omega)]
        have all : ∀ i : Fin 32, (bytesOf 32 0).getD i.val 0 = 0 := by decide
        exact all ⟨_,by omega⟩
    · rename_i short
      rw [From]
      exact ⟨1,by simp only [segment,EVM.step,frame,p1,EVM.execute,show ¬ (0 + value g cd e len ≤ ex.ret.length) by omega,ite_false]⟩
  · rename_i b o d ts tags
    split at h <;> try contradiction
    rename_i ok
    cases h
    obtain ⟨⟨p0,rfl⟩,args,more,tid⟩ := ok
    rw [opcode_eq] at p0
    replace p0 := ex.fetch p0
    rw [tags] at stack
    obtain ⟨x2,_,eq,h2,s3⟩ := rel_cons stack
    obtain ⟨x3,_,rfl,h3,s4⟩ := rel_cons s3
    obtain ⟨x4,rest,rfl,h4,s5⟩ := rel_cons s4
    cases h3
    obtain ⟨_,vals,_⟩ := pop v args he (st := [x2,x4]) ⟨h2,h4,trivial⟩
    simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.cons.injEq] at vals
    obtain ⟨rfl,rfl,_⟩ := vals
    simp only at eq
    subst eq
    have vstop : value g cd e stop' = value g cd e stop + value g cd e len := by
      rw [sumOf_ok v.given more]; exact Nat.mod_eq_of_lt (by omega)
    dsimp only
    split
    · rename_i fits
      refine onward (m' := frame ⟨s.pc+1,rest,copyBytes (ex.ret.drop 0) (value g cd e stop) (value g cd e len) mem⟩ own ex.ret)
        (by simp only [EVM.step,frame,p0,EVM.execute,EVM.reply_part _ _ 0 _ _ (by omega : 0 + value g cd e len ≤ ex.ret.length)]
            exact ite_eq_left (by omega))
        (next _ own _ ⟨e,⟨hz,fits⟩,rfl⟩ he (filled_state lw tid s5 hm.2.2 fun k hk => below _ _ (by omega)) ⟨?_,?_,fun k a b => (below _ _ (by omega)).trans (under k a b)⟩)
      · rw [fill_value gw,vstop,hstop]
        show _ = gr.at_ + (contents e ++ (replied _ _ ++ [])).length
        rw [List.append_nil,List.length_append,length fits]; omega
      · show bytesAt _ gr.at_ (contents e ++ (replied _ _ ++ [])).length = contents e ++ (replied _ _ ++ [])
        rw [List.append_nil,List.length_append,length fits]
        exact copied _ fits fun _ _ => rfl
    · rename_i short
      rw [From]
      exact ⟨1,by simp only [segment,EVM.step,frame,p0,EVM.execute,show ¬ (0 + value g cd e len ≤ ex.ret.length) by omega,ite_false]⟩

/-! ### Rules that hand the bytes over -/

/-- Node `i` is where the buffer ends less `n`. -/
def less (c : Ctx) (i stop n : Nat) : Bool :=
  (Nat.beq n 0 && Nat.beq i stop) || match c.node i with
  | some (.op .sub [x,y]) => decide (x = stop ∧ x < i ∧ y < i) && isNum c y n
  | _ => false

theorem less_ok {g cd e i a n} (hc : CtxOk g (bare g)) (h : less (bare g) i a n = true) (le : n ≤ value g cd e a)
    (lt : value g cd e a < W) : value g cd e i = value g cd e a - n := by
  unfold less at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
    rw [Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1]; rfl
  split at h <;> try contradiction
  rename_i x y nd
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨rfl,lx,ly⟩,hy⟩ := h
  have d : value g cd e i = wsub (value g cd e x) (value g cd e y) :=
    (Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])).trans (by simp [wsub,Op.eval,W,Nat.add_comm])
  rw [d,isNum_ok hc hy]
  unfold wsub
  change (W + value g cd e x - n) % W = _
  rw [show W + value g cd e x - n = (value g cd e x - n) + W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

/-- The words right below the buffer, which go with it. With a selector the
    first four bytes are the end of a word of their own. -/
structure Lead where
  sel : Option Nat := none
  xs : List Nat := []
  deriving Repr, DecidableEq

def Lead.bytes (v : Nat → Nat) (l : Lead) : List Nat :=
  match l.sel with
  | none => wordsBytes (l.xs.map v)
  | some s => callData (v s) (l.xs.map v)

/-- From `off` on, `len` bytes are the words and all of the buffer. -/
def Lead.lies (g : Nodes) (w : Witness) (base stop size : Nat) (s : CState) (l : Lead) (off : Nat) (len : Tag) : Bool :=
  (match l.sel with
    | none => decide (off + 32 * l.xs.length = base) && allBelowB g.length l.xs &&
        checkOuts P (bare w.low) s.mem off (l.xs.map w.atN)
    | some sel => decide (28 ≤ off ∧ off - 28 + 32 * (l.xs.length+1) = base) && allBelowB g.length (sel::l.xs) &&
        checkOuts P (bare w.low) s.mem (off-28) ((sel::l.xs).map w.atN)) &&
    less (bare g) size stop off && operands g w [len] [size]

theorem Lead.lies_ok {g w gr stop size s l off len cd e m n} (v : Valid g w) (gw : g.all wordy = true)
    (h : Lead.lies g w gr.lit stop size s l off len = true) (he : Bounded e) (hm : At w.low cd e s m)
    (first : gr.lit = gr.at_) (hh : Held g cd gr stop e m.mem) (hn : TagOk P cd.toCall Kernel.noLoops e w.low len n) :
    bytesAt m.mem off n = l.bytes (value g cd e) ++ contents e := by
  obtain ⟨hstop,hmem,_⟩ := hh
  rw [first] at h
  obtain ⟨sel,xs⟩ := l
  simp only [Lead.lies,Bool.and_eq_true] at h
  obtain ⟨⟨h,hsize⟩,args⟩ := h
  obtain ⟨_,vals,_⟩ := pop v args he (st := [n]) ⟨hn,trivial⟩
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.cons.injEq] at vals
  have top := value_lt gw he cd stop
  cases sel with
  | none =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨place,lt⟩,outs⟩ := h
    have words := checkOuts_sound v.low hm.2.2 _ _ outs
    rw [List.length_map,refs v cd e he xs lt] at words
    have vn : n = 32 * xs.length + (contents e).length := by
      rw [vals.1,less_ok v.given hsize (by omega) top]; omega
    rw [vn,bytesAt_add,bytesAt_words,words,place,hmem]
    rfl
  | some sel =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨big,place⟩,lt⟩,outs⟩ := h
    have words := checkOuts_sound v.low hm.2.2 _ _ outs
    rw [List.length_map,refs v cd e he _ lt] at words
    simp only [List.length_cons,readWords,List.map_cons,List.cons.injEq] at words
    have vn : n = 4 + 32 * xs.length + (contents e).length := by
      rw [vals.1,less_ok v.given hsize (by omega) top]; omega
    have t := typed_bytes m.mem (off-28) xs.length
    rw [Nat.sub_add_cancel big,words.1,show readWords m.mem (off-28+32) _ = _ from words.2] at t
    rw [vn,bytesAt_add,t,show off + (4 + 32 * xs.length) = gr.at_ by omega,hmem]
    rfl

/-- Who takes the bytes. RETURN and REVERT end the frame. The hash becomes
    word `j`, and so does the status of a call. -/
inductive Out where
  | ret
  | revert
  | log (topics : List Nat)
  | hash (j : Nat)
  | ask (q : Ask) (j : Nat)
  deriving Repr, DecidableEq

def Out.eval (v : Kernel.Env → Nat → Nat) (cd : TxCall) (ex : Extra) (bs : Kernel.Env → List Nat) (o : Out)
    (k : List Nat → Tail) : Tail := fun e s =>
  match o with
  | .ret => output (bs e) s
  | .revert => .reverts (bs e)
  | .log ts => if cd.static then .halts else k ex.ret e (s.emit ⟨ts.map (v e),bs e⟩)
  | .hash j => k ex.ret (bindWord e j (cd.chain.hash (bs e) % W)) s
  | .ask q j => q.eval cd (v e) s (bs e) fun d a s => k d (bindWord e j a) s

def Out.binds : Out → List Nat
  | .hash j | .ask _ j => [j]
  | _ => []

/-- It leaves the return buffer as it was. -/
def Out.still : Out → Bool
  | .ask .. => false
  | _ => true

/-- The instruction that takes the bytes, which `lies` finds at an offset and
    of a length. `go` checks what follows it. -/
def Out.check (g : Nodes) (w : Witness) (code : List Nat) (lies : Tag → Tag → Bool) (near : Nat → Bool)
    (s : CState) (go : CState → Bool) (o : Out) : Bool :=
  match o,s.tags with
  | .ret,off :: len :: _ => decide (opcode code s.pc = some (ofStock .ret,s.pc+1)) && lies off len
  | .revert,off :: len :: _ => decide (opcode code s.pc = some (ofStock .revert,s.pc+1)) && lies off len
  | .log topics,off :: len :: ts =>
    decide (opcode code s.pc = some (.log topics.length,s.pc+1)) && lies off len && operands g w ts topics &&
      go ⟨s.pc+1,drop topics.length ts,s.mem⟩
  | .hash j,off :: len :: ts =>
    let r := w.atN j
    decide (opcode code s.pc = some (ofStock .keccak,s.pc+1)) && lies off len &&
      decide ((bare w.low).node r = some (.wvar j)) && fresh w.low j r ts &&
      go ⟨s.pc+1,.is r :: ts,remember (live r) s.mem⟩
  | .ask q j,ts => (dial g w code s.pc ts s.mem q j near lies).any go
  | _,_ => false

theorem Out.check_ok {g w lies near code cd} {ex : Extra} {s go o} {bs : Kernel.Env → List Nat} {k : List Nat → Tail} {e own m}
    (v : Valid g w) (h : Out.check g w code lies near s go o = true)
    (small : ∀ i, near i = true → value g cd e i < 2^160) (he : Bounded e) (hm : At w.low cd e s m)
    (there : ∀ off len a n, lies off len = true → TagOk P cd.toCall Kernel.noLoops e w.low off a →
      TagOk P cd.toCall Kernel.noLoops e w.low len n → bytesAt m.mem a n = bs e)
    (next : ∀ d t, go t = true → (o.still = true → d = ex.ret) → ∀ e' own' m', Same o.binds e e' → Bounded e' →
      At w.low cd e' t m' → m'.mem = m.mem → From cd (ex.full code) (frame m' own' d) (k d e' own')) :
    From cd (ex.full code) (frame m own ex.ret) (o.eval (value g cd) cd ex bs k e own) := by
  have stack := hm.2.1
  unfold Out.check at h
  split at h
  · rename_i off len ts tags
    obtain ⟨dec,lies⟩ := Bool.and_eq_true_iff.mp h
    replace dec := ex.fetch ((opcode_eq ..).symm.trans (of_decide_eq_true dec))
    rw [tags] at stack
    obtain ⟨o,_,eq,ho,s1⟩ := rel_cons stack
    obtain ⟨n,_,rfl,hn,_⟩ := rel_cons s1
    show From _ _ _ (output (bs e) own)
    rw [← there _ _ _ _ lies ho hn,output_mem]
    split
    · rename_i whole
      exact ⟨1,step_done (i := .ret) (out := .returns _) (hm.1.symm ▸ dec) (by simp only [execI,eq,whole,ite_true])⟩
    · rename_i part
      exact ⟨1,step_done (i := .ret) (out := .raw _) (hm.1.symm ▸ dec) (by simp only [execI,eq,part,ite_false])⟩
  · rename_i off len ts tags
    obtain ⟨dec,lies⟩ := Bool.and_eq_true_iff.mp h
    replace dec := ex.fetch ((opcode_eq ..).symm.trans (of_decide_eq_true dec))
    rw [tags] at stack
    obtain ⟨o,_,eq,ho,s1⟩ := rel_cons stack
    obtain ⟨n,_,rfl,hn,_⟩ := rel_cons s1
    show From _ _ _ (.reverts (bs e))
    rw [← there _ _ _ _ lies ho hn,From]
    exact ⟨1,step_done (i := .revert) (out := .reverts _) (hm.1.symm ▸ dec) (by simp only [execI,eq])⟩
  · rename_i topics off len ts tags
    simp only [Bool.and_eq_true,decide_eq_true_eq,opcode_eq] at h
    obtain ⟨⟨⟨dec,lies⟩,args⟩,on⟩ := h
    replace dec := ex.fetch dec
    rw [tags] at stack
    obtain ⟨o,_,eq,ho,s1⟩ := rel_cons stack
    obtain ⟨n,_,rfl,hn,s2⟩ := rel_cons s1
    obtain ⟨r,rfl,tail⟩ := pop v args he s2
    have count : topics.length ≤ (topics.map (value g cd e) ++ r).length := by simp
    have taken : (topics.map (value g cd e) ++ r).take topics.length = topics.map (value g cd e) :=
      List.take_left' (List.length_map _)
    have left : (topics.map (value g cd e) ++ r).drop topics.length = r := List.drop_left' (List.length_map _)
    show From _ _ _ (if cd.static then .halts else _)
    rw [← there _ _ _ _ lies ho hn]
    split
    · rename_i yes
      refine ⟨1,?_⟩
      simp only [segment,EVM.step,frame,hm.1,dec,EVM.execute,eq,count,yes,ite_true]
    · rename_i no
      refine onward ?_ (next ex.ret _ on (fun _ => rfl) _ _ ⟨s.pc+1,r,m.mem⟩ (.refl _ _) he ⟨rfl,tail,hm.2.2⟩ rfl)
      simp only [EVM.step,frame,hm.1,dec,EVM.execute,eq,count,taken,left,ite_true,ite_eq_right no]
  · rename_i j off len ts tags
    simp only [Bool.and_eq_true,decide_eq_true_eq,opcode_eq] at h
    obtain ⟨⟨⟨⟨dec,lies⟩,node⟩,fr⟩,on⟩ := h
    replace dec := ex.fetch dec
    rw [tags] at stack
    obtain ⟨o,_,eq,ho,s1⟩ := rel_cons stack
    obtain ⟨n,r,rfl,hn,s2⟩ := rel_cons s1
    have lt : cd.chain.hash (bs e) % W < W := Nat.mod_lt _ (by decide)
    refine onward (m' := frame ⟨s.pc+1,_::r,m.mem⟩ own ex.ret) ?_
      (next ex.ret _ on (fun _ => rfl) _ _ _ (same_bind e j _) (bounded he lt) ⟨rfl,bound v lt node fr s2,rebind_mem fr _ hm.2.2⟩ rfl)
    rw [← there _ _ _ _ lies ho hn]
    simp only [EVM.step,frame,hm.1,dec,EVM.ofStock,EVM.execute,eq]
  · obtain ⟨t,called,on⟩ := Option.any_eq_true _ _ |>.mp h
    refine dial_ok (z := (e = ·)) (M := (· = m.mem)) v called small (fun d e' own' m' r => ?_) rfl he stack fun off len a n lies ho hn =>
      ⟨m.mem,there _ _ _ _ lies ho hn,hm.2.2,rfl,fun r run => ?_⟩
    · obtain ⟨_,rfl,s⟩ := r
      exact next d t on nofun e' own' m' s
    · rwa [← hm.1] at run
  · contradiction

/-! ### Regions on top of others

A region can start where the one under it ends, or some words past that. Its
start is no literal then, and the words that go before its bytes are written
into that room right before they are handed over, the last of them first. -/

/-- Where a region starts: after `room` words past node `end_` of the one under
    it, or at the literal `base` with none. -/
structure Stand where
  over : Option (Nat × Nat) := none
  /-- The region starts below this. -/
  most : Nat
  deriving Repr, DecidableEq

/-- Node `i` is node `a` and `n` more, which can be nothing. -/
def beyond (c : Ctx) (i a n : Nat) : Bool := (Nat.beq n 0 && Nat.beq i a) || plus c i a n

theorem beyond_ok {g : Nodes} (gw : g.all wordy = true) {cd e i a n} (he : Bounded e) (h : beyond (bare g) i a n = true) :
    value g cd e i = wadd (value g cd e a) n := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
    rw [Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1]
    exact (Nat.mod_eq_of_lt (value_lt gw he cd a)).symm
  · exact plus_ok (bare_ok g) h

/-- Node `i` is node `a` less node `b`. -/
def gap (c : Ctx) (i a b : Nat) : Bool :=
  match c.node i with
  | some (.op .sub [x,y]) => decide (x = a ∧ y = b ∧ x < i ∧ y < i)
  | some (.num n) => match c.node a,c.node b with
    | some (.num x),some (.num y) => Nat.beq (n+y) x
    | _,_ => false
  | _ => false

theorem gap_ok {g cd e i a b} (h : gap (bare g) i a b = true) (le : value g cd e b ≤ value g cd e a) (lt : value g cd e a < W) :
    value g cd e i = value g cd e a - value g cd e b := by
  have hc := bare_ok g
  unfold gap at h
  split at h
  · rename_i x y nd
    obtain ⟨rfl,rfl,lx,ly⟩ := of_decide_eq_true h
    have d : value g cd e i = wsub (value g cd e x) (value g cd e y) :=
      (Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])).trans (by simp [wsub,Op.eval,W,Nat.add_comm])
    rw [d]
    change (W + value g cd e x - value g cd e y) % W = _
    rw [show W + value g cd e x - value g cd e y = (value g cd e x - value g cd e y) + W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  · rename_i n nd
    split at h <;> try contradiction
    rename_i x y na nb
    rw [show value g cd e i = n from Kernel.den_num _ _ _ _ _ (ctx_node hc nd),show value g cd e a = x from Kernel.den_num _ _ _ _ _ (ctx_node hc na),
      show value g cd e b = y from Kernel.den_num _ _ _ _ _ (ctx_node hc nb)]
    have := Nat.eq_of_beq_eq_true h
    omega
  · contradiction

/-- The words before the bytes, and in a region on another the nodes where each
    is written and where the first byte is. -/
structure Front where
  lead : Lead := {}
  places : List Nat := []
  off : Nat := 0
  deriving Repr, DecidableEq

def Lead.words (l : Lead) : List Nat := l.sel.toList ++ l.xs

/-- The same ground with the region from `c` words of the room on. -/
def Ground.from (gr : Ground) (c : Nat) : Ground := ⟨gr.lit,gr.keep,gr.keep+32*c,gr.old,gr.le,Nat.le_add_right _ _⟩

/-- MSTORE of node `x` at node `p`, which lies in the room. -/
def putFront (g : Nodes) (w : Witness) (code : List Nat) (base p x : Nat) (s : CState) : Option CState :=
  let ts := drop 2 s.tags
  if opcode code s.pc = some (ofStock .mstore,s.pc+1) ∧ operands g w s.tags [p,x] = true ∧ tidy base ts s.mem = true then
    some ⟨s.pc+1,ts,remember flat s.mem⟩ else none

/-- The words before the bytes, the last one first. `c` words of the room are
    free, and `go` is the code from one write to the next. -/
def fronts (g : Nodes) (w : Witness) (code : List Nat) (base : Nat) (go : CState → Option CState) (o : Nat) :
    Nat → List (Nat × Nat) → CState → Option CState
  | _,[],s => some s
  | c+1,(x,p)::l,s => cond (beyond (bare g) p o (32*c)) (((putFront g w code base p x s).bind go).bind (fronts g w code base go o c l)) none
  | 0,_::_,_ => none

/-- `bs` with the words of `l` before it. -/
def faced (v : Nat → Nat) (l : List (Nat × Nat)) (bs : List Nat) : List Nat := l.foldl (fun a p => bytesOf 32 (v p.1) ++ a) bs

private theorem faced_words (v : Nat → Nat) (bs : List Nat) : ∀ xs ps : List Nat, xs.length = ps.length →
    faced v (xs.zip ps).reverse bs = wordsBytes (xs.map v) ++ bs := by
  intro xs ps len
  rw [faced,List.foldl_reverse]
  induction xs generalizing ps with
  | nil => rfl
  | cons x xs ih =>
    cases ps with
    | nil => cases len
    | cons p ps =>
      show bytesOf 32 (v x) ++ List.foldr _ bs (xs.zip ps) = (bytesOf 32 (v x) ++ wordsBytes (xs.map v)) ++ bs
      rw [ih ps (Nat.succ.inj len),List.append_assoc]

theorem fronts_ok {g w code cd} {ex : Extra} {go : CState → Option CState} {o stop t} {R : Own → Run} (v : Valid g w)
    (gw : g.all wordy = true) (lw : w.low.all wordy = true) {gr : Ground}
    (way : ∀ {gr' : Ground} {s t stop z k}, gr'.lit = gr.lit → go s = some t → Going g w gr' stop code cd ex t z k → Going g w gr' stop code cd ex s z k) :
    ∀ l c s (e : Kernel.Env) own m, fronts g w code gr.lit go o c l s = some t → Bounded e → At w.low cd e s m →
      value g cd e o = gr.keep → Held g cd (gr.from c) stop e m.mem →
      (∀ own m', l.length ≤ c → At w.low cd (fill e (faced (value g cd e) l (contents e))) t m' →
        Held g cd (gr.from (c-l.length)) stop (fill e (faced (value g cd e) l (contents e))) m'.mem →
        From cd (ex.full code) (frame m' own ex.ret) (R own)) →
      e.arr = (fun _ => contents e) → From cd (ex.full code) (frame m own ex.ret) (R own)
  | [],c,s,e,own,m,h,he,hm,_,hh,next,one => by
    simp only [fronts,Option.some.injEq] at h
    subst h
    have same : fill e (faced (value g cd e) [] (contents e)) = e := by
      show refill e _ = e
      rw [faced,List.foldl_nil,← one]; rfl
    rw [same] at next
    exact next own m (Nat.zero_le _) hm hh
  | (x,p)::l,0,s,e,own,m,h,he,hm,ho,hh,next,one => by cases h
  | (x,p)::l,c+1,s,e,own,m,h,he,hm,ho,hh,next,one => by
    obtain ⟨here,h⟩ := of_cond h
    obtain ⟨u,h,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u',hput,hgo⟩ := Option.bind_eq_some_iff.mp h
    simp only [putFront,opcode_eq] at hput
    split at hput <;> try contradiction
    rename_i ok
    cases hput
    obtain ⟨dec,args,tid⟩ := ok
    replace dec := ex.fetch dec
    obtain ⟨r,eq,hs⟩ := pop v args he hm.2.1
    obtain ⟨hstop,hmem,under⟩ := hh
    have top := value_lt gw he cd stop
    change value g cd e stop = gr.keep + 32*(c+1) + (contents e).length at hstop
    have hp : value g cd e p = gr.keep + 32*c := by
      rw [beyond_ok gw he here,ho]; exact Nat.mod_eq_of_lt (show gr.keep + 32*c < W by omega)
    have le := gr.le
    obtain ⟨pc,st,mem⟩ := m
    have hpc : pc = s.pc := hm.1
    subst hpc
    simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append] at eq
    subst eq
    have len : (bytesOf 32 (value g cd e x)).length = 32 := bytesOf_length _ _
    refine onward (m' := frame ⟨s.pc+1,r,storeWord mem (value g cd e p) (value g cd e x)⟩ own ex.ret) (step_next dec rfl) ?_
    let bs := bytesOf 32 (value g cd e x) ++ contents e
    let e1 := fill e bs
    have vals : value g cd e1 = value g cd e := funext fun i => fill_value gw cd e _ i
    refine way (gr' := gr.from c) (stop := stop) (z := (e1 = ·)) (k := fun _ => R) rfl hgo ?_ e1 own _ rfl he
      (filled_state lw tid hs hm.2.2 fun k hk => storeWord_out _ _ _ (.inl (by rw [hp]; omega))) ⟨?_,?_,fun k a b => ?_⟩
    · rintro _ own' m' rfl _ hm' hh'
      have go := fronts_ok (R := R) v gw lw way l c u e1 own' m' rest he hm' (by rw [vals]; exact ho) hh'
      rw [vals] at go
      refine go (fun own2 m2 le hm2 hh2 => next own2 m2 (Nat.succ_le_succ le) hm2 ?_) rfl
      rw [List.length_cons,Nat.add_sub_add_right]
      exact hh2
    · rw [vals,hstop]
      show _ = gr.keep + 32*c + bs.length
      rw [List.length_append,len]; omega
    · show bytesAt _ (gr.keep+32*c) bs.length = bs
      rw [List.length_append,len,bytesAt_add,← hp]
      congr 1
      · rw [bytesAt_word,loadWord_store_same,Nat.mod_eq_of_lt (value_lt gw he cd x)]
      · refine Eq.trans ?_ hmem
        rw [hp]
        show bytesAt _ _ _ = bytesAt mem (gr.keep+32*(c+1)) _
        rw [show gr.keep+32*c+32 = gr.keep+32*(c+1) by omega]
        exact bytesAt_congr _ _ _ fun i _ => congrArg (· % 256) (storeWord_out _ _ _ (.inr (by omega)))
    · have b : k < gr.keep := b
      exact (storeWord_out _ _ _ (.inl (by rw [hp]; omega))).trans (under k a b)

/-- Hands a region over: the words of `f` and then its bytes, `size` in all,
    to `o`. `next` checks what follows, where the region can still be open. -/
def Front.hand (g : Nodes) (w : Witness) (code : List Nat) (base : Nat) (go : CState → Option CState) (over : Option (Nat × Nat))
    (f : Front) (stop size : Nat) (near : Nat → Bool) (o : Out) (next : CState → Bool) (s : CState) : Bool :=
  let after := fun r => (shut r).any next
  match over with
  | none => f.places.isEmpty && o.check g w code (atLit (f.lead.lies g w base stop size s)) near s after
  | some (end_,n) =>
    let ws := f.lead.words
    decide (ws.length = f.places.length ∧ ws.length ≤ n) && allBelowB g.length ws &&
      beyond (bare g) f.off end_ (32*(n-ws.length) + (if f.lead.sel.isSome then 28 else 0)) && gap (bare g) size stop f.off &&
      (fronts g w code base go end_ n (ws.zip f.places).reverse s).any fun t =>
        o.check g w code (fun a l => operands g w [a,l] [f.off,size]) near t after

/-- What a check knows of the ground of the region on top. -/
def Stand.Fits (up : Stand) (g : Nodes) (cd : TxCall) (gr : Ground) (e : Kernel.Env) : Prop :=
  match up.over with
  | none => gr.lit = gr.at_
  | some (o,n) => value g cd e o = gr.keep ∧ gr = gr.from n

/-- What stays of a region and of those under it while its end is bound again. -/
def Lies (gr : Ground) (e : Kernel.Env) (mem : Nat → Nat) : Prop :=
  bytesAt mem gr.at_ (contents e).length = contents e ∧ ∀ k, gr.lit ≤ k → k < gr.keep → mem k = gr.old k

/-- The bytes and a selector's word before them, without the 28 zeros. -/
private theorem faced_lead (v : Nat → Nat) (l : Lead) (bs : List Nat) :
    (wordsBytes (l.words.map v) ++ bs).drop (if l.sel.isSome then 28 else 0) = l.bytes v ++ bs := by
  obtain ⟨sel,xs⟩ := l
  cases sel with
  | none => rfl
  | some s =>
    show ((bytesOf 32 (v s) ++ wordsBytes (xs.map v)) ++ bs).drop 28 = (bytesOf 4 (v s) ++ wordsBytes (xs.map v)) ++ bs
    rw [show bytesOf 32 (v s) = _ from bytesOf_split 28 4 (v s),List.append_assoc,List.append_assoc,List.append_assoc]
    exact List.drop_left' (bytesOf_length _ _)

private theorem Out.eval_fill {g : Nodes} (gw : g.all wordy = true) (cd : TxCall) (ex : Extra) (f : Lead) (o : Out) (k : List Nat → Tail)
    (e : Kernel.Env) (bs : List Nat) (one : e.arr = fun _ => contents e) (s : Own) :
    o.eval (value g cd) cd ex (fun e' => f.bytes (value g cd e') ++ contents e) (fun d e' => k d (fill e' (contents e))) (fill e bs) s =
      o.eval (value g cd) cd ex (fun e' => f.bytes (value g cd e') ++ contents e') k e s := by
  have vals : value g cd (fill e bs) = value g cd e := funext fun i => fill_value gw cd e _ i
  have back (e' : Kernel.Env) (h : e'.arr = e.arr) : fill (refill e' fun _ => bs) (contents e) = e' := by
    show refill e' _ = e'
    rw [← one,← h]; rfl
  cases o <;> simp only [Out.eval,vals]
  · rw [back e rfl]
  · exact congrFun (congrArg (k ex.ret) (back (bindWord e _ _) rfl)) s
  · congr 1
    funext d a s
    exact congrFun (congrArg (k d) (back (bindWord e _ a) rfl)) s

theorem hand_ok {g w code cd} {ex : Extra} {go : CState → Option CState} {over f stop size near o next s z} {k : List Nat → Tail}
    (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true) {gr : Ground} {most}
    (way : ∀ {gr' : Ground} {s t stop z k}, gr'.lit = gr.lit → go s = some t → Going g w gr' stop code cd ex t z k → Going g w gr' stop code cd ex s z k)
    (h : Front.hand g w code gr.lit go over f stop size near o next s = true)
    (fit : ∀ e, z e → (∀ i, near i = true → value g cd e i < 2^160) ∧ Stand.Fits ⟨over,most⟩ g cd gr e ∧ e.arr = fun _ => contents e)
    (then_ : ∀ d t, next t = true → (o.still = true → d = ex.ret) → ∀ e own m, Reach o.binds z e → Bounded e → (∀ a, At w.low cd (refill e a) t m) →
      Lies gr e m.mem → From cd (ex.full code) (frame m own d) (k d e own)) :
    Going g w gr stop code cd ex s z (o.eval (value g cd) cd ex (fun e => f.lead.bytes (value g cd e) ++ contents e) k) := by
  intro e own m hz he hm hh
  obtain ⟨small,fits,one⟩ := fit e hz
  have arr {e'} (s : Same o.binds e e') : contents e' = contents e := by obtain ⟨_,rfl,_⟩ := s; rfl
  unfold Front.hand at h
  dsimp only at h
  split at h
  · obtain ⟨_,h⟩ := Bool.and_eq_true_iff.mp h
    refine Out.check_ok v h small he hm (fun off len a n lies ho hn => ?_) fun d t hn st e' own' m' s h' hm' mem => ?_
    · cases off <;> try contradiction
      cases ho
      exact Lead.lies_ok v gw lies he hm fits hh hn
    · obtain ⟨u,hu,hn⟩ := Option.any_eq_true _ _ |>.mp hn
      obtain ⟨ts,hu⟩ := of_cond hu
      cases hu
      refine then_ d _ hn st e' own' m' ⟨e,hz,s⟩ h' (fun a => ⟨hm'.1,flat_stack lw ts hm'.2.1,?_⟩) ?_
      · exact remember_ok (fun t x f h => flat_ok lw f h) hm'.2.2
      · rw [Lies,arr s,mem]; exact hh.2
  · rename_i end_ n
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨len,le⟩,below⟩,hoff⟩,hsize⟩,h⟩ := h
    obtain ⟨t,hf,h⟩ := Option.any_eq_true _ _ |>.mp h
    obtain ⟨ho,same⟩ := fits
    have count : ((f.lead.words.zip f.places).reverse).length = f.lead.words.length := by
      rw [List.length_reverse,List.length_zip,← len,Nat.min_self]
    refine fronts_ok (R := o.eval (value g cd) cd ex (fun e => f.lead.bytes (value g cd e) ++ contents e) k e) v gw lw way _ _ _ e own m hf he hm ho
      (by rw [← same]; exact hh) (fun own1 m1 _ hm1 hh1 => ?_) one
    rw [faced_words _ _ _ _ len] at hm1 hh1
    rw [count] at hh1
    generalize hbs : wordsBytes (f.lead.words.map (value g cd e)) ++ contents e = bs at hm1 hh1
    rw [← Out.eval_fill gw cd ex f.lead o k e bs one]
    have vals (i) : value g cd (fill e bs) i = value g cd e i := fill_value gw cd e _ i
    have he1 : Bounded (fill e bs) := he
    have skip : (if f.lead.sel.isSome then 28 else 0) ≤ bs.length := by
      rw [← hbs]
      obtain ⟨⟨sel,xs⟩,_,_⟩ := f
      cases sel with
      | none => exact Nat.zero_le _
      | some s =>
        show 28 ≤ ((bytesOf 32 _ ++ wordsBytes _) ++ _).length
        rw [List.length_append,List.length_append,bytesOf_length]; omega
    generalize hc : (if f.lead.sel.isSome then 28 else 0) = c at *
    obtain ⟨hstop,hmem,under⟩ := hh1
    have top := value_lt gw he cd stop
    rw [vals] at hstop
    change value g cd e stop = gr.keep + 32*(n-f.lead.words.length) + bs.length at hstop
    have voff : value g cd e f.off = gr.keep + 32*(n-f.lead.words.length) + c := by
      rw [beyond_ok gw he hoff,ho]
      exact (Nat.mod_eq_of_lt (show gr.keep + (32*(n-f.lead.words.length) + c) < W by omega)).trans (Nat.add_assoc ..).symm
    have vsize : value g cd e size = bs.length - c := by
      rw [gap_ok hsize (by omega) top]; omega
    have cut : bytesAt m1.mem (gr.keep + 32*(n-f.lead.words.length) + c) (bs.length - c) = bs.drop c := by
      have all : bytesAt m1.mem (gr.keep + 32*(n-f.lead.words.length)) (c + (bs.length - c)) = bs := by
        rw [show c + (bs.length - c) = bs.length by omega]; exact hmem
      rw [bytesAt_add] at all
      exact ((congrArg (List.drop c) all).symm.trans (List.drop_left' (bytesAt_length _ _ _))).symm
    refine Out.check_ok v h (fun i hi => by rw [vals]; exact small i hi) he1 hm1 (fun off len' a n' lies ha hn => ?_)
      fun d t hn st e' own' m' s h' hm' mem => ?_
    · obtain ⟨_,is,_⟩ := pop v lies he1 (st := [a,n']) ⟨ha,hn,trivial⟩
      simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.cons.injEq,vals] at is
      rw [is.1,is.2.1,voff,vsize,cut,show value g cd (fill e bs) = value g cd e from funext vals,← hbs,← hc]
      exact faced_lead _ _ _
    · obtain ⟨u,hu,hn⟩ := Option.any_eq_true _ _ |>.mp hn
      obtain ⟨ts,hu⟩ := of_cond hu
      cases hu
      have s2 : Same o.binds e (fill e' (contents e)) := by
        have := same_refill s e.arr
        rw [one] at this
        have id : refill (fill e bs) (fun _ => contents e) = e := by
          show refill e _ = e
          rw [← one]; rfl
        rwa [id] at this
      have any (a) : At w.low cd (refill e' a) {t with mem := remember flat t.mem} m' :=
        ⟨hm'.1,flat_stack lw ts hm'.2.1,remember_ok (fun t x f h => flat_ok lw f h) hm'.2.2⟩
      refine then_ d _ hn st (fill e' (contents e)) own' m' ⟨e,hz,s2⟩ h' any ?_
      · rw [Lies,arr s2,mem]
        refine ⟨?_,under⟩
        have split : bytesAt m1.mem (gr.keep + 32*(n-f.lead.words.length)) (32*f.lead.words.length + (contents e).length) = bs := by
          have len : bs.length = 32*f.lead.words.length + (contents e).length := by
            rw [← hbs,List.length_append,wordsBytes_length,List.length_map]
          rw [← len]; exact hmem
        rw [bytesAt_add,← hbs] at split
        have tail := List.append_inj_right' split (bytesAt_length _ _ _)
        rw [same]
        show bytesAt m1.mem (gr.keep + 32*n) _ = _
        rw [show gr.keep + 32*n = gr.keep + 32*(n-f.lead.words.length) + 32*f.lead.words.length by omega]
        exact tail

/-! ### A loop that adds a word each turn -/

/-- `iterate` with the bytes that the turns before left. -/
def grow (turn : Nat → List Nat → List Nat → (List Nat → List Nat → Own → Run) → Own → Run)
    (fin : List Nat → List Nat → Own → Run) (n : Nat) : Nat → List Nat → List Nat → Own → Run
  | 0, xs, bs => fin xs bs
  | r+1, xs, bs => turn (n - min (r+1) n) xs bs (grow turn fin n r)

/-- A turn goes on in one of two ways: to `rest` with its index in place of the
    count, or to the next one. -/
def Head.evalB (h : Head) (v : Kernel.Env → Nat → Nat) (body : Tail → Tail → Tail) (rest : Tail) : Tail := fun e =>
  grow (fun m ys bs k => body (fun e' => rest (fill (h.env e m (h.js.map e'.word)) (contents e')))
      (fun e' => k (h.js.map e'.word) (contents e')) (fill (h.env e m ys) bs))
    (fun ys bs => rest (fill (h.env e (v e h.count) ys) bs)) (v e h.count) (v e h.count) (h.xs.map (v e)) (contents e)

/-- The environments that turns lead to: words of `ids` bound again, and other
    bytes in the buffer. -/
def ReachB (ids : List Nat) (z : Kernel.Env → Prop) (e' : Kernel.Env) : Prop :=
  ∃ e bs, z e ∧ Same ids (fill e bs) e'

theorem same_fill {ids e e'} (h : Same ids e e') (bs : List Nat) : Same ids (fill e bs) (fill e' bs) :=
  same_refill h _

theorem same_contents {ids e bs e'} (h : Same ids (fill e bs) e') : contents e' = bs := by
  obtain ⟨f,rfl,_⟩ := h; rfl

private theorem mem_of {x : Nat} : ∀ {xs : List Nat}, elem x xs = true → x ∈ xs
  | [],h => by cases h
  | y::ys,h => by
    unfold elem at h
    split at h
    · subst x; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of h)

/-- At the head the buffer ends `32 * i` past `start`, a node that no turn
    changes, and after a turn one word later. -/
def paced (g : Nodes) (h : Head) (body : List Nat) (start at_ last : Nat) : Bool :=
  (match (bare g).node at_ with
    | some (.op .add [o,p]) => decide (p = start ∧ o < at_ ∧ p < at_) && (match (bare g).node o with
      | some (.op .shl [f,i]) => decide (i = h.i ∧ f < o ∧ i < o) && isNum (bare g) f 5
      | _ => false)
    | _ => false) && plus (bare g) last at_ 32 && (g.take (start+1)).all (avoids (h.ids ++ body))

private theorem paced_ok {g h body start at_ last} (ok : paced g h body start at_ last = true) (cd : TxCall) (e : Kernel.Env) :
    value g cd e at_ = wadd (wshl 5 (value g cd e h.i)) (value g cd e start) ∧
    value g cd e last = wadd (value g cd e at_) 32 ∧ (g.take (start+1)).all (avoids (h.ids ++ body)) = true := by
  have hc := bare_ok g
  simp only [paced,Bool.and_eq_true] at ok
  obtain ⟨⟨ok,more⟩,free⟩ := ok
  refine ⟨?_,plus_ok hc more,free⟩
  split at ok <;> try contradiction
  rename_i o p nd
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨rfl,lo,lp⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i f i no
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨rfl,lf,li⟩,hf⟩ := ok
  have da : value g cd e at_ = wadd (value g cd e o) (value g cd e p) :=
    Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc nd) (⟨lo,lp,trivial⟩ : allBelow _ [_,_])
  have d : value g cd e o = Tarn.Op.shl.eval [value g cd e f,value g cd e h.i] :=
    Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc no) (⟨lf,li,trivial⟩ : allBelow _ [_,_])
  rw [da,d,isNum_ok hc hf]
  rfl

/-- What says where the region ends at the head of each turn. -/
inductive Pace where
  /-- A turn adds one word, and the region ends at node `last` after it. -/
  | words (last : Nat)
  /-- The end is a word that the loop carries. A turn adds `room` bytes at
      most. -/
  | bytes (room : Nat)
  deriving Repr, DecidableEq

def Pace.room : Pace → Nat
  | .words _ => 32
  | .bytes n => n

/-- The node where the region ends after a turn. -/
def Pace.last (at_ : Nat) : Pace → Nat
  | .words l => l
  | .bytes _ => at_

/-- `x` goes with `y`. -/
def paired (xs ys : List Nat) (x y : Nat) : Bool := (xs.zip ys).any fun p => Nat.beq p.1 x && Nat.beq p.2 y

private theorem paired_mem {xs ys x y} (h : paired xs ys x y = true) : (x,y) ∈ xs.zip ys := by
  obtain ⟨p,m,h⟩ := List.any_eq_true.mp h
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  rwa [← Nat.eq_of_beq_eq_true h1,← Nat.eq_of_beq_eq_true h2]

def Pace.holds (g : Nodes) (h : Head) (body : List Nat) (start at_ : Nat) : Pace → Bool
  | .words last => paced g h body start at_ last
  | .bytes _ => paired h.js h.xs at_ start

/-- Where the region ends at the first head, at two states of one turn and at
    the head after it. -/
private theorem Pace.ok {g h body start at_ cd e} (p : Pace) (ok : p.holds g h body start at_ = true) (gw : g.all wordy = true)
    (vars : ∀ j ∈ h.ids, ∀ e, value g cd e j = e.word j) (nd : h.ids.Nodup) (len : h.js.length = h.xs.length) (he : Bounded e) :
    (∀ bs, value g cd (fill (h.env e 0 (h.xs.map (value g cd e))) bs) at_ = value g cd e start) ∧
    (∀ e1 e2 bs1 bs2, Same (h.ids ++ body) (fill e bs1) e1 → Same (h.ids ++ body) (fill e bs2) e2 → (∀ j ∈ h.js, e2.word j = e1.word j) →
      (e2.word h.i = e1.word h.i → value g cd e2 at_ = value g cd e1 at_) ∧
      (∀ m, m < 2^160 → e1.word h.i = m → e2.word h.i = m+1 → value g cd e2 at_ = value g cd e1 (p.last at_))) := by
  obtain ⟨ni,njs⟩ := List.nodup_cons.mp nd
  have first (m ys) : (h.env e m ys).word h.i = m := ((same_carry _ h.js ys).word ni).trans (bound_at _ _ _)
  have envSame (m ys) : Same h.ids e (h.env e m ys) :=
    (same_bind e h.i m).trans (same_carry _ h.js ys) (by simp [Head.ids]) (fun _ h => List.mem_cons_of_mem _ h)
  cases p with
  | bytes n =>
    have m := paired_mem ok
    have mem : at_ ∈ h.js := (List.of_mem_zip m).1
    have word (e') := vars at_ (List.mem_cons_of_mem _ mem) e'
    refine ⟨fun bs => ?_,fun e1 e2 _ _ _ _ js => ⟨fun _ => ?_,fun _ _ _ _ => ?_⟩⟩
    · rw [word]
      have := carried (bindWord e h.i 0) h.js (h.xs.map (value g cd e)) njs (by simpa using len) (at_,value g cd e start) (by
        rw [List.zip_map_right]; exact List.mem_map.mpr ⟨_,m,rfl⟩)
      exact this.trans (Nat.mod_eq_of_lt (value_lt gw he cd _))
    · rw [word,word]; exact js _ mem
    · show _ = value g cd e1 at_
      rw [word,word]; exact js _ mem
  | words last =>
    have at' {e' bs} (s : Same (h.ids ++ body) (fill e bs) e') : value g cd e' at_ = wadd (wshl 5 (e'.word h.i)) (value g cd e start) := by
      rw [(paced_ok ok cd e').1,vars h.i (List.mem_cons_self ..),steady (paced_ok ok cd e).2.2 (Nat.lt_succ_self _) s,fill_value gw]
    have shl {m} (hm : m ≤ 2^160) : wshl 5 m = 32*m := by
      show (if 5 < 256 then m * 2^5 % W else 0) = _
      have big : 2^166 < W := by decide
      rw [ite_eq_left (by decide),Nat.mod_eq_of_lt (by omega),Nat.mul_comm]
    refine ⟨fun bs => ?_,fun e1 e2 _ _ s1 s2 _ => ⟨fun i => ?_,fun m lt i1 i2 => ?_⟩⟩
    · rw [at' (bs := bs) ((same_fill (envSame 0 _) bs).trans (.refl [] _) (fun j hj => List.mem_append_left _ hj) (by simp))]
      rw [show (fill (h.env e 0 (h.xs.map (value g cd e))) bs).word h.i = 0 from first _ _,shl (by omega)]
      show (0 + _) % W = _
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (value_lt gw he cd _)
    · rw [at' s1,at' s2,i]
    · show _ = value g cd e1 last
      rw [(paced_ok ok cd e1).2.1,at' s1,at' s2,i1,i2,shl (by omega),shl (by omega)]
      show (32*(m+1) + _) % W = ((32*m + _) % W + 32) % W
      rw [Nat.mod_add_mod]
      congr 1; omega

/-- State `b`, right after a loop, says nothing of what a turn binds but for
    the words `js` that it carries. -/
def settles (w : Witness) (js ids : List Nat) (b : CState) : Bool :=
  let n := (w.low.takeWhile (avoids (ids.filter (!elem · js)))).length
  b.tags.all (lasting n) && keeps n b.mem b.mem

private theorem lasting_stack {g : Nodes} {n ids cd e e'} (free : (g.take n).all (avoids ids) = true) (s : Same ids e e') :
    ∀ {ts st}, ts.all (lasting n) = true → Stack g cd e ts st → Stack g cd e' ts st
  | [],[],_,_ => trivial
  | [],_::_,_,h => by cases h
  | _::_,[],_,h => by cases h
  | t::_,_::_,f,h => by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp f
    refine ⟨?_,lasting_stack free s b h.2⟩
    have hx := h.1
    cases t <;> simp only [lasting] at a <;> try contradiction
    · exact hx
    · exact ⟨hx.1.trans (steady free (Nat.blt_eq.mp a) s).symm,hx.2⟩
    · exact hx

private theorem settles_ok {w : Witness} {js ids b cd e e' m} (h : settles w js ids b = true)
    (s : Same (ids.filter (!elem · js)) e e') (hm : At w.low cd e b m) : At w.low cd e' b m := by
  obtain ⟨tags,mem⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨hm.1,lasting_stack (taken _ _) s tags hm.2.1,keeps_again mem (taken _ _) s hm.2.2⟩

/-- `o` is where a turn leaves to: the state `b` right after the last one. A
    turn can leave another reply than it found, of which `R` is known. `t0`
    bytes are held back for the turns of the loops around. -/
theorem loop_open {g w gr start at_ code cd} {ex : Extra} {h : Head} {pace : Pace} {ids s t back a b z} {body : Tail → Tail → Tail} {rest : Tail}
    {R : List Nat → Prop} (v : Valid g w) (ok : headOk g w h ids s t = true) (paces : pace.holds g h ids start at_ = true)
    (plain : t.tags.all flat = true ∧ remember flat t.mem = t.mem ∧ w.low.all wordy = true) (eq : back = turned w h t)
    (few : ∀ e, z e → value g cd e h.count < 2^160) {B t0 : Nat}
    (small : ∀ e, z e → gr.at_ + (contents e).length + t0 < B)
    (test : ∀ d (z : Kernel.Env → Prop) k,
      Going g w gr at_ code cd {ex with ret := d} a (fun e => z e ∧ value g cd e h.test ≠ 0) k →
      Going g w gr at_ code cd {ex with ret := d} b (fun e => z e ∧ value g cd e h.test = 0) k →
      Going g w gr at_ code cd {ex with ret := d} t z k)
    (turn : ∀ d, R d → ∀ m, m < 2^160 → ∀ (z' : Kernel.Env → Prop) o k,
      (∀ e, z' e → ReachB h.ids z e ∧ (e.arr = fun _ => contents e) ∧
        gr.at_ + (contents e).length + (t0 + (2^160-m)*pace.room) < B + 2^160*pace.room) →
      (settles w h.js ids b = true → ∀ d, R d → Going g w gr at_ code cd {ex with ret := d} b (fun e => ReachB ids z' e ∧
        gr.at_ + (contents e).length + (t0 + (2^160-m)*pace.room) < B + 2^160*pace.room + pace.room) o) →
      (∀ d, R d → Going g w gr (pace.last at_) code cd {ex with ret := d} back (fun e => ReachB ids z' e ∧
        gr.at_ + (contents e).length + (t0 + (2^160-m)*pace.room) < B + 2^160*pace.room + pace.room) k) →
      Going g w gr at_ code cd {ex with ret := d} a z' (body o k))
    (after : ∀ d, R d → Going g w gr at_ code cd {ex with ret := d} b
      (fun e => ReachB h.ids z e ∧ gr.at_ + (contents e).length + t0 < B + 2^160*pace.room + pace.room) rest)
    (first : R ex.ret) :
    Going g w gr start code cd ex s z (h.evalB (value g cd) body rest) := by
  subst eq
  simp only [headOk,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨tt,nd,len⟩,known⟩,vars⟩,out⟩,nstart,none',nup,ntest⟩,bup⟩,btest⟩,_⟩,sm⟩,free⟩,enter⟩,again⟩ := ok
  intro e own m hz he hm ⟨hstart,hmem,under⟩
  have low := taken (avoids (h.ids ++ ids)) w.low
  have node {j} (hj : j ∈ h.ids) (e') : value g cd e' j = e'.word j :=
    Kernel.den_wvar _ _ _ _ _ (of_decide_eq_true (List.all_eq_true.mp vars j hj))
  obtain ⟨at0,ats⟩ := pace.ok paces (cd := cd) sm (fun j hj e' => node hj e') nd len he
  obtain ⟨ni,njs⟩ := List.nodup_cons.mp nd
  have envSame (m ys) : Same h.ids e (h.env e m ys) :=
    (same_bind e h.i m).trans (same_carry _ h.js ys) (by simp [Head.ids]) (fun _ h => List.mem_cons_of_mem _ h)
  have envLt {m} (hm : m < W) (ys) : Bounded (h.env e m ys) := carry_lt _ _ (bind_lt he _ hm)
  have index (m ys) : (h.env e m ys).word h.i = m :=
    ((same_carry _ h.js ys).word ni).trans (bound_at _ _ _)
  have small := small e hz
  let N := value g cd e h.count
  have hN : N < 2^160 := few e hz
  have wide : 2^160 < W := by decide
  generalize pace.room = q at *
  have count (m ys bs) : value g cd (fill (h.env e m ys) bs) h.count = N := by
    rw [fill_value sm]
    refine steady free (Nat.lt_succ_self _) ((envSame m ys).trans (.refl [] _) ?_ (by simp))
    exact fun j hj => List.mem_append_left _ hj
  have testAt (m ys bs) : value g cd (fill (h.env e m ys) bs) h.test = if m < N then 1 else 0 := by
    rw [show value g cd (fill (h.env e m ys) bs) h.test = _ from
      Kernel.den_op _ _ _ _ _ ntest (allBelowB_sound _ btest)]
    show Tarn.Op.lt.eval [value g cd _ h.i,value g cd _ h.count] = _
    rw [count,node (by simp [Head.ids])]
    show Tarn.Op.lt.eval [(h.env e m ys).word h.i,N] = _
    rw [index]; rfl
  let O : Nat → Tail := fun m e' => rest (fill (h.env e m (h.js.map e'.word)) (contents e'))
  let T : Nat → List Nat → List Nat → (List Nat → List Nat → Own → Run) → Own → Run := fun m ys bs k => body (O m) (fun e' => k (h.js.map e'.word) (contents e')) (fill (h.env e m ys) bs)
  let F : List Nat → List Nat → Own → Run := fun ys bs => rest (fill (h.env e N ys) bs)
  have wideSame (m ys bs) : Same (h.ids ++ ids) (fill e bs) (fill (h.env e m ys) bs) :=
    (same_fill (envSame m ys) bs).trans (.refl [] _) (fun j hj => List.mem_append_left _ hj) (by simp)
  have held (m) {e1 : Kernel.Env} (h1 : Bounded e1) (bs) : ∀ j ∈ h.js, (fill (h.env e m (h.js.map e1.word)) bs).word j = e1.word j :=
    fun j hj => (carried (bindWord e h.i m) h.js (h.js.map e1.word) njs (by simp) (j,e1.word j) (zip_map hj)).trans (Nat.mod_eq_of_lt (h1 _))
  have main : ∀ r, r ≤ N → ∀ ys bs d, R d → gr.at_ + bs.length + t0 < B + (N - min r N)*q →
      Going g w gr at_ code cd {ex with ret := d} t
      (fun e' => e' = fill (h.env e (N - min r N) ys) bs) (fun _ => grow T F N r ys bs) := by
    intro r
    induction r with
    | zero =>
      intro _ ys bs d hd hbs
      refine test d _ _ ?_ ?_
      · rintro e' s' m' ⟨rfl,ne⟩ he' hm'
        exact absurd (by rw [testAt]; simp) ne
      · rintro e' s' m' ⟨rfl,_⟩ he' hm'
        rw [Nat.zero_min,Nat.sub_zero] at he' hm' hbs ⊢
        refine after d hd _ _ _ ⟨⟨e,bs,hz,same_fill (envSame N ys) bs⟩,?_⟩ he' hm'
        show gr.at_ + bs.length + t0 < _
        have := Nat.mul_le_mul_right q (Nat.le_of_lt hN)
        omega
    | succ r ih =>
      intro le ys bs d hd hbs
      have cur : N - min (r+1) N = N - (r+1) := by rw [Nat.min_eq_left le]
      have nxt : N - min r N = N - (r+1) + 1 := by rw [Nat.min_eq_left (by omega)]; omega
      have lt : N - min (r+1) N < 2^160 := by omega
      generalize hM : N - min (r+1) N = M at *
      have parts : (2^160-M)*q + M*q = 2^160*q := by rw [← Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt lt)]
      have most := Nat.mul_le_mul_right q (Nat.le_of_lt lt)
      refine test d _ _ ?_ ?_
      · rintro e' s' m' ⟨rfl,ne⟩ he' hm'
        refine cast (by rw [grow,hM]) (turn d hd M lt (fun x => x = fill (h.env e M ys) bs) (O M) (fun e' => grow T F N r (h.js.map e'.word) (contents e')) ?_ ?_ ?_ _ s' _ rfl he' hm')
        · rintro _ rfl
          refine ⟨⟨e,bs,hz,same_fill (envSame M ys) bs⟩,rfl,?_⟩
          show gr.at_ + bs.length + _ < _
          omega
        · rintro free' d1 hd1 e1 s1 m1 ⟨⟨_,b1,rfl,same⟩,bnd⟩ h1 hm1 ⟨hs1,hb1⟩
          have cont : contents e1 = b1 := same_contents same
          have same' : Same ids (fill (h.env e M ys) b1) e1 := same
          have iAt : e1.word h.i = M := by rw [same'.word (not_mem out)]; exact index _ _
          have e1Same : Same (h.ids ++ ids) (fill e b1) e1 :=
            (same_fill (envSame _ ys) b1).trans same' (fun j hj => List.mem_append_left _ hj) (fun j hj => List.mem_append_right _ hj)
          -- The words as `rest` has them, for those of the turn itself.
          have there : Same (ids.filter (!elem · h.js)) e1 (fill (h.env e M (h.js.map e1.word)) b1) := by
            obtain ⟨f,eq,_⟩ := e1Same.symm.trans (wideSame M (h.js.map e1.word) b1) (fun _ h => h) (fun _ h => h)
            refine ⟨f,eq,fun j hj => ?_⟩
            rw [show f j = (h.env e M (h.js.map e1.word)).word j from (congrArg (fun x : Kernel.Env => x.word j) eq).symm]
            by_cases i : j = h.i
            · subst i; rw [iAt]; exact index _ _
            by_cases js : j ∈ h.js
            · exact held M h1 b1 j js
            · have no : j ∉ h.ids := fun m => (List.mem_cons.mp m).elim i js
              have no' : j ∉ ids := fun m => hj (List.mem_filter.mpr ⟨m,by
                cases k : elem j h.js
                · rfl
                · exact absurd (mem_of k) js⟩)
              exact ((envSame _ _).word no).trans (((same'.word no').trans ((envSame _ ys).word no)).symm)
          show From _ _ _ (rest (fill (h.env e _ (h.js.map e1.word)) (contents e1)) s1)
          rw [cont] at bnd hs1 hb1 ⊢
          refine after d1 hd1 _ s1 m1 ⟨⟨e,b1,hz,same_fill (envSame _ _) b1⟩,?_⟩ (envLt (by omega) _) (settles_ok free' there hm1) ⟨?_,hb1⟩
          · show gr.at_ + b1.length + t0 < _
            omega
          · rw [((ats _ _ _ _ e1Same (wideSame M _ b1) (held M h1 b1)).1 ((index _ _).trans iAt.symm))]
            exact hs1
        rintro d1 hd1 e1 s1 m1 ⟨⟨_,b1,rfl,same⟩,bnd⟩ h1 hm1 ⟨hs1,hb1⟩
        have cont : contents e1 = b1 := same_contents same
        have same' : Same ids (fill (h.env e M ys) b1) e1 := same
        have iAt : e1.word h.i = M := by rw [same'.word (not_mem out)]; exact index _ _
        have e1Same : Same (h.ids ++ ids) (fill e b1) e1 :=
          (same_fill (envSame _ ys) b1).trans same' (fun j hj => List.mem_append_left _ hj) (fun j hj => List.mem_append_right _ hj)
        have nxt : N - min r N = M + 1 := by omega
        have lt' : N - min r N < W := by omega
        have all : Same (h.ids ++ ids) e1 (fill (h.env e (N - min r N) (h.js.map e1.word)) b1) :=
          e1Same.symm.trans (wideSame _ _ b1) (fun _ h => h) (fun _ h => h)
        rw [cont] at bnd hs1 hb1
        have here := ih (by omega) (h.js.map e1.word) b1 d1 hd1 (by rw [nxt,Nat.succ_mul]; omega) _ s1 m1 rfl (envLt lt' _) ?_ ⟨?_,hb1⟩
        · show From _ _ _ (grow T F N r (h.js.map e1.word) (contents e1) s1)
          rw [cont]; exact here
        · refine ⟨hm1.1,slots_ok v h1 (show Bounded (fill _ b1) from envLt lt' _) low all ?_ again hm1.2.1,keeps_again known low all hm1.2.2⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · show (h.env e (N - min r N) _).word h.i = _
            rw [index,nxt,show value g cd e1 h.up = _ from Kernel.den_op _ _ _ _ _ nup (allBelowB_sound _ bup)]
            show _ = Tarn.Op.add.eval [value g cd e1 h.i,value g cd e1 _]
            rw [node (by simp [Head.ids]),show value g cd e1 _ = 1 from Kernel.den_num _ _ _ _ _ none',iAt]
            exact (add_one (by omega)).symm
          · obtain ⟨eq,mem⟩ := diag hp
            rw [← eq,node (List.mem_cons_of_mem _ mem)]
            exact held _ h1 b1 _ mem
        · rw [(ats _ _ _ _ e1Same (wideSame _ _ b1) (held _ h1 b1)).2 M lt iAt ((index _ _).trans nxt)]
          exact hs1
      · rintro e' s' m' ⟨rfl,eq⟩ he' hm'
        rw [testAt,ite_eq_left (by omega)] at eq
        contradiction
  have start := main N (Nat.le_refl _) (h.xs.map (value g cd e)) (contents e) ex.ret first (by omega)
  rw [Nat.min_self,Nat.sub_self] at start
  have at0' : At w.low cd (h.env e 0 (h.xs.map (value g cd e))) t m := by
    refine ⟨hm.1.trans tt.symm,slots_ok v he (envLt (by decide) _) low
      ((envSame 0 _).trans (.refl [] _) (fun j hj => List.mem_append_left _ hj) (by simp)) ?_ enter hm.2.1,
      keeps_ok known low ((envSame 0 _).trans (.refl [] _) (fun j hj => List.mem_append_left _ hj) (by simp)) hm.2.2⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (index _ _).trans (Kernel.den_num _ _ _ _ _ nstart).symm
    · have mem : (p.1,value g cd e p.2) ∈ h.js.zip (h.xs.map (value g cd e)) := by
        rw [List.zip_map_right]
        exact List.mem_map.mpr ⟨p,hp,rfl⟩
      refine (carried _ h.js _ njs (by simpa using len) _ mem).trans (Nat.mod_eq_of_lt (value_lt sm he cd _))
  refine start _ own m rfl (envLt (by decide) _)
    ⟨at0'.1,flat_stack plain.2.2 plain.1 at0'.2.1,plain.2.1 ▸ remember_ok (fun t x f h => flat_ok plain.2.2 f h) at0'.2.2⟩ ⟨?_,hmem,under⟩
  exact (at0 _).trans hstart

/-- `ends` with the region open. It ends at node `stop` before, and at node
    `goal` where the next turn starts: the same node, which reads no word that
    this binds, or a word that it binds to `stop`. -/
def endsB (g : Nodes) (w : Witness) (stop goal : Nat) (code : List Nat) (s t : CState) (js ys : List Nat) : Bool :=
  ((Nat.beq stop goal && (g.take (stop+1)).all (avoids js)) ||
    (paired js ys goal stop && decide ((bare g).node goal = some (.wvar goal)))) && ends g w code s t js ys

theorem ends_open {g w gr stop goal code cd} {ex : Extra} {s t js ys z k} (v : Valid g w)
    (h : endsB g w stop goal code s t js ys = true) (next : Going g w gr goal code cd ex t (Reach js z) k) :
    Going g w gr stop code cd ex s z fun e => k (assign e js (ys.map (value g cd e))) := by
  intro e own m hz he hm hh
  obtain ⟨fs,h⟩ := Bool.and_eq_true_iff.mp h
  simp only [ends,opcode_eq] at h
  split at h <;> try contradiction
  rename_i d ts tags
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨dec,dest,tt,nd,len⟩,words⟩,known⟩,ok⟩ := h
  replace dec := ex.fetch dec
  replace dest := ex.dest dest
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨x,r,eq,hx,hs⟩ := rel_cons stack
  change x = d at hx
  subst x
  have same := same_assign e js (ys.map (value g cd e))
  have lt : Bounded (assign e js (ys.map (value g cd e))) := assign_lt _ _ he fun x hx => by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact value_lt words he cd y
  have at_ (p) (hp : p ∈ js.zip ys) : (assign e js (ys.map (value g cd e))).word p.1 = value g cd e p.2 := by
    refine assigned e js _ nd (by simpa using len) (p.1,value g cd e p.2) ?_
    rw [List.zip_map_right]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  have ending : Held g cd gr goal (assign e js (ys.map (value g cd e))) m.mem := by
    rcases Bool.or_eq_true_iff.mp fs with fs | fs
    · obtain ⟨is,free⟩ := Bool.and_eq_true_iff.mp fs
      cases Nat.eq_of_beq_eq_true is
      exact held_same free same hh
    · obtain ⟨is,node⟩ := Bool.and_eq_true_iff.mp fs
      have eq : value g cd (assign e js (ys.map (value g cd e))) goal = value g cd e stop :=
        (Kernel.den_wvar _ _ _ _ _ (ctx_node (bare_ok g) (of_decide_eq_true node))).trans (at_ _ (paired_mem is))
      obtain ⟨f,feq,_⟩ := same
      rw [feq] at eq ⊢
      exact ⟨eq.trans hh.1,hh.2⟩
  refine onward ?_ (next _ own ⟨d,r,m.mem⟩ ⟨e,hz,same⟩ lt ⟨tt.symm,?_,keeps_ok known (taken _ _) same hm.2.2⟩ ending)
  · exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,dest])
  · exact slots_ok v he lt (taken _ _) same at_ ok hs

/-- The jump of `hop`. -/
theorem hop_open {g w gr stop code cd ex s t z k} (h : hop code s = some t)
    (next : Going g w gr stop code cd ex t z k) : Going g w gr stop code cd ex s z k := by
  intro e own m hz he hm hh
  simp only [hop,opcode_eq] at h
  split at h <;> try contradiction
  rename_i d ts tags
  obtain ⟨ok,h⟩ := of_cond h
  cases h
  obtain ⟨dec,dest⟩ := Bool.and_eq_true_iff.mp ok
  replace dec := ex.fetch (of_decide_eq_true dec)
  replace dest := ex.dest dest
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨x,r,eq,hx,hs⟩ := rel_cons stack
  change x = d at hx
  subst x
  refine onward ?_ (next e own ⟨d,r,m.mem⟩ hz he ⟨rfl,hs,hm.2.2⟩ hh)
  exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,dest])

/-! ### What a flow does while the buffer is open -/

/-- Each write names the node where the buffer ends after it. `bytes` also
    names where the bytes themselves end, before the zeros, and so does a
    `reply`. -/
inductive Grow where
  /-- The bytes are complete, and node `size` is how many are handed over. -/
  | done (size : Nat)
  | read (q : Read) (id : Nat) (next : Grow)
  | look (q : Look) (id : Nat) (next : Grow)
  | require (cond : Nat) (data : List Nat) (next : Grow)
  | fork (cond : Nat) (yes no : Grow)
  /-- The word of node `x`. -/
  | put (x stop : Nat) (next : Grow)
  /-- `len` bytes of the calldata and zeros up to whole words. -/
  | bytes (off len last stop : Nat) (next : Grow)
  /-- `len` bytes of the calldata alone. -/
  | raw (off len stop : Nat) (next : Grow)
  /-- The last `n` bytes of node `x`, which node `y` has as its first ones. -/
  | part (n x y stop : Nat) (next : Grow)
  /-- The first `len` bytes of the last reply, and where `full` zeros up to
      whole words. It halts where the reply is shorter. -/
  | reply (full : Bool) (len last stop : Nat) (next : Grow)
  /-- The region ends at node `at_` when a turn starts, as `pace` has it. -/
  | loop (h : Head) (at_ : Nat) (pace : Pace) (body rest : Grow)
  | next (js ys : List Nat)
  /-- A turn that adds no word and is the last: what follows the loop is next.
      The index says how many words there are. -/
  | leave (js ys : List Nat)
  /-- Another region on top of this one, from node `start` on, `room` words
      past the end of this one. `steps` fill it and `out` takes it. -/
  | built (start room : Nat) (steps : Grow) (front : Front) (out : Out) (next : Grow)
  /-- Hands `size` bytes over and goes on with the region as it is. -/
  | take (front : Front) (size : Nat) (out : Out) (next : Grow)
  /-- The region is empty again and ends at node `stop`, where it starts. -/
  | clear (stop : Nat) (next : Grow)
  /-- Ends the frame with all bytes of the last reply. -/
  | relay (ok : Bool)
  deriving Repr, DecidableEq

/-- `o` is what follows the loop around, and `k` the end of a turn or, in no
    loop, what takes the bytes. -/
def Grow.run (v : Kernel.Env → Nat → Nat) (cd : TxCall) (ex : Extra) : Grow → Tail → Tail → Tail
  | .done _,_,k => k
  | .read q j p,o,k => fun e s => run v cd ex p o k (bindWord e j (q.get cd s ex (v e))) s
  | .look q j p,o,k => fun e s => q.eval (v e) s fun n => run v cd ex p o k (bindWord e j n) s
  | .require i data p,o,k => fun e s => if v e i = 0 then .reverts data else run v cd ex p o k e s
  | .fork i a b,o,k => fun e s => if v e i = 0 then run v cd ex b o k e s else run v cd ex a o k e s
  | .put x _ p,o,k => fun e => run v cd ex p o k (fill e (contents e ++ bytesOf 32 (v e x)))
  | .bytes off len _ _ p,o,k => fun e =>
    run v cd ex p o k (fill e (contents e ++ (bytesAt cd.data (v e off) (v e len) ++ Tx.padding (v e len))))
  | .raw off len _ p,o,k => fun e => run v cd ex p o k (fill e (contents e ++ bytesAt cd.data (v e off) (v e len)))
  | .part n x _ _ p,o,k => fun e => run v cd ex p o k (fill e (contents e ++ bytesOf n (v e x)))
  | .reply full len _ _ p,o,k => fun e s => if v e len ≤ ex.ret.length then
      run v cd ex p o k (fill e (contents e ++ Replied full (v e len) ex.ret)) s else .halts
  | .loop h _ _ body rest,o,k => h.evalB v (run v cd ex body) (run v cd ex rest o k)
  | .next js ys,_,k => fun e => k (assign e js (ys.map (v e)))
  | .leave js ys,o,_ => fun e => o (assign e js (ys.map (v e)))
  | .built _ _ b f out p,o,k => fun e => run v cd ex b (fun _ _ => .halts)
      (out.eval v cd ex (fun e => f.lead.bytes (v e) ++ contents e) fun d e2 => run v cd {ex with ret := d} p o k (refill e2 e.arr)) (fill e [])
  | .take f _ out p,o,k => out.eval v cd ex (fun e => f.lead.bytes (v e) ++ contents e) fun d => run v cd {ex with ret := d} p o k
  | .clear _ p,o,k => fun e => run v cd ex p o k (fill e [])
  | .relay ok,_,_ => fun _ s => if ok then output (replyBytes ex.ret) s else .reverts (replyBytes ex.ret)

/-- In no loop. -/
def Grow.eval (v : Kernel.Env → Nat → Nat) (cd : TxCall) (ex : Extra) (p : Grow) (k : Tail) : Tail :=
  p.run v cd ex (fun _ _ => .halts) k

/-- The words it may bind. -/
def Grow.binds : Grow → List Nat
  | .read _ j p | .look _ j p => j :: p.binds
  | .require _ _ p | .put _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p | .part _ _ _ _ p | .reply _ _ _ _ p => p.binds
  | .fork _ a b => a.binds ++ b.binds
  | .loop h _ _ _ rest => h.ids ++ rest.binds
  | .next js _ | .leave js _ => js
  | .done _ | .relay _ => []
  | .built _ _ b _ out p => b.binds ++ out.binds ++ p.binds
  | .take _ _ out p => out.binds ++ p.binds
  | .clear _ p => p.binds

/-- It leaves the return buffer as it was. -/
def Grow.still : Grow → Bool
  | .read _ _ p | .look _ _ p | .require _ _ p | .put _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p | .part _ _ _ _ p
  | .reply _ _ _ _ p | .clear _ p => p.still
  | .fork _ a b | .loop _ _ _ a b => a.still && b.still
  | .built _ _ b _ out p => b.still && out.still && p.still
  | .take _ _ out p => out.still && p.still
  | .next _ _ | .leave _ _ | .done _ | .relay _ => true

/-- It reads nothing of the last reply that it finds. -/
def Grow.deaf : Grow → Bool
  | .read .retSize _ _ | .reply _ _ _ _ _ | .relay _ => false
  | .read _ _ p | .look _ _ p | .require _ _ p | .put _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p | .part _ _ _ _ p | .clear _ p => p.deaf
  | .fork _ a b => a.deaf && b.deaf
  | .loop _ _ _ body rest => body.deaf && rest.deaf
  | .built _ _ b _ out p => b.deaf && (!out.still || p.deaf)
  | .take _ _ out p => !out.still || p.deaf
  | .next _ _ | .leave _ _ | .done _ => true

/-- A reply that no one looks at makes no difference to who takes the bytes. -/
theorem Out.eval_ret (v cd) (ex : Extra) (d : List Nat) (bs) (o : Out) (k k' : List Nat → Tail)
    (h : o.still = true → k d = k' ex.ret) (h' : o.still = false → k = k') :
    o.eval v cd {ex with ret := d} bs k = o.eval v cd ex bs k' := by
  cases o <;> simp only [Out.still] at h h' <;> first
    | (rw [h' trivial]; rfl)
    | (funext e s; simp only [Out.eval,h trivial])

private theorem Grow.deaf_run (v cd) (ex : Extra) (d : List Nat) : ∀ (p : Grow) (o k : Tail), p.deaf = true →
    p.run v cd {ex with ret := d} o k = p.run v cd ex o k
  | .read q j p,o,k,h => by
    cases q <;> first
      | cases h
      | (funext e s; simp only [Grow.run,Read.get]; rw [deaf_run v cd ex d p o k h])
  | .look _ _ p,o,k,h | .require _ _ p,o,k,h | .put _ _ p,o,k,h | .bytes _ _ _ _ p,o,k,h | .raw _ _ _ p,o,k,h
  | .part _ _ _ _ p,o,k,h | .clear _ p,o,k,h => by
    funext e s; simp only [Grow.run]; rw [deaf_run v cd ex d p o k h]
  | .take f _ out p,o,k,h => by
    simp only [Grow.run]
    refine Out.eval_ret v cd ex d _ out _ _ (fun st => ?_) fun _ => rfl
    simp only [Grow.deaf,st,Bool.not_true,Bool.false_or] at h
    rw [deaf_run v cd ex d p o k h,deaf_run v cd ex ex.ret p o k h]
  | .built _ _ b f out p,o,k,h => by
    simp only [Grow.deaf,Bool.and_eq_true] at h
    funext e s; simp only [Grow.run]
    rw [deaf_run v cd ex d b _ _ h.1]
    refine congrFun (congrFun (congrArg _ (Out.eval_ret v cd ex d _ out _ _ (fun st => ?_) fun _ => rfl)) _) s
    have h := h.2
    simp only [st,Bool.not_true,Bool.false_or] at h
    rw [deaf_run v cd ex d p o k h,deaf_run v cd ex ex.ret p o k h]
  | .fork _ a b,o,k,h => by
    simp only [Grow.deaf,Bool.and_eq_true] at h
    funext e s; simp only [Grow.run]
    rw [deaf_run v cd ex d a o k h.1,deaf_run v cd ex d b o k h.2]
  | .loop _ _ _ a p,o,k,h => by
    simp only [Grow.deaf,Bool.and_eq_true] at h
    simp only [Grow.run]
    rw [deaf_run v cd ex d p o k h.2,funext fun o => funext fun k => deaf_run v cd ex d a o k h.1]
  | .reply _ _ _ _ _,_,_,h | .relay _,_,_,h => by cases h
  | .next _ _,_,_,_ | .leave _ _,_,_,_ | .done _,_,_,_ => rfl

theorem Grow.deaf_eval (v cd) (ex : Extra) (d : List Nat) (p : Grow) (k : Tail) (h : p.deaf = true) :
    p.eval v cd {ex with ret := d} k = p.eval v cd ex k := p.deaf_run v cd ex d _ k h

/-- What a layout gives while the buffer is open: the code up to the next
    step, the state where paths meet, and a way out that reverts. -/
structure Way where
  go : CState → Option CState
  join : CState → Option CState
  bad : CState → List Nat → Bool

/-- Where the turns of a loop end. -/
structure Turn where
  /-- Where the region ends after a turn, which is below `most`, and the state
      at the head. -/
  last : Nat
  most : Nat
  head : CState
  /-- Where it ends when a turn leaves the loop, the state after the loop, and
      what `settles` says of it. -/
  at_ : Nat
  past : CState
  free : Bool

/-- What `js` bind is not in the end of the region under this one. -/
def Stand.calm (up : Stand) (g : Nodes) (js : List Nat) : Bool :=
  match up.over with
  | none => true
  | some (o,_) => (g.take (o+1)).all (avoids js)

/-- Node `i` is where the region starts. -/
def Stand.starts (up : Stand) (g : Nodes) (base i : Nat) : Bool :=
  match up.over with
  | none => isNum (bare g) i base
  | some (o,n) => beyond (bare g) i o (32*n)

/-- `fs` are nodes below 2^160, as in `checkFrom`. The region on top stands on
    `up`, and ends below `B` and at node `stop`. `turn` is where a turn of the
    loop around ends. `fin` checks what takes the bytes. A region under this
    one is as it was when its steps go on: they are checked for that one. -/
def Grow.check (g : Nodes) (w : Witness) (code : List Nat) (base : Nat) (o : Way) :
    Grow → (List Nat → Nat → Nat → CState → Bool) → Stand → List Nat → Nat → Nat → CState → Option Turn → Bool
  | .done size,fin,_,fs,stop,_,s,turn => turn.isNone && (o.go s).any (fin fs stop size)
  | .read q j p,fin,up,fs,stop,B,s,turn => up.calm g [j] && ((o.go s).bind fun t => loadB g w stop code t q j).any
      (check g w code base o p fin up (kept g [j] fs) stop B · turn)
  | .look q j p,fin,up,fs,stop,B,s,turn => up.calm g [j] && ((o.go s).bind fun t => lookB g w stop code t q j).any
      (check g w code base o p fin up (kept g [j] fs) stop B · turn)
  | .require i data p,fin,up,fs,stop,B,s,turn => (o.go s).any fun t => (DAG.fork g w code t i).any fun (a,b) =>
      o.bad b data && check g w code base o p fin up (learn (bare g) 16 true i fs) stop B a turn
  | .fork i a b,fin,up,fs,stop,B,s,turn => (o.go s).any fun t => (DAG.fork g w code t i).any fun (x,y) =>
      check g w code base o a fin up (learn (bare g) 16 true i fs) stop B x turn &&
      check g w code base o b fin up (learn (bare g) 16 false i fs) stop B y turn
  | .put x stop' p,fin,up,fs,stop,B,s,turn => Nat.ble B (2^241) && ((o.go s).bind (putWord g w code base stop stop' x)).any
      (check g w code base o p fin up fs stop' (B+32) · turn)
  | .bytes off len last stop' p,fin,up,fs,stop,B,s,turn => Nat.ble B (2^241) && elem len fs &&
      ((o.go s).bind (putBytes g w code base stop stop' off len last)).any
        (check g w code base o p fin up fs stop' (B+(2^160+32)) · turn)
  | .raw off len stop' p,fin,up,fs,stop,B,s,turn => Nat.ble B (2^241) && elem len fs &&
      ((o.go s).bind (putRaw g w code base stop stop' off len)).any
        (check g w code base o p fin up fs stop' (B+2^160) · turn)
  | .part n x y stop' p,fin,up,fs,stop,B,s,turn => Nat.ble B (2^241) && ((o.go s).bind (putPart g w code base stop stop' n x y)).any
      (check g w code base o p fin up fs stop' (B+32) · turn)
  | .reply full len last stop' p,fin,up,fs,stop,B,s,turn => Nat.ble B (2^241) && elem len fs &&
      ((o.go s).bind (putReply g w code base stop stop' full len last)).any
        (check g w code base o p fin up fs stop' (B+(2^160+32)) · turn)
  | .loop h at_ pace body rest,fin,up,fs,stop,B,s,turn =>
      let far := B + 2^160*pace.room
      Nat.ble B (2^241) && elem h.count fs && (body.still || (body.deaf && rest.deaf)) && up.calm g h.ids &&
      (o.go s).any fun t => (o.join t).any fun j => headOk g w h body.binds t j && pace.holds g h body.binds stop at_ &&
        j.tags.all flat && decide (remember flat j.mem = j.mem) && (o.go j).any fun u =>
          (DAG.fork g w code u h.test).any fun (a,b) =>
            check g w code base o body (fun _ _ _ _ => false) ⟨up.over,far⟩ [] at_ far a
              (some ⟨pace.last at_,far+pace.room,turned w h j,at_,b,settles w h.js body.binds b⟩) &&
            check g w code base o rest fin up (kept g h.ids fs) at_ (far+pace.room) b turn
  | .next js ys,_,_,_,stop,B,s,turn => turn.any fun q => Nat.ble B q.most && (o.go s).any fun t =>
      endsB g w stop q.last code t q.head js ys
  | .leave js ys,_,_,_,stop,B,s,turn => turn.any fun q => q.free && Nat.ble B q.most && (o.go s).any fun t =>
      endsB g w stop q.at_ code t q.past js ys
  | .built start room b f out p,fin,up,fs,stop,B,s,turn =>
      let ids := b.binds ++ out.binds
      Nat.ble B (2^241) && Nat.ble room (2^32) && (b.still || !out.still || p.deaf) && up.calm g ids && (g.take (stop+1)).all (avoids ids) &&
      beyond (bare g) start stop (32*room) && s.tags.all flat &&
        check g w code base o b (fun fs' stop' size t => f.hand g w code base o.go (some (stop,room)) stop' size (elem · fs') out
            (check g w code base o p fin up (kept g out.binds fs') stop B · turn) t)
          ⟨some (stop,room),B+32*room⟩ fs start (B+32*room) {s with mem := remember flat s.mem} none
  | .take f size out p,fin,up,fs,stop,B,s,turn => up.calm g out.binds && (g.take (stop+1)).all (avoids out.binds) && (o.go s).any
      (f.hand g w code base o.go up.over stop size (elem · fs) out (check g w code base o p fin up (kept g out.binds fs) stop B · turn))
  | .clear stop' p,fin,up,fs,_,_,s,turn => up.starts g base stop' && s.tags.all flat &&
      check g w code base o p fin up fs stop' up.most {s with mem := remember flat s.mem} turn
  | .relay ok,_,_,_,_,_,s,_ => (o.go s).any (relays code · ok)

/-- What the check knows of an environment. `t0` bytes are held back for the
    turns that are left. -/
def Inside (g : Nodes) (cd : TxCall) (gr : Ground) (up : Stand) (fs : List Nat) (B t0 : Nat) (e : Kernel.Env) : Prop :=
  Low g cd e fs ∧ gr.at_ + (contents e).length + t0 < B ∧ gr.at_ + t0 < up.most ∧ up.Fits g cd gr e ∧ e.arr = fun _ => contents e

private theorem reachB_self {z : Kernel.Env → Prop} (ids) (e) (h : z e) (one : e.arr = fun _ => contents e) : ReachB ids z e :=
  ⟨e,contents e,h,by rw [fill,refill,← one]; exact .refl _ _⟩

private theorem reachB_reach {xs ys zs} {z : Kernel.Env → Prop} (hx : ∀ j ∈ xs, j ∈ zs) (hy : ∀ j ∈ ys, j ∈ zs) (e)
    (h : ReachB ys (Reach xs z) e) : ReachB zs z e := by
  obtain ⟨b,bs,⟨a,ha,s⟩,t⟩ := h
  exact ⟨a,bs,ha,(same_fill s bs).trans t hx hy⟩

private theorem reachB_reachB {xs ys zs} {z : Kernel.Env → Prop} (hx : ∀ j ∈ xs, j ∈ zs) (hy : ∀ j ∈ ys, j ∈ zs) (e)
    (h : ReachB ys (ReachB xs z) e) : ReachB zs z e := by
  obtain ⟨b,bs,⟨a,_,ha,s⟩,t⟩ := h
  exact ⟨a,bs,ha,(same_fill s bs).trans t hx hy⟩

private theorem reachB_grown {ids f} {z : Kernel.Env → Prop} (e) (h : ReachB ids (Grown z f) e) : ReachB ids z e := by
  obtain ⟨_,bs,⟨a,ha,rfl⟩,s⟩ := h
  exact ⟨a,bs,ha,s⟩

private theorem reachB_le {xs ys} {z z' : Kernel.Env → Prop} (h : ∀ j ∈ xs, j ∈ ys) (le : ∀ e, z' e → z e) (e)
    (r : ReachB xs z' e) : ReachB ys z e := by
  obtain ⟨a,bs,ha,f,rfl,hf⟩ := r
  exact ⟨a,bs,le a ha,f,rfl,fun j hj => hf j fun m => hj (h j m)⟩

theorem low_fill {g cd e fs a} (gw : g.all wordy = true) (l : Low g cd e fs) : Low g cd (refill e a) fs :=
  fun i m => by rw [fill_value gw]; exact l i m

private theorem fits_fill {g cd gr e a} {up : Stand} (gw : g.all wordy = true) (l : up.Fits g cd gr e) : up.Fits g cd gr (refill e a) := by
  unfold Stand.Fits at *
  split
  · simp_all only
  · rename_i eq
    simp only [eq] at l
    exact ⟨(fill_value gw cd e a _).trans l.1,l.2⟩

private theorem fits_same {g cd gr e e' ids} {up : Stand} (ok : up.calm g ids = true) (s : Same ids e e') (l : up.Fits g cd gr e) :
    up.Fits g cd gr e' := by
  unfold Stand.Fits Stand.calm at *
  split
  · simp_all only
  · rename_i eq
    simp only [eq] at l ok
    exact ⟨(steady ok (Nat.lt_succ_self _) s).trans l.1,l.2⟩

/-- What a `Way` has to be, for each region that is open over it. -/
structure Way.Ok (o : Way) (g : Nodes) (w : Witness) (base : Nat) (code : List Nat) (cd : TxCall) : Prop where
  go : ∀ {ex : Extra} {gr : Ground} {s t stop z k}, gr.lit = base → o.go s = some t →
    Going g w gr stop code cd ex t z k → Going g w gr stop code cd ex s z k
  bad : ∀ {ex : Extra} {s data z}, o.bad s data = true → Resume w.low code cd ex s z fun _ _ => .reverts data

private theorem inside_reach {g cd gr up fs B t0 js} {z : Kernel.Env → Prop} (ok : up.calm g js = true)
    (fit : ∀ e, z e → Inside g cd gr up fs B t0 e) (e) (h : Reach js z e) : Inside g cd gr up (kept g js fs) B t0 e := by
  obtain ⟨a,ha,s⟩ := h
  obtain ⟨low,len,most,fits,one⟩ := fit a ha
  refine ⟨kept_ok low s,?_⟩
  have fits := fits_same ok s fits
  obtain ⟨f,rfl,_⟩ := s
  exact ⟨len,most,fits,one⟩

private theorem inside_grown {g cd gr up fs B t0 n f} {z : Kernel.Env → Prop} (gw : g.all wordy = true)
    (fit : ∀ e, z e → Inside g cd gr up fs B t0 e) (len : ∀ e, z e → (f e).length ≤ (contents e).length + n) (e)
    (h : Grown z f e) : Inside g cd gr up fs (B+n) t0 e := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨low,room,most,fits,_⟩ := fit a ha
  refine ⟨low_fill gw low,?_,most,fits_fill gw fits,rfl⟩
  have := len a ha
  show gr.at_ + (f a).length + t0 < _
  omega

private theorem inside_yes {g w cd gr up fs B t0 n i} {z : Kernel.Env → Prop} (v : Valid g w) (fit : ∀ e, z e → Inside g cd gr up fs B t0 e) (e)
    (h : z e ∧ value g cd e i ≠ 0) : Inside g cd gr up (learn (bare g) n true i fs) B t0 e :=
  ⟨learn_ok v.given n _ i fs (fit e h.1).1 (by simp [h.2]),(fit e h.1).2⟩

private theorem inside_no {g w cd gr up fs B t0 n i} {z : Kernel.Env → Prop} (v : Valid g w) (fit : ∀ e, z e → Inside g cd gr up fs B t0 e) (e)
    (h : z e ∧ value g cd e i = 0) : Inside g cd gr up (learn (bare g) n false i fs) B t0 e :=
  ⟨learn_ok v.given n _ i fs (fit e h.1).1 (by simp [h.2]),(fit e h.1).2⟩

/-- What follows the steps of a region: the check of what takes the bytes, the
    next turn of the loop around, and what a turn that leaves goes to. The
    reply can be another one where the steps are not `quiet`. -/
private structure Ends (g : Nodes) (w : Witness) (code : List Nat) (cd : TxCall) (ret : List Nat) (ex : Extra) (fin : List Nat → Nat → Nat → CState → Bool)
    (gr : Ground) (up : Stand) (t0 : Nat) (turn : Option Turn) (quiet : Bool) (z : Kernel.Env → Prop) (out k : Tail) : Prop where
  last : turn = none → ∀ d, (quiet = true → d = ret) → ∀ fs stop size t z', fin fs stop size t = true →
    (∀ e, z' e → (Low g cd e fs ∧ up.Fits g cd gr e ∧ e.arr = fun _ => contents e) ∧ z e) → Going g w gr stop code cd {ex with ret := d} t z' k
  back : ∀ q, turn = some q → ∀ d, (quiet = true → d = ret) →
    Going g w gr q.last code cd {ex with ret := d} q.head (fun e => z e ∧ gr.at_ + (contents e).length + t0 < q.most) k
  left : ∀ q, turn = some q → q.free = true → ∀ d, (quiet = true → d = ret) →
    Going g w gr q.at_ code cd {ex with ret := d} q.past (fun e => z e ∧ gr.at_ + (contents e).length + t0 < q.most) out

private theorem Ends.mono {g w code cd ret ret' ex fin gr up t0 turn q q' z z' out k} (h : Ends g w code cd ret ex fin gr up t0 turn q z out k)
    (le : ∀ e, z' e → z e) (still : ∀ d, (q' = true → d = ret') → q = true → d = ret) : Ends g w code cd ret' ex fin gr up t0 turn q' z' out k :=
  ⟨fun n d hd _ _ _ _ _ hf l => h.last n d (still d hd) _ _ _ _ _ hf fun e hz => ⟨(l e hz).1,le e (l e hz).2⟩,
    fun q ht d hd => (h.back q ht d (still d hd)).mono fun e hz => ⟨le e hz.1,hz.2⟩,
    fun q ht fr d hd => (h.left q ht fr d (still d hd)).mono fun e hz => ⟨le e hz.1,hz.2⟩⟩

private theorem Ends.on {g w code cd ret ex fin gr up t0 turn q z out k} (h : Ends g w code cd ret ex fin gr up t0 turn q z out k) (d) :
    Ends g w code cd ret {ex with ret := d} fin gr up t0 turn q z out k := ⟨h.last,h.back,h.left⟩

private theorem Grow.run_ok {g w code o cd} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true) {base}
    (way : Way.Ok o g w base code cd) : ∀ (p : Grow) (ex : Extra) fin (gr : Ground) up fs stop B t0 s turn (z : Kernel.Env → Prop) out k, gr.lit = base →
    Grow.check g w code base o p fin up fs stop B s turn = true → (∀ e, z e → Inside g cd gr up fs B t0 e) →
    Ends g w code cd ex.ret ex fin gr up t0 turn p.still (ReachB p.binds z) out k →
    Going g w gr stop code cd ex s z (p.run (value g cd) cd ex out k)
  | .done size,ex,fin,gr,up,fs,stop,B,t0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Bool.and_eq_true,Option.any_eq_true,Option.isNone_iff_eq_none] at h
    obtain ⟨none,t,ht,h⟩ := h
    exact way.go hb ht (ends.last none ex.ret (fun _ => rfl) _ _ _ _ _ h fun e hz =>
      let ⟨low,_,_,fits,one⟩ := fit e hz; ⟨⟨low,fits,one⟩,reachB_self _ e hz one⟩)
  | .read q j p,ex,fin,gr,up,fs,stop,B,t0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Bool.and_eq_true,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨calm,u,⟨t,ht,hu⟩,h⟩ := h
    exact way.go hb ht (load_open v hu (run_ok v gw lw way p ex _ _ _ _ _ _ _ _ _ _ out k hb h (inside_reach calm fit)
      (ends.mono (reachB_reach (by simp [Grow.binds]) fun _ h => List.mem_cons_of_mem _ h) fun _ h => h)))
  | .look q j p,ex,fin,gr,up,fs,stop,B,t0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Bool.and_eq_true,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨calm,u,⟨t,ht,hu⟩,h⟩ := h
    exact way.go hb ht (look_open v hu (run_ok v gw lw way p ex _ _ _ _ _ _ _ _ _ _ out k hb h (inside_reach calm fit)
      (ends.mono (reachB_reach (by simp [Grow.binds]) fun _ h => List.mem_cons_of_mem _ h) fun _ h => h)))
  | .require i data p,ex,fin,gr,up,fs,stop,B,t0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨t,ht,⟨a,b⟩,hf,bad,h⟩ := h
    refine way.go hb ht (fork_open v hf ?_ ?_)
    · have run := run_ok v gw lw way p ex _ _ _ _ _ _ _ _ _ _ out k hb h (inside_yes v fit)
        (ends.mono (reachB_le (fun _ h => h) fun e h => h.1) fun _ h => h)
      intro e own m hz he hm hh
      simp only [Grow.run]
      rw [ite_eq_right hz.2]
      exact run e own m hz he hm hh
    · intro e own m hz he hm hh
      simp only [Grow.run]
      rw [ite_eq_left hz.2]
      exact way.bad (z := fun e => z e ∧ value g cd e i = 0) bad e own m hz he hm
  | .fork i a b,ex,fin,gr,up,fs,stop,B,t0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨t,ht,⟨x,y⟩,hf,ha,hb'⟩ := h

    refine way.go hb ht (fork_open v hf ?_ ?_)
    · have run := run_ok v gw lw way a ex _ _ _ _ _ _ _ _ _ _ out k hb ha (inside_yes v fit)
        (ends.mono (reachB_le (fun _ h => List.mem_append_left _ h) fun e h => h.1) fun _ h t => h (Bool.and_eq_true_iff.mp t).1)
      intro e own m hz he hm hh
      simp only [Grow.run]
      rw [ite_eq_right hz.2]
      exact run e own m hz he hm hh
    · have run := run_ok v gw lw way b ex _ _ _ _ _ _ _ _ _ _ out k hb hb' (inside_no v fit)
        (ends.mono (reachB_le (fun _ h => List.mem_append_right _ h) fun e h => h.1) fun _ h t => h (Bool.and_eq_true_iff.mp t).2)
      intro e own m hz he hm hh
      simp only [Grow.run]
      rw [ite_eq_left hz.2]
      exact run e own m hz he hm hh
  | .put x stop' p,ex,fin,gr,up,fs,stop,B,t0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨room,u,⟨t,ht,hu⟩,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    refine way.go hb ht (putWord_ok v gw lw (hb ▸ hu) (fun e hz => ?_) (run_ok v gw lw way p ex _ _ _ _ _ _ _ _ _ _ out k hb h
      (inside_grown (n := 32) gw fit fun e _ => by rw [List.length_append,bytesOf_length]; exact Nat.le_refl _)
      (ends.mono reachB_grown fun _ h => h)))
    have := (fit e hz).2.1
    have big : 2^241 + 32 < W := by decide
    omega
  | .bytes off len last' stop' p,ex,fin,gr,up,fs,stop,B,t0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨⟨room,near⟩,u,⟨t,ht,hu⟩,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    have near := fun e hz => (fit e hz).1 _ (mem_of near)
    refine way.go hb ht (putBytes_ok v gw lw (hb ▸ hu) near (fun e hz => by have := (fit e hz).2.1; omega)
      (run_ok v gw lw way p ex _ _ _ _ _ _ _ _ _ _ out k hb h (inside_grown (n := 2^160+32) gw fit fun e hz => ?_)
      (ends.mono reachB_grown fun _ h => h)))
    have near := near e hz
    have pad : (Tx.padding (value g cd e len)).length = (32 - value g cd e len % 32) % 32 := List.length_replicate ..
    rw [List.length_append,List.length_append,bytesAt_length,pad]
    omega
  | .raw off len stop' p,ex,fin,gr,up,fs,stop,B,t0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨⟨room,near⟩,u,⟨t,ht,hu⟩,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    have near := fun e hz => (fit e hz).1 _ (mem_of near)
    refine way.go hb ht (putRaw_ok v gw lw (hb ▸ hu) (fun e hz => ?_)
      (run_ok v gw lw way p ex _ _ _ _ _ _ _ _ _ _ out k hb h (inside_grown (n := 2^160) gw fit fun e hz => ?_)
      (ends.mono reachB_grown fun _ h => h)))
    · have := (fit e hz).2.1
      have := near e hz
      have big : 2^241 + 2^160 < W := by decide
      omega
    · have := near e hz
      rw [List.length_append,bytesAt_length]
      omega
  | .part n x y stop' p,ex,fin,gr,up,fs,stop,B,t0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨room,u,⟨t,ht,hu⟩,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    have few : n ≤ 32 := by
      unfold putPart at hu
      dsimp only at hu
      split at hu <;> try contradiction
      rename_i ok
      exact Nat.le_of_lt ok.1.2
    refine way.go hb ht (putPart_ok v gw lw (hb ▸ hu) (fun e hz => ?_) (run_ok v gw lw way p ex _ _ _ _ _ _ _ _ _ _ out k hb h
      (inside_grown (n := 32) gw fit fun e _ => by rw [List.length_append,bytesOf_length]; exact Nat.add_le_add_left few _)
      (ends.mono reachB_grown fun _ h => h)))
    have := (fit e hz).2.1
    have big : 2^241 + 32 < W := by decide
    omega
  | .reply full len last' stop' p,ex,fin,gr,up,fs,stop,B,t0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨⟨room,near⟩,u,⟨t,ht,hu⟩,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    have near := fun e hz => (fit e hz).1 _ (mem_of near)
    refine way.go hb ht (putReply_ok v gw lw (hb ▸ hu) near (fun e hz => by have := (fit e hz).2.1; omega)
      (run_ok v gw lw way p ex _ _ _ _ _ _ _ _ _ _ out k hb h (inside_grown (n := 2^160+32) gw (fun e h => fit e h.1) fun e hz => ?_)
      (ends.mono (fun e r => reachB_le (fun _ h => h) (fun _ h => h.1) e (reachB_grown e r)) fun _ h => h)))
    have near := near e hz.1
    have one : (replied (value g cd e len) ex.ret).length ≤ value g cd e len := by
      rw [replied,List.length_map,List.length_take]; exact Nat.min_le_left _ _
    have pad : (cond full (Tx.padding (value g cd e len)) []).length ≤ 32 := by
      cases full
      · exact Nat.zero_le _
      · exact Nat.le_trans (Nat.le_of_eq (List.length_replicate ..)) (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
    rw [List.length_append,Replied,List.length_append]
    omega
  | .loop h at_ pace body rest,ex,fin,gr,up,fs,stop,B,t0,s,turn,z,out,k,hb,c,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at c
    obtain ⟨⟨⟨⟨room,few⟩,quiet⟩,calm⟩,t,ht,j,_,⟨⟨⟨ok,paces⟩,ts⟩,mem⟩,u,hu,⟨a,b⟩,hf,hbody,hrest⟩ := c
    have heads {e} (r : ReachB h.ids z e) : up.Fits g cd gr e ∧ (e.arr = fun _ => contents e) ∧ Low g cd e (kept g h.ids fs) ∧ gr.at_ + t0 < up.most := by
      obtain ⟨a,bs,ha,s⟩ := r
      obtain ⟨low,_,most,fits,_⟩ := fit a ha
      refine ⟨fits_same calm s (fits_fill gw fits),?_,kept_ok (low_fill gw low) s,most⟩
      obtain ⟨f,rfl,_⟩ := s
      rfl
    refine way.go hb ht (loop_open (R := fun d => body.still = true → d = ex.ret) (t0 := t0) v ok paces ⟨ts,mem,lw⟩ rfl (fun e hz => (fit e hz).1 _ (mem_of few))
      (fun e hz => (fit e hz).2.1) (fun d z k ha hb' => way.go hb hu (fork_open v hf ha hb')) (fun d hd m lt z' o' k' bnd off on => ?_)
      (fun d hd => ?_) fun _ => rfl)
    · have same : body.run (value g cd) cd ex o' k' = body.run (value g cd) cd {ex with ret := d} o' k' := by
        rcases Bool.or_eq_true_iff.mp quiet with q | q
        · rw [hd q]
        · exact (body.deaf_run _ _ _ _ _ _ (Bool.and_eq_true_iff.mp q).1).symm
      rw [same]
      refine run_ok v gw lw way body {ex with ret := d} _ gr _ _ _ _ (t0 + (2^160-m)*pace.room) _ _ _ o' k' hb hbody
        (fun e hz => ?_) ⟨nofun,?_,?_⟩
      · obtain ⟨r,one,len⟩ := bnd e hz
        obtain ⟨fits,_,_,_⟩ := heads r
        exact ⟨.nil,len,(by show gr.at_ + _ < B + 2^160*pace.room; omega),fits,one⟩
      · rintro _ ⟨⟩ d' hd'
        exact on d' fun q => (hd' q).trans (hd q)
      · rintro _ ⟨⟩ free d' hd'
        exact off free d' fun q => (hd' q).trans (hd q)
    · have same : rest.run (value g cd) cd ex out k = rest.run (value g cd) cd {ex with ret := d} out k := by
        rcases Bool.or_eq_true_iff.mp quiet with q | q
        · rw [hd q]
        · exact (rest.deaf_run _ _ _ _ _ _ (Bool.and_eq_true_iff.mp q).2).symm
      rw [same]
      have up' := fun e (r : ReachB rest.binds (fun e => ReachB h.ids z e ∧ gr.at_ + (contents e).length + t0 < B + 2^160*pace.room + pace.room) e) =>
        reachB_reachB (xs := h.ids) (ys := rest.binds) (zs := h.ids ++ rest.binds) (z := z)
          (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) e (reachB_le (fun _ h => h) (fun _ h => h.1) e r)
      refine run_ok v gw lw way rest {ex with ret := d} _ gr _ _ _ _ t0 _ _ _ out k hb hrest (fun e hz => ?_)
        ((ends.on d).mono up' fun d' hd' q => (hd' (Bool.and_eq_true_iff.mp q).2).trans (hd (Bool.and_eq_true_iff.mp q).1))
      obtain ⟨fits,one,low,most⟩ := heads hz.1
      exact ⟨low,hz.2,most,fits,one⟩
  | .next js ys,ex,fin,gr,up,fs,stop,B,t0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨q,rfl,room,t,ht,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    refine way.go hb ht (ends_open v h ((ends.back _ rfl ex.ret fun _ => rfl).mono fun e r => ?_))
    obtain ⟨a,ha,s⟩ := r
    obtain ⟨_,len,_,_,one⟩ := fit a ha
    refine ⟨reachB_reach (xs := js) (ys := []) (fun _ h => h) (by simp) e
      (reachB_self _ e ⟨a,ha,s⟩ (by obtain ⟨f,rfl,_⟩ := s; exact one)),?_⟩
    obtain ⟨f,rfl,_⟩ := s
    exact Nat.lt_of_lt_of_le len room
  | .leave js ys,ex,fin,gr,up,fs,stop,B,t0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨q,rfl,⟨free,room⟩,t,ht,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    refine way.go hb ht (ends_open v h ((ends.left _ rfl free ex.ret fun _ => rfl).mono fun e r => ?_))
    obtain ⟨a,ha,s⟩ := r
    obtain ⟨_,len,_,_,one⟩ := fit a ha
    refine ⟨reachB_reach (xs := js) (ys := []) (fun _ h => h) (by simp) e
      (reachB_self _ e ⟨a,ha,s⟩ (by obtain ⟨f,rfl,_⟩ := s; exact one)),?_⟩
    obtain ⟨f,rfl,_⟩ := s
    exact Nat.lt_of_lt_of_le len room
  | .relay ok,ex,fin,gr,up,fs,stop,B,t0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Option.any_eq_true] at h
    obtain ⟨t,ht,h⟩ := h
    exact way.go hb ht (relays_ok h).going
  | .clear stop' p,ex,fin,gr,up,fs,stop,B,t0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Bool.and_eq_true] at h
    obtain ⟨⟨starts,ts⟩,h⟩ := h
    intro e own m hz he hm hh
    obtain ⟨low,_,most,fits,_⟩ := fit e hz
    refine run_ok v gw lw way p ex _ gr _ _ stop' _ t0 _ _ (Grown z fun _ => []) out k hb h ?_ (ends.mono reachB_grown fun _ h => h) (fill e []) own m
      ⟨e,hz,rfl⟩ he ⟨hm.1,flat_stack lw ts hm.2.1,remember_ok (fun t x f h => flat_ok lw f h) hm.2.2⟩ ⟨?_,rfl,hh.2.2⟩
    · rintro _ ⟨a,ha,rfl⟩
      obtain ⟨low,_,most,fits,_⟩ := fit a ha
      exact ⟨low_fill gw low,most,most,fits_fill gw fits,rfl⟩
    · rw [fill_value gw]
      show _ = gr.at_ + 0
      unfold Stand.starts at starts
      unfold Stand.Fits at fits
      split at starts <;> rename_i eq <;> simp only [eq] at fits
      · rw [isNum_ok v.given starts,← fits,hb]; rfl
      · rw [beyond_ok gw he starts,fits.1]
        have top := value_lt gw he cd stop
        rw [hh.1,fits.2] at top
        rw [fits.2]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) top)
  | .take f size o' p,ex,fin,gr,up,fs,stop,B,t0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Bool.and_eq_true,Option.any_eq_true] at h
    obtain ⟨⟨calm,free⟩,t,ht,h⟩ := h
    refine way.go hb ht fun e own m hz he hm hh => ?_
    subst hb
    simp only [Grow.run]
    refine hand_ok (most := up.most) (z := (e = ·)) v gw lw (fun is => way.go is) h ?_ (fun d r hr st e' own' m' reach he' hm' lies => ?_) e own m rfl he hm hh
    · rintro _ rfl
      obtain ⟨low,_,_,fits,one⟩ := fit e hz
      exact ⟨fun i m => low i (mem_of m),fits,one⟩
    · obtain ⟨_,rfl,s⟩ := reach
      refine run_ok v gw lw way p {ex with ret := d} _ gr _ _ stop _ t0 _ _ _ out k rfl hr (inside_reach calm fit)
        ((ends.on d).mono (reachB_reach (fun _ h => List.mem_append_left _ h) fun _ h => List.mem_append_right _ h) fun d' hd' q =>
          (hd' (Bool.and_eq_true_iff.mp q).2).trans (st (Bool.and_eq_true_iff.mp q).1)) e' own' m' ⟨e,hz,s⟩ he' (hm' e'.arr) ⟨?_,lies⟩
      rw [steady free (Nat.lt_succ_self _) s,hh.1]
      obtain ⟨f,rfl,_⟩ := s
      rfl
  | .built start n b f o' p,ex,fin,gr,up,fs,stop,B,t0,s,turn,z,out,k,hb,h,fit,ends => by
    simp only [Grow.check,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨room,few⟩,quiet⟩,calm⟩,free⟩,hstart⟩,ts⟩,h⟩ := h
    have few := Nat.le_of_ble_eq_true few
    have room := Nat.le_of_ble_eq_true room
    intro e own m hz he hm hh
    subst hb
    obtain ⟨low,len,most,fits,one⟩ := fit e hz
    have big : 2^241 + 2^37 < W := by decide
    -- The region on top has the bytes of this one under it.
    let top : Ground := ⟨gr.lit,value g cd e stop,value g cd e stop + 32*n,m.mem,
      by rw [hh.1]; exact Nat.le_trans gr.low (Nat.le_add_right _ _),Nat.le_add_right _ _⟩
    have inner : Inside g cd top ⟨some (stop,n),B+32*n⟩ fs (B+32*n) 0 (fill e []) := by
      have : value g cd e stop + 32*n < B + 32*n := by rw [hh.1]; omega
      exact ⟨low_fill gw low,this,this,⟨fill_value gw cd e _ _,rfl⟩,rfl⟩
    simp only [Grow.run]
    refine run_ok v gw lw way b ex _ top ⟨some (stop,n),B+32*n⟩ fs start (B+32*n) 0 _ none (· = fill e []) _ _ rfl h (by rintro _ rfl; exact inner)
      ⟨fun _ d hd fs' stop' size t' z' hf le => ?_,nofun,nofun⟩ (fill e []) own m rfl he
      ⟨hm.1,flat_stack lw ts hm.2.1,remember_ok (fun t x f h => flat_ok lw f h) hm.2.2⟩ ⟨?_,rfl,fun _ _ _ => rfl⟩
    · rw [← Out.eval_ret _ cd ex d _ o' (fun d e2 => p.run (value g cd) cd {ex with ret := d} out k (refill e2 e.arr)) _ (fun st => ?_) fun _ => rfl]
      · refine hand_ok (most := B+32*n) (gr := top) v gw lw (fun is => way.go is) hf (fun e1 h1 => ?_) fun d' r hr st e2 own' m' reach he' hm' lies => ?_
        · obtain ⟨⟨low,fits,one⟩,_⟩ := le e1 h1
          exact ⟨fun i m => low i (mem_of m),fits,one⟩
        · obtain ⟨e1,h1,s'⟩ := reach
          obtain ⟨⟨low1,_,_⟩,⟨_,bs,rfl,s1⟩⟩ := le e1 h1
          have whole : Same (b.binds ++ o'.binds) e (refill e2 e.arr) :=
            (same_refill s1 e.arr).trans (same_refill s' e.arr) (fun _ h => List.mem_append_left _ h) fun _ h => List.mem_append_right _ h
          have arr : contents (refill e2 e.arr) = contents e := rfl
          refine run_ok v gw lw way p {ex with ret := d'} _ gr _ _ stop _ t0 _ _
            (fun e3 => Reach (b.binds ++ o'.binds) z e3 ∧ Inside g cd gr up (kept g o'.binds fs') B t0 e3) out k rfl hr (fun _ h => h.2)
            ((ends.on d').mono (fun e3 r => reachB_reach (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) e3
              (reachB_le (fun _ h => h) (fun _ h => h.1) e3 r)) fun d2 hd2 q => ?_)
            (refill e2 e.arr) own' m' ⟨⟨e,hz,whole⟩,low_fill gw (kept_ok low1 s'),len,most,fits_same calm whole fits,one⟩ he' (hm' e.arr) ⟨?_,?_,?_⟩
          · obtain ⟨q,q3⟩ := Bool.and_eq_true_iff.mp q
            obtain ⟨q1,q2⟩ := Bool.and_eq_true_iff.mp q
            exact ((hd2 q3).trans (st q2)).trans (hd q1)
          · rw [steady free (Nat.lt_succ_self _) whole,arr]; exact hh.1
          · rw [arr]
            refine (bytesAt_congr _ _ _ fun i hi => ?_).trans hh.2.1
            exact congrArg (· % 256) (lies.2 _ (Nat.le_trans gr.low (Nat.le_add_right _ _)) (show _ < value g cd e stop by rw [hh.1]; omega))
          · intro k a b
            have := gr.room
            exact (lies.2 k a (show _ < value g cd e stop by rw [hh.1]; omega)).trans (hh.2.2 k a b)
      · funext e2
        simp only [st,Bool.not_true,Bool.or_false,Bool.or_eq_true] at quiet
        rcases quiet with q | q
        · rw [hd q]
        · rw [p.deaf_run _ _ _ _ _ _ q,p.deaf_run _ _ _ _ _ _ q]
    · have end_ := hh.1
      rw [fill_value gw,beyond_ok gw he hstart]
      exact Nat.mod_eq_of_lt (by omega)

theorem Grow.check_ok {g w code base o fin cd} {ex : Extra} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (way : Way.Ok o g w base code cd) (p : Grow) (fs stop B s) (z : Kernel.Env → Prop) (k)
    (h : Grow.check g w code base o p fin ⟨none,B⟩ fs stop B s none = true)
    (fit : ∀ e, z e → Low g cd e fs ∧ base + (contents e).length < B ∧ e.arr = fun _ => contents e)
    (last : ∀ d, (p.still = true → d = ex.ret) → ∀ fs stop size t z', fin fs stop size t = true →
      (∀ e, z' e → (Low g cd e fs ∧ e.arr = fun _ => contents e) ∧ ReachB p.binds z e) →
      Going g w (.first base) stop code cd {ex with ret := d} t z' k) :
    Going g w (.first base) stop code cd ex s z (p.eval (value g cd) cd ex k) :=
  p.run_ok v gw lw way ex fin (.first base) ⟨none,B⟩ fs stop B 0 s none z _ k rfl h
    (fun e hz => ⟨(fit e hz).1,(fit e hz).2.1,Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (fit e hz).2.1,rfl,(fit e hz).2.2⟩)
    ⟨fun _ d hd _ _ _ _ _ hf le => last d hd _ _ _ _ _ hf fun e hz => ⟨⟨(le e hz).1.1,(le e hz).1.2.2⟩,(le e hz).2⟩,nofun,nofun⟩

end Tarn.Tx.DAG

/-- info: 'Tarn.Tx.DAG.Grow.check_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.Grow.check_ok

/-- info: 'Tarn.Tx.DAG.Out.check_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.Out.check_ok
