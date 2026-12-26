/- One open buffer of memory, whose length a proof knows only as a node.

   The bytes lie from the literal `base` on. What they are is ghost array 0 of
   the environment, which no node of a Tx graph reads. Where they end is a node
   of the graph, `stop`. Every write that the checker remembers lies below
   `base`, so a span that keeps to that cannot touch them. A rule here writes
   at `stop` and nowhere else past `base`, or hands the bytes over: to RETURN,
   a LOG, KECCAK256 or a call.

   `Grow` is what a flow does while the buffer is open and `Out` who takes the
   bytes. There is one buffer at a time, and a loop fills it by one word in
   each turn. A turn can also leave the loop before it adds one. A loop in a
   loop is refused. -/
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

/-- The buffer lies in memory from `base` on, and node `stop` is where it ends. -/
def Held (g : Nodes) (cd : TxCall) (base stop : Nat) (e : Kernel.Env) (mem : Nat → Nat) : Prop :=
  value g cd e stop = base + (contents e).length ∧ bytesAt mem base (contents e).length = contents e

/-- `Resume` with the buffer open. -/
def Going (g : Nodes) (w : Witness) (base stop : Nat) (code : List Nat) (cd : TxCall) (ex : Extra) (s : CState)
    (z : Kernel.Env → Prop) (k : Tail) :=
  ∀ (e : Kernel.Env) own m, z e → Bounded e → At w.low cd e s m → Held g cd base stop e m.mem →
    From cd (ex.full code) (frame m own ex.ret) (k e own)

/-- The environments of `z` with other bytes in the buffer. -/
def Grown (z : Kernel.Env → Prop) (f : Kernel.Env → List Nat) (e' : Kernel.Env) : Prop := ∃ e, z e ∧ e' = fill e (f e)

theorem Going.mono {g w base stop code cd ex s k} {z z' : Kernel.Env → Prop} (h : ∀ e, z' e → z e)
    (r : Going g w base stop code cd ex s z k) : Going g w base stop code cd ex s z' k :=
  fun e own m hz => r e own m (h e hz)

/-- A rule that ends the frame needs nothing of the buffer. -/
theorem Resume.going {g w base stop code cd ex s z k} (r : Resume w.low code cd ex s z k) :
    Going g w base stop code cd ex s z k := fun e own m hz he hm _ => r e own m hz he hm

theorem held_kept {g cd base stop e mem mem'} (same : ∀ k, base ≤ k → mem' k = mem k) (h : Held g cd base stop e mem) :
    Held g cd base stop e mem' :=
  ⟨h.1,(bytesAt_congr _ _ _ fun i _ => by rw [same _ (Nat.le_add_right _ _)]).trans h.2⟩

/-- Open an empty buffer. The words that memory holds are remembered where all
    of them lie below it. -/
def begin (g : Nodes) (base stop : Nat) (s : CState) : Option CState :=
  let mem := remember flat s.mem
  cond (isNum (bare g) stop base && s.tags.all flat) (some {s with mem := cond (beneath base mem) mem []}) none

theorem begin_ok {g w base stop code cd ex s t z k} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (h : begin g base stop s = some t) (next : Going g w base stop code cd ex t (Grown z fun _ => []) k) :
    Resume w.low code cd ex s z fun e own => k (fill e []) own := by
  intro e own m hz he hm
  obtain ⟨ok,h⟩ := of_cond h
  cases h
  obtain ⟨num,ts⟩ := Bool.and_eq_true_iff.mp ok
  refine next _ own m ⟨e,hz,rfl⟩ he ⟨hm.1,flat_stack lw ts hm.2.1,?_⟩ ⟨?_,rfl⟩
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

theorem hold_ok {g w base stop code cd ex s b t z k} (v : Valid g w) (h : hold w code base s b = some t)
    (next : Going g w base stop code cd ex t z k) : Going g w base stop code cd ex s z k := by
  intro e own m hz he hm hh
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  cases ok : beneath base u.mem <;> rw [ok] at h <;> cases h
  refine advance_kept (x := w.graph) (g := w.low) (R := [(0,base)]) v.low.graph hu _ hm ok fun m' hm' kept => ?_
  refine next e own m' hz he hm' (held_kept (fun k hk => kept k ?_) hh)
  rintro ⟨p,hp,lo,hi⟩
  cases List.mem_singleton.mp hp
  simp only at hi
  omega

theorem jumps_open {g w base stop code cd ex s ok a b k} {z : Kernel.Env → Prop} {n : Kernel.Env → Nat}
    (h : jumps code s ok = some (a,b))
    (top : ∀ ts st e, ok ts = true → Bounded e → Stack w.low cd e ts st → ∃ r, st = n e :: r ∧ Stack w.low cd e (drop 1 ts) r)
    (ha : Going g w base stop code cd ex a (fun e => z e ∧ n e ≠ 0) k)
    (hb : Going g w base stop code cd ex b (fun e => z e ∧ n e = 0) k) :
    Going g w base stop code cd ex s z k := by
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
theorem fork_open {g w base stop code cd ex s i a b k} {z : Kernel.Env → Prop} (v : Valid g w)
    (h : fork g w code s i = some (a,b))
    (ha : Going g w base stop code cd ex a (fun e => z e ∧ value g cd e i ≠ 0) k)
    (hb : Going g w base stop code cd ex b (fun e => z e ∧ value g cd e i = 0) k) :
    Going g w base stop code cd ex s z k := by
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
theorem held_same {g : Nodes} {cd base stop ids e e' mem} (fr : (g.take (stop+1)).all (avoids ids) = true)
    (s : Same ids e e') (hh : Held g cd base stop e mem) : Held g cd base stop e' mem := by
  have eq := steady (cd := cd) fr (Nat.lt_succ_self _) s
  obtain ⟨f,rfl,_⟩ := s
  exact ⟨eq.trans hh.1,hh.2⟩

def loadB (g : Nodes) (w : Witness) (stop : Nat) (code : List Nat) (s : CState) (q : Read) (j : Nat) : Option CState :=
  cond ((g.take (stop+1)).all (avoids [j])) (load g w code s q j) none

theorem load_open {z g w base stop code cd ex s q j t k} (v : Valid g w) (h : loadB g w stop code s q j = some t)
    (next : Going g w base stop code cd ex t (Reach [j] z) k) :
    Going g w base stop code cd ex s z fun e own => k (bindWord e j (q.get cd own ex (value g cd e))) own := by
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

theorem look_open {z g w base stop code cd ex s q j t k} (v : Valid g w) (h : lookB g w stop code s q j = some t)
    (next : Going g w base stop code cd ex t (Reach [j] z) k) :
    Going g w base stop code cd ex s z fun e own => q.eval (value g cd e) own fun n => k (bindWord e j n) own := by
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

theorem putWord_ok {g w base stop stop' x code cd ex s t z k} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (h : putWord g w code base stop stop' x s = some t)
    (small : ∀ e, z e → base + (contents e).length + 32 < W)
    (next : Going g w base stop' code cd ex t (Grown z fun e => contents e ++ bytesOf 32 (value g cd e x)) k) :
    Going g w base stop code cd ex s z fun e own => k (fill e (contents e ++ bytesOf 32 (value g cd e x))) own := by
  intro e own m hz he hm ⟨hstop,hmem⟩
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
    (next _ own _ ⟨e,hz,rfl⟩ he (filled_state lw tid hs hm.2.2 fun k hk => ?_) ⟨?_,?_⟩)
  · exact storeWord_out _ _ _ (.inl (by rw [hstop]; omega))
  · rw [fill_value gw,plus_ok v.given more,hstop]
    show wadd _ 32 = base + (contents e ++ _).length
    rw [List.length_append,len]
    exact (Nat.mod_eq_of_lt (show base + (contents e).length + 32 < W by omega) : wadd (base + (contents e).length) 32 = _).trans (Nat.add_assoc ..)
  · show bytesAt _ base (contents e ++ _).length = contents e ++ _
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

theorem putBytes_ok {g w base stop stop' off len last code cd ex s t z k} (v : Valid g w) (gw : g.all wordy = true)
    (lw : w.low.all wordy = true) (h : putBytes g w code base stop stop' off len last s = some t)
    (near : ∀ e, z e → value g cd e len < 2^160) (small : ∀ e, z e → base + (contents e).length < 2^241)
    (next : Going g w base stop' code cd ex t (Grown z fun e => contents e ++
      (bytesAt cd.data (value g cd e off) (value g cd e len) ++ Tx.padding (value g cd e len))) k) :
    Going g w base stop code cd ex s z fun e own => k (fill e (contents e ++
      (bytesAt cd.data (value g cd e off) (value g cd e len) ++ Tx.padding (value g cd e len)))) own := by
  intro e own m hz he hm ⟨hstop,hmem⟩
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
  have low : ∀ k, k < base + (contents e).length → copyData cd.data (value g cd e off) (value g cd e stop) (value g cd e len) (storeWord mem (value g cd e last) 0) k = mem k := by
    intro k hk
    simp only [copyData]
    rw [ite_eq_right (by omega),storeWord_out _ _ _ (.inl (by omega))]
  have padLen : (Tx.padding (value g cd e len)).length = (32 - value g cd e len % 32) % 32 := List.length_replicate ..
  refine onward (m' := frame ⟨s.pc+1,_,storeWord mem (value g cd e last) 0⟩ own ex.ret) (step_next p0 rfl) <|
    onward (m' := frame ⟨s.pc+2,rest,copyData cd.data (value g cd e off) (value g cd e stop) (value g cd e len) (storeWord mem (value g cd e last) 0)⟩ own ex.ret) (step_next p1 rfl)
      (next _ own _ ⟨e,hz,rfl⟩ he (filled_state lw tid s5 hm.2.2 fun k hk => low k (by omega)) ⟨?_,?_⟩)
  · rw [fill_value gw,vstop]
    show _ = base + (contents e ++ _).length
    rw [List.length_append,List.length_append,bytesAt_length,padLen]; omega
  · show bytesAt _ base (contents e ++ _).length = contents e ++ _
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

theorem putRaw_ok {g w base stop stop' off len code cd ex s t z k} (v : Valid g w) (gw : g.all wordy = true)
    (lw : w.low.all wordy = true) (h : putRaw g w code base stop stop' off len s = some t)
    (small : ∀ e, z e → base + (contents e).length + value g cd e len < W)
    (next : Going g w base stop' code cd ex t
      (Grown z fun e => contents e ++ bytesAt cd.data (value g cd e off) (value g cd e len)) k) :
    Going g w base stop code cd ex s z fun e own =>
      k (fill e (contents e ++ bytesAt cd.data (value g cd e off) (value g cd e len))) own := by
  intro e own m hz he hm ⟨hstop,hmem⟩
  simp only [putRaw,opcode_eq] at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨dec,args,more,tid⟩ := ok
  replace dec := ex.fetch dec
  obtain ⟨rest,eq,hs⟩ := pop v args he hm.2.1
  have small := small e hz
  have vstop : value g cd e stop' = base + (contents e).length + value g cd e len := by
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
  have low : ∀ k, k < base + (contents e).length →
      copyData cd.data (value g cd e off) (value g cd e stop) (value g cd e len) mem k = mem k := by
    intro k hk
    simp only [copyData]
    rw [ite_eq_right (by omega)]
  refine onward (m' := frame ⟨s.pc+1,rest,copyData cd.data (value g cd e off) (value g cd e stop) (value g cd e len) mem⟩ own ex.ret)
    (step_next dec rfl) (next _ own _ ⟨e,hz,rfl⟩ he (filled_state lw tid hs hm.2.2 fun k hk => low k (by omega)) ⟨?_,?_⟩)
  · rw [fill_value gw,vstop]
    show _ = base + (contents e ++ _).length
    rw [List.length_append,bytesAt_length]; omega
  · show bytesAt _ base (contents e ++ _).length = contents e ++ _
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

/-- The first `n` bytes of a word that was shifted so far to the left. -/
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

theorem putPart_ok {g w base stop stop' n x y code cd ex s t z k} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (h : putPart g w code base stop stop' n x y s = some t)
    (small : ∀ e, z e → base + (contents e).length + 32 < W)
    (next : Going g w base stop' code cd ex t (Grown z fun e => contents e ++ bytesOf n (value g cd e x)) k) :
    Going g w base stop code cd ex s z fun e own => k (fill e (contents e ++ bytesOf n (value g cd e x))) own := by
  intro e own m hz he hm ⟨hstop,hmem⟩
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
    (next _ own _ ⟨e,hz,rfl⟩ he (filled_state lw tid hs hm.2.2 fun k hk => ?_) ⟨?_,?_⟩)
  · exact storeWord_out _ _ _ (.inl (by rw [hstop]; omega))
  · rw [fill_value gw,plus_ok v.given more,hstop]
    show wadd _ n = base + (contents e ++ _).length
    rw [List.length_append,len]
    exact (Nat.mod_eq_of_lt (show base + (contents e).length + n < W by omega) : wadd (base + (contents e).length) n = _).trans (Nat.add_assoc ..)
  · show bytesAt _ base (contents e ++ _).length = contents e ++ _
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

theorem putReply_ok {g w base stop stop' full len last code cd} {ex : Extra} {s t z k} (v : Valid g w) (gw : g.all wordy = true)
    (lw : w.low.all wordy = true) (h : putReply g w code base stop stop' full len last s = some t)
    (near : ∀ e, z e → value g cd e len < 2^160) (small : ∀ e, z e → base + (contents e).length < 2^241)
    (next : Going g w base stop' code cd ex t (Grown (fun e => z e ∧ value g cd e len ≤ ex.ret.length)
      fun e => contents e ++ Replied full (value g cd e len) ex.ret) k) :
    Going g w base stop code cd ex s z fun e own => if value g cd e len ≤ ex.ret.length then
      k (fill e (contents e ++ Replied full (value g cd e len) ex.ret)) own else .halts := by
  intro e own m hz he hm ⟨hstop,hmem⟩
  have near := near e hz
  have small := small e hz
  have big : 2^241 + 2^161 < W := by decide
  have stack := hm.2.1
  have pad : (32 - value g cd e len % 32) % 32 < 32 := Nat.mod_lt _ (by decide)
  -- The copy itself, over a memory that is the old one below the end.
  have copied (μ : Nat → Nat) (fits : value g cd e len ≤ ex.ret.length) (low : ∀ k, k < base + (contents e).length → μ k = m.mem k) :
      bytesAt (copyBytes (ex.ret.drop 0) (value g cd e stop) (value g cd e len) μ) base ((contents e).length + value g cd e len) =
        contents e ++ replied (value g cd e len) ex.ret := by
    have least : min (value g cd e len) ex.ret.length = value g cd e len := Nat.min_eq_left fits
    rw [bytesAt_add]
    congr 1
    · refine (bytesAt_congr _ _ _ fun i hi => ?_).trans hmem
      simp only [copyBytes,List.drop_zero,least]
      rw [ite_eq_right (by omega),low _ (by omega)]
    · have cut := bytesAt_cut (copyBytes (ex.ret.drop 0) (value g cd e stop) (value g cd e len) μ) (ex.ret.map (· % 256))
        (value g cd e len) (base + (contents e).length) 0 (by simpa using fits) (fun i hi => by
          simp only [copyBytes,List.drop_zero,least]
          rw [ite_eq_left ⟨by omega,by omega⟩,Nat.mod_mod,hstop,Nat.add_sub_cancel_left,Nat.zero_add]
          have lt : i < ex.ret.length := by omega
          rw [getD_of_lt _ lt,getD_of_lt _ (show i < (ex.ret.map (· % 256)).length by simpa using lt),List.getElem_map])
      rw [cut,List.drop_zero,replied,List.map_take]
  have length (fits : value g cd e len ≤ ex.ret.length) : (replied (value g cd e len) ex.ret).length = value g cd e len := by
    rw [replied,List.length_map,List.length_take,Nat.min_eq_left fits]
  have below (μ : Nat → Nat) (k : Nat) (hk : k < base + (contents e).length) :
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
      have low : ∀ k, k < base + (contents e).length → storeWord mem (value g cd e last) 0 k = mem k :=
        fun k hk => storeWord_out _ _ _ (.inl (by omega))
      refine onward (m' := frame ⟨s.pc+2,rest,copyBytes (ex.ret.drop 0) (value g cd e stop) (value g cd e len) (storeWord mem (value g cd e last) 0)⟩ own ex.ret)
        (by simp only [EVM.step,frame,p1,EVM.execute,EVM.reply_part _ _ 0 _ _ (by omega : 0 + value g cd e len ≤ ex.ret.length)]
            exact ite_eq_left (by omega))
        (next _ own _ ⟨e,⟨hz,fits⟩,rfl⟩ he (filled_state lw tid s5 hm.2.2 fun k hk => by rw [below _ _ (by omega),low _ (by omega)]) ⟨?_,?_⟩)
      · rw [fill_value gw,vstop,hstop]
        show _ = base + (contents e ++ (replied _ _ ++ Tx.padding _)).length
        rw [List.length_append,List.length_append,length fits,padLen]; omega
      · show bytesAt _ base (contents e ++ (replied _ _ ++ Tx.padding _)).length = contents e ++ (replied _ _ ++ Tx.padding _)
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
        (next _ own _ ⟨e,⟨hz,fits⟩,rfl⟩ he (filled_state lw tid s5 hm.2.2 fun k hk => below _ _ (by omega)) ⟨?_,?_⟩)
      · rw [fill_value gw,vstop,hstop]
        show _ = base + (contents e ++ (replied _ _ ++ [])).length
        rw [List.append_nil,List.length_append,length fits]; omega
      · show bytesAt _ base (contents e ++ (replied _ _ ++ [])).length = contents e ++ (replied _ _ ++ [])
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

theorem Lead.lies_ok {g w base stop size s l off len cd e m n} (v : Valid g w) (gw : g.all wordy = true)
    (h : Lead.lies g w base stop size s l off len = true) (he : Bounded e) (hm : At w.low cd e s m)
    (hh : Held g cd base stop e m.mem) (hn : TagOk P cd.toCall Kernel.noLoops e w.low len n) :
    bytesAt m.mem off n = l.bytes (value g cd e) ++ contents e := by
  obtain ⟨hstop,hmem⟩ := hh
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
    rw [vn,bytesAt_add,t,show off + (4 + 32 * xs.length) = base by omega,hmem]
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

/-- The instruction that takes the bytes. `go` checks what follows it. -/
def Out.check (g : Nodes) (w : Witness) (code : List Nat) (base stop size : Nat) (l : Lead) (near : Nat → Bool)
    (s : CState) (go : CState → Bool) (o : Out) : Bool :=
  let lies := l.lies g w base stop size s
  match o,s.tags with
  | .ret,.lit off :: len :: _ => decide (opcode code s.pc = some (ofStock .ret,s.pc+1)) && lies off len
  | .revert,.lit off :: len :: _ => decide (opcode code s.pc = some (ofStock .revert,s.pc+1)) && lies off len
  | .log topics,.lit off :: len :: ts =>
    decide (opcode code s.pc = some (.log topics.length,s.pc+1)) && lies off len && operands g w ts topics &&
      go ⟨s.pc+1,drop topics.length ts,s.mem⟩
  | .hash j,.lit off :: len :: ts =>
    let r := w.atN j
    decide (opcode code s.pc = some (ofStock .keccak,s.pc+1)) && lies off len &&
      decide ((bare w.low).node r = some (.wvar j)) && fresh w.low j r ts &&
      go ⟨s.pc+1,.is r :: ts,remember (live r) s.mem⟩
  | .ask q j,ts => (dial g w code s.pc ts s.mem q j near lies).any go
  | _,_ => false

theorem Out.check_ok {g w base stop size l near code cd} {ex : Extra} {s go o z} {k : List Nat → Tail} (v : Valid g w)
    (gw : g.all wordy = true) (h : Out.check g w code base stop size l near s go o = true)
    (small : ∀ e, z e → ∀ i, near i = true → value g cd e i < 2^160)
    (next : ∀ d t, go t = true → (o.still = true → d = ex.ret) →
      Resume w.low code cd {ex with ret := d} t (Reach o.binds z) (k d)) :
    Going g w base stop code cd ex s z
      (o.eval (value g cd) cd ex (fun e => l.bytes (value g cd e) ++ contents e) k) := by
  intro e own m hz he hm hh
  have stack := hm.2.1
  unfold Out.check at h
  dsimp only at h
  split at h
  · rename_i off len ts tags
    obtain ⟨dec,lies⟩ := Bool.and_eq_true_iff.mp h
    replace dec := ex.fetch ((opcode_eq ..).symm.trans (of_decide_eq_true dec))
    rw [tags] at stack
    obtain ⟨o,_,eq,ho,s1⟩ := rel_cons stack
    obtain ⟨n,_,rfl,hn,_⟩ := rel_cons s1
    change o = off at ho
    subst o
    show From _ _ _ (output (l.bytes (value g cd e) ++ contents e) own)
    rw [← l.lies_ok v gw lies he hm hh hn,output_mem]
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
    change o = off at ho
    subst o
    show From _ _ _ (.reverts (l.bytes (value g cd e) ++ contents e))
    rw [← l.lies_ok v gw lies he hm hh hn,From]
    exact ⟨1,step_done (i := .revert) (out := .reverts _) (hm.1.symm ▸ dec) (by simp only [execI,eq])⟩
  · rename_i topics off len ts tags
    simp only [Bool.and_eq_true,decide_eq_true_eq,opcode_eq] at h
    obtain ⟨⟨⟨dec,lies⟩,args⟩,on⟩ := h
    replace dec := ex.fetch dec
    rw [tags] at stack
    obtain ⟨o,_,eq,ho,s1⟩ := rel_cons stack
    obtain ⟨n,_,rfl,hn,s2⟩ := rel_cons s1
    change o = off at ho
    subst o
    obtain ⟨r,rfl,tail⟩ := pop v args he s2
    have count : topics.length ≤ (topics.map (value g cd e) ++ r).length := by simp
    have taken : (topics.map (value g cd e) ++ r).take topics.length = topics.map (value g cd e) :=
      List.take_left' (List.length_map _)
    have left : (topics.map (value g cd e) ++ r).drop topics.length = r := List.drop_left' (List.length_map _)
    show From _ _ _ (if cd.static then .halts else _)
    dsimp only
    rw [← l.lies_ok v gw lies he hm hh hn]
    split
    · rename_i yes
      refine ⟨1,?_⟩
      simp only [segment,EVM.step,frame,hm.1,dec,EVM.execute,eq,count,yes,ite_true]
    · rename_i no
      refine onward ?_ (next ex.ret _ on (fun _ => rfl) _ _ ⟨s.pc+1,r,m.mem⟩ (reach_self _ hz) he ⟨rfl,tail,hm.2.2⟩)
      simp only [EVM.step,frame,hm.1,dec,EVM.execute,eq,count,taken,left,ite_true,ite_eq_right no]
  · rename_i j off len ts tags
    simp only [Bool.and_eq_true,decide_eq_true_eq,opcode_eq] at h
    obtain ⟨⟨⟨⟨dec,lies⟩,node⟩,fr⟩,on⟩ := h
    replace dec := ex.fetch dec
    rw [tags] at stack
    obtain ⟨o,_,eq,ho,s1⟩ := rel_cons stack
    obtain ⟨n,r,rfl,hn,s2⟩ := rel_cons s1
    change o = off at ho
    subst o
    have lt : cd.chain.hash (l.bytes (value g cd e) ++ contents e) % W < W := Nat.mod_lt _ (by decide)
    refine onward (m' := frame ⟨s.pc+1,_::r,m.mem⟩ own ex.ret) ?_
      (next ex.ret _ on (fun _ => rfl) _ _ _ (reach_bind hz j _) (bounded he lt) ⟨rfl,bound v lt node fr s2,rebind_mem fr _ hm.2.2⟩)
    dsimp only
    rw [← l.lies_ok v gw lies he hm hh hn]
    simp only [EVM.step,frame,hm.1,dec,EVM.ofStock,EVM.execute,eq]
  · obtain ⟨t,called,on⟩ := Option.any_eq_true _ _ |>.mp h
    refine dial_ok v called (small e hz) (fun d => next d t on nofun) hz he stack fun off len n lies hn =>
      ⟨m.mem,l.lies_ok v gw lies he hm hh hn,hm.2.2,fun r run => ?_⟩
    rwa [← hm.1] at run
  · contradiction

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

theorem same_refill {ids e e'} (h : Same ids e e') (a) : Same ids (refill e a) (refill e' a) := by
  obtain ⟨f,rfl,hf⟩ := h
  exact ⟨f,rfl,hf⟩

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

/-- `o` is where a turn leaves to: the state `b` right after the last one. -/
theorem loop_open {g w base start at_ last code cd} {ex : Extra} {h : Head} {ids s t back a b z} {body : Tail → Tail → Tail} {rest : Tail}
    (v : Valid g w) (ok : headOk g w h ids s t = true) (pace : paced g h ids start at_ last = true)
    (plain : t.tags.all flat = true ∧ remember flat t.mem = t.mem ∧ w.low.all wordy = true) (eq : back = turned w h t)
    (few : ∀ e, z e → value g cd e h.count < 2^160) {B : Nat} (room : B ≤ 2^241)
    (small : ∀ e, z e → base + (contents e).length < B)
    (test : ∀ (z : Kernel.Env → Prop) k,
      Going g w base at_ code cd ex a (fun e => z e ∧ value g cd e h.test ≠ 0) k →
      Going g w base at_ code cd ex b (fun e => z e ∧ value g cd e h.test = 0) k →
      Going g w base at_ code cd ex t z k)
    (turn : ∀ (z : Kernel.Env → Prop) o k, (∀ e, z e → (e.arr = fun _ => contents e) ∧ base + (contents e).length < B + 2^165 ∧ value g cd e h.test ≠ 0) →
      (settles w h.js ids b = true → Going g w base at_ code cd ex b (ReachB ids z) o) →
      Going g w base last code cd ex back (ReachB ids z) k → Going g w base at_ code cd ex a z (body o k))
    (after : Going g w base at_ code cd ex b (fun e => ReachB h.ids z e ∧ base + (contents e).length < B + 2^165) rest) :
    Going g w base start code cd ex s z (h.evalB (value g cd) body rest) := by
  subst eq
  simp only [headOk,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨tt,nd,len⟩,known⟩,vars⟩,out⟩,nstart,none',nup,ntest⟩,bup⟩,btest⟩,_⟩,sm⟩,free⟩,enter⟩,again⟩ := ok
  intro e own m hz he hm ⟨hstart,hmem⟩
  obtain ⟨ni,njs⟩ := List.nodup_cons.mp nd
  have low := taken (avoids (h.ids ++ ids)) w.low
  have node {j} (hj : j ∈ h.ids) (e') : value g cd e' j = e'.word j :=
    Kernel.den_wvar _ _ _ _ _ (of_decide_eq_true (List.all_eq_true.mp vars j hj))
  have envSame (m ys) : Same h.ids e (h.env e m ys) :=
    (same_bind e h.i m).trans (same_carry _ h.js ys) (by simp [Head.ids]) (fun _ h => List.mem_cons_of_mem _ h)
  have envLt {m} (hm : m < W) (ys) : Bounded (h.env e m ys) := carry_lt _ _ (bind_lt he _ hm)
  have index (m ys) : (h.env e m ys).word h.i = m :=
    ((same_carry _ h.js ys).word ni).trans (bound_at _ _ _)
  have few := few e hz
  have small := small e hz
  generalize hL : (contents e).length = L at *
  let N := value g cd e h.count
  have hN : N < 2^160 := few
  have wide : 2^160 < W := by decide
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
  -- Where the buffer ends at the head of turn `m`.
  have big : 2^241 + 2^166 < W := by decide
  have ends (m) (hm : m ≤ N) {e'} (s : Same (h.ids ++ ids) e e' ∨ ∃ bs, Same (h.ids ++ ids) (fill e bs) e') (hi : e'.word h.i = m) :
      value g cd e' at_ = base + (L + 32*m) := by
    have p : value g cd e' start = base + L := by
      rcases s with s | ⟨bs,s⟩
      · rw [steady (paced_ok pace cd e).2.2 (Nat.lt_succ_self _) s]; exact hstart
      · rw [steady (paced_ok pace cd e).2.2 (Nat.lt_succ_self _) s,fill_value sm]; exact hstart
    rw [(paced_ok pace cd e').1,p,node (by simp [Head.ids]),hi]
    have shl : wshl 5 m = 32*m := by
      show (if 5 < 256 then m * 2^5 % W else 0) = _
      rw [ite_eq_left (by decide),Nat.mod_eq_of_lt (by omega),Nat.mul_comm]
    rw [shl]
    exact (Nat.mod_eq_of_lt (show 32*m + (base+L) < W by omega)).trans (by omega)
  let O : Nat → Tail := fun m e' => rest (fill (h.env e m (h.js.map e'.word)) (contents e'))
  let T : Nat → List Nat → List Nat → (List Nat → List Nat → Own → Run) → Own → Run := fun m ys bs k => body (O m) (fun e' => k (h.js.map e'.word) (contents e')) (fill (h.env e m ys) bs)
  let F : List Nat → List Nat → Own → Run := fun ys bs => rest (fill (h.env e N ys) bs)
  have wideSame (m ys bs) : Same (h.ids ++ ids) (fill e bs) (fill (h.env e m ys) bs) :=
    (same_fill (envSame m ys) bs).trans (.refl [] _) (fun j hj => List.mem_append_left _ hj) (by simp)
  have main : ∀ r, r ≤ N → ∀ ys bs, bs.length = L + 32*(N - min r N) → Going g w base at_ code cd ex t
      (fun e' => e' = fill (h.env e (N - min r N) ys) bs) (fun _ => grow T F N r ys bs) := by
    intro r
    induction r with
    | zero =>
      intro _ ys bs hbs
      refine test _ _ ?_ ?_
      · rintro e' s' m' ⟨rfl,ne⟩ he' hm'
        exact absurd (by rw [testAt]; simp) ne
      · rintro e' s' m' ⟨rfl,_⟩ he' hm'
        rw [Nat.zero_min,Nat.sub_zero] at he' hm' ⊢
        refine after _ _ _ ⟨⟨e,bs,hz,same_fill (envSame N ys) bs⟩,?_⟩ he' hm'
        show base + bs.length < _
        rw [hbs]; omega
    | succ r ih =>
      intro le ys bs hbs
      have cur : N - min (r+1) N = N - (r+1) := by rw [Nat.min_eq_left le]
      have nxt : N - min r N = N - (r+1) + 1 := by rw [Nat.min_eq_left (by omega)]; omega
      refine test _ _ ?_ ?_
      · rintro e' s' m' ⟨rfl,ne⟩ he' hm'
        refine turn (fun x => x = fill (h.env e (N - min (r+1) N) ys) bs) _ _ ?_ ?_ ?_ _ _ _ rfl he' hm'
        · rintro _ rfl
          refine ⟨rfl,?_,ne⟩
          show base + bs.length < _
          rw [hbs]; omega
        · rintro free' e1 s1 m1 ⟨_,b1,rfl,same⟩ h1 hm1 ⟨hs1,hb1⟩
          have cont : contents e1 = b1 := same_contents same
          have same' : Same ids (fill (h.env e (N - min (r+1) N) ys) b1) e1 := same
          have iAt : e1.word h.i = N - min (r+1) N := by rw [same'.word (not_mem out)]; exact index _ _
          have e1Same : Same (h.ids ++ ids) (fill e b1) e1 :=
            (same_fill (envSame _ ys) b1).trans same' (fun j hj => List.mem_append_left _ hj) (fun j hj => List.mem_append_right _ hj)
          have le' : N - min (r+1) N ≤ N := Nat.sub_le _ _
          -- The words as `rest` has them, for those of the turn itself.
          have there : Same (ids.filter (!elem · h.js)) e1 (fill (h.env e (N - min (r+1) N) (h.js.map e1.word)) b1) := by
            obtain ⟨f,eq,_⟩ := e1Same.symm.trans (wideSame (N - min (r+1) N) (h.js.map e1.word) b1) (fun _ h => h) (fun _ h => h)
            refine ⟨f,eq,fun j hj => ?_⟩
            rw [show f j = (h.env e (N - min (r+1) N) (h.js.map e1.word)).word j from (congrArg (fun x : Kernel.Env => x.word j) eq).symm]
            by_cases i : j = h.i
            · subst i; rw [iAt]; exact index _ _
            by_cases js : j ∈ h.js
            · refine (carried (bindWord e h.i _) h.js (h.js.map e1.word) njs (by simp) (j,e1.word j) (zip_map js)).trans ?_
              exact Nat.mod_eq_of_lt (h1 _)
            · have no : j ∉ h.ids := fun m => (List.mem_cons.mp m).elim i js
              have no' : j ∉ ids := fun m => hj (List.mem_filter.mpr ⟨m,by
                cases k : elem j h.js
                · rfl
                · exact absurd (mem_of k) js⟩)
              exact ((envSame _ _).word no).trans (((same'.word no').trans ((envSame _ ys).word no)).symm)
          have grew : b1.length = L + 32*(N - min (r+1) N) := by
            have := ends _ le' (.inr ⟨b1,e1Same⟩) iAt
            rw [hs1,cont] at this
            omega
          show From _ _ _ (rest (fill (h.env e _ (h.js.map e1.word)) (contents e1)) s1)
          rw [cont]
          refine after _ s1 m1 ⟨⟨e,b1,hz,same_fill (envSame _ _) b1⟩,?_⟩ (envLt (by omega) _) (settles_ok free' there hm1) ⟨?_,?_⟩
          · show base + b1.length < _
            rw [grew]; omega
          · rw [ends _ le' (.inr ⟨b1,wideSame _ _ b1⟩) (index _ _)]
            show _ = base + b1.length
            rw [grew]
          · show bytesAt _ base b1.length = b1
            rw [← cont]; exact hb1
        rintro e1 s1 m1 ⟨_,b1,rfl,same⟩ h1 hm1 ⟨hs1,hb1⟩
        have cont : contents e1 = b1 := same_contents same
        have same' : Same ids (fill (h.env e (N - min (r+1) N) ys) b1) e1 := same
        have iAt : e1.word h.i = N - (r+1) := by
          rw [same'.word (not_mem out),← cur]; exact index _ _
        have e1Same : Same (h.ids ++ ids) (fill e b1) e1 :=
          (same_fill (envSame _ ys) b1).trans same' (fun j hj => List.mem_append_left _ hj) (fun j hj => List.mem_append_right _ hj)
        have grew : b1.length = L + 32*(N - min r N) := by
          have := (paced_ok pace cd e1).2.1
          rw [ends (N-(r+1)) (by omega) (.inr ⟨b1,e1Same⟩) iAt,hs1,cont] at this
          have w32 : wadd (base + (L + 32*(N-(r+1)))) 32 = base + (L + 32*(N-(r+1))) + 32 :=
            Nat.mod_eq_of_lt (show base + (L + 32*(N-(r+1))) + 32 < W by omega)
          omega
        have lt' : N - min r N < W := by omega
        have all : Same (h.ids ++ ids) e1 (fill (h.env e (N - min r N) (h.js.map e1.word)) b1) :=
          e1Same.symm.trans (wideSame _ _ b1) (fun _ h => h) (fun _ h => h)
        have here := ih (by omega) (h.js.map e1.word) b1 grew _ s1 m1 rfl (envLt lt' _) ?_ ⟨?_,?_⟩
        · rw [← cont] at here; exact here
        · refine ⟨hm1.1,slots_ok v h1 (show Bounded (fill _ b1) from envLt lt' _) low all ?_ again hm1.2.1,keeps_again known low all hm1.2.2⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · show (h.env e (N - min r N) _).word h.i = _
            rw [index,nxt,show value g cd e1 h.up = _ from Kernel.den_op _ _ _ _ _ nup (allBelowB_sound _ bup)]
            show _ = Tarn.Op.add.eval [value g cd e1 h.i,value g cd e1 _]
            rw [node (by simp [Head.ids]),show value g cd e1 _ = 1 from Kernel.den_num _ _ _ _ _ none',iAt]
            exact (add_one (by omega)).symm
          · obtain ⟨eq,mem⟩ := diag hp
            have := carried (bindWord e h.i (N - min r N)) h.js (h.js.map e1.word) njs (by simp)
              (p.1,e1.word p.1) (zip_map mem)
            rw [← eq,node (List.mem_cons_of_mem _ mem)]
            exact this.trans (Nat.mod_eq_of_lt (h1 _))
        · rw [ends (N - min r N) (Nat.sub_le _ _) (.inr ⟨b1,wideSame _ _ b1⟩) (index _ _)]
          show _ = base + b1.length
          rw [grew]
        · show bytesAt _ base b1.length = b1
          rw [← cont]; exact hb1
      · rintro e' s' m' ⟨rfl,eq⟩ he' hm'
        rw [testAt,ite_eq_left (by omega)] at eq
        contradiction
  have first := main N (Nat.le_refl _) (h.xs.map (value g cd e)) (contents e) (by rw [Nat.min_self,Nat.sub_self,hL]; rfl)
  rw [Nat.min_self,Nat.sub_self] at first
  have at0 : At w.low cd (h.env e 0 (h.xs.map (value g cd e))) t m := by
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
  refine first _ own m rfl (envLt (by decide) _)
    ⟨at0.1,flat_stack plain.2.2 plain.1 at0.2.1,plain.2.1 ▸ remember_ok (fun t x f h => flat_ok plain.2.2 f h) at0.2.2⟩ ⟨?_,?_⟩
  · rw [ends 0 (Nat.zero_le _) (.inr ⟨contents e,wideSame _ _ _⟩) (index _ _)]
    show _ = base + (contents e).length
    rw [hL]; rfl
  · show bytesAt _ base (contents e).length = contents e
    rw [hL]; exact hmem

/-- `ends` with the buffer open. Its end reads no word that the next turn
    starts from. `paced` and `headOk` say so too, of what the whole turn binds. -/
def endsB (g : Nodes) (w : Witness) (stop : Nat) (code : List Nat) (s t : CState) (js ys : List Nat) : Bool :=
  (g.take (stop+1)).all (avoids js) && ends g w code s t js ys

theorem ends_open {g w base stop code cd} {ex : Extra} {s t js ys z k} (v : Valid g w)
    (h : endsB g w stop code s t js ys = true) (next : Going g w base stop code cd ex t (Reach js z) k) :
    Going g w base stop code cd ex s z fun e => k (assign e js (ys.map (value g cd e))) := by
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
  refine onward ?_ (next _ own ⟨d,r,m.mem⟩ ⟨e,hz,same⟩ lt ⟨tt.symm,?_,keeps_ok known (taken _ _) same hm.2.2⟩ (held_same fs same hh))
  · exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,dest])
  · refine slots_ok v he lt (taken _ _) same (fun p hp => ?_) ok hs
    refine assigned e js _ nd (by simpa using len) (p.1,value g cd e p.2) ?_
    rw [List.zip_map_right]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩

/-- The jump of `hop`. -/
theorem hop_open {g w base stop code cd ex s t z k} (h : hop code s = some t)
    (next : Going g w base stop code cd ex t z k) : Going g w base stop code cd ex s z k := by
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
  /-- Each turn adds a word. The buffer ends at `at_` when one starts, and at
      `last` when it ends. -/
  | loop (h : Head) (at_ last : Nat) (body rest : Grow)
  | next (js ys : List Nat)
  /-- A turn that adds no word and is the last: what follows the loop is next.
      The index says how many words there are. -/
  | leave (js ys : List Nat)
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
  | .done _ => []

/-- It reads nothing of the last reply. No step here changes that. -/
def Grow.deaf : Grow → Bool
  | .read .retSize _ _ | .reply _ _ _ _ _ => false
  | .read _ _ p | .look _ _ p | .require _ _ p | .put _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p | .part _ _ _ _ p => p.deaf
  | .fork _ a b => a.deaf && b.deaf
  | .loop _ _ _ body rest => body.deaf && rest.deaf
  | .next _ _ | .leave _ _ | .done _ => true

private theorem Grow.deaf_run (v cd) (ex : Extra) (d : List Nat) : ∀ (p : Grow) (o k : Tail), p.deaf = true →
    p.run v cd {ex with ret := d} o k = p.run v cd ex o k
  | .read q j p,o,k,h => by
    cases q <;> first
      | cases h
      | (funext e s; simp only [Grow.run,Read.get]; rw [deaf_run v cd ex d p o k h])
  | .look _ _ p,o,k,h | .require _ _ p,o,k,h | .put _ _ p,o,k,h | .bytes _ _ _ _ p,o,k,h | .raw _ _ _ p,o,k,h
  | .part _ _ _ _ p,o,k,h => by
    funext e s; simp only [Grow.run]; rw [deaf_run v cd ex d p o k h]
  | .fork _ a b,o,k,h => by
    simp only [Grow.deaf,Bool.and_eq_true] at h
    funext e s; simp only [Grow.run]
    rw [deaf_run v cd ex d a o k h.1,deaf_run v cd ex d b o k h.2]
  | .loop _ _ _ a p,o,k,h => by
    simp only [Grow.deaf,Bool.and_eq_true] at h
    simp only [Grow.run]
    rw [deaf_run v cd ex d p o k h.2,funext fun o => funext fun k => deaf_run v cd ex d a o k h.1]
  | .reply _ _ _ _ _,_,_,h => by cases h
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
  /-- The end of the buffer after a turn, and the state at the head. -/
  last : Nat
  head : CState
  /-- The end of the buffer where a turn leaves the loop, the state after the
      loop, and what `settles` says of it. -/
  at_ : Nat
  past : CState
  free : Bool

/-- `fs` are nodes below 2^160, as in `checkFrom`. The buffer ends below `B`
    and at node `stop`. `turn` is where a turn of the loop around ends. `fin`
    checks what takes the bytes. -/
def Grow.check (g : Nodes) (w : Witness) (code : List Nat) (base : Nat) (o : Way)
    (fin : List Nat → Nat → Nat → CState → Bool) :
    Grow → List Nat → Nat → Nat → CState → Option Turn → Bool
  | .done size,fs,stop,_,s,turn => turn.isNone && (o.go s).any (fin fs stop size)
  | .read q j p,fs,stop,B,s,turn => ((o.go s).bind fun t => loadB g w stop code t q j).any
      (check g w code base o fin p (kept g [j] fs) stop B · turn)
  | .look q j p,fs,stop,B,s,turn => ((o.go s).bind fun t => lookB g w stop code t q j).any
      (check g w code base o fin p (kept g [j] fs) stop B · turn)
  | .require i data p,fs,stop,B,s,turn => (o.go s).any fun t => (DAG.fork g w code t i).any fun (a,b) =>
      o.bad b data && check g w code base o fin p (learn (bare g) 16 true i fs) stop B a turn
  | .fork i a b,fs,stop,B,s,turn => (o.go s).any fun t => (DAG.fork g w code t i).any fun (x,y) =>
      check g w code base o fin a (learn (bare g) 16 true i fs) stop B x turn &&
      check g w code base o fin b (learn (bare g) 16 false i fs) stop B y turn
  | .put x stop' p,fs,stop,B,s,turn => Nat.ble B (2^241) && ((o.go s).bind (putWord g w code base stop stop' x)).any
      (check g w code base o fin p fs stop' (B+32) · turn)
  | .bytes off len last stop' p,fs,stop,B,s,turn => Nat.ble B (2^241) && elem len fs &&
      ((o.go s).bind (putBytes g w code base stop stop' off len last)).any
        (check g w code base o fin p fs stop' (B+(2^160+32)) · turn)
  | .raw off len stop' p,fs,stop,B,s,turn => Nat.ble B (2^241) && elem len fs &&
      ((o.go s).bind (putRaw g w code base stop stop' off len)).any
        (check g w code base o fin p fs stop' (B+2^160) · turn)
  | .part n x y stop' p,fs,stop,B,s,turn => Nat.ble B (2^241) && ((o.go s).bind (putPart g w code base stop stop' n x y)).any
      (check g w code base o fin p fs stop' (B+32) · turn)
  | .reply full len last stop' p,fs,stop,B,s,turn => Nat.ble B (2^241) && elem len fs &&
      ((o.go s).bind (putReply g w code base stop stop' full len last)).any
        (check g w code base o fin p fs stop' (B+(2^160+32)) · turn)
  | .loop h at_ last body rest,fs,stop,B,s,turn => turn.isNone && Nat.ble B (2^241) && elem h.count fs &&
      (o.go s).any fun t => (o.join t).any fun j => headOk g w h body.binds t j && paced g h body.binds stop at_ last &&
        j.tags.all flat && decide (remember flat j.mem = j.mem) && (o.go j).any fun u =>
          (DAG.fork g w code u h.test).any fun (a,b) =>
            check g w code base o fin body [] at_ (B+2^165) a (some ⟨last,turned w h j,at_,b,settles w h.js body.binds b⟩) &&
            check g w code base o fin rest (kept g h.ids fs) at_ (B+2^165) b none
  | .next js ys,_,stop,_,s,turn => turn.any fun q => Nat.beq stop q.last && (o.go s).any fun t =>
      endsB g w stop code t q.head js ys
  | .leave js ys,_,stop,_,s,turn => turn.any fun q => q.free && Nat.beq stop q.at_ && (o.go s).any fun t =>
      endsB g w stop code t q.past js ys

/-- What the check knows of an environment. -/
def Inside (g : Nodes) (cd : TxCall) (base : Nat) (fs : List Nat) (B : Nat) (e : Kernel.Env) : Prop :=
  Low g cd e fs ∧ base + (contents e).length < B ∧ e.arr = fun _ => contents e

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

/-- What a `Way` has to be. -/
structure Way.Ok (o : Way) (g : Nodes) (w : Witness) (base : Nat) (code : List Nat) (cd : TxCall) (ex : Extra) : Prop where
  go : ∀ {s t stop z k}, o.go s = some t → Going g w base stop code cd ex t z k → Going g w base stop code cd ex s z k
  bad : ∀ {s data z}, o.bad s data = true → Resume w.low code cd ex s z fun _ _ => .reverts data

private theorem inside_reach {g cd base fs B js} {z : Kernel.Env → Prop} (fit : ∀ e, z e → Inside g cd base fs B e) (e)
    (h : Reach js z e) : Inside g cd base (kept g js fs) B e := by
  obtain ⟨a,ha,s⟩ := h
  refine ⟨kept_ok (fit a ha).1 s,?_⟩
  obtain ⟨f,rfl,_⟩ := s
  exact (fit a ha).2

private theorem inside_grown {g cd base fs B n f} {z : Kernel.Env → Prop} (gw : g.all wordy = true)
    (fit : ∀ e, z e → Inside g cd base fs B e) (len : ∀ e, z e → (f e).length ≤ (contents e).length + n) (e)
    (h : Grown z f e) : Inside g cd base fs (B+n) e := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨low_fill gw (fit a ha).1,?_,rfl⟩
  have := (fit a ha).2.1
  have := len a ha
  show base + (f a).length < _
  omega

private theorem inside_yes {g w cd base fs B n i} {z : Kernel.Env → Prop} (v : Valid g w) (fit : ∀ e, z e → Inside g cd base fs B e) (e)
    (h : z e ∧ value g cd e i ≠ 0) : Inside g cd base (learn (bare g) n true i fs) B e :=
  ⟨learn_ok v.given n _ i fs (fit e h.1).1 (by simp [h.2]),(fit e h.1).2⟩

private theorem inside_no {g w cd base fs B n i} {z : Kernel.Env → Prop} (v : Valid g w) (fit : ∀ e, z e → Inside g cd base fs B e) (e)
    (h : z e ∧ value g cd e i = 0) : Inside g cd base (learn (bare g) n false i fs) B e :=
  ⟨learn_ok v.given n _ i fs (fit e h.1).1 (by simp [h.2]),(fit e h.1).2⟩

/-- `last` is what follows the complete buffer, in environments that the steps
    lead to, `back` what follows the end of a turn and `left` what follows one
    that leaves the loop. -/
private theorem Grow.run_ok {g w code base o fin cd ex} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (way : Way.Ok o g w base code cd ex) : ∀ (p : Grow) fs stop B s turn (z : Kernel.Env → Prop) out k,
    Grow.check g w code base o fin p fs stop B s turn = true → (∀ e, z e → Inside g cd base fs B e) →
    (turn = none → ∀ fs stop size t z', fin fs stop size t = true → (∀ e, z' e → Low g cd e fs ∧ ReachB p.binds z e) →
      Going g w base stop code cd ex t z' k) →
    (∀ q, turn = some q → Going g w base q.last code cd ex q.head (ReachB p.binds z) k) →
    (∀ q, turn = some q → q.free = true → Going g w base q.at_ code cd ex q.past (ReachB p.binds z) out) →
    Going g w base stop code cd ex s z (p.run (value g cd) cd ex out k)
  | .done size,fs,stop,B,s,turn,z,out,k,h,fit,last,_,_ => by
    simp only [Grow.check,Bool.and_eq_true,Option.any_eq_true,Option.isNone_iff_eq_none] at h
    obtain ⟨none,t,ht,h⟩ := h
    exact way.go ht (last none _ _ _ _ _ h fun e hz => ⟨(fit e hz).1,reachB_self _ e hz (fit e hz).2.2⟩)
  | .read q j p,fs,stop,B,s,turn,z,out,k,h,fit,last,back,left => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,ht,hu⟩,h⟩ := h
    have up := reachB_reach (xs := [j]) (ys := p.binds) (zs := j :: p.binds) (z := z) (by simp) fun _ h => List.mem_cons_of_mem _ h
    exact way.go ht (load_open v hu (run_ok v gw lw way p _ _ _ _ _ _ out k h (inside_reach fit)
      (fun none _ _ _ _ _ hf le => last none _ _ _ _ _ hf fun e hz => ⟨(le e hz).1,up e (le e hz).2⟩)
      (fun q ht => (back q ht).mono up) fun q ht fr => (left q ht fr).mono up))
  | .look q j p,fs,stop,B,s,turn,z,out,k,h,fit,last,back,left => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff] at h
    obtain ⟨u,⟨t,ht,hu⟩,h⟩ := h
    have up := reachB_reach (xs := [j]) (ys := p.binds) (zs := j :: p.binds) (z := z) (by simp) fun _ h => List.mem_cons_of_mem _ h
    exact way.go ht (look_open v hu (run_ok v gw lw way p _ _ _ _ _ _ out k h (inside_reach fit)
      (fun none _ _ _ _ _ hf le => last none _ _ _ _ _ hf fun e hz => ⟨(le e hz).1,up e (le e hz).2⟩)
      (fun q ht => (back q ht).mono up) fun q ht fr => (left q ht fr).mono up))
  | .require i data p,fs,stop,B,s,turn,z,out,k,h,fit,last,back,left => by
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨t,ht,⟨a,b⟩,hf,hb,h⟩ := h
    have up := reachB_le (z := z) (xs := p.binds) (fun _ h => h) (fun e (h : z e ∧ value g cd e i ≠ 0) => h.1)
    refine way.go ht (fork_open v hf ?_ ?_)
    · have run := run_ok v gw lw way p _ _ _ _ _ _ out k h (inside_yes v fit)
        (fun none _ _ _ _ _ hf le => last none _ _ _ _ _ hf fun e hz => ⟨(le e hz).1,up e (le e hz).2⟩)
        (fun q ht => (back q ht).mono up) fun q ht fr => (left q ht fr).mono up
      intro e own m hz he hm hh
      simp only [Grow.run]
      rw [ite_eq_right hz.2]
      exact run e own m hz he hm hh
    · intro e own m hz he hm hh
      simp only [Grow.run]
      rw [ite_eq_left hz.2]
      exact way.bad (z := fun e => z e ∧ value g cd e i = 0) hb e own m hz he hm
  | .fork i a b,fs,stop,B,s,turn,z,out,k,h,fit,last,back,left => by
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨t,ht,⟨x,y⟩,hf,ha,hb⟩ := h
    have upA := reachB_le (z := z) (xs := a.binds) (ys := a.binds ++ b.binds) (fun _ h => List.mem_append_left _ h)
      (fun e (h : z e ∧ value g cd e i ≠ 0) => h.1)
    have upB := reachB_le (z := z) (xs := b.binds) (ys := a.binds ++ b.binds) (fun _ h => List.mem_append_right _ h)
      (fun e (h : z e ∧ value g cd e i = 0) => h.1)
    refine way.go ht (fork_open v hf ?_ ?_)
    · have run := run_ok v gw lw way a _ _ _ _ _ _ out k ha (inside_yes v fit)
        (fun none _ _ _ _ _ hf le => last none _ _ _ _ _ hf fun e hz => ⟨(le e hz).1,upA e (le e hz).2⟩)
        (fun q ht => (back q ht).mono upA) fun q ht fr => (left q ht fr).mono upA
      intro e own m hz he hm hh
      simp only [Grow.run]
      rw [ite_eq_right hz.2]
      exact run e own m hz he hm hh
    · have run := run_ok v gw lw way b _ _ _ _ _ _ out k hb (inside_no v fit)
        (fun none _ _ _ _ _ hf le => last none _ _ _ _ _ hf fun e hz => ⟨(le e hz).1,upB e (le e hz).2⟩)
        (fun q ht => (back q ht).mono upB) fun q ht fr => (left q ht fr).mono upB
      intro e own m hz he hm hh
      simp only [Grow.run]
      rw [ite_eq_left hz.2]
      exact run e own m hz he hm hh
  | .put x stop' p,fs,stop,B,s,turn,z,out,k,h,fit,last,back,left => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨room,u,⟨t,ht,hu⟩,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    refine way.go ht (putWord_ok v gw lw hu (fun e hz => ?_) (run_ok v gw lw way p _ _ _ _ _ _ out k h
      (inside_grown (n := 32) gw fit fun e _ => by rw [List.length_append,bytesOf_length]; exact Nat.le_refl _)
      (fun none _ _ _ _ _ hf le => last none _ _ _ _ _ hf fun e hz => ⟨(le e hz).1,reachB_grown e (le e hz).2⟩)
      (fun q ht => (back q ht).mono reachB_grown) fun q ht fr => (left q ht fr).mono reachB_grown))
    have := (fit e hz).2.1
    have big : 2^241 + 32 < W := by decide
    omega
  | .bytes off len last' stop' p,fs,stop,B,s,turn,z,out,k,h,fit,last,back,left => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨⟨room,near⟩,u,⟨t,ht,hu⟩,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    have near := fun e hz => (fit e hz).1 _ (mem_of near)
    refine way.go ht (putBytes_ok v gw lw hu near (fun e hz => Nat.lt_of_lt_of_le (fit e hz).2.1 room)
      (run_ok v gw lw way p _ _ _ _ _ _ out k h (inside_grown (n := 2^160+32) gw fit fun e hz => ?_)
      (fun none _ _ _ _ _ hf le => last none _ _ _ _ _ hf fun e hz => ⟨(le e hz).1,reachB_grown e (le e hz).2⟩)
      (fun q ht => (back q ht).mono reachB_grown) fun q ht fr => (left q ht fr).mono reachB_grown))
    have near := near e hz
    have pad : (Tx.padding (value g cd e len)).length = (32 - value g cd e len % 32) % 32 := List.length_replicate ..
    rw [List.length_append,List.length_append,bytesAt_length,pad]
    omega
  | .raw off len stop' p,fs,stop,B,s,turn,z,out,k,h,fit,last,back,left => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨⟨room,near⟩,u,⟨t,ht,hu⟩,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    have near := fun e hz => (fit e hz).1 _ (mem_of near)
    refine way.go ht (putRaw_ok v gw lw hu (fun e hz => ?_)
      (run_ok v gw lw way p _ _ _ _ _ _ out k h (inside_grown (n := 2^160) gw fit fun e hz => ?_)
      (fun none _ _ _ _ _ hf le => last none _ _ _ _ _ hf fun e hz => ⟨(le e hz).1,reachB_grown e (le e hz).2⟩)
      (fun q ht => (back q ht).mono reachB_grown) fun q ht fr => (left q ht fr).mono reachB_grown))
    · have := (fit e hz).2.1
      have := near e hz
      have big : 2^241 + 2^160 < W := by decide
      omega
    · have := near e hz
      rw [List.length_append,bytesAt_length]
      omega
  | .part n x y stop' p,fs,stop,B,s,turn,z,out,k,h,fit,last,back,left => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨room,u,⟨t,ht,hu⟩,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    have few : n ≤ 32 := by
      unfold putPart at hu
      dsimp only at hu
      split at hu <;> try contradiction
      rename_i ok
      exact Nat.le_of_lt ok.1.2
    refine way.go ht (putPart_ok v gw lw hu (fun e hz => ?_) (run_ok v gw lw way p _ _ _ _ _ _ out k h
      (inside_grown (n := 32) gw fit fun e _ => by rw [List.length_append,bytesOf_length]; exact Nat.add_le_add_left few _)
      (fun none _ _ _ _ _ hf le => last none _ _ _ _ _ hf fun e hz => ⟨(le e hz).1,reachB_grown e (le e hz).2⟩)
      (fun q ht => (back q ht).mono reachB_grown) fun q ht fr => (left q ht fr).mono reachB_grown))
    have := (fit e hz).2.1
    have big : 2^241 + 32 < W := by decide
    omega
  | .reply full len last' stop' p,fs,stop,B,s,turn,z,out,k,h,fit,last,back,left => by
    simp only [Grow.check,Option.any_eq_true,Option.bind_eq_some_iff,Bool.and_eq_true] at h
    obtain ⟨⟨room,near⟩,u,⟨t,ht,hu⟩,h⟩ := h
    have room := Nat.le_of_ble_eq_true room
    have near := fun e hz => (fit e hz).1 _ (mem_of near)
    have less := fun e (h : z e ∧ value g cd e len ≤ ex.ret.length) => h.1
    have up := fun e (r : ReachB p.binds (Grown (fun e => z e ∧ value g cd e len ≤ ex.ret.length) _) e) =>
      reachB_le (fun _ h => h) less e (reachB_grown (f := fun e => contents e ++ Replied full (value g cd e len) ex.ret) e r)
    refine way.go ht (putReply_ok v gw lw hu near (fun e hz => Nat.lt_of_lt_of_le (fit e hz).2.1 room)
      (run_ok v gw lw way p _ _ _ _ _ _ out k h (inside_grown (n := 2^160+32) gw (fun e h => fit e h.1) fun e hz => ?_)
      (fun none _ _ _ _ _ hf le => last none _ _ _ _ _ hf fun e hz => ⟨(le e hz).1,up e (le e hz).2⟩)
      (fun q ht => (back q ht).mono up) fun q ht fr => (left q ht fr).mono up))
    have near := near e hz.1
    have one : (replied (value g cd e len) ex.ret).length ≤ value g cd e len := by
      rw [replied,List.length_map,List.length_take]; exact Nat.min_le_left _ _
    have pad : (cond full (Tx.padding (value g cd e len)) []).length ≤ 32 := by
      cases full
      · exact Nat.zero_le _
      · exact Nat.le_trans (Nat.le_of_eq (List.length_replicate ..)) (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
    rw [List.length_append,Replied,List.length_append]
    omega
  | .loop h at_ last' body rest,fs,stop,B,s,turn,z,out,k,c,fit,last,back,_ => by
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq] at c
    obtain ⟨⟨⟨none,room⟩,few⟩,t,ht,j,_,⟨⟨⟨ok,pace⟩,ts⟩,mem⟩,u,hu,⟨a,b⟩,hf,hb,hr⟩ := c
    have room := Nat.le_of_ble_eq_true room
    refine way.go ht (loop_open v ok pace ⟨ts,mem,lw⟩ rfl (fun e hz => (fit e hz).1 _ (mem_of few)) room
      (fun e hz => (fit e hz).2.1) (fun z k ha hb => way.go hu (fork_open v hf ha hb)) (fun z' o' k' bnd off on => ?_) ?_)
    · refine run_ok v gw lw way body _ _ _ _ _ _ o' k' hb (fun e hz => ⟨.nil,(bnd e hz).2.1,(bnd e hz).1⟩) nofun ?_ ?_
      · rintro _ ⟨⟩
        exact on
      · rintro _ ⟨⟩
        exact off
    · have up := reachB_reachB (xs := h.ids) (ys := rest.binds) (zs := h.ids ++ rest.binds) (z := z)
        (fun _ h => List.mem_append_left _ h) fun _ h => List.mem_append_right _ h
      have up := fun e (r : ReachB rest.binds (fun e => ReachB h.ids z e ∧ base + (contents e).length < B + 2^165) e) =>
        up e (reachB_le (fun _ h => h) (fun _ h => h.1) e r)
      refine run_ok v gw lw way rest _ _ _ _ _ _ out k hr ?_
        (fun _ _ _ _ _ _ hf le => last none _ _ _ _ _ hf fun e hz => ⟨(le e hz).1,up e (le e hz).2⟩) nofun nofun
      rintro e ⟨⟨a,bs,ha,s⟩,lt⟩
      refine ⟨kept_ok (low_fill gw (fit a ha).1) s,lt,?_⟩
      obtain ⟨f,rfl,_⟩ := s
      rfl
  | .next js ys,fs,stop,B,s,turn,z,out,k,h,fit,_,back,_ => by
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨q,rfl,here,t,ht,h⟩ := h
    cases Nat.eq_of_beq_eq_true here
    refine way.go ht (ends_open v h ((back _ rfl).mono fun e r => ?_))
    obtain ⟨a,ha,s⟩ := r
    exact reachB_reach (xs := js) (ys := []) (fun _ h => h) (by simp) e
      (reachB_self _ e ⟨a,ha,s⟩ (by obtain ⟨f,rfl,_⟩ := s; exact (fit a ha).2.2))
  | .leave js ys,fs,stop,B,s,turn,z,out,k,h,fit,_,_,left => by
    simp only [Grow.check,Option.any_eq_true,Bool.and_eq_true] at h
    obtain ⟨q,rfl,⟨free,here⟩,t,ht,h⟩ := h
    cases Nat.eq_of_beq_eq_true here
    refine way.go ht (ends_open v h ((left _ rfl free).mono fun e r => ?_))
    obtain ⟨a,ha,s⟩ := r
    exact reachB_reach (xs := js) (ys := []) (fun _ h => h) (by simp) e
      (reachB_self _ e ⟨a,ha,s⟩ (by obtain ⟨f,rfl,_⟩ := s; exact (fit a ha).2.2))

theorem Grow.check_ok {g w code base o fin cd ex} (v : Valid g w) (gw : g.all wordy = true) (lw : w.low.all wordy = true)
    (way : Way.Ok o g w base code cd ex) (p : Grow) (fs stop B s) (turn : Option Turn) (z : Kernel.Env → Prop) (k)
    (h : Grow.check g w code base o fin p fs stop B s turn = true) (fit : ∀ e, z e → Inside g cd base fs B e)
    (last : turn = none → ∀ fs stop size t z', fin fs stop size t = true → (∀ e, z' e → Low g cd e fs ∧ ReachB p.binds z e) →
      Going g w base stop code cd ex t z' k) (outer : ∀ q, turn ≠ some q) :
    Going g w base stop code cd ex s z (p.eval (value g cd) cd ex k) :=
  p.run_ok v gw lw way fs stop B s turn z _ k h fit last (fun q t => (outer q t).elim) fun q t => (outer q t).elim

end Tarn.Tx.DAG

/-- info: 'Tarn.Tx.DAG.Grow.check_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.Grow.check_ok

/-- info: 'Tarn.Tx.DAG.Out.check_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.DAG.Out.check_ok
