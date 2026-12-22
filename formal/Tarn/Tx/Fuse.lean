/- Storage reads that repeat what is known, and storage writes that the
   next write covers, are left out of an entry before it is lowered. The
   pass goes from Flow to Flow over the same nodes, and `fuse_eval` proves
   that no run changes: the checker and the rules below it see only the
   entry that comes out.

   A read becomes an alias where the same key was read or written before
   and nothing between could change it. What is known ends at a call, a
   creation, a join and a loop. A write goes away only where the next write
   of its key follows with nothing between but aliases, arguments, other
   writes and reads of something else. Two keys are one where their nodes
   have the same form; they differ only where both are constants. -/
import Tarn.Tx.Flow

namespace Tarn.Tx.DAG
open Kernel

private def all2 (p : Nat → Nat → Bool) : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => p x y && all2 p xs ys
  | _,_ => false

/-- Two lists of operands, of nodes `x` and `y`, alike in every place. -/
private def alike (p : Nat → Nat → Bool) (x y : Nat) (xs ys : List Nat) : Bool :=
  allBelowB x xs && allBelowB y ys && all2 p xs ys

/-- Nodes `x` and `y` are one value by their form. -/
def twin (c : Ctx) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | n+1,x,y => Nat.beq x y || match c.node x,c.node y with
    | some (.num a),some (.num b) | some (.word a),some (.word b) => Nat.beq a b
    | some (.read a),some (.read b) => alike (twin c n) x y [a] [b]
    | some (.op o xs),some (.op o' ys) => decide (o = o') && alike (twin c n) x y xs ys
    | some (.keccak xs),some (.keccak ys) => alike (twin c n) x y xs ys
    | some (.hash xs cs),some (.hash ys ds) => decide (cs = ds) && alike (twin c n) x y xs ys
    | _,_ => false

/-- Two constants that differ. -/
def apart (c : Ctx) (x y : Nat) : Bool :=
  match c.node x,c.node y with
  | some (.num a),some (.num b) => !Nat.beq a b
  | _,_ => false

/-- Every bound word is read by the node of its own number, so a node does
    not depend on the words after it. -/
def named : Nat → Nodes → Bool
  | _,[] => true
  | i,nd::g => (match nd with
    | .wvar k => Nat.beq k i
    | .var _ | .pick .. => false
    | _ => true) && named (i+1) g

/-- Transient or not, a key and the node of what is there. -/
abbrev Known := List (Bool × Nat × Nat)

def Known.keep (j : Nat) (ks : Known) : Known := ks.filter fun k => Nat.blt k.2.1 j && Nat.blt k.2.2 j

def Known.find (c : Ctx) (n : Nat) (t : Bool) (x : Nat) : Known → Option Nat
  | [] => none
  | k::ks => if k.1 == t && twin c n k.2.1 x then some k.2.2 else Known.find c n t x ks

/-- What a write leaves known. -/
def Known.set (c : Ctx) (t : Bool) (x y : Nat) (ks : Known) : Known :=
  (t,x,y) :: ks.filter fun k => k.1 != t || apart c k.2.1 x

/-- The store and the key that a read is of. -/
def Read.store : Read → Option (Bool × Nat)
  | .slot x => some (false,x)
  | .temp x => some (true,x)
  | _ => none

def forward (c : Ctx) (n : Nat) : Known → Flow → Flow
  | ks,.read q j p => match q.store with
    | none => .read q j (forward c n (ks.keep j) p)
    | some (t,x) => match ks.find c n t x with
      | some y => .alias y j (forward c n (ks.keep j) p)
      | none => .read q j (forward c n
          (if Nat.blt x j && decide (c.node j = some (.wvar j)) then (t,x,j) :: ks.keep j else ks.keep j) p)
  | ks,.write t x y p => .write t x y (forward c n (ks.set c t x y) p)
  | ks,.alias y j p => .alias y j (forward c n (ks.keep j) p)
  | ks,.arg i j p => .arg i j (forward c n (ks.keep j) p)
  | ks,.log d ts p => .log d ts (forward c n ks p)
  | ks,.require i d p => .require i d (forward c n ks p)
  | ks,.method p => .method (forward c n ks p)
  | ks,.choose i a b => .choose i (forward c n ks a) (forward c n ks b)
  | ks,.branch i a b p => .branch i (forward c n ks a) (forward c n ks b) (forward c n [] p)
  | _,.loop h a p => .loop h (forward c n [] a) (forward c n [] p)
  | _,.recover xs j p => .recover xs j (forward c n [] p)
  | _,.ask q x j p => .ask q x j (forward c n [] p)
  | _,.look q j p => .look q j (forward c n [] p)
  | _,.code a off js p => .code a off js (forward c n [] p)
  | _,.create a salt x j p => .create a salt x j (forward c n [] p)
  | _,.reply off j p => .reply off j (forward c n [] p)
  | _,p => p

/-- A read of something other than store `t`. -/
def Read.other (t : Bool) (q : Read) : Bool :=
  match q.store with
  | some (t',_) => t' != t
  | none => true

/-- The key at node `x` of store `t` is written again before a read of
    that store or a way out. -/
def covered (c : Ctx) (n : Nat) (t : Bool) (x : Nat) : Flow → Bool
  | .alias _ j p | .arg _ j p => Nat.blt x j && covered c n t x p
  | .read q j p => q.other t && Nat.blt x j && covered c n t x p
  | .write t' x' _ p => (t' == t && twin c n x x') || covered c n t x p
  | _ => false

def prune (c : Ctx) (n : Nat) : Flow → Flow
  | .write t x y p => if covered c n t x p then prune c n p else .write t x y (prune c n p)
  | .read q j p => .read q j (prune c n p)
  | .alias y j p => .alias y j (prune c n p)
  | .arg i j p => .arg i j (prune c n p)
  | .log d ts p => .log d ts (prune c n p)
  | .require i d p => .require i d (prune c n p)
  | .method p => .method (prune c n p)
  | .choose i a b => .choose i (prune c n a) (prune c n b)
  | .branch i a b p => .branch i (prune c n a) (prune c n b) (prune c n p)
  | .loop h a p => .loop h (prune c n a) (prune c n p)
  | .recover xs j p => .recover xs j (prune c n p)
  | .ask q x j p => .ask q x j (prune c n p)
  | .look q j p => .look q j (prune c n p)
  | .code a off js p => .code a off js (prune c n p)
  | .create a salt x j p => .create a salt x j (prune c n p)
  | .reply off j p => .reply off j (prune c n p)
  | p => p

/-- Whether the numbers of the words are what the proof goes by. -/
def Entry.plain (a : Entry) : Bool :=
  Kernel.graphOk a.nodes (index a.nodes) a.nodes.length && named 0 a.nodes

def Entry.fuse (a : Entry) : Entry :=
  let c := bare a.nodes
  let n := a.nodes.length
  cond a.plain ⟨a.nodes,prune c n (forward c n [] a.body)⟩ a

theorem fuse_nodes (a : Entry) : a.fuse.nodes = a.nodes := by
  unfold Entry.fuse; cases a.plain <;> rfl

theorem fuse_of_body {a : Entry} {p : Flow} (h : p = a.fuse.body) : (⟨a.nodes,p⟩ : Entry) = a.fuse := by
  subst h
  have := fuse_nodes a
  cases h : a.fuse
  simp_all

/-! ### No run changes -/

variable {g : Nodes} {c : Ctx} {cd : TxCall} {ex : Extra}

private theorem all2_map {p : Nat → Nat → Bool} {f : Nat → Nat} (h : ∀ x y, p x y = true → f x = f y) :
    ∀ xs ys, all2 p xs ys = true → xs.map f = ys.map f
  | [],[],_ => rfl
  | x::xs,y::ys,e => by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    rw [List.map_cons,List.map_cons,h x y a,all2_map h xs ys b]
  | [],_::_,e | _::_,[],e => by cases e

private theorem alike_ok {p : Nat → Nat → Bool} {f : Nat → Nat} (h : ∀ x y, p x y = true → f x = f y) {x y xs ys}
    (e : alike p x y xs ys = true) : allBelow x xs ∧ allBelow y ys ∧ xs.map f = ys.map f := by
  simp only [alike,Bool.and_eq_true] at e
  exact ⟨allBelowB_sound _ e.1.1,allBelowB_sound _ e.1.2,all2_map h xs ys e.2⟩

theorem twin_ok (hc : CtxOk g c) (e : Kernel.Env) : ∀ n x y, twin c n x y = true → value g cd e x = value g cd e y
  | 0,_,_,h => by cases h
  | n+1,x,y,h => by
    rw [twin,Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.eq_of_beq_eq_true h]
    have ih := twin_ok hc e n
    unfold value at ih ⊢
    split at h
    · rename_i a b ha hb
      rw [Kernel.den_num _ _ _ _ _ (ctx_node hc ha),Kernel.den_num _ _ _ _ _ (ctx_node hc hb),Nat.eq_of_beq_eq_true h]
    · rename_i a b ha hb
      rw [Kernel.den_word _ _ _ _ _ (ctx_node hc ha),Kernel.den_word _ _ _ _ _ (ctx_node hc hb),Nat.eq_of_beq_eq_true h]
    · rename_i a b ha hb
      obtain ⟨la,lb,eq⟩ := alike_ok ih h
      rw [Kernel.den_read _ _ _ _ _ (ctx_node hc ha) la.1,Kernel.den_read _ _ _ _ _ (ctx_node hc hb) lb.1]
      exact congrArg _ (List.cons.inj eq).1
    · rename_i o xs o' ys ha hb
      obtain ⟨op,h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨la,lb,eq⟩ := alike_ok ih h
      rw [Kernel.den_op _ _ _ _ _ (ctx_node hc ha) la,Kernel.den_op _ _ _ _ _ (ctx_node hc hb) lb,of_decide_eq_true op,eq]
    · rename_i xs ys ha hb
      obtain ⟨la,lb,eq⟩ := alike_ok ih h
      rw [Kernel.den_keccak _ _ _ _ _ (ctx_node hc ha) la,Kernel.den_keccak _ _ _ _ _ (ctx_node hc hb) lb,eq]
    · rename_i xs cs ys ds ha hb
      obtain ⟨cuts,h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨la,lb,eq⟩ := alike_ok ih h
      rw [Kernel.den_hash _ _ _ _ _ (ctx_node hc ha) la,Kernel.den_hash _ _ _ _ _ (ctx_node hc hb) lb,of_decide_eq_true cuts,eq]
    · cases h

theorem apart_ok (hc : CtxOk g c) (e : Kernel.Env) {x y} (h : apart c x y = true) : value g cd e x ≠ value g cd e y := by
  unfold apart at h
  split at h <;> try contradiction
  rename_i a b ha hb
  unfold value
  rw [Kernel.den_num _ _ _ _ _ (ctx_node hc ha),Kernel.den_num _ _ _ _ _ (ctx_node hc hb)]
  intro eq
  subst eq
  simp at h

private theorem named_avoids : ∀ (g : Nodes) i n j, named i g = true → i + n ≤ j → (g.take n).all (avoids [j]) = true
  | [],_,_,_,_,_ => by simp
  | _::_,_,0,_,_,_ => rfl
  | nd::g,i,n+1,j,h,lt => by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    rw [List.take_succ_cons,List.all_cons,named_avoids g (i+1) n j b (by omega),Bool.and_true]
    cases nd <;> first | contradiction | rfl | skip
    have := Nat.eq_of_beq_eq_true a
    simp only [avoids,elem,Bool.not_eq_true']
    split <;> first | rfl | (simp_all; omega) | omega

/-- A node keeps its value when a later word is bound. -/
theorem value_bind (hn : named 0 g = true) {x j} (lt : x < j) (e : Kernel.Env) (a : Nat) :
    value g cd (bindWord e j a) x = value g cd e x :=
  steady (named_avoids g 0 j j hn (by omega)) lt (same_bind e j a)

/-- The word at a key of one of the two stores. -/
def held (t : Bool) (s : Own) (k : Nat) : Nat := if t then s.temp k else s.slot k

def Holds (g : Nodes) (cd : TxCall) (e : Kernel.Env) (s : Own) (ks : Known) : Prop :=
  ∀ k ∈ ks, held k.1 s (value g cd e k.2.1) % W = value g cd e k.2.2 % W

theorem Holds.keep (hn : named 0 g = true) {e s ks} (h : Holds g cd e s ks) (j a : Nat) :
    Holds g cd (bindWord e j a) s (ks.keep j) := by
  intro k mem
  obtain ⟨mem,lt⟩ := List.mem_filter.mp mem
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp lt
  rw [value_bind hn (Nat.blt_eq.mp l),value_bind hn (Nat.blt_eq.mp r)]
  exact h k mem

theorem held_update (t t' : Bool) (s : Own) (x y k : Nat) :
    held t (update t' s x y) k = if t = t' ∧ k = x then y else held t s k := by
  cases t <;> cases t' <;> simp [held,update,Own.sstore,Own.tstore,Own.slot,Own.temp,put]

theorem Holds.set (hc : CtxOk g c) {e s ks} (h : Holds g cd e s ks) (t : Bool) (x y : Nat) :
    Holds g cd e (update t s (value g cd e x) (value g cd e y)) (ks.set c t x y) := by
  intro k mem
  rcases List.mem_cons.mp mem with rfl | mem
  · rw [held_update]; simp
  obtain ⟨mem,ne⟩ := List.mem_filter.mp mem
  rw [held_update,ite_eq_right]
  · exact h k mem
  rintro ⟨eq,same⟩
  rcases Bool.or_eq_true_iff.mp ne with ne | ne
  · simp [eq] at ne
  · exact apart_ok hc e ne same

theorem Holds.find (hc : CtxOk g c) {e s t x y n} : ∀ {ks : Known}, Holds g cd e s ks → ks.find c n t x = some y →
    held t s (value g cd e x) % W = value g cd e y % W
  | [],_,h => by cases h
  | k::ks,hs,h => by
    rw [Known.find] at h
    split at h
    · rename_i ok
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      cases h
      rw [← twin_ok hc e _ _ _ b,← eq_of_beq a]
      exact hs k List.mem_cons_self
    · exact Holds.find hc (fun k m => hs k (List.mem_cons_of_mem _ m)) h

theorem store_get {q : Read} {t x} (h : q.store = some (t,x)) (s : Own) (v : Nat → Nat) :
    q.get cd s ex v = held t s (v x) % W := by
  cases q <;> cases h <;> rfl

private theorem holds_nil {e s} : Holds g cd e s [] := by intro _ h; cases h

theorem forward_eval (hc : CtxOk g c) (hn : named 0 g = true) (n) :
    ∀ (p : Flow) (ex : Extra) ks (k : Tail) e s, Holds g cd e s ks → (forward c n ks p).run g cd ex k e s = p.run g cd ex k e s := by
  intro p
  have none {p : Flow} (ih : ∀ (ex : Extra) ks (k : Tail) e s, Holds g cd e s ks →
      (forward c n ks p).run g cd ex k e s = p.run g cd ex k e s) (ex) (k : Tail) :
      (forward c n [] p).run g cd ex k = p.run g cd ex k := funext fun e => funext fun s => ih ex [] k e s holds_nil
  unfold Flow.run at none ⊢
  induction p with
  | read q j p ih =>
    intro ex ks k e s h
    rw [forward]
    split
    · simp only [Flow.eval]; exact ih _ _ _ _ _ (h.keep hn _ _)
    rename_i t x eq
    split
    · rename_i y found
      simp only [Flow.eval]
      rw [store_get eq,h.find hc found]
      exact ih _ _ _ _ _ (h.keep hn _ _)
    · simp only [Flow.eval]
      refine ih _ _ _ _ _ ?_
      split
      · rename_i ok
        obtain ⟨lt,node⟩ := Bool.and_eq_true_iff.mp ok
        intro r mem
        rcases List.mem_cons.mp mem with rfl | mem
        · rw [value_bind hn (Nat.blt_eq.mp lt),store_get eq]
          rw [show value g cd (bindWord e j _) j = _ from
            Kernel.den_wvar _ _ _ _ _ (ctx_node hc (of_decide_eq_true node))]
          simp [bindWord,put]
        · exact h.keep hn _ _ r mem
      · exact h.keep hn _ _
  | write t x y p ih =>
    intro ex ks k e s h
    simp only [forward,Flow.eval]
    split
    · rfl
    · exact ih _ _ _ _ _ (h.set hc t x y)
  | log d ts p ih =>
    intro ex ks k e s h
    simp only [forward,Flow.eval]
    split
    · rfl
    · exact ih _ _ _ _ _ h
  | alias y j p ih | arg i j p ih =>
    intro ex ks k e s h
    simp only [forward,Flow.eval]
    exact ih _ _ _ _ _ (h.keep hn _ _)
  | require i d p ih =>
    intro ex ks k e s h
    simp only [forward,Flow.eval]
    rw [ih _ _ _ _ _ h]
  | method p ih =>
    intro ex ks k e s h
    simp only [forward,Flow.eval]
    exact ih _ _ _ _ _ h
  | choose i a b iha ihb =>
    intro ex ks k e s h
    simp only [forward,Flow.eval]
    rw [iha _ _ _ _ _ h,ihb _ _ _ _ _ h]
  | branch i a b p iha ihb ihp =>
    intro ex ks k e s h
    simp only [forward,Flow.eval]
    rw [none ihp,iha _ _ _ _ _ h,ihb _ _ _ _ _ h]
  | loop h a p iha ihp =>
    intro ex ks k e s _
    simp only [forward,Flow.eval]
    rw [none ihp,funext fun k => none iha ex k]
  | recover xs j p ih | ask q x j p ih | look q j p ih | code a off js p ih | create a salt x j p ih | reply off j p ih =>
    intro ex ks k e s _
    simp only [forward,Flow.eval,none ih]
  | _ => intros; rfl

private theorem update_twice (t : Bool) (s : Own) (k a b : Nat) : update t (update t s k a) k b = update t s k b := by
  have (f : Nat → Nat) : put (put f k a) k b = put f k b := by
    funext q; simp only [put]; split <;> rfl
  cases t <;> simp [update,Own.sstore,Own.tstore,Own.slot,Own.temp,this]

private theorem update_swap (t t' : Bool) (s : Own) (k a k' b : Nat) (h : ¬ (t = t' ∧ k = k')) :
    update t' (update t s k a) k' b = update t (update t' s k' b) k a := by
  have (f : Nat → Nat) (ne : k ≠ k') : put (put f k a) k' b = put (put f k' b) k a := by
    funext q; simp only [put]; split <;> split <;> first | rfl | (subst_vars; contradiction)
  cases t <;> cases t' <;> simp_all [update,Own.sstore,Own.tstore,Own.slot,Own.temp]

private theorem other_get {q : Read} {t} (h : q.other t = true) (s : Own) (k a : Nat) (v : Nat → Nat) :
    q.get cd (update t s k a) ex v = q.get cd s ex v := by
  cases q <;> cases t <;> first | rfl | cases h

/-- A covered write leaves no trace. -/
theorem covered_eval (hc : CtxOk g c) (hn : named 0 g = true) (n t x) (ex : Extra) (k : Tail) :
    ∀ (p : Flow) e s a, covered c n t x p = true →
      p.run g cd ex k e (update t s (value g cd e x) a) = p.run g cd ex k e s := by
  unfold Flow.run
  intro p
  induction p with
  | alias y j p ih | arg i j p ih =>
    intro e s a h
    obtain ⟨lt,h⟩ := Bool.and_eq_true_iff.mp h
    simp only [Flow.eval]
    refine Eq.trans ?_ (ih (bindWord e j _) s a h)
    rw [value_bind hn (Nat.blt_eq.mp lt)]
  | read q j p ih =>
    intro e s a h
    simp only [covered,Bool.and_eq_true] at h
    simp only [Flow.eval,other_get h.1.1]
    have := ih (bindWord e j (q.get cd s ex (value g cd e))) s a h.2
    rwa [value_bind hn (Nat.blt_eq.mp h.1.2)] at this
  | write t' x' y p ih =>
    intro e s a h
    simp only [Flow.eval]
    split
    · rfl
    by_cases same : t = t' ∧ value g cd e x = value g cd e x'
    · rw [same.2,same.1,update_twice]
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      exact absurd ⟨(eq_of_beq a).symm,twin_ok hc e _ _ _ b⟩ same
    · rw [update_swap _ _ _ _ _ _ _ same]; exact ih e _ a h
  | _ => intro e s a h; cases h

/-- What a covered write is followed by halts in a static frame too. -/
theorem covered_static {n t x} (st : cd.static = true) (ex : Extra) (k : Tail) :
    ∀ (p : Flow) e s, covered c n t x p = true → p.run g cd ex k e s = .halts := by
  unfold Flow.run
  intro p
  induction p with
  | alias y j p ih | arg i j p ih => intro e s h; exact ih _ _ (Bool.and_eq_true_iff.mp h).2
  | read q j p ih => intro e s h; exact ih _ _ (Bool.and_eq_true_iff.mp h).2
  | write t' x' y p ih => intro e s h; simp only [Flow.eval,st,ite_true]
  | _ => intro e s h; cases h

theorem prune_eval (hc : CtxOk g c) (hn : named 0 g = true) (n) :
    ∀ (p : Flow) (ex : Extra) (k : Tail), (prune c n p).run g cd ex k = p.run g cd ex k := by
  intro p
  have gone := @covered_eval g c cd hc hn n
  have static := @covered_static g c cd n
  unfold Flow.run at gone static ⊢
  induction p with
  | write t x y p ih =>
    intro ex k
    rw [prune]
    split
    · rename_i h
      rw [ih]
      funext e s
      simp only [Flow.eval]
      split
      · rename_i st; exact static st ex k p e s h
      · exact (gone t x ex k p e s _ h).symm
    · funext e s; simp only [Flow.eval,ih]
  | choose i a b iha ihb => intro ex k; funext e s; simp only [prune,Flow.eval,iha,ihb]
  | branch i a b p iha ihb ihp => intro ex k; funext e s; simp only [prune,Flow.eval,iha,ihb,ihp]
  | loop h a p iha ihp => intro ex k; simp only [prune,Flow.eval,ihp,funext fun k => iha ex k]
  | method p ih => intro ex k; simp only [prune,Flow.eval,ih]
  | read q j p ih | alias y j p ih | arg i j p ih | log d ts p ih | require i d p ih | recover xs j p ih
  | ask q x j p ih | look q j p ih | code a off js p ih | create a salt x j p ih | reply off j p ih =>
    intro ex k; funext e s; simp only [prune,Flow.eval,ih]
  | _ => intros; rfl

/-- The entry that is lowered runs as the one that was read. -/
theorem fuse_eval (a : Entry) (image args : List Nat) : a.fuse.runWith image args = a.runWith image args := by
  unfold Entry.fuse
  cases h : a.plain
  · rfl
  · obtain ⟨ok,hn⟩ := Bool.and_eq_true_iff.mp h
    have hc : CtxOk a.nodes (bare a.nodes) := ⟨ok,rfl⟩
    funext cd s
    simp only [Bool.cond_true]
    unfold Entry.runWith
    rw [prune_eval hc hn]
    exact forward_eval hc hn _ _ _ _ _ _ _ holds_nil

end Tarn.Tx.DAG
