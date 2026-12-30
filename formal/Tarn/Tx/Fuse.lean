/- Storage reads that repeat what is known, and storage writes that the
   next write covers, are left out of an entry before it is lowered. The
   pass goes from Flow to Flow over the same nodes, and `fuse_eval` proves
   that no run changes: the checker and the rules below it see only the
   entry that comes out.

   A read becomes an alias where the same key was read or written before
   and nothing between could change it. What is known ends at a creation and
   at a call that may write, and goes on after a STATICCALL, a precompile
   and what is read of accounts and replies. A join keeps what both arms
   leave known, and a loop what no turn can change, where a turn calls
   nobody. A write goes away only where the next write of its key follows
   with nothing between but aliases, arguments, logs, other writes and reads
   of something else, and checks where the frame is known to be no static
   one: a static frame halts at the write and would revert at the check. No
   question may stand between, a STATICCALL neither: whoever answers sees
   what is written by then. Two keys are one where their nodes have the same
   form. They differ only where both are constants, or one word and two
   constants added to it, as fields of one struct are. -/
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

/-- A node as another one and a constant that is added to it. -/
def offset (c : Ctx) (x : Nat) : Nat × Nat :=
  match c.node x with
  | some (.op .add [a,b]) => match c.node b,c.node a with
    | some (.num k),_ => cond (allBelowB x [a,b]) (a,k) (x,0)
    | _,some (.num k) => cond (allBelowB x [a,b]) (b,k) (x,0)
    | _,_ => (x,0)
  | _ => (x,0)

/-- One word with two constants added that differ. -/
def shifted (c : Ctx) (p q : Nat × Nat) : Bool := !Nat.beq (p.2 % W) (q.2 % W) && twin c 8 p.1 q.1

/-- Two constants that differ, or one word with two of them added. -/
def apart (c : Ctx) (x y : Nat) : Bool :=
  match c.node x,c.node y with
  | some (.num a),some (.num b) => !Nat.beq a b
  | _,_ => shifted c (offset c x) (offset c y)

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

/-- What is left where several words are bound. -/
def Known.keeps (js : List Nat) (ks : Known) : Known := js.foldl (fun ks j => ks.keep j) ks

/-- What a call leaves known, whose status becomes word `j`. Only a static
    one cannot come back and write. -/
def Known.ask (q : Ask) (j : Nat) (ks : Known) : Known :=
  match q with
  | .static .. => ks.keep j
  | .call .. | .callcode .. | .delegate .. => []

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

/-- What a read into word `j` leaves known. -/
def Known.read (c : Ctx) (q : Read) (j : Nat) (ks : Known) : Known :=
  match q.store with
  | some (t,x) => if Nat.blt x j && decide (c.node j = some (.wvar j)) then (t,x,j) :: ks.keep j else ks.keep j
  | none => ks.keep j

/-- What both of two paths leave known. A path that ends has no say. -/
def Known.meet (c : Ctx) (n : Nat) : Option Known → Option Known → Option Known
  | none,b => b
  | a,none => a
  | some a,some b => some (a.filter fun k => b.any fun l =>
      k.1 == l.1 && twin c n k.2.1 l.2.1 && twin c n k.2.2 l.2.2)

/-- A turn that calls nobody, writes no key that may be `k` and binds no
    word below `m`. -/
def spares (c : Ctx) (m : Nat) (k : Bool × Nat × Nat) : Flow → Bool
  | .read _ j p | .arg _ j p | .alias _ j p => Nat.ble m j && spares c m k p
  | .write t x _ p => (k.1 != t || apart c k.2.1 x) && spares c m k p
  | .log _ _ p | .require _ _ p | .method p => spares c m k p
  | .choose _ a b => spares c m k a && spares c m k b
  | .branch _ a b p => spares c m k a && spares c m k b && spares c m k p
  | .loop h a p => h.ids.all (Nat.ble m) && spares c m k a && spares c m k p
  | .next js _ => js.all (Nat.ble m)
  | .closed .. | .ask .. | .look .. | .code .. | .create .. | .reply .. | .built .. => false
  | _ => true

/-- What holds in every turn of a loop and after the last. -/
def Known.turns (c : Ctx) (h : Head) (body : Flow) (ks : Known) : Known :=
  let m := h.js.foldl min h.i
  if h.ids.all (Nat.ble m) then (ks.keep m).filter (spares c m · body) else []

/-- What a flow leaves known where it goes on, if it does. -/
def after (c : Ctx) (n : Nat) : Known → Flow → Option Known
  | ks,.read q j p => after c n (ks.read c q j) p
  | ks,.write t x y p => after c n (ks.set c t x y) p
  | ks,.alias _ j p | ks,.arg _ j p | ks,.closed _ _ j p | ks,.look _ j p | ks,.reply _ j p => after c n (ks.keep j) p
  | ks,.code _ _ js p => after c n (ks.keeps js) p
  | ks,.ask q _ j p => after c n (ks.ask q j) p
  | ks,.log _ _ p | ks,.require _ _ p | ks,.method p => after c n ks p
  | ks,.choose _ a b => Known.meet c n (after c n ks a) (after c n ks b)
  | ks,.branch _ a b p => (Known.meet c n (after c n ks a) (after c n ks b)).bind (after c n · p)
  | ks,.loop h a p => after c n (ks.turns c h a) p
  | _,.create _ _ _ _ p | _,.built _ _ _ _ _ p => after c n [] p
  | ks,.pass => some ks
  | _,.next _ _ => some []
  | _,_ => none

def forward (c : Ctx) (n : Nat) : Known → Flow → Flow
  | ks,.read q j p => match q.store.bind fun (t,x) => ks.find c n t x with
    | some y => .alias y j (forward c n (ks.keep j) p)
    | none => .read q j (forward c n (ks.read c q j) p)
  | ks,.write t x y p => .write t x y (forward c n (ks.set c t x y) p)
  | ks,.alias y j p => .alias y j (forward c n (ks.keep j) p)
  | ks,.arg i j p => .arg i j (forward c n (ks.keep j) p)
  | ks,.log d ts p => .log d ts (forward c n ks p)
  | ks,.require i d p => .require i d (forward c n ks p)
  | ks,.method p => .method (forward c n ks p)
  | ks,.choose i a b => .choose i (forward c n ks a) (forward c n ks b)
  | ks,.branch i a b p => .branch i (forward c n ks a) (forward c n ks b)
      (forward c n ((Known.meet c n (after c n ks a) (after c n ks b)).getD []) p)
  | ks,.loop h a p => .loop h (forward c n (ks.turns c h a) a) (forward c n (ks.turns c h a) p)
  | ks,.closed pc xs j p => .closed pc xs j (forward c n (ks.keep j) p)
  | ks,.ask q x j p => .ask q x j (forward c n (ks.ask q j) p)
  | ks,.look q j p => .look q j (forward c n (ks.keep j) p)
  | ks,.code a off js p => .code a off js (forward c n (ks.keeps js) p)
  | _,.create a salt x j p => .create a salt x j (forward c n [] p)
  | _,.built b i s l o p => .built b i s l o (forward c n [] p)
  | ks,.reply off j p => .reply off j (forward c n (ks.keep j) p)
  | _,p => p

/-- A read of something other than the key at node `x` of store `t`. -/
def Read.other (c : Ctx) (t : Bool) (x : Nat) (q : Read) : Bool :=
  match q.store with
  | some (t',y) => t' != t || apart c x y
  | none => true

/-- The key at node `x` of store `t` is written again before a read that may
    be of it or a way out. Only a frame that is `live`, so no static one,
    may meet a check on the way. After a write or a log it is. -/
def covered (c : Ctx) (n : Nat) (t : Bool) (x : Nat) : Bool → Flow → Bool
  | l,.alias _ j p | l,.arg _ j p => Nat.blt x j && covered c n t x l p
  | l,.read q j p => q.other c t x && Nat.blt x j && covered c n t x l p
  | _,.write t' x' _ p => (t' == t && twin c n x x') || covered c n t x true p
  | _,.log _ _ p => covered c n t x true p
  | l,.require _ _ p => l && covered c n t x l p
  | _,_ => false

/-- `live` says that a write or a log ran before, and stays. -/
def prune (c : Ctx) (n : Nat) : Bool → Flow → Flow
  | l,.write t x y p => if covered c n t x l p then prune c n l p else .write t x y (prune c n true p)
  | l,.read q j p => .read q j (prune c n l p)
  | l,.alias y j p => .alias y j (prune c n l p)
  | l,.arg i j p => .arg i j (prune c n l p)
  | _,.log d ts p => .log d ts (prune c n true p)
  | l,.require i d p => .require i d (prune c n l p)
  | l,.method p => .method (prune c n l p)
  | l,.choose i a b => .choose i (prune c n l a) (prune c n l b)
  | l,.branch i a b p => .branch i (prune c n l a) (prune c n l b) (prune c n l p)
  | l,.loop h a p => .loop h (prune c n l a) (prune c n l p)
  | l,.closed pc xs j p => .closed pc xs j (prune c n l p)
  | l,.ask q x j p => .ask q x j (prune c n l p)
  | l,.look q j p => .look q j (prune c n l p)
  | l,.code a off js p => .code a off js (prune c n l p)
  | l,.create a salt x j p => .create a salt x j (prune c n l p)
  | l,.reply off j p => .reply off j (prune c n l p)
  | l,.built b i s xs o p => .built b i s xs o (prune c n l p)
  | _,p => p

/-- Whether the numbers of the words are what the proof goes by. -/
def Entry.plain (a : Entry) : Bool :=
  Kernel.graphOk a.nodes (index a.nodes) a.nodes.length && named 0 a.nodes

def Entry.fuse (a : Entry) : Entry :=
  let c := bare a.nodes
  let n := a.nodes.length
  cond a.plain ⟨a.nodes,prune c n false (forward c n [] a.body)⟩ a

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

theorem offset_ok (hc : CtxOk g c) (e : Kernel.Env) (x : Nat) :
    value g cd e x % W = (value g cd e (offset c x).1 + (offset c x).2) % W := by
  unfold offset
  split
  · rename_i a b hx
    have sum (h : allBelowB x [a,b] = true) : value g cd e x = (value g cd e a + value g cd e b) % W :=
      Kernel.den_op _ _ _ _ _ (ctx_node hc hx) (allBelowB_sound _ h)
    have num {y k} (h : c.node y = some (.num k)) : value g cd e y = k :=
      Kernel.den_num _ _ _ _ _ (ctx_node hc h)
    split
    · rename_i k hb
      cases h : allBelowB x [a,b]
      · rfl
      · simp only [Bool.cond_true,sum h,num hb,Nat.mod_mod]
    · rename_i k ha _
      cases h : allBelowB x [a,b]
      · rfl
      · simp only [Bool.cond_true,sum h,num ha,Nat.mod_mod,Nat.add_comm]
    · rfl
  · rfl

theorem apart_ok (hc : CtxOk g c) (e : Kernel.Env) {x y} (h : apart c x y = true) : value g cd e x ≠ value g cd e y := by
  unfold apart at h
  split at h
  · rename_i a b ha hb
    unfold value
    rw [Kernel.den_num _ _ _ _ _ (ctx_node hc ha),Kernel.den_num _ _ _ _ _ (ctx_node hc hb)]
    intro eq
    subst eq
    simp at h
  · obtain ⟨ne,same⟩ := Bool.and_eq_true_iff.mp h
    intro eq
    have l := offset_ok (cd := cd) hc e x
    have r := offset_ok (cd := cd) hc e y
    rw [eq,r,twin_ok (cd := cd) hc e _ _ _ same] at l
    refine absurd ?_ (Nat.ne_of_beq_eq_false (Bool.not_eq_true' _ ▸ ne))
    unfold W at l ⊢
    omega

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
def storedCell (t : Bool) (s : Own) (k : Nat) : Nat := if t then s.temp k else s.slot k

def Holds (g : Nodes) (cd : TxCall) (e : Kernel.Env) (s : Own) (ks : Known) : Prop :=
  ∀ k ∈ ks, storedCell k.1 s (value g cd e k.2.1) % W = value g cd e k.2.2 % W

theorem Holds.keep (hn : named 0 g = true) {e s ks} (h : Holds g cd e s ks) (j a : Nat) :
    Holds g cd (bindWord e j a) s (ks.keep j) := by
  intro k mem
  obtain ⟨mem,lt⟩ := List.mem_filter.mp mem
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp lt
  rw [value_bind hn (Nat.blt_eq.mp l),value_bind hn (Nat.blt_eq.mp r)]
  exact h k mem

private theorem Holds.keeps (hn : named 0 g = true) {s} : ∀ (js xs : List Nat) {e ks}, Holds g cd e s ks →
    Holds g cd (assign e js xs) s (ks.keeps js)
  | [],_,_,_,h => h
  | j::js,[],e,ks,h => by
    have sub : ∀ (js : List Nat) (ks : Known), ∀ k ∈ ks.keeps js, k ∈ ks := by
      intro js
      induction js with
      | nil => exact fun _ _ h => h
      | cons j js ih => exact fun ks k h => (List.mem_filter.mp (ih _ k h)).1
    exact fun k mem => h k (sub _ _ k mem)
  | j::js,x::xs,_,_,h => Holds.keeps hn js xs (h.keep hn j x)

/-- Whatever is answered, what is known of the account after a call holds of
    what the call leaves. Going on the same after each answer is enough. -/
private theorem ask_same (hn : named 0 g = true) {e s} {ks : Known} (h : Holds g cd e s ks) (q : Ask) (j : Nat)
    (x : List Nat) (k k' : List Nat → Nat → Own → Run)
    (same : ∀ d a s', Holds g cd (bindWord e j a) s' (ks.ask q j) → k d a s' = k' d a s') :
    q.eval cd (value g cd e) s x k = q.eval cd (value g cd e) s x k' := by
  cases q with
  | static a gas =>
    simp only [Ask.eval]
    exact congrArg _ (funext fun r => same _ _ _ (h.keep hn j _))
  | _ =>
    have eq : k = k' := funext fun d => funext fun a => funext fun s' => same d a s' (by intro _ m; cases m)
    rw [eq]

theorem held_update (t t' : Bool) (s : Own) (x y k : Nat) :
    storedCell t (update t' s x y) k = if t = t' ∧ k = x then y else storedCell t s k := by
  cases t <;> cases t' <;> simp [storedCell,update,Own.sstore,Own.tstore,Own.slot,Own.temp,put]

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
    storedCell t s (value g cd e x) % W = value g cd e y % W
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
    q.get cd s ex v = storedCell t s (v x) % W := by
  cases q <;> cases h <;> rfl

private theorem holds_nil {e s} : Holds g cd e s [] := by intro _ h; cases h

theorem Holds.read (hc : CtxOk g c) (hn : named 0 g = true) {e s ks} (h : Holds g cd e s ks) (q : Read) (j : Nat) :
    Holds g cd (bindWord e j (q.get cd s ex (value g cd e))) s (ks.read c q j) := by
  unfold Known.read
  split
  · rename_i t x eq
    split
    · rename_i ok
      obtain ⟨lt,node⟩ := Bool.and_eq_true_iff.mp ok
      intro r mem
      rcases List.mem_cons.mp mem with rfl | mem
      · rw [value_bind hn (Nat.blt_eq.mp lt),store_get eq]
        rw [show value g cd (bindWord e j _) j = _ from
          Kernel.den_wvar _ _ _ _ _ (ctx_node hc (of_decide_eq_true node))]
        simp [bindWord_eq,put]
      · exact h.keep hn _ _ r mem
    · exact h.keep hn _ _
  · exact h.keep hn _ _

private theorem holds_meet (hc : CtxOk g c) {n e s} {a b : Option Known}
    (h : (∃ xs, a = some xs ∧ Holds g cd e s xs) ∨ (∃ xs, b = some xs ∧ Holds g cd e s xs)) :
    ∃ xs, Known.meet c n a b = some xs ∧ Holds g cd e s xs := by
  rcases a with _ | a <;> rcases b with _ | b
  · rcases h with ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> cases h
  · rcases h with ⟨_,h,_⟩ | ⟨_,⟨⟩,h⟩
    · cases h
    · exact ⟨_,rfl,h⟩
  · rcases h with ⟨_,⟨⟩,h⟩ | ⟨_,h,_⟩
    · exact ⟨_,rfl,h⟩
    · cases h
  · refine ⟨_,rfl,fun k mem => ?_⟩
    obtain ⟨mem,ok⟩ := List.mem_filter.mp mem
    rcases h with ⟨_,⟨⟩,h⟩ | ⟨_,⟨⟩,h⟩
    · exact h k mem
    · obtain ⟨l,inb,same⟩ := List.any_eq_true.mp ok
      simp only [Bool.and_eq_true] at same
      rw [twin_ok hc e _ _ _ same.1.2,twin_ok hc e _ _ _ same.2,eq_of_beq same.1.1]
      exact h l inb

/-! ### Turns -/

/-- Nodes below `m` are worth the same. -/
private def Below (g : Nodes) (cd : TxCall) (m : Nat) (e e' : Kernel.Env) : Prop :=
  ∀ x, x < m → value g cd e' x = value g cd e x

private theorem Below.bind (hn : named 0 g = true) {m e e'} (h : Below g cd m e e') {j} (le : m ≤ j) (a : Nat) :
    Below g cd m e (bindWord e' j a) := fun x lt => (value_bind hn (by omega) _ _).trans (h x lt)

private theorem Below.carry (hn : named 0 g = true) {m e} : ∀ {js : List Nat} {xs e'}, Below g cd m e e' →
    js.all (Nat.ble m) = true → Below g cd m e (carry e' js xs)
  | [],_,_,h,_ => h
  | j::js,xs,_,h,le => by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp le
    exact Below.carry (js := js) (e' := bindWord _ j _) hn (h.bind hn (Nat.ble_eq.mp a) _) b

private theorem Below.assign (hn : named 0 g = true) {m e} : ∀ {js : List Nat} {xs e'}, Below g cd m e e' →
    js.all (Nat.ble m) = true → Below g cd m e (assign e' js xs)
  | [],_,_,h,_ => h
  | _::_,[],_,h,_ => h
  | j::js,x::xs,_,h,le => by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp le
    exact Below.assign (js := js) (e' := bindWord _ j _) hn (h.bind hn (Nat.ble_eq.mp a) _) b

private theorem Below.env (hn : named 0 g = true) {m e e'} (h : Below g cd m e e') {hd : Head}
    (le : hd.ids.all (Nat.ble m) = true) (i ys) : Below g cd m e (hd.env e' i ys) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp le
  exact (h.bind hn (Nat.ble_eq.mp a) _).carry hn b

/-- Loops whose turns and ends agree wherever `I` holds, and keep it. -/
private theorem turns_same {v : Kernel.Env → Nat → Nat} {h : Head} {body body' : Tail → Tail} {rest rest' : Tail}
    {e : Kernel.Env} (I : Own → Prop)
    (turn : ∀ m ys (k k' : Tail), (∀ e s, I s → k e s = k' e s) → ∀ s, I s →
      body k (h.env e m ys) s = body' k' (h.env e m ys) s)
    (fin : ∀ m ys s, I s → rest (h.env e m ys) s = rest' (h.env e m ys) s)
    (s : Own) (hs : I s) : h.eval v body rest e s = h.eval v body' rest' e s := by
  unfold Head.eval
  suffices ∀ r ys s, I s → iterate (fun m ys k => body (h.back (fun ys => rest (h.env e m ys)) k) (h.env e m ys))
      (fun ys => rest (h.env e (v e h.count) ys)) (v e h.count) r ys s =
      iterate (fun m ys k => body' (h.back (fun ys => rest' (h.env e m ys)) k) (h.env e m ys))
      (fun ys => rest' (h.env e (v e h.count) ys)) (v e h.count) r ys s from this _ _ s hs
  intro r
  induction r with
  | zero => exact fin _
  | succ r ih =>
    intro ys s hs
    exact turn _ ys _ _ (fun _ s hs => Head.back_same rfl rfl (fun _ ys => fin _ ys s hs) (fun ys => ih ys s hs)) s hs

private theorem Below.holds {m e e'} (h : Below g cd m e e') {ks : Known} (low : ∀ k ∈ ks, k.2.1 < m ∧ k.2.2 < m)
    (s : Own) : Holds g cd e' s ks ↔ Holds g cd e s ks := by
  constructor <;> intro hs k mem
  · rw [← h _ (low k mem).1,← h _ (low k mem).2]; exact hs k mem
  · rw [h _ (low k mem).1,h _ (low k mem).2]; exact hs k mem

/-- What a turn spares holds at its end, so tails that agree there are one.
    A key `r` that is spared bounds the words that are bound. -/
private theorem spares_eval (hc : CtxOk g c) (hn : named 0 g = true) {m : Nat} {e0 : Kernel.Env} {ks : Known}
    (low : ∀ k ∈ ks, k.2.1 < m ∧ k.2.2 < m) {r} (hr : r ∈ ks) : ∀ (p : Flow) (ex : Extra) (k k' : Tail),
      (∀ r ∈ ks, spares c m r p = true) →
      (∀ e s, Below g cd m e0 e → Holds g cd e0 s ks → k e s = k' e s) →
      ∀ e s, Below g cd m e0 e → Holds g cd e0 s ks → p.run g cd ex k e s = p.run g cd ex k' e s := by
  intro p
  unfold Flow.run
  induction p with
  | read q j p ih | arg i j p ih | alias y j p ih =>
    intro ex k k' ok same e s be hs
    simp only [spares,Bool.and_eq_true] at ok
    simp only [Flow.eval]
    exact ih ex k k' (fun r h => (ok r h).2) same _ _ (be.bind hn (Nat.ble_eq.mp (ok r hr).1) _) hs
  | write t x y p ih =>
    intro ex k k' ok same e s be hs
    simp only [spares,Bool.and_eq_true] at ok
    simp only [Flow.eval]
    split
    · rfl
    refine ih ex k k' (fun r h => (ok r h).2) same _ _ be fun l mem => ?_
    rw [held_update,ite_eq_right]
    · exact hs l mem
    rintro ⟨eq,at_⟩
    rcases Bool.or_eq_true_iff.mp (ok l mem).1 with ne | ne
    · simp [eq] at ne
    · exact apart_ok (cd := cd) hc e ne ((be _ (low l mem).1).trans at_)
  | log d ts p ih =>
    intro ex k k' ok same e s be hs
    simp only [Flow.eval]
    split
    · rfl
    · exact ih ex k k' ok same _ _ be hs
  | require i d p ih =>
    intro ex k k' ok same e s be hs
    simp only [Flow.eval]
    rw [ih ex k k' ok same _ _ be hs]
  | method p ih => intro ex k k' ok same e s be hs; exact ih ex k k' ok same _ _ be hs
  | choose i a b iha ihb =>
    intro ex k k' ok same e s be hs
    simp only [spares,Bool.and_eq_true] at ok
    simp only [Flow.eval]
    rw [iha ex k k' (fun r h => (ok r h).1) same _ _ be hs,ihb ex k k' (fun r h => (ok r h).2) same _ _ be hs]
  | branch i a b p iha ihb ihp =>
    intro ex k k' ok same e s be hs
    simp only [spares,Bool.and_eq_true] at ok
    have rest := ihp ex k k' (fun r h => (ok r h).2) same
    simp only [Flow.eval]
    rw [iha ex _ _ (fun r h => (ok r h).1.1) rest _ _ be hs,ihb ex _ _ (fun r h => (ok r h).1.2) rest _ _ be hs]
  | loop h a p iha ihp =>
    intro ex k k' ok same e s be hs
    simp only [spares,Bool.and_eq_true] at ok
    have env (i ys) := be.env hn (ok r hr).1.1 i ys
    simp only [Flow.eval]
    exact turns_same (fun s => Holds g cd e0 s ks)
      (fun i ys _ _ eq s hs => iha ex _ _ (fun r h => (ok r h).1.2) (fun _ s _ hs => eq _ s hs) _ s (env i ys) hs)
      (fun i ys s hs => ihp ex k k' (fun r h => (ok r h).2) same _ s (env i ys) hs) s hs
  | next js ys =>
    intro ex k k' ok same e s be hs
    simp only [Flow.eval]
    exact same _ _ (be.assign hn (ok r hr)) hs
  | pass => intro ex k k' _ same e s be hs; exact same e s be hs
  | closed | ask | look | code | create | reply | built => intro ex k k' ok; cases ok r hr
  | _ => intros; rfl

/-- A loop may run another body and another rest that do the same wherever
    what no turn changes holds. -/
private theorem loop_eval (hc : CtxOk g c) (hn : named 0 g = true) {h : Head} {a a' : Flow} {rest rest' : Tail}
    {ks : Known} (ex : Extra)
    (ha : ∀ k e s, Holds g cd e s (ks.turns c h a) → a'.run g cd ex k e s = a.run g cd ex k e s)
    (hr : ∀ e s, Holds g cd e s (ks.turns c h a) → rest' e s = rest e s) {e s} (hs : Holds g cd e s ks) :
    h.eval (value g cd) (a'.run g cd ex) rest' e s = h.eval (value g cd) (a.run g cd ex) rest e s := by
  have none (eq : ks.turns c h a = []) :
      h.eval (value g cd) (a'.run g cd ex) rest' e s = h.eval (value g cd) (a.run g cd ex) rest e s := by
    rw [eq] at ha hr
    rw [funext fun k => funext fun e => funext fun s => ha k e s holds_nil,
      funext fun e => funext fun s => hr e s holds_nil]
  unfold Known.turns at none ha hr
  dsimp only at none ha hr
  split at none
  case isFalse => exact none rfl
  rename_i ids
  rw [ite_eq_left ids] at ha hr
  generalize h.js.foldl min h.i = m at none ha hr ids
  generalize eq : List.filter _ _ = ts at none ha hr
  cases ts with
  | nil => exact none rfl
  | cons r ts =>
    have inside : ∀ k ∈ r :: ts, k ∈ ks ∧ (k.2.1 < m ∧ k.2.2 < m) ∧ spares c m k a = true := by
      intro k mem
      rw [← eq] at mem
      obtain ⟨mem,ok⟩ := List.mem_filter.mp mem
      obtain ⟨mem,lt⟩ := List.mem_filter.mp mem
      obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp lt
      exact ⟨mem,⟨Nat.blt_eq.mp l,Nat.blt_eq.mp u⟩,ok⟩
    have low := fun k mem => (inside k mem).2.1
    have env (i ys) := Below.env (cd := cd) (e := e) hn (fun _ _ => rfl) ids i ys
    refine turns_same (fun s => Holds g cd e s (r :: ts)) (fun i ys _ _ same s hs => ?_)
      (fun i ys s hs => hr _ s (((env i ys).holds low s).mpr hs)) s fun k mem => hs k (inside k mem).1
    refine (ha _ _ s (((env i ys).holds low s).mpr hs)).trans ?_
    exact spares_eval hc hn low List.mem_cons_self a ex _ _ (fun k mem => (inside k mem).2.2)
      (fun _ s _ hs => same _ s hs) _ s (env i ys) hs

/-- Tails that agree wherever `after` holds are one behind the flow. -/
private theorem after_eval (hc : CtxOk g c) (hn : named 0 g = true) (n) : ∀ (p : Flow) (ex : Extra) ks (k k' : Tail),
    (∀ e s, (∃ xs, after c n ks p = some xs ∧ Holds g cd e s xs) → k e s = k' e s) →
    ∀ e s, Holds g cd e s ks → p.run g cd ex k e s = p.run g cd ex k' e s := by
  intro p
  have none {p : Flow} (ih : ∀ (ex : Extra) ks (k k' : Tail),
      (∀ e s, (∃ xs, after c n ks p = some xs ∧ Holds g cd e s xs) → k e s = k' e s) →
      ∀ e s, Holds g cd e s ks → p.run g cd ex k e s = p.run g cd ex k' e s) (ex) (k k' : Tail)
      (same : ∀ e s, (∃ xs, after c n [] p = some xs ∧ Holds g cd e s xs) → k e s = k' e s) :
      p.run g cd ex k = p.run g cd ex k' := funext fun e => funext fun s => ih ex [] k k' same e s holds_nil
  unfold Flow.run at none ⊢
  induction p with
  | read q j p ih =>
    intro ex ks k k' same e s hs
    simp only [Flow.eval]
    exact ih ex _ k k' same _ _ (hs.read hc hn q j)
  | arg i j p ih | alias y j p ih =>
    intro ex ks k k' same e s hs
    simp only [Flow.eval]
    exact ih ex _ k k' same _ _ (hs.keep hn _ _)
  | write t x y p ih =>
    intro ex ks k k' same e s hs
    simp only [Flow.eval]
    split
    · rfl
    · exact ih ex _ k k' same _ _ (hs.set hc t x y)
  | log d ts p ih =>
    intro ex ks k k' same e s hs
    simp only [Flow.eval]
    split
    · rfl
    · exact ih ex ks k k' same _ _ hs
  | require i d p ih =>
    intro ex ks k k' same e s hs
    simp only [Flow.eval]
    rw [ih ex ks k k' same _ _ hs]
  | method p ih => intro ex ks k k' same e s hs; exact ih ex ks k k' same _ _ hs
  | choose i a b iha ihb =>
    intro ex ks k k' same e s hs
    simp only [Flow.eval]
    rw [iha ex ks k k' (fun e s h => same e s (holds_meet hc (.inl h))) _ _ hs,
      ihb ex ks k k' (fun e s h => same e s (holds_meet hc (.inr h))) _ _ hs]
  | branch i a b p iha ihb ihp =>
    intro ex ks k k' same e s hs
    have rest (e s) (h : ∃ xs, Known.meet c n (after c n ks a) (after c n ks b) = some xs ∧ Holds g cd e s xs) :
        p.eval (value g cd) cd ex k e s = p.eval (value g cd) cd ex k' e s := by
      obtain ⟨xs,eq,hs⟩ := h
      exact ihp ex xs k k' (fun e s h => same e s (by rwa [after,eq])) e s hs
    simp only [Flow.eval]
    rw [iha ex ks _ _ (fun e s h => rest e s (holds_meet hc (.inl h))) _ _ hs,
      ihb ex ks _ _ (fun e s h => rest e s (holds_meet hc (.inr h))) _ _ hs]
  | loop h a p iha ihp =>
    intro ex ks k k' same e s hs
    exact loop_eval hc hn ex (fun _ _ _ _ => rfl) (ihp ex _ k k' same) hs
  | closed pc xs j p ih =>
    intro ex ks k k' same e s hs
    simp only [Flow.eval]
    exact congrArg (closedCall cd pc _) (funext fun d => funext fun a => ih _ _ k k' same _ _ (hs.keep hn _ _))
  | ask q x j p ih =>
    intro ex ks k k' same e s hs
    simp only [Flow.eval]
    exact ask_same hn hs q j _ _ _ fun d a s' h => ih _ _ k k' same _ _ h
  | look q j p ih =>
    intro ex ks k k' same e s hs
    simp only [Flow.eval]
    exact congrArg (q.eval _ s) (funext fun n => ih _ _ k k' same _ _ (hs.keep hn _ _))
  | code a off js p ih =>
    intro ex ks k k' same e s hs
    simp only [Flow.eval]
    exact congrArg (withCode cd _ s) (funext fun bs => ih _ _ k k' same _ _ (hs.keeps hn _ _))
  | reply off j p ih =>
    intro ex ks k k' same e s hs
    simp only [Flow.eval]
    split
    · exact ih _ _ k k' same _ _ (hs.keep hn _ _)
    · rfl
  | create a salt x j p ih | built b i st l o p ih =>
    intro ex ks k k' same e s _
    simp only [Flow.eval,none ih _ k k' same]
  | pass => intro ex ks k k' same e s hs; exact same e s ⟨ks,rfl,hs⟩
  | next js ys => intro ex ks k k' same e s _; exact same _ s ⟨[],rfl,holds_nil⟩
  | _ => intros; rfl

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
    · rename_i y found
      obtain ⟨⟨t,x⟩,eq,found⟩ := Option.bind_eq_some_iff.mp found
      simp only [Flow.eval]
      rw [store_get eq,h.find hc found]
      exact ih _ _ _ _ _ (h.keep hn _ _)
    · simp only [Flow.eval]
      exact ih _ _ _ _ _ (h.read hc hn q j)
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
    rw [iha _ _ _ _ _ h,ihb _ _ _ _ _ h]
    have rest (e s) (h : ∃ xs, Known.meet c n (after c n ks a) (after c n ks b) = some xs ∧ Holds g cd e s xs) :
        (forward c n ((Known.meet c n (after c n ks a) (after c n ks b)).getD []) p).eval (value g cd) cd ex k e s =
          p.eval (value g cd) cd ex k e s := by
      obtain ⟨xs,eq,hs⟩ := h
      rw [eq]
      exact ihp ex xs k e s hs
    have left := after_eval hc hn n a ex ks _ _ (fun e s x => rest e s (holds_meet hc (.inl x))) e s h
    have right := after_eval hc hn n b ex ks _ _ (fun e s x => rest e s (holds_meet hc (.inr x))) e s h
    unfold Flow.run at left right
    rw [left,right]
  | loop h a p iha ihp =>
    intro ex ks k e s hs
    exact loop_eval hc hn ex (fun k => iha ex _ k) (ihp ex _ k) hs
  | closed pc xs j p ih =>
    intro ex ks k e s h
    simp only [forward,Flow.eval]
    exact congrArg (closedCall cd pc _) (funext fun d => funext fun a => ih _ _ _ _ _ (h.keep hn _ _))
  | ask q x j p ih =>
    intro ex ks k e s h
    simp only [forward,Flow.eval]
    exact ask_same hn h q j _ _ _ fun d a s' h => ih _ _ _ _ _ h
  | look q j p ih =>
    intro ex ks k e s h
    simp only [forward,Flow.eval]
    exact congrArg (q.eval _ s) (funext fun n => ih _ _ _ _ _ (h.keep hn _ _))
  | code a off js p ih =>
    intro ex ks k e s h
    simp only [forward,Flow.eval]
    exact congrArg (withCode cd _ s) (funext fun bs => ih _ _ _ _ _ (h.keeps hn _ _))
  | reply off j p ih =>
    intro ex ks k e s h
    simp only [forward,Flow.eval]
    split
    · exact ih _ _ _ _ _ (h.keep hn _ _)
    · rfl
  | create a salt x j p ih | built b i st l o p ih =>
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

private theorem update_emit (t : Bool) (s : Own) (k a : Nat) (l : Log) :
    (update t s k a).emit l = update t (s.emit l) k a := by cases t <;> rfl

private theorem other_get (hc : CtxOk g c) (e : Kernel.Env) {q : Read} {t x} (h : q.other c t x = true) (s : Own) (a : Nat) :
    q.get cd (update t s (value g cd e x) a) ex (value g cd e) = q.get cd s ex (value g cd e) := by
  unfold Read.other at h
  split at h
  · rename_i t' y eq
    rw [store_get eq,store_get eq,held_update,ite_eq_right]
    rintro ⟨same,key⟩
    rcases Bool.or_eq_true_iff.mp h with ne | ne
    · simp [same] at ne
    · exact apart_ok hc e ne key.symm
  · rename_i none
    cases q <;> cases t <;> first | rfl | cases none

/-- A covered write leaves no trace. -/
theorem covered_eval (hc : CtxOk g c) (hn : named 0 g = true) (n t x) (ex : Extra) (k : Tail) :
    ∀ (p : Flow) l e s a, covered c n t x l p = true →
      p.run g cd ex k e (update t s (value g cd e x) a) = p.run g cd ex k e s := by
  unfold Flow.run
  intro p
  induction p with
  | alias y j p ih | arg i j p ih =>
    intro l e s a h
    obtain ⟨lt,h⟩ := Bool.and_eq_true_iff.mp h
    simp only [Flow.eval]
    refine Eq.trans ?_ (ih l (bindWord e j _) s a h)
    rw [value_bind hn (Nat.blt_eq.mp lt)]
  | read q j p ih =>
    intro l e s a h
    simp only [covered,Bool.and_eq_true] at h
    simp only [Flow.eval,other_get hc e h.1.1]
    have := ih l (bindWord e j (q.get cd s ex (value g cd e))) s a h.2
    rwa [value_bind hn (Nat.blt_eq.mp h.1.2)] at this
  | write t' x' y p ih =>
    intro l e s a h
    simp only [Flow.eval]
    split
    · rfl
    by_cases same : t = t' ∧ value g cd e x = value g cd e x'
    · rw [same.2,same.1,update_twice]
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      exact absurd ⟨(eq_of_beq a).symm,twin_ok hc e _ _ _ b⟩ same
    · rw [update_swap _ _ _ _ _ _ _ same]; exact ih true e _ a h
  | log d ts p ih =>
    intro l e s a h
    simp only [Flow.eval,update_emit]
    split
    · rfl
    · exact ih true e _ a h
  | require i d p ih =>
    intro l e s a h
    simp only [Flow.eval]
    rw [ih l e s a (Bool.and_eq_true_iff.mp h).2]
  | _ => intro l e s a h; cases l <;> cases h

/-- What a covered write is followed by halts in a static frame too, where
    no check stands before the next write or log. -/
theorem covered_static {n t x} (st : cd.static = true) (ex : Extra) (k : Tail) :
    ∀ (p : Flow) e s, covered c n t x false p = true → p.run g cd ex k e s = .halts := by
  unfold Flow.run
  intro p
  induction p with
  | alias y j p ih | arg i j p ih => intro e s h; exact ih _ _ (Bool.and_eq_true_iff.mp h).2
  | read q j p ih => intro e s h; exact ih _ _ (Bool.and_eq_true_iff.mp h).2
  | write t' x' y p ih | log d ts p ih => intro e s h; simp only [Flow.eval,st,ite_true]
  | _ => intro e s h; cases h

theorem prune_eval (hc : CtxOk g c) (hn : named 0 g = true) (n) :
    ∀ (p : Flow) (l : Bool), (l = true → cd.static = false) → ∀ (ex : Extra) (k : Tail),
      (prune c n l p).run g cd ex k = p.run g cd ex k := by
  intro p
  have gone := @covered_eval g c cd hc hn n
  have static := @covered_static g c cd n
  unfold Flow.run at gone static ⊢
  induction p with
  | write t x y p ih =>
    intro l live ex k
    rw [prune]
    split
    · rename_i h
      rw [ih l live]
      funext e s
      simp only [Flow.eval]
      split
      · rename_i st
        cases l
        · exact static st ex k p e s h
        · simp [live rfl] at st
      · exact (gone t x ex k p l e s _ h).symm
    · funext e s
      simp only [Flow.eval]
      split
      · rfl
      · rename_i st; rw [ih true fun _ => Bool.not_eq_true _ ▸ st]
  | log d ts p ih =>
    intro l live ex k
    funext e s
    simp only [prune,Flow.eval]
    split
    · rfl
    · rename_i st; rw [ih true fun _ => Bool.not_eq_true _ ▸ st]
  | choose i a b iha ihb => intro l live ex k; funext e s; simp only [prune,Flow.eval,iha l live,ihb l live]
  | branch i a b p iha ihb ihp =>
    intro l live ex k; funext e s; simp only [prune,Flow.eval,iha l live,ihb l live,ihp l live]
  | loop h a p iha ihp => intro l live ex k; simp only [prune,Flow.eval,ihp l live,funext fun k => iha l live ex k]
  | method p ih => intro l live ex k; simp only [prune,Flow.eval,ih l live]
  | read q j p ih | alias y j p ih | arg i j p ih | require i d p ih | closed pc xs j p ih
  | ask q x j p ih | look q j p ih | code a off js p ih | create a salt x j p ih | reply off j p ih
  | built b i st xs o p ih =>
    intro l live ex k; funext e s; simp only [prune,Flow.eval,ih l live]
  | _ => intro l _ ex k; cases l <;> rfl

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
    dsimp only
    rw [prune_eval hc hn _ _ false nofun]
    exact forward_eval hc hn _ _ _ _ _ _ _ holds_nil

end Tarn.Tx.DAG
