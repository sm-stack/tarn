/- That one entry does what another does, whose steps are the same but for
   where they stand. `mirror` follows both side by side. `Track` says which
   node of the second has the value of a node of the first, and since that can
   change on the way, it says so step by step: a slot computed before a shared
   stretch is a parameter in it, and itself again after it.

   The second can have an `alias` for a parameter where the first has none. A
   `choose` of the first whose arms each go on with a copy of the rest can be a
   `branch` in the second, with the rest once. The rest is then followed from
   each arm. A loop is the same loop in both. -/
import Tarn.Tx.TidyProof
import Tarn.Tx.Regions
import Tarn.Tx.Parts
import Tarn.Surface.ArrPlain

namespace Tarn.Tx.DAG
open Kernel

/-! ### What is known -/

/-- For a node of the first flow in `to` the node of the second that has its
    value. Those of the first are below `top` and those of the second below
    `tip`, so that no word from there on changes one. -/
structure Images where
  to : Trie Nat := .nil
  top : Nat := 0
  tip : Nat := 0

/-- What is known at a point of both flows, and in `kept` what is known again
    later, the last first. -/
structure Twin extends Images where
  kept : List Images := []

/-- What the second flow does with a stretch of the first. -/
inductive Track where
  /-- Both end here. -/
  | stop
  /-- `(i,j,n)` has `n` nodes from `i` on, which have the values of those from
      `j` on. Each comes after those it reads. -/
  | see (ps : List (Nat × Nat × Nat)) (rest : Track)
  /-- What is known here is known again at the `drop` that belongs to this. -/
  | hold (rest : Track)
  | drop (rest : Track)
  /-- The second binds a parameter to the value of node `x`. -/
  | param (x : Nat) (rest : Track)
  /-- The second goes on after its `branch`. -/
  | back (rest : Track)
  /-- A method of the first is none of the second. -/
  | skip (rest : Track)
  /-- Both do the same. -/
  | step (rest : Track)
  /-- Both hand on bytes of any length. -/
  | fill (rest : Track)
  | fork (yes no : Track)
  /-- Both have a `branch`, after which `on` is known too. -/
  | meet (on : List (Nat × Nat)) (top tip : Nat) (yes no rest : Track)
  /-- Both have a loop: one turn, and what follows the last. -/
  | turns (turn rest : Track)

namespace Twin

variable (m : Match) (st : Twin)

def at_ (x : Nat) : Nat := (st.to.get x).getD 0

def like (x y : Nat) : Bool :=
  match st.to.get x with
  | some z => Nat.beq z y
  | none => false

def has (xs : List Nat) : Bool := xs.all fun x => (st.to.get x).isSome

/-- Node `j` of the second is worth what node `i` of the first is. -/
def pair (i j : Nat) : Bool :=
  match m.a.node i,m.b.node j with
  | some (.num v),some (.num w) | some (.word v),some (.word w) => Nat.beq v w
  | some .size,some .size | some .value,some .value => true
  | some (.read x),some (.read y) => Nat.blt x i && Nat.blt y j && st.like x y
  | some (.keccak xs),some (.keccak ys) => allBelowB i xs && allBelowB j ys && Kernel.all2 st.like xs ys
  | some (.hash xs a),some (.hash ys b) => decide (a = b) && allBelowB i xs && allBelowB j ys && Kernel.all2 st.like xs ys
  | some (.op o xs),some (.op p ys) => decide (o = p) && allBelowB i xs && allBelowB j ys && Kernel.all2 st.like xs ys
  | _,_ => false

def run (i j : Nat) : Nat → Twin → Option Twin
  | 0,st => some st
  | n+1,st => cond (st.pair m i j)
      (run (i+1) (j+1) n {st with to := st.to.put (i+1) i j, top := max st.top (i+1), tip := max st.tip (j+1)}) none

def see : List (Nat × Nat × Nat) → Twin → Option Twin
  | [],st => some st
  | (i,j,n)::ps,st => (run m i j n st).bind (see ps)

/-- Word `j` of the first flow and word `q` of the second are bound alike. -/
def both (j q : Nat) : Option Twin :=
  cond (Nat.ble st.top j && Nat.ble st.tip q && decide (m.a.node j = some (.wvar j)) && decide (m.b.node q = some (.wvar q)))
    (some {st with to := st.to.put (j+1) j q, top := j+1, tip := q+1}) none

/-- The two are bound, each to its own value. -/
def apart (j q : Nat) : Option Twin :=
  cond (Nat.ble st.top j && Nat.ble st.tip q) (some {st with top := j+1, tip := q+1}) none

def boths : List Nat → List Nat → Twin → Option Twin
  | [],[],st => some st
  | j::js,q::qs,st => (st.both m j q).bind (boths js qs)
  | _,_,_ => none

/-- Word `q` of the second flow alone, with the value of node `x`. -/
def alone (x q : Nat) : Option Twin :=
  cond (Nat.ble st.tip q && decide (m.b.node q = some (.wvar q)))
    (some {st with to := st.to.put (x+1) x q, tip := q+1}) none

end Twin

def Match.mirrors (m : Match) : Pairing Twin where
  a := m.a
  b := m.b
  has st x := (st.to.get x).isSome
  at_ := Twin.at_
  learn st x y := (Twin.run m x y 1 st).getD st
  both st j q := st.both m j q
  apart st j q := st.apart j q

/-- What is known after a `branch`, besides what was before it. -/
structure Meet where
  on : List (Nat × Nat)
  top : Nat
  tip : Nat

/-- Where a stretch ends that is not the whole way: at the end of an arm of a
    `branch`, or of a turn, with these words of both flows. -/
inductive Aim where
  | meet (w : Meet)
  | turn (js js' : List Nat)

/-- What `m` says holds where `st` does. -/
def Twin.under (st : Twin) (m : Meet) : Bool :=
  Nat.ble st.top m.top && Nat.ble st.tip m.tip &&
    m.on.all fun p => st.like p.1 p.2 && Nat.blt p.1 m.top && Nat.blt p.2 m.tip

/-- After a `branch` at which `st` was known. -/
def Meet.twin (m : Meet) (st : Twin) : Twin :=
  ⟨⟨m.on.foldl (fun t p => t.put (p.1+1) p.1 p.2) st.to,m.top,m.tip⟩,st.kept⟩

/-- One step that is no fork, the same in both: what is known after it and what
    is left of each. -/
def Twin.along (m : Match) (st : Twin) : Flow → Flow → Option (Twin × Flow × Flow)
  | .read q j p,.read q' j' p' => cond (decide (q' = q.map st.at_) && st.has q.args)
      ((st.both m j j').map (·,p,p')) none
  | .write t x y p,.write t' x' y' p' => cond (t == t' && st.like x x' && st.like y y') (some (st,p,p')) none
  | .log d ts p,.log d' ts' p' => cond (decide (d' = d.map st.at_ ∧ ts' = ts.map st.at_) && st.has d && st.has ts)
      (some (st,p,p')) none
  | .require i d p,.require i' d' p' => cond (decide (d = d') && st.like i i') (some (st,p,p')) none
  | .method p,.method p' => some (st,p,p')
  | .arg i j p,.arg i' j' p' => cond (Nat.beq i i') ((st.both m j j').map (·,p,p')) none
  | .closed pc xs j p,.closed pc' xs' j' p' => cond (decide (pc' = pc ∧ xs' = xs.map st.at_) && st.has xs)
      ((st.both m j j').map (·,p,p')) none
  | .ask q x j p,.ask q' x' j' p' => cond (decide (q' = q.map st.at_ ∧ x' = x.map st.at_) && st.has q.args && st.has x.args)
      ((st.both m j j').map (·,p,p')) none
  | .look q j p,.look q' j' p' => cond (decide (q' = q.map st.at_) && st.has q.args) ((st.both m j j').map (·,p,p')) none
  | .code x off js p,.code x' off' js' p' => cond (st.like x x' && st.like off off') ((Twin.boths m js js' st).map (·,p,p')) none
  | .create x salt init j p,.create x' salt' init' j' p' =>
      cond (decide (salt' = salt.map st.at_ ∧ init' = init.map st.at_) && st.like x x' && st.has salt.toList && st.has init.args)
        ((st.both m j j').map (·,p,p')) none
  | .reply off j p,.reply off' j' p' => cond (st.like off off') ((st.both m j j').map (·,p,p')) none
  | .alias y j p,.alias y' j' p' => cond (st.like y y') ((st.both m j j').map (·,p,p')) none
  | _,_ => none

/-- An end that is the same in both. -/
def Twin.ends (st : Twin) : Flow → Flow → Bool
  | .revert x,b => decide (b = .revert (x.map st.at_)) && st.has x.args
  | .buffer dyn xs,b => decide (b = .buffer dyn (xs.map st.at_)) && st.has xs
  | .finish xs,b => decide (b = .finish (xs.map st.at_)) && st.has xs
  | .deploy xs,b => decide (b = .deploy (xs.map st.at_)) && st.has xs
  | .destroys x,b => decide (b = .destroys (st.at_ x)) && st.has [x]
  | .relay ok,b => decide (b = .relay ok)
  | _,_ => false

/-- `b`, and then what `ks` has, does what `a` does. In an arm of a `branch` in
    both, `goal` is what has to be known at its end, and a `drop` belongs to a
    `hold` of the arm. A turn of a loop is the same with the words that it ends
    with. -/
def mirror (m : Match) : Track → Twin → Option Aim → List Flow → Flow → Flow → Bool
  | .stop,st,goal,ks,a,b => match a,b,ks,goal with
    | .pass,.pass,[],some (.meet g) => st.under g
    | .next js ys,.next js' ys',[],some (.turn is is') => decide (js = is ∧ js' = is' ∧ ys' = ys.map st.at_ ∧
        ys.length = js.length ∧ js.length = js'.length ∧ js.Nodup ∧ js'.Nodup) && st.has ys
    | .pass,.pass,[],none => true
    | _,_,_,_ => st.ends a b
  | .see ps t,st,goal,ks,a,b => (Twin.see m ps st).any fun st => mirror m t st goal ks a b
  | .hold t,st,goal,ks,a,b => mirror m t {st with kept := st.toImages::st.kept} goal ks a b
  | .drop t,st,goal,ks,a,b => match st.kept with
    | k::kept => mirror m t ⟨k,kept⟩ goal ks a b
    | [] => false
  | .param x t,st,goal,ks,a,b => match b with
    | .alias y q b => st.like x y && (st.alone m x q).any fun st => mirror m t st goal ks a b
    | _ => false
  | .back t,st,goal,ks,a,b => match b,ks with
    | .pass,r::ks => mirror m t st goal ks a r
    | _,_ => false
  | .skip t,st,goal,ks,a,b => match a with
    | .method a => mirror m t st goal ks a b
    | _ => false
  | .step t,st,goal,ks,a,b => (st.along m a b).any fun (st,a,b) => mirror m t st goal ks a b
  | .fill t,st,goal,ks,a,b => match a,b with
    | .built _ _ s l o p,.built _ _ s' l' o' p' =>
        m.mirrors.built (fun st => mirror m t st goal ks p p') s s' l l' o o' st
    | _,_ => false
  | .fork t u,st,goal,ks,a,b => match a,b with
    | .choose i p q,.choose i' p' q' => st.like i i' && mirror m t st goal ks p p' && mirror m u st goal ks q q'
    | .choose i p q,.branch i' p' q' r => st.like i i' && r.deaf && mirror m t st goal (r::ks) p p' &&
        mirror m u st goal (r::ks) q q'
    | _,_ => false
  | .meet on top tip t u v,st,goal,ks,a,b => match a,b with
    | .branch i p q r,.branch i' p' q' r' => st.like i i' && mirror m t {st with kept := []} (some (.meet ⟨on,top,tip⟩)) [] p p' &&
        mirror m u {st with kept := []} (some (.meet ⟨on,top,tip⟩)) [] q q' && mirror m v (Meet.twin ⟨on,top,tip⟩ st) goal ks r r'
    | _,_ => false
  | .turns t u,st,goal,ks,a,b => match a,b with
    | .loop h p q,.loop h' p' q' => st.like h.count h'.count && decide (h'.xs = h.xs.map st.at_) && decide (h.quits = h'.quits) && st.has h.xs &&
        ((st.both m h.i h'.i).bind (Twin.boths m h.js h'.js)).any fun st =>
          mirror m t {st with kept := []} (some (.turn h.js h'.js)) [] p p' && mirror m u st goal ks q q'
    | _,_ => false

/-! ### No run changes -/

variable {m : Match} {g g' : Nodes} {cd : TxCall}

/-- What a trie says of the values of nodes below `top` and `tip`. -/
def Knows (to : Trie Nat) (top tip : Nat) (A B : Nat → Nat) : Prop :=
  ∀ x y, to.get x = some y → x < top ∧ y < tip ∧ A x = B y

def Images.Holds (k : Images) (A B : Nat → Nat) : Prop := Knows k.to k.top k.tip A B

/-- `k` rests on no word that `l` does not rest on. -/
def Images.Under (l k : Images) : Prop := k.top ≤ l.top ∧ k.tip ≤ l.tip

/-- What a `Twin` says of the values of both flows, and `more` besides. Each
    rests on no more words than those before it. -/
structure Twin.Fits (st : Twin) (more : List Images) (A B : Nat → Nat) : Prop where
  all : ∀ t ∈ st.toImages :: (st.kept ++ more), t.Holds A B
  nested : (st.toImages :: (st.kept ++ more)).Pairwise Images.Under

theorem Knows.put {to top tip} {A B : Nat → Nat} (h : Knows to top tip A B) {i j} (l : i < top) (r : j < tip) (eq : A i = B j) :
    Knows (to.put (i+1) i j) top tip A B := by
  intro x y e
  by_cases ne : x = i
  · subst ne
    rw [Trie.get_put_same _ _ _ _ (Nat.lt_succ_self _)] at e
    cases e; exact ⟨l,r,eq⟩
  · rw [Trie.get_put_other _ _ _ _ _ ne] at e
    exact h x y e

theorem Knows.up {to top tip top' tip'} {A B A' B' : Nat → Nat} (h : Knows to top tip A B) (l : top ≤ top') (r : tip ≤ tip')
    (a : ∀ x, x < top → A' x = A x) (b : ∀ x, x < tip → B' x = B x) : Knows to top' tip' A' B' := by
  intro x y e
  obtain ⟨p,q,eq⟩ := h x y e
  exact ⟨Nat.lt_of_lt_of_le p l,Nat.lt_of_lt_of_le q r,by rw [a x p,b y q]; exact eq⟩

namespace Twin.Fits
variable {st : Twin} {more : List Images} {A B : Nat → Nat}

theorem to (h : st.Fits more A B) : Knows st.to st.top st.tip A B := h.all _ List.mem_cons_self

theorem like (h : st.Fits more A B) {x y} (e : st.like x y = true) : A x = B y := by
  unfold Twin.like at e
  split at e
  · rename_i z eq; cases Nat.eq_of_beq_eq_true e; exact (h.to x _ eq).2.2
  · cases e

theorem below (h : st.Fits more A B) {x y} (e : st.like x y = true) : x < st.top := by
  unfold Twin.like at e
  split at e
  · rename_i z eq; exact (h.to x _ eq).1
  · cases e

theorem has (h : st.Fits more A B) {xs} (e : st.has xs = true) : ∀ x ∈ xs, A x = B (st.at_ x) := by
  intro x mem
  obtain ⟨y,eq⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp e x mem)
  rw [(h.to x y eq).2.2,Twin.at_,eq]
  rfl

private theorem likes (h : st.Fits more A B) : ∀ {xs ys : List Nat}, Kernel.all2 st.like xs ys = true → xs.map A = ys.map B
  | [],[],_ => rfl
  | x::xs,y::ys,e => by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    rw [List.map_cons,List.map_cons,h.like a,h.likes b]
  | [],_::_,e | _::_,[],e => by cases e

private theorem pair {m : Match} (hg : Graphs cd.toCall m A B) (h : st.Fits more A B) {i j}
    (e : st.pair m i j = true) : A i = B j := by
  unfold Twin.pair at e
  split at e <;> try (cases e; done)
  · rename_i p q; rw [hg.num p,hg.num' q]; exact Nat.eq_of_beq_eq_true e
  · rename_i p q; rw [hg.word p,hg.word' q,Nat.eq_of_beq_eq_true e]
  · rename_i p q; rw [hg.size p,hg.size' q]
  · rename_i p q; rw [hg.value p,hg.value' q]
  · rename_i p q
    simp only [Bool.and_eq_true] at e
    rw [hg.read p (Nat.blt_eq.mp e.1.1),hg.read' q (Nat.blt_eq.mp e.1.2),h.like e.2]
  · rename_i p q
    simp only [Bool.and_eq_true] at e
    rw [hg.keccak p e.1.1,hg.keccak' q e.1.2,h.likes e.2]
  · rename_i p q
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨⟨⟨rfl,l⟩,l'⟩,e⟩ := e
    rw [hg.hash p l,hg.hash' q l',h.likes e]
  · rename_i p q
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨⟨⟨rfl,l⟩,l'⟩,e⟩ := e
    rw [hg.op p l,hg.op' q l',h.likes e]

/-- What is known stays so where no value of it changes. -/
private theorem move (h : st.Fits more A B) {A' B' : Nat → Nat} (a : ∀ x, x < st.top → A' x = A x) (b : ∀ x, x < st.tip → B' x = B x)
    {to top tip} (up : st.top ≤ top) (up' : st.tip ≤ tip) (now : Knows st.to top tip A' B' → Knows to top tip A' B') :
    Twin.Fits ⟨⟨to,top,tip⟩,st.kept⟩ more A' B' := by
  obtain ⟨under,rest⟩ := List.pairwise_cons.mp h.nested
  refine ⟨fun t mem => ?_,List.pairwise_cons.mpr ⟨fun t mem => ?_,rest⟩⟩
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact now (h.to.up up up' a b)
    · have u := under t mem
      exact (h.all t (List.mem_cons_of_mem _ mem)).up (Nat.le_refl _) (Nat.le_refl _)
        (fun x lt => a x (Nat.lt_of_lt_of_le lt u.1)) (fun x lt => b x (Nat.lt_of_lt_of_le lt u.2))
  · exact ⟨Nat.le_trans (under t mem).1 up,Nat.le_trans (under t mem).2 up'⟩

private theorem run (hg : Graphs cd.toCall m A B) : ∀ (n : Nat) {i j : Nat} {st st' : Twin},
    Twin.run m i j n st = some st' → st.Fits more A B → st'.Fits more A B
  | 0,_,_,_,_,e,h => by cases e; exact h
  | n+1,i,j,st,_,e,h => by
    unfold Twin.run at e
    cases ok : st.pair m i j <;> rw [ok] at e
    · cases e
    · exact run hg n e (h.move (fun _ _ => rfl) (fun _ _ => rfl) (Nat.le_max_left st.top (i+1)) (Nat.le_max_left st.tip (j+1))
        fun k => k.put (Nat.le_max_right _ _) (Nat.le_max_right _ _) (h.pair hg ok))

theorem see (hg : Graphs cd.toCall m A B) : ∀ {ps : List (Nat × Nat × Nat)} {st st' : Twin},
    Twin.see m ps st = some st' → st.Fits more A B → st'.Fits more A B
  | [],_,_,e,h => by cases e; exact h
  | (i,j,n)::ps,st,_,e,h => by
    obtain ⟨s,o1,o2⟩ := Option.bind_eq_some_iff.mp e
    exact see hg o2 (h.run hg n o1)

/-- What is known, kept once more. -/
private theorem again (h : st.Fits more A B) {kept more' : List Images}
    (same : kept ++ more' = st.toImages :: (st.kept ++ more)) : Twin.Fits ⟨st.toImages,kept⟩ more' A B := by
  refine ⟨?_,?_⟩ <;> rw [same]
  · exact fun t mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ h.all _ List.mem_cons_self) (h.all t)
  · refine List.pairwise_cons.mpr ⟨fun t mem => ?_,h.nested⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · exact (List.pairwise_cons.mp h.nested).1 t mem

end Twin.Fits

section mirror
variable (ha : CtxOk g m.a) (hb : CtxOk g' m.b) (na : named 0 g = true) (nb : named 0 g' = true)

private theorem bound_word {g : Nodes} {c : Ctx} {e : Kernel.Env} {j a} (hc : CtxOk g c) (node : c.node j = some (.wvar j)) :
    value g cd (bindWord e j a) j = a := by
  rw [show value g cd (bindWord e j a) j = _ from Kernel.den_wvar _ _ _ _ _ (ctx_node hc node)]
  simp [bindWord_eq,_root_.Tarn.Tx.put]

private theorem Bounded.bind {e : Kernel.Env} (h : Bounded e) (j : Nat) {a} (lt : a < W) : Bounded (bindWord e j a) := by
  intro i
  rw [bindWord_eq]
  simp only [_root_.Tarn.Tx.put]
  split
  · exact lt
  · exact h i

include ha hb na nb in
private theorem both_fits {st st' : Twin} {more} {e e' : Kernel.Env} {j q}
    (h : st.Fits more (value g cd e) (value g' cd e')) (o : st.both m j q = some st') (a : Nat) :
    st'.Fits more (value g cd (bindWord e j a)) (value g' cd (bindWord e' q a)) := by
  unfold Twin.both at o
  cases ok : Nat.ble st.top j && Nat.ble st.tip q && decide (m.a.node j = some (.wvar j)) && decide (m.b.node q = some (.wvar q)) <;>
    rw [ok] at o <;> cases o
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨le,le'⟩,nj⟩,nq⟩ := ok
  have le := Nat.ble_eq.mp le
  have le' := Nat.ble_eq.mp le'
  exact h.move (A' := value g cd (bindWord e j a)) (B' := value g' cd (bindWord e' q a))
    (fun x lt => value_bind na (by omega) _ _) (fun x lt => value_bind nb (by omega) _ _)
    (Nat.le_succ_of_le le) (Nat.le_succ_of_le le') fun k => k.put (Nat.lt_succ_self j) (Nat.lt_succ_self q)
    (by rw [bound_word ha nj,bound_word hb nq])

include na nb in
private theorem apart_fits {st st' : Twin} {more} {e e' : Kernel.Env} {j q}
    (h : st.Fits more (value g cd e) (value g' cd e')) (o : st.apart j q = some st') (a b : Nat) :
    st'.Fits more (value g cd (bindWord e j a)) (value g' cd (bindWord e' q b)) := by
  unfold Twin.apart at o
  cases ok : Nat.ble st.top j && Nat.ble st.tip q <;> rw [ok] at o <;> cases o
  obtain ⟨le,le'⟩ := Bool.and_eq_true_iff.mp ok
  have le := Nat.ble_eq.mp le
  have le' := Nat.ble_eq.mp le'
  exact h.move (A' := value g cd (bindWord e j a)) (B' := value g' cd (bindWord e' q b))
    (fun x lt => value_bind na (by omega) _ _) (fun x lt => value_bind nb (by omega) _ _)
    (Nat.le_succ_of_le le) (Nat.le_succ_of_le le') fun k => k

include hb nb in
private theorem alone_fits {st st' : Twin} {more} {e e' : Kernel.Env} {x q}
    (h : st.Fits more (value g cd e) (value g' cd e')) (lt : x < st.top) (o : st.alone m x q = some st') :
    st'.Fits more (value g cd e) (value g' cd (bindWord e' q (value g cd e x))) := by
  unfold Twin.alone at o
  cases ok : Nat.ble st.tip q && decide (m.b.node q = some (.wvar q)) <;> rw [ok] at o <;> cases o
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨le,nq⟩ := ok
  have le := Nat.ble_eq.mp le
  exact h.move (B' := value g' cd (bindWord e' q (value g cd e x))) (fun _ _ => rfl)
    (fun x lt => value_bind nb (by omega) _ _) (Nat.le_refl _) (Nat.le_succ_of_le le) fun k => k.put lt (Nat.lt_succ_self q)
    (by rw [bound_word hb nq])

include ha hb na nb in
private theorem boths_fits {more} : ∀ (js qs xs : List Nat) {st st' : Twin} {e e' : Kernel.Env},
    st.Fits more (value g cd e) (value g' cd e') → Twin.boths m js qs st = some st' →
    st'.Fits more (value g cd (assign e js xs)) (value g' cd (assign e' qs xs)) ∨ js.length ≠ xs.length
  | [],[],[],_,_,_,_,h,o => by cases o; exact .inl h
  | [],[],_::_,_,_,_,_,_,_ => .inr fun e => by cases e
  | [],_::_,_,_,_,_,_,_,o | _::_,[],_,_,_,_,_,_,o => by cases o
  | j::js,q::qs,[],_,_,_,_,_,_ => .inr fun e => by cases e
  | j::js,q::qs,x::xs,st,_,e,e',h,o => by
    obtain ⟨s,o1,o2⟩ := Option.bind_eq_some_iff.mp o
    exact (boths_fits js qs xs (both_fits ha hb na nb h o1 x) o2).imp_right fun ne e => ne (Nat.succ.inj e)

omit ha hb na nb
private theorem boths_length : ∀ (js qs : List Nat) {st st' : Twin}, Twin.boths m js qs st = some st' → js.length = qs.length
  | [],[],_,_,_ => rfl
  | [],_::_,_,_,o | _::_,[],_,_,o => by cases o
  | _::js,_::qs,_,_,o => by
    obtain ⟨s,_,o2⟩ := Option.bind_eq_some_iff.mp o
    exact congrArg Nat.succ (boths_length js qs o2)

include ha hb na nb in
private theorem carried_fits {more} : ∀ (js qs xs : List Nat) {st st' : Twin} {e e' : Kernel.Env},
    st.Fits more (value g cd e) (value g' cd e') → Bounded e' → Twin.boths m js qs st = some st' →
    st'.Fits more (value g cd (carry e js xs)) (value g' cd (carry e' qs xs)) ∧ Bounded (carry e' qs xs)
  | [],[],_,_,_,_,_,h,w,o => by cases o; exact ⟨h,w⟩
  | [],_::_,_,_,_,_,_,_,_,o | _::_,[],_,_,_,_,_,_,_,o => by cases o
  | j::js,q::qs,xs,st,_,e,e',h,w,o => by
    obtain ⟨s,o1,o2⟩ := Option.bind_eq_some_iff.mp o
    exact carried_fits js qs xs.tail (both_fits ha hb na nb h o1 (xs.headD 0 % W)) (w.bind q (Nat.mod_lt _ (by decide))) o2

private theorem assigned_lt : ∀ (js xs : List Nat) {e : Kernel.Env}, Bounded e → (∀ x ∈ xs, x < W) → Bounded (assign e js xs)
  | [],_,_,h,_ | _::_,[],_,h,_ => h
  | j::js,x::xs,_,h,w => assigned_lt js xs (h.bind j (w x List.mem_cons_self)) fun y m => w y (List.mem_cons_of_mem _ m)

include ha hb na nb in
/-- A step that both take. The reply that is left can be another after it. -/
private theorem along_ok {more} {st st' : Twin} {a b a' b' : Flow} {ex : Extra} {k k' : Tail}
    {e e' : Kernel.Env} {s : Own} (h : st.along m a b = some (st',a',b'))
    (f : st.Fits more (value g cd e) (value g' cd e')) (he : Bounded e')
    (next : ∀ d e e' s, Bounded e' → st'.Fits more (value g cd e) (value g' cd e') →
      a'.eval (value g cd) cd {ex with ret := d} k e s = b'.eval (value g' cd) cd {ex with ret := d} k' e' s) :
    a.eval (value g cd) cd ex k e s = b.eval (value g' cd) cd ex k' e' s := by
  have pos : 0 < W := by decide
  have go {p : Bool} {o : Option (Twin × Flow × Flow)} (h : cond p o none = some (st',a',b')) : p = true ∧ o = some (st',a',b') := by
    cases p
    · cases h
    · exact ⟨rfl,h⟩
  have bind {j q : Nat} {p p' : Flow} (h : (st.both m j q).map (·,p,p') = some (st',a',b')) :
      st.both m j q = some st' ∧ p = a' ∧ p' = b' := by
    obtain ⟨s,o,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq; exact ⟨o,rfl,rfl⟩
  unfold Twin.along at h
  split at h
  · obtain ⟨ok,h⟩ := go h
    obtain ⟨o,rfl,rfl⟩ := bind h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,has⟩ := ok
    simp only [Flow.eval]
    rw [read_map (f.has has)]
    exact next ex.ret _ _ _ (he.bind _ (Read.get_lt _)) (both_fits ha hb na nb f o _)
  · obtain ⟨ok,h⟩ := go h
    cases h
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨eq,hx⟩,hy⟩ := ok
    cases eq_of_beq eq
    simp only [Flow.eval]
    rw [f.like hx,f.like hy,next ex.ret _ _ _ he f]
  · obtain ⟨ok,h⟩ := go h
    cases h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨rfl,rfl⟩,hd⟩,ht⟩ := ok
    simp only [Flow.eval]
    rw [map_same (f.has hd),map_same (f.has ht),next ex.ret _ _ _ he f]
  · obtain ⟨ok,h⟩ := go h
    cases h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,hi⟩ := ok
    simp only [Flow.eval]
    rw [f.like hi,next ex.ret _ _ _ he f]
  · cases h
    exact next ex.ret _ _ _ he f
  · obtain ⟨ok,h⟩ := go h
    obtain ⟨o,rfl,rfl⟩ := bind h
    cases Nat.eq_of_beq_eq_true ok
    simp only [Flow.eval]
    exact next ex.ret _ _ _ (he.bind _ (loadWord_lt _ _)) (both_fits ha hb na nb f o _)
  · obtain ⟨ok,h⟩ := go h
    obtain ⟨o,rfl,rfl⟩ := bind h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,rfl⟩,has⟩ := ok
    simp only [Flow.eval]
    rw [map_same (f.has has)]
    exact recovered_same fun d a lt => next d _ _ _ (he.bind _ lt) (both_fits ha hb na nb f o _)
  · obtain ⟨ok,h⟩ := go h
    obtain ⟨o,rfl,rfl⟩ := bind h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨rfl,rfl⟩,hq⟩,hx⟩ := ok
    simp only [Flow.eval]
    rw [input_map (f.has hx)]
    exact ask_map (f.has hq) fun d a s le => next d _ _ _ (he.bind _ (Nat.lt_of_le_of_lt le (by decide))) (both_fits ha hb na nb f o _)
  · obtain ⟨ok,h⟩ := go h
    obtain ⟨o,rfl,rfl⟩ := bind h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,has⟩ := ok
    simp only [Flow.eval]
    exact look_map (f.has has) fun n lt => next ex.ret _ _ _ (he.bind _ lt) (both_fits ha hb na nb f o _)
  · obtain ⟨ok,h⟩ := go h
    obtain ⟨u,o,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    obtain ⟨hx,ho⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Flow.eval]
    rw [f.like hx,f.like ho,← boths_length _ _ o]
    congr 1
    funext bs
    exact next ex.ret _ _ _ (assigned_lt _ _ he (pick_word _ _))
      ((boths_fits ha hb na nb _ _ _ f o).resolve_right fun ne => ne (pick_length _ _).symm)
  · obtain ⟨ok,h⟩ := go h
    obtain ⟨o,rfl,rfl⟩ := bind h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨rfl,rfl⟩,hx⟩,hs⟩,hi⟩ := ok
    simp only [Flow.eval]
    rename_i salt _ _ _ _ _ _ _
    have salts : (salt.map st.at_).map (value g' cd e') = salt.map (value g cd e) := by
      cases salt with
      | none => rfl
      | some x => simp only [Option.map_some]; rw [f.has hs x (by simp)]
    rw [init_map (f.has hi),salts,f.like hx]
    exact creates_same fun d a s lt => next d _ _ _ (he.bind _ (Nat.lt_trans lt (by decide))) (both_fits ha hb na nb f o _)
  · obtain ⟨ok,h⟩ := go h
    obtain ⟨o,rfl,rfl⟩ := bind h
    simp only [Flow.eval]
    rw [f.like ok]
    split
    · exact next ex.ret _ _ _ (he.bind _ (replyAt_lt _ _)) (both_fits ha hb na nb f o _)
    · rfl
  · obtain ⟨ok,h⟩ := go h
    obtain ⟨o,rfl,rfl⟩ := bind h
    simp only [Flow.eval]
    rw [f.like ok]
    exact next ex.ret _ _ _ (he.bind _ (Nat.mod_lt _ pos)) (both_fits ha hb na nb f o _)
  · cases h

include ha hb na nb in
/-- What `mirror` knows is enough for the steps of a buffer. -/
private theorem mirrors_law {more} (wa : g.all wordy = true) (wb : g'.all wordy = true) :
    m.mirrors.Law (value g cd) (value g' cd) fun st e e' => st.Fits more (value g cd e) (value g' cd e') ∧ Bounded e' where
  has h x := h.1.has (xs := [_]) (Bool.and_eq_true_iff.mpr ⟨x,rfl⟩) _ List.mem_cons_self
  words lt := lt
  count h x le := by
    refine Nat.lt_of_le_of_lt le ?_
    rw [h.1.has (xs := [_]) (Bool.and_eq_true_iff.mpr ⟨x,rfl⟩) _ List.mem_cons_self]
    exact value_lt wb h.2 cd _
  learn {st e e'} x y h := by
    show Twin.Fits ((Twin.run m x y 1 st).getD st) _ _ _ ∧ _
    cases o : Twin.run m x y 1 st with
    | none => exact h
    | some st' => exact ⟨h.1.run (graphs ha hb cd e e') 1 o,h.2⟩
  both h o lt := ⟨both_fits ha hb na nb h.1 o _,h.2.bind _ lt⟩
  apart h o _ lt := ⟨apart_fits na nb h.1 o _ _,h.2.bind _ lt⟩
  fill {st e e'} a a' h := ⟨by
    rw [funext (fill_value wa cd e a),funext (fill_value wb cd e' a')]; exact h.1,h.2⟩

private theorem same_end {more} {st : Twin} {a b : Flow} {ex : Extra} {k k' : Tail} {e e' : Kernel.Env} {s : Own}
    (h : st.ends a b = true) (f : st.Fits more (value g cd e) (value g' cd e')) :
    a.eval (value g cd) cd ex k e s = b.eval (value g' cd) cd ex k' e' s := by
  unfold Twin.ends at h
  split at h <;> (try simp only [Bool.and_eq_true,decide_eq_true_eq] at h)
  · obtain ⟨rfl,has⟩ := h
    simp only [Flow.eval]; rw [input_map (f.has has)]
  · obtain ⟨rfl,has⟩ := h
    simp only [Flow.eval]; rw [map_same (f.has has)]
  · obtain ⟨rfl,has⟩ := h
    simp only [Flow.eval]; rw [map_same (f.has has)]
  · obtain ⟨rfl,has⟩ := h
    simp only [Flow.eval]; rw [map_same (f.has has)]
  · obtain ⟨rfl,has⟩ := h
    simp only [Flow.eval]; rw [f.has has _ List.mem_cons_self]
  · subst h; rfl
  · cases h

/-- What the second flow does once it is through: the flows of `ks`, and `k`. -/
private def onto (v : Kernel.Env → Nat → Nat) (cd : TxCall) (ex : Extra) (k : Tail) : List Flow → Tail
  | [] => k
  | r::ks => r.eval v cd ex (onto v cd ex k ks)

private theorem onto_ret {v cd k} {ex : Extra} (d) : ∀ {ks : List Flow}, (∀ r ∈ ks, r.deaf = true) →
    onto v cd {ex with ret := d} k ks = onto v cd ex k ks
  | [],_ => rfl
  | r::ks,h => by
    unfold onto
    rw [onto_ret d fun r m => h r (List.mem_cons_of_mem _ m),deaf_eval _ _ _ _ _ _ (h r List.mem_cons_self)]

private theorem any_true {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) : ∃ x, o = some x ∧ p x = true := by
  simpa only [Option.any_eq_true] using h

private theorem meet_fits {st from_ : Twin} {more : List Images} {w : Meet} {A B : Nat → Nat}
    (h : st.Fits (from_.toImages::(from_.kept ++ more)) A B) (u : st.under w = true) : (w.twin from_).Fits more A B := by
  simp only [Twin.under,Bool.and_eq_true,List.all_eq_true] at u
  obtain ⟨⟨top,tip⟩,on⟩ := u
  have top := Nat.ble_eq.mp top
  have tip := Nat.ble_eq.mp tip
  have inner : ∀ t ∈ from_.toImages::(from_.kept ++ more), t ∈ st.kept ++ from_.toImages::(from_.kept ++ more) :=
    fun t mem => List.mem_append_right _ mem
  obtain ⟨under,rest⟩ := List.pairwise_cons.mp h.nested
  have rest := (List.pairwise_append.mp rest).2.1
  have low := under _ (inner _ List.mem_cons_self)
  have go : ∀ (ps : List (Nat × Nat)) (t : Trie Nat),
      (∀ p ∈ ps, (st.like p.1 p.2 = true ∧ Nat.blt p.1 w.top = true) ∧ Nat.blt p.2 w.tip = true) →
      Knows t w.top w.tip A B → Knows (ps.foldl (fun t p => t.put (p.1+1) p.1 p.2) t) w.top w.tip A B := by
    intro ps
    induction ps with
    | nil => intro _ _ h; exact h
    | cons p ps ih =>
      intro t ok k
      obtain ⟨⟨l,a⟩,b⟩ := ok p List.mem_cons_self
      exact ih _ (fun q mem => ok q (List.mem_cons_of_mem _ mem)) (k.put (Nat.blt_eq.mp a) (Nat.blt_eq.mp b) (h.like l))
  refine ⟨fun t mem => ?_,List.pairwise_cons.mpr ⟨fun t mem => ?_,(List.pairwise_cons.mp rest).2⟩⟩
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact go _ _ on ((h.all _ (List.mem_cons_of_mem _ (inner _ List.mem_cons_self))).up (Nat.le_trans low.1 top)
        (Nat.le_trans low.2 tip) (fun _ _ => rfl) (fun _ _ => rfl))
    · exact h.all t (List.mem_cons_of_mem _ (inner t (List.mem_cons_of_mem _ mem)))
  · have u := under t (inner t (List.mem_cons_of_mem _ mem))
    exact ⟨Nat.le_trans u.1 top,Nat.le_trans u.2 tip⟩

/-- What `goal` asks for at the end, with what was known before it. -/
private def Aim.Met (g g' : Nodes) (cd : TxCall) (more : List Images) (e e' : Kernel.Env) : Aim → Prop
  | .meet w => ∃ st : Twin, st.Fits more (value g cd e) (value g' cd e') ∧ st.under w = true
  | .turn js js' => js.map e.word = js'.map e'.word

private def Reached (goal : Option Aim) (g g' : Nodes) (cd : TxCall) (k k' : Tail) (more : List Images) : Prop :=
  ∀ e e' s, Bounded e' → (∀ w, goal = some w → w.Met g g' cd more e e') → k e s = k' e' s

include ha hb na nb in
theorem mirror_ok (wa : g.all wordy = true) (hw : g'.all wordy = true) : ∀ (t : Track) (st : Twin)
    (goal : Option Aim) (more : List Images) (ks : List Flow) (a b : Flow) (ex : Extra) (k k' : Tail) (e e' : Kernel.Env) (s : Own),
    mirror m t st goal ks a b = true → st.Fits more (value g cd e) (value g' cd e') → Bounded e' → (∀ r ∈ ks, r.deaf = true) →
    Reached goal g g' cd k k' more →
    a.eval (value g cd) cd ex k e s = b.eval (value g' cd) cd ex (onto (value g' cd) cd ex k' ks) e' s := by
  intro t
  induction t with
  | stop =>
    intro st goal more ks a b ex k k' e e' s h f he _ ends
    unfold mirror at h
    split at h
    · exact ends e e' s he fun _ eq => by cases eq; exact ⟨st,f,h⟩
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨rfl,rfl,rfl,len,both,nd,nd'⟩,has⟩ := h
      simp only [Flow.eval,onto]
      have words (zs : List Nat) : ∀ y ∈ zs.map (value g' cd e'), y < W := fun y mem => by
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem; exact value_lt hw he cd x
      refine ends _ _ s (assigned_lt _ _ he (words _)) fun _ eq => ?_
      cases eq
      show List.map _ _ = List.map _ _
      rw [map_same (f.has has),map_assign nd (by simpa using len.symm),map_assign nd' (by simpa using (both.symm.trans len.symm))]
    · exact ends e e' s he fun _ eq => by cases eq
    · exact same_end h f
  | see ps t ih =>
    intro st goal more ks a b ex k k' e e' s h f he quiet ends
    obtain ⟨st',o,h⟩ := any_true h
    exact ih _ _ _ _ _ _ _ _ _ _ _ _ h (f.see (graphs ha hb cd e e') o) he quiet ends
  | hold t ih =>
    intro st goal more ks a b ex k k' e e' s h f he quiet ends
    refine ih _ _ _ _ _ _ _ _ _ _ _ _ h (f.again rfl) he quiet ends
  | drop t ih =>
    intro st goal more ks a b ex k k' e e' s h f he quiet ends
    unfold mirror at h
    split at h
    · rename_i k kept eq
      obtain ⟨all,nested⟩ := f
      rw [eq] at all nested
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ h ⟨fun t mem => all t (List.mem_cons_of_mem _ mem),(List.pairwise_cons.mp nested).2⟩ he quiet ends
    · cases h
  | param x t ih =>
    intro st goal more ks a b ex k k' e e' s h f he quiet ends
    unfold mirror at h
    split at h
    · obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨st',o,h⟩ := any_true h
      simp only [Flow.eval]
      have lt := value_lt hw he cd
      rw [Nat.mod_eq_of_lt (lt _),← f.like l]
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ h (alone_fits hb nb f (f.below l) o) (he.bind _ (by rw [f.like l]; exact lt _)) quiet ends
    · cases h
  | back t ih =>
    intro st goal more ks a b ex k k' e e' s h f he quiet ends
    unfold mirror at h
    split at h
    · simp only [Flow.eval]
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ h f he (fun r mem => quiet r (List.mem_cons_of_mem _ mem)) ends
    · cases h
  | skip t ih =>
    intro st goal more ks a b ex k k' e e' s h f he quiet ends
    unfold mirror at h
    split at h
    · simp only [Flow.eval]
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ h f he quiet ends
    · cases h
  | step t ih =>
    intro st goal more ks a b ex k k' e e' s h f he quiet ends
    obtain ⟨⟨st',a',b'⟩,o,h⟩ := any_true h
    refine along_ok ha hb na nb o f he fun d e e' s he f => ?_
    rw [← onto_ret d quiet]
    exact ih _ _ _ _ _ _ _ _ _ _ _ _ h f he quiet ends
  | fill t ih =>
    intro st goal more ks a b ex k k' e e' s h f he quiet ends
    unfold mirror at h
    split at h
    · simp only [Flow.eval]
      refine Pairing.built_ok (mirrors_law ha hb na nb wa hw (more := more)) _ cd ex s h ⟨f,he⟩
        fun d st e e' s h r => ?_
      rw [← onto_ret d quiet]
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ h r.1 r.2 quiet ends
    · cases h
  | fork t u iht ihu =>
    intro st goal more ks a b ex k k' e e' s h f he quiet ends
    unfold mirror at h
    split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨l,hp⟩,hq⟩ := h
      simp only [Flow.eval]
      rw [f.like l]
      split
      · exact ihu _ _ _ _ _ _ _ _ _ _ _ _ hq f he quiet ends
      · exact iht _ _ _ _ _ _ _ _ _ _ _ _ hp f he quiet ends
    · rename_i r
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨l,deaf⟩,hp⟩,hq⟩ := h
      have quiet : ∀ q ∈ r :: ks, q.deaf = true := fun q mem => (List.mem_cons.mp mem).elim (by rintro rfl; exact deaf) (quiet q)
      simp only [Flow.eval]
      rw [f.like l]
      split
      · exact ihu _ _ _ _ _ _ _ _ _ _ _ _ hq f he quiet ends
      · exact iht _ _ _ _ _ _ _ _ _ _ _ _ hp f he quiet ends
    · cases h
  | meet on top tip t u v iht ihu ihv =>
    intro st goal more ks a b ex k k' e e' s h f he quiet ends
    unfold mirror at h
    split at h
    · rename_i i p q r i' p' q' r'
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨l,hp⟩,hq⟩,hr⟩ := h
      simp only [Flow.eval]
      rw [f.like l]
      have after : Reached (some (.meet ⟨on,top,tip⟩)) g g' cd (r.eval (value g cd) cd ex k)
          (r'.eval (value g' cd) cd ex (onto (value g' cd) cd ex k' ks)) (st.toImages::(st.kept ++ more)) := by
        intro e e' s he h
        obtain ⟨st',f,u⟩ := h _ rfl
        exact ihv _ _ _ _ _ _ ex k k' e e' s hr (meet_fits f u) he quiet ends
      have inside : Twin.Fits {st with kept := []} (st.toImages::(st.kept ++ more)) (value g cd e) (value g' cd e') :=
        f.again rfl
      split
      · exact ihu _ _ _ _ _ _ _ _ _ _ _ _ hq inside he (fun _ mem => by cases mem) after
      · exact iht _ _ _ _ _ _ _ _ _ _ _ _ hp inside he (fun _ mem => by cases mem) after
    · cases h
  | turns t u iht ihu =>
    intro st goal more ks a b ex k k' e e' s h f he quiet ends
    unfold mirror at h
    split at h
    · rename_i h1 p q h2 p' q'
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨count,xs⟩,quits⟩,has⟩,h⟩ := h
      obtain ⟨st2,o,h⟩ := any_true h
      obtain ⟨st1,o1,o2⟩ := Option.bind_eq_some_iff.mp o
      obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp h
      have env (x ys) (lt : x < W) : st2.Fits more (value g cd (h1.env e x ys)) (value g' cd (h2.env e' x ys)) ∧
          Bounded (h2.env e' x ys) :=
        carried_fits ha hb na nb _ _ ys (both_fits ha hb na nb f o1 x) (he.bind _ lt) o2
      have top : value g cd e h1.count < W := by rw [f.like count]; exact value_lt hw he cd _
      simp only [Flow.eval]
      refine loop_same s (f.like count) (by rw [xs]; exact (map_same (f.has has)).symm) quits
        (fun x ys K K' lt same s => ?_) fun x ys s le _ => ?_
      · obtain ⟨f,he⟩ := env x ys (Nat.lt_trans lt top)
        refine iht _ _ _ _ _ _ _ _ _ _ _ _ hp (f.again rfl) he (fun _ mem => by cases mem) fun e e' s _ eq => ?_
        exact same _ _ s (eq _ rfl)
      · obtain ⟨f,he⟩ := env x ys (Nat.lt_of_le_of_lt le top)
        exact ihu _ _ _ _ _ _ _ _ _ _ _ _ hq f he quiet ends
    · cases h

/-- What is known before both choose. -/
def Match.next (m : Match) (t : Track) (st : Twin) : Twin := match t with
  | .see ps _ => (Twin.see m ps st).getD st
  | _ => st

/-- What is left for one side of a `choose` in both. -/
def Track.side (yes : Bool) : Track → Track
  | .fork t u | .see _ (.fork t u) => cond yes t u
  | _ => .stop

/-- Both choose alike here. -/
def Match.splits (m : Match) (t : Track) (st : Twin) (a b : Flow) : Bool := match a,b with
  | .choose i _ _,.choose j _ _ => match t with
    | .fork _ _ => st.like i j
    | .see ps (.fork _ _) => (Twin.see m ps st).any (·.like i j)
    | _ => false
  | _,_ => false

/-- The two sides of a `choose` in both, checked apart. -/
theorem mirror_fork {t : Track} {st : Twin} {goal : Option Aim} {ks : List Flow} {a b : Flow} (first : m.splits t st a b = true)
    (yes : mirror m (t.side true) (m.next t st) goal ks (a.onto true) (b.onto true) = true)
    (no : mirror m (t.side false) (m.next t st) goal ks (a.onto false) (b.onto false) = true) :
    mirror m t st goal ks a b = true := by
  unfold Match.splits at first
  split at first
  · split at first
    · simp only [mirror,Bool.and_eq_true]
      exact ⟨⟨first,yes⟩,no⟩
    · obtain ⟨st',o,l⟩ := any_true first
      simp only [Match.next,o,Option.getD_some] at yes no
      simp only [mirror,o,Option.any_some,Bool.and_eq_true]
      exact ⟨⟨l,yes⟩,no⟩
    · cases first
  · cases first

/-! ### `mirror` in parts

A way is cut after any number of steps with one way on, and what is known there
is written down. A `choose`, a `branch` and a loop go on in parts of their own. -/

/-- What `n` steps with one way on leave of a track. -/
def Track.past : Track → Nat → Track
  | t,0 => t
  | .see _ t,n+1 | .hold t,n+1 | .drop t,n+1 | .param _ t,n+1 | .back t,n+1 | .skip t,n+1 | .step t,n+1 => t.past n
  | t,_ => t

/-- What they leave of both flows, and of what follows the arms around. -/
def Track.lead : Track → Nat → List Flow → Flow → Flow → List Flow × Flow × Flow
  | .see _ t,n+1,ks,a,b | .hold t,n+1,ks,a,b | .drop t,n+1,ks,a,b => t.lead n ks a b
  | .param _ t,n+1,ks,a,b => t.lead n ks a (b.drop 1)
  | .back t,n+1,ks,a,_ => t.lead n ks.tail a (ks.headD .pass)
  | .skip t,n+1,ks,a,b => t.lead n ks (a.drop 1) b
  | .step t,n+1,ks,a,b => t.lead n ks (a.drop 1) (b.drop 1)
  | _,_,ks,a,b => (ks,a,b)

/-- What is known after them, if both flows take them alike. -/
def Match.paces (m : Match) : Track → Nat → Twin → List Flow → Flow → Flow → Option Twin
  | _,0,st,_,_,_ => some st
  | .see ps t,n+1,st,ks,a,b => (Twin.see m ps st).bind fun st => m.paces t n st ks a b
  | .hold t,n+1,st,ks,a,b => m.paces t n {st with kept := st.toImages::st.kept} ks a b
  | .drop t,n+1,st,ks,a,b => match st.kept with
    | k::kept => m.paces t n ⟨k,kept⟩ ks a b
    | [] => none
  | .param x t,n+1,st,ks,a,b => match b with
    | .alias y q b => cond (st.like x y) ((st.alone m x q).bind fun st => m.paces t n st ks a b) none
    | _ => none
  | .back t,n+1,st,ks,a,b => match b,ks with
    | .pass,r::ks => m.paces t n st ks a r
    | _,_ => none
  | .skip t,n+1,st,ks,a,b => match a with
    | .method a => m.paces t n st ks a b
    | _ => none
  | .step t,n+1,st,ks,a,b => (st.along m a b).bind fun (st,a,b) => m.paces t n st ks a b
  | _,_,_,_,_,_ => none

private theorem drop_zero (p : Flow) : p.drop 0 = p := by cases p <;> rfl

private theorem along_drop {m : Match} {st st' : Twin} {a b a' b' : Flow} (h : st.along m a b = some (st',a',b')) :
    a' = a.drop 1 ∧ b' = b.drop 1 := by
  unfold Twin.along at h
  split at h
  all_goals first
    | (cases h; simp only [Flow.drop,drop_zero,and_self]; done)
    | (obtain ⟨_,h⟩ := of_cond h
       first
         | (cases h; simp only [Flow.drop,drop_zero,and_self]; done)
         | (obtain ⟨_,_,h⟩ := Option.map_eq_some_iff.mp h; cases h; simp only [Flow.drop,drop_zero,and_self]; done))
    | cases h

theorem mirror_past {m : Match} {goal : Option Aim} (n : Nat) {st' : Twin} : ∀ {t : Track} {st : Twin} {ks : List Flow} {a b : Flow},
    m.paces t n st ks a b = some st' →
    mirror m (t.past n) st' goal (t.lead n ks a b).1 (t.lead n ks a b).2.1 (t.lead n ks a b).2.2 = true →
    mirror m t st goal ks a b = true := by
  induction n with
  | zero => intro t st ks a b h rest; cases t <;> (cases h; exact rest)
  | succ n ih =>
    intro t st ks a b h rest
    cases t with
    | see ps t =>
      obtain ⟨s,o,h⟩ := Option.bind_eq_some_iff.mp h
      simp only [mirror,o,Option.any_some]; exact ih h rest
    | hold t => exact ih (t := t) h rest
    | drop t =>
      unfold Match.paces at h
      unfold mirror
      split at h
      · exact ih h rest
      · cases h
    | param x t =>
      unfold Match.paces at h
      split at h
      · obtain ⟨l,h⟩ := of_cond h
        obtain ⟨s,o,h⟩ := Option.bind_eq_some_iff.mp h
        simp only [mirror,l,o,Option.any_some,Bool.true_and]; simp only [Track.past,Track.lead,Flow.drop,drop_zero] at rest; exact ih h rest
      · cases h
    | back t =>
      unfold Match.paces at h
      split at h
      · exact ih (t := t) h rest
      · cases h
    | skip t =>
      unfold Match.paces at h
      split at h
      · simp only [Track.past,Track.lead,Flow.drop,drop_zero] at rest; exact ih (t := t) h rest
      · cases h
    | step t =>
      obtain ⟨⟨s,a',b'⟩,o,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl,rfl⟩ := along_drop o
      simp only [mirror,o,Option.any_some]; exact ih h rest
    | _ => cases h

/-- What a track says of an arm or a turn, and of what follows. -/
def Track.arm (yes : Bool) : Track → Track
  | .meet _ _ _ t u _ => cond yes t u
  | .turns t _ => t
  | t => t

def Track.after : Track → Track
  | .meet _ _ _ _ _ v => v
  | .turns _ u => u
  | t => t

def Track.mark : Track → Meet
  | .meet on top tip .. => ⟨on,top,tip⟩
  | _ => ⟨[],0,0⟩

/-- Both have a `branch` here. -/
def Match.joins (t : Track) (st : Twin) (a b : Flow) : Bool := match t,a,b with
  | .meet ..,.branch i _ _ _,.branch j _ _ _ => st.like i j
  | _,_,_ => false

theorem mirror_meet {t : Track} {st : Twin} {goal : Option Aim} {ks : List Flow} {a b : Flow} (first : Match.joins t st a b = true)
    (yes : mirror m (t.arm true) {st with kept := []} (some (.meet t.mark)) [] (a.arm true) (b.arm true) = true)
    (no : mirror m (t.arm false) {st with kept := []} (some (.meet t.mark)) [] (a.arm false) (b.arm false) = true)
    (rest : mirror m t.after (t.mark.twin st) goal ks (a.onto true) (b.onto true) = true) : mirror m t st goal ks a b = true := by
  unfold Match.joins at first
  split at first
  · simp only [mirror,Bool.and_eq_true]; exact ⟨⟨⟨first,yes⟩,no⟩,rest⟩
  · cases first

/-- What is known in a loop of both. -/
def Match.entered (m : Match) (t : Track) (st : Twin) (a b : Flow) : Option Twin := match t,a,b with
  | .turns _ _,.loop h _ _,.loop h' _ _ => cond (st.like h.count h'.count && decide (h'.xs = h.xs.map st.at_) && decide (h.quits = h'.quits) && st.has h.xs)
      ((st.both m h.i h'.i).bind (Twin.boths m h.js h'.js)) none
  | _,_,_ => none

def Flow.aim : Flow → Flow → Aim
  | .loop h _ _,.loop h' _ _ => .turn h.js h'.js
  | _,_ => .turn [] []

theorem mirror_turns {t : Track} {st st' : Twin} {goal : Option Aim} {ks : List Flow} {a b : Flow} (first : m.entered t st a b = some st')
    (turn : mirror m (t.arm true) {st' with kept := []} (some (a.aim b)) [] a.inside b.inside = true)
    (rest : mirror m t.after st' goal ks (a.onto true) (b.onto true) = true) : mirror m t st goal ks a b = true := by
  unfold Match.entered at first
  split at first
  · obtain ⟨c,first⟩ := of_cond first
    simp only [mirror,Bool.and_eq_true] at c ⊢
    refine ⟨c,?_⟩
    rw [first,Option.any_some,Bool.and_eq_true]
    exact ⟨turn,rest⟩
  · cases first

/-- The first chooses, and the second has a `branch` with the rest of both
    ways once. -/
def Match.opens (t : Track) (st : Twin) (a b : Flow) : Bool := match t,a,b with
  | .fork _ _,.choose i _ _,.branch j _ _ r => st.like i j && r.deaf
  | _,_,_ => false

theorem mirror_open {t : Track} {st : Twin} {goal : Option Aim} {ks : List Flow} {a b : Flow} (first : Match.opens t st a b = true)
    (yes : mirror m (t.side true) st goal (b.onto true::ks) (a.onto true) (b.arm true) = true)
    (no : mirror m (t.side false) st goal (b.onto true::ks) (a.onto false) (b.arm false) = true) : mirror m t st goal ks a b = true := by
  unfold Match.opens at first
  split at first
  · obtain ⟨l,d⟩ := Bool.and_eq_true_iff.mp first
    simp only [mirror,Bool.and_eq_true]; exact ⟨⟨⟨l,d⟩,yes⟩,no⟩
  · cases first

end mirror

/-- An entry whose steps are those of another. -/
theorem mirror_same {a b : Entry} {m : Match} {t : Track} (ha : CtxOk a.nodes m.a) (hb : CtxOk b.nodes m.b)
    (na : named 0 a.nodes = true) (nb : named 0 b.nodes = true) (from_ : a.nodes.all wordy = true)
    (words : b.nodes.all wordy = true)
    (ok : mirror m t {} none [] a.body b.body = true) : b.Same a := by
  intro image args
  funext cd s
  unfold Entry.runWith Flow.run
  exact (mirror_ok ha hb na nb from_ words t {} none [] [] a.body b.body _ _ _ _ _ s ok
    ⟨fun t mem x y e => (by cases List.mem_singleton.mp mem; cases e),List.pairwise_singleton _ _⟩
    (fun _ => (by decide : 0 < W)) (fun _ mem => by cases mem) (fun _ _ _ _ _ => rfl)).symm

/-- info: 'Tarn.Tx.DAG.mirror_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mirror_same

end Tarn.Tx.DAG
