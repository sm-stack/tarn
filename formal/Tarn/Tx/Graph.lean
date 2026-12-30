/- One upper certificate per entry. All boundary operands are positions
   in that same graph. No instruction builds an expression tree. -/
import Tarn.Tx.Piece
import Tarn.Proof.Rewrite
import Tarn.Proof.Refine

namespace Tarn.Tx

/-- A closed call on whole words. Short output is padded on the right.
    Failure reverts even when the continuation ignores the result. -/
def precompile (p : Precompile) (xs : List Nat) : Tx Nat := fun cd own =>
  match precompileWord cd.toCall p (wordsBytes xs) with
  | none => .reverts []
  | some w => .pure w own

/-- The source spelling used by existing signature checks. Keep its
    flatMap equation available to contracts that unfold it. -/
def recover (h v r s : Nat) : Tx Nat := fun cd own =>
  match precompileWord cd.toCall .ecRecover ([h,v,r,s].flatMap wordBytes) with
  | none => .reverts []
  | some w => .pure w own

end Tarn.Tx

namespace Tarn.Tx.DAG

open Kernel

abbrev Nodes := List Kernel.Node

/-- Every second element, from the first on or from the second. -/
def halve {α : Type} : List α → Bool → List α
  | [],_ => []
  | a::l,b => cond b (a :: halve l false) (halve l true)

private def build {α : Type} : Nat → List α → Trie α
  | n+1,a::l => .node (some a) (build n (halve l true)) (build n (halve l false))
  | _,_ => .nil

/-- `halve` and `build` by their recursors. The kernel takes one step for an
    element, and only for what a lookup needs. -/
private noncomputable def halve' {α : Type} (l : List α) : Bool → List α :=
  List.rec (fun _ => []) (fun a _ ih b => cond b (a :: ih false) (ih true)) l

private noncomputable def build' {α : Type} (n : Nat) : List α → Trie α :=
  Nat.rec (fun _ => .nil) (fun _ ih l => List.casesOn l .nil fun a l =>
    .node (some a) (ih (halve' l true)) (ih (halve' l false))) n

@[csimp] private theorem halve_eq : @halve' = @halve := by
  funext α l
  induction l with
  | nil => rfl
  | cons a l ih => funext b; show cond b (a :: halve' l false) (halve' l true) = _; rw [ih]; rfl

@[csimp] private theorem build_eq : @build' = @build := by
  funext α n
  induction n with
  | zero => funext l; rfl
  | succ n ih =>
    funext l
    cases l with
    | nil => rfl
    | cons a l =>
      show Trie.node (some a) (build' n (halve' l true)) (build' n (halve' l false)) = _
      rw [ih,halve_eq]; rfl

/-- The trie with element `i` at position `i`. -/
def index {α : Type} (xs : List α) : Trie α := build' xs.length xs

def bare (g : Nodes) : Ctx := ⟨index g,g.length,.nil,0,[],[]⟩

structure Witness where
  low : Nodes
  ids : List Nat
  mid : Nodes
  rewrite : List Nat
  facts : List Kernel.Entry
  links : List Nat

def Witness.graph (w : Witness) : Graph := ⟨index w.low,w.low.length⟩
def Witness.cert (w : Witness) (src : Nodes) : Simplify.Cert := ⟨bare src,bare w.mid,index w.rewrite⟩
def Witness.atN (w : Witness) := mw (index w.ids)
def Witness.frame (w : Witness) : Kernel.Frame := ⟨List.replicate (w.mid.length+w.ids.length) W,[],[]⟩

-- Pair every possible boundary operand through the two stock certificates.
-- Effect edges are discharged by Flow. Their results here are wvar leaves.
def pairs (w : Witness) : Nat → Bool
  | 0 => true
  | n+1 => outsOk P (bare w.mid) (index w.facts) w.facts.length
      [mw (index w.rewrite) n] [w.atN n] [mw (index w.links) n] && pairs w n

def upper (src : Nodes) (w : Witness) :=
  Kernel.graphOk src (index src) src.length &&
  Kernel.graphOk w.mid (index w.mid) w.mid.length &&
  Kernel.graphOk w.low (index w.low) w.low.length &&
  Simplify.checks (w.cert src) [] none 0 src.length &&
  factsOk P w.frame (bare w.mid) (bare w.low) (index w.facts) 0 w.facts.length &&
  pairs w src.length

abbrev value (g : Nodes) (cd : TxCall) (e : Kernel.Env) :=
  Kernel.den P cd.toCall Kernel.noLoops e g

def Bounded (e : Kernel.Env) := ∀ j, e.word j < W

private theorem wordsBound {e : Kernel.Env} (h : Bounded e) (n : Nat) :
    EnvRel P (List.replicate n W) e e := by
  refine ⟨?_,rfl,h _⟩
  intro j b hb
  have eq : b = W := by
    clear h
    induction n generalizing j with
    | zero => cases j <;> contradiction
    | succ n ih =>
      rw [List.replicate_succ] at hb
      cases j with
      | zero => cases hb; rfl
      | succ j => exact ih j hb
  subst b
  exact ⟨rfl,Nat.le_of_lt (h j),fun _ => ⟨rfl,h j⟩⟩

structure Valid (src : Nodes) (w : Witness) : Prop where
  given : CtxOk src (bare src)
  low : CtxOk w.low (bare w.low)
  refines : ∀ cd e i, Bounded e → i < src.length → value w.low cd e (w.atN i) = value src cd e i

private local instance : Modulus P := ⟨by decide, by decide⟩

/-! ### Tries written out

The kernel builds `index xs` anew in each declaration that looks into it. A
`Tries` has them as literals: three are checked once to be of their graphs,
`ids` once to be the index, and the others are proposals like the lists. -/

private theorem halve_get {α : Type} : ∀ (l : List α) (b : Bool) (i : Nat), (halve l b)[i]? = l[2*i + cond b 0 1]?
  | [],_,_ => by simp [halve]
  | _::_,true,0 => rfl
  | _::l,true,i+1 => by
    show (halve l false)[i]? = _
    rw [halve_get l false i]; simp [Nat.mul_add]
  | _::l,false,i => by
    show (halve l true)[i]? = _
    rw [halve_get l true i]; simp

private theorem halve_length {α : Type} : ∀ (l : List α) (b : Bool), (halve l b).length ≤ l.length
  | [],_ => Nat.le_refl _
  | _::l,true => Nat.succ_le_succ (halve_length l false)
  | _::l,false => Nat.le_succ_of_le (halve_length l true)

private theorem build_get {α : Type} : ∀ (n : Nat) (xs : List α) (i : Nat), xs.length ≤ n → (build n xs).get i = xs[i]?
  | 0,[],_,_ | _+1,[],_,_ => rfl
  | n+1,a::l,i,h => by
    have le (b) := Nat.le_trans (halve_length l b) (Nat.le_of_succ_le_succ h)
    simp only [build,Trie.get]
    rw [build_get n _ _ (le true),build_get n _ _ (le false),halve_get,halve_get]
    match i with
    | 0 => rfl
    | i+1 =>
      rw [show Nat.beq (i+1) 0 = false from rfl]
      simp only [Bool.cond_false,Bool.cond_true,List.getElem?_cons_succ]
      cases e : Nat.beq ((i+1)%2) 1 <;> simp only [Bool.cond_false,Bool.cond_true]
      · have := Nat.ne_of_beq_eq_false e
        congr 1; omega
      · have := Nat.eq_of_beq_eq_true e
        congr 1; omega

theorem index_get {α : Type} (xs : List α) (i : Nat) (_ : i < xs.length) : (index xs).get i = xs[i]? := by
  rw [index,build_eq]
  exact build_get _ xs i (Nat.le_refl _)

theorem index_ok (g : Nodes) : Kernel.graphOk g (index g) g.length = true := by
  have go : ∀ (xs : Nodes) (t : Trie Kernel.Node) (n : Nat), (∀ i, i < xs.length → t.get (n+i) = xs[i]?) →
      t.holds xs n = true := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons a xs ih =>
      intro t n h
      rw [Trie.holds,ih t (n+1) fun i lt => ?_]
      · have := h 0 (Nat.zero_lt_succ _)
        rw [Nat.add_zero] at this
        rw [this]; simp
      · rw [Nat.add_assoc,Nat.add_comm 1 i,h (i+1) (Nat.succ_lt_succ lt),List.getElem?_cons_succ]
  rw [Kernel.graphOk,go g _ 0 fun i lt => by rw [Nat.zero_add]; exact index_get g i lt]
  simp

theorem bare_ok (g : Nodes) : CtxOk g (bare g) := ⟨index_ok g,rfl⟩

def Graph.bare (x : Graph) : Ctx := ⟨x.nodes,x.size,.nil,0,[],[]⟩

structure Tries where
  src : Graph
  mid : Graph
  low : Graph
  rewrite : Trie Nat
  facts : Trie Kernel.Entry
  ids : Trie Nat
  links : Trie Nat

def Witness.tries (w : Witness) (src : Nodes) : Tries :=
  ⟨⟨index src,src.length⟩,⟨index w.mid,w.mid.length⟩,⟨index w.low,w.low.length⟩,
   index w.rewrite,index w.facts,index w.ids,index w.links⟩

-- Pair every operand of a boundary through the two stock certificates.
def pairsFrom (t : Tries) (facts lo : Nat) : Nat → Bool
  | 0 => true
  | n+1 => outsOk P t.mid.bare t.facts facts
      [mw t.rewrite (lo+n)] [mw t.ids (lo+n)] [mw t.links (lo+n)] && pairsFrom t facts lo n

/-- Three checks that go from an index over a count. Each can be checked a
    stretch at a time: the kernel keeps what it computes until a declaration
    ends, so a large graph gets several. -/
inductive Stretch where | rewrite | facts | pairs (count : Nat)

def Stretch.ok (t : Tries) (w : Witness) : Stretch → Nat → Nat → Bool
  | .rewrite => Simplify.checks ⟨t.src.bare,t.mid.bare,t.rewrite⟩ [] none
  | .facts => factsOk P w.frame t.mid.bare t.low.bare t.facts
  | .pairs count => pairsFrom t count

theorem Stretch.join {t w} (a : Stretch) {lo m : Nat} (h : a.ok t w lo m = true) :
    ∀ {n}, a.ok t w (lo+m) n = true → a.ok t w lo (m+n) = true
  | 0, _ => h
  | n+1, g => by
    have next := fun g => join a h (n := n) g
    rw [← Nat.add_assoc]
    cases a <;> simp only [Stretch.ok,Simplify.checks,factsOk,pairsFrom,Bool.and_eq_true] at * <;>
      exact ⟨Nat.add_assoc .. ▸ g.1,next g.2⟩

theorem valid_of {src w} (t : Tries) {n m : Nat} (size : n = src.length)
    (given : t.src.Valid src) (middle : t.mid.Valid w.mid) (lower : t.low.Valid w.low) (names : index w.ids = t.ids)
    (rewrite : Stretch.rewrite.ok t w 0 n = true) (facts : Stretch.facts.ok t w 0 m = true)
    (paired : (Stretch.pairs m).ok t w 0 n = true) : Valid src w := by
  subst size
  have hs : CtxOk src t.src.bare := ⟨given,rfl⟩
  have hm : CtxOk w.mid t.mid.bare := ⟨middle,rfl⟩
  have hl : CtxOk w.low t.low.bare := ⟨lower,rfl⟩
  refine ⟨bare_ok src,bare_ok w.low,?_⟩
  intro cd e i he lt
  have all := Simplify.passed rewrite
  have covered := covered_of facts
  rw [Nat.zero_add] at all covered
  have same := (Simplify.agree (μ := P) (cd := cd.toCall) (env := e) (g := src) (ir := w.mid)
    (L := Kernel.noLoops) (L' := Kernel.noLoops)
    ⟨fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩ hs hm
    (by intro j eq; contradiction) all).word lt
  have pair : outsOk P t.mid.bare t.facts m [mw t.rewrite i] [w.atN i] [mw t.links i] = true := by
    rw [Witness.atN,names]
    simp only [Stretch.ok] at paired
    generalize src.length = n at paired lt
    induction n with
    | zero => omega
    | succ n ih =>
      rw [pairsFrom,Nat.zero_add,Bool.and_eq_true] at paired
      by_cases eq : i = n
      · exact eq.symm ▸ paired.1
      · exact ih paired.2 (by omega)
  have out := refine_outs (cd := cd.toCall) (L := Kernel.noLoops) (Li := Kernel.noLoops)
    (F := w.frame) hm hl (wordsBound he _) ⟨by intros; contradiction,by intros; contradiction⟩
    covered _ _ _ pair
  exact (List.cons.inj out).1.trans same

theorem upper_ok {src w} (h : upper src w = true) : Valid src w := by
  simp only [upper,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨srcOk,midOk⟩,lowOk⟩,rew⟩,facts⟩,paired⟩ := h
  have whole : ∀ n, pairsFrom (w.tries src) w.facts.length 0 n = pairs w n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pairsFrom,pairs,ih,Nat.zero_add]; rfl
  exact valid_of (w.tries src) rfl srcOk midOk lowOk rfl rew facts ((whole _).trans paired)

def bindWord (e : Kernel.Env) (j a : Nat) : Kernel.Env :=
  {e with word := fun q => match Nat.beq q j with | true => a | false => e.word q}

theorem bindWord_eq (e : Kernel.Env) (j a : Nat) : bindWord e j a = {e with word := put e.word j a} := by
  unfold bindWord put
  congr
  funext q
  by_cases h : q = j
  · simp [h]
  · rw [show Nat.beq q j = false from beq_eq_false_iff_ne.mpr h]; simp [h]

/-- `e'` is `e` with words of `ids` bound again. -/
def Same (ids : List Nat) (e e' : Kernel.Env) : Prop :=
  ∃ f, e' = {e with word := f} ∧ ∀ j, j ∉ ids → f j = e.word j

/-- The environments that binding `ids` again leads to. -/
def Reach (ids : List Nat) (z : Kernel.Env → Prop) (e' : Kernel.Env) : Prop :=
  ∃ e, z e ∧ Same ids e e'

theorem Same.refl (ids e) : Same ids e e := ⟨e.word,rfl,fun _ _ => rfl⟩

theorem Same.symm {ids e e'} (h : Same ids e e') : Same ids e' e := by
  obtain ⟨f,rfl,hf⟩ := h
  exact ⟨e.word,rfl,fun j hj => (hf j hj).symm⟩

theorem Same.trans {xs ys zs e e' e''} (a : Same xs e e') (b : Same ys e' e'')
    (hx : ∀ j ∈ xs, j ∈ zs) (hy : ∀ j ∈ ys, j ∈ zs) : Same zs e e'' := by
  obtain ⟨f,rfl,hf⟩ := a
  obtain ⟨f',rfl,hf'⟩ := b
  exact ⟨f',rfl,fun j hj => (hf' j fun h => hj (hy j h)).trans (hf j fun h => hj (hx j h))⟩

theorem same_bind (e j a) : Same [j] e (bindWord e j a) :=
  ⟨_,bindWord_eq e j a,fun i hi => by simp only [List.mem_singleton] at hi; simp [put,hi]⟩

theorem reach_bind {z : Kernel.Env → Prop} {e} (h : z e) (j a) : Reach [j] z (bindWord e j a) :=
  ⟨e,h,same_bind e j a⟩

theorem reach_self {z : Kernel.Env → Prop} {e} (ids) (h : z e) : Reach ids z e := ⟨e,h,.refl _ _⟩

/-- Binding twice, as one binding of any list that covers both. -/
theorem reach_reach {xs ys zs} {z : Kernel.Env → Prop} (hx : ∀ j ∈ xs, j ∈ zs) (hy : ∀ j ∈ ys, j ∈ zs)
    (e) (h : Reach ys (Reach xs z) e) : Reach zs z e := by
  obtain ⟨b,⟨a,ha,s⟩,t⟩ := h
  exact ⟨a,ha,s.trans t hx hy⟩

theorem reach_more {xs ys} {z : Kernel.Env → Prop} (h : ∀ j ∈ xs, j ∈ ys) (e) (r : Reach xs z e) : Reach ys z e := by
  obtain ⟨a,ha,f,rfl,hf⟩ := r
  exact ⟨a,ha,f,rfl,fun j hj => hf j fun m => hj (h j m)⟩

theorem reach_step {j xs} {z : Kernel.Env → Prop} (e) (h : Reach xs (Reach [j] z) e) : Reach (j::xs) z e :=
  reach_reach (by simp) (fun _ h => List.mem_cons_of_mem _ h) e h

private def freeOf (j : Nat) : Kernel.Node → Bool
  | .wvar k | .var k | .pick _ _ k => k != j
  | _ => true

private theorem sameNode {nd j} (h : freeOf j nd = true)
    (cd : Call) (e : Kernel.Env) (a : Nat) (v av) :
    Kernel.evalNode P cd Kernel.noLoops (bindWord e j a) v av nd =
      Kernel.evalNode P cd Kernel.noLoops e v av nd := by
  cases nd <;> try rfl
  all_goals simp only [freeOf,bne_iff_ne] at h
  all_goals simp [Kernel.evalNode,bindWord_eq,put,h]

private theorem before (cd : Call) (e : Kernel.Env) (j a i : Nat) :
    ∀ (g : Nodes) (n : Nat) v av, (g.take n).all (freeOf j) = true → i < v.length + n →
    nth (Kernel.evalFrom P cd Kernel.noLoops (bindWord e j a) g v av).1 i =
    nth (Kernel.evalFrom P cd Kernel.noLoops e g v av).1 i
  | [], _, _, _, _, _ => rfl
  | _::_, 0, v, av, _, lt => by
    rw [Nat.add_zero] at lt
    rw [Kernel.evalFrom_prefix _ _ _ _ _ _ _ _ lt,Kernel.evalFrom_prefix _ _ _ _ _ _ _ _ lt]
  | x::xs, n+1, v, av, h, lt => by
    simp only [List.take_succ_cons,List.all_cons,Bool.and_eq_true] at h
    rw [Kernel.evalFrom, Kernel.evalFrom, sameNode h.1]
    apply before cd e j a i xs n _ _ h.2
    simp only [List.length_append,List.length_singleton]
    omega

/-- The nodes that read a word of the environment: the place of each and the
    number of its word. A check asks of many words whether the nodes below one
    read them. This list is one term, so the kernel goes along the graph once
    for all of them. -/
def words : Nodes → Nat → List (Nat × Nat)
  | [],_ => []
  | nd::g,i => match nd with
    | .wvar k | .var k | .pick _ _ k => (i,k) :: words g (i+1)
    | _ => words g (i+1)

/-- `p` holds of each word that is read below node `n`. -/
def below (p : Nat → Bool) (n : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | x::xs => cond (Nat.blt x.1 n) (p x.2 && below p n xs) true

/-- That is what a walk along the nodes finds. -/
theorem below_words {p : Nat → Bool} {q : Kernel.Node → Bool}
    (h : ∀ nd, q nd = match nd with | .wvar k | .var k | .pick _ _ k => p k | _ => true) (n : Nat) :
    ∀ (g : Nodes) (i : Nat), below p n (words g i) = (g.take (n-i)).all q
  | [],i => by rw [List.take_nil]; rfl
  | nd::g,i => by
    have ih := below_words h n g (i+1)
    by_cases lt : i < n
    · rw [show n-i = n-(i+1)+1 by omega,List.take_succ_cons,List.all_cons,← ih,h]
      cases nd <;> simp [words,below,Nat.blt_eq.mpr lt]
    · rw [show n-(i+1) = 0 by omega] at ih
      have no : Nat.blt i n = false := Bool.eq_false_iff.mpr fun h => lt (Nat.blt_eq.mp h)
      rw [show n-i = 0 by omega]
      cases nd <;> first | exact ih | simp [words,below,no]

-- Unknown memory is safe. Retain live stack slots only if rebinding
-- the result cannot change their interpretation.
def live (r : Nat) : Tag → Bool
  | .lit _ | .word _ | .kept _ => true
  | .is i => decide (i < r)
  | _ => false

def fresh (g : Nodes) (j r : Nat) (ts : List Tag) :=
  below (fun k => !Nat.beq k j) r (words g 0) && ts.all (live r)

private theorem free_below (g : Nodes) (j r : Nat) :
    below (fun k => !Nat.beq k j) r (words g 0) = (g.take r).all (freeOf j) :=
  below_words (fun nd => by cases nd <;> rfl) r g 0

abbrev Stack (g : Nodes) (cd : TxCall) (e : Kernel.Env) :=
  Rel (TagOk P cd.toCall Kernel.noLoops e g)

theorem rebind {g j r ts cd e st} (h : fresh g j r ts = true) (a : Nat)
    (hs : Stack g cd e ts st) : Stack g cd (bindWord e j a) ts st := by
  induction ts generalizing st with
  | nil => cases st <;> first | trivial | contradiction
  | cons t ts ih =>
    obtain ⟨x,xs,rfl,hx,ht⟩ := rel_cons hs
    simp only [fresh,List.all_cons,Bool.and_eq_true] at h
    refine ⟨?_,ih (Bool.and_eq_true_iff.mpr ⟨h.1,h.2.2⟩) ht⟩
    have l := h.2.1
    cases t <;> try contradiction
    · exact hx
    · rename_i i
      refine ⟨hx.1.trans ?_,hx.2⟩
      exact (before cd.toCall e j a i g r [] [] (free_below g j r ▸ h.1) (by simpa using of_decide_eq_true l)).symm
    · exact hx
    · exact hx

/-! ### Memory where words are bound again -/

/-- The writes remembered. One whose tag `p` refuses is no longer known, but
    stays in its place: without it an older write there would be found. -/
def remember (p : Tag → Bool) : List Seg → List Seg
  | [] => []
  | w::ws =>
    match w.place with
    | .lit off => cond (p w.tag) w {w with place := .gone off} :: remember p ws
    | .gone _ => w :: remember p ws
    | _ => []

private theorem remember_word {p asm} : ∀ {ws o t}, wordTag asm (remember p ws) o = some t →
    wordTag none ws o = some t ∧ p t = true
  | [],_,_,h => by cases h
  | w::ws,o,t,h => by
    obtain ⟨place,len,tag,start⟩ := w
    cases place <;> simp only [remember] at h <;> try cases h
    · cases ok : p tag <;> simp only [ok,Bool.cond_true,Bool.cond_false,wordTag,Place.reach] at h ⊢
      · split at h <;> try contradiction
        rename_i off out
        have ne : ¬(off = o ∧ len = 32 ∧ start = 0) := by omega
        rw [ite_eq_right ne,ite_eq_left out]
        exact remember_word h
      · split at h
        · rename_i at_
          cases h
          exact ⟨by rw [ite_eq_left at_],ok⟩
        · rename_i ne
          rw [ite_eq_right ne]
          split at h <;> try contradiction
          rename_i out
          rw [ite_eq_left out]
          exact remember_word h
    · simp only [wordTag,Place.reach] at h ⊢
      split at h <;> try contradiction
      rename_i out
      rw [ite_eq_left out]
      exact remember_word h

private theorem remember_byte {p asm} : ∀ {ws k t i}, byteTag asm (remember p ws) k = some (t,i) →
    byteTag none ws k = some (t,i) ∧ p t = true
  | [],_,_,_,h => by cases h
  | w::ws,k,t,i,h => by
    obtain ⟨place,len,tag,start⟩ := w
    cases place <;> simp only [remember] at h <;> try cases h
    · cases ok : p tag <;> simp only [ok,Bool.cond_true,Bool.cond_false,byteTag,Place.reach] at h ⊢ <;> split at h <;>
        try contradiction
      · rename_i ne
        rw [ite_eq_right ne]
        exact remember_byte h
      · rename_i in_
        cases h
        exact ⟨by rw [ite_eq_left in_],ok⟩
      · rename_i ne
        rw [ite_eq_right ne]
        exact remember_byte h
    · simp only [byteTag,Place.reach] at h ⊢
      split at h <;> try contradiction
      rename_i ne
      rw [ite_eq_right ne]
      exact remember_byte h

abbrev Holding (g : Nodes) (cd : TxCall) (e : Kernel.Env) :=
  MemOk P cd.toCall Kernel.noLoops e g

/-- `p` accepts only tags that say the same in both environments. -/
theorem remember_ok {g cd e e' p ws mem}
    (same : ∀ t x, p t = true → TagOk P cd.toCall Kernel.noLoops e g t x → TagOk P cd.toCall Kernel.noLoops e' g t x)
    (h : Holding g cd e ws mem) : Holding g cd e' (remember p ws) mem := by
  obtain ⟨word,byte⟩ := h none trivial
  refine fun asm _ => ⟨fun o t ht => ?_,fun k t i ht => ?_⟩
  · obtain ⟨found,ok⟩ := remember_word ht
    exact same t _ ok (word o t found)
  · obtain ⟨found,ok⟩ := remember_byte ht
    obtain ⟨x,hx,eq⟩ := byte k t i found
    exact ⟨x,same t x ok hx,eq⟩

/-- What a machine still holds after word `j` is bound: nothing was written. -/
theorem rebind_mem {g j r ts cd e ws mem} (h : fresh g j r ts = true) (a : Nat) (hm : Holding g cd e ws mem) :
    Holding g cd (bindWord e j a) (remember (live r) ws) mem := by
  refine remember_ok (fun t x ok hx => ?_) hm
  have one : fresh g j r [t] = true := by
    simp only [fresh,Bool.and_eq_true] at h
    simp only [fresh,h.1,List.all_cons,List.all_nil,ok,Bool.and_self]
  exact (rebind (ts := [t]) (st := [x]) one a ⟨hx,trivial⟩).1

end Tarn.Tx.DAG
