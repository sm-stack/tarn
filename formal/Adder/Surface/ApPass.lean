/-
Thin the private array captures of a loop. A turn has a fresh frame, so
only its returned values can escape. Keep local slots fixed (Ap permits
gaps), and redirect array reads in the capture interval. No assumption on
the caller's continuation, the function table or well-formedness is needed.
-/
import Adder.Surface.DoArr

namespace Adder.Ap
namespace Thin

abbrev Arrays := Trie (Array Nat)

structure Layout where
  base : Nat
  old : List Nat
  kept : List Nat

def Layout.limit (l : Layout) := l.base + l.old.length

def Layout.move (l : Layout) (i : Nat) :=
  if l.base ≤ i && i < l.limit then
    l.base + l.kept.idxOf (l.old[i - l.base]?.getD 0)
  else i

def lookup (xs : List Nat) (base i : Nat) : Option Nat :=
  if base ≤ i then xs[i - base]? else none

-- Check the proposed layout against every read. In particular, an
-- absent slot must not accidentally refer to a new binding.
def Layout.valid (l : Layout) (i : Nat) : Bool :=
  let j := l.move i
  lookup l.kept l.base j == lookup l.old l.base i &&
    (i == j || (l.base ≤ i && i < l.limit && l.base ≤ j && j < l.limit))

def Agree (l : Layout) (a b : Arrays) :=
  ∀ i, l.valid i → a.get (l.move i) = b.get i

variable {l : Layout} {a b : Arrays}

theorem Agree.read (h : Agree l a b) {i : Nat} (hi : l.valid i) :
    aval a (l.move i) = aval b i := by
  unfold aval
  rw [h i hi]

theorem Agree.put (h : Agree l a b) {d : Nat} (hd : d < l.base ∨ l.limit ≤ d) (v : Array Nat) :
    Agree l (a.put (d+1) d v) (b.put (d+1) d v) := by
  intro i hi
  have e := h i hi
  simp only [Layout.valid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
  have iff : l.move i = d ↔ i = d := by
    rcases hi.2 with eq | h
    · rw [← eq]
    · constructor <;> intro he <;> omega
  by_cases id : i = d
  · rw [iff.mpr id, id, Trie.get_put_same v _ _ _ (by omega), Trie.get_put_same v _ _ _ (by omega)]
  · rw [Trie.get_put_other v _ _ _ _ (mt iff.mp id), Trie.get_put_other v _ _ _ _ id, e]

def Frames (l : Layout) (p q : Trie Nat × Arrays) := p.1 = q.1 ∧ Agree l p.2 q.2

theorem Frames.bind {p q} (h : Frames l p q) (ks : List Bool) (d : Nat)
    (hd : d + ks.length ≤ l.base ∨ l.limit ≤ d) (ws : List Nat) (as : List (Array Nat)) :
    Frames l (bindL ks d ws as p) (bindL ks d ws as q) := by
  induction ks generalizing p q d ws as with
  | nil => exact h
  | cons k ks ih =>
    simp only [List.length_cons] at hd
    cases k
    · rw [bindL_word, bindL_word]
      apply ih _ (d+1) (by omega)
      exact ⟨by simp only [h.1], h.2⟩
    · rw [bindL, bindL]
      apply ih _ (d+1) (by omega)
      exact ⟨h.1, h.2.put (d := d) (by omega) _⟩

theorem Frames.state {p q} (h : Frames l p q) (ks : List Bool) (d : Nat)
    (hd : d + ks.length ≤ l.base ∨ l.limit ≤ d) (s : StK ks) :
    Frames l (bindS ks d s p) (bindS ks d s q) := h.bind ks d hd _ _

theorem getArrays (xs : List Nat) (f : Nat → Array Nat) (t : Arrays) (d i : Nat) :
    (aputs t d (xs.map f)).get i = ((lookup xs d i).map f).or (t.get i) := by
  induction xs generalizing t d with
  | nil => simp [aputs, lookup]
  | cons x xs ih =>
    rw [List.map_cons, aputs, ih]
    unfold lookup
    by_cases h : i = d
    · subst i
      rw [Trie.get_put_same _ _ _ _ (by omega)]
      simp [show ¬ d+1 ≤ d by omega]
    · rw [Trie.get_put_other _ _ _ _ _ h]
      by_cases k : d ≤ i
      · rw [ite_eq_left k, ite_eq_left (show d+1 ≤ i by omega), show i-d = i-(d+1)+1 by omega]
        rfl
      · rw [ite_eq_right k, ite_eq_right (show ¬ d+1 ≤ i by omega)]

theorem initial (l : Layout) (ac : Arrays) :
    Agree l (aputs .nil l.base (l.kept.map (aval ac))) (aputs .nil l.base (l.old.map (aval ac))) := by
  intro i hi
  simp only [Layout.valid, Bool.and_eq_true, beq_iff_eq] at hi
  rw [getArrays, getArrays, hi.1]
  simp [Trie.get]

def readW : WOp → List Nat
  | .aget i _ | .alen i | .bpre _ _ i _ _ | .apre _ _ i _ _ _ | .ahash i _ _ _ => [i]
  | _ => []

def readA : AOp → List Nat
  | .aset i _ _ => [i]
  | _ => []

def readV : Val → List Nat
  | .a i => [i]
  | .w _ => []

def reads : Ap → List Nat
  | .ret vs => vs.flatMap readV
  | .word _ o p => readW o ++ reads p
  | .arr _ o p => readA o ++ reads p
  | .req _ _ _ _ p => reads p
  | .join _ x y _ _ p => reads x ++ reads y ++ reads p
  | .loop _ _ vs _ _ ca _ _ p => vs.flatMap readV ++ ca ++ reads p
  | .call _ vs _ _ p => vs.flatMap readV ++ reads p

def fresh (n : Nat) : Ap → Bool
  | .ret _ => true
  | .word _ _ p | .req _ _ _ _ p => fresh n p
  | .arr d _ p | .call _ _ _ d p | .loop _ _ _ _ _ _ _ d p => n ≤ d && fresh n p
  | .join _ x y _ d p => n ≤ d && fresh n x && fresh n y && fresh n p

def Layout.word (l : Layout) : WOp → WOp
  | .aget i x => .aget (l.move i) x
  | .alen i => .alen (l.move i)
  | .bpre p s i n k => .bpre p s (l.move i) n k
  | .apre p s i x n k => .apre p s (l.move i) x n k
  | .ahash i x n w => .ahash (l.move i) x n w
  | o => o

def Layout.arr (l : Layout) : AOp → AOp
  | .aset i x y => .aset (l.move i) x y
  | o => o

def Layout.val (l : Layout) : Val → Val
  | .a i => .a (l.move i)
  | .w e => .w e

def Layout.apply (l : Layout) : Ap → Ap
  | .ret vs => .ret (vs.map l.val)
  | .word d o p => .word d (l.word o) (l.apply p)
  | .arr d o p => .arr d (l.arr o) (l.apply p)
  | .req e t data args p => .req e t data args (l.apply p)
  | .join t x y ks d p => .join t (l.apply x) (l.apply y) ks d (l.apply p)
  | .loop n ks vs cw wc ca body d p =>
    .loop n ks (vs.map l.val) cw wc (ca.map l.move) body d (l.apply p)
  | .call f vs ks d p => .call f (vs.map l.val) ks d (l.apply p)

variable (μ : Nat) (cd : Call) (c : Trie Nat) (r : Nat)

theorem wordEq (h : Agree l a b) (o : WOp) (ok : (readW o).all l.valid) :
    (l.word o).den μ cd c a r = o.den μ cd c b r := by
  cases o <;> try rfl
  case dhash pref => cases pref <;> rfl
  all_goals
    simp only [readW, List.all_cons, List.all_nil, Bool.and_true] at ok
    simp only [Layout.word, WOp.den, h.read ok]

theorem arrEq (h : Agree l a b) (o : AOp) (ok : (readA o).all l.valid) :
    (l.arr o).den μ cd c a r = o.den μ cd c b r := by
  cases o <;> try rfl
  simp only [readA, List.all_cons, List.all_nil, Bool.and_true] at ok
  simp only [Layout.arr, AOp.den, h.read ok]

theorem wordsEq (l : Layout) (vs : List Val) :
    wds μ cd (vs.map l.val) c r = wds μ cd vs c r := by
  induction vs with
  | nil => rfl
  | cons v vs ih => cases v <;> simp only [List.map_cons, Layout.val, wds, ih]

theorem arraysEq (h : Agree l a b) (vs : List Val) (ok : (vs.flatMap readV).all l.valid) :
    ads (vs.map l.val) a = ads vs b := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.all_append, Bool.and_eq_true] at ok
    cases v with
    | w => exact ih ok.2
    | a i =>
      have hi : l.valid i := by simpa [readV] using ok.1
      simp only [List.map_cons, Layout.val, ads, h.read hi, ih ok.2]

theorem packEq (h : Agree l a b) (ks : List Bool) (vs : List Val) (ok : (vs.flatMap readV).all l.valid) :
    packV μ cd ks (vs.map l.val) c a r = packV μ cd ks vs c b r := by
  have one (k : Bool) (xs : List Val) (hv : (xs.flatMap readV).all l.valid) :
      Val.ty μ cd k (hdV (xs.map l.val)) c a r = Val.ty μ cd k (hdV xs) c b r := by
    cases xs with
    | nil => cases k <;> rfl
    | cons v xs =>
      cases v with
      | w => cases k <;> rfl
      | a i =>
        have hi : l.valid i := by simp [readV] at hv; exact hv.1
        cases k
        · rfl
        · exact h.read hi
  induction ks generalizing vs with
  | nil => rfl
  | cons k ks ih =>
    cases ks with
    | nil => exact one k vs ok
    | cons j js =>
      have ht : (vs.tail.flatMap readV).all l.valid := by
        cases vs <;> simp_all only [List.tail_cons, List.tail_nil, List.flatMap_cons, List.all_append, Bool.and_eq_true]
      rw [packV, packV, one k vs ok, show (vs.map l.val).tail = vs.tail.map l.val by cases vs <;> rfl, ih vs.tail ht]

variable (F : AFns) (α : Type)
abbrev Cont (α : Type) := List Val → Trie Nat → Arrays → Except (List Nat) α

theorem applyEq (p : Ap) (ok : (reads p).all l.valid) (fr : fresh l.limit p)
    (h : Agree l a b) (K L : Cont α)
    (hk : ∀ vs c' a' b', (vs.flatMap readV).all l.valid → Agree l a' b' →
      K (vs.map l.val) c' a' = L vs c' b') :
    (l.apply p).run μ cd F c a r α K = p.run μ cd F c b r α L := by
  induction p generalizing c a b K L with
  | ret vs => exact hk vs c a b ok h
  | word d o p ih =>
    simp only [reads, List.all_append, Bool.and_eq_true] at ok
    rw [Layout.apply, run, run, wordEq μ cd c r h o ok.1]
    exact ih _ ok.2 fr h K L hk
  | arr d o p ih =>
    simp only [reads, List.all_append, fresh, Bool.and_eq_true, decide_eq_true_eq] at ok fr
    rw [Layout.apply, run, run, arrEq μ cd c r h o ok.1]
    exact ih _ ok.2 fr.2 (h.put (.inr fr.1) _) K L hk
  | req e t data args p ih =>
    have step := ih c ok fr h K L hk
    cases e <;> rw [Layout.apply, run, run, step]
  | join t x y ks d p ix iy ih =>
    simp only [reads, List.all_append, fresh, Bool.and_eq_true, decide_eq_true_eq] at ok fr
    let k (u : Arrays) : Cont α := fun vs c' a' =>
      let s := bindS ks d (packV μ cd ks vs c' a' r) (c,u)
      p.run μ cd F s.1 s.2 r α L
    let next : Cont α := fun vs c' a' =>
      let s := bindS ks d (packV μ cd ks vs c' a' r) (c,a)
      (l.apply p).run μ cd F s.1 s.2 r α K
    have same (vs c' a' b') (hv : (List.flatMap readV vs).all l.valid) (ha : Agree l a' b') :
        next (vs.map l.val) c' a' = k b vs c' b' := by
      unfold next k
      rw [packEq μ cd c' r ha ks vs hv]
      have eq := Frames.state (p := (c,a)) (q := (c,b)) (l := l) ⟨rfl,h⟩ ks d (.inr fr.1.1.1)
        (packV μ cd ks vs c' b' r)
      dsimp only
      rw [ih _ ok.2 fr.2 eq.2 K L hk, eq.1]
    rw [Layout.apply, run, run]
    exact congr (congrArg _ (ix c ok.1.1 fr.1.1.2 h next (k b) same)) (iy c ok.1.2 fr.1.2 h next (k b) same)
  | call f vs ks d p ih =>
    simp only [reads, List.all_append, fresh, Bool.and_eq_true, decide_eq_true_eq] at ok fr
    rw [Layout.apply, run, run, wordsEq, arraysEq h vs ok.1]
    apply congrArg
    funext s
    have eq := Frames.state (p := (c,a)) (q := (c,b)) (l := l) ⟨rfl,h⟩ ks d (.inr fr.1) s
    rw [ih _ ok.2 fr.2 eq.2 K L hk, eq.1]
  | loop n ks vs cw wc ca body d p _ ih =>
    simp only [reads, List.all_append, fresh, Bool.and_eq_true, decide_eq_true_eq] at ok fr
    have cap : (ca.map l.move).map (aval a) = ca.map (aval b) := by
      rw [List.map_map]
      exact List.map_congr_left fun i hi => h.read (List.all_eq_true.mp ok.1.2 i hi)
    rw [Layout.apply, run, run, cap, packEq μ cd c r h ks vs ok.1.1]
    apply congrArg
    funext s
    have eq := Frames.state (p := (c,a)) (q := (c,b)) (l := l) ⟨rfl,h⟩ ks d (.inr fr.1) s
    rw [ih _ ok.2 fr.2 eq.2 K L hk, eq.1]

theorem endEq (ks : List Bool) (vs : List Val) (ok : (vs.flatMap readV).all l.valid) (h : Agree l a b) :
    endA μ cd ks (vs.map l.val) c a r = endA μ cd ks vs c b r := by
  cases vs with
  | nil =>
    have e := packEq μ cd c r h ks [] ok
    simp only [List.map_nil] at e
    simp only [endA, List.map_nil, hdV, List.tail_nil, e]
  | cons v vs =>
    simp only [List.flatMap_cons, List.all_append, Bool.and_eq_true] at ok
    simp only [endA, List.map_cons, hdV, List.tail_cons, packEq μ cd c r h ks vs ok.2]
    cases v <;> rfl

def compact (n : E) (ks : List Bool) (init : List Val) (cw : List E) (wc : Bool)
    (ca kept : List Nat) (body : Ap) (d : Nat) (rest : Ap) : Ap :=
  let l : Layout := ⟨ks.length + (cwAll n cw wc).length, ca, kept⟩
  if fresh l.limit body && (reads body).all l.valid then
    .loop n ks init cw wc kept (l.apply body) d rest
  else .loop n ks init cw wc ca body d rest

theorem compactEq (n ks init cw wc ca kept body d rest) (ac : Arrays) (K : Cont α) :
    (compact n ks init cw wc ca kept body d rest).run μ cd F c ac r α K =
      (loop n ks init cw wc ca body d rest).run μ cd F c ac r α K := by
  let l : Layout := ⟨ks.length + (cwAll n cw wc).length, ca, kept⟩
  unfold compact
  dsimp only
  split
  · rename_i valid
    have ⟨fr,ok⟩ := Bool.and_eq_true_iff.mp valid
    rw [run, run]
    apply congrFun
    apply congrArg
    apply congrFun
    apply congrFun
    apply congrArg
    funext t s
    let w := puts .nil ks.length (denOuts μ cd (cwAll n cw wc) c r)
    have eq := Frames.state (p := (w,aputs .nil l.base (l.kept.map (aval ac)))) (q := (w,aputs .nil l.base (l.old.map (aval ac)))) (l := l) ⟨rfl,initial l ac⟩ ks 0
      (.inl (by simp [l])) s
    rw [eq.1]
    exact applyEq μ cd _ _ F _ body ok fr eq.2 _ _ fun vs c' _ _ hv ha => endEq μ cd c' _ ks vs hv ha
  · rfl

def allocates : Ap → Bool
  | .ret _ => false
  | .arr _ (.anew ..) _ => true
  | .word _ _ p | .req _ _ _ _ p | .arr _ _ p | .call _ _ _ _ p => allocates p
  | .join _ x y _ _ p => allocates x || allocates y || allocates p
  | .loop _ _ _ _ _ _ x _ p => allocates x || allocates p

-- A branch inherits the enclosing continuation. A nested turn starts
-- afresh, with the retained captures as its live-out set.
def go : Ap → List Nat → Ap
  | .ret vs, _ => .ret vs
  | .word d o p, live => .word d o (go p live)
  | .arr d o p, live => .arr d o (go p live)
  | .req e t data args p, live => .req e t data args (go p live)
  | .call f vs ks d p, live => .call f vs ks d (go p live)
  | .join t x y ks d p, live =>
    let rest := go p live
    let after := reads rest ++ live
    .join t (go x after) (go y after) ks d rest
  | .loop n ks vs cw wc ca body d p, live =>
    let rest := go p live
    let raw := Ap.loop n ks vs cw wc ca body d rest
    if ca.length < 2 || allocates rest then raw else
    let base := ks.length + (cwAll n cw wc).length
    let used := reads (go body [])
    let after := reads rest ++ live
    let keep := (ca.zipIdx base).filter fun (j,i) => used.contains i || after.contains j
    if keep.length == ca.length then raw else
    compact n ks vs cw wc ca (keep.map Prod.fst) (go body (keep.map Prod.snd)) d rest

theorem goEq (p : Ap) (live : List Nat) (ac : Arrays) (K : Cont α) :
    (go p live).run μ cd F c ac r α K = p.run μ cd F c ac r α K := by
  induction p generalizing live c ac r α K with
  | ret => rfl
  | word _ _ _ ih | arr _ _ _ ih | call _ _ _ _ _ ih =>
    simp only [go, run, ih]
  | req e _ _ _ _ ih => cases e <;> simp only [go, run, ih]
  | join _ _ _ _ _ _ ix iy ih => simp only [go, run, ix, iy, ih]
  | loop n ks vs cw wc ca body d p ib ih =>
    rw [go]
    dsimp only
    split
    · simp only [run, ih]
    · split
      · simp only [run, ih]
      · rw [compactEq]
        simp only [run, ib, ih]

end Thin

/-- Remove dead array captures from wide loops in the entry program. -/
def thin (p : Ap) : Ap := Thin.go p []

theorem thin_sound (p : Ap) (μ : Nat) (cd : Call) (F : AFns) (c : Trie Nat)
    (ac : Trie (Array Nat)) (r : Nat) (α : Type) (K : Thin.Cont α) :
    p.thin.run μ cd F c ac r α K = p.run μ cd F c ac r α K :=
  Thin.goEq μ cd c r F α p [] ac K

end Adder.Ap
