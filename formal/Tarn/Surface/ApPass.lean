/-
Verified scheduling and capture thinning for Ap. Scheduling may change
private slots. Its proofs compare the values exposed at returns, which
suffices for entry words, loop turns and all frame result masks.

Thinning removes private array captures. A turn has a fresh frame, so
only its returned values can escape. Keep local slots fixed (Ap permits
gaps), and redirect array reads in the capture interval. No assumption on
the caller's continuation, the function table or well-formedness is needed.
-/
import Tarn.Surface.DoArr
import Tarn.Surface.ArrPlain

namespace Tarn.Ap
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

/-! ### Returned values and frame correspondence -/

namespace Schedule
open Thin (Arrays Cont)

-- A join and a turn expose values, never the private slots of their arms.
abbrev Results := List (Nat ⊕ Array Nat)
def results (μ : Nat) (cd : Call) (r : Nat) (vs : List Val) (c : Trie Nat) (a : Arrays) : Results :=
  vs.map fun
    | .w e => .inl (e.den μ cd c r)
    | .a i => .inr (aval a i)

def first : Results → Nat
  | .inl w :: _ => w
  | _ => 0

def headA : Results → Array Nat
  | .inr a :: _ => a
  | _ => #[]

def unpack : (ks : List Bool) → Results → StK ks
  | [], _ => ()
  | [true], vs => headA vs
  | [false], vs => first vs
  | true :: k :: ks, vs => (headA vs, unpack (k :: ks) vs.tail)
  | false :: k :: ks, vs => (first vs, unpack (k :: ks) vs.tail)

variable (μ : Nat) (cd : Call) (r : Nat) (c : Trie Nat) (a : Arrays)

theorem pack (ks : List Bool) (vs : List Val) :
    packV μ cd ks vs c a r = unpack ks (results μ cd r vs c a) := by
  induction ks generalizing vs with
  | nil => rfl
  | cons k ks ih =>
    cases ks with
    | nil => cases k <;> cases vs with
      | nil => rfl
      | cons v => cases v <;> rfl
    | cons j js =>
      cases k <;> cases vs with
      | nil => exact congrArg (Prod.mk _) (ih [])
      | cons v vs => cases v <;> exact congrArg (Prod.mk _) (ih vs)

theorem finish (ks : List Bool) (vs : List Val) :
    endA μ cd ks vs c a r =
      .ok (stepOf (first (results μ cd r vs c a)) (unpack ks (results μ cd r vs c a).tail)) := by
  rw [endA, pack μ cd r c a]
  cases vs with
  | nil => rfl
  | cons v => cases v <;> rfl

/-- A consumer may inspect all result values, including array contents,
    but must respect changes of slot numbering and private bindings. -/
def Observes {α} (K : Cont α) : Prop :=
  ∀ vs w ar us u b, results μ cd r vs w ar = results μ cd r us u b → K vs w ar = K us u b

theorem output : Observes μ cd r (α := List Nat) (fun vs w _ => .ok (wds μ cd vs w r)) := by
  have h (vs w ar) : wds μ cd vs w r = (results μ cd r vs w ar).filterMap Sum.getLeft? := by
    induction vs with
    | nil => rfl
    | cons v vs ih => cases v <;> rw [wds,ih] <;> rfl
  intro vs w ar us u b e
  dsimp only
  rw [h vs w ar, h us u b, e]

theorem packed (ks : List Bool) {α} (k : StK ks → May α) :
    Observes μ cd r (fun vs w ar => k (packV μ cd ks vs w ar r)) := by
  intro vs w ar us u b e
  dsimp only
  rw [pack μ cd r w ar, pack μ cd r u b, e]

theorem ended (ks : List Bool) : Observes μ cd r (fun vs w ar => endA μ cd ks vs w ar r) := by
  intro vs w ar us u b e
  dsimp only
  rw [finish, finish, e]

-- Partial maps account for gaps, overwrites, and disjoint word/array tries.
-- A one-turn frame must also be independent of the enclosing countdown.
abbrev Slots := Nat → Option Nat
structure Map where
  w : Slots
  a : Slots
  clock : Bool

def put (f : Slots) (i j : Nat) : Slots := fun x =>
  if x == i then some j else (f x).filter (· != j)

def Map.word (m : Map) (i j : Nat) := { m with w := put m.w i j }
def Map.arr (m : Map) (i j : Nat) := { m with a := put m.a i j }

def Map.bind (m : Map) : List Bool → Nat → Nat → Map
  | [], _, _ => m
  | false :: ks, i, j => (m.word i j).bind ks (i+1) (j+1)
  | true :: ks, i, j => (m.arr i j).bind ks (i+1) (j+1)

abbrev Frame := Trie Nat × Arrays

-- Reads in the transformed frame x agree with their sources in y.
-- Only maps with clock set may translate a countdown-dependent read.
structure Agree (m : Map) (x y : Frame) (s r : Nat) : Prop where
  w : ∀ i j, m.w i = some j → val x.1 j = val y.1 i
  a : ∀ i j, m.a i = some j → aval x.2 j = aval y.2 i
  clock : m.clock → s = r

variable {m : Map} {x y : Frame} {s r : Nat}

theorem putEq {β : Type} (get : Trie β → Nat → β) (z : β)
    (eg : ∀ t i, get t i = (t.get i).getD z)
    {f : Slots} {t u : Trie β} (h : ∀ i j, f i = some j → get t j = get u i)
    (i j : Nat) (v : β) :
    ∀ b d, put f i j b = some d → get (t.put (j+1) j v) d = get (u.put (i+1) i v) b := by
  intro b d he
  simp only [put, beq_iff_eq] at he
  rw [eg, eg]
  split at he
  · cases he
    subst b
    rw [Trie.get_put_same _ _ _ _ (by omega), Trie.get_put_same _ _ _ _ (by omega)]
  · rename_i hn
    simp only [Option.filter_eq_some_iff, bne_iff_ne] at he
    rw [Trie.get_put_other _ _ _ _ _ he.2, Trie.get_put_other _ _ _ _ _ hn, ← eg, ← eg, h _ _ he.1]

theorem Agree.word (h : Agree m x y s r) (i j v : Nat) :
    Agree (m.word i j) (x.1.put (j+1) j v,x.2) (y.1.put (i+1) i v,y.2) s r :=
  ⟨putEq val 0 (by intro t i; unfold val; cases t.get i <;> rfl) h.w i j v, h.a, h.clock⟩

theorem Agree.arr (h : Agree m x y s r) (i j : Nat) (v : Array Nat) :
    Agree (m.arr i j) (x.1,x.2.put (j+1) j v) (y.1,y.2.put (i+1) i v) s r :=
  ⟨h.w, putEq aval #[] (by intro t i; unfold aval; cases t.get i <;> rfl) h.a i j v, h.clock⟩

theorem Agree.bind (h : Agree m x y s r) (ks : List Bool) (i j : Nat) (ws ars) :
    Agree (m.bind ks i j) (bindL ks j ws ars x) (bindL ks i ws ars y) s r := by
  induction ks generalizing i j ws ars m x y with
  | nil => exact h
  | cons k ks ih =>
    cases k
    · rw [Map.bind, bindL_word, bindL_word]
      exact ih (h.word i j _) _ _ _ _
    · rw [Map.bind, bindL, bindL]
      exact ih (h.arr i j _) _ _ _ _

theorem Agree.state (h : Agree m x y s r) (ks : List Bool) (i j : Nat) (v : StK ks) :
    Agree (m.bind ks i j) (bindS ks j v x) (bindS ks i v y) s r := h.bind ks i j _ _

def Map.wi (m : Map) (i : Nat) := (m.w i).getD 0
def Map.ai (m : Map) (i : Nat) := (m.a i).getD 0
def Map.has (m : Map) (i : Nat) := (m.a i).isSome
def Map.knows (m : Map) : Option Nat → Bool
  | none => m.clock
  | some i => (m.w i).isSome

theorem Agree.wi (h : Agree m x y s r) {i} (hi : m.knows (some i)) :
    val x.1 (m.wi i) = val y.1 i := by
  apply h.w
  unfold Map.wi
  cases e : m.w i <;> simp_all [Map.knows]

theorem Agree.ai (h : Agree m x y s r) {i} (hi : m.has i) :
    aval x.2 (m.ai i) = aval y.2 i := by
  apply h.a
  unfold Map.ai
  cases e : m.a i <;> simp_all [Map.has]

def refs : E → List (Option Nat)
  | .var i => [some i]
  | .turns | .pick _ => [none]
  | .op1 _ e | .felt e | .fneg _ e | .read e | .hash1 e | .hashOf e _ => refs e
  | .op2 _ e f | .fadd _ _ e f | .fmul _ _ e f | .hash2 e f | .more e f => refs e ++ refs f
  | .op3 _ e f g | .ite e f g => refs e ++ refs f ++ refs g
  | _ => []

def Map.expr (m : Map) : E → E
  | .var i => .var (m.wi i)
  | .op1 o a => .op1 o (m.expr a)
  | .op2 o a b => .op2 o (m.expr a) (m.expr b)
  | .op3 o a b c => .op3 o (m.expr a) (m.expr b) (m.expr c)
  | .fadd u v a b => .fadd u v (m.expr a) (m.expr b)
  | .fmul u v a b => .fmul u v (m.expr a) (m.expr b)
  | .fneg u a => .fneg u (m.expr a)
  | .felt a => .felt (m.expr a)
  | .ite a b c => .ite (m.expr a) (m.expr b) (m.expr c)
  | .read a => .read (m.expr a)
  | .hash1 a => .hash1 (m.expr a)
  | .hash2 a b => .hash2 (m.expr a) (m.expr b)
  | .hashOf a k => .hashOf (m.expr a) k
  | .more a b => .more (m.expr a) (m.expr b)
  | e => e

theorem Agree.expr (h : Agree m x y s r) (e : E) (ok : (refs e).all m.knows) :
    (m.expr e).den μ cd x.1 s = e.den μ cd y.1 r ∧
    (m.expr e).dens μ cd x.1 s = e.dens μ cd y.1 r := by
  induction e <;> simp only [refs, List.all_append, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at ok
  case var => exact ⟨h.wi ok,rfl⟩
  case turns => exact ⟨h.clock ok,rfl⟩
  case pick => simp only [Map.expr,E.den,E.dens,h.clock ok,and_self]
  all_goals
    simp only [Map.expr,E.den,E.dens]
    simp_all only [and_self]

end Schedule

/-! ### Reads and operations -/

namespace Schedule
open Thin (Arrays Cont)
variable (μ : Nat) (cd : Call) {m : Map} {x y : Frame} {s r : Nat}

def testRefs : Cnd → List (Option Nat)
  | .lt a b | .le a b | .eq a b => refs a ++ refs b
  | .not t => testRefs t
  | .or a b | .and a b => testRefs a ++ testRefs b

def Map.test (m : Map) : Cnd → Cnd
  | .lt a b => .lt (m.expr a) (m.expr b)
  | .le a b => .le (m.expr a) (m.expr b)
  | .eq a b => .eq (m.expr a) (m.expr b)
  | .not t => .not (m.test t)
  | .or a b => .or (m.test a) (m.test b)
  | .and a b => .and (m.test a) (m.test b)

theorem Agree.test (h : Agree m x y s r) (t : Cnd) (ok : (testRefs t).all m.knows) :
    (m.test t).holds μ cd x.1 s ↔ t.holds μ cd y.1 r := by
  induction t <;> simp only [testRefs,List.all_append,Bool.and_eq_true] at ok <;>
    simp only [Map.test,Cnd.holds]
  all_goals first
    | rw [(h.expr μ cd _ ok.1).1,(h.expr μ cd _ ok.2).1]
    | simp_all only

def wordRefs : WOp → List (Option Nat)
  | .effect _ args => args.flatMap refs
  | .of e | .aget _ e | .bpre _ _ _ e _ | .pre _ _ _ e _ => refs e
  | .alen _ => []
  | .least e f | .nat _ e f | .apre _ _ _ e f _ | .ahash _ e f _ | .dhash e f none =>
    refs e ++ refs f
  | .dhash e f (some g) => refs e ++ refs f ++ refs g
  | .idx i => [some i,none]

def Map.op (m : Map) : WOp → WOp
  | .effect op args => .effect op (args.map m.expr)
  | .of e => .of (m.expr e)
  | .aget i e => .aget (m.ai i) (m.expr e)
  | .alen i => .alen (m.ai i)
  | .least e f => .least (m.expr e) (m.expr f)
  | .bpre p b i e l => .bpre p b (m.ai i) (m.expr e) l
  | .apre p b i e f l => .apre p b (m.ai i) (m.expr e) (m.expr f) l
  | .pre p b d e l => .pre p b d (m.expr e) l
  | .dhash e f g => .dhash (m.expr e) (m.expr f) (g.map m.expr)
  | .ahash i e f w => .ahash (m.ai i) (m.expr e) (m.expr f) w
  | .idx i => .idx (m.wi i)
  | .nat o e f => .nat o (m.expr e) (m.expr f)

def Map.okW (m : Map) (o : WOp) := (wordRefs o).all m.knows && (Thin.readW o).all m.has

theorem Agree.op (h : Agree m x y s r) (o : WOp) (ok : m.okW o) :
    (m.op o).den μ cd x.1 x.2 s = o.den μ cd y.1 y.2 r := by
  cases o
  case effect => rfl
  case dhash g =>
    cases g <;> simp only [Map.okW,wordRefs,List.all_append,Bool.and_eq_true] at ok
    · simp only [Map.op,Option.map_none,WOp.den,(h.expr μ cd _ ok.1.1).1,(h.expr μ cd _ ok.1.2).1]
    · simp only [Map.op,Option.map_some,WOp.den,(h.expr μ cd _ ok.1.1.1).1,
        (h.expr μ cd _ ok.1.1.2).1,(h.expr μ cd _ ok.1.2).1]
  case alen => exact congrArg Array.size (h.ai (by simpa [Map.okW,wordRefs,Thin.readW] using ok))
  case idx =>
    simp only [Map.okW,wordRefs,Thin.readW,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at ok
    simp only [Map.op,WOp.den,h.wi ok.1,h.clock ok.2]
  all_goals
    simp only [Map.okW,wordRefs,Thin.readW,List.all_append,List.all_cons,List.all_nil,
      Bool.and_true,Bool.and_eq_true] at ok
    simp only [Map.op,WOp.den]
    try rw [h.ai ok.2]
    first
      | rw [(h.expr μ cd _ ok.1.1).1,(h.expr μ cd _ ok.1.2).1]
      | rw [(h.expr μ cd _ ok).1]
      | rw [(h.expr μ cd _ ok).2]
      | rw [(h.expr μ cd _ ok.1).1,(h.expr μ cd _ ok.2).1]
      | rw [(h.expr μ cd _ ok.1).1]

def arrRefs : AOp → List (Option Nat)
  | .alit _ => []
  | .anew e f | .aset _ e f => refs e ++ refs f

def Map.array (m : Map) : AOp → AOp
  | .alit xs => .alit xs
  | .anew e f => .anew (m.expr e) (m.expr f)
  | .aset i e f => .aset (m.ai i) (m.expr e) (m.expr f)

def Map.okA (m : Map) (o : AOp) := (arrRefs o).all m.knows && (Thin.readA o).all m.has

theorem Agree.array (h : Agree m x y s r) (o : AOp) (ok : m.okA o) :
    (m.array o).den μ cd x.1 x.2 s = o.den μ cd y.1 y.2 r := by
  cases o with
  | alit => rfl
  | anew =>
    simp [Map.okA, arrRefs, Thin.readA] at ok
    simp only [Map.array,AOp.den,(h.expr μ cd _ (List.all_eq_true.mpr ok.1)).1,
      (h.expr μ cd _ (List.all_eq_true.mpr ok.2)).1]
  | aset =>
    simp only [Map.okA,arrRefs,Thin.readA,List.all_append,List.all_cons,List.all_nil,
      Bool.and_true,Bool.and_eq_true] at ok
    simp only [Map.array,AOp.den,h.ai ok.2,(h.expr μ cd _ ok.1.1).1,(h.expr μ cd _ ok.1.2).1]

def valRefs : Val → List (Option Nat)
  | .w e => refs e
  | .a _ => []

def Map.value (m : Map) : Val → Val
  | .w e => .w (m.expr e)
  | .a i => .a (m.ai i)

def Map.okV (m : Map) (vs : List Val) :=
  (vs.flatMap valRefs).all m.knows && (vs.flatMap Thin.readV).all m.has

theorem Agree.values (h : Agree m x y s r) (vs : List Val) (ok : m.okV vs) :
    results μ cd s (vs.map m.value) x.1 x.2 = results μ cd r vs y.1 y.2 ∧
    wds μ cd (vs.map m.value) x.1 s = wds μ cd vs y.1 r ∧ ads (vs.map m.value) x.2 = ads vs y.2 := by
  induction vs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons v vs ih =>
    simp only [Map.okV,List.flatMap_cons,List.all_append,Bool.and_eq_true] at ok
    obtain ⟨hv, hw, ha⟩ := ih (Bool.and_eq_true_iff.mpr ⟨ok.1.2,ok.2.2⟩)
    cases v with
    | w e =>
      simp only [results,List.map_cons,Map.value,wds,ads,(h.expr μ cd e ok.1.1).1,hw,ha]
      exact ⟨congrArg (List.cons _) hv, trivial, trivial⟩
    | a i =>
      have hi : m.has i := by simpa [Thin.readV] using ok.2.1
      simp only [results,List.map_cons,Map.value,wds,ads,h.ai hi,hw,ha]
      exact ⟨congrArg (List.cons _) hv, trivial, trivial⟩

theorem Agree.outs (h : Agree m x y s r) (es : List E) (ok : (es.flatMap refs).all m.knows) :
    denOuts μ cd (es.map m.expr) x.1 s = denOuts μ cd es y.1 r ∧
    ((es.map m.expr).flatMap fun e => wordBytes (e.den μ cd x.1 s)) =
      (es.flatMap fun e => wordBytes (e.den μ cd y.1 r)) := by
  induction es with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    simp only [List.flatMap_cons,List.all_append,Bool.and_eq_true] at ok
    simp only [List.map_cons,denOuts,List.flatMap_cons,(h.expr μ cd e ok.1).1,
      (ih ok.2).1,(ih ok.2).2, and_self]

end Schedule

/-! ### Renaming within one frame -/

namespace Schedule
open Thin (Arrays Cont)
variable (μ : Nat) (cd : Call) {m : Map} {x y : Frame} {s r : Nat}

def mark (b : Bool) (vs : List Val) := if b then .w (.num 0) :: vs else vs

-- Only a loop's arguments belong to this frame. The destinations are
-- chosen by the caller, and checked reads use the most recent binding.
def Map.move (f : Nat → Nat) (m : Map) (flag : Bool) : Ap → Ap
  | .ret vs => .ret (mark flag (vs.map m.value))
  | .word d o p => .word (f d) (m.op o) ((m.word d (f d)).move f flag p)
  | .arr d o p => .arr (f d) (m.array o) ((m.arr d (f d)).move f flag p)
  | .req b t data es p => .req b (m.test t) data (es.map m.expr) (m.move f flag p)
  | .join t a b ks d p => .join (m.test t) (m.move f false a) (m.move f false b) ks (f d)
      ((m.bind ks d (f d)).move f flag p)
  | .call i vs ks d p => .call i (vs.map m.value) ks (f d) ((m.bind ks d (f d)).move f flag p)
  | .loop n ks vs cw wc ca body d p =>
    .loop (m.expr n) ks (vs.map m.value) (cw.map m.expr) wc (ca.map m.ai) body (f d)
      ((m.bind ks d (f d)).move f flag p)

-- Check the same sequence of bindings as move. An overwrite invalidates
-- old aliases, and a later read of an invalid slot rejects this layout.
def Map.valid (f : Nat → Nat) (m : Map) : Ap → Bool
  | .ret vs => m.okV vs
  | .word d o p => m.okW o && (m.word d (f d)).valid f p
  | .arr d o p => m.okA o && (m.arr d (f d)).valid f p
  | .req _ t _ es p => ((testRefs t).all m.knows && (es.flatMap refs).all m.knows) && m.valid f p
  | .join t a b ks d p => (testRefs t).all m.knows && m.valid f a && m.valid f b &&
      (m.bind ks d (f d)).valid f p
  | .call _ vs ks d p => m.okV vs && (m.bind ks d (f d)).valid f p
  | .loop n ks vs cw _ ca _ d p => (refs n).all m.knows && m.okV vs &&
      (cw.flatMap refs).all m.knows && ca.all m.has && (m.bind ks d (f d)).valid f p

variable (F : AFns) {α : Type}

theorem Agree.move (h : Agree m x y s r) (f : Nat → Nat) (p : Ap) (ok : m.valid f p)
    (flag : Bool) (K L : Cont α)
    (hk : ∀ vs w a us c b, results μ cd s vs w a = results μ cd r us c b →
      K (mark flag vs) w a = L us c b) :
    (m.move f flag p).run μ cd F x.1 x.2 s α K = p.run μ cd F y.1 y.2 r α L := by
  induction p generalizing x y m flag K L with
  | ret vs => exact hk _ _ _ _ _ _ (h.values μ cd vs ok).1
  | word d o p ih =>
    simp only [Map.valid,Bool.and_eq_true] at ok
    rw [Map.move,run,run,h.op μ cd o ok.1]
    exact ih (h.word d (f d) _) ok.2 flag K L hk
  | arr d o p ih =>
    simp only [Map.valid,Bool.and_eq_true] at ok
    rw [Map.move,run,run,h.array μ cd o ok.1]
    exact ih (h.arr d (f d) _) ok.2 flag K L hk
  | req b t data es p ih =>
    simp only [Map.valid,Bool.and_eq_true] at ok
    cases b <;> simp only [Map.move,run,h.test μ cd t ok.1.1,(h.outs μ cd es ok.1.2).2,
      ih h ok.2 flag K L hk]
  | call i vs ks d p ih =>
    simp only [Map.valid,Bool.and_eq_true] at ok
    have hv := (h.values μ cd vs ok.1).2
    rw [Map.move,run,run,hv.1,hv.2]
    apply congrArg
    funext v
    exact ih (h.state ks d (f d) v) ok.2 flag K L hk
  | join t a b ks d p ia ib ih =>
    simp only [Map.valid,Bool.and_eq_true] at ok
    simp only [Map.move,run,h.test μ cd t ok.1.1.1]
    split
    · apply ia h ok.1.1.2 false
      intro vs w ar us c ac e
      simp only [mark,Bool.false_eq_true,↓reduceIte,pack μ cd s w ar,pack μ cd r c ac,e]
      exact ih (h.state ks d (f d) _) ok.2 flag K L hk
    · apply ib h ok.1.2 false
      intro vs w ar us c ac e
      simp only [mark,Bool.false_eq_true,↓reduceIte,pack μ cd s w ar,pack μ cd r c ac,e]
      exact ih (h.state ks d (f d) _) ok.2 flag K L hk
  | loop n ks vs cw wc ca body d p _ ih =>
    simp only [Map.valid,Bool.and_eq_true] at ok
    have en := (h.expr μ cd n ok.1.1.1.1).1
    have ev := (h.values μ cd vs ok.1.1.1.2).1
    have ew := (h.outs μ cd cw ok.1.1.2).1
    have cap : (ca.map m.ai).map (aval x.2) = ca.map (aval y.2) := by
      rw [List.map_map]
      exact List.map_congr_left fun i hi => h.ai (List.all_eq_true.mp ok.1.2 i hi)
    have e : cwAll (m.expr n) (cw.map m.expr) wc = (cwAll n cw wc).map m.expr := by
      cases wc <;> simp [cwAll]
    have eq : denOuts μ cd ((cwAll n cw wc).map m.expr) x.1 s = denOuts μ cd (cwAll n cw wc) y.1 r := by
      rw [← e]
      cases wc <;> simp [cwAll,denOuts_append,denOuts,ew,en]
    rw [Map.move,run,run,en,e,eq,List.length_map,cap,pack μ cd s x.1 x.2,pack μ cd r y.1 y.2,ev]
    apply congrArg
    funext v
    exact ih (h.state ks d (f d) v) ok.2 flag K L hk

end Schedule

/-! ### State slots and continuations -/

namespace Schedule
open Thin (Arrays Cont)
variable (μ : Nat) (cd : Call) {m : Map} {x y : Frame} {s r : Nat}

def slots : List Bool → Nat → List Val
  | [], _ => []
  | false :: ks, d => .w (.var d) :: slots ks (d+1)
  | true :: ks, d => .a d :: slots ks (d+1)

def Below (d : Nat) (x y : Frame) : Prop :=
  ∀ i, i < d → x.1.get i = y.1.get i ∧ x.2.get i = y.2.get i

theorem outside (ks : List Bool) (d : Nat) (ws ars) (x : Frame) (i : Nat)
    (h : i < d ∨ d + ks.length ≤ i) :
    (bindL ks d ws ars x).1.get i = x.1.get i ∧ (bindL ks d ws ars x).2.get i = x.2.get i := by
  induction ks generalizing d ws ars x with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    simp only [List.length_cons] at h
    cases k
    · rw [bindL_word]
      obtain ⟨e,g⟩ := ih (d+1) ws.tail ars (x.1.put (d+1) d (nth ws 0), x.2) (by omega)
      exact ⟨e.trans (Trie.get_put_other _ _ _ _ _ (by omega)),g⟩
    · rw [bindL]
      obtain ⟨e,g⟩ := ih (d+1) ws ars.tail (x.1, x.2.put (d+1) d (ahd ars)) (by omega)
      exact ⟨e,g.trans (Trie.get_put_other _ _ _ _ _ (by omega))⟩

def low (d : Nat) : Map :=
  let f := fun i => if i < d then some i else none
  ⟨f,f,true⟩

theorem Below.agree {d} (h : Below d x y) (r) : Agree (low d) x y r r := by
  constructor
  · intro i j e
    simp [low] at e
    rw [← e.2, val, val, (h i e.1).1]
  · intro i j e
    simp [low] at e
    rw [← e.2, aval, aval, (h i e.1).2]
  · exact fun _ => rfl

theorem Below.state {d j} (h : Below d x y) (hj : d ≤ j) (ks) (v : StK ks) :
    Below d (bindS ks j v x) y := by
  intro i hi
  have e := outside ks j (wordsOf ks v) (arrsOf ks v) x i (.inl (by omega))
  exact ⟨e.1.trans (h i hi).1,e.2.trans (h i hi).2⟩

def tuple : (ks : List Bool) → StK ks → Results
  | [], _ => []
  | [false], v => [.inl v]
  | [true], v => [.inr v]
  | false :: j :: ks, v => .inl v.1 :: tuple (j :: ks) v.2
  | true :: j :: ks, v => .inr v.1 :: tuple (j :: ks) v.2

theorem unpackTuple (ks) (v : StK ks) : unpack ks (tuple ks v) = v := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases ks with
    | nil => cases k <;> rfl
    | cons j js => cases k <;> exact Prod.ext rfl (ih v.2)

theorem tuplePack (r c a vs) :
    tuple (kinds vs) (packV μ cd (kinds vs) vs c a r) = results μ cd r vs c a := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases vs with
    | nil => cases v <;> rfl
    | cons u us => cases v <;> cases u <;> exact congrArg (List.cons _) ih

def readSlots (r : Nat) (ks : List Bool) (d : Nat) (x : Frame) :=
  results μ cd r (slots ks d) x.1 x.2

theorem readWord (r ks d ws ars x w) :
    readSlots μ cd r (false :: ks) d (bindL (false :: ks) d (w :: ws) ars x) =
      .inl w :: readSlots μ cd r ks (d+1) (bindL ks (d+1) ws ars (x.1.put (d+1) d w,x.2)) := by
  have e := (outside ks (d+1) ws ars (x.1.put (d+1) d w,x.2) d (.inl (by omega))).1
  simp only [readSlots,results,slots,List.map_cons,bindL,E.den,e,Trie.get_put_same _ (d+1) _ d (by omega)]

theorem readArray (r ks d ws ars x a) :
    readSlots μ cd r (true :: ks) d (bindL (true :: ks) d ws (a :: ars) x) =
      .inr a :: readSlots μ cd r ks (d+1) (bindL ks (d+1) ws ars (x.1,x.2.put (d+1) d a)) := by
  have e := (outside ks (d+1) ws ars (x.1,x.2.put (d+1) d a) d (.inl (by omega))).2
  simp only [readSlots,results,slots,List.map_cons,bindL,ahd,List.tail_cons,aval,e,
    Trie.get_put_same _ (d+1) _ d (by omega)]

theorem readState (r ks d x) (v : StK ks) :
    readSlots μ cd r ks d (bindS ks d v x) = tuple ks v := by
  induction ks generalizing x d with
  | nil => rfl
  | cons k ks ih =>
    unfold bindS
    cases ks with
    | nil => cases k <;> rw [wordsOf,arrsOf] <;> first | erw [readWord]; rfl | erw [readArray]; rfl
    | cons j js =>
      cases k <;> rw [wordsOf,arrsOf,tuple]
      · erw [readWord]; exact congrArg (List.cons _) (ih _ _ v.2)
      · erw [readArray]; exact congrArg (List.cons _) (ih _ _ v.2)

theorem repack (r ks d x) (v : StK ks) :
    packV μ cd ks (slots ks d) (bindS ks d v x).1 (bindS ks d v x).2 r = v := by
  rw [pack, show results μ cd r _ _ _ = _ from readState μ cd r ks d x v, unpackTuple]

end Schedule

/-! ### Guarded arm layouts -/

namespace Schedule
open Thin (Arrays Cont)
variable (μ : Nat) (cd : Call) {m : Map} {x y : Frame} {s r : Nat}

def words : Ap → List (Option Nat)
  | .ret vs => vs.flatMap valRefs
  | .word _ o p => wordRefs o ++ words p
  | .arr _ o p => arrRefs o ++ words p
  | .req _ t _ es p => testRefs t ++ es.flatMap refs ++ words p
  | .join t a b _ _ p => testRefs t ++ words a ++ words b ++ words p
  | .call _ vs _ _ p => vs.flatMap valRefs ++ words p
  | .loop n _ vs cw _ _ _ _ p => refs n ++ vs.flatMap valRefs ++ cw.flatMap refs ++ words p

def arrayId : Val → Option Nat
  | .a i => some i
  | _ => none

def wordId : E → Option Nat
  | .var i => some i
  | _ => none

def seedWord : Val → Option Nat
  | .w e => wordId e
  | _ => none

def locate (i : Nat) : List (Option Nat) → Nat → Option Nat
  | [], _ => none
  | a :: as, d => if a == some i then some d else locate i as (d+1)

theorem fromState (r s : Nat) (seed : List Val) (d i j : Nat)
    (e : readSlots μ cd s (kinds seed) d x = results μ cd r seed y.1 y.2)
    (h : locate i (seed.map arrayId) d = some j) : aval x.2 j = aval y.2 i := by
  induction seed generalizing d with
  | nil => contradiction
  | cons v vs ih =>
    cases v with
    | w =>
      simp [locate,arrayId] at h
      exact ih _ (List.cons.inj e).2 h
    | a k =>
      simp only [List.map_cons,arrayId,locate,beq_iff_eq,Option.some.injEq] at h
      split at h
      · subst k; cases h; exact Sum.inr.inj (List.cons.inj e).1
      · exact ih _ (List.cons.inj e).2 h

theorem fromStateWord (r s : Nat) (seed : List Val) (d i j : Nat)
    (e : readSlots μ cd s (kinds seed) d x = results μ cd r seed y.1 y.2)
    (h : locate i (seed.map seedWord) d = some j) : val x.1 j = val y.1 i := by
  induction seed generalizing d with
  | nil => contradiction
  | cons v vs ih =>
    cases v with
    | a =>
      simp [locate,seedWord] at h
      exact ih _ (List.cons.inj e).2 h
    | w u =>
      simp only [List.map_cons,seedWord,locate,beq_iff_eq] at h
      split at h
      · rename_i he
        have eq : u = .var i := by cases u <;> simp_all [wordId]
        subst u; cases h; exact Sum.inl.inj (List.cons.inj e).1
      · exact ih _ (List.cons.inj e).2 h

theorem fromWords (c : Trie Nat) (r i j : Nat) (es : List E) (d : Nat) (w : Trie Nat)
    (h : locate i (es.map wordId) d = some j) :
    d ≤ j ∧ val (puts w d (denOuts μ cd es c r)) j = val c i := by
  induction es generalizing d w with
  | nil => contradiction
  | cons e es ih =>
    rw [List.map_cons,locate] at h
    rw [denOuts,puts]
    split at h
    · rename_i he
      cases h
      have eq : e = .var i := by cases e <;> simp_all [wordId]
      subst e
      rw [val,get_puts,ite_eq_right (by omega),Trie.get_put_same _ _ _ _ (by omega)]
      exact ⟨Nat.le_refl _,rfl⟩
    · have e := ih (d+1) (w.put (d+1) d (e.den μ cd c r)) h
      exact ⟨by omega,e.2⟩

theorem fromArrays (a : Arrays) (i j : Nat) (as : List Nat) (d : Nat) (b : Arrays)
    (h : locate i (as.map some) d = some j) :
    d ≤ j ∧ aval (aputs b d (as.map (aval a))) j = aval a i := by
  induction as generalizing d b with
  | nil => contradiction
  | cons u us ih =>
    simp only [List.map_cons,locate,beq_iff_eq,Option.some.injEq] at h
    rw [List.map_cons,aputs]
    split at h
    · subst u; cases h
      rw [aval,Thin.getArrays,Thin.lookup,ite_eq_right (by omega),Trie.get_put_same _ _ _ _ (by omega)]
      exact ⟨Nat.le_refl _,rfl⟩
    · have e := ih (d+1) (b.put (d+1) d (aval a u)) h
      exact ⟨by omega,e.2⟩

structure Arm where
  base : Nat
  seed : List Val
  ks : List Bool
  cw : List E
  ca : List Nat
  body : Ap

-- The arm runs once at most, so what starts in the state is read there. It
-- is not handed over a second time.
def arm (base : Nat) (ks : List Bool) (seed : List Val) (n : E) (p : Ap) : Arm :=
  let ws := words p
  let ars := Thin.reads p
  let roots := seed.map arrayId
  let held := seed.map seedWord
  let cw := ((List.range base).filter fun i => ws.contains (some i) && !held.contains (some i)).map E.var
  let ca := (List.range base).filter fun i => ars.contains i && !roots.contains (some i)
  ⟨base,seed,ks,if ks.isEmpty && cw.isEmpty then [n] else cw,ca,p⟩

def Arm.map (l : Arm) : Map :=
  let k := l.ks.length
  ⟨fun i => if i < l.base then locate i (l.seed.map seedWord) 0 <|>
       locate i (l.cw.map wordId) k else none,
   fun i => if i < l.base then locate i (l.seed.map arrayId) 0 <|>
       locate i (l.ca.map some) (k+l.cw.length) else none, false⟩

def Arm.dest (l : Arm) (i : Nat) := l.ks.length + l.cw.length + l.ca.length + (i-l.base)

def Arm.valid (l : Arm) := kinds l.seed == l.ks && l.map.valid l.dest l.body

def Arm.loop (l : Arm) (n : E) (vs : List Val) (d : Nat) (p : Ap) :=
  Ap.loop n l.ks vs l.cw false l.ca (l.map.move l.dest true l.body) d p

def captures (r : Nat) (x : Frame) (k : Nat) (cw : List E) (ca : List Nat) : Frame :=
  (puts .nil k (denOuts μ cd cw x.1 r),aputs .nil (k+cw.length) (ca.map (aval x.2)))

theorem Arm.agree (l : Arm) {z : Frame} (r) (hk : kinds l.seed = l.ks)
    (hx : Below l.base x y) (hz : Below l.base z y) :
    Agree l.map (bindS l.ks 0 (packV μ cd l.ks l.seed z.1 z.2 r)
      (captures μ cd r x l.ks.length l.cw l.ca)) y 1 r := by
  let cap := captures μ cd r x l.ks.length l.cw l.ca
  let v := packV μ cd l.ks l.seed z.1 z.2 r
  constructor
  · intro i j e
    simp only [map] at e
    split at e
    · rename_i hi
      have hz' : val z.1 i = val y.1 i := (hz.agree r).w i i (by simp [low,hi])
      cases h : locate i (l.seed.map seedWord) 0 with
      | some k =>
        rw [h] at e
        have ej : k = j := Option.some.inj e
        subst k
        apply Eq.trans _ hz'
        apply fromStateWord μ cd r 1 l.seed 0 i j _ h
        rw [hk,readState,← hk,tuplePack]
      | none =>
        rw [h] at e
        obtain ⟨hj,he⟩ := fromWords μ cd x.1 r i j l.cw l.ks.length .nil e
        have eq := (outside l.ks 0 (wordsOf _ v) (arrsOf _ v) cap j (.inr (by omega))).1
        unfold bindS val
        rw [eq, (hx i hi).1.symm]
        exact he
    · contradiction
  · intro i j e
    simp only [map] at e
    split at e
    · rename_i hi
      have hz' : aval z.2 i = aval y.2 i := (hz.agree r).a i i (by simp [low,hi])
      cases h : locate i (l.seed.map arrayId) 0 with
      | some k =>
        rw [h] at e
        have ej : k = j := Option.some.inj e
        subst k
        apply Eq.trans _ hz'
        apply fromState μ cd r 1 l.seed 0 i j _ h
        rw [hk,readState,← hk,tuplePack]
      | none =>
        rw [h] at e
        obtain ⟨hj,he⟩ := fromArrays x.2 i j l.ca (l.ks.length+l.cw.length) .nil e
        have eq := (outside l.ks 0 (wordsOf _ v) (arrsOf _ v) cap j (.inr (by omega))).2
        unfold bindS aval
        rw [eq, (hx i hi).2.symm]
        exact he
    · contradiction
  · simp [map]

end Schedule

/-! ### Zero and one turn -/

namespace Schedule
open Thin (Arrays Cont)
variable (μ : Nat) (cd : Call) {m : Map} {x y : Frame} {s r : Nat}

private theorem frameBind {α β γ : Type} (x : May α) (f : α → May β) (g : β → May γ) :
    Except.bind (Except.bind x f) g = Except.bind x (fun a => Except.bind (f a) g) := by
  cases x <;> rfl

private theorem afterRun (μ : Nat) (cd : Call) (F : AFns) (p : Ap) (c : Trie Nat) (ac : Trie (Array Nat))
    (r : Nat) (α β : Type) (K : List Val → Trie Nat → Trie (Array Nat) → May α) (k : α → May β) :
    Except.bind (p.run μ cd F c ac r α K) k =
      p.run μ cd F c ac r β (fun vs w a => Except.bind (K vs w a) k) := by
  induction p generalizing c ac K with
  | ret => rfl
  | word _ _ _ ih | arr _ _ _ ih => exact ih _ _ _
  | req alt _ _ _ _ ih => cases alt <;> rw [Ap.run, Ap.run] <;> split <;> first | rfl | exact ih _ _ _
  | join _ _ _ _ _ _ ia ib ir =>
    rw [Ap.run, Ap.run]
    split
    · rw [ia]; simp only [ir]
    · rw [ib]; simp only [ir]
  | loop _ _ _ _ _ _ _ _ _ _ ih | call _ _ _ _ _ ih =>
    rw [Ap.run, Ap.run, frameBind]
    simp only [ih]

private theorem onceBind {σ α : Type} (f : Nat → σ → May (ForInStep σ)) (s : σ) (k : σ → May α) :
    Except.bind (loopExc f 1 s) k =
    Except.bind (f 1 s) (fun x => match x with | .done y | .yield y => k y) := by
  rw [loopExc]
  cases f 1 s with
  | error => rfl
  | ok v => cases v <;> rfl

variable (F : AFns) {α : Type} (r : Nat) (K : Cont α)

def next (x : Frame) (ks : List Bool) (d : Nat) (p : Ap) (v : StK ks) :=
  p.run μ cd F (bindS ks d v x).1 (bindS ks d v x).2 r α K

theorem skip (l : Arm) (n vs d p) (hn : E.den μ cd n x.1 r = 0) :
    (l.loop n vs d p).run μ cd F x.1 x.2 r α K =
      next μ cd F r K x l.ks d p (packV μ cd l.ks vs x.1 x.2 r) := by
  rw [Arm.loop,run,hn,loopExc]
  rfl

theorem once (base ks seed clock body) (n vs d p) {z : Frame}
    (ok : (arm base ks seed clock body).valid)
    (hx : Below base x y) (hz : Below base z y)
    (hv : packV μ cd ks vs x.1 x.2 r = packV μ cd ks seed z.1 z.2 r)
    (hn : E.den μ cd n x.1 r = 1) :
    ((arm base ks seed clock body).loop n vs d p).run μ cd F x.1 x.2 r α K =
      body.run μ cd F y.1 y.2 r α (fun us w a =>
        next μ cd F r K x ks d p (packV μ cd ks us w a r)) := by
  let l := arm base ks seed clock body
  obtain ⟨hk,valid⟩ := Bool.and_eq_true_iff.mp ok
  have h := l.agree μ cd r (beq_iff_eq.mp hk) hx hz
  change (Ap.loop n ks vs l.cw false l.ca (l.map.move l.dest true body) d p).run μ cd F x.1 x.2 r α K = _
  rw [run,hn,hv,onceBind,afterRun]
  apply h.move μ cd F l.dest body valid true
  intro us w a vs c b e
  change next μ cd F r K x ks d p (packV μ cd ks us w a 1) = _
  rw [pack μ cd 1 w a,pack μ cd r c b,e]

def neg (t : Cnd) : E := .op1 .iszero t.word
def pos (t : Cnd) : E := .op1 .iszero (neg t)

theorem negEq (t c) :
    (neg t).den μ cd c r = if t.holds μ cd c r then 0 else 1 := by
  simp only [neg,E.den,un,wiszero,(word_den μ cd c r t).1]
  split <;> simp [*]

theorem posEq (t c) :
    (pos t).den μ cd c r = if t.holds μ cd c r then 1 else 0 := by
  rw [pos,E.den,negEq]
  split <;> rfl

def single (base : Nat) (t : Cnd) (a b : Ap) (ks : List Bool) (d : Nat) (p : Ap)
    (seed : List Val) (body : Ap) (n : E) : Ap :=
  let l := arm base ks seed n body
  if l.valid then l.loop n seed d p else .join t a b ks d p

theorem reflBelow (d) (x : Frame) : Below d x x := fun _ _ => ⟨rfl,rfl⟩

theorem singleEq (base t a b ks d p seed body n)
    (side : (a = ret seed ∧ body = b ∧ n = neg t) ∨
      (b = ret seed ∧ body = a ∧ n = pos t)) :
    (single base t a b ks d p seed body n).run μ cd F x.1 x.2 r α K =
      (join t a b ks d p).run μ cd F x.1 x.2 r α K := by
  unfold single
  dsimp only
  split
  · rename_i ok
    rcases side with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · by_cases ht : t.holds μ cd x.1 r
      · rw [skip μ cd F r K _ _ _ _ _ (by simp [negEq, ht]),run,ite_eq_left ht]; rfl
      · rw [once μ cd F r K _ _ _ _ _ _ _ _ _ ok (reflBelow _ x) (reflBelow _ x) rfl
          (by simp [negEq,ht]),Ap.run.eq_6,ite_eq_right ht]; rfl
    · by_cases ht : t.holds μ cd x.1 r
      · rw [once μ cd F r K _ _ _ _ _ _ _ _ _ ok (reflBelow _ x) (reflBelow _ x) rfl
          (by simp [posEq,ht]),Ap.run.eq_6,ite_eq_left ht]; rfl
      · rw [skip μ cd F r K _ _ _ _ _ (by simp [posEq, ht]),run,ite_eq_right ht]; rfl
  · rfl

end Schedule

/-! ### Complementary loops -/

namespace Schedule
open Thin (Arrays Cont)
variable (μ : Nat) (cd : Call) {m : Map} {x y : Frame} {s r : Nat}

-- Follow array updates backwards. A guessed root only affects layout.
-- Arm.valid checks that every redirected read has the right source.
def traceRoots : Ap → List (Option Nat)
  | .ret vs => vs.map arrayId
  | .arr d (.aset i _ _) p => (traceRoots p).map fun j => if j == some d then some i else j
  | .loop _ ks vs _ _ _ _ d p | .call _ vs ks d p =>
    let arrays := vs.filterMap arrayId
    (traceRoots p).map fun j => do
      let i ← j
      if i < d || i ≥ d + ks.length then return i
      arrays[((ks.take (i-d)).filter id).length]?
  | .word _ _ p | .arr _ _ p | .req _ _ _ _ p | .join _ _ _ _ _ p => traceRoots p

def roots (base : Nat) (p : Ap) := (traceRoots p).map fun i => i.filter (· < base)

def seeds (d : Nat) : List Bool → List (Option Nat) → List Val × Nat
  | [], _ => ([],d)
  | false :: ks, rs =>
    let (vs,j) := seeds d ks rs.tail
    (.w (.num 0) :: vs,j)
  | true :: ks, rs =>
    let i := rs.headD none
    let (vs,j) := seeds (if i.isSome then d else d+1) ks rs.tail
    (.a (i.getD d) :: vs,j)

def empties (d : Nat) : Nat → Ap → Ap
  | 0, p => p
  | n+1, p => .arr d (.alit []) (empties (d+1) n p)

theorem emptyEq (F : AFns) (r) {α} (K : Cont α) (d n) (p : Ap) (c : Trie Nat) (a : Arrays) :
    ∃ b, Below d (c,b) (c,a) ∧
      (empties d n p).run μ cd F c a r α K = p.run μ cd F c b r α K := by
  induction n generalizing d a with
  | zero => exact ⟨a,reflBelow _ _,rfl⟩
  | succ n ih =>
    obtain ⟨b,h,e⟩ := ih (d+1) (a.put (d+1) d #[])
    refine ⟨b,?_,e⟩
    intro i hi
    exact ⟨rfl,(h i (by omega)).2.trans (Trie.get_put_other _ _ _ _ _ (by omega))⟩

def shift (d j : Nat) (i : Nat) := j + (i-d)

def resume (ks : List Bool) (d j : Nat) := (low d).bind ks d j

variable (F : AFns) (r : Nat) {α : Type} (K : Cont α)

theorem resumeEq (ks d j p) (v : StK ks) (hx : Below d x y)
    (ok : (resume ks d j).valid (shift d j) p) (hk : Observes μ cd r K) :
    next μ cd F r K x ks j ((resume ks d j).move (shift d j) false p) v =
      next μ cd F r K y ks d p v :=
  ((hx.agree r).state ks d j v).move μ cd F _ p ok false K K hk

def flip (i : Nat) : E := .op1 .iszero (.var i)

def pair (base : Nat) (a b : Ap) (ks : List Bool) (d : Nat) (p : Ap)
    (seed : List Val) (i : Nat) : Ap :=
  let j := i+1
  let u := j+ks.length
  let rest := (resume ks d u).move (shift d u) false p
  let second := (arm base ks seed (flip i) b).loop (flip i) (slots ks j) u rest
  (arm base ks seed (.var i) a).loop (.var i) seed j second

def pairOk (base : Nat) (a b : Ap) (ks : List Bool) (d : Nat) (p : Ap)
    (seed : List Val) (i : Nat) : Bool :=
  let u := i+1+ks.length
  base ≤ d && d ≤ i && (arm base ks seed (.var i) a).valid && (arm base ks seed (flip i) b).valid &&
    (resume ks d u).valid (shift d u) p

theorem pairEq (base t a b ks d p seed i)
    (ok : pairOk base a b ks d p seed i) (hx : Below d x y)
    (hi : x.1.get i = some (if Cnd.holds μ cd t y.1 r then 1 else 0))
    (hk : Observes μ cd r K) :
    (pair base a b ks d p seed i).run μ cd F x.1 x.2 r α K =
      (join t a b ks d p).run μ cd F y.1 y.2 r α K := by
  simp only [pairOk,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hb,hd⟩,ha⟩,hc⟩,hr⟩ := ok
  have h : Below base x y := fun k he => hx k (by omega)
  let j := i+1
  let u := j+ks.length
  have low' (v : StK ks) : Below d (bindS ks j v x) y := hx.state (by omega) _ _
  have saved (v : StK ks) : (bindS ks j v x).1.get i = x.1.get i :=
    (outside ks j _ _ _ i (.inl (by omega))).1
  unfold pair
  dsimp only
  rw [Ap.run.eq_6]
  split
  · rename_i ht
    rw [once μ cd F r K _ _ _ _ _ _ _ _ _ ha h h rfl (by simp [E.den,hi,ht])]
    apply congrArg
    funext vs w ar
    let v := packV μ cd ks vs w ar r
    unfold next
    rw [skip μ cd F r K (x := bindS ks j v x) _ _ _ _ _ (by
      simp [flip,E.den,saved,hi,ht]; rfl)]
    change next μ cd F r K _ ks u _ (packV μ cd ks (slots ks j) _ _ r) = _
    rw [repack]
    exact resumeEq μ cd F r K ks d u p v (low' v) hr hk
  · rename_i ht
    rw [skip μ cd F r K _ _ _ _ _ (by simp [E.den,hi,ht])]
    let v := packV μ cd ks seed x.1 x.2 r
    have h' : Below base (bindS ks j v x) y := fun k he => low' v k (by omega)
    unfold next
    erw [once μ cd F r K _ _ _ _ _ (flip i) _ _ _ hc h' h (repack μ cd r ks j x v) (by
      simp [flip,E.den,saved,hi,ht]; rfl)]
    apply congrArg
    funext vs w ar
    exact resumeEq μ cd F r K ks d u p _ (low' v) hr hk

-- Use an incoming array root as the seed when possible. A missing root
-- needs an empty array. Save the condition after those slots, then pass
-- the first loop's results directly to the complementary loop.
def dual (base : Nat) (t : Cnd) (a b : Ap) (ks : List Bool) (d : Nat) (p : Ap) :=
  let (seed,i) := seeds d ks ((roots base a).zipWith (fun x y => x <|> y) (roots base b))
  if pairOk base a b ks d p seed i then
    empties d (i-d) (.word i (.of (pos t)) (pair base a b ks d p seed i))
  else .join t a b ks d p

theorem dualEq (base t a b ks d p) (c : Trie Nat) (ac : Arrays) (hk : Observes μ cd r K) :
    (dual base t a b ks d p).run μ cd F c ac r α K =
      (join t a b ks d p).run μ cd F c ac r α K := by
  unfold dual
  dsimp only
  split
  · rename_i ok
    obtain ⟨ar,h,e⟩ := emptyEq μ cd F r K d _ _ c ac
    rw [e,run]
    apply pairEq μ cd F r K (x := (_,ar)) (y := (c,ac)) _ _ _ _ _ _ _ _ _ ok _ _ hk
    · intro k he
      simp only [pairOk,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨Trie.get_put_other _ _ _ _ _ (by omega),(h k he).2⟩
    · simp only [WOp.den,posEq,Trie.get_put_same _ _ _ _ (Nat.lt_succ_self _)]
  · rfl

end Schedule
open Schedule

/-- Lower an array choice to one turn or two complementary turns. Invalid
    layouts (including reads of an outer countdown) leave the choice intact. -/
def guardArms (base : Nat) : Ap → Ap
  | .join t a b ks d p =>
    match a,b with
    | .ret vs,_ => single base t a b ks d p vs b (Schedule.neg t)
    | _,.ret vs => single base t a b ks d p vs a (pos t)
    | _,_ => dual base t a b ks d p
  | p => p

theorem guardArms_sound (base : Nat) (p : Ap) (μ : Nat) (cd : Call) (F : AFns)
    (c : Trie Nat) (a : Thin.Arrays) (r : Nat) (α) (K : Thin.Cont α) (hk : Observes μ cd r K) :
    (guardArms base p).run μ cd F c a r α K = p.run μ cd F c a r α K := by
  cases p <;> try rfl
  unfold guardArms
  dsimp only
  split
  · exact singleEq μ cd F r K (x := (c,a)) _ _ _ _ _ _ _ _ _ _ (.inl ⟨rfl,rfl,rfl⟩)
  · exact singleEq μ cd F r K (x := (c,a)) _ _ _ _ _ _ _ _ _ _ (.inr ⟨rfl,rfl,rfl⟩)
  · exact dualEq μ cd F r K _ _ _ _ _ _ _ _ _ hk

/-! ### Final word consumers -/

namespace Schedule
open Thin (Arrays Cont)
variable (μ : Nat) (cd : Call) {m : Map} {x y : Frame} {s r : Nat}

def straight : Ap → Bool
  | .word _ _ p => straight p
  | .ret vs => !(kinds vs).contains true
  | _ => false

def hashes : Ap → Bool
  | .word _ (.ahash ..) _ => true
  | .word _ _ p => hashes p
  | _ => false

def alias (d i : Nat) : Map := ⟨some,fun j => some (if j == d then i else j),true⟩

def consume (t : Cnd) (d : Nat) (p a b : Ap) :=
  let ks := kinds p.rets
  Ap.join t a b ks d (.ret (slots ks d))

variable (F : AFns) (r : Nat) {α : Type} (K : Cont α)

def cont (x : Frame) (ks : List Bool) (d : Nat) (p : Ap) : Cont α :=
  fun vs w a => next μ cd F r K x ks d p (packV μ cd ks vs w a r)

theorem observeCont (ks d p) : Observes μ cd r (cont μ cd F r K x ks d p) :=
  packed μ cd r ks (next μ cd F r K x ks d p)

theorem straightEq (d : Nat) (p : Ap) (ok : straight p) (hk : Observes μ cd r K) :
    p.run μ cd F y.1 y.2 r α
      (cont μ cd F r K x (kinds p.rets) d (.ret (slots (kinds p.rets) d))) =
      p.run μ cd F y.1 y.2 r α K := by
  induction p generalizing y <;> try contradiction
  case word i o p ih => exact ih (y := (y.1.put (i+1) i (o.den μ cd y.1 y.2 r),y.2)) ok
  case ret vs =>
    apply hk
    exact (readState μ cd r (kinds vs) d x _).trans (tuplePack μ cd r y.1 y.2 vs)

theorem aliasEq (d i : Nat) (p : Ap) (ok : straight p) (valid : (alias d i).valid id p)
    (hk : Observes μ cd r K) :
    ((alias d i).move id false p).run μ cd F x.1 x.2 r α
        (cont μ cd F r K x (kinds p.rets) d (.ret (slots (kinds p.rets) d))) =
      (ret [.a i]).run μ cd F x.1 x.2 r α (cont μ cd F r K x [true] d p) := by
  let y : Frame := (x.1,x.2.put (d+1) d (aval x.2 i))
  have h : Agree (alias d i) x y r r := by
    constructor
    · intro k j e
      cases Option.some.inj e
      rfl
    · intro k j e
      simp only [alias,beq_iff_eq,Option.some.injEq] at e
      subst j
      split
      · subst k; simp only [y,aval,Trie.get_put_same _ (d+1) _ d (by omega)]
      · rename_i hn; simp only [y,aval,Trie.get_put_other _ _ _ _ _ hn]
    · exact fun _ => rfl
  refine Eq.trans (h.move μ cd F id p valid false _ _ (observeCont μ cd F r K _ _ _)) ?_
  exact straightEq μ cd (x := x) (y := y) F r K d p ok hk

theorem freshEq (d i : Nat) (n v : E) (p : Ap) (ok : straight p) (hk : Observes μ cd r K) :
    (arr d (.anew n v) p).run μ cd F x.1 x.2 r α
        (cont μ cd F r K x (kinds p.rets) d (.ret (slots (kinds p.rets) d))) =
      (arr i (.anew n v) (.ret [.a i])).run μ cd F x.1 x.2 r α (cont μ cd F r K x [true] d p) := by
  let u := (AOp.anew n v).den μ cd x.1 x.2 r
  have e : aval (x.2.put (i+1) i u) i = u := by rw [aval,Trie.get_put_same _ _ _ _ (by omega)]
  change p.run μ cd F x.1 (x.2.put (d+1) d u) r α _ =
    p.run μ cd F x.1 (x.2.put (d+1) d (aval (x.2.put (i+1) i u) i)) r α K
  rw [e]
  exact straightEq μ cd (x := x) (y := (x.1,x.2.put (d+1) d u)) F r K d p ok hk

end Schedule
open Schedule

/-- Move the final word reads into both arms of an array choice. -/
def consumerJoin? : Ap → Option Ap
  | .join t a b [true] d p =>
    if straight p then
      match a,b with
      | .ret [.a i],.ret [.a j] =>
        if i != j && hashes p && (alias d i).valid id p && (alias d j).valid id p then
          some <| consume t d p ((alias d i).move id false p) ((alias d j).move id false p)
        else none
      | .arr i (.anew n v) (.ret [.a k]),.arr j (.anew m w) (.ret [.a l]) =>
        if i == k && j == l then some <| consume t d p (.arr d (.anew n v) p) (.arr d (.anew m w) p)
        else none
      | _,_ => none
    else none
  | _ => none

def consumerJoin (p : Ap) := p.consumerJoin?.getD p

theorem consumerJoin_sound (q : Ap) (μ : Nat) (cd : Call) (F : AFns)
    (c : Trie Nat) (a : Thin.Arrays) (r : Nat) (α) (K : Thin.Cont α) (hk : Observes μ cd r K) :
    q.consumerJoin.run μ cd F c a r α K = q.run μ cd F c a r α K := by
  unfold consumerJoin consumerJoin?
  split
  · split
    · rename_i ok
      split
      · split
        · rename_i h
          simp only [Bool.and_eq_true] at h
          rw [Option.getD_some,consume,Ap.run.eq_6,Ap.run.eq_6]
          split
          · exact aliasEq μ cd (x := (c,a)) F r K _ _ _ ok h.1.2 hk
          · exact aliasEq μ cd (x := (c,a)) F r K _ _ _ ok h.2 hk
        · rfl
      · split
        · rename_i h
          simp only [Bool.and_eq_true,beq_iff_eq] at h
          obtain ⟨rfl,rfl⟩ := h
          rw [Option.getD_some,consume,Ap.run.eq_6,Ap.run.eq_6]
          split <;> exact freshEq μ cd (x := (c,a)) F r K _ _ _ _ _ ok hk
        · rfl
      · rfl
    · rfl
  · rfl

/-! ### Loop-local zero buffers -/

namespace Schedule
open Thin (Arrays Cont)
variable (μ : Nat) (cd : Call) {m : Map} {x y : Frame} {s r : Nat}

namespace Buffer

/-- Clear only the cells touched by this turn, including repeated or
    out-of-range indices. No allocation or length scan at the back edge. -/
def eraseWrites (a : Array Nat) : List Nat → Array Nat
  | [] => a
  | i :: is => eraseWrites (a.set! i 0) is

theorem eraseComm (i : Nat) (is : List Nat) (a : Array Nat) :
    eraseWrites (a.set! i 0) is = (eraseWrites a is).set! i 0 := by
  induction is generalizing a with
  | nil => rfl
  | cons j is ih =>
    have e : (a.set! i 0).set! j 0 = (a.set! j 0).set! i 0 := by
      by_cases he : i = j
      · rw [he]
      apply Array.toList_inj.mp
      simp only [toList_set, ← list_set_setAt]
      exact List.set_comm 0 0 he
    rw [eraseWrites, e, ih, eraseWrites]

theorem eraseStep (a : Array Nat) (n : Nat) (is : List Nat) (i v : Nat)
    (h : eraseWrites a is = Array.replicate n 0) :
    eraseWrites (a.set! i v) (i :: is) = Array.replicate n 0 := by
  have e : (a.set! i v).set! i 0 = a.set! i 0 := by
    apply Array.toList_inj.mp
    simp only [toList_set, ← list_set_setAt, List.set_set]
  rw [eraseWrites, e, eraseComm, h]
  apply Array.toList_inj.mp
  simp only [toList_set, ← list_set_setAt, Array.toList_replicate]
  clear h
  induction n generalizing i with
  | zero => simp
  | succ n ih => cases i <;> simp [List.replicate_succ]

def reset (slot fresh : Nat) (vs : List Val) : List E → Ap
  | [] => .ret (hdV vs :: .a slot :: vs.tail)
  | i :: is => .arr fresh (.aset slot i (.num 0)) (reset fresh (fresh+1) vs is)

def turn (F : AFns) (r : Nat) (ks : List Bool) (p : Ap) (x : Frame) :=
  p.run μ cd F x.1 x.2 r _ (fun vs w a => endA μ cd ks vs w a r)

def extend (k : Bool) (ks : List Bool) (n : Nat) (v : StK (k::ks)) : StK (true::k::ks) :=
  (Array.replicate n 0,v)

theorem resetEq (F r k ks n slot fresh vs is) (c : Trie Nat) (a : Arrays)
    (ok : (vs.flatMap Thin.readV).all (· < fresh))
    (clear : eraseWrites (aval a slot) (denOuts μ cd is c r) = Array.replicate n 0) :
    turn μ cd F r (true::k::ks) (reset slot fresh vs is) (c,a) =
    encTurn (extend k ks n) (endA μ cd (k::ks) vs c a r) := by
  induction is generalizing a fresh slot with
  | nil =>
    change aval a slot = Array.replicate n 0 at clear
    change Except.ok (stepOf ((hdV vs).wd μ cd c r)
      (aval a slot,packV μ cd (k::ks) vs.tail c a r)) = _
    rw [clear,endA]
    cases (hdV vs).wd μ cd c r <;> rfl
  | cons i is ih =>
    let v := (aval a slot).set! (i.den μ cd c r) 0
    let b := a.put (fresh+1) fresh v
    have e : aval b fresh = v := by simp [aval,b,Trie.get_put_same _ (fresh+1) _ fresh (by omega)]
    have same : results μ cd r vs c b = results μ cd r vs c a := by
      apply List.map_congr_left
      intro u hu
      cases u with
      | w => rfl
      | a j =>
        have hj := List.all_eq_true.mp ok j (List.mem_flatMap.mpr ⟨.a j,hu,by simp [Thin.readV]⟩)
        simp only [decide_eq_true_eq] at hj
        exact congrArg Sum.inr (show aval b j = aval a j by
          unfold b aval; rw [Trie.get_put_other _ _ _ _ _ (by omega)])
    have bound : (vs.flatMap Thin.readV).all (· < fresh+1) := by
      exact List.all_eq_true.mpr fun j hj => decide_eq_true (Nat.lt_succ_of_lt
        (of_decide_eq_true (List.all_eq_true.mp ok j hj)))
    refine Eq.trans (ih fresh (fresh+1) b bound (by rw [e]; exact clear)) ?_
    rw [finish,finish,same]

-- A saved index is re-evaluated at the back edge. Reject a word write
-- if it could change any such expression (or the allocation length).
theorem stable (r d w) (c : Trie Nat) (es : List E) (ok : !(es.flatMap refs).contains (some d)) :
    denOuts μ cd es (c.put (d+1) d w) r = denOuts μ cd es c r := by
  let m : Map := ⟨fun i => if i = d then none else some i, some, true⟩
  have h (u : Trie Nat) (hu : ∀ i, i ≠ d → u.get i = c.get i) : Agree m (c,.nil) (u,.nil) r r := by
    constructor
    · intro i j e
      simp [m] at e
      rw [← e.2,val,val,hu i e.1]
    · intro i j e; cases Option.some.inj e; rfl
    · exact fun _ => rfl
  have valid : (es.flatMap refs).all m.knows := by
    apply List.all_eq_true.mpr
    intro i hi
    cases i with
    | none => rfl
    | some j =>
      have ne : j ≠ d := by intro a; subst j; simp [hi] at ok
      simp [Map.knows,m,ne]
  exact ((h _ (fun _ hi => Trie.get_put_other _ _ _ _ _ hi)).outs μ cd es valid).1.symm.trans
    ((h c (by intros; rfl)).outs μ cd es valid).1

def allocation : Ap → Option E
  | .word _ _ p => allocation p
  | .arr _ (.anew n (.num 0)) _ => some n
  | .arr _ (.anew ..) _ => none
  | .arr _ _ p => allocation p
  | _ => none

structure Track where
  slot : Nat := 0
  writes : List E := []
  fresh : Nat := 1

def Track.step (t : Track) (j : Nat) (o : AOp) : Track :=
  let u := { t with fresh := max t.fresh (j+1) }
  match o with
  | .aset i e _ => if i == t.slot then { u with slot := j, writes := e :: t.writes } else u
  | _ => u

-- Clearing the recorded cells of the current buffer restores the seed.
def Clear (r n : Nat) (x : Frame) (t : Track) :=
  eraseWrites (aval x.2 t.slot) (denOuts μ cd t.writes x.1 r) = Array.replicate n 0

theorem stepEq (r n j o t) (h : Clear μ cd r n x t) (hj : j ≠ t.slot) :
    Clear μ cd r n (x.1,x.2.put (j+1) j (AOp.den μ cd o x.1 x.2 r)) (t.step j o) := by
  have keep (v : Array Nat) : aval (x.2.put (j+1) j v) t.slot = aval x.2 t.slot := by
    rw [aval,Trie.get_put_other _ _ _ _ _ (Ne.symm hj)]; rfl
  cases o with
  | alit | anew => simp only [Clear,Track.step,keep]; exact h
  | aset i e v =>
    simp only [Clear,Track.step,beq_iff_eq]
    split
    · subst i
      simp only [denOuts,aval,Trie.get_put_same _ (j+1) _ j (by omega),AOp.den]
      exact eraseStep _ _ _ _ _ h
    · simp only [keep]; exact h

/-! ### Tracking stores through a straight-line body -/

-- Before the allocation, protect the invariant length against overwrites.
-- At the allocation, redirect its binding to the zero buffer in slot 0.
-- Afterwards, collect stores in reverse order for the reset at return.
def go (m : Map) (t : Track) (pending : Bool) : Ap → Option Ap
  | .word d o p =>
    if m.okW o && !(t.writes.flatMap refs).contains (some (d+1)) &&
        !(pending && ((allocation p).toList.flatMap refs).contains (some d)) then
      (go (m.word d (d+1)) { t with fresh := max t.fresh (d+2) } pending p).map
        (.word (d+1) (m.op o))
    else none
  | .arr d o p =>
    match o with
    | .anew _ (.num 0) =>
      if pending && t.slot == 0 && t.writes.isEmpty then
        go (m.arr d 0) { t with fresh := max t.fresh (d+2) } false p
      else none
    | .anew .. => none
    | _ =>
      let u := m.array o
      if m.okA o && d+1 != t.slot then
        (go (m.arr d (d+1)) (t.step (d+1) u) pending p).map (.arr (d+1) u)
      else none
  | .ret vs =>
    let us := vs.map m.value
    if !pending && m.okV vs && (us.flatMap Thin.readV).all (· < t.fresh) then
      some (reset t.slot t.fresh us t.writes)
    else none
  | _ => none

def Pending (r n : Nat) (y : Frame) (b : Bool) (p : Ap) :=
  b → ∃ e, allocation p = some e ∧ e.den μ cd y.1 r = n

theorem reuse (h : Agree m x y r r) (d : Nat) :
    Agree (m.arr d 0) x (y.1,y.2.put (d+1) d (aval x.2 0)) r r := by
  refine ⟨h.w,?_,h.clock⟩
  intro i j e
  simp only [Map.arr,put,beq_iff_eq] at e
  split at e
  · subst i; cases e
    simp only [aval, Trie.get_put_same _ (d+1) _ d (by omega)]
  · rename_i hn
    rw [h.a i j (Option.filter_eq_some_iff.mp e).1]
    simp only [aval,Trie.get_put_other _ _ _ _ _ hn]

theorem goEq (F r n k ks) (p q : Ap) (t : Track) (b : Bool)
    (eq : go m t b p = some q) (h : Agree m x y r r)
    (hc : Clear μ cd r n x t) (hl : Pending μ cd r n y b p) :
    turn μ cd F r (true::k::ks) q x = encTurn (extend k ks n) (turn μ cd F r (k::ks) p y) := by
  induction p generalizing q m t b x y <;> unfold go at eq
  case ret vs =>
    dsimp only at eq
    split at eq <;> try contradiction
    rename_i ok
    simp only [Bool.and_eq_true] at ok
    cases eq
    rw [resetEq μ cd F r k ks n _ _ _ _ _ _ ok.2 hc]
    exact congrArg _ (ended μ cd r (k::ks) _ _ _ _ _ _ (h.values μ cd vs ok.1.2).1)
  case word d o p ih =>
    split at eq <;> try contradiction
    rename_i ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp eq
    unfold turn
    rw [run,run,h.op μ cd o ok.1.1]
    apply ih _ _ _ hu (h.word d (d+1) _)
    · simp only [Clear,stable μ cd _ _ _ _ _ ok.1.2]; exact hc
    · intro hb
      obtain ⟨e,he,en⟩ := hl hb
      rw [allocation] at he
      refine ⟨e,he,?_⟩
      have hn := ok.2
      rw [hb,he,Bool.true_and] at hn
      exact (List.cons.inj (stable μ cd r d _ y.1 [e] hn)).1.trans en
  case arr d o p ih =>
    split at eq
    · split at eq <;> try contradiction
      rename_i ok
      simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at ok
      obtain ⟨e,he,en⟩ := hl ok.1.1
      simp only [allocation,Option.some.injEq] at he
      subst e
      have ha : aval x.2 0 = Array.replicate n 0 := by
        rw [Clear,ok.1.2,ok.2] at hc
        exact hc
      unfold turn
      rw [run,AOp.den,E.den,en,← ha]
      exact ih _ _ _ eq (reuse h d) hc (by intro h; contradiction)
    · contradiction
    · dsimp only at eq
      split at eq <;> try contradiction
      rename_i ok
      simp only [Bool.and_eq_true,bne_iff_ne] at ok
      obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp eq
      unfold turn
      rw [run,run,← h.array μ cd o ok.1]
      apply ih _ _ _ hu (h.arr d (d+1) _) (stepEq μ cd _ _ _ _ _ hc ok.2)
      cases o with
      | aset | alit => exact hl
      | anew => grind
  all_goals contradiction

/-! ### Invariant lengths and shifted captures -/

def outer (k : Nat) (cw : List E) : E → Option E
  | .num n => some (.num n)
  | .var i => if k ≤ i then cw[i-k]? else none
  | _ => none

theorem nthWord (c r) (es : List E) (i : Nat) (e : E) (h : es[i]? = some e) :
    nth (denOuts μ cd es c r) i = e.den μ cd c r := by
  induction es generalizing i with
  | nil => simp at h
  | cons a es ih =>
    cases i with
    | zero => simp at h; subst a; rfl
    | succ i => exact ih i h

theorem outerEq (r t ks cw ca e u) (v : StK ks) (he : outer ks.length cw e = some u) :
    E.den μ cd e (bindS ks 0 v (captures μ cd r x ks.length cw ca)).1 t =
      u.den μ cd x.1 r := by
  cases e <;> simp only [outer] at he <;> try contradiction
  case num => cases he; rfl
  · rename_i i
    split at he <;> try contradiction
    rename_i hi
    have hj := List.getElem?_eq_some_iff.mp he
    obtain ⟨hj,_⟩ := hj
    rw [E.den,bindS,(outside ks 0 _ _ _ i (.inr (by omega))).1]
    simp only [captures,get_puts,denOuts_length,ite_eq_left (show ks.length ≤ i ∧
      i < ks.length + cw.length from ⟨hi,by omega⟩)]
    exact nthWord μ cd _ _ _ _ _ he

def bumped : Map := ⟨fun i => some (i+1),fun i => some (i+1),true⟩

def insert (d : Nat) (a : Array Nat) (x : Frame) : Frame :=
  (x.1,x.2.put (d+1) d a)

theorem caps (r t k cw ca a) :
    Agree bumped (insert 0 a (captures μ cd r x (k+1) cw ca)) (captures μ cd r x k cw ca) t t := by
  constructor
  · intro i j h
    cases Option.some.inj h
    simp only [insert,captures,val,get_puts,Nat.succ_sub_succ_eq_sub,Trie.get,
      Nat.succ_add,Nat.succ_le_succ_iff,Nat.succ_lt_succ_iff]
  · intro i j h
    cases Option.some.inj h
    simp only [insert,captures,aval,Trie.get_put_other _ _ _ _ _ (Nat.succ_ne_zero i),
      Thin.getArrays,Thin.lookup,Trie.get, Nat.succ_add, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
  · exact fun _ => rfl

theorem bodyEq (F r t k ks cw ca e u p q) (v : StK (k::ks))
    (he : allocation p = some e) (hu : outer (k::ks).length cw e = some u)
    (hg : go (bumped.bind (k::ks) 0 1) {} true p = some q) :
    turn μ cd F t (true::k::ks) q (bindS (true::k::ks) 0 (extend k ks (u.den μ cd x.1 r) v)
      (captures μ cd r x (true::k::ks).length cw ca)) =
    encTurn (extend k ks (u.den μ cd x.1 r))
      (turn μ cd F t (k::ks) p (bindS (k::ks) 0 v (captures μ cd r x (k::ks).length cw ca))) := by
  have h := caps μ cd (x := x) r t (k::ks).length cw ca (Array.replicate (u.den μ cd x.1 r) 0)
  refine goEq μ cd F t _ k ks p q {} true hg (h.state _ 0 1 v) ?_
    (fun _ => ⟨e,he,outerEq μ cd (x := x) r t _ _ _ _ _ v hu⟩)
  change aval (bindS (k::ks) 1 v (insert 0 (Array.replicate (u.den μ cd x.1 r) 0)
    (captures μ cd r x (true::k::ks).length cw ca))).2 0 = _
  rw [aval,bindS,(outside (k::ks) 1 _ _ _ 0 (.inl (by omega))).2]
  simp only [insert,Trie.get_put_same _ 1 _ 0 (by omega)]

/-! ### Lifting a buffer across the loop -/

def free (d : Nat) (vs : List Val) (ca : List Nat) :=
  (vs.flatMap Thin.readV).all (· < d) && ca.all (· < d)

/-- Carry a zero buffer alongside a nonempty state. Inserting slot 0 shifts
    body captures by one and shifts the caller's results starting at d. -/
def lift (count : E) (ks : List Bool) (vs : List Val) (cw : List E) (wc : Bool)
    (ca : List Nat) (body : Ap) (d : Nat) (p : Ap) : Ap :=
  let raw := Ap.loop count ks vs cw wc ca body d p
  if ks.isEmpty then raw else
  match allocation body with
  | none => raw
  | some e =>
    match outer ks.length (cwAll count cw wc) e, go (bumped.bind ks 0 1) {} true body with
    | some u, some q =>
      let m := resume ks d (d+1)
      let f := shift d (d+1)
      if free d vs ca && m.valid f p then
        .arr d (.anew u (.num 0)) (.loop count (true::ks) (.a d::vs) cw wc ca q d (m.move f false p))
      else raw
    | _,_ => raw

theorem liftEq (F r) {α} (K : Cont α) (count ks vs cw wc ca body d p) (hk : Observes μ cd r K) :
    (lift count ks vs cw wc ca body d p).run μ cd F x.1 x.2 r α K =
    (loop count ks vs cw wc ca body d p).run μ cd F x.1 x.2 r α K := by
  cases ks with
  | nil => rfl
  | cons k ks =>
    simp only [lift,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte]
    split <;> try rfl
    rename_i e he
    split <;> try rfl
    rename_i u q hu hg
    split <;> try rfl
    rename_i ok
    simp only [free,Bool.and_eq_true] at ok
    let n := u.den μ cd x.1 r
    let a := x.2.put (d+1) d (Array.replicate n 0)
    have read (i) (hi : i < d) : aval a i = aval x.2 i := by
      unfold a aval; rw [Trie.get_put_other _ _ _ _ _ (by omega)]
    have cap : ca.map (aval a) = ca.map (aval x.2) := by
      exact List.map_congr_left fun i hi => read i (of_decide_eq_true (List.all_eq_true.mp ok.1.2 i hi))
    have init : packV μ cd (true::k::ks) (.a d::vs) x.1 a r =
        extend k ks n (packV μ cd (k::ks) vs x.1 x.2 r) := by
      have same : results μ cd r vs x.1 a = results μ cd r vs x.1 x.2 := by
        apply List.map_congr_left
        intro v hv
        cases v with
        | w => rfl
        | a i => exact congrArg Sum.inr (read i (of_decide_eq_true (List.all_eq_true.mp ok.1.1 i
            (List.mem_flatMap.mpr ⟨.a i,hv,by simp [Thin.readV]⟩))))
      change (aval a d,packV μ cd (k::ks) vs x.1 a r) = _
      rw [pack μ cd r x.1 a,pack μ cd r x.1 x.2,same]
      unfold a aval
      rw [Trie.get_put_same _ _ _ _ (by omega)]
      rfl
    rw [run]
    change (loop _ _ _ _ _ _ _ _ _).run μ cd F x.1 a r α K = _
    rw [run,run,cap,init]
    refine loopExc_link (extend k ks n) _ _ ?_ _ _ ?_ _ _
    · intro t v
      exact bodyEq μ cd (x := x) F r (min t (count.den μ cd x.1 r)) k ks _ ca e u body q v he hu hg
    · intro v
      refine resumeEq μ cd (x := insert d (Array.replicate n 0) (x.1,a)) (y := x)
        F r K (k::ks) d (d+1) p v ?_ ok.2 hk
      intro i hi
      simp [insert,a,Trie.get_put_other _ _ _ _ _ (show i ≠ d by omega)]

end Buffer
end Schedule

/-! ### Scheduling policy and frame tables -/

namespace Schedule
open Thin (Arrays Cont)

def any (test : Ap → Bool) (p : Ap) : Bool :=
  test p || match p with
    | .ret _ => false
    | .word _ _ q | .arr _ _ q | .req _ _ _ _ q | .call _ _ _ _ q => any test q
    | .loop _ _ _ _ _ _ b _ q => any test b || any test q
    | .join _ a b _ _ q => any test a || any test b || any test q

-- Callees precede their callers. Missing entries are conservatively effectful.
def effect (effects : List Bool) := any fun
  | .req .. | .arr _ (.anew ..) _ => true
  | .call i .. => effects[i]?.getD true
  | _ => false

def exits : Ap → Bool
  | .ret (.w (.num 1) :: _) => true
  | _ => false

def early (a b : Ap) (d : Nat) : Ap → Bool
  | .ret (.w (.var i) :: _) => i == d && (exits a || exits b)
  | _ => false

def guarded (effects : List Bool) (a b : Ap) (ks : List Bool) (d : Nat) (p : Ap) :=
  let arrays := ks.contains true
  let side := any fun
    | .arr .. => arrays && !early a b d p
    | .call i .. => arrays || effects[i]?.getD true
    | .loop _ _ _ _ _ _ body _ _ => arrays || any (fun | .req .. => true | _ => false) body
    | _ => false
  side a || side b

def protect (base : Nat) (guard : Bool) (p : Ap) := if guard then guardArms base p else p

def freshArms : Ap → Bool
  | .join _ (.arr ..) .. => true
  | _ => false

variable (μ : Nat) (cd : Call) (F : AFns) (c : Trie Nat) (ac : Arrays) (r : Nat)
  {α : Type} (K : Cont α)

def Same (p q : Ap) := ∀ c ac r α (K : Cont α), Observes μ cd r K →
  p.run μ cd F c ac r α K = q.run μ cd F c ac r α K

theorem protectEq (base g p) (hk : Observes μ cd r K) :
    (protect base g p).run μ cd F c ac r α K = p.run μ cd F c ac r α K := by
  unfold protect
  split
  · exact guardArms_sound _ _ _ _ _ _ _ _ _ _ hk
  · rfl

theorem joinEq (t a b ks d p a' b' p') (ha : Same μ cd F a' a) (hb : Same μ cd F b' b)
    (hp : Same μ cd F p' p) :
    Same μ cd F (.join t a' b' ks d p') (.join t a b ks d p) := by
  intro w ar s β L hl
  have h : cont μ cd F s L (w,ar) ks d p' = cont μ cd F s L (w,ar) ks d p := by
    funext vs u v
    exact hp _ _ _ _ L hl
  rw [run,run]
  split
  · exact (ha w ar s β _ (observeCont μ cd (x := (w,ar)) F s L ks d p')).trans
      (congrArg (a.run μ cd F w ar s β) h)
  · exact (hb w ar s β _ (observeCont μ cd (x := (w,ar)) F s L ks d p')).trans
      (congrArg (b.run μ cd F w ar s β) h)

theorem loopEq (n ks vs cw wc ca body d p body' p') (hb : Same μ cd F body' body)
    (hp : Same μ cd F p' p) :
    Same μ cd F (.loop n ks vs cw wc ca body' d p') (.loop n ks vs cw wc ca body d p) := by
  intro w ar s β L hl
  rw [run,run]
  congr 1
  · apply congrArg (fun f => loopExc f _ _)
    funext t v
    exact hb _ _ _ _ _ (ended μ cd _ ks)
  · funext v
    exact hp _ _ _ _ L hl

end Schedule
open Schedule
open Thin (Cont)

/-- Schedule continuations first. An existing break can already guard stores,
    so decide whether to keep it before lowering either of its arms. -/
def schedule (direct : Bool) (effects : List Bool) (base : Nat) : Ap → Ap
  | .ret vs => .ret vs
  | .word d o p => .word d o (schedule direct effects (d+1) p)
  | .arr d o p => .arr d o (schedule direct effects (d+1) p)
  | .req b t data es p => .req b t data es (schedule direct effects base p)
  | .call i vs ks d p => .call i vs ks d (schedule direct effects (d+ks.length) p)
  | .loop n ks vs cw wc ca body d p =>
    let start := ks.length + cw.length + ca.length + (if wc then 1 else 0)
    Buffer.lift n ks vs cw wc ca (schedule direct effects start body) d
      (schedule direct effects (d+ks.length) p)
  | .join t a b ks d p =>
    let tail := schedule direct effects (d+ks.length) p
    let raw := Ap.join t a b ks d tail
    if direct || (early a b d tail && !guarded effects a b ks d tail) then raw else
    match consumerJoin? raw with
    | some q => protect base (freshArms q) q
    | none =>
      let x := schedule direct effects base a
      let y := schedule direct effects base b
      protect base (guarded effects x y ks d tail) (.join t x y ks d tail)

/-- Scheduling preserves all returned values and errors. Effects are a layout
    policy only. Even an inaccurate table cannot invalidate this equation. -/
theorem schedule_sound (direct effects base p μ cd F c ac r α) (K : Cont α)
    (hk : Observes μ cd r K) :
    (schedule direct effects base p).run μ cd F c ac r α K = p.run μ cd F c ac r α K := by
  induction p generalizing base c ac r α K with
  | ret => rfl
  | word d o p ih | arr d o p ih => exact ih _ _ _ _ _ K hk
  | req b t data es p ih =>
    cases b <;> rw [schedule,run,run] <;> split <;> first | rfl | exact ih _ _ _ _ _ K hk
  | call i vs ks d p ih =>
    rw [schedule,run,run]
    apply congrArg
    funext v
    exact ih _ _ _ _ _ K hk
  | loop n ks vs cw wc ca body d p ib ih =>
    rw [schedule, Buffer.liftEq μ cd (x := (c,ac)) F r K _ _ _ _ _ _ _ _ _ hk]
    exact loopEq μ cd F _ _ _ _ _ _ _ _ _ _ _ (ib _) (ih _) c ac r α K hk
  | join t a b ks d p ia ib ih =>
    let tail := schedule direct effects (d+ks.length) p
    have h := joinEq μ cd F t a b ks d p a b tail (by unfold Same; intros; rfl) (by unfold Same; intros; rfl)
      (ih _) c ac r α K hk
    rw [schedule]
    dsimp only
    split
    · exact h
    · split
      · rename_i q eq
        have e := consumerJoin_sound (.join t a b ks d tail) μ cd F c ac r α K hk
        rw [consumerJoin,eq,Option.getD_some] at e
        exact (protectEq μ cd F c ac r K _ _ _ hk).trans (e.trans h)
      · exact (protectEq μ cd F c ac r K _ _ _ hk).trans
          (joinEq μ cd F _ _ _ _ _ _ _ _ _ (ia _) (ib _) (ih _) c ac r α K hk)

def effectsOf (fns : List (List Bool × Ap)) : List Bool :=
  fns.foldl (fun es fn => es ++ [effect es fn.2]) []

def scheduleFrom (direct : Bool) (effects : List Bool) : List (List Bool × Ap) → List (List Bool × Ap)
  | [] => []
  | (pk,p) :: fs =>
    let q := schedule direct effects pk.length p
    (pk,q) :: scheduleFrom direct (effects ++ [effect effects q]) fs

/-- Schedule in dependency order, passing on the effects of the new bodies. -/
def scheduleFns (direct : Bool) := scheduleFrom direct []

theorem scheduleFrom_sound (direct effects fns μ cd) :
    afnsOf μ cd (scheduleFrom direct effects fns) = afnsOf μ cd fns := by
  induction fns generalizing effects with
  | nil => rfl
  | cons fn fs ih =>
    obtain ⟨pk,p⟩ := fn
    funext i F
    simp only [scheduleFrom,afnsOf,ih]
    apply congrArg
    funext j ks ws ars
    rw [schedule_sound direct effects _ _ μ cd F _ _ 0 _ _ (packed μ cd 0 ks Except.ok)]

theorem scheduleFns_sound (direct fns μ cd) :
    afnsOf μ cd (scheduleFns direct fns) = afnsOf μ cd fns :=
  scheduleFrom_sound direct [] fns μ cd

end Tarn.Ap
