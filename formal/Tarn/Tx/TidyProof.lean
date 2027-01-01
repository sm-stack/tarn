/- Why an entry that `tidyOk` accepts runs as the first one does. `Fits`
   says what `Seen` means of the values at a point, each rule of the checker
   keeps it, and `follow_ok` goes along both entries with it. -/
import Tarn.Tx.Tidy

namespace Tarn.Tx.DAG
open Kernel

/-! ### Bits -/

/-- What `inside` says of a word that is not known. -/
def Within (a m : Nat) : Prop := ∀ i, a.testBit i = true → m.testBit i = true

private theorem beq_iff {a b : Nat} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true,fun h => h ▸ Nat.beq_refl a⟩

private theorem land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
private theorem lor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl

theorem inside_ok {a m} (h : inside a m = true) : Within a m := by
  intro i hi
  have := congrArg (·.testBit i) (beq_iff.mp h)
  simp only [land_eq,Nat.testBit_and,hi,Bool.true_and] at this
  exact this

private theorem Within.trans {a b c} (h : Within a b) (h' : Within b c) : Within a c := fun i hi => h' i (h i hi)
private theorem Within.self (a) : Within a a := fun _ h => h

private theorem Within.eq {a m} (h : Within a m) : Nat.land a m = a := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [land_eq,Nat.testBit_and]
  cases ha : a.testBit i
  · rfl
  · rw [h i ha]; rfl

private theorem Within.le {a m} (h : Within a m) : a ≤ m := by
  rw [← h.eq]; exact Nat.and_le_right

private theorem Within.zero {a} (h : Within a 0) : a = 0 := Nat.le_zero.mp h.le

private theorem within_pow {a n} (h : a < 2^n) : Within a (2^n-1) := by
  intro i hi
  rw [Simplify.bit_mask,decide_eq_true_eq]
  exact Nat.lt_of_not_le fun le => by
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) le))] at hi
    cases hi

private theorem within_ones {a m} (h : a ≤ m) : Within a (ones m) := by
  unfold ones
  cases hm : Nat.beq m 0
  · exact within_pow (Nat.lt_of_le_of_lt h Nat.lt_log2_self)
  · cases beq_iff.mp hm
    cases Nat.le_zero.mp h
    exact Within.self 0

private theorem within_word {a} : Within a (W-1) ↔ a < W :=
  ⟨fun h => Nat.lt_of_le_of_lt h.le (by decide),fun h => within_pow (n := 256) h⟩

private theorem within_land {a b m n} (h : Within a m) (h' : Within b n) : Within (Nat.land a b) (Nat.land m n) := by
  intro i hi
  simp only [land_eq,Nat.testBit_and,Bool.and_eq_true] at hi ⊢
  exact ⟨h i hi.1,h' i hi.2⟩

private theorem within_lor {a b m n} (h : Within a m) (h' : Within b n) : Within (Nat.lor a b) (Nat.lor m n) := by
  intro i hi
  simp only [lor_eq,Nat.testBit_or,Bool.or_eq_true] at hi ⊢
  exact hi.imp (h i) (h' i)

private theorem within_xor {a b m n} (h : Within a m) (h' : Within b n) : Within (Nat.xor a b) (Nat.lor m n) := by
  intro i hi
  simp only [show Nat.xor a b = a ^^^ b from rfl,lor_eq,Nat.testBit_xor,Nat.testBit_or,Bool.or_eq_true] at hi ⊢
  cases ha : a.testBit i
  · exact .inr (h' i (by simpa [ha] using hi))
  · exact .inl (h i ha)

private theorem within_shl {a m s} (h : Within a m) : Within (a * 2^s % W) (Nat.land (Nat.shiftLeft m s) (W-1)) := by
  intro i hi
  rw [show W = 2^256 from rfl,Nat.testBit_mod_two_pow,Bool.and_eq_true,← Nat.shiftLeft_eq,Nat.testBit_shiftLeft] at hi
  rw [land_eq,Nat.testBit_and,Bool.and_eq_true]
  constructor
  · rw [show Nat.shiftLeft m s = m <<< s from rfl,Nat.testBit_shiftLeft]
    simp only [Bool.and_eq_true] at hi ⊢
    exact ⟨hi.2.1,h _ hi.2.2⟩
  · show (2^256-1).testBit i = true
    rw [Simplify.bit_mask]; exact hi.1

private theorem within_shr {a m s} (h : Within a m) : Within (a / 2^s) (Nat.shiftRight m s) := by
  intro i hi
  rw [show Nat.shiftRight m s = m >>> s from rfl,Nat.testBit_shiftRight]
  rw [← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight] at hi
  exact h _ hi

private theorem bit_eq (m x : Nat) : bit m x = m.testBit x := by
  unfold bit Nat.testBit
  rw [show Nat.land (Nat.shiftRight m x) 1 = (m >>> x) &&& 1 from rfl,Nat.and_comm (m >>> x) 1,Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (m >>> x) with h | h <;> rw [h] <;> rfl

private theorem bit_mark {m n x} (h : bit (mark m n) x = true) : bit m x = true ∨ x = n := by
  rw [bit_eq] at h ⊢
  unfold mark at h
  rw [lor_eq,show Nat.shiftLeft 1 n = 1 <<< n from rfl,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft] at h
  refine h.imp_right fun h => ?_
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨le,h⟩ := h
  exact Nat.le_antisymm (Nat.le_of_not_lt fun lt => by
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2^1) (Nat.pow_le_pow_right (by decide) (by omega)))] at h
    cases h) le

/-! ### What is known holds -/

private theorem any_beq {o : Option Nat} {v : Nat} (h : o.any (Nat.beq v) = true) : o = some v := by
  cases o with
  | none => cases h
  | some w => rw [beq_iff.mp h]

/-- `A` and `B` give the nodes of the two graphs their values. -/
structure Fits (m : Match) (st : Seen) (A B : Nat → Nat) : Prop where
  seen : ∀ x, bit st.seen x = true → x < st.top ∧ A x < W ∧ Within (A x) (m.claim x)
  done : ∀ x, bit st.done x = true → x < st.top ∧ m.at_ x < st.tip ∧ A x = B (m.at_ x)
  yes : ∀ x ∈ st.yes, x < st.top ∧ A x ≠ 0
  no : ∀ x ∈ st.no, x < st.top ∧ A x = 0
  caps : ∀ p ∈ st.caps, p.1 < st.top ∧ Within (A p.1) p.2
  same : ∀ p ∈ st.same, p.1 < st.top ∧ p.2 < st.top ∧ A p.1 = A p.2

theorem Fits.start {m A B} : Fits m {} A B := by
  constructor
  · intro x h; rw [bit_eq] at h; simp at h
  · intro x h; rw [bit_eq] at h; simp at h
  all_goals intro _ h; cases h

/-- Only values below the two bounds matter. -/
theorem Fits.move {m st A B A' B'} (h : Fits m st A B) (ha : ∀ x, x < st.top → A' x = A x)
    (hb : ∀ x, x < st.tip → B' x = B x) : Fits m st A' B' := by
  constructor
  · intro x hx; obtain ⟨lt,r⟩ := h.seen x hx; rw [ha x lt]; exact ⟨lt,r⟩
  · intro x hx; obtain ⟨lt,lt',r⟩ := h.done x hx; rw [ha x lt,hb _ lt']; exact ⟨lt,lt',r⟩
  · intro x hx; obtain ⟨lt,r⟩ := h.yes x hx; rw [ha x lt]; exact ⟨lt,r⟩
  · intro x hx; obtain ⟨lt,r⟩ := h.no x hx; rw [ha x lt]; exact ⟨lt,r⟩
  · intro x hx; obtain ⟨lt,r⟩ := h.caps x hx; rw [ha _ lt]; exact ⟨lt,r⟩
  · intro x hx; obtain ⟨lt,lt',r⟩ := h.same x hx; rw [ha _ lt,ha _ lt']; exact ⟨lt,lt',r⟩

/-- What the graphs say of the values. -/
structure Graphs (cd : Call) (m : Match) (A B : Nat → Nat) : Prop where
  num : ∀ {x v}, m.a.node x = some (.num v) → A x = v
  word : ∀ {x v}, m.a.node x = some (.word v) → A x = cd v
  size : ∀ {x}, m.a.node x = some .size → A x = cd.size % W
  value : ∀ {x}, m.a.node x = some .value → A x = cd.value % W
  select : ∀ {i c x y}, m.a.node i = some (.ite c x y) → allBelowB i [c,x,y] = true →
    A i = if A c = 0 then A y else A x
  read : ∀ {x y}, m.a.node x = some (.read y) → y < x → A x = cd (A y)
  keccak : ∀ {x xs}, m.a.node x = some (.keccak xs) → allBelowB x xs = true → A x = cd.hashWords (xs.map A)
  hash : ∀ {x xs cs}, m.a.node x = some (.hash xs cs) → allBelowB x xs = true → A x = cd.hashParts (xs.map A) cs
  op : ∀ {x o xs}, m.a.node x = some (.op o xs) → allBelowB x xs = true → A x = o.eval (xs.map A)
  num' : ∀ {x v}, m.b.node x = some (.num v) → B x = v
  word' : ∀ {x v}, m.b.node x = some (.word v) → B x = cd v
  size' : ∀ {x}, m.b.node x = some .size → B x = cd.size % W
  value' : ∀ {x}, m.b.node x = some .value → B x = cd.value % W
  select' : ∀ {i c x y}, m.b.node i = some (.ite c x y) → allBelowB i [c,x,y] = true →
    B i = if B c = 0 then B y else B x
  read' : ∀ {x y}, m.b.node x = some (.read y) → y < x → B x = cd (B y)
  keccak' : ∀ {x xs}, m.b.node x = some (.keccak xs) → allBelowB x xs = true → B x = cd.hashWords (xs.map B)
  hash' : ∀ {x xs cs}, m.b.node x = some (.hash xs cs) → allBelowB x xs = true → B x = cd.hashParts (xs.map B) cs
  op' : ∀ {x o xs}, m.b.node x = some (.op o xs) → allBelowB x xs = true → B x = o.eval (xs.map B)

theorem graphs {ga gb : Nodes} {m : Match} (ha : CtxOk ga m.a) (hb : CtxOk gb m.b) (cd : TxCall) (e e' : Kernel.Env) :
    Graphs cd.toCall m (value ga cd e) (value gb cd e') where
  num h := Kernel.den_num _ _ _ _ _ (ctx_node ha h)
  word h := Kernel.den_word _ _ _ _ _ (ctx_node ha h)
  size h := Kernel.den_size _ _ _ _ _ (ctx_node ha h)
  value h := Kernel.den_value _ _ _ _ _ (ctx_node ha h)
  select h l :=
    let lt := allBelowB_sound _ l
    Kernel.den_ite _ _ _ _ _ (ctx_node ha h) lt.1 lt.2.1 lt.2.2.1
  read h l := Kernel.den_read _ _ _ _ _ (ctx_node ha h) l
  keccak h l := Kernel.den_keccak _ _ _ _ _ (ctx_node ha h) (allBelowB_sound _ l)
  hash h l := Kernel.den_hash _ _ _ _ _ (ctx_node ha h) (allBelowB_sound _ l)
  op h l := Kernel.den_op _ _ _ _ _ (ctx_node ha h) (allBelowB_sound _ l)
  num' h := Kernel.den_num _ _ _ _ _ (ctx_node hb h)
  word' h := Kernel.den_word _ _ _ _ _ (ctx_node hb h)
  size' h := Kernel.den_size _ _ _ _ _ (ctx_node hb h)
  value' h := Kernel.den_value _ _ _ _ _ (ctx_node hb h)
  select' h l :=
    let lt := allBelowB_sound _ l
    Kernel.den_ite _ _ _ _ _ (ctx_node hb h) lt.1 lt.2.1 lt.2.2.1
  read' h l := Kernel.den_read _ _ _ _ _ (ctx_node hb h) l
  keccak' h l := Kernel.den_keccak _ _ _ _ _ (ctx_node hb h) (allBelowB_sound _ l)
  hash' h l := Kernel.den_hash _ _ _ _ _ (ctx_node hb h) (allBelowB_sound _ l)
  op' h l := Kernel.den_op _ _ _ _ _ (ctx_node hb h) (allBelowB_sound _ l)

section rules
variable {cd : Call} {m : Match} {st : Seen} {A B : Nat → Nat}

private theorem capped_ok (x) : ∀ {ps : List (Nat × Nat)} {r}, (∀ p ∈ ps, Within (A p.1) p.2) → Within (A x) r →
    Within (A x) (Match.capped x ps r)
  | [],_,_,h => h
  | p::ps,r,hp,h => by
    rw [Match.capped]
    refine capped_ok x (fun q hq => hp q (List.mem_cons_of_mem _ hq)) ?_
    cases eq : Nat.beq p.1 x
    · exact h
    · have := within_land h (beq_iff.mp eq ▸ hp p List.mem_cons_self)
      rwa [show Nat.land (A x) (A x) = A x from Nat.and_self _] at this

theorem Fits.reach (h : Fits m st A B) {x} (hx : bit st.seen x = true) : Within (A x) (m.reach st x) :=
  capped_ok x (fun p hp => (h.caps p hp).2) (h.seen x hx).2.2

private theorem number_ok {c : Ctx} {x v} (h : Match.number c x = some v) : c.node x = some (.num v) := by
  unfold Match.number at h
  split at h <;> cases h
  assumption

private theorem least_ok (hg : Graphs cd m A B) (x) : m.least x = A x ∨ m.least x = 0 := by
  unfold Match.least
  cases h : Match.number m.a x with
  | none => exact .inr rfl
  | some v => exact .inl (hg.num (number_ok h)).symm

private theorem least_le (hg : Graphs cd m A B) (x) : m.least x ≤ A x := by
  rcases least_ok hg x with h | h <;> omega

theorem Fits.range (hg : Graphs cd m A B) (h : Fits m st A B) {o : Tarn.Op} {xs : List Nat}
    (hs : ∀ x ∈ xs, bit st.seen x = true) (len : xs.length = o.arity) :
    Within (o.eval (xs.map A)) (m.range st o xs) := by
  have word {o : Tarn.Op} {xs : List Nat} (hs : ∀ x ∈ xs, bit st.seen x = true) (len : xs.length = o.arity) :
      Within (o.eval (xs.map A)) (W-1) := by
    refine within_word.mpr (Tarn.Op.eval_lt _ (by simpa using len) fun y hy => ?_)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact (h.seen i (hs i hi)).2.1
  have flag {p : Prop} [Decidable p] : Within (if p then 1 else 0) 1 := by
    split
    · exact Within.self 1
    · intro i hi; simp at hi
  unfold Match.range
  split
  · exact within_land (h.reach (hs _ (by simp))) (h.reach (hs _ (by simp)))
  · exact within_lor (h.reach (hs _ (by simp))) (h.reach (hs _ (by simp)))
  · exact within_xor (h.reach (hs _ (by simp))) (h.reach (hs _ (by simp)))
  · exact flag
  · exact flag
  · exact flag
  · rename_i x y
    dsimp only
    cases lt : Nat.blt (m.reach st x + m.reach st y) W
    · exact word hs len
    · exact within_ones (Nat.le_trans (Nat.mod_le _ _)
        (Nat.add_le_add (h.reach (hs _ (by simp))).le (h.reach (hs _ (by simp))).le))
  · rename_i x y
    dsimp only
    cases lt : Nat.blt (m.reach st x * m.reach st y) W
    · exact word hs len
    · exact within_ones (Nat.le_trans (Nat.mod_le _ _)
        (Nat.mul_le_mul (h.reach (hs _ (by simp))).le (h.reach (hs _ (by simp))).le))
  · rename_i x y
    refine within_ones (Nat.le_trans ?_ (h.reach (hs x (by simp))).le)
    show (if A y = 0 then 0 else A x / A y) ≤ A x
    split
    · exact Nat.zero_le _
    · exact Nat.div_le_self _ _
  · rename_i x y
    refine within_ones (Nat.le_trans ?_ (h.reach (hs x (by simp))).le)
    show (if A y = 0 then 0 else A x % A y) ≤ A x
    split
    · exact Nat.zero_le _
    · exact Nat.mod_le _ _
  · rename_i k x
    split
    · rename_i s ks
      show Within (if A k < 256 then (A x * 2^A k) % W else 0) _
      rw [hg.num (number_ok ks)]
      split
      · exact within_shl (h.reach (hs x (by simp)))
      · intro i hi; simp at hi
    · exact word hs len
  · rename_i k x
    split
    · rename_i s ks
      show Within (if A k < 256 then A x / 2^A k else 0) _
      rw [hg.num (number_ok ks)]
      split
      · exact within_shr (h.reach (hs x (by simp)))
      · intro i hi; simp at hi
    · exact word hs len
  · exact word hs len

private theorem all_seen {s : Nat} {xs : List Nat} (h : xs.all (bit s) = true) : ∀ x ∈ xs, bit s x = true :=
  List.all_eq_true.mp h

theorem Fits.own (hg : Graphs cd m A B) (h : Fits m st A B) {x v} (e : m.own st x = some v) :
    A x < W ∧ Within (A x) v := by
  have pos : 0 < W := by decide
  have whole {a v} (lt : a < W) (e : some (W-1) = some v) : a < W ∧ Within a v := by
    cases e; exact ⟨lt,within_word.mpr lt⟩
  unfold Match.own at e
  split at e
  · rename_i w n
    cases lt : Nat.blt w W <;> rw [lt] at e <;> cases e
    rw [hg.num n]; exact ⟨Nat.blt_eq.mp lt,Within.self _⟩
  · rename_i o xs n
    cases ok : allBelowB x xs && xs.all (bit st.seen) && Nat.beq xs.length o.arity <;> rw [ok] at e <;> cases e
    simp only [Bool.and_eq_true] at ok
    have len := beq_iff.mp ok.2
    rw [hg.op n ok.1.1]
    refine ⟨Tarn.Op.eval_lt _ (by simpa using len) fun y hy => ?_,h.range hg (all_seen ok.1.2) len⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact (h.seen i (all_seen ok.1.2 i hi)).2.1
  · rename_i c a b n
    cases ok : allBelowB x [c,a,b] && bit st.seen a && bit st.seen b <;> rw [ok] at e
    · cases e
    · simp only [Bool.and_eq_true] at ok
      rw [hg.select n ok.1.1]
      split
      · exact whole (h.seen b ok.2).2.1 e
      · exact whole (h.seen a ok.1.2).2.1 e
  · rename_i y n
    cases lt : Nat.blt y x <;> rw [lt] at e
    · cases e
    · rw [hg.read n (Nat.blt_eq.mp lt)]; exact whole (cd.word_lt _) e
  · rename_i xs n
    cases lt : allBelowB x xs <;> rw [lt] at e
    · cases e
    · rw [hg.keccak n lt]; exact whole (Nat.mod_lt _ pos) e
  · rename_i xs _ n
    cases lt : allBelowB x xs <;> rw [lt] at e
    · cases e
    · rw [hg.hash n lt]; exact whole (Nat.mod_lt _ pos) e
  · rename_i n; rw [hg.word n]; exact whole (cd.word_lt _) e
  · rename_i n; rw [hg.size n]; exact whole (Nat.mod_lt _ pos) e
  · rename_i n; rw [hg.value n]; exact whole (Nat.mod_lt _ pos) e
  · cases e

theorem Fits.like (h : Fits m st A B) {x t} (e : m.like st x t = true) : A x = B t := by
  rcases Bool.or_eq_true_iff.mp e with e | e
  · obtain ⟨d,eq⟩ := Bool.and_eq_true_iff.mp e
    rw [← beq_iff.mp eq]; exact (h.done x d).2.2
  · obtain ⟨p,mem,e⟩ := List.any_eq_true.mp e
    simp only [Bool.or_eq_true,Bool.and_eq_true] at e
    have same := (h.same p mem).2.2
    rcases e with ⟨⟨a,d⟩,eq⟩ | ⟨⟨a,d⟩,eq⟩
    · rw [← beq_iff.mp eq,← beq_iff.mp a,same]; exact (h.done _ d).2.2
    · rw [← beq_iff.mp eq,← beq_iff.mp a,← same]; exact (h.done _ d).2.2

private theorem Fits.likes (h : Fits m st A B) : ∀ {xs ys : List Nat}, Kernel.all2 (m.like st) xs ys = true →
    xs.map A = ys.map B
  | [],[],_ => rfl
  | x::xs,y::ys,e => by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    rw [List.map_cons,List.map_cons,h.like a,h.likes b]
  | [],_::_,e | _::_,[],e => by cases e

private theorem Fits.among (h : Fits m st A B) {x xs} (e : m.among st x xs = true) : ∃ y ∈ xs, A x = A y := by
  obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨y,mem,e⟩ := List.any_eq_true.mp e
  obtain ⟨d',eq⟩ := Bool.and_eq_true_iff.mp e
  exact ⟨y,mem,by rw [(h.done x d).2.2,(h.done y d').2.2,beq_iff.mp eq]⟩

private theorem Fits.twins (h : Fits m st A B) {x y} (e : m.twins st x y = true) : A x = A y := by
  rcases Bool.or_eq_true_iff.mp e with e | e
  · rw [beq_iff.mp e]
  · obtain ⟨z,mem,eq⟩ := h.among e
    cases List.mem_singleton.mp mem
    exact eq

theorem Fits.nonzero (hg : Graphs cd m A B) (h : Fits m st A B) {x} (e : m.nonzero st x = true) : A x ≠ 0 := by
  simp only [Match.nonzero,Bool.or_eq_true] at e
  rcases e with (e | e) | e
  · have := least_le hg x
    intro z
    rw [z] at this
    rw [Nat.le_zero.mp this] at e
    cases e
  · obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp e
    rw [(h.done x d).2.2]
    cases n : Match.number m.b (m.at_ x) with
    | none => rw [n] at e; cases e
    | some v =>
      rw [hg.num' (number_ok n)]
      rintro rfl
      rw [n] at e; cases e
  · obtain ⟨y,mem,eq⟩ := h.among e
    rw [eq]; exact (h.yes y mem).2

theorem Fits.zero (hg : Graphs cd m A B) (h : Fits m st A B) {x} (e : m.zero st x = true) : A x = 0 := by
  simp only [Match.zero,Bool.or_eq_true] at e
  rcases e with (e | e) | e
  · obtain ⟨s,e⟩ := Bool.and_eq_true_iff.mp e
    exact (beq_iff.mp e ▸ h.reach s : Within (A x) 0).zero
  · obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp e
    rw [(h.done x d).2.2]
    cases n : Match.number m.b (m.at_ x) with
    | none => rw [n] at e; cases e
    | some v => rw [n] at e; rw [hg.num' (number_ok n)]; exact beq_iff.mp e
  · obtain ⟨y,mem,eq⟩ := h.among e
    rw [eq]; exact (h.no y mem).2

private theorem cond_some {b : Bool} {a : Option Nat} {v w} (h : cond b (some v) a = some w) : (b = true ∧ v = w) ∨ a = some w := by
  cases b
  · exact .inr h
  · cases h; exact .inl ⟨rfl,rfl⟩

theorem Fits.told (hg : Graphs cd m A B) (h : Fits m st A B) {o xs v} (hs : ∀ x ∈ xs, bit st.seen x = true)
    (e : m.told st o xs = some v) : o.eval (xs.map A) = v := by
  unfold Match.told at e
  split at e
  · rename_i x y
    have hx := (h.reach (hs x (by simp))).le
    have hy := (h.reach (hs y (by simp))).le
    have lx := least_le hg x
    have ly := least_le hg y
    show (if A x < A y then 1 else 0) = v
    rcases cond_some e with ⟨lt,rfl⟩ | e
    · have := Nat.blt_eq.mp lt; rw [ite_eq_left (by omega)]
    rcases cond_some e with ⟨le,rfl⟩ | e
    · have := Nat.ble_eq.mp le; rw [ite_eq_right (by omega)]
    split at e
    · rename_i u w n
      rcases cond_some e with ⟨ok,rfl⟩ | e
      · simp only [Bool.and_eq_true,Bool.or_eq_true] at ok
        obtain ⟨⟨⟨⟨⟨lu,lw⟩,su⟩,sw⟩,eq⟩,lt⟩ := ok
        have hu := (h.reach su).le
        have hw := (h.reach sw).le
        have lt := Nat.blt_eq.mp lt
        have sum : A x = (A u + A w) % W := hg.op n (by
          simp only [allBelowB,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq]
          exact ⟨Nat.blt_eq.mp lu,Nat.blt_eq.mp lw⟩)
        rw [Nat.mod_eq_of_lt (by omega)] at sum
        rw [ite_eq_right]
        rcases eq with eq | eq <;> have := h.twins eq <;> omega
      · cases e
    · cases e
  · rename_i x
    show (if A x = 0 then 1 else 0) = v
    rcases cond_some e with ⟨z,rfl⟩ | e
    · rw [ite_eq_left (h.zero hg z)]
    rcases cond_some e with ⟨z,rfl⟩ | e
    · rw [ite_eq_right (h.nonzero hg z)]
    · cases e
  · cases e

private theorem least_within (hg : Graphs cd m A B) {x a} (h : inside a (m.least x) = true) : Within a (A x) := by
  rcases least_ok hg x with e | e
  · rw [← e]; exact inside_ok h
  · rw [e] at h; intro i hi; have := inside_ok h i hi; simp at this

theorem Fits.leaves (hg : Graphs cd m A B) (h : Fits m st A B) {o xs t} (hs : ∀ x ∈ xs, bit st.seen x = true)
    (e : m.leaves st t o xs = true) : o.eval (xs.map A) = B t := by
  have none {x} (s : bit st.seen x = true) (z : Nat.beq (m.reach st x) 0 = true) : A x = 0 :=
    (beq_iff.mp z ▸ h.reach s : Within (A x) 0).zero
  unfold Match.leaves at e
  split at e
  · rename_i x y
    have sx := hs x (by simp)
    have sy := hs y (by simp)
    simp only [Bool.or_eq_true,Bool.and_eq_true] at e
    rcases e with ⟨i,l⟩ | ⟨i,l⟩
    · rw [← h.like l]; exact ((h.reach sx).trans (least_within hg i)).eq
    · rw [← h.like l]
      exact (Nat.and_comm _ _).trans ((h.reach sy).trans (least_within hg i)).eq
  · rename_i x y
    simp only [Bool.or_eq_true,Bool.and_eq_true] at e
    rcases e with ⟨i,l⟩ | ⟨i,l⟩
    · rw [← h.like l]; show Nat.lor (A x) (A y) = _; rw [none (hs y (by simp)) i]; exact Nat.or_zero _
    · rw [← h.like l]; show Nat.lor (A x) (A y) = _; rw [none (hs x (by simp)) i]; exact Nat.zero_or _
  · rename_i x y
    simp only [Bool.or_eq_true,Bool.and_eq_true] at e
    rcases e with ⟨i,l⟩ | ⟨i,l⟩
    · rw [← h.like l]; show Nat.xor (A x) (A y) = _; rw [none (hs y (by simp)) i]; exact Nat.xor_zero _
    · rw [← h.like l]; show Nat.xor (A x) (A y) = _; rw [none (hs x (by simp)) i]; exact Nat.zero_xor _
  · rename_i x y
    have lx := (h.seen x (hs x (by simp))).2.1
    have ly := (h.seen y (hs y (by simp))).2.1
    simp only [Bool.or_eq_true,Bool.and_eq_true] at e
    rcases e with ⟨i,l⟩ | ⟨i,l⟩
    · rw [← h.like l]; show (A x + A y) % W = _; rw [none (hs y (by simp)) i,Nat.add_zero,Nat.mod_eq_of_lt lx]
    · rw [← h.like l]; show (A x + A y) % W = _; rw [none (hs x (by simp)) i,Nat.zero_add,Nat.mod_eq_of_lt ly]
  · rename_i k x
    obtain ⟨i,l⟩ := Bool.and_eq_true_iff.mp e
    rw [← h.like l]
    show (if A k < 256 then (A x * 2^A k) % W else 0) = _
    rw [none (hs k (by simp)) i,ite_eq_left (by decide),Nat.pow_zero,Nat.mul_one,
      Nat.mod_eq_of_lt (h.seen x (hs x (by simp))).2.1]
  · rename_i k x
    obtain ⟨i,l⟩ := Bool.and_eq_true_iff.mp e
    rw [← h.like l]
    show (if A k < 256 then A x / 2^A k else 0) = _
    rw [none (hs k (by simp)) i,ite_eq_left (by decide),Nat.pow_zero,Nat.div_one]
  · rename_i x y
    have rx := (h.reach (hs x (by simp))).le
    have ry := (h.reach (hs y (by simp))).le
    simp only [Bool.or_eq_true,Bool.and_eq_true] at e
    rcases e with ⟨⟨o,i⟩,l⟩ | ⟨⟨o,i⟩,l⟩
    · have one : A x = 1 := by rcases least_ok hg x with e | e <;> rw [beq_iff.mp o] at e <;> omega
      have := Nat.ble_eq.mp i
      rw [← h.like l]
      show (if A x = A y then 1 else 0) = _
      split <;> omega
    · have one : A y = 1 := by rcases least_ok hg y with e | e <;> rw [beq_iff.mp o] at e <;> omega
      have := Nat.ble_eq.mp i
      rw [← h.like l]
      show (if A x = A y then 1 else 0) = _
      split <;> omega
  · cases e

end rules

section steps
variable {cd : Call} {m : Match} {st : Seen} {A B : Nat → Nat}

private theorem land_swap {a k v : Nat} : Nat.land (Nat.land a v) k = Nat.land a (Nat.land k v) := by
  simp only [land_eq]; rw [Nat.and_assoc,Nat.and_comm v k]

/-- Two masks that agree on the bits a word can have. -/
private theorem land_same {a r k l : Nat} (h : Within a r) (e : Nat.land r k = Nat.land r l) : Nat.land a k = Nat.land a l := by
  rw [← h.eq]; simp only [land_eq] at e ⊢; rw [Nat.and_assoc,Nat.and_assoc,e]

private theorem lor_cut {a b k : Nat} : Nat.land (Nat.lor a b) k = Nat.lor (Nat.land a k) (Nat.land b k) :=
  Nat.and_or_distrib_right ..

private theorem named_mem {x y} : ∀ {ps : List (Nat × Nat)}, Match.named x ps = some y → (x,y) ∈ ps
  | [],h => by cases h
  | p::ps,h => by
    rw [Match.named] at h
    cases eq : Nat.beq p.1 x <;> rw [eq] at h
    · exact List.mem_cons_of_mem _ (named_mem h)
    · cases h; cases beq_iff.mp eq; exact List.mem_cons_self

private theorem below2 {x p q : Nat} (h : Nat.blt p x = true) (h' : Nat.blt q x = true) : allBelowB x [p,q] = true := by
  simp only [allBelowB,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨Nat.blt_eq.mp h,Nat.blt_eq.mp h'⟩

theorem Fits.cut (hg : Graphs cd m A B) (h : Fits m st A B) : ∀ n x k t, m.cut st n x k t = true →
    Nat.land (A x) k = B t := by
  intro n
  induction n with
  | zero => intro _ _ _ e; cases e
  | succ n ih =>
    intro x k t e
    have gone {x} (s : bit st.seen x = true) (z : Nat.beq (Nat.land (m.reach st x) k) 0 = true) : Nat.land (A x) k = 0 := by
      have := within_land (h.reach s) (Within.self k)
      rw [beq_iff.mp z] at this
      exact this.zero
    rw [Match.cut] at e
    simp only [Bool.and_eq_true,Bool.or_eq_true] at e
    obtain ⟨s,((⟨i,l⟩ | ⟨z,e⟩) | e) | e⟩ := e
    · rw [← h.like l]; exact ((h.reach s).trans (inside_ok i)).eq
    · split at e
      · rename_i v node
        rw [hg.num' node,beq_iff.mp e]; exact gone s z
      · cases e
    · split at e
      · rename_i p q node
        simp only [Bool.and_eq_true] at e
        obtain ⟨⟨lp,lq⟩,e⟩ := e
        rw [hg.op node (below2 lp lq)]
        show Nat.land (Nat.land (A p) (A q)) k = _
        split at e
        · rename_i v nv
          rw [hg.num (number_ok nv),land_swap]; exact ih _ _ _ e
        · split at e
          · rename_i v nv
            rw [hg.num (number_ok nv),show Nat.land v (A q) = Nat.land (A q) v from Nat.and_comm _ _,land_swap]
            exact ih _ _ _ e
          · cases e
      · rename_i p q node
        simp only [Bool.and_eq_true,Bool.or_eq_true] at e
        obtain ⟨⟨⟨⟨lp,lq⟩,sp⟩,sq⟩,e⟩ := e
        rw [hg.op node (below2 lp lq)]
        show Nat.land (Nat.lor (A p) (A q)) k = _
        rw [lor_cut]
        rcases e with (⟨z,e⟩ | ⟨z,e⟩) | e
        · rw [gone sp z,ih _ _ _ e]; exact Nat.zero_or _
        · rw [gone sq z,ih _ _ _ e]; exact Nat.or_zero _
        · split at e
          · rename_i u v node
            simp only [Bool.and_eq_true] at e
            obtain ⟨⟨⟨lu,lv⟩,e⟩,e'⟩ := e
            rw [hg.op' node (below2 lu lv),ih _ _ _ e,ih _ _ _ e']; rfl
          · cases e
      · split at e
        · rename_i y eq
          rw [show A x = A y from (h.same _ (named_mem eq)).2.2]; exact ih _ _ _ e
        · cases e
      · cases e
    · split at e
      · rename_i u v node
        simp only [Bool.and_eq_true] at e
        obtain ⟨⟨⟨lu,lv⟩,l⟩,e⟩ := e
        split at e
        · rename_i c nv
          rw [hg.op' node (below2 lu lv)]
          show _ = Nat.land (B u) (B v)
          rw [← h.like l,hg.num' (number_ok nv)]
          exact (land_same (h.reach s) (beq_iff.mp e)).symm
        · cases e
      · cases e

theorem Fits.pair (hg : Graphs cd m A B) (h : Fits m st A B) {i t} (e : m.pair st i t = true) : A i = B t := by
  unfold Match.pair at e
  split at e
  · rename_i n n'; rw [hg.num n,hg.num' n',beq_iff.mp e]
  · rename_i n n'; rw [hg.word n,hg.word' n',beq_iff.mp e]
  · rename_i n n'; rw [hg.size n,hg.size' n']
  · rename_i n n'; rw [hg.value n,hg.value' n']
  · rename_i n n'
    simp only [Bool.and_eq_true] at e
    obtain ⟨⟨⟨⟨l,r⟩,c⟩,a⟩,b⟩ := e
    rw [hg.select n l,hg.select' n' r,h.like c,h.like a,h.like b]
  · rename_i n n'
    simp only [Bool.and_eq_true] at e
    rw [hg.read n (Nat.blt_eq.mp e.1.1),hg.read' n' (Nat.blt_eq.mp e.1.2),h.like e.2]
  · rename_i n n'
    simp only [Bool.and_eq_true] at e
    rw [hg.read n (Nat.blt_eq.mp e.1.1),hg.word' n',(h.done _ e.1.2).2.2,hg.num' (number_ok (any_beq e.2))]
  · rename_i n n'
    simp only [Bool.and_eq_true] at e
    rw [hg.keccak n e.1.1,hg.keccak' n' e.1.2,h.likes e.2]
  · rename_i n n'
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨⟨⟨rfl,lx⟩,ly⟩,e⟩ := e
    rw [hg.hash n lx,hg.hash' n' ly,h.likes e]
  · rename_i o xs y n n'
    simp only [Bool.and_eq_true,Bool.or_eq_true] at e
    obtain ⟨lx,(e | ⟨s,e⟩) | ⟨s,e⟩⟩ := e
    · rw [hg.op n lx]
      split at e
      · rename_i o' ys
        simp only [Bool.and_eq_true,decide_eq_true_eq] at e
        obtain ⟨⟨rfl,ly⟩,e⟩ := e
        rw [hg.op' n' ly]
        rcases Bool.or_eq_true_iff.mp e with same | flipped
        · rw [h.likes same]
        simp only [Bool.and_eq_true,decide_eq_true_eq] at flipped
        rw [← h.likes flipped.2,Kernel.map_swap2,
          o.eval_comm flipped.1.1 (by rw [List.length_map,flipped.1.2])]
      · rename_i v
        obtain ⟨s,e⟩ := Bool.and_eq_true_iff.mp e
        rw [hg.num' n']; exact h.told hg (all_seen s) (any_beq e)
      · cases e
    · rw [hg.op n lx]; exact h.leaves hg (all_seen s) e
    · rw [← h.cut hg _ _ _ _ e]
      exact (within_word.mpr (h.seen i s).2.1).eq.symm
  · cases e

/-! ### Steps keep it -/

private theorem Fits.raise (h : Fits m st A B) {a b} (ha : st.top ≤ a) (hb : st.tip ≤ b) :
    Fits m {st with top := a, tip := b} A B := by
  constructor
  · intro x hx; have := h.seen x hx; exact ⟨Nat.lt_of_lt_of_le this.1 ha,this.2⟩
  · intro x hx; have := h.done x hx; exact ⟨Nat.lt_of_lt_of_le this.1 ha,Nat.lt_of_lt_of_le this.2.1 hb,this.2.2⟩
  · intro x hx; have := h.yes x hx; exact ⟨Nat.lt_of_lt_of_le this.1 ha,this.2⟩
  · intro x hx; have := h.no x hx; exact ⟨Nat.lt_of_lt_of_le this.1 ha,this.2⟩
  · intro x hx; have := h.caps x hx; exact ⟨Nat.lt_of_lt_of_le this.1 ha,this.2⟩
  · intro x hx; have := h.same x hx; exact ⟨Nat.lt_of_lt_of_le this.1 ha,Nat.lt_of_lt_of_le this.2.1 ha,this.2.2⟩

private theorem Fits.see (h : Fits m st A B) {i} (lt : i < st.top) (w : A i < W) (c : Within (A i) (m.claim i)) :
    Fits m {st with seen := mark st.seen i} A B :=
  {h with seen := fun x hx => (bit_mark hx).elim (h.seen x) (by rintro rfl; exact ⟨lt,w,c⟩)}

private theorem Fits.settle (h : Fits m st A B) {i} (lt : i < st.top) (lt' : m.at_ i < st.tip) (e : A i = B (m.at_ i)) :
    Fits m {st with done := mark st.done i} A B :=
  {h with done := fun x hx => (bit_mark hx).elim (h.done x) (by rintro rfl; exact ⟨lt,lt',e⟩)}

private theorem Fits.look (hg : Graphs cd m A B) (h : Fits m st A B) (i) : Fits m (m.see i st) A B := by
  unfold Match.see
  split
  · rename_i v e
    cases ok : inside v (m.claim i)
    · exact h
    · obtain ⟨w,c⟩ := h.own hg e
      exact (h.raise (Nat.le_max_left _ (i+1)) (Nat.le_refl _)).see (Nat.le_max_right _ _) w (c.trans (inside_ok ok))
  · exact h

theorem Fits.visit (hg : Graphs cd m A B) (h : Fits m st A B) (i) : Fits m (m.visit i st) A B := by
  have first := h.look hg i
  unfold Match.visit
  dsimp only
  generalize m.see i st = st' at first
  split
  · rename_i t e
    cases ok : m.pair st' i t
    · exact first
    · have eq : m.at_ i = t := by unfold Match.at_; rw [e]; rfl
      exact (first.raise (Nat.le_max_left _ (i+1)) (Nat.le_max_left _ (t+1))).settle (Nat.le_max_right _ _)
        (by rw [eq]; exact Nat.le_max_right _ _) (by rw [eq]; exact first.pair hg ok)
  · exact first

theorem Fits.visits (hg : Graphs cd m A B) : ∀ n i {st : Seen}, Fits m st A B → Fits m (m.visits n i st) A B
  | 0,_,_,h => h
  | n+1,i,_,h => Fits.visits hg n (i+1) (h.visit hg i)

private theorem Fits.addYes (h : Fits m st A B) {x} (lt : x < st.top) (e : A x ≠ 0) :
    Fits m {st with yes := x::st.yes} A B :=
  {h with yes := fun y hy => (List.mem_cons.mp hy).elim (by rintro rfl; exact ⟨lt,e⟩) (h.yes y)}

private theorem Fits.addNo (h : Fits m st A B) {x} (lt : x < st.top) (e : A x = 0) :
    Fits m {st with no := x::st.no} A B :=
  {h with no := fun y hy => (List.mem_cons.mp hy).elim (by rintro rfl; exact ⟨lt,e⟩) (h.no y)}

private theorem Fits.addCap (h : Fits m st A B) {x c} (lt : x < st.top) (e : Within (A x) c) :
    Fits m {st with caps := (x,c)::st.caps} A B :=
  {h with caps := fun y hy => (List.mem_cons.mp hy).elim (by rintro rfl; exact ⟨lt,e⟩) (h.caps y)}

private theorem Fits.addSame (h : Fits m st A B) {x y} (lt : x < st.top) (lt' : y < st.top) (e : A x = A y) :
    Fits m {st with same := (x,y)::st.same} A B :=
  {h with same := fun z hz => (List.mem_cons.mp hz).elim (by rintro rfl; exact ⟨lt,lt',e⟩) (h.same z)}

theorem Fits.know (hg : Graphs cd m A B) : ∀ n (y : Bool) x {st : Seen}, Fits m st A B →
    (if y then A x ≠ 0 else A x = 0) → Fits m (m.know n y x st) A B := by
  intro n
  induction n with
  | zero => intro _ _ _ h _; exact h
  | succ n ih =>
    intro y x st h e
    cases y
    · rw [Match.know]
      cases s : bit st.seen x
      · exact h
      have h := h.addNo (h.seen x s).1 e
      dsimp only [Bool.cond_true]
      split
      · rename_i o xs node
        cases l : allBelowB x xs
        · exact h
        have val := hg.op node l
        rw [show A x = 0 from e] at val
        dsimp only [Bool.cond_true]
        split
        · rename_i y
          refine ih true y h fun z => ?_
          rw [show Tarn.Op.iszero.eval ([y].map A) = if A y = 0 then 1 else 0 from rfl,ite_eq_left z] at val
          cases val
        · rename_i p q
          have val : A p ||| A q = 0 := val.symm
          have both := Nat.or_eq_zero_iff.mp val
          exact ih false q (ih false p h both.1) both.2
        · rename_i k y
          split
          · rename_i d hd
            cases ok : Nat.blt d 256 && bit st.seen y
            · exact h
            obtain ⟨lt,sy⟩ := Bool.and_eq_true_iff.mp ok
            have z : (if A k < 256 then A y / 2^A k else 0) = 0 := val.symm
            rw [hg.num (number_ok hd),ite_eq_left (Nat.blt_eq.mp lt)] at z
            exact h.addCap (h.seen y sy).1 (within_pow ((Nat.div_eq_zero_iff.mp z).resolve_left
              (Nat.ne_of_gt (Nat.pow_pos (by decide)))))
          · exact h
        · rename_i p q
          cases s : bit st.seen p && bit st.seen q
          · exact h
          obtain ⟨sp,sq⟩ := Bool.and_eq_true_iff.mp s
          refine h.addCap (h.seen q sq).1 (within_ones (Nat.le_trans ?_ (h.reach sp).le))
          rw [show Tarn.Op.lt.eval ([p,q].map A) = if A p < A q then 1 else 0 from rfl] at val
          split at val
          · cases val
          · omega
        · exact h
      · exact h
    · rw [Match.know]
      cases s : bit st.seen x
      · exact h
      have h := h.addYes (h.seen x s).1 e
      dsimp only [Bool.cond_true]
      split
      · rename_i o xs node
        cases l : allBelowB x xs
        · exact h
        have val : o.eval (xs.map A) ≠ 0 := hg.op node l ▸ e
        dsimp only [Bool.cond_true]
        split
        · rename_i y
          refine ih false y h ?_
          rw [show Tarn.Op.iszero.eval ([y].map A) = if A y = 0 then 1 else 0 from rfl] at val
          split at val
          · assumption
          · contradiction
        · rename_i p q
          have val : A p &&& A q ≠ 0 := val
          exact ih true q (ih true p h fun z => val (by rw [z]; exact Nat.zero_and _)) fun z => val (by rw [z]; exact Nat.and_zero _)
        · rename_i p q
          have val : (A p * A q) % W ≠ 0 := val
          exact ih true q (ih true p h fun z => val (by simp [z])) fun z => val (by simp [z])
        · rename_i p q
          cases s : bit st.seen p && bit st.seen q
          · exact h
          obtain ⟨sp,sq⟩ := Bool.and_eq_true_iff.mp s
          have := (h.reach sq).le
          refine h.addCap (h.seen p sp).1 (within_ones ?_)
          rw [show Tarn.Op.lt.eval ([p,q].map A) = if A p < A q then 1 else 0 from rfl] at val
          split at val
          · omega
          · contradiction
        · rename_i p q
          cases s : bit st.seen p && bit st.seen q
          · exact h
          obtain ⟨sp,sq⟩ := Bool.and_eq_true_iff.mp s
          rw [show Tarn.Op.eq.eval ([p,q].map A) = if A p = A q then 1 else 0 from rfl] at val
          split at val
          · rename_i eq
            have hp := h.reach sp
            have hq := h.reach sq
            have lp := (h.seen p sp).1
            have lq := (h.seen q sq).1
            exact ((h.addCap lq (eq ▸ hp)).addCap lp (eq ▸ hq)).addSame lp lq eq
          · contradiction
        · exact h
      · exact h

private theorem one_top {v j s} (o : m.one st v j = some s) : s.tip = st.tip ∧ s.top = j+1 := by
  unfold Match.one at o
  cases c : Nat.ble st.top j && decide (m.a.node j = some (.wvar j)) && inside v (m.claim j) && inside v (W-1) <;>
    rw [c] at o <;> cases o
  exact ⟨rfl,rfl⟩

private theorem one_le {v j s} (o : m.one st v j = some s) : st.top ≤ j := by
  unfold Match.one at o
  cases c : Nat.ble st.top j && decide (m.a.node j = some (.wvar j)) && inside v (m.claim j) && inside v (W-1) <;>
    rw [c] at o <;> cases o
  simp only [Bool.and_eq_true] at c
  exact Nat.ble_eq.mp c.1.1.1

/-- A word is bound in the first entry alone. -/
theorem one_ok {ga : Nodes} {tc : TxCall} {e : Kernel.Env} (ha : CtxOk ga m.a) (hn : named 0 ga = true)
    (h : Fits m st (value ga tc e) B) {v j a st'} (o : m.one st v j = some st') (w : Within a v) :
    Fits m st' (value ga tc (bindWord e j a)) B ∧ value ga tc (bindWord e j a) j = a ∧ a < W := by
  unfold Match.one at o
  cases ok : Nat.ble st.top j && decide (m.a.node j = some (.wvar j)) && inside v (m.claim j) && inside v (W-1) <;>
    rw [ok] at o <;> cases o
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨le,node⟩,c⟩,small⟩ := ok
  have le := Nat.ble_eq.mp le
  have here : value ga tc (bindWord e j a) j = a := by
    rw [show value ga tc (bindWord e j a) j = _ from Kernel.den_wvar _ _ _ _ _ (ctx_node ha node)]
    simp [bindWord_eq,put]
  have lt := within_word.mp (w.trans (inside_ok small))
  refine ⟨?_,here,lt⟩
  have moved := (h.move (A' := value ga tc (bindWord e j a)) (B' := B)
    (fun x hx => value_bind hn (by omega) _ _) fun _ _ => rfl).raise (a := j+1) (by omega) (Nat.le_refl _)
  exact moved.see (Nat.lt_succ_self j) (by rw [here]; exact lt) (by rw [here]; exact w.trans (inside_ok c))

/-- And in both. -/
theorem both_ok {ga gb : Nodes} {tc : TxCall} {e e' : Kernel.Env} (ha : CtxOk ga m.a) (hb : CtxOk gb m.b)
    (hn : named 0 ga = true) (hn' : named 0 gb = true)
    (h : Fits m st (value ga tc e) (value gb tc e')) {v j a st'} (o : m.both st v j = some st') (w : Within a v) :
    Fits m st' (value ga tc (bindWord e j a)) (value gb tc (bindWord e' (m.at_ j) a)) := by
  unfold Match.both at o
  split at o
  · rename_i t eq
    have at_ : m.at_ j = t := by unfold Match.at_; rw [eq]; rfl
    cases ok : Nat.ble st.tip t && decide (m.b.node t = some (.wvar t)) <;> rw [ok] at o
    · cases o
    obtain ⟨s,ho,rfl⟩ := Option.map_eq_some_iff.mp o
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨le,node⟩ := ok
    have le := Nat.ble_eq.mp le
    obtain ⟨f,here,_⟩ := one_ok ha hn h ho w
    have tip := one_top ho
    have moved := (f.move (A' := value ga tc (bindWord e j a)) (B' := value gb tc (bindWord e' t a)) (fun _ _ => rfl)
      fun x hx => value_bind hn' (by rw [tip.1] at hx; omega) _ _).raise (b := t+1) (Nat.le_refl _) (by omega)
    rw [at_]
    refine moved.settle (by show j < s.top; omega) (by rw [at_]; exact Nat.lt_succ_self t) ?_
    rw [here,at_,show value gb tc (bindWord e' t a) t = _ from Kernel.den_wvar _ _ _ _ _ (ctx_node hb node)]
    simp [bindWord_eq,put]
  · cases o

/-- And in both, with a value for each. -/
theorem both_apart {ga gb : Nodes} {tc : TxCall} {e e' : Kernel.Env} (ha : CtxOk ga m.a)
    (hn : named 0 ga = true) (hn' : named 0 gb = true)
    (h : Fits m st (value ga tc e) (value gb tc e')) {v j a st'} (o : m.apart st v j = some st') (w : Within a v) (b : Nat) :
    Fits m st' (value ga tc (bindWord e j a)) (value gb tc (bindWord e' (m.at_ j) b)) := by
  unfold Match.apart at o
  split at o
  · rename_i t eq
    have at_ : m.at_ j = t := by unfold Match.at_; rw [eq]; rfl
    cases ok : Nat.ble st.tip t && decide (m.b.node t = some (.wvar t)) <;> rw [ok] at o
    · cases o
    obtain ⟨s,ho,rfl⟩ := Option.map_eq_some_iff.mp o
    have le := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp ok).1
    obtain ⟨f,_,_⟩ := one_ok ha hn h ho w
    have tip := one_top ho
    rw [at_]
    exact (f.move (A' := value ga tc (bindWord e j a)) (B' := value gb tc (bindWord e' t b)) (fun _ _ => rfl)
      fun x hx => value_bind hn' (by rw [tip.1] at hx; omega) _ _).raise (b := t+1) (Nat.le_refl _) (by omega)
  · cases o

end steps

/-! ### No run changes -/

section maps
variable {f A B : Nat → Nat}

theorem map_same : ∀ {xs : List Nat}, (∀ x ∈ xs, A x = B (f x)) → (xs.map f).map B = xs.map A
  | [],_ => rfl
  | x::xs,h => by
    rw [List.map_cons,List.map_cons,List.map_cons,h x List.mem_cons_self,map_same fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem read_map {cd s ex} {q : Read} (h : ∀ x ∈ q.args, A x = B (f x)) : (q.map f).get cd s ex B = q.get cd s ex A := by
  cases q <;> first | rfl | (simp only [Read.map,Read.get]; rw [h _ (List.mem_singleton.mpr rfl)])

theorem read_width {cd s ex} {v : Nat → Nat} (q : Read) : Within (q.get cd s ex v) q.width := by
  have pos : 0 < W := by decide
  cases q <;> first
    | exact within_word.mpr (Nat.mod_lt _ pos)
    | exact within_pow (Nat.mod_lt _ (by decide))

theorem input_map {cd : Call} {x : Input} (h : ∀ y ∈ x.args, A y = B (f y)) : (x.map f).bytes cd B = x.bytes cd A := by
  cases x with
  | words xs => simp only [Input.map,Input.bytes]; rw [map_same (xs := xs) h]
  | typed s xs =>
    simp only [Input.map,Input.bytes]
    rw [map_same fun y hy => h y (List.mem_cons_of_mem _ hy),h s List.mem_cons_self]
  | whole n => simp only [Input.map,Input.bytes]; rw [h n (List.mem_singleton.mpr rfl)]
  | tail s xs off len stop size =>
    simp only [Input.map,Input.bytes]
    rw [h s (by simp [Input.args]),h off (by simp [Input.args]),h len (by simp [Input.args]),
      map_same (xs := xs) fun y m => h y (List.mem_append_right _ m)]

theorem init_map {cd : Call} {image} {x : Init} (h : ∀ y ∈ x.args, A y = B (f y)) :
    (x.map f).bytes image cd B = x.bytes image cd A := by
  cases x with
  | plain x => exact input_map h
  | image xs => simp only [Init.map,Init.bytes]; rw [map_same (xs := xs) h]

theorem ask_map {cd s input k k'} {q : Ask} (h : ∀ y ∈ q.args, A y = B (f y))
    (same : ∀ d a s, a ≤ 1 → k d a s = k' d a s) : q.eval cd A s input k = (q.map f).eval cd B s input k' := by
  have heard_same : heard s k = heard s k' := by
    funext r; cases r <;> exact same _ _ _ (by decide)
  cases q with
  | call a x g | callcode a x g =>
    simp only [Ask.map,Ask.eval]
    rw [h a (by simp [Ask.args]),h x (by simp [Ask.args]),h g (by simp [Ask.args]),heard_same]
  | delegate a g =>
    simp only [Ask.map,Ask.eval]
    rw [h a (by simp [Ask.args]),h g (by simp [Ask.args]),heard_same]
  | static a g =>
    simp only [Ask.map,Ask.eval]
    rw [h a (by simp [Ask.args]),h g (by simp [Ask.args]),
      show (fun r : Bool × List Nat => k r.2 (boolWord r.1) s) = fun r => k' r.2 (boolWord r.1) s from
        funext fun r => same _ _ _ (by cases r.1 <;> decide)]

theorem look_map {s k k'} {q : Look} (h : ∀ y ∈ q.args, A y = B (f y)) (same : ∀ n, n < W → k n = k' n) :
    q.eval A s k = (q.map f).eval B s k' := by
  have : (fun n => k (n % W)) = fun n => k' (n % W) := funext fun n => same _ (Nat.mod_lt _ (by decide))
  cases q <;> simp only [Look.map,Look.eval,this] <;> rw [h _ (List.mem_singleton.mpr rfl)]

theorem creates_same {cd s value salt init k k'} (same : ∀ d a s, a < 2^160 → k d a s = k' d a s) :
    creates cd s value salt init k = creates cd s value salt init k' := by
  have : born s k = born s k' := by
    funext r
    cases r with
    | failed d => exact same _ _ _ (by decide)
    | ok a st added => exact same _ _ _ (Nat.mod_lt _ (by decide))
  unfold creates; rw [this]

private theorem firstWord_lt (bs : List Nat) : firstWord bs < W := by
  have h := beNat_lt ((bs.take 32).map (· % 256) ++ List.replicate (32 - bs.length) 0) 0 0 (by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb; exact Nat.mod_lt _ (by decide)
    · rw [(List.mem_replicate.mp hb).2]; decide) (by decide)
  refine Nat.lt_of_lt_of_le h ?_
  rw [show W = 256^32 from by decide]
  refine Nat.pow_le_pow_right (by decide) ?_
  simp only [List.length_append,List.length_map,List.length_take,List.length_replicate]
  omega

theorem recovered_same {cd pc xs k k'} (same : ∀ d a, a < W → k d a = k' d a) : closedRun cd pc xs k = closedRun cd pc xs k' := by
  simp only [closedRun,closedCall,recovered]
  repeat' first | rfl | split | exact same _ _ (firstWord_lt _) | exact same _ _ (by decide)

theorem pick_word {bs : List Nat} {off : Nat} : ∀ n i, ∀ x ∈ pick (codeWord bs off) n i, x < W
  | 0,_,_,h => by cases h
  | n+1,i,x,h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact codeWord_lt _ _ _
    · exact pick_word n (i+1) x h

theorem pick_length {f : Nat → Nat} : ∀ n i, (pick f n i).length = n
  | 0,_ => rfl
  | n+1,i => congrArg Nat.succ (pick_length n (i+1))

theorem map_assign {e : Kernel.Env} {js xs : List Nat} (nd : js.Nodup) (len : js.length = xs.length) :
    js.map (assign e js xs).word = xs := by
  refine List.ext_getElem (by simpa using len) fun i h h' => ?_
  rw [List.getElem_map]
  have hj : i < js.length := by simpa using h
  exact assigned e js xs nd len (js[i],xs[i]) (by
    rw [← List.getElem_zip (h := by simp; omega)]; exact List.getElem_mem _)

end maps

/-! ### The steps of an open buffer -/

theorem allWords_ok {g : Nodes} {c : Ctx} (hc : CtxOk g c) (h : allWords c c.nodes = true) : g.all wordy = true := by
  have go : ∀ n i, i < n → allWords c n = true → ∃ x, c.node i = some x ∧ wordy x = true := by
    intro n
    induction n with
    | zero => intro i lt; omega
    | succ n ih =>
      intro i lt h
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      by_cases eq : i = n
      · subst eq
        cases node : c.node i with
        | none => rw [node] at a; cases a
        | some x => rw [node] at a; exact ⟨x,rfl,a⟩
      · exact ih i (by omega) b
  refine List.all_eq_true.mpr fun x mem => ?_
  obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
  have size : g.length = c.nodes := of_decide_eq_true (Bool.and_eq_true_iff.mp hc.1).2
  obtain ⟨y,node,w⟩ := go c.nodes i (by omega) h
  have at_ : ∀ (l : Nodes) i (lt : i < l.length), Kernel.nodeAt l i = some l[i] := by
    intro l
    induction l with
    | nil => intro i lt; cases lt
    | cons a l ih => intro i lt; cases i with
      | zero => rfl
      | succ i => exact ih i (Nat.lt_of_succ_lt_succ lt)
  have same := ctx_node hc node
  rw [at_ g i lt] at same
  cases same; exact w

/-- What a comparison has to keep. `A` and `B` are the values in both flows,
    and `P` is what a word has to be for both to be bound to it. -/
structure Pairing.Law {σ : Type} (c : Pairing σ) (A B : Kernel.Env → Nat → Nat) (rel : σ → Kernel.Env → Kernel.Env → Prop)
    (P : Nat → Prop := (· < W)) : Prop where
  has : ∀ {st e e' x}, rel st e e' → c.has st x = true → A e x = B e' (c.at_ st x)
  words : ∀ {a}, a < W → P a
  count : ∀ {st e e' x a}, rel st e e' → c.has st x = true → a ≤ A e x → P a
  learn : ∀ {st e e'} x y, rel st e e' → rel (c.learn st x y) e e'
  both : ∀ {st st' e e' j q a}, rel st e e' → c.both st j q = some st' → P a → rel st' (bindWord e j a) (bindWord e' q a)
  apart : ∀ {st st' e e' j q a b}, rel st e e' → c.apart st j q = some st' → P a → P b →
    rel st' (bindWord e j a) (bindWord e' q b)
  fill : ∀ {st e e'} a a', rel st e e' → rel st (refill e a) (refill e' a')

  proved : ∀ {st e e' i}, rel st e e' → c.proved st i = true → A e i ≠ 0 := by intros; contradiction
  arm : ∀ {st e e' i} (y : Bool), rel st e e' → (if y then A e i ≠ 0 else A e i = 0) →
    rel (c.arm st y i) e e' := by intros; assumption
  body : ∀ {st e e' x ys a} (h : Head), x < A e h.count →
    rel st (refill (h.env e x ys) a) e' → rel (c.body st h) (refill (h.env e x ys) a) e' := by intros; assumption

private theorem folded {α β : Type} {f : β → α → β} {p : β → Prop} (h : ∀ x b, p b → p (f b x)) : ∀ (xs : List α) b, p b → p (xs.foldl f b)
  | [],_,b => b
  | x::xs,_,b => folded h xs _ (h x _ b)

namespace Pairing.Law
variable {σ : Type} {c : Pairing σ} {A B : Kernel.Env → Nat → Nat} {rel : σ → Kernel.Env → Kernel.Env → Prop} {P : Nat → Prop}

theorem want (l : c.Law A B rel P) {e e'} : ∀ n x y (st), rel st e e' → rel (c.want n x y st) e e'
  | 0,_,_,_,h => h
  | n+1,x,y,st,h => by
    unfold Pairing.want
    cases c.has st x && Nat.beq (c.at_ st x) y
    · refine l.learn _ _ ?_
      split
      · exact folded (p := fun st => rel st e e') (fun z st h => l.want n _ _ _ h) _ _ h
      · exact h
    · exact h

theorem wants (l : c.Law A B rel P) {e e'} (xs ys : List Nat) {st} (h : rel st e e') : rel (c.wants xs ys st) e e' := by
  exact folded (p := fun st => rel st e e') (fun z st h => l.want c.searchDepth _ _ _ h) _ _ h

theorem all (l : c.Law A B rel P) {st e e'} (h : rel st e e') {xs : List Nat} (ok : xs.all (c.has st) = true) :
    ∀ x ∈ xs, A e x = B e' (c.at_ st x) := fun x mem => l.has h (List.all_eq_true.mp ok x mem)

theorem carry (l : c.Law A B rel P) : ∀ js qs xs {st st' e e'}, rel st e e' → c.boths js qs st = some st' →
    rel st' (carry e js xs) (carry e' qs xs)
  | [],[],_,_,_,_,_,h,o => by cases o; exact h
  | [],_::_,_,_,_,_,_,_,o | _::_,[],_,_,_,_,_,_,o => by cases o
  | j::js,q::qs,xs,_,_,_,_,h,o => by
    obtain ⟨s,o1,o2⟩ := Option.bind_eq_some_iff.mp o
    exact l.carry js qs xs.tail (l.both h o1 (l.words (Nat.mod_lt _ (by decide)))) o2

theorem turns (l : c.Law A B rel P) : ∀ {free js qs xs ys st st' e e'}, rel st e e' → c.turns free js qs st = some st' →
    besides free xs = besides free ys → rel st' (DAG.carry e js xs) (DAG.carry e' qs ys)
  | 0,js,qs,xs,_,_,_,_,_,h,o,same => by cases same; exact l.carry js qs xs h o
  | n+1,j::js,q::qs,xs,ys,_,_,_,_,h,o,same => by
    obtain ⟨s,o1,o2⟩ := Option.bind_eq_some_iff.mp o
    unfold DAG.carry
    exact l.turns (l.apart h o1 (l.words (Nat.mod_lt _ (by decide))) (l.words (Nat.mod_lt _ (by decide)))) o2
      (by unfold besides at *; rw [List.drop_tail,List.drop_tail]; exact same)
  | _+1,[],_,_,_,_,_,_,_,_,o,_ | _+1,_::_,[],_,_,_,_,_,_,_,o,_ => by cases o

end Pairing.Law

private theorem besides_map (free : Nat) (f : Nat → Nat) (xs : List Nat) : besides free (xs.map f) = (besides free xs).map f :=
  List.map_drop.symm

/-- Tails that do the same after the steps, or after a turn: `o` where it
    leaves the loop and `k` where the next one follows. -/
private def Goes {σ : Type} (rel : σ → Kernel.Env → Kernel.Env → Prop) (fin : σ → Bool) (o o' k k' : Tail) :
    Option (Nat × List Nat × List Nat) → Prop
  | none => ∀ st e e' s, fin st = true → rel st e e' → e.arr = e'.arr → k e s = k' e' s
  | some (free,us,vs) => us.Nodup ∧ vs.Nodup ∧ us.length = vs.length ∧
      (∀ e e' s, besides free (us.map e.word) = besides free (vs.map e'.word) → e.arr = e'.arr → k e s = k' e' s) ∧
      ∀ e e' s, besides free (us.map e.word) = besides free (vs.map e'.word) → e.arr = e'.arr → o e s = o' e' s

private theorem assign_arr : ∀ (js xs : List Nat) (e : Kernel.Env), (assign e js xs).arr = e.arr
  | [],_,_ | _::_,[],_ => rfl
  | _::js,_::xs,_ => (assign_arr js xs _).trans rfl

theorem Read.get_lt {cd s ex} {v : Nat → Nat} (q : Read) : q.get cd s ex v < W := by
  cases q <;> first
    | exact Nat.mod_lt _ (by decide)
    | exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)

theorem Pairing.hands_ok {σ : Type} {c : Pairing σ} {A B : Kernel.Env → Nat → Nat} {rel : σ → Kernel.Env → Kernel.Env → Prop} {P : Nat → Prop}
    (l : c.Law A B rel P) (fin : σ → Bool) (cd : TxCall) (ex : Extra) {x x' o o' st} {k k' : List Nat → Tail} {e1 e1'} (s : Own) (bs bs' : Kernel.Env → List Nat) (bytes : bs e1 = bs' e1')
    (h : c.hands fin x x' o o' st = true) (r : rel st e1 e1') (eq : e1.arr = e1'.arr)
    (same : ∀ d st e e' s, fin st = true → rel st e e' → e.arr = e'.arr → k d e s = k' d e' s) :
    o.eval A cd ex (fun e => x.bytes (A e) ++ bs e) k e1 s = o'.eval B cd ex (fun e => x'.bytes (B e) ++ bs' e) k' e1' s := by
  unfold Pairing.hands at h
  dsimp only at h
  have known := fun zs => l.wants (x.args ++ o.args) zs r
  generalize now : c.wants (x.args ++ o.args) _ _ = st at h
  have r : rel st e1 e1' := by rw [← now]; exact known _
  clear known
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨rfl,has⟩,h⟩ := h
  have all := l.all r has
  have lead {f : Nat → Nat} (h : ∀ y ∈ x.args, A e1 y = B e1' (f y)) : (x.map f).bytes (B e1') = x.bytes (A e1) := by
    obtain ⟨sel,xs⟩ := x
    cases sel with
    | none => simp only [Lead.map,Lead.bytes,Option.map_none]; rw [map_same (xs := xs) h]
    | some s =>
      simp only [Lead.map,Lead.bytes,Option.map_some]
      rw [map_same (xs := xs) fun y m => h y (List.mem_cons_of_mem _ m),← h s List.mem_cons_self]
  have lead := lead fun y m => all y (List.mem_append_left _ m)
  have outs : ∀ y ∈ o.args, _ := fun y m => all y (List.mem_append_right _ m)
  split at h
  · simp only [Out.eval]; rw [lead,bytes]
  · simp only [Out.eval]; rw [lead,bytes]
  · rename_i ts _
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,h⟩ := h
    simp only [Out.eval]
    rw [lead,bytes,map_same (xs := ts) outs]
    split
    · rfl
    · exact same _ _ _ _ _ h r eq
  · obtain ⟨st',o,h⟩ := Option.any_eq_true _ _ |>.mp h
    simp only [Out.eval]
    rw [lead,bytes]
    exact same _ _ _ _ _ h (l.both r o (l.words (Nat.mod_lt _ (by decide)))) eq
  · simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at h
    obtain ⟨rfl,st',o,h⟩ := h
    simp only [Out.eval]
    rw [lead,bytes]
    exact ask_map outs fun d a s le => same _ _ _ _ _ h (l.both r o (l.words (Nat.lt_of_le_of_lt le (by decide)))) eq
  · exact same _ _ _ _ _ h r eq
  · cases h

private theorem trailing_same (a b : Nat → Nat) (xs ys : List (Nat × Nat)) (bs : List Nat)
    (h : (xs.map Prod.fst).map a = (ys.map Prod.fst).map b) :
    trailing a bs xs = trailing b bs ys := by
  induction xs generalizing ys bs with
  | nil => cases ys <;> first | rfl | cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      rw [trailing,trailing,h.1]; exact ih _ _ h.2

theorem Grow.copies_ok {σ : Type} {c : Pairing σ} {A B : Kernel.Env → Nat → Nat} {rel : σ → Kernel.Env → Kernel.Env → Prop} {P : Nat → Prop}
    (l : c.Law A B rel P) (fin : σ → Bool) (cd : TxCall) (ex : Extra) : ∀ (p b : Grow) turn st (o o' k k' : Tail) e e' s,
    p.copies c fin b turn st = true → rel st e e' → e.arr = e'.arr → Goes rel fin o o' k k' turn →
    p.run A cd ex o k e s = b.run B cd ex o' k' e' s := by
  intro p
  induction p generalizing fin ex with
  | done n =>
    intro b turn st o o' k k' e e' s h r eq go
    unfold copies at h
    split at h
    · obtain ⟨a,h⟩ := Bool.and_eq_true_iff.mp h
      cases turn with
      | none => exact go _ _ _ _ h r eq
      | some _ => cases a
    · cases h
  | read q j p ih =>
    intro b turn st o o' k k' e e' s h r eq go
    unfold copies at h
    split at h
    · dsimp only at h
      have known := fun zs => l.wants q.args zs r
      generalize now : c.wants q.args _ _ = st at h
      have r : rel st e e' := by rw [← now]; exact known _
      clear known
      simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at h
      obtain ⟨⟨rfl,has⟩,st',bo,h⟩ := h
      simp only [Grow.run]
      rw [read_map (l.all r has)]
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ h (l.both r bo (l.words (Read.get_lt q))) eq go
    · cases h
  | look q j p ih =>
    intro b turn st o o' k k' e e' s h r eq go
    unfold copies at h
    split at h
    · dsimp only at h
      have known := fun zs => l.wants q.args zs r
      generalize now : c.wants q.args _ _ = st at h
      have r : rel st e e' := by rw [← now]; exact known _
      clear known
      simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at h
      obtain ⟨⟨rfl,has⟩,st',bo,h⟩ := h
      simp only [Grow.run]
      exact look_map (l.all r has) fun n lt => ih _ _ _ _ _ _ _ _ _ _ _ _ h (l.both r bo (l.words lt)) eq go
    · cases h
  | said off j p ih =>
    intro b turn st o o' k k' e e' s h r eq go
    unfold copies at h
    split at h
    · dsimp only at h
      have known := fun zs => l.wants [off] zs r
      generalize now : c.wants [off] _ _ = st at h
      have r : rel st e e' := by rw [← now]; exact known _
      clear known
      simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at h
      obtain ⟨⟨rfl,has⟩,st',bo,h⟩ := h
      simp only [Grow.run]
      rw [l.has r has]
      split
      · exact ih _ _ _ _ _ _ _ _ _ _ _ _ h (l.both r bo (l.words (loadWord_lt _ _))) eq go
      · rfl
    · cases h
  | require i d p ih =>
    intro b turn st o o' k k' e e' s h r eq go
    unfold copies at h
    split at h
    · rename_i skip
      have nz := l.proved r (Bool.and_eq_true_iff.mp skip).1
      simp only [Grow.run,ite_eq_right nz]
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ h r eq go
    split at h
    · dsimp only at h
      have known := fun zs => l.wants [i] zs r
      generalize now : c.wants [i] _ _ = st at h
      have r : rel st e e' := by rw [← now]; exact known _
      clear known
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl,rfl⟩,has⟩,h⟩ := h
      simp only [Grow.run]
      rw [← l.has r has]
      split
      · rfl
      · exact ih _ _ _ _ _ _ _ _ _ _ _ _ h (l.arm true r (by assumption)) eq go
    · cases h
  | fork i p q ihp ihq =>
    intro b turn st o o' k k' e e' s h r eq go
    unfold copies at h
    split at h
    · dsimp only at h
      have known := fun zs => l.wants [i] zs r
      generalize now : c.wants [i] _ _ = st at h
      have r : rel st e e' := by rw [← now]; exact known _
      clear known
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl,has⟩,hp⟩,hq⟩ := h
      simp only [Grow.run]
      rw [← l.has r has]
      split
      · exact ihq _ _ _ _ _ _ _ _ _ _ _ _ hq (l.arm false r (by assumption)) eq go
      · exact ihp _ _ _ _ _ _ _ _ _ _ _ _ hp (l.arm true r (by assumption)) eq go
    · cases h
  | put x _ p ih | under x _ p ih =>
    intro b turn st o o' k k' e e' s h r eq go
    unfold copies at h
    split at h
    · dsimp only at h
      have known := fun zs => l.wants [x] zs r
      generalize now : c.wants [x] _ _ = st at h
      have r : rel st e e' := by rw [← now]; exact known _
      clear known
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨rfl,has⟩,h⟩ := h
      simp only [Grow.run]
      rw [l.has r has]
      simp only [lay,layUnder,contents,unders_same eq,eq]
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ h (l.fill _ _ r) rfl go
    · cases h
  | write t x y p ih =>
    intro b turn st o o' k k' e e' s h r eq go
    unfold copies at h
    split at h
    · dsimp only at h
      have known := fun zs => l.wants [x,y] zs r
      generalize now : c.wants [x,y] _ _ = st at h
      have r : rel st e e' := by rw [← now]; exact known _
      clear known
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨rfl,rfl,rfl⟩,hx⟩,hy⟩,h⟩ := h
      simp only [Grow.run,l.has r hx,l.has r hy]
      split
      · rfl
      · exact ih _ _ _ _ _ _ _ _ _ _ _ _ h r eq go
    · cases h
  | peek d i n _ j p ih =>
    intro b turn st o o' k k' e e' s h r eq go
    unfold copies at h
    split at h
    · dsimp only at h
      have known := fun zs => l.wants [i,n] zs r
      generalize now : c.wants [i,n] _ _ = st at h
      have r : rel st e e' := by rw [← now]; exact known _
      clear known
      simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at h
      obtain ⟨⟨⟨rfl,rfl,rfl⟩,has⟩,st',bo,h⟩ := h
      simp only [Grow.run]
      rw [l.has r has]
      simp only [eq]
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ h (l.both r bo (l.words (loadWord_lt _ _))) eq go
    · cases h
  | poke d i n _ x p ih =>
    intro b turn st o o' k k' e e' s h r eq go
    unfold copies at h
    split at h
    · dsimp only at h
      have known := fun zs => l.wants [i,x,n] zs r
      generalize now : c.wants [i,x,n] _ _ = st at h
      have r : rel st e e' := by rw [← now]; exact known _
      clear known
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨rfl,rfl,rfl,rfl⟩,hi⟩,hx⟩,h⟩ := h
      simp only [Grow.run]
      rw [l.has r hi,l.has r hx]
      simp only [eq]
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ h (l.fill _ _ r) rfl go
    · cases h
  | bytes off len _ _ p ih | raw off len _ p ih =>
    intro b turn st o o' k k' e e' s h r eq go
    unfold copies at h
    split at h
    · dsimp only at h
      have known := fun zs => l.wants [off,len] zs r
      generalize now : c.wants [off,len] _ _ = st at h
      have r : rel st e e' := by rw [← now]; exact known _
      clear known
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨rfl,rfl⟩,ho⟩,hl⟩,h⟩ := h
      simp only [Grow.run]
      rw [l.has r ho,l.has r hl]
      simp only [lay,contents,unders_same eq,eq]
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ h (l.fill _ _ r) rfl go
    · cases h
  | part n x _ _ p ih =>
    intro b turn st o o' k k' e e' s h r eq go
    unfold copies at h
    split at h
    · dsimp only at h
      have known := fun zs => l.wants [x] zs r
      generalize now : c.wants [x] _ _ = st at h
      have r : rel st e e' := by rw [← now]; exact known _
      clear known
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl,rfl⟩,has⟩,h⟩ := h
      simp only [Grow.run]
      rw [l.has r has]
      simp only [lay,contents,unders_same eq,eq]
      exact ih _ _ _ _ _ _ _ _ _ _ _ _ h (l.fill _ _ r) rfl go
    · cases h
  | reply full len _ _ p ih =>
    intro b turn st o o' k k' e e' s h r eq go
    unfold copies at h
    split at h
    · dsimp only at h
      have known := fun zs => l.wants [len] zs r
      generalize now : c.wants [len] _ _ = st at h
      have r : rel st e e' := by rw [← now]; exact known _
      clear known
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl,rfl⟩,has⟩,h⟩ := h
      simp only [Grow.run]
      rw [l.has r has]
      simp only [lay,contents,unders_same eq,eq]
      split
      · exact ih _ _ _ _ _ _ _ _ _ _ _ _ h (l.fill _ _ r) rfl go
      · rfl
    · cases h
  | loop h _ _ p q ihp ihq =>
    intro b turn st o o' k k' e e' s ok r eq go
    unfold copies at ok
    split at ok
    · rename_i h' _ _ p' q'
      dsimp only at ok
      have known := fun zs => l.wants (h.count::h.xs) zs r
      generalize now : c.wants (h.count::h.xs) _ _ = st at ok
      have r : rel st e e' := by rw [← now]; exact known _
      clear known
      simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
      obtain ⟨⟨⟨⟨hc,hx,nd,nd',len⟩,sc⟩,sx⟩,st',bo,cp,cq⟩ := ok
      obtain ⟨st1,o1,o2⟩ := Option.bind_eq_some_iff.mp bo
      have env (m ys ys' a) (le : m ≤ A e h.count) (w : besides _ ys = besides _ ys') :
          rel st' (refill (h.env e m ys) a) (refill (h'.env e' m ys') a) :=
        l.fill _ _ (l.turns (l.both r o1 (l.count r sc le)) o2 w)
      have body (m ys ys' a) (lt : m < A e h.count) (w : besides _ ys = besides _ ys') :=
        l.body h lt (env m ys ys' a (Nat.le_of_lt lt) w)
      have first := (besides_map _ (A e) h.xs).trans ((map_same (l.all r sx)).symm.trans
        ((congrArg (List.map (B e')) hx).symm.trans (besides_map _ (B e') h'.xs).symm))
      simp only [Grow.run,Head.evalB]
      rw [hc,← l.has r sc]
      simp only [contents,unders_same eq,eq]
      generalize A e h.count = n at env body
      suffices ∀ (r : Nat) (ys ys' bs : List Nat) (us : Nat → List Nat) (s : Own), r ≤ n → besides _ ys = besides _ ys' →
          grow _ _ n r ys bs us s = grow _ _ n r ys' bs us s from this n _ _ _ _ s (Nat.le_refl _) first
      intro r
      induction r with
      | zero => intro ys ys' bs us s _ w; exact ihq _ _ _ _ _ _ _ _ _ _ _ _ cq (env n ys ys' _ (Nat.le_refl _) w) rfl go
      | succ r ih =>
        intro ys ys' bs us s le w
        refine ihp _ _ _ _ _ _ _ _ _ _ _ _ cp (body _ ys ys' _ (by omega) w) rfl ⟨nd,nd',len,fun e e' s w same => ?_,fun e e' s w same => ?_⟩
        · show grow _ _ n r _ _ _ s = grow _ _ n r _ _ _ s
          simp only [unders_same same,same]
          exact ih _ _ _ _ s (by omega) w
        · simp only [unders_same same,same]
          exact ihq _ _ _ _ _ _ _ _ _ _ _ _ cq (env _ _ _ _ (Nat.sub_le _ _) w) rfl go
    · cases ok
  | built _ _ wide p f out q ihp ihq =>
    intro b turn st o o' k k' e e' s h r eq go
    unfold copies at h
    split at h
    · rename_i wide' _ _ _ _
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨across,both⟩,h⟩ := h
      have open_ : wide'.isNone = wide.isNone := by cases wide <;> cases wide' <;> first | rfl | cases both
      simp only [Grow.run,eq,across,open_]
      refine ihp _ ex _ none _ _ _ _ _ _ _ s h (l.fill _ _ r) rfl fun _ _ _ s h r same =>
        Pairing.hands_ok l _ cd ex s contents contents (congrFun same 0) h r same fun d _ _ _ s h r same => ihq _ {ex with ret := d} _ _ _ _ _ _ _ _ _ s h (l.fill _ _ r) ?_ go
      simp only [unders_same same]; rfl
    · cases h
  | take f _ out p ih =>
    intro b turn st o o' k k' e e' s h r eq go
    unfold copies at h
    split at h
    · rename_i f' _ _ _
      dsimp only at h
      have r := l.wants (f.extra.map Prod.fst) (f'.extra.map Prod.fst) r
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨span,words⟩,has⟩,h⟩ := h
      simp only [Grow.run,span]
      let part (a : Kernel.Env) := gathered a.arr f.span.1 f.span.2
      refine Pairing.hands_ok l _ cd ex s (fun a => trailing (A a) (part a) f.extra)
        (fun a => trailing (B a) (part a) f'.extra) ?_ h r eq fun d _ _ _ s h r same =>
          ih _ {ex with ret := d} _ _ _ _ _ _ _ _ _ s h r same go
      unfold part
      rw [eq]
      apply trailing_same
      rw [words]
      exact (map_same (l.all r has)).symm
    · cases h
  | clear _ p ih =>
    intro b turn st o o' k k' e e' s h r eq go
    unfold copies at h
    split at h
    · simp only [Grow.run]
      exact ih _ ex _ _ _ _ _ _ _ _ _ s h (l.fill _ _ r) (by simp only [lay,unders_same eq]; rfl) go
    · cases h
  | relay ok =>
    intro b turn st o o' k k' e e' s h r eq go
    unfold copies at h
    split at h
    · cases of_decide_eq_true h; rfl
    · cases h
  | next js ys | leave js ys =>
    intro b turn st o o' k k' e e' s h r eq go
    unfold copies at h
    split at h
    · rename_i qs zs free _ _
      dsimp only at h
      have known := fun zs => l.wants ys zs r
      generalize now : c.wants ys _ _ = st at h
      have r : rel st e e' := by rw [← now]; exact known _
      clear known
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨to,rfl,rfl,len,len'⟩,has⟩ := h
      obtain ⟨nd,nd',same,go,past⟩ := go
      simp only [Grow.run]
      have words : besides free (js.map (assign e js (ys.map (A e))).word) = besides free (qs.map (assign e' qs (zs.map (B e'))).word) := by
        rw [map_assign nd (by simpa using len.symm),map_assign nd' (by simpa using len'.symm),besides_map,besides_map,to]
        exact (map_same (l.all r has)).symm
      have bytes : (assign e js (ys.map (A e))).arr = (assign e' qs (zs.map (B e'))).arr := by
        rw [assign_arr,assign_arr]; exact eq
      first
        | exact go _ _ s words bytes
        | exact past _ _ s words bytes
    · cases h

theorem Pairing.built_ok {σ : Type} {c : Pairing σ} {A B : Kernel.Env → Nat → Nat} {rel : σ → Kernel.Env → Kernel.Env → Prop} {P : Nat → Prop}
    (l : c.Law A B rel P) (fin : σ → Bool) (cd : TxCall) (ex : Extra) {b b' x x' o o' st} {k k' : List Nat → Tail} {e e'} (s : Own)
    (ok : c.built fin b b' x x' o o' st = true) (r : rel st e e')
    (same : ∀ d st e e' s, fin st = true → rel st e e' → k d e s = k' d e' s) :
    b.eval A cd ex (o.eval A cd ex (fun e => x.bytes (A e) ++ contents e) fun d e2 => k d (refill e2 e.arr)) (fill e []) s =
      b'.eval B cd ex (o'.eval B cd ex (fun e => x'.bytes (B e) ++ contents e) fun d e2 => k' d (refill e2 e'.arr)) (fill e' []) s :=
  b.copies_ok l _ cd ex _ _ _ _ _ _ _ _ _ s ok (l.fill _ _ r) rfl fun _ _ _ s h r eq =>
    Pairing.hands_ok l fin cd ex s contents contents (congrFun eq 0) h r eq fun d _ _ _ s h r _ => same d _ _ _ s h (l.fill _ _ r)

section guards
variable {cd : Call} {m : Match} {st : Seen} {A B : Nat → Nat}

private theorem Fits.prepareAux (g : Graphs cd m A B) : ∀ n i (s : Seen × Nat),
    Fits m s.1 A B → Fits m (m.prepareAux n i s).1 A B
  | 0,_,_,h => h
  | n+1,i,s,h => by
    rw [Match.prepareAux]
    split
    · exact h
    · split
      · apply Fits.visit g
        exact folded (p := fun t : Seen × Nat => Fits m t.1 A B) (fun x t h => Fits.prepareAux g n x t h) _ _ h
      · exact h

private theorem Fits.reset (h : Fits m st A B) : Fits m {st with walked := 0} A B :=
  ⟨h.seen,h.done,h.yes,h.no,h.caps,h.same⟩

private theorem Fits.learn (g : Graphs cd m A B) (i) (h : Fits m st A B) : Fits m (m.learn i st) A B := by
  have f := Fits.prepareAux g (i+1) i (st,st.walked ||| (st.seen &&& st.done)) h
  exact ⟨f.seen,f.done,f.yes,f.no,f.caps,f.same⟩

private theorem Fits.prepare (g : Graphs cd m A B) (n i) (h : Fits m st A B) : Fits m (m.prepare n i st) A B :=
  Fits.prepareAux g n i _ h

private theorem Fits.interval (g : Graphs cd m A B) (h : Fits m st A B) :
    ∀ k i, bit st.seen i = true → (m.interval st k i).Has (A i)
  | 0,i,hi => ⟨least_le g i,(h.reach hi).le⟩
  | k+1,i,hi => by
    have lt := (h.seen i hi).2.1
    rw [Match.interval]
    refine (fun {b : Bounds} (ok : b.Has (A i)) =>
      And.intro (Bounds.most_le (least_le g i) ok.1) (Bounds.le_least (h.reach hi).le ok.2)) ?_
    split
    · rename_i o x node
      cases ok : Nat.blt x i && bit st.seen x
      · exact .any lt
      obtain ⟨l,s⟩ := Bool.and_eq_true_iff.mp ok
      rw [g.op node (by simpa [allBelowB] using l)] at lt ⊢
      exact Bounds.one_ok (h.interval g k x s) (h.seen x s).2.1 lt
    · rename_i o x y node
      cases ok : Nat.blt x i && Nat.blt y i && bit st.seen x && bit st.seen y
      · exact .any lt
      simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨⟨l,r⟩,sx⟩,sy⟩ := ok
      rw [g.op node (below2 l r)] at lt ⊢
      exact Bounds.two_ok (h.interval g k x sx) (h.interval g k y sy) (h.seen x sx).2.1 lt
    · exact .any lt

private theorem Fits.proved (g : Graphs cd m A B) (h : Fits m st A B) {i} (ok : m.proved st i = true) : A i ≠ 0 := by
  unfold Match.proved at ok
  have f := h.prepare g 32 i
  dsimp only at ok
  rcases Bool.or_eq_true_iff.mp ok with ok|ok
  · exact f.nonzero g ok
  split at ok
  · rename_i x y node
    simp only [Bool.and_eq_true,Bool.or_eq_true] at ok
    obtain ⟨⟨l,r⟩,ok⟩ := ok
    rw [g.op node (below2 l r)]
    show (if A x < A y then 1 else 0) ≠ 0
    rcases ok with earlier|⟨⟨sx,sy⟩,lt⟩
    · obtain ⟨t,mem,test⟩ := List.any_eq_true.mp earlier
      have nz := (f.yes _ mem).2
      unfold Match.earlier at test
      split at test
      · rename_i u v nt
        simp only [Bool.and_eq_true] at test
        obtain ⟨⟨⟨lu,lv⟩,xu⟩,yv⟩ := test
        rw [g.op nt (below2 lu lv)] at nz
        rw [f.twins xu,f.twins yv]
        exact nz
      · cases test
    · have lt := Nat.lt_of_le_of_lt (f.interval g 4 x sx).2 (Nat.blt_eq.mp lt)
      rw [ite_eq_left (Nat.lt_of_lt_of_le lt (f.interval g 4 y sy).1)]
      decide
  · cases ok

end guards

private theorem carry_before {ga : Nodes} {cd : TxCall} (hn : DAG.named 0 ga = true) (i : Nat) :
    ∀ js xs e, js.all (Nat.blt i) = true → value ga cd (carry e js xs) i = value ga cd e i
  | [],_,_,_ => rfl
  | j::js,xs,e,lt => by
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp (show (Nat.blt i j && js.all (Nat.blt i)) = true from lt)
    exact (carry_before hn i js xs.tail _ r).trans (value_bind hn (Nat.blt_eq.mp l) _ _)

/-- What `follow` knows is enough for it. -/
theorem Match.law {ga gb : Nodes} {m : Match} {cd : TxCall} (ha : CtxOk ga m.a) (hb : CtxOk gb m.b)
    (hn : DAG.named 0 ga = true) (hn' : DAG.named 0 gb = true) (wa : ga.all wordy = true) (wb : gb.all wordy = true) :
    m.pairing.Law (value ga cd) (value gb cd) fun st e e' => Fits m st (value ga cd e) (value gb cd e') where
  has h x := (h.done _ (Bool.and_eq_true_iff.mp x).1).2.2
  words lt := lt
  count h x le := Nat.lt_of_le_of_lt le (h.seen _ (Bool.and_eq_true_iff.mp x).2).2.1
  learn x _ h := h.learn (graphs ha hb cd _ _) x
  proved h ok := h.proved (graphs ha hb cd _ _) ok
  arm y h ok := h.reset.know (graphs ha hb cd _ _) 16 y _ ok
  body {st e e' x ys a} h lt f := by
    have f := f.reset
    change Fits m (m.body {st with walked := 0} h) _ _
    unfold Match.body cond
    split
    · rename_i ok
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨idx,test⟩,li⟩,lc⟩,js⟩ := ok
      have lc := Nat.blt_eq.mp lc
      have g := graphs ha hb cd (refill (h.env e x ys) a) e'
      refine Fits.know g 4 true h.test (f.visit g _) ?_
      show value ga cd _ h.test ≠ 0
      rw [g.op test (below2 li (Nat.blt_eq.mpr (Nat.lt_trans lc (Nat.blt_eq.mp li))))]
      show (if value ga cd _ h.i < value ga cd _ h.count then 1 else 0) ≠ 0
      have lower : h.js.all (Nat.blt h.count) = true := List.all_eq_true.mpr fun j hj =>
        Nat.blt_eq.mpr (Nat.lt_trans lc (Nat.blt_eq.mp (List.all_eq_true.mp js j hj)))
      rw [fill_value wa,fill_value wa,Head.env,carry_before hn h.i _ _ _ js,
        carry_before hn h.count _ _ _ lower,value_bind hn lc,
        show value ga cd (bindWord e h.i x) h.i = _ from Kernel.den_wvar _ _ _ _ _ (ctx_node ha idx)]
      simp [bindWord_eq,put,lt]
    · exact f
  both {st st' _ _ j q _} h o lt := by
    obtain ⟨eq,bound⟩ := of_cond (show cond (Nat.beq q (m.at_ j)) (m.both {st with walked := 0} (W-1) j) none = some st' from o)
    cases beq_iff.mp eq
    exact both_ok ha hb hn hn' h.reset bound (within_word.mpr lt)
  apart {st st' _ _ j q _ b} h o lt _ := by
    obtain ⟨eq,bound⟩ := of_cond (show cond (Nat.beq q (m.at_ j)) (m.apart {st with walked := 0} (W-1) j) none = some st' from o)
    cases beq_iff.mp eq
    exact both_apart ha hn hn' h.reset bound (within_word.mpr lt) b
  fill a a' h := h.move (fun x _ => fill_value wa cd _ a x) fun x _ => fill_value wb cd _ a' x

section run
variable {ga gb : Nodes} {m : Match} {cd : TxCall}

/-- Tails that do the same wherever a flow goes on. -/
def Goal.Met (ga gb : Nodes) (m : Match) (cd : TxCall) (k k' : Tail) : Goal → Prop
  | .turn js js' => ∀ e e' s, js.map e.word = js'.map e'.word → k e s = k' e' s
  | .join st => ∀ e e' s, Fits m st (value ga cd e) (value gb cd e') → k e s = k' e' s

private theorem both_top {st : Seen} {v j st'} (o : m.both st v j = some st') : st.top ≤ j ∧ st'.top = j+1 ∧
    m.a.node j = some (.wvar j) := by
  unfold Match.both at o
  split at o
  · rename_i t _
    cases ok : Nat.ble st.tip t && decide (m.b.node t = some (.wvar t)) <;> rw [ok] at o
    · cases o
    obtain ⟨s,ho,rfl⟩ := Option.map_eq_some_iff.mp o
    refine ⟨?_,(one_top ho).2,?_⟩ <;>
    · unfold Match.one at ho
      cases c : Nat.ble st.top j && decide (m.a.node j = some (.wvar j)) && inside v (m.claim j) && inside v (W-1) <;>
        rw [c] at ho <;> cases ho
      simp only [Bool.and_eq_true,decide_eq_true_eq] at c
      first | exact Nat.ble_eq.mp c.1.1.1 | exact c.1.1.2
  · cases o

private theorem opposite_ok {cd : Call} {A B : Nat → Nat} {x y : Nat}
    (g : Graphs cd m A B) (h : opposite m.b x y = true) : B x ≠ 0 ↔ B y = 0 := by
  have zero {a b} (lt : Nat.blt a b = true) (node : m.b.node b = some (.op .iszero [a])) :
      B b = (if B a = 0 then 1 else 0) :=
    g.op' node (by simpa [allBelowB] using Nat.blt_eq.mp lt)
  simp only [opposite,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨l,n⟩ | ⟨l,n⟩ <;> rw [zero l n] <;> split <;> simp_all

private theorem combined_ok {cd : Call} {A B : Nat → Nat} {st i t j}
    (g : Graphs cd m A B) (f : Fits m st A B) (h : m.combined st i t j = true) :
    B t ≠ 0 ↔ A i ≠ 0 ∧ B j ≠ 0 := by
  obtain ⟨hi,h⟩ := Bool.and_eq_true_iff.mp h
  split at h
  · rename_i u hu
    obtain ⟨lt,h⟩ := Bool.and_eq_true_iff.mp h
    split at h
    · rename_i x y ho
      obtain ⟨⟨l,hx⟩,hy⟩ := by simpa only [Bool.and_eq_true] using h
      have z : B t = (if B u = 0 then 1 else 0) := g.op' hu (by simpa [allBelowB] using Nat.blt_eq.mp lt)
      have o : B u = B x ||| B y := g.op' ho l
      rw [z,o,(f.done i hi).2.2,opposite_ok g hx,opposite_ok g hy]
      simp only [Nat.or_eq_zero_iff]
      split <;> simp_all
    · cases h
  · cases h

private theorem panic_ok {e e' : Kernel.Env} {q n} (g : Graphs cd.toCall m (value ga cd e) (value gb cd e'))
    (h : m.panic q = some n) (ex k s) :
    q.eval (value ga cd) cd ex k e s = .reverts (panicBytes n) := by
  unfold Match.panic at h
  split at h
  · split at h
    · rename_i v hv
      split at h
      · rename_i ok
        cases h
        simp only [Flow.eval,Input.bytes,List.map_cons,List.map_nil,g.num (number_ok ok.1),g.num (number_ok hv)]
        rfl
      · cases h
    · cases h
  · cases h

private theorem remaining_ok {st pl i t d p r} {e e' : Kernel.Env}
    (g : Graphs cd.toCall m (value ga cd e) (value gb cd e'))
    (f : Fits m st (value ga cd e) (value gb cd e')) (h : m.remaining st pl i t d p = some r)
    (ex k s) : (Flow.require t d p).eval (value gb cd) cd ex k e' s =
      if value ga cd e i = 0 then .reverts d else r.eval (value gb cd) cd ex k e' s := by
  unfold Match.remaining at h
  split at h
  · split at h
    · split at h
      · rename_i good
        cases h
        have same := combined_ok g f (Bool.and_eq_true_iff.mp good).2
        simp only [Flow.eval]
        by_cases first : value ga cd e i = 0
        · rw [ite_eq_left first,ite_eq_left (Decidable.byContradiction fun ne => (same.mp ne).1 first)]
        · rw [ite_eq_right first]
          split
          · rename_i z
            exact (ite_eq_left (Decidable.byContradiction fun ne => (same.mpr ⟨first,ne⟩) z)).symm
          · rename_i ne
            exact (ite_eq_right (same.mp ne).2).symm
      · cases h
    · cases h
  · split at h
    · rename_i hi; cases h
      rw [Flow.eval,f.like hi]
    · cases h

variable (ha : CtxOk ga m.a) (hb : CtxOk gb m.b) (hn : named 0 ga = true) (hn' : named 0 gb = true)
include ha hb hn hn'

private theorem carry_ok : ∀ js xs {st st' : Seen} {e e'}, Fits m st (value ga cd e) (value gb cd e') →
    m.boths js st = some st' →
    Fits m st' (value ga cd (carry e js xs)) (value gb cd (carry e' (js.map m.at_) xs)) ∧
      ∀ x, x < st.top → value ga cd (carry e js xs) x = value ga cd e x
  | [],_,_,_,_,_,h,o => by cases o; exact ⟨h,fun _ _ => rfl⟩
  | j::js,xs,st,_,e,e',h,o => by
    obtain ⟨s,o1,o2⟩ := Option.bind_eq_some_iff.mp o
    have first := both_ok (a := xs.headD 0 % W) ha hb hn hn' h o1 (within_word.mpr (Nat.mod_lt _ (by decide)))
    obtain ⟨le,top,_⟩ := both_top o1
    obtain ⟨f,keep⟩ := carry_ok js xs.tail first o2
    exact ⟨f,fun x lt => (keep x (by omega)).trans (value_bind hn (by omega) _ _)⟩

private theorem assign_ok : ∀ js xs {st st' : Seen} {e e'}, js.length = xs.length → (∀ x ∈ xs, x < W) →
    Fits m st (value ga cd e) (value gb cd e') → m.boths js st = some st' →
    Fits m st' (value ga cd (assign e js xs)) (value gb cd (assign e' (js.map m.at_) xs))
  | [],_,_,_,_,_,_,_,h,o => by cases o; exact h
  | _::_,[],_,_,_,_,l,_,_,_ => by cases l
  | j::js,x::xs,st,_,e,e',l,w,h,o => by
    obtain ⟨s,o1,o2⟩ := Option.bind_eq_some_iff.mp o
    have first := both_ok (a := x) ha hb hn hn' h o1 (within_word.mpr (w x List.mem_cons_self))
    exact assign_ok js xs (Nat.succ.inj l) (fun y hy => w y (List.mem_cons_of_mem _ hy)) first o2

omit ha hb hn hn' in
theorem loop_same {h h' : Head} {e e' : Kernel.Env} {body body' : Tail → Tail} {rest rest' : Tail} (s : Own)
    (count : value ga cd e h.count = value gb cd e' h'.count) (init : h.xs.map (value ga cd e) = h'.xs.map (value gb cd e')) (quits : h.quits = h'.quits)
    (turn : ∀ i ys (k k' : Tail), i < value ga cd e h.count →
      (∀ e e' s, h.js.map e.word = h'.js.map e'.word → k e s = k' e' s) → ∀ s,
      body k (h.env e i ys) s = body' k' (h'.env e' i ys) s)
    (last : ∀ i ys s, i ≤ value ga cd e h.count → (h.quits = true ∨ i = value ga cd e h.count) → rest (h.env e i ys) s = rest' (h'.env e' i ys) s) :
    h.eval (value ga cd) body rest e s = h'.eval (value gb cd) body' rest' e' s := by
  unfold Head.eval
  rw [← count,← init]
  generalize value ga cd e h.count = n at turn last
  suffices ∀ r ys s, r ≤ n → iterate (fun m ys k => body (h.back (fun ys => rest (h.env e m ys)) k) (h.env e m ys))
      (fun ys => rest (h.env e n ys)) n r ys s = iterate (fun m ys k => body' (h'.back (fun ys => rest' (h'.env e' m ys)) k) (h'.env e' m ys))
      (fun ys => rest' (h'.env e' n ys)) n r ys s from this _ _ _ (Nat.le_refl _)
  intro r
  induction r with
  | zero => intro ys s _; exact last _ ys s (Nat.le_refl _) (.inr rfl)
  | succ r ih =>
    intro ys s le
    refine turn _ ys _ _ (by omega) (fun a b s js => ?_) s
    exact Head.back_same quits js (fun q ys => last _ ys s (by omega) (.inl q)) fun ys => ih ys s (by omega)

omit hn hn' hb ha in
private theorem Fits.has {st : Seen} {A B : Nat → Nat} (h : Fits m st A B) {xs} (e : st.has xs = true) :
    ∀ x ∈ xs, A x = B (m.at_ x) := fun x hx => (h.done x (List.all_eq_true.mp e x hx)).2.2

omit hn hn' hb ha in
private theorem inside_bit {a m x : Nat} (h : inside a m = true) (b : bit a x = true) : bit m x = true := by
  rw [bit_eq] at b ⊢
  have h : a &&& m = a := beq_iff.mp h
  rw [← h,Nat.testBit_and,Bool.and_eq_true] at b
  exact b.2

omit hn hn' hb ha in
theorem Fits.under {st r : Seen} {A B : Nat → Nat} (h : Fits m st A B) (u : r.under st = true) : Fits m r A B := by
  simp only [Seen.under,Bool.and_eq_true,decide_eq_true_eq] at u
  obtain ⟨⟨⟨⟨seen,done⟩,top⟩,tip⟩,yes,no,caps,same⟩ := u
  have top := Nat.ble_eq.mp top
  have tip := Nat.ble_eq.mp tip
  constructor
  · intro x hx; have := h.seen x (inside_bit seen hx); exact ⟨by omega,this.2⟩
  · intro x hx; have := h.done x (inside_bit done hx); exact ⟨by omega,by omega,this.2.2⟩
  · intro x hx; have := h.yes x (List.mem_of_mem_drop (yes ▸ hx)); exact ⟨by omega,this.2⟩
  · intro x hx; have := h.no x (List.mem_of_mem_drop (no ▸ hx)); exact ⟨by omega,this.2⟩
  · intro x hx; have := h.caps x (List.mem_of_mem_drop (caps ▸ hx)); exact ⟨by omega,this.2⟩
  · intro x hx; have := h.same x (List.mem_of_mem_drop (same ▸ hx)); exact ⟨by omega,by omega,this.2.2⟩

/-! ### Steps that part

What `follow` finds of the sides of a step is enough for the step. `follow_ok`
rests on this, and so does a check of each side by itself (`Parts`). -/

omit ha hb hn hn' in
/-- What `follow` shows of two flows, where `st` is known. -/
def Matched (ga gb : Nodes) (m : Match) (cd : TxCall) (js : Goal) (p : Flow) (st : Seen) (q : Flow) : Prop :=
  ∀ ex k k' e e' s, Fits m st (value ga cd e) (value gb cd e') → js.Met ga gb m cd k k' →
    p.eval (value ga cd) cd ex k e s = q.eval (value gb cd) cd ex k' e' s

omit hn hn' in
theorem choose_matched {js : Goal} {st : Seen} {i i' : Nat} {p q p' q' : Flow} (l : m.like st i i' = true)
    (hp : Matched ga gb m cd js p (m.know 16 true i st) p') (hq : Matched ga gb m cd js q (m.know 16 false i st) q') :
    Matched ga gb m cd js (.choose i p q) st (.choose i' p' q') := by
  intro ex k k' e e' s f ends
  have hg := graphs ha hb cd e e'
  simp only [Flow.eval]
  rw [← f.like l]
  split
  · rename_i z; exact hq _ _ _ _ _ s (f.know hg 16 false i z) ends
  · rename_i z; exact hp _ _ _ _ _ s (f.know hg 16 true i z) ends

omit ha hb hn hn' in
private theorem biased_ok {A B : Nat → Nat} {x y t}
    (g : Graphs cd.toCall m A B) (h : m.biased x y t = true) :
    B t = if ((B (m.at_ y) + W - B (m.at_ x)) % W +
      (if B (m.at_ y) < B (m.at_ x) then 1 else 0)) % W < 2 then 1 else 0 := by
  unfold Match.biased at h
  split at h <;> try contradiction
  rename_i s c ht
  split at h <;> try contradiction
  rename_i a b hs
  simp only [decide_eq_true_eq] at h
  obtain ⟨st,ct,as',bs,ua,va,ub,vb,hc,ha,hb⟩ := h
  simp only [g.op' ht (below2 (Nat.blt_eq.mpr st) (Nat.blt_eq.mpr ct)),g.num' hc,
    g.op' hs (below2 (Nat.blt_eq.mpr as') (Nat.blt_eq.mpr bs)),
    g.op' ha (below2 (Nat.blt_eq.mpr va) (Nat.blt_eq.mpr ua)),
    g.op' hb (below2 (Nat.blt_eq.mpr vb) (Nat.blt_eq.mpr ub)),List.map,Op.eval]

omit ha hb hn hn' in
private theorem adjacent_lt (x y : Nat) (hx : x < W) :
    (if x < y then (y + W - x) % W else (x + W - y) % W) < 2 ↔
      ((y + W - x) % W + (if y < x then 1 else 0)) % W < 2 := by
  by_cases lt : y < x
  · rw [ite_eq_left lt,ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt lt)),
      Nat.mod_eq_of_lt (show y + W - x < W by omega),
      show x + W - y = x - y + W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (show x-y < W by omega)]
    by_cases adj : x = y+1
    · rw [show y + W - x + 1 = W by omega,Nat.mod_self]
      constructor <;> intro <;> omega
    · rw [Nat.mod_eq_of_lt (show y + W - x + 1 < W by omega)]
      constructor <;> intro <;> omega
  · rw [ite_eq_right lt,Nat.add_zero,Nat.mod_mod]
    by_cases eq : x = y
    · subst y; simp
    · rw [ite_eq_left (show x < y by omega)]

omit hn' in
private theorem distance_matched {js : Goal} {st on : Seen} {i : Nat} {p q r b : Flow}
    (h : m.distance st i p q = some on) (hr : Matched ga gb m cd js r on b) :
    Matched ga gb m cd js (.branch i p q r) st b := by
  intro ex k k' e e' s f ends
  obtain ⟨⟨x,y,j⟩,src,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h <;> try contradiction
  rename_i ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨sx,dx⟩,dy⟩,ok⟩ := ok
  obtain ⟨mid,o,rfl⟩ := Option.map_eq_some_iff.mp h
  unfold Match.adjacent at src
  split at src <;> try contradiction
  rename_i a j' b' k'₁ z hi
  split at src <;> try contradiction
  rename_i l c hz
  split at src <;> try contradiction
  rename_i u v hl
  split at src <;> try contradiction
  rename_i good
  obtain ⟨rfl,zi,lz,cz,ul,vl,h0,ua,va,ub,vb,ha',hb',two,test⟩ := good
  cases src
  have g := graphs ha hb cd e e'
  let A := value ga cd e
  let d := if A x < A y then (A y + W - A x) % W else (A x + W - A y) % W
  have lt : d < W := by unfold d; split <;> exact Nat.mod_lt _ (by decide)
  have run : (Flow.branch i (.alias a j .pass) (.alias b' j .pass) r).eval (value ga cd) cd ex k e s =
      r.eval (value ga cd) cd ex k (bindWord e j d) s := by
    simp only [Flow.eval,g.op hi (by simpa [allBelowB] using zi),
      g.op hz (below2 (Nat.blt_eq.mpr lz) (Nat.blt_eq.mpr cz)),g.num h0,
      g.op hl (below2 (Nat.blt_eq.mpr ul) (Nat.blt_eq.mpr vl)),
      g.op ha' (below2 (Nat.blt_eq.mpr va) (Nat.blt_eq.mpr ua)),
      g.op hb' (below2 (Nat.blt_eq.mpr ub) (Nat.blt_eq.mpr vb)),List.map,Op.eval,Nat.mod_mod]
    unfold d A
    split <;> simp_all only [↓reduceIte,Nat.one_ne_zero]
  rw [run]
  obtain ⟨left,here,_⟩ := one_ok ha hn f o (within_word.mpr lt)
  refine hr _ _ _ _ _ s ?_ ends
  refine (left.raise (Nat.le_max_left _ (j+3)) (Nat.le_max_left _ (m.at_ (j+2)+1))).settle
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)) ?_
  have after := graphs ha hb cd (bindWord e j d) e'
  rw [after.op test (by simp [allBelowB]),biased_ok g ok,← (f.done _ dx).2.2,← (f.done _ dy).2.2]
  simp only [List.map,Op.eval,here,after.num two]
  simp only [show d < 2 ↔ _ from adjacent_lt (A x) (A y) (f.seen _ sx).2.1,A]

omit hn hn' in
theorem branch_matched {js : Goal} {st on : Seen} {i i' : Nat} {p q r p' q' r' : Flow} (l : m.like st i i' = true)
    (hp : Matched ga gb m cd (.join on) p (m.know 16 true i st) p') (hq : Matched ga gb m cd (.join on) q (m.know 16 false i st) q')
    (hr : Matched ga gb m cd js r on r') : Matched ga gb m cd js (.branch i p q r) st (.branch i' p' q' r') := by
  intro ex k k' e e' s f ends
  have hg := graphs ha hb cd e e'
  simp only [Flow.eval]
  rw [← f.like l]
  split
  · rename_i z; exact hq _ _ _ _ _ s (f.know hg 16 false i z) fun _ _ s f => hr _ _ _ _ _ s f ends
  · rename_i z; exact hp _ _ _ _ _ s (f.know hg 16 true i z) fun _ _ s f => hr _ _ _ _ _ s f ends

theorem loop_matched {js : Goal} {st st1 st2 t : Seen} {h h' : Head} {p q p' q' : Flow} (c : m.heads st h h' = true)
    (o1 : m.both st (ones (m.reach st h.count)) h.i = some st1) (o2 : m.boths h.js st1 = some st2)
    (known : ∀ A B, Fits m (m.visits (h.test+1-h.i) h.i st2) A B → Fits m t A B)
    (hp : Matched ga gb m cd (.turn h.js h'.js) p (m.turn true h t) p') (hq : Matched ga gb m cd js q (m.turn false h t) q') :
    Matched ga gb m cd js (.loop h p q) st (.loop h' p' q') := by
  intro ex k k' e e' s f ends
  simp only [Match.heads,Bool.and_eq_true,decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨⟨hi,hjs,hxs,hcount,hq',out,nd,nd',len,test⟩,has⟩,sc⟩,li⟩,lc⟩ := c
  have look {st : Seen} {e e'} (n i) (h : Fits m st (value ga cd e) (value gb cd e')) :=
    h.visits (graphs ha hb cd e e') n i
  have env (x ys) (le : x ≤ value ga cd e h.count) :
      Fits m st2 (value ga cd (h.env e x ys)) (value gb cd (h'.env e' x ys)) ∧
      value ga cd (h.env e x ys) h.i = x ∧ value ga cd (h.env e x ys) h.count = value ga cd e h.count := by
    obtain ⟨tc,_,_⟩ := f.seen _ sc
    obtain ⟨le',top,node⟩ := both_top o1
    have g := both_ok (a := x) ha hb hn hn' f o1 (within_ones (Nat.le_trans le (f.reach sc).le))
    obtain ⟨g,keep⟩ := carry_ok ha hb hn hn' h.js ys g o2
    unfold Head.env
    rw [hi,hjs]
    refine ⟨g,?_,?_⟩
    · rw [keep _ (by omega),show value ga cd (bindWord e h.i x) h.i = _ from Kernel.den_wvar _ _ _ _ _ (ctx_node ha node)]
      simp [bindWord_eq,put]
    · rw [keep _ (by omega),value_bind hn (by omega)]
  have tested (x ys) (le : x ≤ value ga cd e h.count) :
      value ga cd (h.env e x ys) h.test = if x < value ga cd e h.count then 1 else 0 := by
    obtain ⟨_,vi,vc⟩ := env x ys le
    rw [(graphs ha hb cd (h.env e x ys) (h'.env e' x ys)).op test (below2 li lc)]
    show (if value ga cd (h.env e x ys) h.i < value ga cd (h.env e x ys) h.count then 1 else 0) = _
    rw [vi,vc]
  simp only [Flow.eval]
  refine loop_same s ?_ ?_ hq'.symm (fun x ys K K' lt same s => ?_) fun x ys s le out => ?_
  · rw [hcount]; exact f.has has _ List.mem_cons_self
  · rw [hxs]; exact (map_same fun x hx => f.has has x (List.mem_cons_of_mem _ hx)).symm
  · have g := known _ _ (look (h.test+1-h.i) h.i (env x ys (Nat.le_of_lt lt)).1)
    refine hp _ _ _ _ _ s (g.know (graphs ha hb cd _ _) 4 true h.test ?_) fun e e' s eq => ?_
    · show value ga cd (h.env e x ys) h.test ≠ 0
      rw [tested x ys (Nat.le_of_lt lt),ite_eq_left lt]; decide
    · exact same _ _ s eq
  · obtain ⟨g,vi,vc⟩ := env x ys le
    have g := known _ _ (look (h.test+1-h.i) h.i g)
    refine hq _ _ _ _ _ s ?_ ends
    unfold Match.turn
    cases q : h.quits
    case true => exact g
    obtain rfl := out.resolve_left (by rw [q]; nofun)
    have g := g.know (graphs ha hb cd _ _) 4 false h.test (by
      show value ga cd (h.env e _ ys) h.test = 0
      rw [tested _ ys (Nat.le_refl _),ite_eq_right (Nat.lt_irrefl _)])
    dsimp only
    rw [Bool.and_false,Bool.not_false,Bool.true_and]
    show Fits m (cond (_ && _) _ _) _ _
    cases sd : bit (m.know 4 false h.test t).seen h.i &&
        bit (m.know 4 false h.test t).seen h.count
    · exact g
    · obtain ⟨si,sc⟩ := Bool.and_eq_true_iff.mp sd
      exact g.addSame (g.seen _ si).1 (g.seen _ sc).1 (vi.trans vc.symm)

theorem follow_ok : ∀ (p : Flow), (p.buffered = true → ga.all wordy = true ∧ gb.all wordy = true) → ∀ (pl : Plan) (st : Seen) (b : Flow) (js : Goal) (ex : Extra)
    (k k' : Tail) (e e' : Kernel.Env) (s : Own), follow m js p pl st b = true →
    Fits m st (value ga cd e) (value gb cd e') → js.Met ga gb m cd k k' →
    p.run ga cd ex k e s = b.run gb cd ex k' e' s := by
  have look {st : Seen} {e e'} (n i) (h : Fits m st (value ga cd e) (value gb cd e')) :=
    h.visits (graphs ha hb cd e e') n i
  intro p
  unfold Flow.run
  induction p with
  | read q j p ih =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    unfold follow at h
    dsimp only at h
    cases sk : pl.skip <;> rw [sk] at h
    · simp only [Bool.cond_false] at h
      split at h
      · rename_i q' j' p'
        simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at h
        obtain ⟨⟨⟨rfl,has⟩,eq⟩,s',o,h⟩ := h
        cases beq_iff.mp eq
        simp only [Flow.eval]
        rw [read_map (f.has has)]
        exact ih words _ _ _ _ _ _ _ _ _ _ h (both_ok ha hb hn hn' f o (read_width q)) ends
      · cases h
    · simp only [Bool.cond_true,Option.any_eq_true] at h
      obtain ⟨s',o,h⟩ := h
      simp only [Flow.eval]
      exact ih words _ _ _ _ _ _ _ _ _ _ h (one_ok ha hn f o (read_width q)).1 ends
  | write t x y p ih =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    unfold follow at h
    dsimp only at h
    split at h
    · rename_i t' x' y' p'
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨eq,hx⟩,hy⟩,h⟩ := h
      cases eq_of_beq eq
      simp only [Flow.eval]
      split
      · rfl
      · rw [f.like hx,f.like hy]; exact ih words _ _ _ _ _ _ _ _ _ _ h f ends
    · cases h
  | log d ts p ih =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    unfold follow at h
    dsimp only at h
    split at h
    · rename_i d' ts' p'
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨rfl,rfl⟩,hd⟩,ht⟩,h⟩ := h
      simp only [Flow.eval]
      split
      · rfl
      · rw [map_same (f.has hd),map_same (f.has ht)]; exact ih words _ _ _ _ _ _ _ _ _ _ h f ends
    · cases h
  | require i d p ih =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    have hg := graphs ha hb cd e e'
    unfold follow at h
    dsimp only at h
    cases sk : pl.skip && pl.other.isDone <;> rw [sk] at h
    · simp only [Bool.cond_false] at h
      split at h
      · simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at h
        obtain ⟨rfl,r,ok,h⟩ := h
        rw [remaining_ok hg f ok]
        simp only [Flow.eval]
        split
        · rfl
        · rename_i ne; exact ih words _ _ _ _ _ _ _ _ _ _ h (f.know hg 16 true i ne) ends
      · cases h
    · simp only [Bool.cond_true,Bool.and_eq_true] at h
      simp only [Flow.eval]
      rw [ite_eq_right (f.nonzero hg h.1)]
      exact ih words _ _ _ _ _ _ _ _ _ _ h.2 f ends
  | revert x =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    simp only [follow,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,has⟩ := h
    simp only [Flow.eval]; rw [input_map (f.has has)]
  | choose i p q ihp ihq =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    unfold follow at h
    dsimp only at h
    cases sk : pl.skip && pl.other.isDone <;> rw [sk] at h
    · simp only [Bool.cond_false] at h
      split at h
      · rename_i i' p' q'
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hi,hp⟩,hq⟩ := h
        exact choose_matched ha hb hi (fun _ _ _ _ _ _ => ihp (fun h => words (by simp [Flow.buffered,h])) _ _ _ _ _ _ _ _ _ _ hp)
          (fun _ _ _ _ _ _ => ihq (fun h => words (by simp [Flow.buffered,h])) _ _ _ _ _ _ _ _ _ _ hq) _ _ _ _ _ s f ends
      · simp only [Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨n,fail,rfl,r,ok,h⟩ := h
        have hg := graphs ha hb cd e e'
        rw [remaining_ok hg f ok]
        simp only [Flow.eval,panic_ok hg fail]
        split
        · rfl
        · rename_i ne
          exact ihp (fun h => words (by simp [Flow.buffered,h])) _ _ _ _ _ _ _ _ _ _ h (f.know hg 16 true i ne) ends
      · cases h
    · simp only [Bool.cond_true,Bool.and_eq_true] at h
      simp only [Flow.eval]
      rw [ite_eq_right (f.nonzero (graphs ha hb cd e e') h.1)]
      exact ihp (fun h => words (by simp [Flow.buffered,h])) _ _ _ _ _ _ _ _ _ _ h.2 f ends
  | method p ih =>
    intro words pl st b js ex k k' e e' s h f ends
    unfold follow at h
    split at h
    · simp only [Flow.eval]; exact ih words _ _ _ _ _ _ _ _ _ _ h f ends
    · cases h
  | buffer dyn xs | finish xs | deploy xs =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    simp only [follow,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,has⟩ := h
    simp only [Flow.eval]; rw [map_same (f.has has)]
  | destroys x =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    simp only [follow,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,has⟩ := h
    simp only [Flow.eval]; rw [f.has has x List.mem_cons_self]
  | built base i b xs o p ih =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    unfold follow at h
    dsimp only at h
    split at h
    · obtain ⟨wa,wb⟩ := words rfl
      simp only [Flow.eval]
      exact Pairing.built_ok (Match.law ha hb hn hn' wa wb) _ cd ex s h f
        fun d st e e' s h f => ih (fun _ => ⟨wa,wb⟩) _ _ _ _ {ex with ret := d} _ _ _ _ s h (look _ _ f) ends
    · cases h
  | relay ok =>
    intro words pl st b js ex k k' e e' s h f ends
    simp only [follow,decide_eq_true_eq] at h
    subst h; rfl
  | arg i j p ih =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    unfold follow at h
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true,Option.any_eq_true] at h
      obtain ⟨⟨eq,eq'⟩,s',o,h⟩ := h
      cases beq_iff.mp eq; cases beq_iff.mp eq'
      simp only [Flow.eval]
      exact ih words _ _ _ _ _ _ _ _ _ _ h (both_ok ha hb hn hn' f o (within_word.mpr (loadWord_lt _ _))) ends
    · cases h
  | closed pc xs j p ih =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    unfold follow at h
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at h
      obtain ⟨⟨⟨⟨rfl,rfl⟩,has⟩,eq⟩,s',o,h⟩ := h
      cases beq_iff.mp eq
      simp only [Flow.eval]
      rw [map_same (f.has has)]
      exact recovered_same fun d a lt => ih words _ _ _ _ _ _ _ _ _ _ h (both_ok ha hb hn hn' f o (within_word.mpr lt)) ends
    · cases h
  | ask q x j p ih =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    unfold follow at h
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at h
      obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,hq⟩,hx⟩,eq⟩,s',o,h⟩ := h
      cases beq_iff.mp eq
      simp only [Flow.eval]
      rw [input_map (f.has hx)]
      exact ask_map (f.has hq) fun d a s le => ih words _ _ _ _ _ _ _ _ _ _ h
        (both_ok ha hb hn hn' f o (within_pow (n := 1) (by omega))) ends
    · cases h
  | look q j p ih =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    unfold follow at h
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at h
      obtain ⟨⟨⟨rfl,has⟩,eq⟩,s',o,h⟩ := h
      cases beq_iff.mp eq
      simp only [Flow.eval]
      exact look_map (f.has has) fun n lt => ih words _ _ _ _ _ _ _ _ _ _ h (both_ok ha hb hn hn' f o (within_word.mpr lt)) ends
    · cases h
  | code x off ids p ih =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    unfold follow at h
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at h
      obtain ⟨⟨⟨⟨rfl,eq⟩,eq'⟩,has⟩,s',o,h⟩ := h
      cases beq_iff.mp eq; cases beq_iff.mp eq'
      simp only [Flow.eval]
      rw [← f.has has x (by simp),← f.has has off (by simp),List.length_map]
      congr 1
      funext bs
      exact ih words _ _ _ _ _ _ _ _ _ _ h (assign_ok ha hb hn hn' _ _ (pick_length _ _).symm (pick_word _ _) f o) ends
    · cases h
  | create x salt init j p ih =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    unfold follow at h
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,eq⟩,hx⟩,hs⟩,hi⟩,eq'⟩,s',o,h⟩ := h
      cases beq_iff.mp eq; cases beq_iff.mp eq'
      simp only [Flow.eval]
      have salts : (salt.map m.at_).map (value gb cd e') = salt.map (value ga cd e) := by
        cases salt with
        | none => rfl
        | some x => simp only [Option.map_some]; rw [f.has hs x (by simp)]
      rw [init_map (f.has hi),salts,← f.has hx x (by simp)]
      exact creates_same fun d a s lt => ih words _ _ _ _ _ _ _ _ _ _ h (both_ok ha hb hn hn' f o (within_pow lt)) ends
    · cases h
  | reply off j p ih =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    unfold follow at h
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true,Option.any_eq_true] at h
      obtain ⟨⟨l,eq⟩,s',o,h⟩ := h
      cases beq_iff.mp eq
      simp only [Flow.eval]
      rw [← f.like l]
      split
      · exact ih words _ _ _ _ _ _ _ _ _ _ h (both_ok ha hb hn hn' f o (within_word.mpr (replyAt_lt _ _))) ends
      · rfl
    · cases h
  | alias y j p ih =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    unfold follow at h
    dsimp only at h
    obtain ⟨sy,c⟩ := Bool.and_eq_true_iff.mp h
    clear h
    obtain ⟨ty,wy,_⟩ := f.seen y sy
    have mod := Nat.mod_eq_of_lt wy
    have ry := f.reach sy
    cases sk : pl.skip <;> rw [sk] at c
    · simp only [Bool.cond_false] at c
      split at c
      · simp only [Bool.and_eq_true,Option.any_eq_true] at c
        obtain ⟨⟨l,eq⟩,s',o,h⟩ := c
        cases beq_iff.mp eq
        simp only [Flow.eval]
        rw [← f.like l,mod]
        have g := both_ok (a := value ga cd e y) ha hb hn hn' f o ry
        obtain ⟨le,top,node⟩ := both_top o
        refine ih words _ _ _ _ _ _ _ _ _ _ h (g.addSame (by omega) (by omega) ?_) ends
        rw [value_bind (x := y) hn (by omega),show value ga cd (bindWord e j _) j = _ from
          Kernel.den_wvar _ _ _ _ _ (ctx_node ha node)]
        simp [bindWord_eq,put]
      · cases c
    · simp only [Bool.cond_true,Option.any_eq_true] at c
      obtain ⟨s',o,h⟩ := c
      simp only [Flow.eval]
      rw [mod]
      obtain ⟨g,here,_⟩ := one_ok (a := value ga cd e y) ha hn f o ry
      obtain ⟨tips,top⟩ := one_top o
      have le : _ ≤ j := one_le o
      have g := g.addSame (x := j) (y := y) (by omega) (by omega) (by rw [here,value_bind hn (by omega)])
      refine ih words _ _ _ _ _ _ _ _ _ _ h ?_ ends
      cases ok : bit s'.done y && Nat.beq (m.at_ j) (m.at_ y)
      · exact g
      · obtain ⟨dy,eq⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨_,tip,vy⟩ := g.done y dy
        have eq := beq_iff.mp eq
        exact g.settle (by show j < s'.top; omega) (by rw [eq]; exact tip) (by
          rw [here,eq,← vy,value_bind hn (by omega)])
  | loop h p q ihp ihq =>
    intro words pl st b js ex k k' e e' s c f ends
    have f := look pl.size pl.lo f
    unfold follow at c
    dsimp only at c
    split at c
    · rename_i h' p' q'
      simp only [Bool.and_eq_true,Option.any_eq_true] at c
      obtain ⟨heads,st1,o1,st2,o2,cp,cq⟩ := c
      exact loop_matched ha hb hn hn' heads o1 o2 (fun _ _ h => h) (fun _ _ _ _ _ _ => ihp (fun h => words (by simp [Flow.buffered,h])) _ _ _ _ _ _ _ _ _ _ cp)
        (fun _ _ _ _ _ _ => ihq (fun h => words (by simp [Flow.buffered,h])) _ _ _ _ _ _ _ _ _ _ cq) _ _ _ _ _ s f ends
    · cases c
  | next js' ys =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    unfold follow at h
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨rfl,rfl,rfl,len,len',nd,nd'⟩,has⟩ := h
      simp only [Flow.eval]
      refine ends _ _ s ?_
      rw [map_same (f.has has),map_assign nd (by simpa using len.symm),map_assign nd' (by simp; omega)]
    · cases h
  | pass =>
    intro words pl st b js ex k k' e e' s h f ends
    unfold follow at h
    split at h
    · exact ends _ _ s (f.under h)
    · cases h
  | branch i p q r ihp ihq ihr =>
    intro words pl st b js ex k k' e e' s h f ends
    have f := look pl.size pl.lo f
    unfold follow at h
    dsimp only at h
    cases sk : pl.skip <;> rw [sk] at h
    · simp only [Bool.cond_false] at h
      split at h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨l,hp⟩,hq⟩,hr⟩ := h
        exact branch_matched ha hb l (fun _ _ _ _ _ _ => ihp (fun h => words (by simp [Flow.buffered,h])) _ _ _ _ _ _ _ _ _ _ hp)
          (fun _ _ _ _ _ _ => ihq (fun h => words (by simp [Flow.buffered,h])) _ _ _ _ _ _ _ _ _ _ hq)
          (fun _ _ _ _ _ _ => ihr (fun h => words (by simp [Flow.buffered,h])) _ _ _ _ _ _ _ _ _ _ hr) _ _ _ _ _ s f ends
      · cases h
    · simp only [Bool.cond_true,Option.any_eq_true] at h
      obtain ⟨on,o,h⟩ := h
      exact distance_matched ha hb hn o (fun _ _ _ _ _ _ => ihr (fun h => words (by simp [Flow.buffered,h]))
        _ _ _ _ _ _ _ _ _ _ h) _ _ _ _ _ s f ends

end run

theorem worded_ok {g g' : Nodes} {m : Match} {p : Flow} (ha : CtxOk g m.a) (hb : CtxOk g' m.b) (h : m.worded p = true)
    (some : p.buffered = true) : g.all wordy = true ∧ g'.all wordy = true := by
  simp only [Match.worded,some,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
  exact ⟨allWords_ok ha h.1,allWords_ok hb h.2⟩

/-- What the second entry leaves out changes no run. -/
theorem tidy_eval {a b : Entry} {t : Tidy} (h : tidyOk a b t = true) : b.Same a := by
  intro image args
  simp only [tidyOk,Entry.plain,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ga,na⟩,gb,nb⟩,w⟩,f⟩ := h
  funext cd s
  exact (follow_ok (m := t.paired a b) ⟨ga,rfl⟩ ⟨gb,rfl⟩ na nb _ (worded_ok ⟨ga,rfl⟩ ⟨gb,rfl⟩ w) _ _ _ _ _ _ _ _ _ _ f Fits.start fun _ _ _ _ => rfl).symm

/-- The entry that `fuse` leaves, and one that `tidyOk` accepts for it. -/
theorem fused_same {a b : Entry} (h : b = a.fuse) : b.Same a := by subst h; exact fuse_eval a

theorem tidy_same {a b d : Entry} {t : Tidy} (h : b.Same a) (ok : tidyOk b d t = true) : d.Same a :=
  fun image args => (tidy_eval ok image args).trans (h image args)

/-! ### An arm at a time -/

/-- What `follow` finds of each arm of the choices that `a` starts with, and
    of what is left after the last. -/
def alongside (m : Match) (js : Goal) : Flow → Plan → Seen → Flow → List Bool
  | .choose i p q,pl,st,b =>
    let st := m.visits pl.size pl.lo st
    cond (pl.skip && pl.other.isDone) [m.nonzero st i && follow m js p pl.next st b] <|
    match b with
    | .choose i' p' q' => (m.like st i i' && follow m js p pl.next (m.know 16 true i st) p') ::
        alongside m js q pl.other (m.know 16 false i st) q'
    | .require t d r => [(m.panic q).any fun n => decide (d = panicBytes n) &&
        (m.remaining st pl i t d r).any (follow m js p pl.next (m.know 16 true i st))]
    | _ => [false]
  | p,pl,st,b => [follow m js p pl st b]

theorem alongside_all (m js) : ∀ (p : Flow) pl st b, (alongside m js p pl st b).all id = follow m js p pl st b := by
  intro p
  induction p with
  | choose i p q _ ih =>
    intro pl st b
    cases skip : pl.skip && pl.other.isDone <;> cases b <;> simp [alongside,follow,skip,ih]
  | _ => intros; simp [alongside]

theorem all_drop {l : List Bool} {lo : Nat} (n : Nat) (h : ((l.drop lo).take n).all id = true)
    (rest : (l.drop (lo+n)).all id = true) : (l.drop lo).all id = true := by
  rw [← List.take_append_drop n (l.drop lo),List.all_append,h,List.drop_drop,rest]; rfl

/-- What `m` has of the two graphs is right. A `Match` written out is
    checked for it once, and its arms do not build the tries again. -/
def Match.fits (m : Match) (a b : Entry) : Bool :=
  Kernel.graphOk a.nodes m.a.graph m.a.nodes && Kernel.graphOk b.nodes m.b.graph m.b.nodes &&
  tableOk m.a.table m.a.stop m.a.code 0 0 && tableOk m.b.table m.b.stop m.b.code 0 0 &&
  DAG.named 0 a.nodes && DAG.named 0 b.nodes && m.worded a.body

/-- Check the body once, starting from a shared parameter prefix. -/
def Match.bodyCheck (m : Match) (arity : Nat) (a b : Entry) (t : Tidy) : Bool :=
  let js := List.range arity
  decide (js.map m.at_ = js) &&
    (m.boths js {}).any fun st => follow m (.turn [] []) a.body t.plan st b.body

def tidyBodyOk (arity : Nat) (a b : Entry) (t : Tidy) : Bool :=
  let m := t.paired a b
  m.fits a b && m.bodyCheck arity a b t

/-- What `follow` shows of `p` and `q` in the entries `a` and `b`. -/
def Match.Follows (m : Match) (a b : Entry) (js : Goal) (p : Flow) (st : Seen) (q : Flow) : Prop :=
  CtxOk a.nodes m.a → CtxOk b.nodes m.b → DAG.named 0 a.nodes = true → DAG.named 0 b.nodes = true →
    (p.buffered = true → a.nodes.all wordy = true ∧ b.nodes.all wordy = true) → ∀ cd, Matched a.nodes b.nodes m cd js p st q

/-- A checked parameter prefix and a proof for the body starting there.
    The proof may be assembled from separate branches or intervals. -/
def Match.BodyFollows (m : Match) (arity : Nat) (a b : Entry) : Prop :=
  let js := List.range arity
  js.map m.at_ = js ∧ ∃ st, m.boths js {} = some st ∧ m.Follows a b (.turn [] []) a.body st b.body

/-- The caller supplies the same words to both versions of a procedure.
    No facts about the caller's other slots are needed. -/
theorem tidyBody_eval (a b : Entry) (m : Match) (xs : List Nat)
    (fits : m.fits a b = true) (ok : m.BodyFollows xs.length a b) (words : ∀ x ∈ xs, x < W)
    (e : Kernel.Env) (cd : TxCall) (s : Own) :
    b.body.run b.nodes cd {} (fun _ _ => .halts) (assign e (List.range xs.length) xs) s =
    a.body.run a.nodes cd {} (fun _ _ => .halts) (assign e (List.range xs.length) xs) s := by
  simp only [Match.fits,Bool.and_eq_true] at fits
  obtain ⟨⟨⟨⟨⟨⟨ga,gb⟩,ta⟩,tb⟩,na⟩,nb⟩,w⟩ := fits
  obtain ⟨same,st,params,h⟩ := ok
  have f := assign_ok (m := m) (cd := cd) (e := e) (e' := e)
    ⟨ga,ta⟩ ⟨gb,tb⟩ na nb _ xs (List.length_range) words Fits.start params
  rw [same] at f
  exact (h ⟨ga,ta⟩ ⟨gb,tb⟩ na nb (worded_ok ⟨ga,ta⟩ ⟨gb,tb⟩ w)
    cd _ _ _ _ _ s f fun _ _ _ _ => rfl).symm

def Match.arms (m : Match) (t : Tidy) (a b : Entry) : List Bool := alongside m (.turn [] []) a.body t.plan {} b.body

theorem same_of {a b : Entry} (m : Match) (t : Tidy) (fits : m.fits a b = true)
    (arms : ((m.arms t a b).drop 0).all id = true) : b.Same a := by
  intro image args
  rw [List.drop_zero,Match.arms,alongside_all] at arms
  simp only [Match.fits,Bool.and_eq_true] at fits
  obtain ⟨⟨⟨⟨⟨⟨ga,gb⟩,ta⟩,tb⟩,na⟩,nb⟩,w⟩ := fits
  funext cd s
  exact (follow_ok (m := m) ⟨ga,ta⟩ ⟨gb,tb⟩ na nb _ (worded_ok ⟨ga,ta⟩ ⟨gb,tb⟩ w) _ _ _ _ _ _ _ _ _ _ arms Fits.start fun _ _ _ _ => rfl).symm

/-- info: 'Tarn.Tx.DAG.same_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms same_of

/-- info: 'Tarn.Tx.DAG.tidy_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tidy_eval

end Tarn.Tx.DAG
