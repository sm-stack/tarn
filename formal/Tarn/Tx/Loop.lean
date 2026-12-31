/- A counted loop that carries words. A turn sees the environment from
   before the loop with the index and the carried words bound, so its own
   reads never reach the next turn. Head and back edge agree slot by slot:
   a slot holds what no turn binds, the index, or a carried word. -/
import Tarn.Tx.Control

namespace Tarn.Tx.DAG
open Kernel
open EVM (ofStock From frame)

private local instance : Modulus P := ⟨by decide, by decide⟩

/-- Bind the words a turn starts from. -/
def carry (e : Kernel.Env) : List Nat → List Nat → Kernel.Env
  | [], _ => e
  | j::js, xs => carry (bindWord e j (xs.headD 0 % W)) js xs.tail

/-- Bind the words a turn ends with. -/
def assign (e : Kernel.Env) : List Nat → List Nat → Kernel.Env
  | j::js, x::xs => assign (bindWord e j x) js xs
  | _, _ => e

/-- `n` turns from the words `xs`, then `fin`. The argument that goes down
    is how many turns are left. -/
def iterate (turn : Nat → List Nat → (List Nat → Own → Run) → Own → Run)
    (fin : List Nat → Own → Run) (n : Nat) : Nat → List Nat → Own → Run
  | 0, xs => fin xs
  | r+1, xs => turn (n - min (r+1) n) xs (iterate turn fin n r)

/-- The nodes of a loop: the index and its first value, the test, the next
    index, the count, the carried words and their first values. -/
structure Head where
  i : Nat
  start : Nat
  test : Nat
  up : Nat
  count : Nat
  js : List Nat
  xs : List Nat
  /-- Whether a turn can leave the loop. The first carried word then says so. -/
  quits : Bool := false
  deriving Repr, DecidableEq

def Head.ids (h : Head) := h.i :: h.js

/-- The word that is not zero after a turn that leaves. -/
def Head.flag (h : Head) : Option Nat := cond h.quits h.js.head? none

def Head.left (h : Head) (e : Kernel.Env) : Bool :=
  match h.flag with
  | none => false
  | some f => !Nat.beq (e.word f) 0

/-- What the end of a turn leads to: `out` where it leaves, and else `on`. -/
def Head.back (h : Head) (out on : List Nat → Own → Run) : Tail := fun e =>
  cond (h.left e) (out (h.js.map e.word)) (on (h.js.map e.word))

/-- The environment of turn `m`, and of what follows the last one. -/
def Head.env (h : Head) (e : Kernel.Env) (m : Nat) (ys : List Nat) := carry (bindWord e h.i m) h.js ys

def Head.eval (h : Head) (v : Kernel.Env → Nat → Nat) (body : Tail → Tail) (rest : Tail) : Tail := fun e =>
  iterate (fun m ys k s => body (h.back (fun ys => rest (h.env e m ys)) k) (h.env e m ys) s)
    (fun ys s => rest (h.env e (v e h.count) ys) s) (v e h.count) (v e h.count) (h.xs.map (v e))

theorem Head.left_same {h h' : Head} {e e' : Kernel.Env} (q : h.quits = h'.quits) (js : h.js.map e.word = h'.js.map e'.word) :
    h.left e = h'.left e' := by
  unfold Head.left Head.flag
  rw [q]
  cases h'.quits
  · rfl
  · cases a : h.js <;> cases b : h'.js <;> rw [a,b] at js
    · rfl
    · cases js
    · cases js
    · exact congrArg (fun x => !Nat.beq x 0) (List.cons.inj js).1

/-- Two loops end their turns alike where what follows them is alike. -/
theorem Head.back_same {h h' : Head} {e e' : Kernel.Env} {o o' k k' : List Nat → Own → Run} (q : h.quits = h'.quits)
    (js : h.js.map e.word = h'.js.map e'.word) {s : Own} (ho : h.quits = true → ∀ ys, o ys s = o' ys s) (hk : ∀ ys, k ys s = k' ys s) :
    h.back o k e s = h'.back o' k' e' s := by
  unfold Head.back
  rw [Head.left_same q js,js]
  cases l : h'.left e'
  · exact hk _
  · refine ho ?_ _
    rw [q]
    cases r : h'.quits
    · unfold Head.left Head.flag at l; rw [r] at l; cases l
    · rfl

/-! ### Environments -/

theorem same_carry (e : Kernel.Env) : ∀ js xs, Same js e (carry e js xs)
  | [], _ => .refl _ _
  | j::js, xs => (same_bind e j _).trans (same_carry _ js _)
      (by simp) (fun _ h => List.mem_cons_of_mem _ h)

theorem same_assign (e : Kernel.Env) : ∀ js xs, Same js e (assign e js xs)
  | [], _ => .refl _ _
  | _::_, [] => .refl _ _
  | j::js, x::xs => (same_bind e j _).trans (same_assign _ js _)
      (by simp) (fun _ h => List.mem_cons_of_mem _ h)

theorem Same.word {ids e e'} (h : Same ids e e') {j} (hj : j ∉ ids) : e'.word j = e.word j := by
  obtain ⟨f,rfl,hf⟩ := h
  exact hf j hj

theorem bound_at (e : Kernel.Env) (j a : Nat) : (bindWord e j a).word j = a := by
  simp [bindWord_eq,put]

theorem carried (e : Kernel.Env) : ∀ js xs, js.Nodup → js.length = xs.length →
    ∀ p ∈ js.zip xs, (carry e js xs).word p.1 = p.2 % W
  | [], _, _, _, _, h => by cases h
  | _::_, [], _, l, _, _ => by cases l
  | j::js, x::xs, nd, l, p, h => by
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with rfl | h
    · exact ((same_carry _ js xs).word out).trans (bound_at _ _ _)
    · exact carried _ js xs nd (Nat.succ.inj l) p h

theorem assigned (e : Kernel.Env) : ∀ js xs, js.Nodup → js.length = xs.length →
    ∀ p ∈ js.zip xs, (assign e js xs).word p.1 = p.2
  | [], _, _, _, _, h => by cases h
  | _::_, [], _, l, _, _ => by cases l
  | j::js, x::xs, nd, l, p, h => by
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with rfl | h
    · exact ((same_assign _ js xs).word out).trans (bound_at _ _ _)
    · exact assigned _ js xs nd (Nat.succ.inj l) p h

theorem bind_lt {e : Kernel.Env} (he : Bounded e) (j : Nat) {a} (ha : a < W) :
    Bounded (bindWord e j a) := by
  intro i
  simp only [bindWord_eq,put]
  split <;> first | exact ha | exact he i

theorem carry_lt : ∀ {e : Kernel.Env} js xs, Bounded e → Bounded (carry e js xs)
  | _, [], _, he => he
  | _, j::js, xs, he => carry_lt js _ (bind_lt he j (Nat.mod_lt _ (by decide)))

theorem assign_lt : ∀ {e : Kernel.Env} js xs, Bounded e → (∀ x ∈ xs, x < W) → Bounded (assign e js xs)
  | _, [], _, he, _ => he
  | _, _::_, [], he, _ => he
  | _, j::js, _::xs, he, hx => assign_lt js xs (bind_lt he j (hx _ (List.mem_cons_self ..)))
      fun a h => hx a (List.mem_cons_of_mem _ h)

/-! ### Values that no turn binds -/

def avoids (ids : List Nat) : Kernel.Node → Bool
  | .wvar k | .var k | .pick _ _ k => !elem k ids
  | _ => true

theorem not_mem {k : Nat} : ∀ {ids : List Nat}, (!elem k ids) = true → k ∉ ids
  | [], _ => by simp
  | a::ids, h => by
    unfold elem at h
    split at h
    · contradiction
    · rename_i ne
      intro m
      rcases List.mem_cons.mp m with rfl | m
      · exact ne rfl
      · exact not_mem h m

theorem elem_in {x : Nat} : ∀ {xs : List Nat}, elem x xs = true → x ∈ xs
  | [],h => by cases h
  | y::ys,h => by
    unfold elem at h
    split at h
    · subst x; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (elem_in h)

private theorem sameNode {nd ids e e'} (s : Same ids e e') (h : avoids ids nd = true)
    (cd : Call) (v av) :
    Kernel.evalNode P cd Kernel.noLoops e' v av nd =
      Kernel.evalNode P cd Kernel.noLoops e v av nd := by
  have w {k} (hk : (!elem k ids) = true) := s.word (not_mem hk)
  obtain ⟨f,rfl,_⟩ := s
  cases nd <;> try rfl
  all_goals simp only [avoids] at h
  all_goals have := w h
  all_goals simp_all [Kernel.evalNode]

private theorem before {ids e e'} (s : Same ids e e') (cd : Call) (i : Nat) :
    ∀ (g : Nodes) (n : Nat) v av, (g.take n).all (avoids ids) = true → i < v.length + n →
    nth (Kernel.evalFrom P cd Kernel.noLoops e' g v av).1 i =
    nth (Kernel.evalFrom P cd Kernel.noLoops e g v av).1 i
  | [], _, _, _, _, _ => rfl
  | _::_, 0, v, av, _, lt => by
    rw [Nat.add_zero] at lt
    rw [Kernel.evalFrom_prefix _ _ _ _ _ _ _ _ lt,Kernel.evalFrom_prefix _ _ _ _ _ _ _ _ lt]
  | x::xs, n+1, v, av, h, lt => by
    simp only [List.take_succ_cons,List.all_cons,Bool.and_eq_true] at h
    rw [Kernel.evalFrom, Kernel.evalFrom, sameNode s h.1]
    apply before s cd i xs n _ _ h.2
    simp only [List.length_append,List.length_singleton]
    omega

/-- A node keeps its value when nothing up to it reads a bound word. -/
theorem steady {g : Nodes} {n i ids cd e e'} (h : (g.take n).all (avoids ids) = true) (lt : i < n)
    (s : Same ids e e') : value g cd e' i = value g cd e i :=
  before s cd.toCall i g n [] [] h (by simpa using lt)

/-! ### Values are words -/

/-- Nodes that leave a word whatever words they read. -/
def wordy : Kernel.Node → Bool
  | .num x => Nat.blt x W
  | .op o xs => Nat.beq xs.length o.arity
  | .ite .. | .word _ | .read _ | .wvar _ | .size | .value | .keccak _ | .hash _ _ | .hashOf _ => true
  | _ => false

private theorem nth_lt : ∀ {l : List Nat}, (∀ x ∈ l, x < W) → ∀ i, nth l i < W
  | [], _, _ => Nat.zero_lt_succ _
  | _::_, h, 0 => h _ (List.mem_cons_self ..)
  | _::_, h, i+1 => nth_lt (fun x hx => h x (List.mem_cons_of_mem _ hx)) i

private theorem eval_lt {e : Kernel.Env} (he : Bounded e) (cd : Call) : ∀ (g : Nodes) v av,
    g.all wordy = true → (∀ x ∈ v, x < W) →
    ∀ x ∈ (Kernel.evalFrom P cd Kernel.noLoops e g v av).1, x < W
  | [], _, _, _, hv => hv
  | nd::g, v, av, h, hv => by
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    rw [Kernel.evalFrom]
    refine eval_lt he cd g _ _ h2 fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact hv x hx
    · rw [List.mem_singleton.mp hx]
      have pos : 0 < W := by decide
      cases nd <;> simp only [wordy] at h1 <;> try contradiction
      · simp only [Kernel.evalNode]
        split <;> exact nth_lt hv _
      · exact cd.word_lt _
      · exact cd.word_lt _
      · exact Nat.mod_lt _ pos
      · exact Nat.mod_lt _ pos
      · exact Nat.mod_lt _ pos
      · exact Nat.mod_lt _ pos
      · exact Nat.blt_eq.mp h1
      · refine Tarn.Op.eval_lt _ (by simpa using h1) fun y hy => ?_
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
        exact nth_lt hv i
      · exact he _
      · exact Nat.mod_lt _ pos

theorem value_lt {g : Nodes} {e : Kernel.Env} (h : g.all wordy = true) (he : Bounded e) (cd : TxCall) (i : Nat) :
    value g cd e i < W :=
  nth_lt (eval_lt he cd.toCall g [] [] h (by simp)) i

/-! ### Stack slots -/

/-- A residue may keep a looser upper bound at the next head. The graph
    names the residue, while the stack keeps the unreduced representative. -/
def residue (g : Nodes) (w : Witness) (p : Nat × Nat) : Tag → Tag → Bool
  | .val i bound, .val j limit =>
    decide (p.2 < g.length ∧ i = w.atN p.2 ∧ j = w.atN p.1 ∧ bound ≤ limit ∧
      (bare w.low).node j = some (.wvar p.1))
  | _,_ => false

/-- Slot `b` after `js` take the values of nodes `ys`, from slot `a`. The
    nodes below `n` read none of the words bound in between. -/
def slot (g : Nodes) (w : Witness) (n : Nat) (js ys : List Nat) (a b : Tag) : Bool :=
  (match a with
    | .lit _ | .word _ => decide (b = a)
    | .is r | .val r _ => decide (b = a) && Nat.blt r n
    | _ => false) ||
  (js.zip ys).any fun p => residue g w p a b || (decide (b = .is (w.atN p.1)) &&
    decide ((bare w.low).node (w.atN p.1) = some (.wvar p.1)) && operands g w [a] [p.2])

def slots (g : Nodes) (w : Witness) (n : Nat) (js ys : List Nat) : List Tag → List Tag → Bool
  | [], [] => true
  | a::as, b::bs => slot g w n js ys a b && slots g w n js ys as bs
  | _, _ => false

theorem slots_ok {g w n js ys ids cd e e'} (v : Valid g w) (he : Bounded e) (he' : Bounded e')
    (free : (w.low.take n).all (avoids ids) = true) (s : Same ids e e')
    (named : ∀ p ∈ js.zip ys, e'.word p.1 = value g cd e p.2) :
    ∀ {as bs st}, slots g w n js ys as bs = true → Stack w.low cd e as st → Stack w.low cd e' bs st
  | [], [], st, _, h => by cases st <;> first | trivial | contradiction
  | [], _::_, _, h, _ => by cases h
  | _::_, [], _, h, _ => by cases h
  | a::as, b::bs, st, h, hs => by
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨x,r,rfl,hx,ht⟩ := rel_cons hs
    refine ⟨?_,slots_ok v he he' free s named h2 ht⟩
    rcases Bool.or_eq_true_iff.mp h1 with h | h
    · split at h
      · cases of_decide_eq_true h
        exact hx
      · cases of_decide_eq_true h
        exact hx
      · obtain ⟨eq,lt⟩ := Bool.and_eq_true_iff.mp h
        cases of_decide_eq_true eq
        exact ⟨hx.1.trans (steady free (Nat.blt_eq.mp lt) s).symm,hx.2⟩
      · obtain ⟨eq,lt⟩ := Bool.and_eq_true_iff.mp h
        cases of_decide_eq_true eq
        exact ⟨hx.1.trans (steady free (Nat.blt_eq.mp lt) s).symm,hx.2⟩
      · contradiction
    · obtain ⟨p,mem,h⟩ := List.any_eq_true.mp h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · unfold residue at h
        split at h <;> try contradiction
        obtain ⟨lt,rfl,rfl,le,node⟩ := of_decide_eq_true h
        refine ⟨hx.1.trans ?_,Nat.le_trans hx.2 le⟩
        rw [Kernel.den_wvar _ _ _ _ _ (ctx_node v.low node),named p mem]
        exact v.refines cd e p.2 he lt
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨rfl,node⟩,ok⟩ := h
      have one : Stack w.low cd e [a] [x] := ⟨hx,trivial⟩
      obtain ⟨rest,eq,_⟩ := pop v ok he one
      have val : x = value g cd e p.2 := (List.cons.inj eq).1
      have here : value w.low cd e' (w.atN p.1) = x := by
        rw [val,← named p mem]
        exact Kernel.den_wvar _ _ _ _ _ (ctx_node v.low node)
      refine ⟨here.symm,?_⟩
      rw [val,← named p mem]
      exact he' _

/-! ### Memory -/

/-- `t` is a word that no turn changes: it is made of nodes below `n`. -/
def lasting (n : Nat) : Tag → Bool
  | .lit _ | .word _ => true
  | .is r | .val r _ => Nat.blt r n
  | _ => false

/-- What a head knows of memory, `new`: each way there has it, as `old`, and
    says it of words that no turn binds. -/
def keeps (n : Nat) (new old : List Seg) : Bool := memSub new old && new.all fun s => lasting n s.tag

theorem keeps_again {g : Nodes} {n new old ids cd e e' mem} (h : keeps n new old = true)
    (free : (g.take n).all (avoids ids) = true) (s : Same ids e e') (hm : Holding g cd e new mem) :
    Holding g cd e' new mem := by
  obtain ⟨sub,all⟩ := Bool.and_eq_true_iff.mp h
  have whole : ∀ {ws : List Seg}, ws.all (fun s => lasting n s.tag) = true → (∀ s ∈ ws, ∃ off, s.place = .lit off) → remember (lasting n) ws = ws := by
    intro ws all at_
    induction ws with
    | nil => rfl
    | cons s ws ih =>
      obtain ⟨one,all⟩ := Bool.and_eq_true_iff.mp all
      obtain ⟨off,place⟩ := at_ s (List.mem_cons_self ..)
      simp only [remember,place,one,Bool.cond_true]
      rw [ih all fun s h => at_ s (List.mem_cons_of_mem _ h)]
  have at_ : ∀ s ∈ new, ∃ off, s.place = .lit off := fun s hs => by
    have := allSub_mem new sub s hs
    unfold segSub at this
    split at this
    · rename_i off hp
      exact ⟨off,hp⟩
    · cases this
  rw [← whole all at_]
  refine remember_ok (fun t x ok hx => ?_) hm
  cases t <;> simp only [lasting] at ok <;> try contradiction
  · exact hx
  · exact ⟨hx.1.trans (steady free (Nat.blt_eq.mp ok) s).symm,hx.2⟩
  · exact ⟨hx.1.trans (steady free (Nat.blt_eq.mp ok) s).symm,hx.2⟩
  · exact hx

theorem keeps_ok {g : Nodes} {n new old ids cd e e' mem} (h : keeps n new old = true)
    (free : (g.take n).all (avoids ids) = true) (s : Same ids e e') (hm : Holding g cd e old mem) :
    Holding g cd e' new mem :=
  keeps_again h free s (memOk_sub (Bool.and_eq_true_iff.mp h).1 hm)

/-! ### The rule -/

/-- The head with the next index in place of the index: how a turn ends. -/
def turned (w : Witness) (h : Head) (s : CState) : CState :=
  {s with tags := s.tags.map fun t => if t = .is (w.atN h.i) then .is (w.atN h.up) else t}

/-- What a loop asks beside its spans. `body` is what a turn binds. -/
def headOk (g : Nodes) (w : Witness) (h : Head) (body : List Nat) (s t : CState) : Bool :=
  let ids := h.ids ++ body
  let n := (w.low.takeWhile (avoids ids)).length
  let one := ((Kernel.nodeAt g h.up).bind fun | .op .add [_,u] => some u | _ => none).getD 0
  decide (t.pc = s.pc ∧ h.ids.Nodup ∧ h.js.length = h.xs.length) && keeps n t.mem s.mem &&
  h.ids.all (fun j => decide (Kernel.nodeAt g j = some (.wvar j))) &&
  !elem h.i body &&
  decide (Kernel.nodeAt g h.start = some (.num 0) ∧ Kernel.nodeAt g one = some (.num 1) ∧
    Kernel.nodeAt g h.up = some (.op .add [h.i,one]) ∧ Kernel.nodeAt g h.test = some (.op .lt [h.i,h.count])) &&
  allBelowB h.up [h.i,one] && allBelowB h.test [h.i,h.count] && Nat.blt h.test g.length &&
  g.all wordy && (g.take (h.count+1)).all (avoids ids) &&
  slots g w n h.ids (h.start :: h.xs) s.tags t.tags &&
  slots g w n h.ids (h.up :: h.js) (turned w h t).tags t.tags


theorem taken {α} (p : α → Bool) : ∀ xs : List α, (xs.take (xs.takeWhile p).length).all p = true
  | [] => rfl
  | x::xs => by
    rw [List.takeWhile_cons]
    split
    · rename_i hx
      simp only [List.length_cons,List.take_succ_cons,List.all_cons,hx,taken p xs,Bool.and_self]
    · rfl

theorem diag {p : Nat × Nat} : ∀ {l : List Nat}, p ∈ l.zip l → p.1 = p.2 ∧ p.1 ∈ l
  | _::_, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨rfl,List.mem_cons_self ..⟩
    · exact ⟨(diag h).1,List.mem_cons_of_mem _ (diag h).2⟩

theorem zip_map {f : Nat → Nat} {j} : ∀ {l : List Nat}, j ∈ l → (j,f j) ∈ l.zip (l.map f)
  | _::_, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (zip_map h)

theorem add_one {m : Nat} (h : m+1 < W) : Tarn.Op.add.eval [m,1] = m+1 := Nat.mod_eq_of_lt h

/-- State `b`, right after a loop, says nothing of what a turn binds but for the
    words `js` that it carries: a turn that leaves comes to it too. -/
def unbound (w : Witness) (js ids : List Nat) (b : CState) : Bool :=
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
    · exact ⟨hx.1.trans (steady free (Nat.blt_eq.mp a) s).symm,hx.2⟩
    · exact hx

private theorem unbound_ok {w : Witness} {js ids b cd e e' m} (h : unbound w js ids b = true)
    (s : Same (ids.filter (!elem · js)) e e') (hm : At w.low cd e b m) : At w.low cd e' b m := by
  obtain ⟨tags,mem⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨hm.1,lasting_stack (taken _ _) s tags hm.2.1,keeps_again mem (taken _ _) s hm.2.2⟩

/-- `turn` and `last` are what the checks of the two sides give, `test`
    what the check from the head to the branch gives. `R` is what is known of
    the return buffer at the head: a turn may leave another one. A turn goes
    back to the head or, where it leaves, on to `b`. -/
theorem loop_framed {inv} {g w code cd} {ex : Extra} {h : Head} {ids s t back a b z} {body : Tail → Tail} {rest : Tail}
    {R : List Nat → Prop} (v : Valid g w) (ok : headOk g w h ids s t = true) (eq : back = turned w h t)
    (test : ∀ d (z : Kernel.Env → Prop) k,
      Framed inv w.low code cd {ex with ret := d} a (fun e => z e ∧ value g cd e h.test ≠ 0) k →
      Framed inv w.low code cd {ex with ret := d} b (fun e => z e ∧ value g cd e h.test = 0) k →
      Framed inv w.low code cd {ex with ret := d} t z k)
    (turn : ∀ d, R d → ∀ z', (∀ e, z' e → Reach h.ids z e) → ∀ k, (∀ d, R d → Framed inv w.low code cd {ex with ret := d} back (fun e => Reach ids z' e ∧ h.left e = false) k) →
      (unbound w h.js ids b = true → ∀ d, R d → Framed inv w.low code cd {ex with ret := d} b (fun e => Reach ids z' e ∧ h.left e = true) k) →
      Framed inv w.low code cd {ex with ret := d} a z' (body k))
    (last : ∀ d, R d → Framed inv w.low code cd {ex with ret := d} b (Reach h.ids z) rest) (first : R ex.ret) :
    Framed inv w.low code cd ex s z (h.eval (value g cd) body rest) := by
  subst eq
  simp only [headOk,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨tt,nd,len⟩,known⟩,vars⟩,out⟩,nstart,none',nup,ntest⟩,bup⟩,btest⟩,_⟩,sm⟩,free⟩,enter⟩,again⟩ := ok
  intro e own m hz he hm hi
  obtain ⟨ni,njs⟩ := List.nodup_cons.mp nd
  have low := taken (avoids (h.ids ++ ids)) w.low
  have node {j} (hj : j ∈ h.ids) (e') : value g cd e' j = e'.word j :=
    Kernel.den_wvar _ _ _ _ _ (of_decide_eq_true (List.all_eq_true.mp vars j hj))
  have envSame (m ys) : Same h.ids e (h.env e m ys) :=
    (same_bind e h.i m).trans (same_carry _ h.js ys) (by simp [Head.ids]) (fun _ h => List.mem_cons_of_mem _ h)
  have envLt {m} (hm : m < W) (ys) : Bounded (h.env e m ys) := carry_lt _ _ (bind_lt he _ hm)
  have index (m ys) : (h.env e m ys).word h.i = m :=
    ((same_carry _ h.js ys).word ni).trans (bound_at _ _ _)
  let N := value g cd e h.count
  have hN : N < W := value_lt sm he cd _
  have count (m ys) : value g cd (h.env e m ys) h.count = N := by
    refine steady free (Nat.lt_succ_self _) ((envSame m ys).trans (.refl [] _) ?_ (by simp))
    exact fun j hj => List.mem_append_left _ hj
  have testAt (m ys) : value g cd (h.env e m ys) h.test = if m < N then 1 else 0 := by
    rw [show value g cd (h.env e m ys) h.test = _ from
      Kernel.den_op _ _ _ _ _ ntest (allBelowB_sound _ btest)]
    show Tarn.Op.lt.eval [value g cd (h.env e m ys) h.i,value g cd (h.env e m ys) h.count] = _
    rw [count,node (by simp [Head.ids]),index]
    rfl
  let T : Nat → List Nat → (List Nat → Own → Run) → Own → Run :=
    fun m ys k => body (h.back (fun ys => rest (h.env e m ys)) k) (h.env e m ys)
  let F : List Nat → Own → Run := fun ys => rest (h.env e N ys)
  have main : ∀ r, r ≤ N → ∀ ys d, R d → Framed inv w.low code cd {ex with ret := d} t
      (fun e' => e' = h.env e (N - min r N) ys) (fun _ => iterate T F N r ys) := by
    intro r
    induction r with
    | zero =>
      intro _ ys d hd
      refine test d _ _ ?_ ?_
      · rintro e' s' m' ⟨rfl,ne⟩ he' hm' hi'
        exact absurd (by rw [testAt]; simp) ne
      · rintro e' s' m' ⟨rfl,_⟩ he' hm' hi'
        rw [Nat.zero_min,Nat.sub_zero] at he' hm' ⊢
        exact last d hd _ _ _ ⟨e,hz,envSame N ys⟩ he' hm' hi'
    | succ r ih =>
      intro le ys d hd
      have cur : N - min (r+1) N = N - (r+1) := by rw [Nat.min_eq_left le]
      have nxt : N - min r N = N - (r+1) + 1 := by rw [Nat.min_eq_left (by omega)]; omega
      refine test d _ _ ?_ ?_
      · rintro e' s' m' ⟨rfl,_⟩ he' hm' hi'
        refine turn d hd (fun x => x = h.env e (N - min (r+1) N) ys) (fun _ hx => ⟨e,hz,hx ▸ envSame _ ys⟩) _ ?_ ?_ _ _ _ rfl he' hm' hi'
        rotate_left
        · rintro free' d1 hd1 e1 s1 m1 ⟨⟨_,rfl,same⟩,gone⟩ h1 hm1 hi1
          show From _ _ _ ((cond (h.left e1) _ _ : Own → Run) s1)
          rw [gone]
          generalize N - min (r+1) N = M at same cur ⊢
          have iAt : e1.word h.i = M := by rw [same.word (not_mem out)]; exact index _ _
          have e1Same : Same (h.ids ++ ids) e e1 :=
            (envSame _ ys).trans same (fun j hj => List.mem_append_left _ hj) (fun j hj => List.mem_append_right _ hj)
          -- The words as `rest` has them, for those of the turn itself.
          have there : Same (ids.filter (!elem · h.js)) e1 (h.env e M (h.js.map e1.word)) := by
            obtain ⟨f,eq,_⟩ := e1Same.symm.trans ((envSame M (h.js.map e1.word)).trans (.refl [] _)
              (fun j hj => List.mem_append_left ids hj) (by simp)) (fun _ h => h) (fun _ h => h)
            refine ⟨f,eq,fun j hj => ?_⟩
            rw [show f j = (h.env e M (h.js.map e1.word)).word j from (congrArg (fun x : Kernel.Env => x.word j) eq).symm]
            by_cases i : j = h.i
            · subst i; rw [iAt]; exact index _ _
            by_cases js : j ∈ h.js
            · exact (carried (bindWord e h.i M) h.js (h.js.map e1.word) njs (by simp) (j,e1.word j) (zip_map js)).trans (Nat.mod_eq_of_lt (h1 _))
            · have no : j ∉ h.ids := fun m => (List.mem_cons.mp m).elim i js
              have no' : j ∉ ids := fun m => hj (List.mem_filter.mpr ⟨m,by
                cases k : elem j h.js
                · rfl
                · exact absurd (elem_in k) js⟩)
              exact ((envSame _ _).word no).trans (((same.word no').trans ((envSame _ ys).word no)).symm)
          exact last d1 hd1 _ s1 m1 ⟨e,hz,envSame _ _⟩ (envLt (by omega) _) (unbound_ok free' there hm1) hi1
        rintro d1 hd1 e1 s1 m1 ⟨⟨_,rfl,same⟩,stays⟩ h1 hm1 hi1
        show From _ _ _ ((cond (h.left e1) _ _ : Own → Run) s1)
        rw [stays]
        refine ih (by omega) (h.js.map e1.word) d1 hd1 _ _ m1 rfl (envLt (by omega) _) ?_ hi1
        have all : Same (h.ids ++ ids) e1 (h.env e (N - min r N) (h.js.map e1.word)) := by
          refine (same.symm.trans (envSame _ ys).symm (zs := h.ids ++ ids) ?_ ?_).trans (envSame _ _) ?_ ?_
          all_goals intro j hj
          all_goals simp only [List.mem_append] at *
          all_goals simp only [hj,true_or,or_true]
        refine ⟨?_,?_,?_⟩
        · exact hm1.1
        · refine slots_ok v h1 (envLt (by omega) _) low all ?_ again hm1.2.1
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · rw [index,nxt,show value g cd e1 h.up = _ from Kernel.den_op _ _ _ _ _ nup (allBelowB_sound _ bup)]
            show _ = Tarn.Op.add.eval [value g cd e1 h.i,value g cd e1 _]
            rw [node (by simp [Head.ids]),show value g cd e1 _ = 1 from Kernel.den_num _ _ _ _ _ none',
              same.word (not_mem out),index,cur]
            exact (add_one (by omega)).symm
          · obtain ⟨eq,mem⟩ := diag hp
            have := carried (bindWord e h.i (N - min r N)) h.js (h.js.map e1.word) njs (by simp)
              (p.1,e1.word p.1) (zip_map mem)
            rw [← eq,node (List.mem_cons_of_mem _ mem)]
            exact this.trans (Nat.mod_eq_of_lt (h1 _))
        · exact keeps_again known low all hm1.2.2
      · rintro e' s' m' ⟨rfl,eq⟩ he' hm' hi'
        rw [testAt,ite_eq_left (by omega)] at eq
        contradiction
  have start := main N (Nat.le_refl _) (h.xs.map (value g cd e)) ex.ret first

  rw [Nat.min_self,Nat.sub_self] at start
  refine start _ _ m rfl (envLt (by decide) _) ⟨?_,?_,?_⟩ hi
  · exact hm.1.trans tt.symm
  · refine slots_ok v he (envLt (by decide) _) low
      ((envSame 0 _).trans (.refl [] _) (fun j hj => List.mem_append_left _ hj) (by simp)) ?_ enter hm.2.1
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (index _ _).trans (Kernel.den_num _ _ _ _ _ nstart).symm
    · have mem : (p.1,value g cd e p.2) ∈ h.js.zip (h.xs.map (value g cd e)) := by
        rw [List.zip_map_right]
        exact List.mem_map.mpr ⟨p,hp,rfl⟩
      refine (carried _ h.js _ njs (by simpa using len) _ mem).trans (Nat.mod_eq_of_lt (value_lt sm he cd _))
  · exact keeps_ok known low ((envSame 0 _).trans (.refl [] _) (fun j hj => List.mem_append_left _ hj) (by simp)) hm.2.2

theorem loop_ok {g w code cd} {ex : Extra} {h : Head} {ids s t back a b z} {body : Tail → Tail} {rest : Tail}
    {R : List Nat → Prop} (v : Valid g w) (ok : headOk g w h ids s t = true) (eq : back = turned w h t)
    (test : ∀ d (z : Kernel.Env → Prop) k,
      Resume w.low code cd {ex with ret := d} a (fun e => z e ∧ value g cd e h.test ≠ 0) k →
      Resume w.low code cd {ex with ret := d} b (fun e => z e ∧ value g cd e h.test = 0) k →
      Resume w.low code cd {ex with ret := d} t z k)
    (turn : ∀ d, R d → ∀ z', (∀ e, z' e → Reach h.ids z e) → ∀ k, (∀ d, R d → Resume w.low code cd {ex with ret := d} back (fun e => Reach ids z' e ∧ h.left e = false) k) →
      (unbound w h.js ids b = true → ∀ d, R d → Resume w.low code cd {ex with ret := d} b (fun e => Reach ids z' e ∧ h.left e = true) k) →
      Resume w.low code cd {ex with ret := d} a z' (body k))
    (last : ∀ d, R d → Resume w.low code cd {ex with ret := d} b (Reach h.ids z) rest) (first : R ex.ret) :
    Resume w.low code cd ex s z (h.eval (value g cd) body rest) := by
  intro e own m hz he hm
  refine loop_framed (a := a) (inv := fun _ => True) (R := R) v ok eq ?_ ?_
    (fun d hd => (last d hd).framed _) first e own m hz he hm trivial
  · exact fun d y k a b => (test d y k (fun e o m h l s => a e o m h l s trivial)
      (fun e o m h l s => b e o m h l s trivial)).framed _
  · exact fun d hd y hy k back off => (turn d hd y hy k
      (fun d h e o m z l s => back d h e o m z l s trivial)
      (fun u d h e o m z l s => off u d h e o m z l s trivial)).framed _

/-! ### A copy of the head test at the foot of a turn

The original test branches to the body and falls through to the exit. At
the foot, the same test branches to the same body. The exit follows one test and is
reached by a jump from the other. Compare the two tests on the actual stack before
renaming the carried words, so this also works inside an open buffer. -/

private theorem after_step {cd code m m' r} (h : EVM.step cd code m = .next m')
    (run : From cd code m r) : From cd code m' r := by
  cases r <;> rw [From] at run ⊢ <;> obtain ⟨fuel,hf⟩ := run <;> cases fuel
  all_goals simp [EVM.segment,h] at hf
  all_goals exact ⟨_,hf⟩

/-- The zero side of a loop test can fall into the exit or jump there.
    The two tests need not put that jump on the same side of the body. -/
def loopExit (code : List Nat) (pc : Nat) : Nat :=
  match opcode code pc with
  | some (.push d,j) =>
    if opcode code j = some (.jump,j+1) ∧ isDest code d = true then d else pc
  | _ => pc

theorem loopExit_ok {code pc st mem cd own out} {ex : Extra} :
    From cd (ex.full code) (frame ⟨pc,st,mem⟩ own ex.ret) out ↔
    From cd (ex.full code) (frame ⟨loopExit code pc,st,mem⟩ own ex.ret) out := by
  unfold loopExit
  split <;> try rfl
  rename_i d j hd
  split <;> try rfl
  rename_i ok
  obtain ⟨hj,dest⟩ := ok
  simp only [opcode_eq] at hd hj
  have push : EVM.step cd (ex.full code) (frame ⟨pc,st,mem⟩ own ex.ret) =
      .next (frame ⟨j,d :: st,mem⟩ own ex.ret) := step_next (i := .push d) (ex.fetch hd) rfl
  have jump : EVM.step cd (ex.full code) (frame ⟨j,d :: st,mem⟩ own ex.ret) =
      .next (frame ⟨d,st,mem⟩ own ex.ret) :=
    step_next (i := .jump) (ex.fetch hj) (by simp [execI,ex.dest dest])
  exact ⟨fun run => after_step jump (after_step push run), fun run => onward push (onward jump run)⟩

/-- Keep the body at its destination and follow the exit jump, if any. -/
def loopFork (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (i : Nat) : Option (CState × CState) :=
  (fork g w code s i).map fun (a,b) => (a,{b with pc := loopExit code b.pc})

theorem loopFork_framed {inv} {g w code cd ex s i a b k} {z : Kernel.Env → Prop} (v : Valid g w)
    (h : loopFork g w code s i = some (a,b))
    (ha : Framed inv w.low code cd ex a (fun e => z e ∧ value g cd e i ≠ 0) k)
    (hb : Framed inv w.low code cd ex b (fun e => z e ∧ value g cd e i = 0) k) :
    Framed inv w.low code cd ex s z k := by
  obtain ⟨⟨a',b'⟩,hf,eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  refine fork_framed v hf ha ?_
  rintro e own ⟨pc,st,mem⟩ hz he ⟨rfl,hs,hm⟩ hi
  exact loopExit_ok.mpr (hb e own ⟨_,st,mem⟩ hz he ⟨rfl,hs,hm⟩ hi)

theorem loopFork_to {g w code cd ex s i a b k} {z : Kernel.Env → Prop} (v : Valid g w)
    (h : loopFork g w code s i = some (a,b))
    (ha : Resume w.low code cd ex a (fun e => z e ∧ value g cd e i ≠ 0) k)
    (hb : Resume w.low code cd ex b (fun e => z e ∧ value g cd e i = 0) k) :
    Resume w.low code cd ex s z k :=
  fun e o m hz he hm => loopFork_framed v h (ha.framed (fun _ => True)) (hb.framed _) e o m hz he hm True.intro

/-- A test reads a literal or a stack word, keeping the frame intact. -/
private def testArg (c : Ctx) (ts : List Tag) (x : Nat) : EVM.Instr → Bool
  | .push n => exactIs P c (.lit n) x
  | .dup j => (nth? ts (j-1)).any fun t => exactIs P c t x
  | _ => false

private theorem testArg_ok {g code cd e own mem ret pc q op ts st x out} (hc : CtxOk g (bare g))
    (dec : EVM.fetch code pc = some (op,q)) (ok : testArg (bare g) ts x op = true)
    (stack : Stack g cd e ts st) (run : From cd code (frame ⟨pc,st,mem⟩ own ret) out) :
    value g cd e x < W ∧ From cd code (frame ⟨q,value g cd e x :: st,mem⟩ own ret) out := by
  unfold testArg at ok
  split at ok
  · rename_i n
    have hn := exactIs_sound hc (cd := cd.toCall) (L := Kernel.noLoops) (env := e) (μ := P) (t := .lit n) (v := n) rfl ok
    rw [show value g cd e x = n from hn.1.symm]
    exact ⟨hn.2,after_step (step_next (i := .push n) dec rfl) run⟩
  · rename_i j
    simp only [Option.any_eq_true] at ok
    obtain ⟨t,ht,ha⟩ := ok
    obtain ⟨a,at_,tag⟩ := rel_nth? _ _ _ _ stack ht
    rw [show value g cd e x = a from (exactIs_sound hc tag ha).1.symm]
    exact ⟨(exactIs_sound hc tag ha).2,after_step (step_next (i := .dup j) dec (by simp [execI,dupN,at_])) run⟩
  · contradiction

private def foot (c : Ctx) (code : List Nat) (pc head body r : Nat) (ts : List Tag) : Bool :=
  match c.node r, opcode code (head+1) with
  | some (.op .lt [x,y]), some (a,p) =>
    match opcode code p, opcode code (p+2) with
    | some (b,q),some (.push target,k) =>
      decide (x < r ∧ y < r ∧ opcode code head = some (.jumpdest,head+1) ∧
        q = p+1 ∧ opcode code (p+1) = some (.lt,p+2) ∧
        target = body ∧ opcode code k = some (.jumpi,k+1) ∧ isDest code body = true ∧
        opcode code pc = some (.jumpi,pc+1) ∧ loopExit code (pc+1) = loopExit code (k+1)) &&
      testArg c ts y a && testArg c (.is y :: ts) x b
    | _,_ => false
  | _,_ => false

private theorem foot_ok {g code cd e own mem pc head body r ts st out} {ex : Extra} (hc : CtxOk g (bare g))
    (ok : foot (bare g) code pc head body r ts = true) (stack : Stack g cd e ts st)
    (run : From cd (ex.full code) (frame ⟨head,st,mem⟩ own ex.ret) out) :
    From cd (ex.full code) (frame ⟨pc,body :: value g cd e r :: st,mem⟩ own ex.ret) out := by
  unfold foot at ok
  split at ok <;> try contradiction
  rename_i x y a p node ha
  split at ok <;> try contradiction
  rename_i b q target k hb ht
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨lx,ly,h0,step,lt,same,hk,dest,hp,land⟩,ay⟩,bx⟩ := ok
  subst q target
  simp only [opcode_eq] at ha ht h0 hb lt hk hp
  have start : From cd (ex.full code) (frame ⟨head+1,st,mem⟩ own ex.ret) out :=
    after_step (step_next (i := .jumpdest) (ex.fetch h0) rfl) run
  obtain ⟨small,one⟩ := testArg_ok hc (ex.fetch ha) ay stack start
  obtain ⟨_,two⟩ := testArg_ok (st := value g cd e y :: st) (cd := cd) (e := e) hc (ex.fetch hb) bx ⟨⟨rfl,small⟩,stack⟩ one
  have den := Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc node) (⟨lx,ly,trivial⟩ : allBelow _ [_,_])
  have test : From cd (ex.full code) (frame ⟨p+2,value g cd e r :: st,mem⟩ own ex.ret) out :=
    after_step (step_next (i := .lt) (ex.fetch lt) (by rw [show value g cd e r = _ from den]; rfl)) two
  have jump : From cd (ex.full code) (frame ⟨k,body :: value g cd e r :: st,mem⟩ own ex.ret) out :=
    after_step (step_next (i := .push body) (ex.fetch ht) rfl) test
  by_cases zero : value g cd e r = 0
  · have end_ : From cd (ex.full code) (frame ⟨k+1,st,mem⟩ own ex.ret) out :=
      after_step (step_next (i := .jumpi) (ex.fetch hk) (by simp [execI,zero])) jump
    refine onward (m' := frame ⟨pc+1,st,mem⟩ own ex.ret) (step_next (i := .jumpi) (ex.fetch hp) (by simp [execI,zero])) ?_
    apply loopExit_ok.mpr
    rw [land]
    exact loopExit_ok.mp end_
  · have next : From cd (ex.full code) (frame ⟨body,st,mem⟩ own ex.ret) out :=
      after_step (step_next (i := .jumpi) (ex.fetch hk) (by simp [execI,zero,ex.dest dest])) jump
    exact onward (step_next (i := .jumpi) (ex.fetch hp) (by simp [execI,zero,ex.dest dest])) next

/-- The stack on reaching the head, by a jump or by testing at the foot. -/
def backStack (w : Witness) (code : List Nat) (s t : CState) : Option (List Tag) :=
  match s.tags with
  | .lit d :: ts =>
    if opcode code s.pc = some (ofStock .jump,s.pc+1) ∧ isDest code d = true ∧ t.pc = d then some ts
    else match ts with
      | .is r :: rest => if foot (bare w.low) code s.pc t.pc d r rest then some rest else none
      | _ => none
  | _ => none

theorem backStack_ok {g w code cd e own m s t ts out} {ex : Extra} (v : Valid g w)
    (ok : backStack w code s t = some ts) (hm : At w.low cd e s m)
    (next : ∀ st, Stack w.low cd e ts st → From cd (ex.full code) (frame ⟨t.pc,st,m.mem⟩ own ex.ret) out) :
    From cd (ex.full code) (frame m own ex.ret) out := by
  unfold backStack at ok
  split at ok <;> try contradiction
  rename_i d tags eq
  have stack := hm.2.1
  rw [eq] at stack
  obtain ⟨x,r,hx,tag,hs⟩ := rel_cons stack
  change x = d at tag
  subst x
  split at ok
  · rename_i test
    obtain ⟨dec,dest,tt⟩ := test
    cases ok
    rw [opcode_eq] at dec
    refine onward ?_ (next r hs)
    exact step_next (hm.1.symm ▸ ex.fetch dec) (by simp [execI,hx,ex.dest dest,tt])
  split at ok <;> try contradiction
  rename_i i rest
  split at ok <;> try contradiction
  rename_i check
  cases ok
  obtain ⟨x',st,hr,tag',hs'⟩ := rel_cons hs
  have val : x' = value w.low cd e i := tag'.1
  have run := foot_ok v.low check hs' (next st hs')
  rwa [← val,← hr,← hx,← hm.1] at run

/-- Each carried slot of the head takes its next value. -/
def ends (g : Nodes) (w : Witness) (code : List Nat) (s t : CState) (js ys : List Nat) : Bool :=
  decide (js.Nodup ∧ js.length = ys.length) && (backStack w code s t).any fun ts =>
    g.all wordy && keeps (w.low.takeWhile (avoids js)).length t.mem s.mem &&
    slots g w (w.low.takeWhile (avoids js)).length js ys ts t.tags

theorem ends_names {g w code s t js ys} (h : ends g w code s t js ys = true) : js.Nodup ∧ js.length = ys.length :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

/-- What follows starts from the words that the turn ends with. -/
theorem ends_framed {inv} {g w code cd} {ex : Extra} {s t js ys z k} (v : Valid g w)
    (h : ends g w code s t js ys = true) (next : Framed inv w.low code cd ex t (fun e' => ∃ e, z e ∧ Bounded e ∧ e' = assign e js (ys.map (value g cd e))) k) :
    Framed inv w.low code cd ex s z fun e => k (assign e js (ys.map (value g cd e))) := by
  intro e own m hz he hm hi
  simp only [ends,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at h
  obtain ⟨⟨nd,len⟩,ts,back,⟨words,known⟩,ok⟩ := h
  refine backStack_ok v back hm (fun r hs => ?_)
  have same := same_assign e js (ys.map (value g cd e))
  have lt : Bounded (assign e js (ys.map (value g cd e))) := assign_lt _ _ he fun x hx => by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact value_lt words he cd y
  refine next _ own ⟨t.pc,r,m.mem⟩ ⟨e,hz,he,rfl⟩ lt ⟨rfl,?_,keeps_ok known (taken _ _) same hm.2.2⟩ hi
  refine slots_ok v he lt (taken _ _) same (fun p hp => ?_) ok hs
  refine assigned e js _ nd (by simpa using len) (p.1,value g cd e p.2) ?_
  rw [List.zip_map_right]
  exact List.mem_map.mpr ⟨p,hp,rfl⟩

theorem ends_at {g w code cd} {ex : Extra} {s t js ys z k} (v : Valid g w)
    (h : ends g w code s t js ys = true) (next : Resume w.low code cd ex t (fun e' => ∃ e, z e ∧ Bounded e ∧ e' = assign e js (ys.map (value g cd e))) k) :
    Resume w.low code cd ex s z fun e => k (assign e js (ys.map (value g cd e))) :=
  fun e o m hz he hm => ends_framed v h (next.framed (fun _ => True)) e o m hz he hm True.intro

theorem ends_ok {g w code cd} {ex : Extra} {s t js ys z k} (v : Valid g w)
    (h : ends g w code s t js ys = true) (next : Resume w.low code cd ex t (Reach js z) k) :
    Resume w.low code cd ex s z fun e => k (assign e js (ys.map (value g cd e))) :=
  ends_at v h (next.mono fun _ ⟨e,hz,_,eq⟩ => ⟨e,hz,eq ▸ same_assign e js _⟩)

end Tarn.Tx.DAG
