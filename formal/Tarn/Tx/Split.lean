/- An entry whose methods lie in several codes. The router has the table of
   the source. The arm of a method either is that of the source or sends the
   whole call on to a facet (`sends`), and the facet has the source's arm in a
   table of its own.

   - `takes_ok`: a facet does, for its selectors, what the source does, and
     tells of a revert with no data (Marking).
   - `split_ok`: so the router and its facets are a bundle of the source
     (`RunsBundle` in Bundle).

   What both check is a pass over two tables arm by arm, as `alikes` in Asking
   is. Proofs and what they are about, in no statement. -/
import Tarn.Tx.Moved
import Tarn.Tx.Immutable
import Tarn.Tx.Link

namespace Tarn.Tx.DAG
open Kernel
open EVM (Runs RunsBundle)
open _root_.Tarn.Tx.DAG.Asking

namespace Split
variable {g g' : Nodes} {c : Ctx} {cd : TxCall} {ex : Extra} {e : Kernel.Env} {s : Own}

/-! ### The call that is sent on -/

/-- What the router does with the reply of a facet. One byte returned says that
    the facet reverted with no data, and a failure without data that it halted.
    Any other reply goes on as it is. -/
def passed (own : Own) : Reply → Run
  | .failed d => if d.length % W = 0 then (if W - 1 + 32 ≤ d.length then .reverts [] else .halts) else .reverts (replyBytes d)
  | .ok d st added => if d.length % W = 1 then .reverts [] else output (replyBytes d) (own.afterCall st added)

theorem passed_fails (own : Own) (d : List Nat) : (passed own (.failed d)).Fails := by
  simp only [passed]
  repeat' split
  all_goals trivial

theorem passed_nil (own : Own) : passed own (.failed []) = .halts := rfl

theorem passed_failed (own : Own) {d : List Nat} (some_ : d ≠ []) (short : d.length < W) (bytes : ∀ b ∈ d, b < 256) :
    passed own (.failed d) = .reverts d := by
  have pos := List.length_pos_iff.mpr some_
  simp only [passed]
  rw [ite_eq_right (by rw [Nat.mod_eq_of_lt short]; omega),replyBytes_same short bytes]

private def word (c : Ctx) (x : Nat) : Bool := decide (c.node x = some (.wvar x))

private def op (c : Ctx) (o : Tarn.Op) (x a : Nat) (v : Nat) : Bool := match c.node x with
  | some (.op p [a',b]) => decide (p = o ∧ a' = a ∧ Asking.number c b = some v) && Nat.blt a x && Nat.blt b x
  | _ => false

/-- The account that the steps send the whole call to, where that is all they
    do with it. -/
def sends (c : Ctx) : Flow → Option Nat
  | .method p => sends c p
  | .ask (.delegate a g) (.whole n) st (.read .retSize z (.choose st' (.choose one (.revert (.words [])) (.relay true))
      (.choose z' (.relay false) (.reply far _ (.revert (.words [])))))) =>
    cond (decide (st' = st ∧ z' = z ∧ c.node n = some .size ∧ Asking.number c g = some (W-1) ∧ Asking.number c far = some (W-1)) &&
      word c st && word c z && Nat.blt st z && op c .eq one z 1) (Asking.number c a) none
  | _ => none

private theorem word_ok (hc : CtxOk g c) {x v} (h : word c x = true) : value g cd (bindWord e x v) x = v := by
  rw [show value g cd (bindWord e x v) x = _ from Kernel.den_wvar _ _ _ _ _ (ctx_node hc (of_decide_eq_true h))]
  simp [bindWord_eq,_root_.Tarn.Tx.put]

private theorem op_ok (hc : CtxOk g c) {o x a v} (h : op c o x a v = true) : value g cd e x = o.eval [value g cd e a,v] := by
  unfold op at h
  split at h
  · rename_i p a' b eq
    simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.blt_eq] at h
    obtain ⟨⟨⟨rfl,rfl,num⟩,la⟩,lb⟩ := h
    refine (Kernel.den_op _ _ _ _ _ (ctx_node hc eq) ⟨la,lb,trivial⟩).trans ?_
    show p.eval [value g cd e a',value g cd e b] = _
    rw [Asking.number_ok hc num]
  · cases h

private theorem cond_some {α : Type} {b : Bool} {x : Option α} {y : α} (h : cond b x none = some y) : b = true ∧ x = some y := by
  cases b
  · cases h
  · exact ⟨rfl,h⟩

private theorem any_some {α : Type} {x : Option α} {p : α → Bool} (h : x.any p = true) : ∃ y, x = some y ∧ p y = true := by
  cases x with
  | none => cases h
  | some y => exact ⟨y,rfl,h⟩

private theorem look_same {s : Nat} {a : Flow} {rs : List (Nat × Flow)} : ((s,a)::rs).lookup s = some a := by
  rw [List.lookup,beq_iff_eq.mpr rfl]

private theorem look_next {s t : Nat} {a : Flow} {rs : List (Nat × Flow)} (h : s ≠ t) : ((t,a)::rs).lookup s = rs.lookup s := by
  rw [List.lookup,beq_eq_false_iff_ne.mpr h]

private theorem forward_eval (hc : CtxOk g c) (small : cd.size < W) {t : Tail} {addr a gas n st z one far j : Nat}
    (hs : c.node n = some .size) (hg : Asking.number c gas = some (W-1)) (hf : Asking.number c far = some (W-1))
    (ws : word c st = true) (wz : word c z = true) (lt : st < z) (test : op c .eq one z 1 = true) (ha : Asking.number c a = some addr) :
    (Flow.ask (.delegate a gas) (.whole n) st (.read .retSize z (.choose st (.choose one (.revert (.words [])) (.relay true))
      (.choose z (.relay false) (.reply far j (.revert (.words []))))))).eval
        (value g cd) cd ex t e s = .ask (.delegate addr (W-1) (bytesAt cd.data 0 cd.size)) s (passed s) := by
  have es : value g cd e n = cd.size := (Kernel.den_size _ _ _ _ _ (ctx_node hc hs)).trans (Nat.mod_eq_of_lt small)
  have later (e : Kernel.Env) (v x : Nat) : value g cd (bindWord (bindWord e st v) z x) st = v := by
    rw [show value g cd _ st = _ from Kernel.den_wvar _ _ _ _ _ (ctx_node hc (of_decide_eq_true ws))]
    simp [bindWord_eq,_root_.Tarn.Tx.put,Nat.ne_of_lt lt]
  simp only [Flow.eval,Ask.eval,Input.bytes]
  rw [Asking.number_ok hc ha,Asking.number_ok hc hg,es]
  refine congrArg _ (funext fun r => ?_)
  cases r with
  | ok d st' added =>
    refine (ite_eq_right (fun h => absurd ((later ..).symm.trans h) (by decide))).trans ?_
    have is : value g cd (bindWord (bindWord e st 1) z (d.length % W)) one = if d.length % W = 1 then 1 else 0 := by
      rw [op_ok hc test,word_ok hc wz]; rfl
    simp only [passed]
    by_cases q : d.length % W = 1
    · rw [ite_eq_left q] at is ⊢
      exact ite_eq_right (fun h => absurd (is.symm.trans h) (by decide))
    · rw [ite_eq_right q] at is ⊢
      exact ite_eq_left is
  | failed d =>
    refine (ite_eq_left (later ..)).trans ?_
    have is : value g cd (bindWord (bindWord e st 0) z (d.length % W)) z = d.length % W := word_ok hc wz
    simp only [passed]
    by_cases q : d.length % W = 0
    · rw [ite_eq_left q]
      refine (ite_eq_left (is.trans q)).trans ?_
      exact ite_congr (congrArg (· + 32 ≤ d.length) (Asking.number_ok hc hf)) (fun _ => rfl) fun _ => rfl
    · rw [ite_eq_right q]
      exact ite_eq_right fun h => q (is.symm.trans h)

theorem sends_eval (hc : CtxOk g c) (small : cd.size < W) {t : Tail} {addr : Nat} : ∀ {p : Flow}, sends c p = some addr →
    p.eval (value g cd) cd ex t e s = .ask (.delegate addr (W-1) (bytesAt cd.data 0 cd.size)) s (passed s) := by
  intro p h
  induction p with
  | method p ih => exact ih h
  | ask q x st p _ =>
    unfold sends at h
    split at h
    · contradiction
    · rename_i eq
      cases eq
      obtain ⟨ok,num⟩ := cond_some h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨⟨rfl,rfl,size,gas,far⟩,ws⟩,wz⟩,lt⟩,test⟩ := ok
      exact forward_eval hc small size gas far ws wz (Nat.blt_eq.mp lt) test num
    · cases h
  | _ => cases h

/-! ### The table of a facet -/

/-- The selectors that node `x` asks for: one, or those of both sides of an
    `or`. Methods that do the same share an arm behind such a test. -/
def asks (c : Ctx) (k : Nat) : Nat → Nat → Option (List Nat)
  | 0,x => (tests .eq c k x).map ([·])
  | n+1,x => match c.node x with
    | some (.op .or [a,b]) => cond (Nat.blt a x && Nat.blt b x)
        ((asks c k n a).bind fun s => (asks c k n b).map (s ++ ·)) none
    | _ => (tests .eq c k x).map ([·])

/-- `rows` for a table that a split has: ways of at most `n` tests, of at most
    `most` + 1 selectors each, with the arm of a test beside each of them. A
    test against a pivot has the selectors below it on one side and the others
    on the other one, and what no side has reverts. -/
def shares (c : Ctx) (k most : Nat) : Nat → Flow → Option (List (Nat × Flow) × Flow)
  | n,.method p => shares c k most n p
  | n+1,.choose i a p => match asks c k most i with
    | some s => (shares c k most n p).map fun (rs,q) => (s.map (·,a) ++ rs,q)
    | none => (tests .lt c k i).bind fun v => (shares c k most n a).bind fun (rs,q) => (shares c k most n p).bind fun (rs',q') =>
        cond (rs.all (Nat.blt ·.1 v) && rs'.all (Nat.ble v ·.1) && decide (q = fails) && decide (q' = fails)) (some (rs ++ rs',fails)) none
  | _+1,.require i [] p => (asks c k most i).map fun s => (s.map (·,p),fails)
  | 0,p => some ([],p)
  | _,_ => none

private theorem asks_ok (hc : CtxOk g c) {k} : ∀ (n : Nat) {x ss}, asks c k n x = some ss →
    (value g cd e x = 0 ↔ value g cd e k ∉ ss) := by
  have one {x ss} (h : (tests .eq c k x).map ([·]) = some ss) : value g cd e x = 0 ↔ value g cd e k ∉ ss := by
    obtain ⟨v,t,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [eq_test hc t,List.mem_singleton]
  intro n
  induction n with
  | zero => intro x ss h; exact one h
  | succ n ih =>
    intro x ss h
    unfold asks at h
    split at h
    · rename_i a b eq
      obtain ⟨lt,h⟩ := cond_some h
      simp only [Bool.and_eq_true,Nat.blt_eq] at lt
      obtain ⟨s,ha,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s',hb,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [show value g cd e x = _ from Kernel.den_op _ _ _ _ _ (ctx_node hc eq) ⟨lt.1,lt.2,trivial⟩]
      show value g cd e a ||| value g cd e b = 0 ↔ _
      rw [Nat.or_eq_zero_iff,ih ha,ih hb,List.mem_append,not_or]
    · exact one h

private theorem look_all {s : Nat} {a : Flow} {rs : List (Nat × Flow)} : ∀ {ss : List Nat}, s ∈ ss → (ss.map (·,a) ++ rs).lookup s = some a
  | [],h => by cases h
  | x::ss,h => by
    by_cases eq : s = x
    · subst eq; exact look_same
    · exact (look_next eq).trans (look_all ((List.mem_cons.mp h).resolve_left eq))

private theorem look_none {s : Nat} {a : Flow} {rs : List (Nat × Flow)} : ∀ {ss : List Nat}, s ∉ ss → (ss.map (·,a) ++ rs).lookup s = rs.lookup s
  | [],_ => rfl
  | x::_,h => (look_next fun (eq : s = x) => h (eq ▸ List.mem_cons_self)).trans (look_none fun m => h (List.mem_cons_of_mem _ m))

private theorem look_out {s : Nat} : ∀ {rs : List (Nat × Flow)}, (∀ x ∈ rs, s ≠ x.1) → rs.lookup s = none
  | [],_ => rfl
  | x::_,h => (look_next (h x List.mem_cons_self)).trans (look_out fun y m => h y (List.mem_cons_of_mem _ m))

/-- What such a table does: the first arm with the selector. -/
theorem shares_eval (hc : CtxOk g c) {k most : Nat} {t : Tail} : ∀ (p : Flow) (n : Nat) {rs q}, shares c k most n p = some (rs,q) →
    p.eval (value g cd) cd ex t e s = ((rs.lookup (value g cd e k)).getD q).eval (value g cd) cd ex t e s := by
  intro p
  induction p with
  | method p ih => intro n rs q h; unfold shares at h; exact ih n h
  | choose i a b iha ih =>
    intro n rs q h
    cases n with
    | zero => cases h; rfl
    | succ n =>
      unfold shares at h
      simp only [Flow.eval]
      split at h
      · rename_i ss t
        obtain ⟨⟨rs',q'⟩,h,eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        by_cases z : value g cd e i = 0
        · rw [ite_eq_left z,ih n h,look_none ((asks_ok hc _ t).mp z)]
        · rw [ite_eq_right z,look_all (Decidable.byContradiction fun no => z ((asks_ok hc _ t).mpr no))]
          rfl
      · obtain ⟨v,t,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨low,q₁⟩,ha,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨high,q₂⟩,hb,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨sides,h⟩ := cond_some h
        cases h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at sides
        obtain ⟨⟨⟨below,above⟩,rfl⟩,rfl⟩ := sides
        rw [List.lookup_append]
        by_cases z : value g cd e i = 0
        · rw [ite_eq_left z,ih n hb,look_out (rs := low) fun x m eq =>
            absurd (eq ▸ (lt_test hc t).mp z) (Nat.not_le.mpr (Nat.blt_eq.mp (List.all_eq_true.mp below x m))),Option.none_or]
        · rw [ite_eq_right z,iha n ha,look_out (rs := high) fun x m eq =>
            z ((lt_test hc t).mpr (Nat.le_trans (Nat.ble_eq.mp (List.all_eq_true.mp above x m)) (Nat.le_of_eq eq.symm))),Option.or_none]
  | require i d p _ =>
    intro n rs q h
    cases n with
    | zero => cases d <;> cases h <;> rfl
    | succ n =>
      cases d with
      | cons => cases h
      | nil =>
        unfold shares at h
        obtain ⟨ss,t,h⟩ := Option.map_eq_some_iff.mp h
        cases h
        simp only [Flow.eval]
        rw [show ss.map (·,p) = ss.map (·,p) ++ [] from (List.append_nil _).symm]
        by_cases z : value g cd e i = 0
        · rw [ite_eq_left z,look_none ((asks_ok hc _ t).mp z)]
          rfl
        · rw [ite_eq_right z,look_all (Decidable.byContradiction fun no => z ((asks_ok hc _ t).mpr no))]
          rfl
  | _ =>
    intro n rs q h
    cases n with
    | zero => cases h; rfl
    | succ n => cases h

/-- What an entry does where `receive` does not run. -/
def table : Bool → Flow → Option Flow
  | false,p | true,.choose _ _ p => some p
  | _,_ => none

private abbrev halts : Tail := fun _ _ => .halts

/-- For a call with the selector `s`, the code does what the table of the
    source does, and tells of a revert with no data. The router's code has `base` bytes
    before its `n` immutable words, and without any the account can hold another
    code. -/
def Takes (a : Entry) (first : Bool) (key : Nat) (image : List Nat) (base n : Nat) (code : List Nat) (s : Nat) : Prop :=
  ∀ p, table first a.body = some p → ∀ (cd : TxCall) (pre : Own) (front args : List Nat), front ≠ [] → front.length = base →
    (n ≠ 0 → cd.chain.codeAt (cd.self % 2^160) = front ++ args) → value a.nodes cd Kernel.noEnv key = s →
    let r := p.eval (value a.nodes cd) cd ⟨[],image,args⟩ halts Kernel.noEnv pre
    Fine r ∧ ∃ r', Runs cd pre code r' ∧ r.Told r'

/-- What the generator says of the table of the source, of `methods` methods,
    and of that of a facet, which has the selectors `takes` in `arms` arms: the
    node of the selector in each, and the nodes up to those. -/
structure Held where
  methods : Nat
  arms : Nat
  key : Nat
  key' : Nat
  takes : List Nat
  front : Moves

/-- Each arm of a table beside the one of the source, `rs`, by its selector. -/
def beside (rs : List (Nat × Flow)) : List (Nat × Flow) → Option (List (Nat × Flow × Flow))
  | [] => some []
  | (s,b)::more => (rs.lookup s).bind fun a => (beside rs more).map ((s,a,b)::·)

def Held.pairs (o : Held) (m : Match) (p p' : Flow) : Option (List (Nat × Flow × Flow)) :=
  cond (o.front.ok m && o.front.like o.key o.key')
    ((rows m.a o.key o.methods p).bind fun (rs,_) => (shares m.b o.key' o.takes.length o.arms p').bind fun (rs',_) =>
      cond (decide (rs'.map (·.1) = o.takes)) (beside rs rs') none) none

/-- The arm of a facet is that of the source, with the immutable words read
    from the router. -/
def carries (m : Match) (base n : Nat) (f : Moves) (x : Flow × Flow) : Bool :=
  f.ok m && x.1.hands true && x.2.hands true && f.covers false (x.1.splice .pass) && x.1.tame && x.2.free &&
    decide ((Tidying.Flow.map f.at_ (x.1.splice .pass)).swap (ofRouter m.b f base n) = x.2.splice .pass)

/-- The arms from the `lo`th on. -/
def carried (m : Match) (base n : Nat) (xs : List (Nat × Flow × Flow)) (lo : Nat) (fs : List Moves) : Bool :=
  fs.zipIdx.all fun (f,i) => (xs[lo+i]?).any (carries m base n f ·.2)

/-- The first `k` arms are. -/
def Carried (m : Match) (base n : Nat) (xs : List (Nat × Flow × Flow)) (k : Nat) : Prop :=
  ∀ i, i < k → ∀ x, xs[i]? = some x → ∃ f, carries m base n f x.2 = true

theorem carried_none {m base n xs} : Carried m base n xs 0 := fun _ no => by cases no

theorem carried_more {m base n xs lo fs k} (before : Carried m base n xs lo) (more : carried m base n xs lo fs = true)
    (size : lo + fs.length = k) : Carried m base n xs k := by
  intro i lt x eq
  by_cases low : i < lo
  · exact before i low x eq
  · have lt' : i-lo < fs.length := by omega
    have := List.all_eq_true.mp more (fs[i-lo],i-lo) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt'))
    simp only [show lo+(i-lo) = i by omega,eq,Option.any_some] at this
    exact ⟨_,this⟩

private theorem carries_eval {m : Match} (ha : CtxOk g m.a) (hb : CtxOk g' m.b) {f : Moves} {x : Flow × Flow} {front args image : List Nat} {n : Nat}
    (h : carries m front.length n f x = true) (own : n ≠ 0 → cd.chain.codeAt (cd.self % 2^160) = front ++ args) (code : front ≠ []) (t t' : Tail) :
    x.1.eval (value g cd) cd ⟨[],image,args⟩ t Kernel.noEnv s = x.2.eval (value g' cd) cd ⟨[],[],[]⟩ t' Kernel.noEnv s := by
  simp only [carries,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ok,ends⟩,ends'⟩,covers⟩,_⟩,free⟩,eq⟩ := h
  rw [← x.2.free_eval image args [] t' free,
    show x.1.eval _ cd ⟨[],image,args⟩ t = _ from (splice_eval _ cd .pass t x.1 _ ends).symm,
    show x.2.eval _ cd ⟨[],image,args⟩ t' = _ from (splice_eval _ cd .pass t' x.2 _ ends').symm,← eq]
  exact swapped_eval ha hb ok (ofRouter_swaps hb own code) _ false [] t t' covers (fun no => by cases no) _ _ s fun _ _ _ => rfl

private theorem beside_ok {rs : List (Nat × Flow)} {s : Nat} : ∀ {rs' xs}, beside rs rs' = some xs → s ∈ rs'.map (·.1) →
    ∃ a b, rs.lookup s = some a ∧ rs'.lookup s = some b ∧ (s,a,b) ∈ xs
  | [],_,_,mem => by cases mem
  | (s',b)::more,xs,h,mem => by
    obtain ⟨a,look,h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys,h2,rfl⟩ := Option.map_eq_some_iff.mp h1
    by_cases eq : s = s'
    · subst eq
      exact ⟨a,b,look,look_same,List.mem_cons_self⟩
    · have mem : s ∈ more.map (·.1) := by
        rcases List.mem_cons.mp mem with h | h
        · exact absurd h eq
        · exact h
      obtain ⟨a',b',l,l',mem⟩ := beside_ok h2 mem
      exact ⟨a',b',l,(look_next eq).trans l',List.mem_cons_of_mem _ mem⟩

/-- A facet's code, proved as a contract of its own and marked, takes its
    selectors from the router. -/
theorem takes_ok {m : Match} {a b : Entry} {first : Bool} {o : Held} {p : Flow} {src : Tx (List Nat)} {image code : List Nat} {base n k hi lo : Nat}
    (ha : CtxOk a.nodes m.a) (hb : CtxOk b.nodes m.b) (body : table first a.body = some p)
    (pairs : (o.pairs m p b.body).any (·.length.ble k) = true) (arms : Carried m base n ((o.pairs m p b.body).getD []) k)
    (is : src = b.run) (runs : ∀ cd pre, Runs cd pre code (src cd pre)) (ok : EVM.marks code 0 0 = true)
    (size : code.length = 256*hi+lo) (small : hi < 256 ∧ lo < 256) (room : 256*hi+lo+10 < 65536) :
    ∀ s ∈ o.takes, Takes a first o.key image base n (EVM.mark hi lo code 0 0) s := by
  subst is
  intro s mem p' body' cd pre front args some_ len own key
  cases body.symm.trans body'
  subst len
  obtain ⟨xs,h,len⟩ : ∃ xs, o.pairs m p b.body = some xs ∧ xs.length.ble k = true := by
    cases h : o.pairs m p b.body with
    | none => rw [h] at pairs; cases pairs
    | some xs => rw [h] at pairs; exact ⟨xs,rfl,pairs⟩
  rw [h,Option.getD_some] at arms
  obtain ⟨front_,h⟩ := cond_some h
  obtain ⟨fine,like⟩ := Bool.and_eq_true_iff.mp front_
  obtain ⟨⟨rs,q⟩,r,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨rs',q'⟩,r',h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sel,h⟩ := cond_some h
  obtain ⟨x,y,look,look',mem⟩ := beside_ok h (of_decide_eq_true sel ▸ mem)
  obtain ⟨i,lt,eq⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨f,good⟩ := arms i (Nat.lt_of_lt_of_le lt (Nat.ble_eq.mp len)) _ (eq ▸ List.getElem?_eq_getElem lt)
  have now := (agree_values (cd := cd) ha hb fine (e := Kernel.noEnv) (e' := Kernel.noEnv) fun _ _ _ => rfl).like like
  have one : p.eval (value a.nodes cd) cd ⟨[],image,args⟩ halts Kernel.noEnv pre = b.run cd pre := by
    rw [rows_eval ha p _ r,key,look]
    unfold Entry.run Entry.runWith Flow.run
    rw [shares_eval hb b.body _ r',← now,key,look']
    exact carries_eval ha hb good own some_ _ _
  have tame : x.tame = true := by
    simp only [carries,Bool.and_eq_true] at good
    exact good.1.1.2
  have fine : Fine (p.eval (value a.nodes cd) cd ⟨[],image,args⟩ halts Kernel.noEnv pre) := by
    rw [rows_eval ha p _ r,key,look]
    exact x.fine _ halts tame (fun _ _ => trivial) _ _
  exact ⟨fine,EVM.Runs.mark ok size small room (one ▸ runs cd pre)⟩

/-! ### The table of the router -/

/-- A facet at the account `to.1` takes the selectors `to.2`. -/
structure Ready (cd : TxCall) (a : Entry) (first : Bool) (key : Nat) (image : List Nat) (base n : Nat) (to : Nat × List Nat) : Prop where
  plain : Precompile.ofAddr to.1 = none
  some_ : cd.chain.codeAt to.1 ≠ []
  takes : ∀ s ∈ to.2, Takes a first key image base n (cd.chain.codeAt to.1) s

/-- Whether the arm for the selector `s` is that of the source, whose nodes
    stand where `f` says, or sends the call to a facet that takes it. -/
def keeps (m : Match) (to : List (Nat × List Nat)) (f : Option Moves) (x : Nat × Flow × Flow) : Bool := match f with
  | some f => same m f x.2
  | none => (sends m.b x.2.2).any fun addr => to.any fun t => Nat.beq t.1 addr && t.2.any (Nat.beq x.1)

/-- The arms from the `lo`th on. -/
def kept (m : Match) (to : List (Nat × List Nat)) (xs : List (Nat × Flow × Flow)) (lo : Nat) (fs : List (Option Moves)) : Bool :=
  fs.zipIdx.all fun (f,i) => (xs[lo+i]?).any (keeps m to f)

/-- The first `k` arms are. -/
def Kept (m : Match) (to : List (Nat × List Nat)) (xs : List (Nat × Flow × Flow)) (k : Nat) : Prop :=
  ∀ i, i < k → ∀ x, xs[i]? = some x → ∃ f, keeps m to f x = true

theorem kept_none {m to xs} : Kept m to xs 0 := fun _ no => by cases no

theorem kept_more {m to xs lo fs k} (before : Kept m to xs lo) (more : kept m to xs lo fs = true)
    (size : lo + fs.length = k) : Kept m to xs k := by
  intro i lt x eq
  by_cases low : i < lo
  · exact before i low x eq
  · have lt' : i-lo < fs.length := by omega
    have := List.all_eq_true.mp more (fs[i-lo],i-lo) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt'))
    simp only [show lo+(i-lo) = i by omega,eq,Option.any_some] at this
    exact ⟨_,this⟩

private theorem beside_none {rs : List (Nat × Flow)} {s : Nat} (no : rs.lookup s = none) : ∀ {rs' xs}, beside rs rs' = some xs →
    rs'.lookup s = none
  | [],_,_ => rfl
  | (s',b)::more,xs,h => by
    obtain ⟨a,look,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys,h,_⟩ := Option.map_eq_some_iff.mp h
    have ne : s ≠ s' := fun eq => by rw [eq,look] at no; cases no
    exact (look_next ne).trans (beside_none no h)

private theorem look_mem {rs : List (Nat × Flow)} {s : Nat} {a : Flow} : rs.lookup s = some a → ∃ x ∈ rs, x.1 = s := by
  induction rs with
  | nil => intro h; cases h
  | cons x rs ih =>
    intro h
    by_cases eq : s = x.1
    · exact ⟨x,List.mem_cons_self,eq.symm⟩
    · obtain ⟨y,mem,is⟩ := ih ((look_next eq).symm.trans h)
      exact ⟨y,List.mem_cons_of_mem _ mem,is⟩

/-- `beside` where both tables have the same selectors, in any order. -/
def abreast (rs rs' : List (Nat × Flow)) : Option (List (Nat × Flow × Flow)) :=
  cond (rs.all fun x => rs'.any fun y => Nat.beq x.1 y.1) (beside rs rs') none

private theorem abreast_ok {s : Nat} {rs rs' xs} (h : abreast rs rs' = some xs) :
    (rs.lookup s = none ∧ rs'.lookup s = none) ∨ ∃ a b, rs.lookup s = some a ∧ rs'.lookup s = some b ∧ (s,a,b) ∈ xs := by
  obtain ⟨all,h⟩ := cond_some h
  cases l : rs.lookup s with
  | none => exact .inl ⟨rfl,beside_none l h⟩
  | some a =>
    obtain ⟨x,mem,rfl⟩ := look_mem l
    obtain ⟨y,mem,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp all x mem)
    obtain ⟨a',b,l',look,mem⟩ := beside_ok (s := x.1) h (List.mem_map.mpr ⟨y,mem,(Nat.eq_of_beq_eq_true eq).symm⟩)
    exact .inr ⟨a',b,l.symm.trans l',look,mem⟩

/-- What the generator says of the tables of the source, of `methods` methods,
    and of the router, of `arms` arms. `door` is where the nodes of `receive`
    stand, if the source has it, and `miss` where those of the fallback do. -/
structure Routed where
  methods : Nat
  arms : Nat
  key : Nat
  key' : Nat
  front : Moves
  door : Option Moves
  miss : Moves

def Routed.pairs (o : Routed) (m : Match) (p p' : Flow) : Option (List (Nat × Flow × Flow)) :=
  let table (p p' : Flow) := (rows m.a o.key o.methods p).bind fun (rs,q) => (shares m.b o.key' o.methods o.arms p').bind fun (rs',q') =>
    cond (same m o.miss (q,q')) (abreast rs rs') none
  cond (o.front.ok m && o.front.like o.key o.key') (match o.door with
    | none => table p p'
    | some f => match p,p' with
      | .choose i a b,.choose i' a' b' => cond (o.front.like i i' && same m f (a,a')) (table b b') none
      | _,_ => none) none

/-- The router's code and the facets that it sends calls to are a bundle of
    the source. -/
theorem split_ok {m : Match} {a b : Entry} {o : Routed} {to : List (Nat × List Nat)} {k n : Nat} {image front args : List Nat} {pre : Own}
    (ha : CtxOk a.nodes m.a) (hb : CtxOk b.nodes m.b)
    (pairs : (o.pairs m a.body b.body).any (·.length.ble k) = true) (arms : Kept m to ((o.pairs m a.body b.body).getD []) k)
    (real : cd.Padded) (some_ : front ≠ []) (own : n ≠ 0 → cd.chain.codeAt (cd.self % 2^160) = front ++ args)
    (ready : ∀ t ∈ to, Ready cd a o.door.isSome o.key image front.length n t)
    (runs : Runs cd pre (front ++ args) (b.runWith image args cd pre)) :
    RunsBundle cd pre (front ++ args) (a.runWith image args cd pre) := by
  obtain ⟨xs,h,len⟩ : ∃ xs, o.pairs m a.body b.body = some xs ∧ xs.length.ble k = true := by
    cases h : o.pairs m a.body b.body with
    | none => rw [h] at pairs; cases pairs
    | some xs => rw [h] at pairs; exact ⟨xs,rfl,pairs⟩
  rw [h,Option.getD_some] at arms
  obtain ⟨front_,h⟩ := cond_some h
  obtain ⟨fine,like⟩ := Bool.and_eq_true_iff.mp front_
  have now := agree_values (cd := cd) ha hb fine (e := Kernel.noEnv) (e' := Kernel.noEnv) fun _ _ _ => rfl
  have whole {p p'} (body : table o.door.isSome a.body = some p)
      (h : ((rows m.a o.key o.methods p).bind fun (rs,q) => (shares m.b o.key' o.methods o.arms p').bind fun (rs',q') =>
        cond (same m o.miss (q,q')) (abreast rs rs') none) = some xs)
      (runs : Runs cd pre (front ++ args) (p'.eval (value b.nodes cd) cd ⟨[],image,args⟩ halts Kernel.noEnv pre)) :
      RunsBundle cd pre (front ++ args) (p.eval (value a.nodes cd) cd ⟨[],image,args⟩ halts Kernel.noEnv pre) := by
    obtain ⟨⟨rs,q⟩,r,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rs',q'⟩,r',h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨miss,h⟩ := cond_some h
    rw [shares_eval hb p' _ r',← now.like like] at runs
    rcases abreast_ok (s := value a.nodes cd Kernel.noEnv o.key) h with ⟨l,l'⟩ | ⟨x,y,l,l',mem⟩
    · rw [l'] at runs
      rw [rows_eval ha p _ r,l]
      rw [show (Option.getD none q).eval _ cd _ _ _ _ = _ from same_alike (cd := cd) ha hb miss (fun _ _ => rfl) _ halts]
      exact runs.bundle
    · rw [l'] at runs
      obtain ⟨i,lt,eq⟩ := List.mem_iff_getElem.mp mem
      obtain ⟨f,good⟩ := arms i (Nat.lt_of_lt_of_le lt (Nat.ble_eq.mp len)) _ (eq ▸ List.getElem?_eq_getElem lt)
      cases f with
      | some f =>
        rw [rows_eval ha p _ r,l]
        rw [show (Option.getD (some x) q).eval _ cd _ _ _ _ = _ from same_alike (cd := cd) ha hb good (fun _ _ => rfl) _ halts]
        exact runs.bundle
      | none =>
        obtain ⟨addr,sent,good⟩ := any_some good
        obtain ⟨t,mem,good⟩ := List.any_eq_true.mp good
        obtain ⟨eq,has⟩ := Bool.and_eq_true_iff.mp good
        cases Nat.eq_of_beq_eq_true eq
        obtain ⟨s,has,eq⟩ := List.any_eq_true.mp has
        have ready := ready t mem
        obtain ⟨fine,_,does,told⟩ := ready.takes s has p body cd pre front args some_ rfl own (Nat.eq_of_beq_eq_true eq)
        rw [show (Option.getD (some y) q').eval _ cd _ _ _ _ = _ from sends_eval hb real.1 sent] at runs
        have one {d : List Nat} (short : d.length < W) (h : d.length ≠ 1) : d.length % W ≠ 1 := by rwa [Nat.mod_eq_of_lt short]
        exact facet_told real ready.plain rfl ready.some_ runs (fun d => passed_failed pre) (passed_nil pre) (passed_fails pre)
          (fun d _ _ h => by simp only [passed,h]; rfl) (fun d _ _ short h => ite_eq_right (one short h)) does told fine
  unfold Entry.runWith Flow.run at runs ⊢
  cases d : o.door with
  | none =>
    rw [d] at h whole
    exact whole rfl h runs
  | some f =>
    rw [d] at h whole
    simp only at h
    split at h
    · rename_i i x y i' x' y' eq eq'
      obtain ⟨ok,h⟩ := cond_some h
      obtain ⟨test,door⟩ := Bool.and_eq_true_iff.mp ok
      rw [eq'] at runs
      rw [eq] at whole ⊢
      simp only [Flow.eval] at runs ⊢
      rw [← now.like test] at runs
      by_cases z : value a.nodes cd Kernel.noEnv i = 0
      · rw [ite_eq_left z] at runs ⊢
        exact whole rfl h runs
      · rw [ite_eq_right z] at runs ⊢
        rw [show x.eval _ cd _ _ _ _ = _ from same_alike (cd := cd) ha hb door (fun _ _ => rfl) _ halts]
        exact runs.bundle
    · cases h

/-! ### What a build states

The source and the router as functions, for each form that a source has. -/

section
variable {m : Match} {a b : Entry} {o : Routed} {to : List (Nat × List Nat)} {k n : Nat} {image code : List Nat}
  {src router : Tx (List Nat)} (ha : CtxOk a.nodes m.a) (hb : CtxOk b.nodes m.b)
  (pairs : (o.pairs m a.body b.body).any (·.length.ble k) = true) (arms : Kept m to ((o.pairs m a.body b.body).getD []) k)
  (some_ : code ≠ [])
include ha hb pairs arms some_

theorem split_plain (is : src = a.run) (is' : router = b.run) {pre : Own} (real : cd.Padded)
    (ready : ∀ t ∈ to, Ready cd a o.door.isSome o.key [] code.length 0 t) (runs : Runs cd pre code (router cd pre)) :
    RunsBundle cd pre code (src cd pre) := by
  subst is is'
  have := split_ok (cd := cd) (front := code) (args := []) (image := []) (n := 0) ha hb pairs arms real some_ (absurd rfl) ready
    (by rw [List.append_nil]; exact runs)
  rwa [List.append_nil] at this

theorem split_image (is : src = a.runWith image []) (is' : router = b.runWith image []) {pre : Own} (real : cd.Padded)
    (ready : ∀ t ∈ to, Ready cd a o.door.isSome o.key image (code ++ image).length 0 t)
    (runs : Runs cd pre (code ++ image) (router cd pre)) : RunsBundle cd pre (code ++ image) (src cd pre) := by
  subst is is'
  have := split_ok (cd := cd) (front := code ++ image) (args := []) (n := 0) ha hb pairs arms real
    (fun h => some_ (List.append_eq_nil_iff.mp h).1) (absurd rfl) ready (by rw [List.append_nil]; exact runs)
  rwa [List.append_nil] at this

theorem split_data (is : src = a.runData n) (is' : router = b.runData n) {data : List Nat} (size : data.length = 32*n) {pre : Own}
    (real : cd.Padded) (own : cd.chain.codeAt (cd.self % 2^160) = code ++ data)
    (ready : ∀ t ∈ to, Ready cd a o.door.isSome o.key [] code.length n t) (runs : Runs cd pre (code ++ data) (router cd pre)) :
    RunsBundle cd pre (code ++ data) (src cd pre) := by
  subst is is'
  unfold Entry.runData at runs ⊢
  rw [ownData_eq size own] at runs ⊢
  exact split_ok ha hb pairs arms real some_ (fun _ => own) ready runs

theorem split_both (is : src = a.runBoth image n) (is' : router = b.runBoth image n) {data : List Nat} (size : data.length = 32*n)
    {pre : Own} (real : cd.Padded) (own : cd.chain.codeAt (cd.self % 2^160) = code ++ image ++ data)
    (ready : ∀ t ∈ to, Ready cd a o.door.isSome o.key image (code ++ image).length n t)
    (runs : Runs cd pre (code ++ image ++ data) (router cd pre)) : RunsBundle cd pre (code ++ image ++ data) (src cd pre) := by
  subst is is'
  unfold Entry.runBoth at runs ⊢
  rw [ownData_eq size own] at runs ⊢
  exact split_ok ha hb pairs arms real (fun h => some_ (List.append_eq_nil_iff.mp h).1) (fun _ => own) ready runs

end

/-- A facet as the build deploys it: `code` is `marked` written out. -/
theorem ready_ok {a : Entry} {first : Bool} {key base n addr : Nat} {image code takes marked : List Nat} (some_ : code ≠ []) (plain : Precompile.ofAddr addr = none)
    (held : cd.chain.codeAt addr = code) (is : code = marked) (does : ∀ s ∈ takes, Takes a first key image base n marked s) :
    Ready cd a first key image base n (addr,takes) := by
  subst is
  exact ⟨plain,held ▸ some_,held ▸ does⟩

end Split

/-- info: 'Tarn.Tx.DAG.Split.takes_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Split.takes_ok
/-- info: 'Tarn.Tx.DAG.Split.split_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Split.split_ok
/-- info: 'Tarn.Tx.DAG.Split.split_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Split.split_both

end Tarn.Tx.DAG
