/- Finite storage footprints. Arithmetic on slots wraps just as on chain. -/
import Tarn.Tx.Spec.Apart
import Lean

namespace Tarn.Tx

theorem Span.Apart.symm {a b : Span} (h : a.Apart b) : b.Apart a :=
  fun i hi j hj => (h j hj i hi).symm

theorem Span.apart_self {b i j : Nat} (hi : i < W) (hj : j < W) (ne : i ≠ j) :
    wadd b i ≠ wadd b j := by
  rw [Ne, offset_same, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
  exact ne

namespace SlotsApart
variable {l r : List Span}

theorem «at» (h : SlotsApart l) (i j : Nat) (hi : i < l.length) (hj : j < l.length)
    (ne : i ≠ j) : l[i].Apart l[j] := by
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact List.pairwise_iff_getElem.mp h i j hi hj lt
  · exact (List.pairwise_iff_getElem.mp h j i hj hi lt).symm

theorem sublist (h : SlotsApart l) (sub : r.Sublist l) : SlotsApart r := List.Pairwise.sublist sub h
theorem append_left (h : SlotsApart (l ++ r)) : SlotsApart l := (List.pairwise_append.mp h).1
theorem append_right (h : SlotsApart (l ++ r)) : SlotsApart r := (List.pairwise_append.mp h).2.1
theorem perm (h : SlotsApart l) (p : l.Perm r) : SlotsApart r := (p.pairwise_iff Span.Apart.symm).mp h

theorem of_pairwise {xs : List Nat} (h : xs.Pairwise (· ≠ ·)) (lt : ∀ x ∈ xs, x < W) :
    SlotsApart (xs.map fun x => ⟨x,1⟩) := by
  apply List.pairwise_map.mpr
  refine h.imp_of_mem fun {a b} ha hb ne i hi j hj => ?_
  change i < 1 at hi
  change j < 1 at hj
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  change wadd a 0 ≠ wadd b 0
  rwa [first_slot (lt a ha), first_slot (lt b hb)]

theorem pairwise {xs : List Nat} (h : SlotsApart (xs.map fun x => ⟨x,1⟩)) :
    xs.Pairwise (· ≠ ·) :=
  (List.pairwise_map.mp h).imp fun ap eq => ap 0 (Nat.zero_lt_succ 0) 0 (Nat.zero_lt_succ 0) (by rw [eq])

private def cells (a : Span) := (List.range a.width).map (wadd a.base)

private theorem count (xs ys : List Nat) (h : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    have mem : x ∈ ys := sub (by simp)
    obtain ⟨left,right,rfl⟩ := List.append_of_mem mem
    have le := ih (left ++ right) nd (by
      intro a ha
      rcases List.mem_append.mp (sub (List.mem_cons_of_mem _ ha)) with m | m
      · exact List.mem_append_left _ m
      rcases List.mem_cons.mp m with eq | m
      · exact (fresh (eq ▸ ha)).elim
      · exact List.mem_append_right _ m)
    rw [List.length_append] at le
    rw [List.length_cons, List.length_append, List.length_cons, ← Nat.add_assoc]
    exact Nat.succ_le_succ le

private theorem rangeNodup (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact Nat.ne_of_lt (List.mem_range.mp ha)

theorem fits (h : SlotsApart l) (small : ∀ a ∈ l, a.width ≤ W) : (l.map Span.width).sum ≤ W := by
  have nd : (l.flatMap cells).Nodup := by
    induction l with
    | nil => exact .nil
    | cons a l ih =>
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨List.pairwise_map.mpr ?_, ih rest (fun b hb => small b (List.mem_cons_of_mem _ hb)), ?_⟩
      · have le := small a (by simp)
        exact (rangeNodup a.width).imp_of_mem fun ha hb ne =>
          Span.apart_self (Nat.lt_of_lt_of_le (List.mem_range.mp ha) le) (Nat.lt_of_lt_of_le (List.mem_range.mp hb) le) ne
      · intro x hx y hy
        obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
        exact first b hb i (List.mem_range.mp hi) j (List.mem_range.mp hj)
  have le := count _ (List.range W) nd (by
    intro x hx
    obtain ⟨a,_,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (Nat.mod_lt _ (by decide : W > 0)))
  simpa [List.length_flatMap, Function.comp_def, cells] using le

/-- Place each span immediately after its predecessors. -/
theorem «exists» (ws : List Nat) (bound : ws.sum ≤ W) :
    ∃ l : List Span, l.map Span.width = ws ∧ SlotsApart l := by
  suffices ∀ n, n + ws.sum ≤ W → ∃ l : List Span, l.map Span.width = ws ∧ SlotsApart l ∧
      ∀ a ∈ l, n ≤ a.base ∧ a.base + a.width ≤ W by
    obtain ⟨l,e,h,_⟩ := this 0 (by simpa)
    exact ⟨l,e,h⟩
  clear bound
  induction ws with
  | nil => exact fun _ _ => ⟨[],rfl,.nil,by simp⟩
  | cons w ws ih =>
    intro n h
    rw [List.sum_cons, ← Nat.add_assoc] at h
    have end_ := Nat.le_trans (Nat.le_add_right (n+w) _) h
    obtain ⟨l,e,ap,lo⟩ := ih (n+w) h
    refine ⟨⟨n,w⟩::l, by simp [e], List.pairwise_cons.mpr ⟨?_,ap⟩, ?_⟩
    · intro a ha i hi j hj
      obtain ⟨start,stop⟩ := lo a ha
      have left := Nat.add_lt_add_left (show i < w from hi) n
      have right := Nat.add_lt_add_left hj a.base
      change (n+i) % W ≠ (a.base+j) % W
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le left end_), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le right stop)]
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le left (Nat.le_trans start (Nat.le_add_right _ _)))
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | m
      · exact ⟨Nat.le_refl _,end_⟩
      · exact ⟨Nat.le_trans (Nat.le_add_right n w) (lo a m).1, (lo a m).2⟩
end SlotsApart

theorem ApartOn.of_spans {key : Nat → Nat} {width : Nat} {hs rest : List Nat}
    (h : SlotsApart (hs.map (fun a => ⟨key a,width⟩) ++ rest.map fun q => ⟨q,1⟩)) :
    ApartOn key width hs rest := by
  obtain ⟨a,_,b⟩ := List.pairwise_append.mp h
  refine ⟨List.pairwise_map.mp a,fun x hx i hi mem => ?_⟩
  apply b _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem mem) i hi 0 (Nat.zero_lt_succ 0)
  exact (first_slot (Nat.mod_lt _ (by decide : 0 < W))).symm

def tableHash (ps : List (List Nat)) (p : List Nat) : Nat := 2^128 * (ps.idxOf p + 1)

instance (a b : Span) : Decidable (a.Apart b) := by
  unfold Span.Apart
  infer_instance

instance (xs : List Span) : Decidable (SlotsApart xs) := by
  unfold SlotsApart
  infer_instance

macro "tx_premises_hold" : tactic => `(tactic| decide +kernel)

end Tarn.Tx

namespace Tarn.Tx
open Lean Meta Elab Tactic

/-- Specialize the two slots without generating the other pairwise goals. -/
theorem SlotsApart.lookup {l : List Span} (h : SlotsApart l) (i j u v : Nat)
    (a : i < l.length) (b : j < l.length) (d : i ≠ j)
    (hu : u < l[i].width) (hv : v < l[j].width) {q r : Nat}
    (left : wadd l[i].base u = q) (right : wadd l[j].base v = r) : q ≠ r :=
  left ▸ right ▸ h.at i j a b d u hu v hv

theorem Span.separate {a b i j q r : Nat} (apart : wadd a i ≠ wadd b j)
    (left : wadd a i = q) (right : wadd b j = r) : q ≠ r := left ▸ right ▸ apart

/-- With distinct offsets the same account is allowed. -/
theorem SlotsApart.accounts {key : Nat → Nat} {width : Nat} {hs : List Nat}
    (h : SlotsApart (hs.map fun a => ⟨key a,width⟩))
    {a b i j : Nat} (ha : a ∈ hs) (hb : b ∈ hs) (hi : i < width) (hj : j < width)
    (d : a ≠ b ∨ (i < W ∧ j < W ∧ i ≠ j)) :
    wadd (key a) i ≠ wadd (key b) j := by
  by_cases e : a = b
  · obtain ⟨u,v,ne⟩ := d.resolve_left (fun n => n e)
    subst b
    exact Span.apart_self u v ne
  · have ap : ApartOn key width hs [] :=
      ⟨List.pairwise_map.mp h,fun _ _ _ _ => List.not_mem_nil⟩
    exact ap.ne ha hb e hi hj

def Outside (q : Nat) (spans : List Span) := ∀ a ∈ spans, ∀ i, i < a.width → wadd a.base i ≠ q

private def offset (x : Expr) : MetaM (Expr × Expr) := do
  let mut y := x
  for _ in [:8] do
    if y.isAppOfArity ``wadd 2 then return (y.getAppArgs[0]!,y.appArg!)
    if y.isAppOf ``hashPair then break
    let some e ← unfoldDefinition? y | break
    y := e
  return (x,mkNatLit 0)

private def indexSpans (l : Expr) : MetaM (Std.HashMap Expr Nat) := do
  let mut index := {}
  let mut tail := l
  let mut i := 0
  repeat
    let e ← whnf tail
    unless e.isAppOfArity ``List.cons 3 do break
    let a ← whnf e.getAppArgs[1]!
    if a.isAppOf ``Span.mk then
      index := index.insert a.getAppArgs[0]! i
    tail := e.appArg!
    i := i+1
  return index

/-- Index the literal list once, then take two entries by position. -/
elab "tx_apart_pair" : tactic => withMainContext do
  let goal ← getMainTarget
  unless goal.isAppOfArity ``Ne 3 do throwError "expected two distinct slots, found {goal}"
  let (a,u) ← offset goal.getAppArgs[1]!
  let (b,v) ← offset goal.getAppArgs[2]!
  let u ← PrettyPrinter.delab u
  let v ← PrettyPrinter.delab v
  let eq ← `(by first | rfl | exact first_slot (by first | assumption | exact Nat.mod_lt _ (by decide : W > 0) | decide))
  if a == b then
    let base ← PrettyPrinter.delab a
    return ← evalTactic (← `(tactic| exact Span.separate
      (Span.apart_self (b := $base) (i := $u) (j := $v)
        (by first | assumption | decide) (by first | assumption | decide) (by first | assumption | decide)) $eq $eq))
  if !goal.hasFVar then return ← evalTactic (← `(tactic| decide +kernel))
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if d.type.isAppOf ``ApartOn && a.isApp && b.isApp && a.appFn! == b.appFn! then
      let h := mkIdent d.userName
      let x ← PrettyPrinter.delab a.appArg!
      let y ← PrettyPrinter.delab b.appArg!
      if ← tryTactic (evalTactic (← `(tactic| exact Span.separate
           (ApartOn.ne $h (a := $x) (b := $y) (i := $u) (j := $v)
             (by assumption) (by assumption) (by first | assumption | exact Ne.symm (by assumption))
             (by first | assumption | decide) (by first | assumption | decide)) $eq $eq))) then return
    let mut type := d.type
    unless type.isAppOf ``SlotsApart do
      let some t ← unfoldDefinition? type | continue
      type := t
    unless type.isAppOf ``SlotsApart do continue
    if type.appArg!.isAppOf ``List.map && a.isApp && b.isApp && a.appFn! == b.appFn! then
      let h := mkIdent d.userName
      let x ← PrettyPrinter.delab a.appArg!
      let y ← PrettyPrinter.delab b.appArg!
      let key ← PrettyPrinter.delab a.appFn!
      if ← tryTactic (withoutRecover <| evalTactic (← `(tactic| exact Span.separate
           (SlotsApart.accounts (key := $key) $h (a := $x) (b := $y) (i := $u) (j := $v)
             (by assumption) (by assumption) (by first | assumption | decide) (by first | assumption | decide)
             (by first | exact .inl (by assumption) | exact .inl (Ne.symm (by assumption)) | right; decide))
             $eq $eq))) then return
    let idx ← indexSpans type.appArg!
    let some i := idx[a]? | continue
    let some j := idx[b]? | continue
    let h := mkIdent d.userName
    return ← evalTactic (← `(tactic| exact SlotsApart.lookup $h $(quote i) $(quote j) $u $v
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide) (of_decide_eq_true rfl) (of_decide_eq_true rfl) $eq $eq))
  throwError "no separation fact for {a} and {b}"

/-- On a footprint, split the list before looking up each pair. -/
macro "tx_apart" : tactic =>
  `(tactic| first
    | tx_apart_pair
    | (unfold Outside
       simp only [List.forall_mem_cons, List.not_mem_nil, false_implies,
         forall_const, and_true, Nat.lt_one_iff, forall_eq]
       repeat' first | apply And.intro | trivial | decide | tx_apart_pair | intro))
end Tarn.Tx
