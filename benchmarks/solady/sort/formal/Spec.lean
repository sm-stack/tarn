-- SPDX-License-Identifier: MIT
/- What the methods of Main.lean return for the arrays that a caller gives. Each
   loop runs a function of Sets.lean, for any arrays, and for arrays in order
   that function is the one that its name says. -/
import Statements
import Given
import Reads
import Passes
import Slots
import Tarn.Proof.Sound
import Tarn.Tx.DynamicProof
import Tarn.Tx.Facet

namespace Sorted
open Tarn hiding dispatch
open Tarn.Tx SolidityABI

/-! ### New arrays -/

/-- A returned array as the ABI has it: where it starts, its length and its
    elements. -/
def arrayBytes (xs : List Nat) : List Nat := wordsBytes (32 :: xs.length :: xs)

private theorem array_eq {n : U256} {xs : List Nat} (h : n.val = xs.length) (cd : TxCall) (s : Own) :
    array n xs cd s = output (arrayBytes xs) s := by
  show output (wordsBytes [32,n.val] ++ wordsBytes xs) s = _
  rw [h]
  simp only [arrayBytes, wordsBytes, List.append_nil, List.append_assoc]

private theorem req_ok {α : Type} {p : Prop} [Decidable p] {k : Tx α} {cd : TxCall} {s : Own} (h : p) :
    (Core.req (decide p) [] >>= fun _ => k : Tx α) cd s = k cd s := by
  unfold Core.req
  rw [decide_eq_true h]
  rfl

theorem copy_exact (a : CallArray U256) (xs : List Nat) (cd : TxCall) (s : Own) (lies : Lies cd a xs) (small : xs.length < 2^59)
    (room : a.off + 32 * xs.length < 2^256) : copy a cd s = output (arrayBytes xs) s := by
  have words (n : Nat) : ∀ k, k + n = xs.length → readWords cd.data (a.off + 32 * k) n = xs.drop k := by
    induction n with
    | zero => exact fun k e => (List.drop_eq_nil_of_le (by omega)).symm
    | succ n ih =>
      intro k e
      have here := lies.2 k (by omega)
      rw [show wmul 32 k = 32 * k from Nat.mod_eq_of_lt (by omega), add_eq (by omega)] at here
      rw [List.drop_eq_getElem_cons (by omega), ← here, ← ih (k+1) (by omega)]
      rfl
  have bytes : bytesAt cd.data a.off (32 * xs.length) = wordsBytes xs := by
    rw [Kernel.bytesAt_words]
    exact congrArg wordsBytes (words xs.length 0 (Nat.zero_add _))
  have size : wmul 32 a.len = 32 * xs.length := by rw [lies.1]; exact Nat.mod_eq_of_lt (by omega)
  have read : (liftM (CallArray.bytes ⟨a.off,wmul 32 a.len⟩) : Tx (List Nat)) cd s = .pure (wordsBytes xs) s := by
    show View.toTx (View.need (decide (wmul 32 a.len < 2^64)) >>= _) cd s = _
    rw [size, decide_eq_true (by omega)]
    exact congrArg (RunWith.pure · s) bytes
  unfold copy
  refine (bind_ok read).trans ?_
  rw [lies.1]
  show output (encoded [Arg.ofWords xs]) s = _
  rw [array_answer]
  rfl

theorem reverse_exact (a : CallArray U256) (xs : List Nat) (cd : TxCall) (s : Own) (lies : Lies cd a xs) (small : xs.length < 2^64) :
    reverse a cd s = output (arrayBytes xs.reverse) s := by
  have len := lies.1
  unfold reverse
  rw [len]
  obtain ⟨b,run,q⟩ := loop (n := xs.length) (init := ([] : List Nat)) (cd := cd) (s := s)
    (f := fun i out => do
      let x ← liftM (a.item (wsub (wsub xs.length 1) i))
      pure (ForInStep.yield (out ++ [x.val])))
    (fun i out => out ++ (xs.take (xs.length - i)).reverse = xs.reverse) (fun out => out = xs.reverse)
    (by rw [Nat.sub_zero, List.take_length]; rfl) (by
      intro i lt out same
      have e : wsub (wsub xs.length 1) i = xs.length - (i+1) := by
        rw [sub_eq (a := xs.length) (b := 1) (by omega) (by omega), sub_eq (a := xs.length - 1) (b := i) (by omega) (by omega)]
        omega
      obtain ⟨x,run,v⟩ := item lies (i := xs.length - (i+1)) (by omega) s
      refine .inl ⟨out ++ [x.val],?_,?_⟩
      · rw [e]
        exact bind_ok run
      · rw [← same, v, show xs.length - i = xs.length - (i+1) + 1 by omega, List.take_succ_eq_append_getElem (by omega),
          List.reverse_append, List.append_assoc]
        rfl) (by
      intro out same
      rw [← same, Nat.sub_self]
      exact (List.append_nil _).symm)
  refine (bind_ok run).trans ?_
  show output (encoded [Arg.ofWords b]) s = _
  rw [q]
  show output (wordsBytes [32] ++ (wordsBytes (xs.reverse.length :: xs.reverse) ++ [])) s = _
  simp only [arrayBytes, wordsBytes, List.append_nil]

theorem uniquifySorted_exact (a : CallArray U256) (xs : List Nat) (cd : TxCall) (s : Own) (lies : Lies cd a xs) (small : xs.length < 2^64) :
    uniquifySorted a cd s = output (arrayBytes (unique xs)) s := by
  have len := lies.1
  unfold uniquifySorted
  rw [len]
  obtain ⟨b,run,q⟩ := loop (n := xs.length) (init := (([] : List Nat),(0 : U256),(0 : U256))) (cd := cd) (s := s)
    (f := fun i (r : List Nat × U256 × U256) => do
      let x ← liftM (a.item i)
      if i = 0 ∨ x ≠ r.2.2 then pure (ForInStep.yield (r.1 ++ [x.val],next r.2.1,x)) else pure (ForInStep.yield (r.1,r.2.1,r.2.2)))
    (fun i r => r.2.1.val = r.1.length ∧ r.1.length ≤ i ∧
      r.1 ++ (if i = 0 then unique xs else uniqueAfter r.2.2.val (xs.drop i)) = unique xs)
    (fun r => r.2.1.val = r.1.length ∧ r.1 = unique xs)
    ⟨rfl,Nat.le_refl _,rfl⟩ (by
      rintro i lt ⟨out,n,last⟩ ⟨count,few,same⟩
      simp only at count few same
      obtain ⟨x,run,v⟩ := item lies lt s
      have more : (next n).val = (out ++ [x.val]).length := by
        rw [next_val (n := 2^64) (by omega) (by decide), List.length_append, count]
        rfl
      have cut := List.drop_eq_getElem_cons lt
      by_cases h : i = 0 ∨ x ≠ last
      · refine .inl ⟨(out ++ [x.val],next n,x),(bind_ok run).trans ?_,more,by rw [List.length_append]; exact Nat.succ_le_succ few,?_⟩
        · rw [ite_eq_left h]
          rfl
        · rw [ite_eq_right (by omega), ← same, List.append_assoc]
          congr 1
          by_cases z : i = 0
          · subst z
            rw [ite_eq_left rfl]
            conv => rhs; rw [← List.drop_zero (l := xs), cut]
            rw [v]
            rfl
          · have ne : ¬ xs[i] = last.val := fun e => (h.resolve_left z) (word_eq (v.trans e))
            rw [ite_eq_right z, cut, v]
            exact (ite_eq_right ne).symm
      · refine .inl ⟨(out,n,last),(bind_ok run).trans ?_,count,Nat.le_succ_of_le few,?_⟩
        · rw [ite_eq_right h]
          rfl
        · have z : ¬ i = 0 := fun e => h (.inl e)
          have e : xs[i] = last.val := by
            rw [← v]
            exact congrArg _ (Decidable.not_not.mp fun ne => h (.inr ne))
          rw [ite_eq_right z, cut] at same
          rw [ite_eq_right (by omega), ← same]
          exact congrArg _ (ite_eq_left e).symm) (by
      rintro ⟨out,n,last⟩ ⟨count,_,same⟩
      refine ⟨count,?_⟩
      rw [← same]
      show out = out ++ _
      split
      · rename_i z
        rw [List.eq_nil_of_length_eq_zero z]
        exact (List.append_nil _).symm
      · rw [List.drop_length]
        exact (List.append_nil _).symm)
  obtain ⟨out,n,last⟩ := b
  refine (bind_ok run).trans ?_
  show array n out cd s = _
  rw [array_eq q.1, q.2]

/-! ### Two arrays -/

theorem difference_exact (a b : CallArray U256) (xs ys : List Nat) (cd : TxCall) (s : Own) (hx : Lies cd a xs) (hy : Lies cd b ys)
    (small : xs.length + ys.length < 2^64) : difference a b cd s = output (arrayBytes (minus xs ys)) s := by
  have la := hx.1
  have lb := hy.1
  have sum : wadd a.len b.len = xs.length + ys.length := by rw [la, lb, add_eq (by omega)]
  unfold difference
  refine (req_ok (by omega)).trans ?_
  rw [sum]
  obtain ⟨r,run,q⟩ := loop (n := xs.length + ys.length) (init := (([] : List Nat),(0 : U256),(0 : U256),(0 : U256))) (cd := cd) (s := s)
    (f := fun _ (r : List Nat × U256 × U256 × U256) =>
      if a.len ≤ r.2.2.1.val then pure (ForInStep.done (r.1,r.2.1,r.2.2.1,r.2.2.2))
      else do
        let u ← liftM (a.item r.2.2.1.val)
        if b.len ≤ r.2.2.2.val then pure (ForInStep.yield (r.1 ++ [u.val],next r.2.1,next r.2.2.1,r.2.2.2))
        else do
          let v ← liftM (b.item r.2.2.2.val)
          if u = v then pure (ForInStep.yield (r.1,r.2.1,next r.2.2.1,next r.2.2.2))
          else if v < u then pure (ForInStep.yield (r.1,r.2.1,r.2.2.1,next r.2.2.2))
          else pure (ForInStep.yield (r.1 ++ [u.val],next r.2.1,next r.2.2.1,r.2.2.2)))
    (fun t r => r.2.2.1.val ≤ xs.length ∧ r.2.2.2.val ≤ ys.length ∧ t ≤ r.2.2.1.val + r.2.2.2.val ∧ r.2.1.val = r.1.length ∧
      r.1.length ≤ r.2.2.1.val ∧ r.1 ++ minus (xs.drop r.2.2.1.val) (ys.drop r.2.2.2.val) = minus xs ys)
    (fun r => r.2.1.val = r.1.length ∧ r.1 = minus xs ys)
    ⟨Nat.zero_le _,Nat.zero_le _,Nat.le_refl _,rfl,Nat.le_refl _,rfl⟩ (by
      rintro t lt ⟨out,n,i,j⟩ ⟨li,lj,turns,count,few,same⟩
      simp only at li lj turns count few same
      have more (x : Nat) (h : i.val < xs.length) : (next n).val = (out ++ [x]).length ∧ (out ++ [x]).length ≤ i.val + 1 := by
        rw [next_val (n := 2^64) (by omega) (by decide), List.length_append, count]
        exact ⟨rfl,Nat.succ_le_succ few⟩
      have ni (h : i.val < xs.length) : (next i).val = i.val + 1 := next_val h (by omega)
      have nj (h : j.val < ys.length) : (next j).val = j.val + 1 := next_val h (by omega)
      by_cases endx : a.len ≤ i.val
      · refine .inr ⟨(out,n,i,j),?_,count,?_⟩
        · rw [ite_eq_left endx]
          rfl
        · rw [← same, List.drop_eq_nil_of_le (by omega), minus]
          exact (List.append_nil _).symm
      have ix : i.val < xs.length := by omega
      obtain ⟨u,runu,vu⟩ := item hx ix s
      rw [ite_eq_right endx]
      rw [List.drop_eq_getElem_cons ix, ← vu] at same
      by_cases endy : b.len ≤ j.val
      · refine .inl ⟨(out ++ [u.val],next n,next i,j),(bind_ok runu).trans ?_,?_,lj,?_,(more _ ix).1,?_,?_⟩
        · rw [ite_eq_left endy]
          rfl
        · show (next i).val ≤ _; rw [ni ix]; exact ix
        · show _ ≤ (next i).val + j.val; rw [ni ix]; omega
        · show _ ≤ (next i).val; rw [ni ix]; exact (more _ ix).2
        · show (out ++ [u.val]) ++ minus (xs.drop (next i).val) (ys.drop j.val) = _
          rw [ni ix, List.append_assoc, ← same, List.drop_eq_nil_of_le (as := ys) (by omega), minus]
          rfl
      have iy : j.val < ys.length := by omega
      obtain ⟨v,runv,vv⟩ := item hy iy s
      rw [List.drop_eq_getElem_cons iy, ← vv, minus] at same
      by_cases e : u = v
      · refine .inl ⟨(out,n,next i,next j),(bind_ok runu).trans ?_,?_,?_,?_,count,?_,?_⟩
        · rw [ite_eq_right endy]
          refine (bind_ok runv).trans ?_
          rw [ite_eq_left e]
          rfl
        · show (next i).val ≤ _; rw [ni ix]; exact ix
        · show (next j).val ≤ _; rw [nj iy]; exact iy
        · show _ ≤ (next i).val + (next j).val; rw [ni ix, nj iy]; omega
        · show out.length ≤ (next i).val; rw [ni ix]; omega
        · show out ++ minus (xs.drop (next i).val) (ys.drop (next j).val) = _
          rw [ite_eq_left (congrArg _ e)] at same
          rw [ni ix, nj iy, same]
      have e' : ¬ u.val = v.val := fun h => e (word_eq h)
      rw [ite_eq_right e'] at same
      by_cases below : v < u
      · refine .inl ⟨(out,n,i,next j),(bind_ok runu).trans ?_,li,?_,?_,count,few,?_⟩
        · rw [ite_eq_right endy]
          refine (bind_ok runv).trans ?_
          rw [ite_eq_right e, ite_eq_left below]
          rfl
        · show (next j).val ≤ _; rw [nj iy]; exact iy
        · show _ ≤ i.val + (next j).val; rw [nj iy]; omega
        · show out ++ minus (xs.drop i.val) (ys.drop (next j).val) = _
          rw [ite_eq_left (show v.val < u.val from below)] at same
          rw [nj iy, List.drop_eq_getElem_cons ix, ← vu, same]
      · refine .inl ⟨(out ++ [u.val],next n,next i,j),(bind_ok runu).trans ?_,?_,lj,?_,(more _ ix).1,?_,?_⟩
        · rw [ite_eq_right endy]
          refine (bind_ok runv).trans ?_
          rw [ite_eq_right e, ite_eq_right below]
          rfl
        · show (next i).val ≤ _; rw [ni ix]; exact ix
        · show _ ≤ (next i).val + j.val; rw [ni ix]; omega
        · show _ ≤ (next i).val; rw [ni ix]; exact (more _ ix).2
        · show (out ++ [u.val]) ++ minus (xs.drop (next i).val) (ys.drop j.val) = _
          rw [ite_eq_right (show ¬ v.val < u.val from below)] at same
          rw [ni ix, List.append_assoc, ← same, List.drop_eq_getElem_cons iy, ← vv]
          rfl) (by
      rintro ⟨out,n,i,j⟩ ⟨li,lj,turns,count,_,same⟩
      simp only at li lj turns same
      refine ⟨count,?_⟩
      rw [← same, List.drop_eq_nil_of_le (by omega), minus]
      exact (List.append_nil _).symm)
  obtain ⟨out,n,i,j⟩ := r
  refine (bind_ok run).trans ?_
  show array n out cd s = _
  rw [array_eq q.1, q.2]

theorem intersection_exact (a b : CallArray U256) (xs ys : List Nat) (cd : TxCall) (s : Own) (hx : Lies cd a xs) (hy : Lies cd b ys)
    (small : xs.length + ys.length < 2^64) : intersection a b cd s = output (arrayBytes (both xs ys)) s := by
  have la := hx.1
  have lb := hy.1
  have sum : wadd a.len b.len = xs.length + ys.length := by rw [la, lb, add_eq (by omega)]
  unfold intersection
  refine (req_ok (by omega)).trans ?_
  rw [sum]
  obtain ⟨r,run,q⟩ := loop (n := xs.length + ys.length) (init := (([] : List Nat),(0 : U256),(0 : U256),(0 : U256))) (cd := cd) (s := s)
    (f := fun _ (r : List Nat × U256 × U256 × U256) =>
      if a.len ≤ r.2.2.1.val ∨ b.len ≤ r.2.2.2.val then pure (ForInStep.done (r.1,r.2.1,r.2.2.1,r.2.2.2))
      else do
        let u ← liftM (a.item r.2.2.1.val)
        let v ← liftM (b.item r.2.2.2.val)
        if u = v then pure (ForInStep.yield (r.1 ++ [u.val],next r.2.1,next r.2.2.1,next r.2.2.2))
        else if v < u then pure (ForInStep.yield (r.1,r.2.1,r.2.2.1,next r.2.2.2))
        else pure (ForInStep.yield (r.1,r.2.1,next r.2.2.1,r.2.2.2)))
    (fun t r => r.2.2.1.val ≤ xs.length ∧ r.2.2.2.val ≤ ys.length ∧ t ≤ r.2.2.1.val + r.2.2.2.val ∧ r.2.1.val = r.1.length ∧
      r.1.length ≤ r.2.2.1.val ∧ r.1 ++ both (xs.drop r.2.2.1.val) (ys.drop r.2.2.2.val) = both xs ys)
    (fun r => r.2.1.val = r.1.length ∧ r.1 = both xs ys)
    ⟨Nat.zero_le _,Nat.zero_le _,Nat.le_refl _,rfl,Nat.le_refl _,rfl⟩ (by
      rintro t lt ⟨out,n,i,j⟩ ⟨li,lj,turns,count,few,same⟩
      simp only at li lj turns count few same
      have more (x : Nat) (h : i.val < xs.length) : (next n).val = (out ++ [x]).length ∧ (out ++ [x]).length ≤ i.val + 1 := by
        rw [next_val (n := 2^64) (by omega) (by decide), List.length_append, count]
        exact ⟨rfl,Nat.succ_le_succ few⟩
      have ni (h : i.val < xs.length) : (next i).val = i.val + 1 := next_val h (by omega)
      have nj (h : j.val < ys.length) : (next j).val = j.val + 1 := next_val h (by omega)
      have stop (h : a.len ≤ i.val ∨ b.len ≤ j.val) : out = both xs ys := by
        rw [← same]
        rcases h with h | h
        · rw [List.drop_eq_nil_of_le (by omega), both]
          exact (List.append_nil _).symm
        · rw [List.drop_eq_nil_of_le (as := ys) (by omega)]
          cases xs.drop i.val <;> rw [both] <;> exact (List.append_nil _).symm
      by_cases done : a.len ≤ i.val ∨ b.len ≤ j.val
      · refine .inr ⟨(out,n,i,j),?_,count,stop done⟩
        rw [ite_eq_left done]
        rfl
      have ix : i.val < xs.length := by omega
      have iy : j.val < ys.length := by omega
      obtain ⟨u,runu,vu⟩ := item hx ix s
      obtain ⟨v,runv,vv⟩ := item hy iy s
      rw [ite_eq_right done]
      rw [List.drop_eq_getElem_cons ix, List.drop_eq_getElem_cons iy, ← vu, ← vv, both] at same
      by_cases e : u = v
      · refine .inl ⟨(out ++ [u.val],next n,next i,next j),(bind_ok runu).trans ((bind_ok runv).trans ?_),?_,?_,?_,(more _ ix).1,?_,?_⟩
        · rw [ite_eq_left e]
          rfl
        · show (next i).val ≤ _; rw [ni ix]; exact ix
        · show (next j).val ≤ _; rw [nj iy]; exact iy
        · show _ ≤ (next i).val + (next j).val; rw [ni ix, nj iy]; omega
        · show _ ≤ (next i).val; rw [ni ix]; exact (more _ ix).2
        · show (out ++ [u.val]) ++ both (xs.drop (next i).val) (ys.drop (next j).val) = _
          rw [ite_eq_left (congrArg _ e)] at same
          rw [ni ix, nj iy, List.append_assoc, ← same]
          rfl
      have e' : ¬ u.val = v.val := fun h => e (word_eq h)
      rw [ite_eq_right e'] at same
      by_cases below : v < u
      · refine .inl ⟨(out,n,i,next j),(bind_ok runu).trans ((bind_ok runv).trans ?_),li,?_,?_,count,few,?_⟩
        · rw [ite_eq_right e, ite_eq_left below]
          rfl
        · show (next j).val ≤ _; rw [nj iy]; exact iy
        · show _ ≤ i.val + (next j).val; rw [nj iy]; omega
        · show out ++ both (xs.drop i.val) (ys.drop (next j).val) = _
          rw [ite_eq_left (show v.val < u.val from below)] at same
          rw [nj iy, List.drop_eq_getElem_cons ix, ← vu, same]
      · refine .inl ⟨(out,n,next i,j),(bind_ok runu).trans ((bind_ok runv).trans ?_),?_,lj,?_,count,?_,?_⟩
        · rw [ite_eq_right e, ite_eq_right below]
          rfl
        · show (next i).val ≤ _; rw [ni ix]; exact ix
        · show _ ≤ (next i).val + j.val; rw [ni ix]; omega
        · show out.length ≤ (next i).val; rw [ni ix]; omega
        · show out ++ both (xs.drop (next i).val) (ys.drop j.val) = _
          rw [ite_eq_right (show ¬ v.val < u.val from below)] at same
          rw [ni ix, List.drop_eq_getElem_cons iy, ← vv, same]) (by
      rintro ⟨out,n,i,j⟩ ⟨li,lj,turns,count,_,same⟩
      simp only at li lj turns same
      refine ⟨count,?_⟩
      rw [← same, List.drop_eq_nil_of_le (by omega), both]
      exact (List.append_nil _).symm)
  obtain ⟨out,n,i,j⟩ := r
  refine (bind_ok run).trans ?_
  show array n out cd s = _
  rw [array_eq q.1, q.2]

theorem union_exact (a b : CallArray U256) (xs ys : List Nat) (cd : TxCall) (s : Own) (hx : Lies cd a xs) (hy : Lies cd b ys)
    (small : xs.length + ys.length < 2^64) : union a b cd s = output (arrayBytes (either xs ys)) s := by
  have la := hx.1
  have lb := hy.1
  have sum : wadd a.len b.len = xs.length + ys.length := by rw [la, lb, add_eq (by omega)]
  unfold union
  refine (req_ok (by omega)).trans ?_
  rw [sum]
  obtain ⟨r,run,q⟩ := loop (n := xs.length + ys.length) (init := (([] : List Nat),(0 : U256),(0 : U256),(0 : U256))) (cd := cd) (s := s)
    (f := fun _ (r : List Nat × U256 × U256 × U256) =>
      if a.len ≤ r.2.2.1.val then
        if b.len ≤ r.2.2.2.val then pure (ForInStep.done (r.1,r.2.1,r.2.2.1,r.2.2.2))
        else do
          let v ← liftM (b.item r.2.2.2.val)
          pure (ForInStep.yield (r.1 ++ [v.val],next r.2.1,r.2.2.1,next r.2.2.2))
      else do
        let u ← liftM (a.item r.2.2.1.val)
        if b.len ≤ r.2.2.2.val then pure (ForInStep.yield (r.1 ++ [u.val],next r.2.1,next r.2.2.1,r.2.2.2))
        else do
          let v ← liftM (b.item r.2.2.2.val)
          if u = v then pure (ForInStep.yield (r.1 ++ [u.val],next r.2.1,next r.2.2.1,next r.2.2.2))
          else if v < u then pure (ForInStep.yield (r.1 ++ [v.val],next r.2.1,r.2.2.1,next r.2.2.2))
          else pure (ForInStep.yield (r.1 ++ [u.val],next r.2.1,next r.2.2.1,r.2.2.2)))
    (fun t r => r.2.2.1.val ≤ xs.length ∧ r.2.2.2.val ≤ ys.length ∧ t ≤ r.2.2.1.val + r.2.2.2.val ∧ r.2.1.val = r.1.length ∧
      r.1.length ≤ t ∧ r.1 ++ either (xs.drop r.2.2.1.val) (ys.drop r.2.2.2.val) = either xs ys)
    (fun r => r.2.1.val = r.1.length ∧ r.1 = either xs ys)
    ⟨Nat.zero_le _,Nat.zero_le _,Nat.le_refl _,rfl,Nat.le_refl _,rfl⟩ (by
      rintro t lt ⟨out,n,i,j⟩ ⟨li,lj,turns,count,few,same⟩
      simp only at li lj turns count few same
      have more (x : Nat) : (next n).val = (out ++ [x]).length ∧ (out ++ [x]).length ≤ t + 1 := by
        rw [next_val (n := 2^64) (by omega) (by decide), List.length_append, count]
        exact ⟨rfl,Nat.succ_le_succ few⟩
      have ni (h : i.val < xs.length) : (next i).val = i.val + 1 := next_val h (by omega)
      have nj (h : j.val < ys.length) : (next j).val = j.val + 1 := next_val h (by omega)
      by_cases endx : a.len ≤ i.val
      · rw [ite_eq_left endx]
        by_cases endy : b.len ≤ j.val
        · refine .inr ⟨(out,n,i,j),?_,count,?_⟩
          · rw [ite_eq_left endy]
            rfl
          · rw [← same, List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (as := ys) (by omega), either]
            exact (List.append_nil _).symm
        have iy : j.val < ys.length := by omega
        obtain ⟨v,runv,vv⟩ := item hy iy s
        rw [ite_eq_right endy]
        refine .inl ⟨(out ++ [v.val],next n,i,next j),bind_ok runv,li,by show (next j).val ≤ _; rw [nj iy]; exact iy,
        by show t + 1 ≤ (i).val + (next j).val; rw [nj iy]; omega,(more _).1,(more _).2,?_⟩
        show (out ++ [v.val]) ++ either (xs.drop i.val) (ys.drop (next j).val) = _
        rw [nj iy, List.append_assoc, ← same, List.drop_eq_getElem_cons iy, ← vv, List.drop_eq_nil_of_le (as := xs) (by omega), either.eq_2]
        rfl
      have ix : i.val < xs.length := by omega
      obtain ⟨u,runu,vu⟩ := item hx ix s
      rw [ite_eq_right endx]
      rw [List.drop_eq_getElem_cons ix, ← vu] at same
      by_cases endy : b.len ≤ j.val
      · refine .inl ⟨(out ++ [u.val],next n,next i,j),(bind_ok runu).trans (by rw [ite_eq_left endy]; rfl),by show (next i).val ≤ _; rw [ni ix]; exact ix,lj,
        by show t + 1 ≤ (next i).val + (j).val; rw [ni ix]; omega,(more _).1,(more _).2,?_⟩
        show (out ++ [u.val]) ++ either (xs.drop (next i).val) (ys.drop j.val) = _
        rw [ni ix, List.append_assoc, ← same, List.drop_eq_nil_of_le (as := ys) (by omega), either.eq_3]
        rfl
      have iy : j.val < ys.length := by omega
      obtain ⟨v,runv,vv⟩ := item hy iy s
      rw [List.drop_eq_getElem_cons iy, ← vv, either] at same
      by_cases e : u = v
      · refine .inl ⟨(out ++ [u.val],next n,next i,next j),(bind_ok runu).trans (by
          rw [ite_eq_right endy]; exact (bind_ok runv).trans (by rw [ite_eq_left e]; rfl)),by show (next i).val ≤ _; rw [ni ix]; exact ix,by show (next j).val ≤ _; rw [nj iy]; exact iy,
        by show t + 1 ≤ (next i).val + (next j).val; rw [ni ix, nj iy]; omega,(more _).1,(more _).2,?_⟩
        show (out ++ [u.val]) ++ either (xs.drop (next i).val) (ys.drop (next j).val) = _
        rw [ite_eq_left (congrArg _ e)] at same
        rw [ni ix, nj iy, List.append_assoc, ← same]
        rfl
      have e' : ¬ u.val = v.val := fun h => e (word_eq h)
      rw [ite_eq_right e'] at same
      by_cases below : v < u
      · refine .inl ⟨(out ++ [v.val],next n,i,next j),(bind_ok runu).trans (by
          rw [ite_eq_right endy]; exact (bind_ok runv).trans (by rw [ite_eq_right e, ite_eq_left below]; rfl)),li,by show (next j).val ≤ _; rw [nj iy]; exact iy,
        by show t + 1 ≤ (i).val + (next j).val; rw [nj iy]; omega,(more _).1,(more _).2,?_⟩
        show (out ++ [v.val]) ++ either (xs.drop i.val) (ys.drop (next j).val) = _
        rw [ite_eq_left (show v.val < u.val from below)] at same
        rw [nj iy, List.append_assoc, ← same, List.drop_eq_getElem_cons ix, ← vu]
        rfl
      · refine .inl ⟨(out ++ [u.val],next n,next i,j),(bind_ok runu).trans (by
          rw [ite_eq_right endy]; exact (bind_ok runv).trans (by rw [ite_eq_right e, ite_eq_right below]; rfl)),by show (next i).val ≤ _; rw [ni ix]; exact ix,lj,
        by show t + 1 ≤ (next i).val + (j).val; rw [ni ix]; omega,(more _).1,(more _).2,?_⟩
        show (out ++ [u.val]) ++ either (xs.drop (next i).val) (ys.drop j.val) = _
        rw [ite_eq_right (show ¬ v.val < u.val from below)] at same
        rw [ni ix, List.append_assoc, ← same, List.drop_eq_getElem_cons iy, ← vv]
        rfl) (by
      rintro ⟨out,n,i,j⟩ ⟨li,lj,turns,count,_,same⟩
      simp only at li lj turns same
      refine ⟨count,?_⟩
      rw [← same, List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (as := ys) (by omega), either]
      exact (List.append_nil _).symm)
  obtain ⟨out,n,i,j⟩ := r
  refine (bind_ok run).trans ?_
  show array n out cd s = _
  rw [array_eq q.1, q.2]
/-- The words of a returned array. -/
private theorem answer {xs : List Nat} (small : ∀ x ∈ xs, x < 2^256) (count : xs.length < 2^256) (s : Own) :
    output (arrayBytes xs) s = Run.returns (32 :: xs.length :: xs) s := by
  refine output_words (fun w m => ?_) s
  rcases List.mem_cons.mp m with rfl | m
  · decide
  rcases List.mem_cons.mp m with rfl | m
  · exact count
  · exact small w m

/-! ### The runtime -/

/-- `cast sig` prints the same. -/
theorem selectors : dispatch.methods.map (·.selector) =
    [0x7a60c96f,0x48cd5b93,0x72e7cd6c,0x428c7bee,0x6297206f,0x9ec8b026,0x7cf7d2f5,0x8d80fe50,0xa9333cfc,0xacc0f2f5,0x1daac26e,0x1e100bbc,0x2063165d] := rfl

/-- The numbers of an array that a caller gives. -/
abbrev nums (xs : List U256) : List Nat := xs.map (·.val)

private theorem nums_lt {xs : List U256} : ∀ x ∈ nums xs, x < 2^256 := by
  intro x m
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
  exact y.bound

private theorem runs {m : External.Method} {vs : List AbiValue} {r : Run} (mem : m ∈ dispatch.methods) (canonical : ABI.Canonical m vs)
    (cd : TxCall) (s : Own) (free : cd.value = 0) (h : External.invoked m vs cd (External.input m vs cd) s = r) :
    EVM.Runs (External.input m vs cd) s Verified.code r :=
  h ▸ Verified.encodedCall mem canonical cd s (.inr free)

private theorem lies {cd : TxCall} {off : Nat} {xs : List U256}
    (h : Place.Holds cd (.dynArray (.uint 256)) (Given.words xs) ⟨36+off,ABI.count (Given.words xs)⟩) :
    Lies cd ⟨36+off,ABI.count (Given.words xs)⟩ (nums xs) ∧ (nums xs).length < 2^251 := by
  have room := (Given.words_bytes h).2
  refine ⟨⟨by rw [Given.words_count, List.length_map],fun i hi => ?_⟩,by rw [List.length_map]; omega⟩
  rw [List.getElem_map]
  exact Given.words_at h i (by rw [List.length_map] at hi; exact hi)

private theorem sorted_answer {xs : List U256} {out : List Nat} (same : out.Perm (nums xs)) (count : out.length < 2^256) (cd : TxCall) (s : Own) :
    returnBytes (encoded [.ofWords out]) cd s = Run.returns (32 :: out.length :: out) s := by
  show output (encoded [Arg.ofWords out]) s = _
  rw [array_answer]
  exact answer (fun x m => nums_lt x (same.mem_iff.mp m)) count s

/-- `isSorted`: whether each number is as high as all before it. -/
theorem isSorted_iff (xs : List U256) (short : xs.length < 2^64) (canonical : ABI.Canonical dispatch.methods[0] [Given.words xs]) (cd : TxCall) (s : Own)
    (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[0] [Given.words xs] cd) s Verified.code
      (.returns [if Ascending (nums xs) then 1 else 0] s) := by
  refine runs (List.getElem_mem _) canonical cd s free ?_
  obtain ⟨here,small⟩ := lies (off := 32) (xs := xs)
    (Place.given canonical cd.chain cd.value (cd := External.input dispatch.methods[0] [Given.words xs] cd) rfl).1
  refine (Given.taken (36+32,ABI.count (Given.words xs)) (fun a => isSorted a >>= fun b => pure [boolWord b]) (by rw [Given.words_count]; exact short) _ s).trans ?_
  refine (bind_ok (isSorted_exact _ _ _ s here (by omega))).trans ?_
  show RunWith.pure [boolWord _] s = _
  by_cases h : Ascending (nums xs)
  · rw [ite_eq_left h, (ascends_iff _).mpr h]
    rfl
  · rw [ite_eq_right h, Bool.eq_false_iff.mpr fun e => h ((ascends_iff _).mp e)]
    rfl

/-- `isSortedAndUniquified`: whether each number is above all before it. -/
theorem isSortedAndUniquified_iff (xs : List U256) (short : xs.length < 2^64) (canonical : ABI.Canonical dispatch.methods[1] [Given.words xs]) (cd : TxCall)
    (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[1] [Given.words xs] cd) s Verified.code
      (.returns [if Strict (nums xs) then 1 else 0] s) := by
  refine runs (List.getElem_mem _) canonical cd s free ?_
  obtain ⟨here,small⟩ := lies (off := 32) (xs := xs)
    (Place.given canonical cd.chain cd.value (cd := External.input dispatch.methods[1] [Given.words xs] cd) rfl).1
  refine (Given.taken (36+32,ABI.count (Given.words xs)) (fun a => isSortedAndUniquified a >>= fun b => pure [boolWord b]) (by rw [Given.words_count]; exact short) _ s).trans ?_
  refine (bind_ok (isSortedAndUniquified_exact _ _ _ s here (by omega))).trans ?_
  show RunWith.pure [boolWord _] s = _
  by_cases h : Strict (nums xs)
  · rw [ite_eq_left h, (climbs_iff _).mpr h]
    rfl
  · rw [ite_eq_right h, Bool.eq_false_iff.mpr fun e => h ((climbs_iff _).mp e)]
    rfl

/-- `searchSorted` of an array in order: whether the number is there, and where. -/
theorem searchSorted_finds (xs : List U256) (short : xs.length < 2^64) (needle : U256) (order : Ascending (nums xs))
    (canonical : ABI.Canonical dispatch.methods[2] [Given.words xs,.num needle.val]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ found index, EVM.Runs (External.input dispatch.methods[2] [Given.words xs,.num needle.val] cd) s Verified.code
      (.returns [if found then 1 else 0,index] s) ∧ Found (nums xs) needle.val found index := by
  obtain ⟨here,small⟩ := lies (off := 64) (xs := xs)
    (Place.given canonical cd.chain cd.value (cd := External.input dispatch.methods[2] [Given.words xs,.num needle.val] cd) rfl).1
  obtain ⟨found,index,run,q⟩ := search_exact _ needle _ _ s here (by omega) order
  refine ⟨found,index,runs (List.getElem_mem _) canonical cd s free ?_,q⟩
  have e := congrArg (fun n => searchSorted ⟨36+64,ABI.count (Given.words xs)⟩ n
    (External.input dispatch.methods[2] [Given.words xs,.num needle.val] cd) s) (Given.word_value 1 (64 + ABI.AbiParam.tailSize (.tail (some (.uint 256)) false) (Given.words xs)) needle)
  exact (Given.taken (36+64,ABI.count (Given.words xs)) (fun a => searchSorted a _) (by rw [Given.words_count]; exact short) _ s).trans (e.trans (bind_ok run))

/-- `inSorted` of an array in order: whether the number is there. -/
theorem inSorted_iff (xs : List U256) (short : xs.length < 2^64) (needle : U256) (order : Ascending (nums xs))
    (canonical : ABI.Canonical dispatch.methods[3] [Given.words xs,.num needle.val]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[3] [Given.words xs,.num needle.val] cd) s Verified.code
      (.returns [if needle.val ∈ nums xs then 1 else 0] s) := by
  obtain ⟨here,small⟩ := lies (off := 64) (xs := xs)
    (Place.given canonical cd.chain cd.value (cd := External.input dispatch.methods[3] [Given.words xs,.num needle.val] cd) rfl).1
  obtain ⟨found,index,run,q⟩ := search_exact _ needle _ _ s here (by omega) order
  refine runs (List.getElem_mem _) canonical cd s free ?_
  have e := congrArg (fun n => (inSorted ⟨36+64,ABI.count (Given.words xs)⟩ n >>= fun r => pure [boolWord r] : Tx (List Nat))
    (External.input dispatch.methods[3] [Given.words xs,.num needle.val] cd) s) (Given.word_value 1 (64 + ABI.AbiParam.tailSize (.tail (some (.uint 256)) false) (Given.words xs)) needle)
  refine (Given.taken (36+64,ABI.count (Given.words xs)) (fun a => inSorted a _ >>= fun r => pure [boolWord r]) (by rw [Given.words_count]; exact short) _ s).trans
    (e.trans ((bind_ok ((bind_ok run).trans rfl)).trans ?_))
  show RunWith.pure [boolWord found] s = _
  cases found
  · rw [ite_eq_right fun m => absurd (q.iff.mpr m) (by decide)]
    rfl
  · rw [ite_eq_left (q.iff.mp rfl)]
    rfl

/-- `insertionSort`: the numbers in order, each as often as it was given. -/
theorem insertionSort_sorts (xs : List U256) (short : xs.length < 2^64) (canonical : ABI.Canonical dispatch.methods[4] [Given.words xs])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ out, EVM.Runs (External.input dispatch.methods[4] [Given.words xs] cd) s Verified.code (.returns (32 :: out.length :: out) s) ∧
      Ascending out ∧ out.Perm (nums xs) := by
  have here := (lies (off := 32) (xs := xs)
    (Place.given canonical cd.chain cd.value (cd := External.input dispatch.methods[4] [Given.words xs] cd) rfl).1).1
  have count : (nums xs).length = xs.length := List.length_map _
  obtain ⟨t,run,order,same⟩ := insertionSort_ok _ _ _ s here (by omega)
  refine ⟨numbers t,runs (List.getElem_mem _) canonical cd s free ?_,order,same⟩
  refine (Given.taken (36+32,ABI.count (Given.words xs)) (fun a => insertionSort a) (by rw [Given.words_count]; exact short) _ s).trans ?_
  exact run.trans (sorted_answer same (by rw [same.length_eq]; omega) _ s)

/-- `sort`: the same, by another way for more than 24 numbers. -/
theorem sort_sorts (xs : List U256) (short : xs.length < 2^64) (canonical : ABI.Canonical dispatch.methods[5] [Given.words xs])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ out, EVM.Runs (External.input dispatch.methods[5] [Given.words xs] cd) s Verified.code (.returns (32 :: out.length :: out) s) ∧
      Ascending out ∧ out.Perm (nums xs) := by
  have here := (lies (off := 32) (xs := xs)
    (Place.given canonical cd.chain cd.value (cd := External.input dispatch.methods[5] [Given.words xs] cd) rfl).1).1
  have count : (nums xs).length = xs.length := List.length_map _
  obtain ⟨t,run,order,same⟩ := sort_ok _ _ _ s here (by omega)
  refine ⟨numbers t,runs (List.getElem_mem _) canonical cd s free ?_,order,same⟩
  refine (Given.taken (36+32,ABI.count (Given.words xs)) (fun a => sort a) (by rw [Given.words_count]; exact short) _ s).trans ?_
  exact run.trans (sorted_answer same (by rw [same.length_eq]; omega) _ s)

/-- `hasDuplicate`: whether a number is there twice. The table has more than two
    slots for each number, hence the bound. -/
theorem hasDuplicate_iff (xs : List U256) (short : xs.length < 2^63) (canonical : ABI.Canonical dispatch.methods[6] [Given.words xs])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[6] [Given.words xs] cd) s Verified.code
      (.returns [if (nums xs).Nodup then 0 else 1] s) := by
  have here := (lies (off := 32) (xs := xs)
    (Place.given canonical cd.chain cd.value (cd := External.input dispatch.methods[6] [Given.words xs] cd) rfl).1).1
  have count : (nums xs).length = xs.length := List.length_map _
  refine runs (List.getElem_mem _) canonical cd s free ?_
  refine (Given.taken (36+32,ABI.count (Given.words xs)) (fun a => hasDuplicate a >>= fun b => pure [boolWord b])
    (by rw [Given.words_count]; show xs.length < 2^64; omega) _ s).trans ?_
  refine (bind_ok (hasDuplicate_exact _ _ _ s here (by omega))).trans ?_
  show RunWith.pure [boolWord _] s = _
  by_cases h : (nums xs).Nodup
  · rw [ite_eq_left h, decide_eq_true h]
    rfl
  · rw [ite_eq_right h, decide_eq_false h]
    rfl

/-- `copy`: the array itself. It is less than 2^64 bytes. -/
theorem copy_runs (xs : List U256) (short : xs.length < 2^59) (canonical : ABI.Canonical dispatch.methods[7] [Given.words xs])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[7] [Given.words xs] cd) s Verified.code (.returns (32 :: xs.length :: nums xs) s) := by
  have here := (lies (off := 32) (xs := xs)
    (Place.given canonical cd.chain cd.value (cd := External.input dispatch.methods[7] [Given.words xs] cd) rfl).1).1
  have count : (nums xs).length = xs.length := List.length_map _
  refine runs (List.getElem_mem _) canonical cd s free ?_
  refine (Given.taken (36+32,ABI.count (Given.words xs)) (fun a => copy a) (by rw [Given.words_count]; show xs.length < 2^64; omega) _ s).trans ?_
  refine (copy_exact _ _ _ s here (by omega) (by show 36 + 32 + 32 * (nums xs).length < 2^256; omega)).trans ((answer nums_lt (by omega) s).trans ?_)
  rw [count]

/-- `reverse`: the numbers from the last to the first. -/
theorem reverse_runs (xs : List U256) (short : xs.length < 2^64) (canonical : ABI.Canonical dispatch.methods[8] [Given.words xs])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[8] [Given.words xs] cd) s Verified.code
      (.returns (32 :: xs.length :: (nums xs).reverse) s) := by
  have here := (lies (off := 32) (xs := xs)
    (Place.given canonical cd.chain cd.value (cd := External.input dispatch.methods[8] [Given.words xs] cd) rfl).1).1
  have count : (nums xs).length = xs.length := List.length_map _
  refine runs (List.getElem_mem _) canonical cd s free ?_
  refine (Given.taken (36+32,ABI.count (Given.words xs)) (fun a => reverse a) (by rw [Given.words_count]; exact short) _ s).trans ?_
  refine (reverse_exact _ _ _ s here (by omega)).trans ((answer (fun x m => nums_lt x (List.mem_reverse.mp m)) ?_ s).trans ?_)
  · rw [List.length_reverse]; omega
  · rw [List.length_reverse, count]

/-- `uniquifySorted` of an array in order: each of its numbers once, in order. -/
theorem uniquifySorted_runs (xs : List U256) (short : xs.length < 2^64) (order : Ascending (nums xs))
    (canonical : ABI.Canonical dispatch.methods[9] [Given.words xs]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ out, EVM.Runs (External.input dispatch.methods[9] [Given.words xs] cd) s Verified.code (.returns (32 :: out.length :: out) s) ∧
      Strict out ∧ ∀ x, x ∈ out ↔ x ∈ nums xs := by
  have here := (lies (off := 32) (xs := xs)
    (Place.given canonical cd.chain cd.value (cd := External.input dispatch.methods[9] [Given.words xs] cd) rfl).1).1
  have count : (nums xs).length = xs.length := List.length_map _
  have few := unique_length (nums xs)
  obtain ⟨a,b⟩ := unique_spec order
  refine ⟨unique (nums xs),runs (List.getElem_mem _) canonical cd s free ?_,a,b⟩
  refine (Given.taken (36+32,ABI.count (Given.words xs)) (fun a => uniquifySorted a) (by rw [Given.words_count]; exact short) _ s).trans ?_
  exact (uniquifySorted_exact _ _ _ s here (by omega)).trans (answer (fun x m => nums_lt x ((b x).mp m)) (by omega) s)

/-- `difference` of two arrays that are in order and have no number twice: what is in the first and not in the second,
    in order and once. -/
theorem difference_runs (xs ys : List U256) (small : xs.length + ys.length < 2^64) (hx : Strict (nums xs)) (hy : Strict (nums ys))
    (canonical : ABI.Canonical dispatch.methods[10] [Given.words xs,Given.words ys]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ out, EVM.Runs (External.input dispatch.methods[10] [Given.words xs,Given.words ys] cd) s Verified.code
      (.returns (32 :: out.length :: out) s) ∧ Strict out ∧ ∀ x, x ∈ out ↔ x ∈ nums xs ∧ x ∉ nums ys := by
  have given := Place.given canonical cd.chain cd.value (cd := External.input dispatch.methods[10] [Given.words xs,Given.words ys] cd) rfl
  have here := (lies (off := 64) (xs := xs) given.1).1
  have there := (lies (off := 64 + ABI.AbiParam.tailSize (.tail (some (.uint 256)) false) (Given.words xs)) (xs := ys) given.2.1).1
  have cx : (nums xs).length = xs.length := List.length_map _
  have cy : (nums ys).length = ys.length := List.length_map _
  have few := minus_length (nums xs) (nums ys)
  obtain ⟨a,b⟩ := minus_spec hx hy
  refine ⟨minus (nums xs) (nums ys),runs (List.getElem_mem _) canonical cd s free ?_,a,b⟩
  refine (Given.taken (36+64,ABI.count (Given.words xs)) (fun a => (External.sized (36+_,ABI.count (Given.words ys))).toTx >>= fun b => difference a b)
    (by rw [Given.words_count]; show xs.length < 2^64; omega) _ s).trans ?_
  refine (Given.taken (36+_,ABI.count (Given.words ys)) (fun b => difference _ b) (by rw [Given.words_count]; show ys.length < 2^64; omega) _ s).trans ?_
  exact (difference_exact _ _ _ _ _ s here there (by omega)).trans
    (answer (fun x m => nums_lt x ((b x).mp m).1) (by omega) s)

/-- `intersection` of two arrays that are in order and have no number twice: what is in both,
    in order and once. -/
theorem intersection_runs (xs ys : List U256) (small : xs.length + ys.length < 2^64) (hx : Strict (nums xs)) (hy : Strict (nums ys))
    (canonical : ABI.Canonical dispatch.methods[11] [Given.words xs,Given.words ys]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ out, EVM.Runs (External.input dispatch.methods[11] [Given.words xs,Given.words ys] cd) s Verified.code
      (.returns (32 :: out.length :: out) s) ∧ Strict out ∧ ∀ x, x ∈ out ↔ x ∈ nums xs ∧ x ∈ nums ys := by
  have given := Place.given canonical cd.chain cd.value (cd := External.input dispatch.methods[11] [Given.words xs,Given.words ys] cd) rfl
  have here := (lies (off := 64) (xs := xs) given.1).1
  have there := (lies (off := 64 + ABI.AbiParam.tailSize (.tail (some (.uint 256)) false) (Given.words xs)) (xs := ys) given.2.1).1
  have cx : (nums xs).length = xs.length := List.length_map _
  have cy : (nums ys).length = ys.length := List.length_map _
  have few := both_length (nums xs) (nums ys)
  obtain ⟨a,b⟩ := both_spec hx hy
  refine ⟨both (nums xs) (nums ys),runs (List.getElem_mem _) canonical cd s free ?_,a,b⟩
  refine (Given.taken (36+64,ABI.count (Given.words xs)) (fun a => (External.sized (36+_,ABI.count (Given.words ys))).toTx >>= fun b => intersection a b)
    (by rw [Given.words_count]; show xs.length < 2^64; omega) _ s).trans ?_
  refine (Given.taken (36+_,ABI.count (Given.words ys)) (fun b => intersection _ b) (by rw [Given.words_count]; show ys.length < 2^64; omega) _ s).trans ?_
  exact (intersection_exact _ _ _ _ _ s here there (by omega)).trans
    (answer (fun x m => nums_lt x ((b x).mp m).1) (by omega) s)

/-- `union` of two arrays that are in order and have no number twice: what is in one of them or in both,
    in order and once. -/
theorem union_runs (xs ys : List U256) (small : xs.length + ys.length < 2^64) (hx : Strict (nums xs)) (hy : Strict (nums ys))
    (canonical : ABI.Canonical dispatch.methods[12] [Given.words xs,Given.words ys]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ out, EVM.Runs (External.input dispatch.methods[12] [Given.words xs,Given.words ys] cd) s Verified.code
      (.returns (32 :: out.length :: out) s) ∧ Strict out ∧ ∀ x, x ∈ out ↔ x ∈ nums xs ∨ x ∈ nums ys := by
  have given := Place.given canonical cd.chain cd.value (cd := External.input dispatch.methods[12] [Given.words xs,Given.words ys] cd) rfl
  have here := (lies (off := 64) (xs := xs) given.1).1
  have there := (lies (off := 64 + ABI.AbiParam.tailSize (.tail (some (.uint 256)) false) (Given.words xs)) (xs := ys) given.2.1).1
  have cx : (nums xs).length = xs.length := List.length_map _
  have cy : (nums ys).length = ys.length := List.length_map _
  have few := either_length (nums xs) (nums ys)
  obtain ⟨a,b⟩ := either_spec hx hy
  refine ⟨either (nums xs) (nums ys),runs (List.getElem_mem _) canonical cd s free ?_,a,b⟩
  refine (Given.taken (36+64,ABI.count (Given.words xs)) (fun a => (External.sized (36+_,ABI.count (Given.words ys))).toTx >>= fun b => union a b)
    (by rw [Given.words_count]; show xs.length < 2^64; omega) _ s).trans ?_
  refine (Given.taken (36+_,ABI.count (Given.words ys)) (fun b => union _ b) (by rw [Given.words_count]; show ys.length < 2^64; omega) _ s).trans ?_
  exact (union_exact _ _ _ _ _ s here there (by omega)).trans
    (answer (fun x m => ((b x).mp m).elim (nums_lt x) (nums_lt x)) (by omega) s)

/-- info: 'Sorted.isSorted_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms isSorted_iff

/-- info: 'Sorted.isSortedAndUniquified_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms isSortedAndUniquified_iff

/-- info: 'Sorted.searchSorted_finds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchSorted_finds

/-- info: 'Sorted.inSorted_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms inSorted_iff

/-- info: 'Sorted.insertionSort_sorts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms insertionSort_sorts

/-- info: 'Sorted.sort_sorts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sort_sorts

/-- info: 'Sorted.hasDuplicate_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hasDuplicate_iff

/-- info: 'Sorted.copy_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms copy_runs

/-- info: 'Sorted.reverse_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reverse_runs

/-- info: 'Sorted.uniquifySorted_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms uniquifySorted_runs

/-- info: 'Sorted.difference_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms difference_runs

/-- info: 'Sorted.intersection_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms intersection_runs

/-- info: 'Sorted.union_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms union_runs

end Sorted
