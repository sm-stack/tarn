import Tarn.Tx.Procedure

namespace Tarn.Tx.Procedure.ArrayCall
open DAG Kernel

/-- The semantic operands of a fixed update. The addresses and the
    cursor are checked separately in the caller and the child. -/
private def inputs (fixed : Bool) : Grow → Option (List Nat)
  | .done _ => some []
  | .next _ ys => some ys
  | .peek _ i _ _ _ p | .read (.data _ i) _ p => (inputs fixed p).map (i :: ·)
  | .poke 0 i _ _ x p => (inputs fixed p).map (i :: x :: ·)
  | .put x _ p | .part _ x _ _ p => if fixed then none else (inputs fixed p).map (x :: ·)
  | .fork i a b => do
    return i :: ((← inputs fixed a) ++ (← inputs fixed b))
  | .loop h _ _ b p => do
    return h.count :: (h.xs ++ (← inputs fixed b) ++ (← inputs fixed p))
  | .take front _ (.hash _) p => do
    return front.lead.args ++ front.extra.map Prod.fst ++ (← inputs fixed p)
  | .built _ _ _ b front (.hash _) p | .built _ _ _ b front .close p => do
    return front.lead.args ++ (← inputs false b) ++ (← inputs fixed p)
  | _ => none

def operands := inputs true

def Bytes (bs : List Nat) := ∀ b ∈ bs, b < 256

/-- Only the bound words may change. The output is still a byte array
    of the original length, even when a turn performs no store. -/
structure Updated (ids : List Nat) (e u : Env) (fixed : Bool := true) : Prop where
  bounded : Bounded u
  bytes : Bytes (contents u)
  lower : unders u = unders e
  len : fixed = true → (contents u).length = (contents e).length
  same : Same ids (refill e u.arr) u

private theorem Updated.chain {e a u xs ys zs fixed}
    (h : Updated xs e a fixed) (k : Updated ys a u fixed)
    (left : ∀ i ∈ xs, i ∈ zs) (right : ∀ i ∈ ys, i ∈ zs) : Updated zs e u fixed :=
  ⟨k.bounded,k.bytes,k.lower.trans h.lower,fun hfix => (k.len hfix).trans (h.len hfix),
    (same_refill h.same u.arr).trans k.same left right⟩

private theorem splice_bytes {bs : List Nat} (h : Bytes bs) (i x : Nat) :
    Bytes (splice bs i (bytesOf 32 x)) := by
  intro b hb
  rcases List.mem_append.mp (List.mem_of_mem_take hb) with l | r
  · exact h b (List.mem_of_mem_take l)
  rcases List.mem_append.mp r with l | r
  · exact bytesOf_lt _ _ _ l
  exact h b (List.mem_of_mem_drop r)

/-- A local body is independent of the original world and continuation. -/
def Writes (p : Grow) (g : Nodes) (cd : TxCall) (e u : Env) : Prop :=
  ∀ call : TxCall, cd.chain = call.chain → ∀ ex o k s, p.run (value g cd) call ex o k e s = k u s

/-- The fixed length is the exit value of the allocation loop.
    It may be used in an address or an ordinary scalar expression.
    Even temporary turn variables must leave its slot alone. -/
structure Length where
  slot : Nat
  count : Nat

def Length.holds (n : Length) (e : Env) := e.word n.slot = n.count

theorem Length.keep {n : Length} {e u : Env} {xs} (h : n.holds e)
    (same : Same xs e u) (safe : n.slot ∉ xs) : n.holds u := by
  obtain ⟨_,rfl,eq⟩ := same
  exact (eq _ safe).trans h

def Length.safe (n : Length) : Grow → Bool
  | .peek _ _ _ _ j p | .read _ j p => decide (n.slot ∉ [j]) && n.safe p
  | .poke _ _ _ _ _ p | .put _ _ p | .part _ _ _ _ p => n.safe p
  | .built _ _ _ b _ o p =>
    decide (n.slot ∉ b.binds ++ o.binds) && n.safe b && n.safe p
  | .take _ _ o p => decide (n.slot ∉ o.binds) && n.safe p
  | .fork _ a b => n.safe a && n.safe b
  | .loop h _ _ b p => decide (n.slot ∉ h.ids) && n.safe b && n.safe p
  | .next .. | .done .. => true
  | _ => false

variable {len : Length}

private def Update (len : Length) (fixed : Bool) (p : Grow) (g : Nodes) (cd : TxCall) :=
  ∀ e, Bounded e → len.holds e → Bytes (contents e) →
    ∃ u, Updated p.binds e u fixed ∧ Writes p g cd e u

private theorem one {p g cd e u fixed} (next : Update len fixed p g cd)
    {j} (live : len.holds e) (safe : len.slot ∉ [j]) (bound : Bounded e) (bytes : Bytes (contents e)) (eq : u < W) :
    ∃ a, Updated (j::p.binds) e a fixed ∧ Writes p g cd (bindWord e j u) a := by
  have h : Updated [j] e (bindWord e j u) fixed :=
    ⟨bind_lt bound _ eq,bytes,rfl,fun _ => rfl,same_bind _ _ _⟩
  obtain ⟨a,k,x⟩ := next _ h.bounded (Length.keep live h.same safe) h.bytes
  exact ⟨a,h.chain k (by simp) (fun _ => List.mem_cons_of_mem _),x⟩

private theorem loop {g cd b p fixed} (pace : Pace) (h : Head) (top : Nat) (gw : g.all wordy = true)
    (safe : len.slot ∉ h.ids)
    (turn : Update len fixed b g cd) (rest : Update len fixed p g cd) :
    Update len fixed (.loop h top pace b p) g cd := by
  intro e he live bytes
  let n := value g cd e h.count
  have hn : n < W := value_lt gw he cd _
  let start (j : Nat) (ys bs : List Nat) us := refill (h.env e j ys) (topped bs us)
  have valid (j : Nat) (hj : j ≤ n) (ys bs : List Nat) us : Bounded (start j ys bs us) :=
    carry_lt _ _ (bind_lt he _ (Nat.lt_of_le_of_lt hj hn))
  have fixedLength (j ys bs us) : len.holds (start j ys bs us) :=
    Length.keep (u := h.env e j ys) live ((same_bind e h.i j).trans (same_carry _ h.js ys)
      (zs := h.ids) (by simp [Head.ids]) (fun _ => List.mem_cons_of_mem _)) safe
  let run (c : TxCall) (ex : Extra) (o k : Tail) :=
    grow (fun m ys bs us next => b.run (value g cd) c ex
      (fun u => p.run (value g cd) c ex o k (start m (h.js.map u.word) (contents u) (unders u)))
      (fun u => next (h.js.map u.word) (contents u) (unders u)) (start m ys bs us))
      (fun ys bs us => p.run (value g cd) c ex o k (start n ys bs us)) n
  have steps (r : Nat) (ys bs : List Nat) us (hb : Bytes bs) (under : us = unders e) (len : fixed = true → bs.length = (contents e).length) :
      ∃ u, Updated (h.ids ++ p.binds) e u fixed ∧
        ∀ c : TxCall, cd.chain = c.chain → ∀ ex o k s, run c ex o k r ys bs us s = k u s := by
    induction r generalizing ys bs us with
    | zero =>
      have h0 : Updated h.ids e (start n ys bs us) fixed := by
        refine ⟨valid _ (Nat.le_refl _) _ _ _,hb,under,len,?_⟩
        exact same_refill ((same_bind e h.i n).trans (same_carry _ h.js ys)
          (zs := h.ids) (by simp [Head.ids]) (fun _ => List.mem_cons_of_mem _)) _
      obtain ⟨u,hu,x⟩ := rest _ h0.bounded (fixedLength ..) h0.bytes
      exact ⟨u,h0.chain hu (fun _ => List.mem_append_left _) (fun _ => List.mem_append_right _),x⟩
    | succ r ih =>
      obtain ⟨a,ha,x⟩ := turn (start (n - min (r+1) n) ys bs us) (valid _ (Nat.sub_le _ _) _ _ _) (fixedLength ..) hb
      obtain ⟨u,hu,l⟩ := ih (h.js.map a.word) (contents a) (unders a) ha.bytes (ha.lower.trans under)
        (fun hfix => (ha.len hfix).trans (len hfix))
      refine ⟨u,hu,?_⟩
      intro call chain ex o k s
      unfold run
      rw [grow,x call chain]
      exact l call chain ex o k s
  exact steps n (h.xs.map (value g cd e)) (contents e) (unders e) bytes rfl (fun _ => rfl)

private theorem update {g} {cd : TxCall} {fixed} (gw : g.all wordy = true) (p : Grow) {ids}
    (safe : len.safe p = true) (ops : inputs fixed p = some ids) : Update len fixed p g cd := by
  induction p generalizing ids fixed <;> try solve | cases ops
  case done =>
    intro e he live hb
    exact ⟨e,⟨he,hb,rfl,fun _ => rfl,.refl _ _⟩,fun _ _ _ _ _ _ => rfl⟩
  case next js ys =>
    cases ops
    intro e he live hb
    let vs := ys.map (value g cd e)
    have small : ∀ x ∈ vs, x < W := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact value_lt gw he _ i
    refine ⟨assign e js vs,⟨assign_lt _ _ he small,?_,?_,?_,?_⟩,fun _ _ _ _ _ _ => rfl⟩
    · have a := same_assign e js vs
      obtain ⟨_,h,_⟩ := a
      rw [h]; exact hb
    · obtain ⟨_,h,_⟩ := same_assign e js vs
      rw [h]
    · obtain ⟨_,h,_⟩ := same_assign e js vs
      rw [h]; exact fun _ => rfl
    · have same := same_assign e js vs
      obtain ⟨_,h,_⟩ := same_assign e js vs
      rw [h] at same ⊢
      exact same
  case peek d i n a j p ih =>
    obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp ops
    obtain ⟨free,tail⟩ := Bool.and_eq_true_iff.mp safe
    have next := ih tail h
    intro e he live hb
    obtain ⟨u,hu,l⟩ := one (j := j) next live (of_decide_eq_true free) he hb
      (u := cellOf (e.arr d) (value g cd e i)) (loadWord_lt _ _)
    exact ⟨u,hu,l⟩
  case read q j p ih =>
    cases q <;> try cases ops
    rename_i table i
    obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp ops
    obtain ⟨free,tail⟩ := Bool.and_eq_true_iff.mp safe
    have next := ih tail h
    intro e he live hb
    obtain ⟨u,hu,l⟩ := one (j := j) next live (of_decide_eq_true free) he hb
      (u := table.getD (value g cd e i) 0 % W) (Nat.mod_lt _ (by decide))
    exact ⟨u,hu,l⟩
  case poke d i n a x p ih =>
    cases d with
    | succ => cases ops
    | zero =>
      obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp ops
      have next := ih safe h
      intro e he live hb
      let bs := splice (contents e) (32 * value g cd e i) (bytesOf 32 (value g cd e x))
      have now : Updated p.binds e (lay e bs) fixed :=
        ⟨he,splice_bytes hb _ _,rfl,fun _ => splice_length ..,.refl _ _⟩
      obtain ⟨u,hu,l⟩ := next _ now.bounded live now.bytes
      exact ⟨u,now.chain hu (fun _ h => h) (fun _ h => h),l⟩
  case put x stop p ih =>
    cases fixed with
    | true => cases ops
    | false =>
      obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp ops
      have next := ih safe h
      intro e he live hb
      let bs := contents e ++ bytesOf 32 (value g cd e x)
      have now : Updated p.binds e (lay e bs) false := by
        refine ⟨he,?_,rfl,nofun,.refl _ _⟩
        intro v hv
        exact (List.mem_append.mp hv).elim (hb v) (bytesOf_lt _ _ _)
      obtain ⟨u,hu,l⟩ := next _ now.bounded live now.bytes
      exact ⟨u,now.chain hu (fun _ h => h) (fun _ h => h),l⟩
  case part n x y stop p ih =>
    cases fixed with
    | true => cases ops
    | false =>
      obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp ops
      have next := ih safe h
      intro e he live hb
      let bs := contents e ++ bytesOf n (value g cd e x)
      have now : Updated p.binds e (lay e bs) false := by
        refine ⟨he,?_,rfl,nofun,.refl _ _⟩
        intro v hv
        exact (List.mem_append.mp hv).elim (hb v) (bytesOf_lt _ _ _)
      obtain ⟨u,hu,l⟩ := next _ now.bounded live now.bytes
      exact ⟨u,now.chain hu (fun _ h => h) (fun _ h => h),l⟩
  case fork i a b left right =>
    rw [inputs] at ops
    obtain ⟨as,ha,ops⟩ := Option.bind_eq_some_iff.mp ops
    obtain ⟨bs,hb,ops⟩ := Option.bind_eq_some_iff.mp ops
    cases ops
    intro e he live bytes
    obtain ⟨safeA,safeB⟩ := Bool.and_eq_true_iff.mp safe
    by_cases test : value g cd e i = 0
    · obtain ⟨u,hu,x⟩ := right safeB hb e he live bytes
      refine ⟨u,⟨hu.bounded,hu.bytes,hu.lower,hu.len,hu.same.trans (.refl [] _)
        (fun _ => List.mem_append_right _) (by simp)⟩,?_⟩
      intro call chain ex o k s
      simpa only [Grow.run,test,ite_true] using x call chain ex o k s
    · obtain ⟨u,hu,x⟩ := left safeA ha e he live bytes
      refine ⟨u,⟨hu.bounded,hu.bytes,hu.lower,hu.len,hu.same.trans (.refl [] _)
        (fun _ => List.mem_append_left _) (by simp)⟩,?_⟩
      intro call chain ex o k s
      simpa only [Grow.run,test,ite_false] using x call chain ex o k s
  case take front n out p ih =>
    cases out <;> try cases ops
    rename_i j
    rw [inputs] at ops
    obtain ⟨xs,hx,ops⟩ := Option.bind_eq_some_iff.mp ops
    cases ops
    obtain ⟨free,tail⟩ := Bool.and_eq_true_iff.mp safe
    have rest := ih tail hx
    intro e he live bytes
    let bs := gathered e.arr front.span.1 front.span.2
    let digest := cd.chain.hash (front.lead.bytes (value g cd e) ++ trailing (value g cd e) bs front.extra) % W
    obtain ⟨u,hu,x⟩ := one (u := digest) (j := j) rest live (of_decide_eq_true free) he bytes (Nat.mod_lt _ (by decide))
    refine ⟨u,hu,?_⟩
    intro call chain ex o k s
    simp only [Grow.run,Out.eval,← chain]
    exact x call chain ex o k s
  case built start room wide b front out p ib ip =>
    have kinds : out = .close ∨ ∃ j, out = .hash j := by
      cases out <;> first | cases ops | simp
    have ops : (do
        return front.lead.args ++ (← inputs false b) ++ (← inputs fixed p)) = some ids := by
      rcases kinds with rfl | ⟨j,rfl⟩ <;> exact ops
    obtain ⟨xs,hx,ops⟩ := Option.bind_eq_some_iff.mp ops
    obtain ⟨ys,hy,ops⟩ := Option.bind_eq_some_iff.mp ops
    cases ops
    simp only [Length.safe,Bool.and_eq_true,decide_eq_true_eq] at safe
    obtain ⟨⟨free,lb⟩,lp⟩ := safe
    have body := ib lb hx
    have rest := ip lp hy
    intro e he live bytes
    let across := wide.isNone && front.across
    let initial := refill e (if across then e.arr else topped [] e.arr)
    have init : Bytes (contents initial) := by
      unfold initial
      split
      · exact bytes
      · exact fun _ h => nomatch h
    obtain ⟨a,ha,l⟩ := body initial he live init
    have lower : (if across then e.arr else unders a) = e.arr := by
      rw [ha.lower]
      unfold initial
      split <;> rfl
    rcases kinds with rfl | ⟨j,rfl⟩
    · have changed : Updated (b.binds ++ Out.close.binds) e (refill a e.arr) fixed :=
        ⟨ha.bounded,bytes,rfl,fun _ => rfl,by simp only [Out.binds,List.append_nil]; exact same_refill ha.same e.arr⟩
      obtain ⟨u,hu,x⟩ := rest _ changed.bounded (Length.keep live changed.same free) bytes
      dsimp only [initial,across] at l lower
      refine ⟨u,changed.chain hu (fun _ => List.mem_append_left _) (fun _ => List.mem_append_right _),?_⟩
      intro call chain ex o k s
      simp only [Grow.run,l call chain,Out.eval,lower]
      exact x call chain ex o k s
    let digest := cd.chain.hash (front.lead.bytes (value g cd a) ++ contents a) % W
    let v := refill (bindWord a j digest) e.arr
    have changed : Updated (b.binds ++ [j]) e v fixed := by
      refine ⟨bind_lt ha.bounded _ (Nat.mod_lt _ (by decide : 0 < W)),bytes,rfl,fun _ => rfl,?_⟩
      exact (same_refill ha.same e.arr).trans (same_refill (same_bind a j digest) e.arr)
        (fun _ => List.mem_append_left _) (fun _ => List.mem_append_right _)
    obtain ⟨u,hu,x⟩ := rest v changed.bounded (Length.keep live changed.same free) bytes
    have back (n : Nat) :
        (if wide.isNone && front.across then e.arr else unders (bindWord a j n)) = e.arr := lower
    dsimp only [initial,across] at l lower
    refine ⟨u,changed.chain hu (fun _ => List.mem_append_left _) (fun _ => List.mem_append_right _),?_⟩
    intro call chain ex o k s
    simp only [Grow.run,l call chain,Out.eval,← chain,back]
    exact x call chain ex o k s
  case loop h top pace b p ib ip =>
    rw [inputs] at ops
    obtain ⟨ys,hy,ops⟩ := Option.bind_eq_some_iff.mp ops
    obtain ⟨zs,hz,ops⟩ := Option.bind_eq_some_iff.mp ops
    cases ops
    simp only [Length.safe,Bool.and_eq_true,decide_eq_true_eq] at safe
    exact loop pace h top gw safe.1.1 (ib safe.1.2 hy) (ip safe.2 hz)

/-- The parent continues with the exact environment returned by the
    child. The continuation may observe the new array and carried words. -/
theorem run_update {g p ids e count} {cd : TxCall}
    (gw : g.all wordy = true) (ops : operands p = some ids)
    (safe : len.safe p = true) (live : len.holds e)
    (he : Bounded e) (hb : Bytes (contents e))
    (len : (contents e).length = 32 * count) :
    ∃ u ys, Updated p.binds e u ∧ ys.length = count ∧ contents u = wordsBytes ys ∧
      Writes p g cd e u ∧
      ∀ call : TxCall, cd.chain = call.chain → p.eval (value g cd) call {} (fun a => output (contents a)) e EVM.blank =
        Run.returns ys EVM.blank := by
  obtain ⟨u,hu,l⟩ := update (cd := cd) gw p safe ops e he live hb
  have size := (hu.len rfl).trans len
  have answer := returned_output hu.bytes EVM.blank
  simp only [output,size,Nat.mul_mod_right,ite_true,Nat.mul_div_cancel_left _ (by decide : 0 < 32),
    returnedBytes,Option.some.injEq,Prod.mk.injEq,and_true] at answer
  refine ⟨u,_,hu,?_,answer.symm,l,?_⟩
  · have h := congrArg List.length answer
    rw [wordsBytes_length,size] at h
    omega
  intro call chain
  unfold Grow.eval
  rw [l call chain]
  simp only [output,size,Nat.mul_mod_right,ite_true,Nat.mul_div_cancel_left _ (by decide : 0 < 32)]

end Tarn.Tx.Procedure.ArrayCall
