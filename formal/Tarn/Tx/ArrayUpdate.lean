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
  | .put x _ p => if fixed then none else (inputs fixed p).map (x :: ·)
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
  ∀ ex o k s, p.run (value g cd) cd ex o k e s = k u s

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
  | .poke _ _ _ _ _ p | .put _ _ p => n.safe p
  | .built _ _ _ b _ o p =>
    decide (n.slot ∉ b.binds ++ o.binds) && n.safe b && n.safe p
  | .take _ _ o p => decide (n.slot ∉ o.binds) && n.safe p
  | .fork _ a b => n.safe a && n.safe b
  | .loop h _ _ b p => decide (n.slot ∉ h.ids) && n.safe b && n.safe p
  | .next .. | .done .. => true
  | _ => false

variable {len : Length}

def Agrees (len : Length) (g f : Nodes) (cd call : TxCall) (ids : List Nat) : Prop :=
  ∀ e, len.holds e → ∀ i ∈ ids, value g cd e i = value f call e i

private theorem mapped {g f cd call ids} (h : Agrees len g f cd call ids)
    {e} (he : len.holds e) (xs : List Nat) (mem : ∀ j ∈ xs, j ∈ ids) :
    xs.map (value g cd e) = xs.map (value f call e) :=
  List.map_congr_left fun i hi => h e he i (mem i hi)

private theorem lead_eq {g f cd call} {l : Lead} {a}
    (agree : Agrees len g f cd call l.args) (ha : len.holds a) :
    l.bytes (value g cd a) = l.bytes (value f call a) := by
  have vals := mapped agree ha l.xs (fun _ => List.mem_append_right _)
  unfold Lead.bytes
  rw [vals]
  split
  · rfl
  · rename_i sel h
    rw [agree a ha sel (by simp [Lead.args,h])]

private theorem extra_eq {g f cd call} {a} {xs : List (Nat × Nat)}
    (agree : Agrees len g f cd call (xs.map Prod.fst)) (ha : len.holds a) (bs) :
    trailing (value g cd a) bs xs = trailing (value f call a) bs xs := by
  induction xs generalizing bs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons] at agree
    rw [trailing,trailing,agree a ha _ List.mem_cons_self]
    exact ih (fun e he i hi => agree e he i (List.mem_cons_of_mem _ hi)) _

private def Update (len : Length) (fixed : Bool) (p : Grow) (g f : Nodes) (cd call : TxCall) :=
  ∀ e, Bounded e → len.holds e → Bytes (contents e) →
    ∃ u, Updated p.binds e u fixed ∧ Writes p g cd e u ∧ Writes p f call e u

private theorem one {p g f cd call e u fixed} (next : Update len fixed p g f cd call)
    {j} (live : len.holds e) (safe : len.slot ∉ [j]) (bound : Bounded e) (bytes : Bytes (contents e)) (eq : u < W) :
    ∃ a, Updated (j::p.binds) e a fixed ∧ Writes p g cd (bindWord e j u) a ∧
      Writes p f call (bindWord e j u) a := by
  have h : Updated [j] e (bindWord e j u) fixed :=
    ⟨bind_lt bound _ eq,bytes,rfl,fun _ => rfl,same_bind _ _ _⟩
  obtain ⟨a,k,x,y⟩ := next _ h.bounded (Length.keep live h.same safe) h.bytes
  exact ⟨a,h.chain k (by simp) (fun _ => List.mem_cons_of_mem _),x,y⟩

private theorem loop {g f cd call b p fixed} (pace : Pace) (h : Head) (top : Nat) (gw : g.all wordy = true)
    (safe : len.slot ∉ h.ids)
    (count : ∀ e, len.holds e → value g cd e h.count = value f call e h.count)
    (init : ∀ e, len.holds e → h.xs.map (value g cd e) = h.xs.map (value f call e))
    (turn : Update len fixed b g f cd call) (rest : Update len fixed p g f cd call) :
    Update len fixed (.loop h top pace b p) g f cd call := by
  intro e he live bytes
  let n := value g cd e h.count
  have hn : n < W := value_lt gw he cd _
  let start (j : Nat) (ys bs : List Nat) us := refill (h.env e j ys) (topped bs us)
  have valid (j : Nat) (hj : j ≤ n) (ys bs : List Nat) us : Bounded (start j ys bs us) :=
    carry_lt _ _ (bind_lt he _ (Nat.lt_of_le_of_lt hj hn))
  have fixedLength (j ys bs us) : len.holds (start j ys bs us) :=
    Length.keep (u := h.env e j ys) live ((same_bind e h.i j).trans (same_carry _ h.js ys)
      (zs := h.ids) (by simp [Head.ids]) (fun _ => List.mem_cons_of_mem _)) safe
  let run (a : Nodes) (c : TxCall) (ex : Extra) (o k : Tail) :=
    grow (fun m ys bs us next => b.run (value a c) c ex
      (fun u => p.run (value a c) c ex o k (start m (h.js.map u.word) (contents u) (unders u)))
      (fun u => next (h.js.map u.word) (contents u) (unders u)) (start m ys bs us))
      (fun ys bs us => p.run (value a c) c ex o k (start n ys bs us)) n
  have steps (r : Nat) (ys bs : List Nat) us (hb : Bytes bs) (under : us = unders e) (len : fixed = true → bs.length = (contents e).length) :
      ∃ u, Updated (h.ids ++ p.binds) e u fixed ∧
        (∀ ex o k s, run g cd ex o k r ys bs us s = k u s) ∧
        (∀ ex o k s, run f call ex o k r ys bs us s = k u s) := by
    induction r generalizing ys bs us with
    | zero =>
      have h0 : Updated h.ids e (start n ys bs us) fixed := by
        refine ⟨valid _ (Nat.le_refl _) _ _ _,hb,under,len,?_⟩
        exact same_refill ((same_bind e h.i n).trans (same_carry _ h.js ys)
          (zs := h.ids) (by simp [Head.ids]) (fun _ => List.mem_cons_of_mem _)) _
      obtain ⟨u,hu,x,y⟩ := rest _ h0.bounded (fixedLength ..) h0.bytes
      exact ⟨u,h0.chain hu (fun _ => List.mem_append_left _) (fun _ => List.mem_append_right _),x,y⟩
    | succ r ih =>
      obtain ⟨a,ha,x,y⟩ := turn (start (n - min (r+1) n) ys bs us) (valid _ (Nat.sub_le _ _) _ _ _) (fixedLength ..) hb
      obtain ⟨u,hu,l,t⟩ := ih (h.js.map a.word) (contents a) (unders a) ha.bytes (ha.lower.trans under)
        (fun hfix => (ha.len hfix).trans (len hfix))
      refine ⟨u,hu,?_,?_⟩
      · intro ex o k s
        unfold run
        rw [grow,x]
        exact l ex o k s
      · intro ex o k s
        unfold run
        rw [grow,y]
        exact t ex o k s
  obtain ⟨u,hu,l,t⟩ := steps n (h.xs.map (value g cd e)) (contents e) (unders e) bytes rfl (fun _ => rfl)
  refine ⟨u,hu,l,?_⟩
  intro ex o k s
  simp only [Grow.run,Head.evalB,← count e live,← init e live]
  exact t ex o k s

private theorem update {g f} {cd call : TxCall} (chain : cd.chain = call.chain) {fixed} (gw : g.all wordy = true) (p : Grow) {ids}
    (safe : len.safe p = true) (ops : inputs fixed p = some ids) (eq : Agrees len g f cd call ids) : Update len fixed p g f cd call := by
  induction p generalizing ids fixed <;> try solve | cases ops
  case done =>
    intro e he live hb
    exact ⟨e,⟨he,hb,rfl,fun _ => rfl,.refl _ _⟩,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  case next js ys =>
    cases ops
    intro e he live hb
    let vs := ys.map (value g cd e)
    have small : ∀ x ∈ vs, x < W := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact value_lt gw he _ i
    refine ⟨assign e js vs,⟨assign_lt _ _ he small,?_,?_,?_,?_⟩,fun _ _ _ _ => rfl,?_⟩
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
    intro ex o k s
    simp only [Grow.run,vs,mapped eq live ys (fun _ h => h)]
  case peek d i n a j p ih =>
    obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp ops
    obtain ⟨free,tail⟩ := Bool.and_eq_true_iff.mp safe
    have next := ih tail h (fun u hu k hk => eq u hu k (List.mem_cons_of_mem _ hk))
    intro e he live hb
    obtain ⟨u,hu,l,r⟩ := one (j := j) next live (of_decide_eq_true free) he hb
      (u := cellOf (e.arr d) (value g cd e i)) (loadWord_lt _ _)
    refine ⟨u,hu,l,?_⟩
    intro ex o k s
    simp only [Grow.run,← eq e live i List.mem_cons_self]
    exact r ex o k s
  case read q j p ih =>
    cases q <;> try cases ops
    rename_i table i
    obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp ops
    obtain ⟨free,tail⟩ := Bool.and_eq_true_iff.mp safe
    have next := ih tail h (fun u hu k hk => eq u hu k (List.mem_cons_of_mem _ hk))
    intro e he live hb
    obtain ⟨u,hu,l,r⟩ := one (j := j) next live (of_decide_eq_true free) he hb
      (u := table.getD (value g cd e i) 0 % W) (Nat.mod_lt _ (by decide))
    refine ⟨u,hu,l,?_⟩
    intro ex o k s
    simp only [Grow.run,Read.get,← eq e live i List.mem_cons_self]
    exact r ex o k s
  case poke d i n a x p ih =>
    cases d with
    | succ => cases ops
    | zero =>
      obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp ops
      have next := ih safe h (fun u hu k hk => eq u hu k (by simp [hk]))
      intro e he live hb
      let bs := splice (contents e) (32 * value g cd e i) (bytesOf 32 (value g cd e x))
      have now : Updated p.binds e (lay e bs) fixed :=
        ⟨he,splice_bytes hb _ _,rfl,fun _ => splice_length ..,.refl _ _⟩
      obtain ⟨u,hu,l,r⟩ := next _ now.bounded live now.bytes
      refine ⟨u,now.chain hu (fun _ h => h) (fun _ h => h),l,?_⟩
      intro ex o k s
      simp only [Grow.run,← eq e live i (by simp),← eq e live x (by simp)]
      exact r ex o k s
  case put x stop p ih =>
    cases fixed with
    | true => cases ops
    | false =>
      obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp ops
      have next := ih safe h (fun u hu k hk => eq u hu k (List.mem_cons_of_mem _ hk))
      intro e he live hb
      let bs := contents e ++ bytesOf 32 (value g cd e x)
      have now : Updated p.binds e (lay e bs) false := by
        refine ⟨he,?_,rfl,nofun,.refl _ _⟩
        intro v hv
        exact (List.mem_append.mp hv).elim (hb v) (bytesOf_lt _ _ _)
      obtain ⟨u,hu,l,r⟩ := next _ now.bounded live now.bytes
      refine ⟨u,now.chain hu (fun _ h => h) (fun _ h => h),l,?_⟩
      intro ex o k s
      simp only [Grow.run,← eq e live x List.mem_cons_self]
      exact r ex o k s
  case fork i a b left right =>
    rw [inputs] at ops
    obtain ⟨as,ha,ops⟩ := Option.bind_eq_some_iff.mp ops
    obtain ⟨bs,hb,ops⟩ := Option.bind_eq_some_iff.mp ops
    cases ops
    intro e he live bytes
    obtain ⟨safeA,safeB⟩ := Bool.and_eq_true_iff.mp safe
    have cond := eq e live i List.mem_cons_self
    by_cases test : value g cd e i = 0
    · obtain ⟨u,hu,x,y⟩ := right safeB hb (fun e he j hj => eq e he j (by simp [hj])) e he live bytes
      refine ⟨u,⟨hu.bounded,hu.bytes,hu.lower,hu.len,hu.same.trans (.refl [] _)
        (fun _ => List.mem_append_right _) (by simp)⟩,?_,?_⟩
      · intro ex o k s
        simpa only [Grow.run,test,ite_true] using x ex o k s
      · intro ex o k s
        simpa only [Grow.run,← cond,test,ite_true] using y ex o k s
    · obtain ⟨u,hu,x,y⟩ := left safeA ha (fun e he j hj => eq e he j (by simp [hj])) e he live bytes
      refine ⟨u,⟨hu.bounded,hu.bytes,hu.lower,hu.len,hu.same.trans (.refl [] _)
        (fun _ => List.mem_append_left _) (by simp)⟩,?_,?_⟩
      · intro ex o k s
        simpa only [Grow.run,test,ite_false] using x ex o k s
      · intro ex o k s
        simpa only [Grow.run,← cond,test,ite_false] using y ex o k s
  case take front n out p ih =>
    cases out <;> try cases ops
    rename_i j
    rw [inputs] at ops
    obtain ⟨xs,hx,ops⟩ := Option.bind_eq_some_iff.mp ops
    cases ops
    obtain ⟨free,tail⟩ := Bool.and_eq_true_iff.mp safe
    have rest := ih tail hx (fun e he i hi => eq e he i (by simp [hi]))
    intro e he live bytes
    have header : Agrees len g f cd call front.lead.args :=
      fun e he i hi => eq e he i (by simp [hi])
    have suffix : Agrees len g f cd call (front.extra.map Prod.fst) :=
      fun e he i hi => eq e he i (by simp [hi])
    let bs := gathered e.arr front.span.1 front.span.2
    let digest := cd.chain.hash (front.lead.bytes (value g cd e) ++ trailing (value g cd e) bs front.extra) % W
    obtain ⟨u,hu,x,y⟩ := one (u := digest) (j := j) rest live (of_decide_eq_true free) he bytes (Nat.mod_lt _ (by decide))
    refine ⟨u,hu,x,?_⟩
    intro ex o k s
    simp only [Grow.run,Out.eval,← lead_eq header live,← extra_eq suffix live,← chain]
    exact y ex o k s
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
    have body := ib lb hx (fun e he i hi => eq e he i (by simp [hi]))
    have rest := ip lp hy (fun e he i hi => eq e he i (by simp [hi]))
    intro e he live bytes
    let across := wide.isNone && front.across
    let initial := refill e (if across then e.arr else topped [] e.arr)
    have init : Bytes (contents initial) := by
      unfold initial
      split
      · exact bytes
      · exact fun _ h => nomatch h
    obtain ⟨a,ha,l,r⟩ := body initial he live init
    have lower : (if across then e.arr else unders a) = e.arr := by
      rw [ha.lower]
      unfold initial
      split <;> rfl
    rcases kinds with rfl | ⟨j,rfl⟩
    · have changed : Updated (b.binds ++ Out.close.binds) e (refill a e.arr) fixed :=
        ⟨ha.bounded,bytes,rfl,fun _ => rfl,by simp only [Out.binds,List.append_nil]; exact same_refill ha.same e.arr⟩
      obtain ⟨u,hu,x,y⟩ := rest _ changed.bounded (Length.keep live changed.same free) bytes
      unfold Writes at l r
      dsimp only [initial,across] at l r lower
      refine ⟨u,changed.chain hu (fun _ => List.mem_append_left _) (fun _ => List.mem_append_right _),?_,?_⟩
      · intro ex o k s
        simp only [Grow.run,l,Out.eval,lower]
        exact x ex o k s
      · intro ex o k s
        simp only [Grow.run,r,Out.eval,lower]
        exact y ex o k s
    have agree : Agrees len g f cd call front.lead.args :=
      fun v hv i hi => eq v hv i (by simp [hi])
    have header := lead_eq agree (Length.keep (e := refill initial a.arr) (n := len) live ha.same (fun h => free (List.mem_append_left _ h)))
    let digest := cd.chain.hash (front.lead.bytes (value g cd a) ++ contents a) % W
    let v := refill (bindWord a j digest) e.arr
    have changed : Updated (b.binds ++ [j]) e v fixed := by
      refine ⟨bind_lt ha.bounded _ (Nat.mod_lt _ (by decide : 0 < W)),bytes,rfl,fun _ => rfl,?_⟩
      exact (same_refill ha.same e.arr).trans (same_refill (same_bind a j digest) e.arr)
        (fun _ => List.mem_append_left _) (fun _ => List.mem_append_right _)
    obtain ⟨u,hu,x,y⟩ := rest v changed.bounded (Length.keep live changed.same free) bytes
    have back (n : Nat) :
        (if wide.isNone && front.across then e.arr else unders (bindWord a j n)) = e.arr := lower
    unfold Writes at l r
    dsimp only [initial,across] at l r lower
    refine ⟨u,changed.chain hu (fun _ => List.mem_append_left _) (fun _ => List.mem_append_right _),?_,?_⟩
    · intro ex o k s
      simp only [Grow.run,l,Out.eval,back]
      exact x ex o k s
    · intro ex o k s
      simp only [Grow.run,r,Out.eval,← header,← chain,back]
      exact y ex o k s
  case loop h top pace b p ib ip =>
    rw [inputs] at ops
    obtain ⟨ys,hy,ops⟩ := Option.bind_eq_some_iff.mp ops
    obtain ⟨zs,hz,ops⟩ := Option.bind_eq_some_iff.mp ops
    cases ops
    simp only [Length.safe,Bool.and_eq_true,decide_eq_true_eq] at safe
    exact loop pace h top gw safe.1.1 (fun e he => eq e he _ (by simp))
      (fun e he => mapped eq he _ (by intro j hj; simp [hj]))
      (ib safe.1.2 hy (fun e he i hi => eq e he i (by simp [hi])))
      (ip safe.2 hz (fun e he i hi => eq e he i (by simp [hi])))

/-- The parent continues with the exact environment returned by the
    child. The continuation may observe the new array and carried words. -/
theorem run_update {g f p ids e count} {cd call : TxCall} (chain : cd.chain = call.chain)
    (gw : g.all wordy = true) (ops : operands p = some ids)
    (safe : len.safe p = true) (live : len.holds e)
    (eq : Agrees len g f cd call ids) (he : Bounded e) (hb : Bytes (contents e))
    (len : (contents e).length = 32 * count) :
    ∃ u ys, Updated p.binds e u ∧ ys.length = count ∧ contents u = wordsBytes ys ∧
      Writes p g cd e u ∧
      p.eval (value f call) call {} (fun a => output (contents a)) e EVM.blank =
        Run.returns ys EVM.blank := by
  obtain ⟨u,hu,l,r⟩ := update chain gw p safe ops eq e he live hb
  have size := (hu.len rfl).trans len
  have answer := returned_output hu.bytes EVM.blank
  simp only [output,size,Nat.mul_mod_right,ite_true,Nat.mul_div_cancel_left _ (by decide : 0 < 32),
    returnedBytes,Option.some.injEq,Prod.mk.injEq,and_true] at answer
  refine ⟨u,_,hu,?_,answer.symm,l,?_⟩
  · have h := congrArg List.length answer
    rw [wordsBytes_length,size] at h
    omega
  unfold Grow.eval
  rw [r]
  simp only [output,size,Nat.mul_mod_right,ite_true,Nat.mul_div_cancel_left _ (by decide : 0 < 32)]

/-- The source and the local body use the same node numbers. Only
    reachable scalar expressions have to match. In particular the
    caller's arithmetic for a fixed memory address is not an input. -/
def projected (len : Length) (g f : Nodes) (copy : Bool) (header : Nat) (used ids : List Nat) : Bool :=
  ids.all (· ∈ used) && used.all fun i =>
    match nodeAt g i with
    | some (.wvar j) => decide (nodeAt f i = some (.wvar j) ∨
        j = len.slot ∧ nodeAt f i = some (.num len.count))
    | some (.num x) => decide (nodeAt f i = some (.num x))
    | some (.word off) => decide (copy = true ∧ header+off < W ∧ nodeAt f i = some (.word (header+off)))
    | some n@(.ite c x y) =>
      allBelowB i [c,x,y] && [c,x,y].all (· ∈ used) && decide (nodeAt f i = some n)
    | some n@(.op _ xs) | some n@(.keccak xs) | some n@(.hash xs _) =>
      allBelowB i xs && xs.all (· ∈ used) && decide (nodeAt f i = some n)
    | _ => false

theorem projected_ok {g f copy header used ids} {cd : TxCall} {mem base addr}
    (ok : projected len g f copy header used ids = true)
    (real : cd.Padded) (room : header + (if copy then cd.size else 0) < W) :
    Agrees len g f cd (callee copy cd mem base header addr) ids := by
  obtain ⟨all,each⟩ := Bool.and_eq_true_iff.mp ok
  intro e live i hi
  replace hi := of_decide_eq_true (List.all_eq_true.mp all i hi)
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have h := List.all_eq_true.mp each i hi
    have mapEq (xs : List Nat) (below : allBelow i xs) (args : xs.all (· ∈ used) = true) :
        xs.map (value g cd e) = xs.map (value f (callee copy cd mem base header addr) e) := by
      induction xs with
      | nil => rfl
      | cons j js tail =>
        obtain ⟨lt,rest⟩ := below
        obtain ⟨seen,others⟩ := Bool.and_eq_true_iff.mp args
        rw [List.map_cons,List.map_cons,tail rest others]
        exact congrArg (· :: _) (ih j lt (of_decide_eq_true seen))
    unfold value at mapEq ⊢
    split at h <;> try contradiction
    · rename_i j node
      rw [den_wvar _ _ _ _ _ node]
      rcases of_decide_eq_true h with unchanged | ⟨rfl,number⟩
      · rw [den_wvar _ _ _ _ _ unchanged]
      rw [den_num _ _ _ _ _ number]
      exact live
    · rename_i x node
      rw [den_num _ _ _ _ _ node,den_num _ _ _ _ _ (of_decide_eq_true h)]
    · rename_i off node
      obtain ⟨rfl,lt,src⟩ := of_decide_eq_true h
      rw [den_word _ _ _ _ _ node,den_word _ _ _ _ _ src]
      have moved : PackedCall.shifted header off = header+off := by
        change (W + 0 - (if (header+off)%W < header then 1 else 0)) % W ||| (header+off)%W = _
        rw [Nat.mod_eq_of_lt lt,ite_eq_right (by omega),Nat.add_zero,Nat.sub_zero,Nat.mod_self,Nat.zero_or]
      rw [← moved]
      exact (calldata mem base header addr off real room (by omega)).symm
    · rename_i c x y node
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨below,args⟩,src⟩ := h
      have pre := allBelowB_sound _ below
      have eq := mapEq _ pre args
      simp only [List.map_cons,List.cons.injEq] at eq
      rw [den_ite _ _ _ _ _ node pre.1 pre.2.1 pre.2.2.1,
          den_ite _ _ _ _ _ src pre.1 pre.2.1 pre.2.2.1,eq.1,eq.2.1,eq.2.2.1]
    all_goals
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨below,args⟩,src⟩ := h
      have pre := allBelowB_sound _ below
      first
      | rw [den_op _ _ _ _ _ (by assumption) pre,den_op _ _ _ _ _ src pre,mapEq _ pre args]
      | rw [den_keccak _ _ _ _ _ (by assumption) pre,den_keccak _ _ _ _ _ src pre,mapEq _ pre args]; rfl
      | rw [den_hash _ _ _ _ _ (by assumption) pre,den_hash _ _ _ _ _ src pre,mapEq _ pre args]; rfl

/-- A complete returning update, from the original buffer and saved
    scalar words through the child's checked loop to the continuation. -/
theorem resumeUpdate {g f cd code target} {base addr pc stop back start done_ count home cursor : Nat}
    {copy : Bool} {mem : Nat → Nat} {xs st ret params : List Nat} {own} {e : Env} {l body ids used}
    {ex : Extra} {k : Tail}
    (stub : crossing code target pc base count addr copy xs.length = true)
    (pin : cd.chain.codeAt addr = target) (real : cd.Padded)
    (room : 32*count + 32*xs.length + (if copy then cd.size else 0) < W)
    (to_ : EVM.isDest code back = true)
    (gw : g.all wordy = true) (ops : operands body = some ids)
    (safe : len.safe body = true) (live : len.holds e)
    (projection : projected len g f copy (32*count + 32*xs.length) used ids = true)
    {words : Witness} (localOk : Valid f words)
    (ok : check f words l target home count cursor start done_ body (params.map words.atN) = true)
    (small : ∀ x ∈ xs, x < W)
    (args : Rel (TagOk P (input copy cd mem base (32*count) addr xs).toCall noLoops e words.low) ((params.map words.atN).map Tag.is) xs)
    (bounded : Bounded e) (held : Held g cd (.first base) (stop : Nat) e mem)
    (size : (contents e).length = 32*count)
    (stable : (g.take (stop+1)).all (avoids body.binds) = true)
    (next : ∀ u ys m, Updated body.binds e u → contents u = wordsBytes ys →
      Held g cd (.first base) (stop : Nat) u m → (∀ i, i < base → m i = mem i) →
      EVM.From cd code (EVM.frame ⟨back,st,m⟩ own (wordsBytes ys)) (k u own)) :
    EVM.From cd code (EVM.frame ⟨pc,back::(xs ++ st),mem⟩ own ret)
      (body.eval (value g cd) cd ex k e own) := by
  have bytes : Bytes (contents e) := by
    intro b h
    have data := held.2.1
    rw [← data] at h
    exact bytesAt_lt _ _ _ _ h
  have eq : Agrees len g f cd (input copy cd mem base (32*count) addr xs) ids :=
    projected_ok projection real room
  obtain ⟨u,ys,hu,rfl,words,parent,child⟩ := run_update (call := input copy cd mem base (32*count) addr xs) (cd := cd) rfl gw ops safe live eq bounded bytes size
  unfold Grow.eval
  rw [parent]
  have top : value g cd u stop = base + 32 * ys.length := by
    have old : value g cd e stop = base + (contents e).length := held.1.1
    rw [← size,← old,← fill_value gw cd e u.arr stop]
    exact steady stable (Nat.lt_succ_self _) hu.same
  have data := argument held copy addr xs
  rw [size] at data
  have runs := check_ok localOk ok (slots _ _ _ _ _ _ small) args bounded size data
  rw [child] at runs
  exact crossing_ok (failure := none) stub pin room to_ runs top words (next u ys · hu words)

end Tarn.Tx.Procedure.ArrayCall
