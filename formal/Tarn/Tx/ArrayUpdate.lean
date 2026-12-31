import Tarn.Tx.Procedure

namespace Tarn.Tx.Procedure.ArrayCall
open DAG Kernel

/-- The semantic operands of a fixed update. The addresses and the
    cursor are checked separately in the caller and the child. -/
def operands : Grow → Option (List Nat)
  | .done _ => some []
  | .next _ ys => some ys
  | .peek 0 i _ _ _ p | .read (.data _ i) _ p => (operands p).map (i :: ·)
  | .poke 0 i _ _ x p => (operands p).map (i :: x :: ·)
  | .loop h _ (.bytes 0) b p => do
    return h.count :: (h.xs ++ (← operands b) ++ (← operands p))
  | _ => none

def Bytes (bs : List Nat) := ∀ b ∈ bs, b < 256

/-- Only the bound words may change. The output is still a byte array
    of the original length, even when a turn performs no store. -/
structure Updated (ids : List Nat) (e u : Env) : Prop where
  bounded : Bounded u
  bytes : Bytes (contents u)
  len : (contents u).length = (contents e).length
  same : Same ids (refill e u.arr) u

private theorem Updated.chain {e a u xs ys zs}
    (h : Updated xs e a) (k : Updated ys a u)
    (left : ∀ i ∈ xs, i ∈ zs) (right : ∀ i ∈ ys, i ∈ zs) : Updated zs e u :=
  ⟨k.bounded,k.bytes,k.len.trans h.len,(same_refill h.same u.arr).trans k.same left right⟩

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

def Agrees (g f : Nodes) (cd call : TxCall) (ids : List Nat) : Prop :=
  ∀ e, Bounded e → ∀ i ∈ ids, value g cd e i = value f call e i

private theorem mapped {g f cd call ids} (h : Agrees g f cd call ids)
    {e} (he : Bounded e) (xs : List Nat) (mem : ∀ j ∈ xs, j ∈ ids) :
    xs.map (value g cd e) = xs.map (value f call e) :=
  List.map_congr_left fun i hi => h e he i (mem i hi)

private def Update (p : Grow) (g f : Nodes) (cd call : TxCall) :=
  ∀ e, Bounded e → Bytes (contents e) →
    ∃ u, Updated p.binds e u ∧ Writes p g cd e u ∧ Writes p f call e u

private theorem one {p g f cd call e u} (next : Update p g f cd call)
    {j} (bound : Bounded e) (bytes : Bytes (contents e)) (eq : u < W) :
    ∃ a, Updated (j::p.binds) e a ∧ Writes p g cd (bindWord e j u) a ∧
      Writes p f call (bindWord e j u) a := by
  have h : Updated [j] e (bindWord e j u) :=
    ⟨bind_lt bound _ eq,bytes,rfl,same_bind _ _ _⟩
  obtain ⟨a,k,x,y⟩ := next _ h.bounded h.bytes
  exact ⟨a,h.chain k (by simp) (fun _ => List.mem_cons_of_mem _),x,y⟩

private theorem loop {g f cd call b p} (h : Head) (top : Nat) (gw : g.all wordy = true)
    (count : ∀ e, Bounded e → value g cd e h.count = value f call e h.count)
    (init : ∀ e, Bounded e → h.xs.map (value g cd e) = h.xs.map (value f call e))
    (turn : Update b g f cd call) (rest : Update p g f cd call) :
    Update (.loop h top (.bytes 0) b p) g f cd call := by
  intro e he bytes
  let n := value g cd e h.count
  have hn : n < W := value_lt gw he cd _
  let start (j : Nat) (ys bs : List Nat) us := refill (h.env e j ys) (topped bs us)
  have valid (j : Nat) (hj : j ≤ n) (ys bs : List Nat) us : Bounded (start j ys bs us) :=
    carry_lt _ _ (bind_lt he _ (Nat.lt_of_le_of_lt hj hn))
  let run (a : Nodes) (c : TxCall) (ex : Extra) (o k : Tail) :=
    grow (fun m ys bs us next => b.run (value a c) c ex
      (fun u => p.run (value a c) c ex o k (start m (h.js.map u.word) (contents u) (unders u)))
      (fun u => next (h.js.map u.word) (contents u) (unders u)) (start m ys bs us))
      (fun ys bs us => p.run (value a c) c ex o k (start n ys bs us)) n
  have steps (r : Nat) (ys bs : List Nat) us (hb : Bytes bs) (len : bs.length = (contents e).length) :
      ∃ u, Updated (h.ids ++ p.binds) e u ∧
        (∀ ex o k s, run g cd ex o k r ys bs us s = k u s) ∧
        (∀ ex o k s, run f call ex o k r ys bs us s = k u s) := by
    induction r generalizing ys bs us with
    | zero =>
      have h0 : Updated h.ids e (start n ys bs us) := by
        refine ⟨valid _ (Nat.le_refl _) _ _ _,hb,len,?_⟩
        exact same_refill ((same_bind e h.i n).trans (same_carry _ h.js ys)
          (zs := h.ids) (by simp [Head.ids]) (fun _ => List.mem_cons_of_mem _)) _
      obtain ⟨u,hu,x,y⟩ := rest _ h0.bounded h0.bytes
      exact ⟨u,h0.chain hu (fun _ => List.mem_append_left _) (fun _ => List.mem_append_right _),x,y⟩
    | succ r ih =>
      obtain ⟨a,ha,x,y⟩ := turn (start (n - min (r+1) n) ys bs us) (valid _ (Nat.sub_le _ _) _ _ _) hb
      obtain ⟨u,hu,l,t⟩ := ih (h.js.map a.word) (contents a) (unders a) ha.bytes (ha.len.trans len)
      refine ⟨u,hu,?_,?_⟩
      · intro ex o k s
        unfold run
        rw [grow,x]
        exact l ex o k s
      · intro ex o k s
        unfold run
        rw [grow,y]
        exact t ex o k s
  obtain ⟨u,hu,l,t⟩ := steps n (h.xs.map (value g cd e)) (contents e) (unders e) bytes rfl
  refine ⟨u,hu,l,?_⟩
  intro ex o k s
  simp only [Grow.run,Head.evalB,← count e he,← init e he]
  exact t ex o k s

private theorem update {g f cd call} (gw : g.all wordy = true) (p : Grow) {ids}
    (ops : operands p = some ids) (eq : Agrees g f cd call ids) : Update p g f cd call := by
  induction p generalizing ids <;> try solve | cases ops
  case done =>
    intro e he hb
    exact ⟨e,⟨he,hb,rfl,.refl _ _⟩,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  case next js ys =>
    cases ops
    intro e he hb
    let vs := ys.map (value g cd e)
    have small : ∀ x ∈ vs, x < W := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact value_lt gw he _ i
    refine ⟨assign e js vs,⟨assign_lt _ _ he small,?_,?_,?_⟩,fun _ _ _ _ => rfl,?_⟩
    · have a := same_assign e js vs
      obtain ⟨_,h,_⟩ := a
      rw [h]; exact hb
    · obtain ⟨_,h,_⟩ := same_assign e js vs
      rw [h]
    · have same := same_assign e js vs
      obtain ⟨_,h,_⟩ := same_assign e js vs
      rw [h] at same ⊢
      exact same
    intro ex o k s
    simp only [Grow.run,vs,mapped eq he ys (fun _ h => h)]
  case peek d i n a j p ih =>
    cases d with
    | succ => cases ops
    | zero =>
      obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp ops
      have next := ih h (fun u hu k hk => eq u hu k (List.mem_cons_of_mem _ hk))
      intro e he hb
      obtain ⟨u,hu,l,r⟩ := one (j := j) next he hb
        (u := cellOf (e.arr 0) (value g cd e i)) (loadWord_lt _ _)
      refine ⟨u,hu,l,?_⟩
      intro ex o k s
      simp only [Grow.run,← eq e he i List.mem_cons_self]
      exact r ex o k s
  case read q j p ih =>
    cases q <;> try cases ops
    rename_i table i
    obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp ops
    have next := ih h (fun u hu k hk => eq u hu k (List.mem_cons_of_mem _ hk))
    intro e he hb
    obtain ⟨u,hu,l,r⟩ := one (j := j) next he hb
      (u := table.getD (value g cd e i) 0 % W) (Nat.mod_lt _ (by decide))
    refine ⟨u,hu,l,?_⟩
    intro ex o k s
    simp only [Grow.run,Read.get,← eq e he i List.mem_cons_self]
    exact r ex o k s
  case poke d i n a x p ih =>
    cases d with
    | succ => cases ops
    | zero =>
      obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp ops
      have next := ih h (fun u hu k hk => eq u hu k (by simp [hk]))
      intro e he hb
      let bs := splice (contents e) (32 * value g cd e i) (bytesOf 32 (value g cd e x))
      have now : Updated p.binds e (lay e bs) := ⟨he,splice_bytes hb _ _,splice_length ..,.refl _ _⟩
      obtain ⟨u,hu,l,r⟩ := next _ now.bounded now.bytes
      refine ⟨u,now.chain hu (fun _ h => h) (fun _ h => h),l,?_⟩
      intro ex o k s
      simp only [Grow.run,← eq e he i (by simp),← eq e he x (by simp)]
      exact r ex o k s
  case loop h top pace b p ib ip =>
    cases pace with
    | words => cases ops
    | bytes n =>
      cases n with
      | succ => cases ops
      | zero =>
        rw [operands] at ops
        obtain ⟨ys,hy,ops⟩ := Option.bind_eq_some_iff.mp ops
        obtain ⟨zs,hz,ops⟩ := Option.bind_eq_some_iff.mp ops
        cases ops
        exact loop h top gw (fun e he => eq e he _ (by simp))
          (fun e he => mapped eq he _ (by intro j hj; simp [hj]))
          (ib hy (fun e he i hi => eq e he i (by simp [hi])))
          (ip hz (fun e he i hi => eq e he i (by simp [hi])))

/-- The parent continues with the exact environment returned by the
    child. The continuation may observe the new array and carried words. -/
theorem run_update {g f cd call p ids e count}
    (gw : g.all wordy = true) (ops : operands p = some ids)
    (eq : Agrees g f cd call ids) (he : Bounded e) (hb : Bytes (contents e))
    (len : (contents e).length = 32 * count) :
    ∃ u ys, Updated p.binds e u ∧ ys.length = count ∧ contents u = wordsBytes ys ∧
      Writes p g cd e u ∧
      p.eval (value f call) call {} (fun a => output (contents a)) e EVM.blank =
        Run.returns ys EVM.blank := by
  obtain ⟨u,hu,l,r⟩ := update gw p ops eq e he hb
  have size := hu.len.trans len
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
def projected (g f : Nodes) (copy : Bool) (header : Nat) (used ids : List Nat) : Bool :=
  ids.all (· ∈ used) && used.all fun i =>
    match nodeAt g i with
    | some (.wvar j) => decide (nodeAt f i = some (.wvar j))
    | some (.num x) => decide (nodeAt f i = some (.num x))
    | some (.word off) => decide (copy = true ∧ header+off < W ∧ nodeAt f i = some (.word (header+off)))
    | some n@(.ite c x y) =>
      allBelowB i [c,x,y] && [c,x,y].all (· ∈ used) && decide (nodeAt f i = some n)
    | some n@(.op _ xs) | some n@(.keccak xs) | some n@(.hash xs _) =>
      allBelowB i xs && xs.all (· ∈ used) && decide (nodeAt f i = some n)
    | _ => false

theorem projected_ok {g f copy header used ids} {cd : TxCall} {mem base addr}
    (ok : projected g f copy header used ids = true)
    (real : cd.Padded) (room : header + (if copy then cd.size else 0) < W) :
    Agrees g f cd (callee copy cd mem base header addr) ids := by
  obtain ⟨all,each⟩ := Bool.and_eq_true_iff.mp ok
  intro e _ i hi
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
      rw [den_wvar _ _ _ _ _ node,den_wvar _ _ _ _ _ (of_decide_eq_true h)]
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
    (projection : projected g f copy (32*count + 32*xs.length) used ids = true)
    (ok : check f (localWitness f) l target home count cursor start done_ body params = true)
    (small : ∀ x ∈ xs, x < W)
    (args : Rel (TagOk P (input copy cd mem base (32*count) addr xs).toCall noLoops e f) (params.map Tag.is) xs)
    (bounded : Bounded e) (held : Held g cd (.first base) (stop : Nat) e mem)
    (len : (contents e).length = 32*count)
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
  have eq : Agrees g f cd (input copy cd mem base (32*count) addr xs) ids :=
    projected_ok projection real room
  obtain ⟨u,ys,hu,rfl,words,parent,child⟩ := run_update gw ops eq bounded bytes len
  unfold Grow.eval
  rw [parent]
  have top : value g cd u stop = base + 32 * ys.length := by
    have old : value g cd e stop = base + (contents e).length := held.1.1
    rw [← len,← old,← fill_value gw cd e u.arr stop]
    exact steady stable (Nat.lt_succ_self _) hu.same
  have data := argument held copy addr xs
  rw [len] at data
  have runs := check_ok (localValid f) ok (slots _ _ _ _ _ _ small) args bounded len data
  rw [child] at runs
  exact crossing_ok (failure := none) stub pin room to_ runs top words (next u ys · hu words)

end Tarn.Tx.Procedure.ArrayCall
