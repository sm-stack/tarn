/- An array procedure gets a compact local graph. Only the expressions
   actually consumed by the update have to agree with the caller. -/
import Tarn.Tx.ArrayUpdate
import Tarn.Tx.Tidying
import Tarn.Tx.TidyProof

namespace Tarn.Tx.Procedure.ArrayCall
open DAG Kernel

structure Numbering where
  forward : Trie Nat := .nil
  reverse : Trie Nat := .nil

def Numbering.move (r : Numbering) (i : Nat) := (r.forward.get i).getD i
def Numbering.back (r : Numbering) (i : Nat) := (r.reverse.get i).getD i

def numbering (pairs : List (Nat × Nat)) : Numbering :=
  let (a,b) := pairs.foldl (fun (a,b) (i,j) =>
    (a.put (i+1) i j,b.put (j+1) j i)) (Trie.nil,Trie.nil)
  ⟨a,b⟩

def Numbering.start (r : Numbering) (e : Env) (slots values : List Nat := []) : Env :=
  assign {e with word := e.word ∘ r.back} slots values

structure Matches (len : Length) (r : Numbering) (e u : Env) (slots args : List Nat := [])
    (read : Nat → Nat := fun _ => 0) : Prop where
  bounded : Bounded e
  live : len.holds e
  words : ∀ i, r.back (r.move i) = i → r.move i ∉ slots → e.word i = u.word (r.move i)
  arguments : ∀ i ∈ args, read i = u.word (r.move i)

theorem Numbering.initial {len : Length} {e} (r : Numbering) (he : Bounded e) (h : len.holds e) :
    Matches len r e (r.start e) :=
  ⟨he,h,fun _ eq _ => congrArg e.word eq.symm,fun _ => nofun⟩

/-- The exact saturating addition used by the returning wrapper. -/
private def shiftedRead (node : Nat → Option Kernel.Node) (header x j : Nat) :=
  decide (x < j-4 ∧ 6 ≤ j ∧ node (j-6) = some (.num header) ∧ node (j-5) = some (.num 0) ∧
    node (j-4) = some (.op .add [j-6,x]) ∧ node (j-3) = some (.op .lt [j-4,j-6]) ∧
    node (j-2) = some (.op .sub [j-5,j-3]) ∧ node (j-1) = some (.op .or [j-2,j-4]) ∧
    node j = some (.read (j-1)))

private theorem shiftedRead_ok {g header x j} (h : shiftedRead (bare g).node header x j = true)
    (call : TxCall) (e : Env) :
    value g call e j = loadWord call.data (PackedCall.shifted header (value g call e x)) := by
  obtain ⟨hx,hj,a,b,c,d,f,k,l⟩ := of_decide_eq_true h
  unfold value
  have hc := bare_ok g
  rw [den_read _ _ _ _ _ (ctx_node hc l) (by omega),
      den_op _ _ _ _ _ (ctx_node hc k) ⟨by omega,by omega,trivial⟩]
  simp only [List.map_cons,List.map_nil]
  rw [den_op _ _ _ _ _ (ctx_node hc f) ⟨by omega,by omega,trivial⟩]
  simp only [List.map_cons,List.map_nil]
  rw [den_op _ _ _ _ _ (ctx_node hc d) ⟨by omega,by omega,trivial⟩]
  simp only [List.map_cons,List.map_nil]
  rw [den_op _ _ _ _ _ (ctx_node hc c) ⟨by omega,hx,trivial⟩]
  simp only [List.map_cons,List.map_nil,den_num _ _ _ _ _ (ctx_node hc a),den_num _ _ _ _ _ (ctx_node hc b)]
  rfl

/-- A dependency set is shared by every operand and every loop test. -/
def members (xs : List Nat) := xs.foldr (fun i t => 2^i ||| t) 0

def usedBy (t : Nat) (i : Nat) := t.testBit i

theorem usedBy_mem {xs i} (h : usedBy (members xs) i = true) : i ∈ xs := by
  induction xs with
  | nil => simp [usedBy,members] at h
  | cons j xs ih =>
    change (2^j ||| members xs).testBit i = true at h
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    exact List.mem_cons.mpr (h.imp Eq.symm ih)

def projectedRowWith (same : Bool) (slots args : List Nat) (len : Length) (a b : Nat → Option Kernel.Node) (copy : Bool) (header set : Nat)
    (r : Numbering) (i : Nat) : Bool :=
    let j := r.move i
    if i ∈ args then decide (b j = some (.wvar j)) else
    match a i with
    | some (.wvar x) => decide ((r.back (r.move x) = x ∧ r.move x ∉ slots ∧ b j = some (.wvar (r.move x))) ∨
        x = len.slot ∧ b j = some (.num len.count))
    | some (.num x) => decide (b j = some (.num x))
    | some (.word off) => if same then decide (b j = some (.word off)) else
        decide (copy = true ∧ header+off < W ∧ b j = some (.word (header+off)))
    | some (.read x) => decide (x < i) && usedBy set x &&
        (if same then decide (r.move x < j ∧ b j = some (.read (r.move x)))
         else copy && shiftedRead b header (r.move x) j)
    | some .size => if same then decide (b j = some .size) else
        decide (copy = true ∧ 2 ≤ j ∧ b (j-2) = some (.num header) ∧
        b (j-1) = some .size ∧ b j = some (.op .sub [j-1,j-2]))
    | some (.ite c x y) =>
      allBelowB i [c,x,y] && [c,x,y].all (usedBy set) &&
      allBelowB j [r.move c,r.move x,r.move y] && decide (b j = some (.ite (r.move c) (r.move x) (r.move y)))
    | some n@(.op _ xs) | some n@(.keccak xs) | some n@(.hash xs _) =>
      allBelowB i xs && xs.all (usedBy set) && allBelowB j (xs.map r.move) &&
        decide (b j = some (Tidying.rename r.move n))
    | _ => false

def projectedRow := projectedRowWith false [] []

def projectedAt (len : Length) (a b : Nat → Option Kernel.Node) (copy : Bool) (header : Nat) (used ids : List Nat)
    (r : Numbering := {}) : Bool :=
  let set := members used
  ids.all (usedBy set) && used.all (projectedRow len a b copy header set r)

def projected (len : Length) (g f : Nodes) (copy : Bool) (header : Nat) (used ids : List Nat)
    (r : Numbering := {}) : Bool :=
  projectedAt len (bare g).node (bare f).node copy header used ids r

/-- A validated graph supplies precisely the guarded lookups of the list. -/
theorem checkedNodes {g : Nodes} {t : DAG.Graph} (h : t.Valid g) :
    t.bare.node = (bare g).node := by
  funext i
  rcases t with ⟨nodes,size⟩
  simp only [DAG.Graph.Valid,graphOk,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨valid,rfl⟩ := h
  change (if i < g.length then nodes.get i else none) = (if i < g.length then (index g).get i else none)
  by_cases lt : i < g.length
  · rw [ite_eq_left lt,ite_eq_left lt]
    obtain ⟨nd,found⟩ := nodeAt_lt g i lt
    have idx := (Bool.and_eq_true_iff.mp (index_ok g)).1
    simpa using (holds_get g 0 i nd valid found).trans (holds_get g 0 i nd idx found).symm
  · rw [ite_eq_right lt,ite_eq_right lt]

variable {len : Length} {r : Numbering}

def Agrees (len : Length) (r : Numbering) (g f : Nodes) (cd call : TxCall) (used : List Nat) :=
  ∀ e u, Matches len r e u → ∀ i ∈ used, value g cd e i = value f call u (r.move i)

/-- Site parameters name expressions, including literals. The copying
    premises are needed only for a remote frame with shifted calldata. -/
theorem projectedRows_ok {same g f copy header slots args e u} {used : List Nat} {cd call : TxCall}
    (gw : g.all wordy = true)
    (each : used.all (projectedRowWith same slots args len (bare g).node (bare f).node copy header (members used) r) = true)
    (hw : cd.hashWords = call.hashWords) (hp : cd.hashParts = call.hashParts)
    (near : same = true → call = cd)
    (remote : copy = true → ∃ mem base addr, call = callee true cd mem base header addr ∧
      cd.Padded ∧ header + cd.size < W)
    (rel : Matches len r e u slots args (value g cd e)) :
    ∀ i ∈ used, value g cd e i = value f call u (r.move i) := by
  intro i hi
  have a := bare_ok g
  have b := bare_ok f
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have h := List.all_eq_true.mp each i hi
    have mapEq (xs : List Nat) (below : allBelow i xs) (args : xs.all (usedBy (members used)) = true) :
        xs.map (value g cd e) = (xs.map r.move).map (value f call u) := by
      induction xs with
      | nil => rfl
      | cons j js tail =>
        obtain ⟨lt,rest⟩ := below
        obtain ⟨seen,others⟩ := Bool.and_eq_true_iff.mp args
        rw [List.map_cons,List.map_cons,List.map_cons,tail rest others]
        exact congrArg (· :: _) (ih j lt (usedBy_mem seen))
    unfold value at mapEq ⊢
    dsimp only [projectedRowWith] at h
    split at h
    · rename_i arg
      rw [den_wvar _ _ _ _ _ (ctx_node b (of_decide_eq_true h))]
      exact rel.arguments i arg
    split at h <;> try contradiction
    · rename_i j node
      rw [den_wvar _ _ _ _ _ (ctx_node a node)]
      rcases of_decide_eq_true h with ⟨valid,free,unchanged⟩ | ⟨rfl,number⟩
      · rw [den_wvar _ _ _ _ _ (ctx_node b unchanged)]
        exact rel.words _ valid free
      rw [den_num _ _ _ _ _ (ctx_node b number)]
      exact rel.live
    · rename_i x node
      rw [den_num _ _ _ _ _ (ctx_node a node),den_num _ _ _ _ _ (ctx_node b (of_decide_eq_true h))]
    · rename_i off node
      split at h
      · rw [den_word _ _ _ _ _ (ctx_node a node),den_word _ _ _ _ _ (ctx_node b (of_decide_eq_true h)),near (by assumption)]
      obtain ⟨rfl,lt,src⟩ := of_decide_eq_true h
      obtain ⟨mem,base,addr,rfl,real,room⟩ := remote rfl
      rw [den_word _ _ _ _ _ (ctx_node a node),den_word _ _ _ _ _ (ctx_node b src)]
      have moved : PackedCall.shifted header off = header+off := by
        change (W + 0 - (if (header+off)%W < header then 1 else 0)) % W ||| (header+off)%W = _
        rw [Nat.mod_eq_of_lt lt,ite_eq_right (by omega),Nat.add_zero,Nat.sub_zero,Nat.mod_self,Nat.zero_or]
      rw [← moved]
      exact (calldata mem base header addr off real room (by omega)).symm
    · rename_i x node
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨lt,seen⟩,src⟩ := h
      split at src
      · obtain ⟨below,read⟩ := of_decide_eq_true src
        rw [den_read _ _ _ _ _ (ctx_node a node) lt,den_read _ _ _ _ _ (ctx_node b read) below]
        change cd.word (value g cd e x) = call.word (value f call u (r.move x))
        rw [← ih x lt (usedBy_mem seen),near (by assumption)]
      obtain ⟨rfl,src⟩ := Bool.and_eq_true_iff.mp src
      obtain ⟨mem,base,addr,rfl,real,room⟩ := remote rfl
      rw [den_read _ _ _ _ _ (ctx_node a node) lt]
      change loadWord cd.data (value g cd e x) = value f _ _ _
      rw [shiftedRead_ok src,← ih x lt (usedBy_mem seen)]
      exact (calldata mem base header addr _ real room (value_lt gw rel.bounded cd x)).symm
    · rename_i node
      split at h
      · rw [den_size _ _ _ _ _ (ctx_node a node),den_size _ _ _ _ _ (ctx_node b (of_decide_eq_true h)),near (by assumption)]
      obtain ⟨rfl,lt,num,size,sub⟩ := of_decide_eq_true h
      obtain ⟨mem,base,addr,rfl,real,room⟩ := remote rfl
      rw [den_size _ _ _ _ _ (ctx_node a node),den_op _ _ _ _ _ (ctx_node b sub) ⟨by omega,by omega,trivial⟩]
      simp only [List.map_cons,List.map_nil,den_size _ _ _ _ _ (ctx_node b size),den_num _ _ _ _ _ (ctx_node b num)]
      change cd.size % W = ((header + cd.size) % W + W - header) % W
      rw [Nat.mod_eq_of_lt (show header + cd.size < W from room),
        show header + cd.size + W - header = cd.size + W by omega,Nat.add_mod_right]
    · rename_i c x y node
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨below,args⟩,after⟩,src⟩ := h
      have pre := allBelowB_sound _ below
      have post := allBelowB_sound _ after
      have eq := mapEq _ pre args
      simp only [List.map_cons,List.cons.injEq] at eq
      rw [den_ite _ _ _ _ _ (ctx_node a node) pre.1 pre.2.1 pre.2.2.1,
          den_ite _ _ _ _ _ (ctx_node b src) post.1 post.2.1 post.2.2.1,eq.1,eq.2.1,eq.2.2.1]
    all_goals
      simp only [Bool.and_eq_true,Tidying.rename] at h
      obtain ⟨⟨⟨below,args⟩,after⟩,src⟩ := h
      have pre := allBelowB_sound _ below
      have post := allBelowB_sound _ after
      first
      | rw [den_op _ _ _ _ _ (ctx_node a (by assumption)) pre,den_op _ _ _ _ _ (ctx_node b (of_decide_eq_true src)) post,mapEq _ pre args]
      | rw [den_keccak _ _ _ _ _ (ctx_node a (by assumption)) pre,den_keccak _ _ _ _ _ (ctx_node b (of_decide_eq_true src)) post,mapEq _ pre args]; exact congrFun hw _
      | rw [den_hash _ _ _ _ _ (ctx_node a (by assumption)) pre,den_hash _ _ _ _ _ (ctx_node b (of_decide_eq_true src)) post,mapEq _ pre args]; exact congrFun (congrFun hp _) _

theorem projected_ok {g f copy header used ids} {cd : TxCall} {mem base addr}
    (gw : g.all wordy = true) (ok : projected len g f copy header used ids r = true)
    (real : cd.Padded) (room : header + (if copy then cd.size else 0) < W) :
    Agrees len r g f cd (callee copy cd mem base header addr) used := by
  obtain ⟨_,each⟩ := Bool.and_eq_true_iff.mp ok
  intro e u rel i hi
  exact projectedRows_ok (cd := cd) (call := callee copy cd mem base header addr) gw each rfl rfl nofun (by
    intro yes
    subst copy
    exact ⟨mem,base,addr,rfl,real,room⟩)
    ⟨rel.bounded,rel.live,rel.words,fun _ => nofun⟩ i hi

/-- Relate the two loop environments under the local numbering. The
    inverse is checked at every binder, so aliased slots are rejected. -/
def pairing (len : Length) (r : Numbering) (used : List Nat) : Pairing Unit where
  a := bare []
  b := bare []
  has := let set := members used; fun _ => usedBy set
  at_ := fun _ => r.move
  learn := fun st _ _ => st
  searchDepth := 0
  both := fun _ i j => if i ≠ len.slot ∧ j = r.move i ∧ r.back j = i then some () else none
  apart := fun _ _ _ => none

private theorem law {g f cd call used}
    (gw : g.all wordy = true) (agree : Agrees len r g f cd call used) :
    (pairing len r used).Law (value g cd) (value f call) (fun _ => Matches len r) where
  has h seen := agree _ _ h _ (usedBy_mem seen)
  words := id
  count h _ le := Nat.lt_of_le_of_lt le (value_lt gw h.bounded cd _)
  learn _ _ h := h
  both := by
    intro st st' e u i j x h ok small
    simp only [pairing] at ok
    split at ok <;> try contradiction
    rename_i cond
    obtain ⟨free,rfl,rev⟩ := cond
    refine ⟨bind_lt h.bounded _ small,Length.keep h.live (same_bind e i x) (by simp [Ne.symm free]),?_,fun _ => nofun⟩
    intro k valid out
    rw [bindWord_eq,bindWord_eq]
    by_cases equal : k = i
    · subst k; simp [put]
    have diff : r.move k ≠ r.move i := fun eq => equal (valid.symm.trans ((congrArg r.back eq).trans rev))
    simp only [put,ite_eq_right equal,ite_eq_right diff,h.words k valid out]
  apart := by intros; contradiction
  fill _ _ h := ⟨h.bounded,h.live,h.words,h.arguments⟩

theorem local_eval {g f cd call used p e} (gw : g.all wordy = true)
    (agree : Agrees len r g f cd call used) (he : Bounded e) (live : len.holds e)
    (ok : Grow.copies (pairing len r used) (fun _ => true) p (p.map r.move) none () = true) :
    p.eval (value g cd) call {} (fun a => output (contents a)) e EVM.blank =
    (p.map r.move).eval (value f call) call {} (fun a => output (contents a)) (r.start e) EVM.blank := by
  unfold Grow.eval
  refine Grow.copies_ok (law gw agree) _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok (r.initial he live) rfl ?_
  intro st x y s _ _ eq
  simp only [contents,eq]

namespace Local

/-- A parameter may name a computed expression. Keep its whole prefix
    independent of temporary binders, including those inside a turn. -/
def frozen (n : Nat) : Kernel.Node → Bool
  | .wvar i | .var i | .pick _ _ i => decide (i < n)
  | _ => true

private theorem before {g : Nodes} {n j} (h : (g.take n).all (frozen n) = true) (le : n ≤ j) :
    (g.take n).all (avoids [j]) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have := List.all_eq_true.mp h x hx
  cases x <;> try rfl
  all_goals
    simp only [frozen,decide_eq_true_eq] at this
    simp [avoids,elem]; omega

/-- Copy back only invertibly numbered words. The reserved slots hold
    the link, the parameters and the suspended stack, never a result. -/
def restore (r : Numbering) (slots : List Nat) (origin u : Env) : Env :=
  {origin with arr := u.arr, word := (fun i =>
    if r.back (r.move i) = i ∧ r.move i ∉ slots then u.word (r.move i) else origin.word i)}

theorem restore_start (r : Numbering) (slots values : List Nat) (e : Env) :
    restore r slots e (r.start e slots values) = e := by
  have s := same_assign (r.start e) slots values
  change Same slots (r.start e) (r.start e slots values) at s
  obtain ⟨f,eq,h⟩ := s
  rw [eq]
  unfold restore
  suffices z : (fun i => if r.back (r.move i) = i ∧ r.move i ∉ slots then f (r.move i) else e.word i) = e.word by
    rw [z]; rfl
  funext i
  split
  · rename_i t
    rw [h _ t.2]
    exact congrArg e.word t.1
  · rfl

theorem restore_same {ids js : List Nat} {e u : Env} {a slots vals}
    (s : Same js (refill (r.start e slots vals) a) u)
    (back : js.all (fun j => usedBy (members ids) (r.back j)) = true) :
    Same ids (refill e u.arr) (restore r slots e u) := by
  refine ⟨_,rfl,?_⟩
  intro i h
  simp only [refill]
  split
  · rename_i t
    have no : r.move i ∉ js := fun m => h (t.1 ▸ usedBy_mem (List.all_eq_true.mp back _ m))
    rw [s.word no]
    exact ((same_assign (r.start e) slots vals).word t.2).trans (congrArg e.word t.1)
  · rfl

def pairing (len : Length) (r : Numbering) (slots used : List Nat) (limit : Nat) : Pairing Unit :=
  {ArrayCall.pairing len r used with
    both := fun _ i j => if i ≠ len.slot ∧ j = r.move i ∧ r.back j = i ∧ j ∉ slots ∧ limit ≤ i
      then some () else none}

private def Related (len : Length) (r : Numbering) (g : Nodes) (cd : TxCall)
    (slots args : List Nat) (origin e u : Env) :=
  Matches len r e u slots args (value g cd e) ∧ e = refill (restore r slots origin u) e.arr

variable {g f : Nodes} {cd : TxCall} {slots args used : List Nat} {limit : Nat}

def projection (len : Length) (r : Numbering) (g f : Nodes) (slots args used : List Nat) :=
  used.all (projectedRowWith true slots args len (bare g).node (bare f).node false 0 (members used) r)

private theorem law (origin : Env) (gw : g.all wordy = true)
    (proj : projection len r g f slots args used = true)
    (free : (g.take limit).all (frozen limit) = true)
    (early : args.all (fun i => decide (i < limit)) = true)
    (lock : ∀ i ∈ args, r.move i ∈ slots) :
    (pairing len r slots used limit).Law (value g cd) (value f cd)
      (fun _ => Related len r g cd slots args origin) where
  has h seen := projectedRows_ok (call := cd) gw proj rfl rfl (fun _ => rfl) (by simp) h.1 _ (usedBy_mem seen)
  words := id
  count h _ le := Nat.lt_of_le_of_lt le (value_lt gw h.1.bounded cd _)
  learn _ _ h := h
  both := by
    intro st st' e u i j x h ok small
    simp only [pairing] at ok
    split at ok <;> try contradiction
    rename_i cond
    obtain ⟨safe,rfl,rev,out,le⟩ := cond
    have different (k : Nat) (inv : r.back (r.move k) = k) (ne : k ≠ i) : r.move k ≠ r.move i :=
      fun eq => ne (inv.symm.trans ((congrArg r.back eq).trans rev))
    refine ⟨⟨bind_lt h.1.bounded _ small,Length.keep h.1.live (same_bind e i x) (by simp [Ne.symm safe]),?_,?_⟩,?_⟩
    · intro k inv unlocked
      rw [bindWord_eq,bindWord_eq]
      by_cases eq : k = i
      · subst k; simp [put]
      simp only [put,ite_eq_right eq,ite_eq_right (different k inv eq),h.1.words k inv unlocked]
    · intro k hk
      have diff : r.move k ≠ r.move i := fun eq => out (eq ▸ lock _ hk)
      rw [steady (before free le) (of_decide_eq_true (List.all_eq_true.mp early k hk)) (same_bind e i x),
        h.1.arguments k hk,(same_bind _ _ _).word (by simpa using diff)]
    · have eq := h.2
      generalize z : e.arr = a at eq
      rw [eq,bindWord_eq,bindWord_eq]
      simp only [refill,restore]
      congr 1
      funext k
      by_cases ki : k = i
      · subst k; simp [put,rev,out]
      simp only [put,ite_eq_right ki]
      split
      · rename_i t
        simp [different k t.1 ki]
      · rfl
  apart := by intros; contradiction
  fill := by
    intro st e u a b h
    refine ⟨⟨h.1.bounded,h.1.live,h.1.words,?_⟩,?_⟩
    · intro i hi; rw [fill_value gw]; exact h.1.arguments i hi
    · rw [h.2]; rfl

theorem local_eval {p child : Grow} {e u : Env} (gw : g.all wordy = true)
    (proj : projection len r g f slots args used = true)
    (free : (g.take limit).all (frozen limit) = true)
    (early : args.all (fun i => decide (i < limit)) = true)
    (lock : ∀ i ∈ args, r.move i ∈ slots)
    (match_ : Matches len r e u slots args (value g cd e))
    (start : restore r slots e u = e)
    (ok : p.copies (pairing len r slots used limit) (fun _ => true) child none () = true)
    (ex : Extra) (k : Tail) (own : Own) :
    p.eval (value g cd) cd ex k e own =
    child.eval (value f cd) cd ex (fun a => k (restore r slots e a)) u own := by
  unfold Grow.eval
  refine Grow.copies_ok (law e gw proj free early lock) _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok
    ⟨match_,by rw [start]; rfl⟩ (by have := congrArg Env.arr start.symm; exact this) ?_
  intro st x y s _ h eq
  exact congrArg (fun a => k a s) (h.2.trans (by rw [eq]; rfl))

end Local
end Tarn.Tx.Procedure.ArrayCall
