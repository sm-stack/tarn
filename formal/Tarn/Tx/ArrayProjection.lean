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

def Numbering.start (r : Numbering) (e : Env) : Env := {e with word := e.word ∘ r.back}

structure Matches (len : Length) (r : Numbering) (e u : Env) : Prop where
  bounded : Bounded e
  live : len.holds e
  words : ∀ i, r.back (r.move i) = i → e.word i = u.word (r.move i)

theorem Numbering.initial {len : Length} {e} (r : Numbering) (he : Bounded e) (h : len.holds e) :
    Matches len r e (r.start e) :=
  ⟨he,h,fun _ eq => congrArg e.word eq.symm⟩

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

def projectedRow (len : Length) (a b : Nat → Option Kernel.Node) (copy : Bool) (header set : Nat)
    (r : Numbering) (i : Nat) : Bool :=
    let j := r.move i
    match a i with
    | some (.wvar x) => decide ((r.back (r.move x) = x ∧ b j = some (.wvar (r.move x))) ∨
        x = len.slot ∧ b j = some (.num len.count))
    | some (.num x) => decide (b j = some (.num x))
    | some (.word off) => decide (copy = true ∧ header+off < W ∧ b j = some (.word (header+off)))
    | some (.read x) => copy && decide (x < i) && usedBy set x && shiftedRead b header (r.move x) j
    | some .size => decide (copy = true ∧ 2 ≤ j ∧ b (j-2) = some (.num header) ∧
        b (j-1) = some .size ∧ b j = some (.op .sub [j-1,j-2]))
    | some (.ite c x y) =>
      allBelowB i [c,x,y] && [c,x,y].all (usedBy set) &&
      allBelowB j [r.move c,r.move x,r.move y] && decide (b j = some (.ite (r.move c) (r.move x) (r.move y)))
    | some n@(.op _ xs) | some n@(.keccak xs) | some n@(.hash xs _) =>
      allBelowB i xs && xs.all (usedBy set) && allBelowB j (xs.map r.move) &&
        decide (b j = some (Tidying.rename r.move n))
    | _ => false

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

theorem projected_ok {g f copy header used ids} {cd : TxCall} {mem base addr}
    (gw : g.all wordy = true) (ok : projected len g f copy header used ids r = true)
    (real : cd.Padded) (room : header + (if copy then cd.size else 0) < W) :
    Agrees len r g f cd (callee copy cd mem base header addr) used := by
  obtain ⟨_,each⟩ := Bool.and_eq_true_iff.mp ok
  intro e u rel i hi
  have a := bare_ok g
  have b := bare_ok f
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have h := List.all_eq_true.mp each i hi
    have mapEq (xs : List Nat) (below : allBelow i xs) (args : xs.all (usedBy (members used)) = true) :
        xs.map (value g cd e) = (xs.map r.move).map (value f (callee copy cd mem base header addr) u) := by
      induction xs with
      | nil => rfl
      | cons j js tail =>
        obtain ⟨lt,rest⟩ := below
        obtain ⟨seen,others⟩ := Bool.and_eq_true_iff.mp args
        rw [List.map_cons,List.map_cons,List.map_cons,tail rest others]
        exact congrArg (· :: _) (ih j lt (usedBy_mem seen))
    unfold value at mapEq ⊢
    dsimp only [projectedRow] at h
    split at h <;> try contradiction
    · rename_i j node
      rw [den_wvar _ _ _ _ _ (ctx_node a node)]
      rcases of_decide_eq_true h with ⟨valid,unchanged⟩ | ⟨rfl,number⟩
      · rw [den_wvar _ _ _ _ _ (ctx_node b unchanged)]
        exact rel.words _ valid
      rw [den_num _ _ _ _ _ (ctx_node b number)]
      exact rel.live
    · rename_i x node
      rw [den_num _ _ _ _ _ (ctx_node a node),den_num _ _ _ _ _ (ctx_node b (of_decide_eq_true h))]
    · rename_i off node
      obtain ⟨rfl,lt,src⟩ := of_decide_eq_true h
      rw [den_word _ _ _ _ _ (ctx_node a node),den_word _ _ _ _ _ (ctx_node b src)]
      have moved : PackedCall.shifted header off = header+off := by
        change (W + 0 - (if (header+off)%W < header then 1 else 0)) % W ||| (header+off)%W = _
        rw [Nat.mod_eq_of_lt lt,ite_eq_right (by omega),Nat.add_zero,Nat.sub_zero,Nat.mod_self,Nat.zero_or]
      rw [← moved]
      exact (calldata mem base header addr off real room (by omega)).symm
    · rename_i x node
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl,lt⟩,seen⟩,src⟩ := h
      rw [den_read _ _ _ _ _ (ctx_node a node) lt]
      change loadWord cd.data (value g cd e x) = value f _ _ _
      rw [shiftedRead_ok src,← ih x lt (usedBy_mem seen)]
      exact (calldata mem base header addr _ real room (value_lt gw rel.bounded cd x)).symm
    · rename_i node
      obtain ⟨rfl,lt,num,size,sub⟩ := of_decide_eq_true h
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
      | rw [den_keccak _ _ _ _ _ (ctx_node a (by assumption)) pre,den_keccak _ _ _ _ _ (ctx_node b (of_decide_eq_true src)) post,mapEq _ pre args]; rfl
      | rw [den_hash _ _ _ _ _ (ctx_node a (by assumption)) pre,den_hash _ _ _ _ _ (ctx_node b (of_decide_eq_true src)) post,mapEq _ pre args]; rfl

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
    refine ⟨bind_lt h.bounded _ small,Length.keep h.live (same_bind e i x) (by simp [Ne.symm free]),?_⟩
    intro k valid
    rw [bindWord_eq,bindWord_eq]
    by_cases equal : k = i
    · subst k; simp [put]
    have diff : r.move k ≠ r.move i := fun eq => equal (valid.symm.trans ((congrArg r.back eq).trans rev))
    simp only [put,ite_eq_right equal,ite_eq_right diff,h.words k valid]
  apart := by intros; contradiction
  fill _ _ h := ⟨h.bounded,h.live,h.words⟩

theorem local_eval {g f cd call used p e} (gw : g.all wordy = true)
    (agree : Agrees len r g f cd call used) (he : Bounded e) (live : len.holds e)
    (ok : Grow.copies (pairing len r used) (fun _ => true) p (p.map r.move) none () = true) :
    p.eval (value g cd) call {} (fun a => output (contents a)) e EVM.blank =
    (p.map r.move).eval (value f call) call {} (fun a => output (contents a)) (r.start e) EVM.blank := by
  unfold Grow.eval
  refine Grow.copies_ok (law gw agree) _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok (r.initial he live) rfl ?_
  intro st x y s _ _ eq
  simp only [contents,eq]

end Tarn.Tx.Procedure.ArrayCall
