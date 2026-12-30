/- A closed call on a calldata slice. The input starts at 32. Clearing the
   output at 0 after the copy keeps the windows disjoint for every length. -/
import Tarn.Tx.Closed

namespace Tarn.Tx

def precompileSlice (p : Precompile) (off len : Nat) : Tx Nat := fun cd own =>
  match precompileWord cd.toCall p (bytesAt cd.data off len) with
  | none => .reverts []
  | some w => .pure w own

/-- Keep the complete response available to relay, replySize and replyWord.
    A second call invalidates this response just as for an external call. -/
def precompileReply (p : Precompile) (xs : List Nat) : Tx (List Nat) := fun cd own =>
  match precompileBytes cd.toCall p (wordsBytes xs) with
  | none => .reverts []
  | some bs => .pure bs own

def precompileSliceReply (p : Precompile) (off len : Nat) : Tx (List Nat) := fun cd own =>
  match precompileBytes cd.toCall p (bytesAt cd.data off len) with
  | none => .reverts []
  | some bs => .pure bs own

namespace DAG
open Kernel
open EVM (ofStock From frame)

inductive Closed where
  | words (p : Precompile)
  | slice (p : Precompile)
  deriving Repr, DecidableEq

def Closed.addr : Closed → Nat
  | .words p | .slice p => p.addr

def closedRun (cd : TxCall) (pc : Closed) (xs : List Nat) (k : List Nat → Nat → Run) : Run :=
  match pc with
  | .words p => closedCall cd p xs k
  | .slice p =>
    match xs with
    | [off,len] =>
      match precompileBytes cd.toCall p (bytesAt cd.data off len) with
      | none => .reverts []
      | some bs => k bs (firstWord bs)
    | _ => .reverts []

theorem _root_.Tarn.Tx.Link.slicedCall (cd : TxCall) (s : Own) (p : Precompile) (off len : Nat)
    (k : Nat → Tx (List Nat)) {R : List Nat → Nat → Run} (hk : ∀ d a, k a cd s = R d a) :
    (Tx.precompileSlice p off len >>= k) cd s = closedRun cd (.slice p) [off,len] R := by
  change Run.bind (Tx.precompileSlice p off len cd s) (fun a => k a cd) = _
  simp only [Tx.precompileSlice,closedRun,precompileWord]
  cases precompileBytes cd.toCall p (bytesAt cd.data off len) with
  | none => rfl
  | some bs => exact hk bs _

theorem _root_.Tarn.Tx.Link.fullCall (cd : TxCall) (s : Own) (p : Precompile) (xs : List Nat)
    (k : List Nat → Tx (List Nat)) {R : List Nat → Nat → Run} (hk : ∀ d a, k d cd s = R d a) :
    (Tx.precompileReply p xs >>= k) cd s = closedRun cd (.words p) xs R := by
  change Run.bind (Tx.precompileReply p xs cd s) (fun d => k d cd) = _
  simp only [Tx.precompileReply,closedRun,closedCall,recovered]
  cases precompileBytes cd.toCall p (wordsBytes xs) with
  | none => rfl
  | some bs => exact hk bs _

theorem _root_.Tarn.Tx.Link.fullSlice (cd : TxCall) (s : Own) (p : Precompile) (off len : Nat)
    (k : List Nat → Tx (List Nat)) {R : List Nat → Nat → Run} (hk : ∀ d a, k d cd s = R d a) :
    (Tx.precompileSliceReply p off len >>= k) cd s = closedRun cd (.slice p) [off,len] R := by
  change Run.bind (Tx.precompileSliceReply p off len cd s) (fun d => k d cd) = _
  simp only [Tx.precompileSliceReply,closedRun]
  cases precompileBytes cd.toCall p (bytesAt cd.data off len) with
  | none => rfl
  | some bs => exact hk bs _

def sliceCode (p : Precompile) (d z : Nat) : List (Nat × Instr × Nat) :=
  [(0,.dup 2,1),(1,.swap 1,2),(2,.push 32,4),(4,.cdcopy,5),(5,.push 0,6),
   (6,.push 0,7),(7,.mstore,8),(8,.push 0,9),(9,.push 32,11),(11,.swap 2,12),
   (12,.push 32,14),(14,.push p.addr,17),(17,.push 0,18),(18,.not,19),
   (19,.staticcall,20),(20,.push d,23),(23,.jumpi,24),(24,.push 0,25),
   (25,.push 0,26),(26,.revert,27),(27+z,.jumpdest,28+z),(28+z,.push 0,29+z),(29+z,.mload,30+z)]

def checkSlice (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (p : Precompile) (xs : List Nat) (j : Nat) :
    Option CState :=
  let r := w.atN j
  let ts := drop 2 s.tags
  let z := cond (isDest code (s.pc+27)) 0 3
  if ((sliceCode p (s.pc+(27+z)) z).all fun (k,i,n) => decide (opcode code (s.pc+k) = some (ofStock i,s.pc+n))) = true ∧
      isRoom code (s.pc+27) z = true ∧ isDest code (s.pc+(27+z)) = true ∧ xs.length = 2 ∧ operands g w s.tags xs = true ∧
      (bare w.low).node r = some (.wvar j) ∧ fresh w.low j r ts = true then
    some ⟨s.pc+(30+z),.is r :: ts,[Seg.word 0 (.is r)]⟩
  else none

theorem slice_ok {z g w code cd p} {ex : Extra} {s xs j t} {k : List Nat → Tail} (v : Valid g w)
    (h : checkSlice g w code s p xs j = some t) (next : ∀ d, Resume w.low code cd {ex with ret := d} t (Reach [j] z) (k d)) :
    Resume w.low code cd ex s z fun e own =>
      closedRun cd (.slice p) (xs.map (value g cd e)) fun d a => k d (bindWord e j a) own := by
  intro e own m hz he hm
  letI : Modulus P := ⟨by decide, by decide⟩
  have addr : Precompile.ofAddr p.addr = some p := by cases p <;> rfl
  have small := Nat.not_le_of_lt (PureCall.precompile_addr_lt addr)
  simp only [checkSlice,opcode_eq] at h
  generalize cond (isDest code (s.pc+27)) 0 3 = room at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨steps,_,dest,len,args,node,fr⟩ := ok
  obtain _|⟨a,xs⟩ := xs
  · cases len
  obtain _|⟨b,xs⟩ := xs
  · cases len
  obtain _|⟨c,xs⟩ := xs
  case cons => cases len
  simp only [sliceCode,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at steps
  obtain ⟨d0,d1,d2,d4,d5,d6,d7,d8,d9,d11,d12,d14,d17,d18,d19,d20,d23,d24,d25,d26,d27,d28,d29⟩ := steps
  rw [Nat.add_zero] at d0
  replace dest := ex.dest dest
  obtain ⟨pc,stack,μ⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  obtain ⟨st,eq,hs⟩ := pop v args he hm.2.1
  change stack = value g cd e a :: value g cd e b :: st at eq
  subst stack
  let off := value g cd e a
  let n := value g cd e b
  let copied := copyData cd.data off 32 n μ
  let μ' := storeWord copied 0 0
  have read : bytesAt μ' 32 n = bytesAt cd.data off n := by
    refine bytesAt_congr _ _ _ fun i hi => ?_
    rw [show μ' (32+i) = copied (32+i) from storeWord_out _ _ _ (.inr (by omega))]
    simp only [copied,copyData]
    rw [ite_eq_left ⟨by omega,by omega⟩,Nat.add_sub_cancel_left,Nat.mod_mod]
  have norm : (bytesAt cd.data off n).map (· % 256) = bytesAt cd.data off n := by
    simpa using List.map_congr_left (l := bytesAt cd.data off n) (f := (· % 256)) (g := id)
      (fun b hb => Nat.mod_eq_of_lt (bytesAt_lt _ _ _ b hb))
  have call : cd.chain.precompile p (bytesAt μ' 32 n) =
      precompileBytes cd.toCall p (bytesAt cd.data off n) := by rw [read,precompileBytes,norm]
  let d := s.pc+(27+room)
  simp only [List.map_cons,List.map_nil,closedRun]
  refine onward (m' := frame ⟨s.pc+1,n::off::n::st,μ⟩ own ex.ret) (step_next (ex.fetch d0) rfl) <|
    onward (m' := frame ⟨s.pc+2,off::n::n::st,μ⟩ own ex.ret) (step_next (ex.fetch d1) rfl) <|
    onward (m' := frame ⟨s.pc+4,32::off::n::n::st,μ⟩ own ex.ret) (step_next (ex.fetch d2) rfl) <|
    onward (m' := frame ⟨s.pc+5,n::st,copied⟩ own ex.ret) (step_next (ex.fetch d4) rfl) <|
    onward (m' := frame ⟨s.pc+6,0::n::st,copied⟩ own ex.ret) (step_next (ex.fetch d5) rfl) <|
    onward (m' := frame ⟨s.pc+7,0::0::n::st,copied⟩ own ex.ret) (step_next (ex.fetch d6) rfl) <|
    onward (m' := frame ⟨s.pc+8,n::st,μ'⟩ own ex.ret) (step_next (ex.fetch d7) rfl) <|
    onward (m' := frame ⟨s.pc+9,0::n::st,μ'⟩ own ex.ret) (step_next (ex.fetch d8) rfl) <|
    onward (m' := frame ⟨s.pc+11,32::0::n::st,μ'⟩ own ex.ret) (step_next (ex.fetch d9) rfl) <|
    onward (m' := frame ⟨s.pc+12,n::0::32::st,μ'⟩ own ex.ret) (step_next (ex.fetch d11) rfl) <|
    onward (m' := frame ⟨s.pc+14,32::n::0::32::st,μ'⟩ own ex.ret) (step_next (ex.fetch d12) rfl) <|
    onward (m' := frame ⟨s.pc+17,p.addr::32::n::0::32::st,μ'⟩ own ex.ret) (step_next (ex.fetch d14) rfl) <|
    onward (m' := frame ⟨s.pc+18,0::p.addr::32::n::0::32::st,μ'⟩ own ex.ret) (step_next (ex.fetch d17) rfl) <|
    onward (m' := frame ⟨s.pc+19,(W-1)::p.addr::32::n::0::32::st,μ'⟩ own ex.ret) (step_next (ex.fetch d18) rfl) ?_
  cases out : precompileBytes cd.toCall p (bytesAt cd.data (value g cd e a) (value g cd e b)) with
  | none =>
    rw [out] at call
    refine onward (m' := frame ⟨s.pc+20,0::st,μ'⟩ own []) ?_ <|
      onward (m' := frame ⟨s.pc+23,d::0::st,μ'⟩ own []) (step_next (ex.fetch d20) rfl) <|
      onward (m' := frame ⟨s.pc+24,st,μ'⟩ own []) (step_next (ex.fetch d23) rfl) <|
      onward (m' := frame ⟨s.pc+25,0::st,μ'⟩ own []) (step_next (ex.fetch d24) rfl) <|
      onward (m' := frame ⟨s.pc+26,0::0::st,μ'⟩ own []) (step_next (ex.fetch d25) rfl) ⟨1,?_⟩
    · exact (step_precompile (ex.fetch d19) small addr).trans (by rw [call])
    · exact step_done (out := .reverts []) (ex.fetch d26) rfl
  | some bs =>
    rw [out] at call
    let ν := copyBytes bs 0 (min 32 bs.length) μ'
    have word : loadWord ν 0 = firstWord bs := PureCall.padded copied 0 bs
    have low : firstWord bs < W := word ▸ loadWord_lt ν 0
    refine onward (m' := frame ⟨s.pc+20,1::st,ν⟩ own bs) ?_ <|
      onward (m' := frame ⟨s.pc+23,d::1::st,ν⟩ own bs) (step_next (ex.fetch d20) rfl) <|
      onward (m' := frame ⟨d,st,ν⟩ own bs) (step_next (ex.fetch d23) (by simp only [execI,d,dest]; rfl)) <|
      onward (m' := frame ⟨s.pc+(28+room),st,ν⟩ own bs) (step_next (ex.fetch d27) rfl) <|
      onward (m' := frame ⟨s.pc+(29+room),0::st,ν⟩ own bs) (step_next (ex.fetch d28) rfl) <|
      onward (m' := frame ⟨s.pc+(30+room),firstWord bs::st,ν⟩ own bs) ?_ ?_
    · exact (step_precompile (ex.fetch d19) small addr).trans (by rw [call])
    · exact step_next (ex.fetch d29) (by rw [← word]; rfl)
    have top : TagOk P cd.toCall Kernel.noLoops (bindWord e j (firstWord bs)) w.low (.is (w.atN j)) (firstWord bs) := by
      refine ⟨?_,low⟩
      rw [Kernel.den_wvar _ _ _ _ _ (ctx_node v.low node)]
      simp [bindWord_eq,put]
    refine next bs _ _ ⟨s.pc+(30+room),firstWord bs::st,ν⟩ (reach_bind hz j _) ?_
      ⟨rfl,⟨top,rebind fr (firstWord bs) (st := st) hs⟩,fun asm given => holds_here (w := Seg.word 0 _) (a := 0) rfl top (fun k h1 h2 => ?_)
        (fun _ _ => rfl) (fun _ _ => low) (memOk_nil' _ asm given)⟩
    · intro i
      simp only [bindWord_eq,put]
      split <;> first | exact low | exact he i
    · have h2' : k < 0 + 32 := h2
      rw [Nat.zero_add,← word,getD_loadWord _ 0 (by omega : k - 0 < 32),Nat.add_sub_cancel' h1]

def checkCall (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (pc : Closed) (xs : List Nat) (j : Nat) :=
  match pc with
  | .words p => checkClosed g w code s p xs j
  | .slice p => checkSlice g w code s p xs j

theorem checkedCall_ok {z g w code cd pc} {ex : Extra} {s xs j t} {k : List Nat → Tail} (v : Valid g w)
    (h : checkCall g w code s pc xs j = some t) (next : ∀ d, Resume w.low code cd {ex with ret := d} t (Reach [j] z) (k d)) :
    Resume w.low code cd ex s z fun e own =>
      closedRun cd pc (xs.map (value g cd e)) fun d a => k d (bindWord e j a) own := by
  cases pc with
  | words p => exact closed_ok v h next
  | slice p => exact slice_ok v h next

end DAG
end Tarn.Tx
