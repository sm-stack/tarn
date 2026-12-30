/- Closed STATICCALL with word input and the first output word. Check the
   failure branch even for precompiles that only fail for lack of gas. -/
import Tarn.Tx.Boundary
import Tarn.Tx.Precompiles
import Tarn.Proof.Precompile
import Tarn.Surface.Export

namespace Tarn.Tx

namespace DAG
open Kernel
open EVM (ofStock From frame segment)

/-- The first output word, zeros where the output is shorter. -/
def firstWord (bs : List Nat) : Nat :=
  beNat ((bs.take 32).map (· % 256) ++ List.replicate (32 - bs.length) 0) 0

/-- The old source link in Turns specializes this to ecrecover. -/
def recovered (cd : TxCall) (xs : List Nat) (k : List Nat → Nat → Run) (p : Precompile := .ecRecover) : Run :=
  match precompileBytes cd.toCall p (wordsBytes xs) with
  | none => .reverts []
  | some bs => k bs (firstWord bs)

abbrev closedCall (cd : TxCall) (p : Precompile) (xs : List Nat) (k : List Nat → Nat → Run) :=
  recovered cd xs k p

theorem _root_.Tarn.Tx.Link.precompiled (cd : TxCall) (s : Own) (p : Precompile) (xs : List Nat)
    (k : Nat → Tx (List Nat)) {R : List Nat → Nat → Run} (hk : ∀ d a, k a cd s = R d a) :
    (Tx.precompile p xs >>= k) cd s = closedCall cd p xs R := by
  change Run.bind (Tx.precompile p xs cd s) (fun a => k a cd) = _
  unfold Tx.precompile closedCall recovered precompileWord
  cases precompileBytes cd.toCall p (wordsBytes xs) with
  | none => rfl
  | some bs => exact hk bs _

/-- Width increment for the input length, output offset and address pushes. -/
def wideCall (p : Precompile) (n : Nat) : Nat := cond (Nat.blt (max p.addr n) 256) 0 1

/-- Input at zero, cleared output just past it. A facet reserves three bytes
    after REVERT. All offsets are relative to the first PUSH0. -/
def closedCode (p : Precompile) (n b d z : Nat) : List (Nat × Instr × Nat) :=
  [(0,.push 0,1),(1,.push n,3+b),(3+b,.mstore,4+b),(4+b,.push 32,6+b),
   (6+b,.push n,8+2*b),(8+2*b,.push n,10+3*b),(10+3*b,.push 0,11+3*b),
   (11+3*b,.push p.addr,13+4*b),(13+4*b,.push 0,14+4*b),(14+4*b,.not,15+4*b),
   (15+4*b,.staticcall,16+4*b),(16+4*b,.push d,19+4*b),(19+4*b,.jumpi,20+4*b),
   (20+4*b,.push 0,21+4*b),(21+4*b,.push 0,22+4*b),(22+4*b,.revert,23+4*b),
   (23+4*b+z,.jumpdest,24+4*b+z),(24+4*b+z,.push n,26+5*b+z),(26+5*b+z,.mload,27+5*b+z)]

/-- The `z` bytes from `pc` on are zeros. -/
def isRoom (code : List Nat) (pc z : Nat) : Bool :=
  (List.range z).all fun i => decide (opcode code (pc+i) = some (.stop,pc+i+1))

def checkClosed (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (p : Precompile) (xs : List Nat) (j : Nat) :
    Option CState :=
  let r := w.atN j
  let n := 32 * xs.length
  let b := wideCall p n
  let z := cond (isDest code (s.pc+(23+4*b))) 0 3
  if ((closedCode p n b (s.pc+(23+4*b+z)) z).all fun (k,i,n) => decide (opcode code (s.pc+k) = some (ofStock i,s.pc+n))) = true ∧
      isRoom code (s.pc+(23+4*b)) z = true ∧ isDest code (s.pc+(23+4*b+z)) = true ∧ allBelowB g.length xs = true ∧
      checkOuts P (bare w.low) s.mem 0 (xs.map w.atN) = true ∧
      (bare w.low).node r = some (.wvar j) ∧ fresh w.low j r s.tags = true then
    some ⟨s.pc+(27+5*b+z),.is r :: s.tags,Seg.word n (.is r) :: remember (live r) s.mem⟩
  else none

theorem closed_ok {z g w code cd p} {ex : Extra} {s xs j t} {k : List Nat → Tail} (v : Valid g w)
    (h : checkClosed g w code s p xs j = some t) (next : ∀ d, Resume w.low code cd {ex with ret := d} t (Reach [j] z) (k d)) :
    Resume w.low code cd ex s z fun e own =>
      closedCall cd p (xs.map (value g cd e)) fun d a => k d (bindWord e j a) own := by
  intro e own m hz he hm
  letI : Modulus P := ⟨by decide, by decide⟩
  let n := 32 * xs.length
  let b := wideCall p n
  have addr : Precompile.ofAddr p.addr = some p := by cases p <;> rfl
  have small := Nat.not_le_of_lt (PureCall.precompile_addr_lt addr)
  simp only [checkClosed,opcode_eq] at h
  generalize hn : 32 * xs.length = len at h
  generalize hb : wideCall p len = width at h
  generalize cond (isDest code (s.pc+(23+4*width))) 0 3 = room at h
  subst width len
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨steps,_,dest,lt,outs,node,fr⟩ := ok
  simp only [closedCode,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at steps
  obtain ⟨p0,p1,p3,p4,p6,p8,p10,p11,p13,p14,p15,p16,p19,p20,p21,p22,p23,p24,p26⟩ := steps
  replace p0 := ex.fetch p0
  rw [Nat.add_zero] at p0
  replace p1 := ex.fetch p1
  replace p3 := ex.fetch p3
  replace p4 := ex.fetch p4
  replace p6 := ex.fetch p6
  replace p8 := ex.fetch p8
  replace p10 := ex.fetch p10
  replace p11 := ex.fetch p11
  replace p13 := ex.fetch p13
  replace p14 := ex.fetch p14
  replace p15 := ex.fetch p15
  replace p16 := ex.fetch p16
  replace p19 := ex.fetch p19
  replace p20 := ex.fetch p20
  replace p21 := ex.fetch p21
  replace p22 := ex.fetch p22
  replace p23 := ex.fetch p23
  replace p24 := ex.fetch p24
  replace p26 := ex.fetch p26
  replace dest := ex.dest dest
  have mem := checkOuts_sound v.low hm.2.2 _ _ outs
  rw [List.length_map,refs v cd e he xs lt] at mem
  obtain ⟨pc,st,μ⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  let μ' := storeWord μ n 0
  have read : bytesAt μ' 0 n = wordsBytes (xs.map (value g cd e)) := by
    rw [← mem,← bytesAt_words μ xs.length 0]
    exact bytesAt_congr _ _ _ fun i _ => by
      rw [show μ' (0+i) = μ (0+i) from storeWord_out _ _ _ (by omega)]
  have norm : (wordsBytes (xs.map (value g cd e))).map (· % 256) = wordsBytes (xs.map (value g cd e)) := by
    rw [← read]
    simpa using List.map_congr_left (l := bytesAt μ' 0 n) (f := (· % 256)) (g := id)
      (fun b hb => Nat.mod_eq_of_lt (bytesAt_lt _ _ _ b hb))
  have call : cd.chain.precompile p (bytesAt μ' 0 n) =
      precompileBytes cd.toCall p (wordsBytes (xs.map (value g cd e))) := by
    rw [read,precompileBytes,norm]
  have low : ∀ bs : List Nat, firstWord bs < W := fun bs => by
    rw [show firstWord bs = _ from (PureCall.padded μ n bs).symm]
    exact loadWord_lt _ _
  unfold closedCall recovered
  let d := s.pc+(23+4*b+room)
  refine onward (m' := frame ⟨s.pc+1,0::st,μ⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+(3+b),n::0::st,μ⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+(4+b),st,μ'⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+(6+b),32::st,μ'⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+(8+2*b),n::32::st,μ'⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+(10+3*b),n::n::32::st,μ'⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+(11+3*b),0::n::n::32::st,μ'⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+(13+4*b),p.addr::0::n::n::32::st,μ'⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+(14+4*b),0::p.addr::0::n::n::32::st,μ'⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+(15+4*b),(W-1)::p.addr::0::n::n::32::st,μ'⟩ own ex.ret) ?_ ?_
  case refine_11 =>
    dsimp only
    cases out : precompileBytes cd.toCall p (wordsBytes (xs.map (value g cd e))) with
    | none =>
      rw [out] at call
      refine onward (m' := frame ⟨s.pc+(16+4*b),0::st,μ'⟩ own []) ?_ <|
        onward (m' := frame ⟨s.pc+(19+4*b),d::0::st,μ'⟩ own []) ?_ <|
        onward (m' := frame ⟨s.pc+(20+4*b),st,μ'⟩ own []) ?_ <|
        onward (m' := frame ⟨s.pc+(21+4*b),0::st,μ'⟩ own []) ?_ <|
        onward (m' := frame ⟨s.pc+(22+4*b),0::0::st,μ'⟩ own []) ?_ ⟨1,?_⟩
      · exact (step_precompile p15 small addr).trans (by rw [call])
      · exact step_next p16 rfl
      · exact step_next p19 (by simp only [execI,ite_true]; rfl)
      · exact step_next p20 rfl
      · exact step_next p21 rfl
      · exact step_done (out := .reverts []) p22 rfl
    | some bs =>
      rw [out] at call
      let ν := copyBytes bs n (min 32 bs.length) μ'
      have word : loadWord ν n = firstWord bs := PureCall.padded μ n bs
      refine onward (m' := frame ⟨s.pc+(16+4*b),1::st,ν⟩ own bs) ?_ <|
        onward (m' := frame ⟨s.pc+(19+4*b),d::1::st,ν⟩ own bs) ?_ <|
        onward (m' := frame ⟨d,st,ν⟩ own bs) ?_ <|
        onward (m' := frame ⟨s.pc+(24+4*b+room),st,ν⟩ own bs) ?_ <|
        onward (m' := frame ⟨s.pc+(26+5*b+room),n::st,ν⟩ own bs) ?_ <|
        onward (m' := frame ⟨s.pc+(27+5*b+room),firstWord bs::st,ν⟩ own bs) ?_ ?_
      case refine_7 =>
        have top : TagOk P cd.toCall Kernel.noLoops (bindWord e j (firstWord bs)) w.low (.is (w.atN j)) (firstWord bs) := by
          refine ⟨?_,low bs⟩
          rw [Kernel.den_wvar _ _ _ _ _ (ctx_node v.low node)]
          simp [bindWord_eq,put]
        refine next bs _ _ ⟨s.pc+(27+5*b+room),firstWord bs::st,ν⟩ (reach_bind hz j _) ?_
          ⟨rfl,⟨top,rebind fr (firstWord bs) (st := st) hm.2.1⟩,fun asm given => holds_here (w := Seg.word n _) (a := n) rfl top (fun k h1 h2 => ?_)
            (fun k hk => ?_) (fun _ _ => low bs) (rebind_mem fr _ hm.2.2 asm given)⟩
        · intro i
          simp only [bindWord_eq,put]
          split <;> first | exact low bs | exact he i
        · have h2' : k < n + 32 := h2
          rw [Nat.zero_add,← word,getD_loadWord _ n (by omega : k - n < 32),Nat.add_sub_cancel' h1]
        · have hk' : k < n ∨ n + 32 ≤ k := hk
          have least : min 32 bs.length ≤ 32 := Nat.min_le_left _ _
          simp only [ν,μ',copyBytes]
          rw [ite_eq_right (by omega)]
          exact storeWord_out _ _ _ hk'
      · exact (step_precompile p15 small addr).trans (by rw [call])
      · exact step_next p16 rfl
      · exact step_next p19 (by simp only [execI,d,b,n,dest]; rfl)
      · exact step_next p23 rfl
      · exact step_next p24 rfl
      · exact step_next p26 (by rw [← word]; rfl)
  · exact step_next p0 rfl
  · exact step_next p1 rfl
  · exact step_next p3 rfl
  · exact step_next p4 rfl
  · exact step_next p6 rfl
  · exact step_next p8 rfl
  · exact step_next p10 rfl
  · exact step_next p11 rfl
  · exact step_next p13 rfl
  · exact step_next p14 rfl

end DAG
end Tarn.Tx
