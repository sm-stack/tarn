/- The closed STATICCALL to ecrecover, precompile 1. The rule fixes every
   instruction from the clearing of the output word to its load, the branch
   on the status among them: status zero goes to REVERT with empty data. The
   model alone would not ask for that, as only gas can make this precompile
   fail. See "Discipline for external calls" in DESIGN.md. -/
import Tarn.Tx.Boundary
import Tarn.Tx.Recover
import Tarn.Proof.Precompile

namespace Tarn.Tx

namespace DAG
open Kernel
open EVM (ofStock From frame segment)

private local instance : Modulus P := ⟨by decide, by decide⟩

/-- The first output word, zeros where the output is shorter. -/
def firstWord (bs : List Nat) : Nat :=
  beNat ((bs.take 32).map (· % 256) ++ List.replicate (32 - bs.length) 0) 0

/-- What `.recover` runs. `k` takes the new return buffer and the word. -/
def recovered (cd : TxCall) (xs : List Nat) (k : List Nat → Nat → Run) : Run :=
  match precompileBytes cd.toCall .ecRecover (wordsBytes xs) with
  | none => .reverts []
  | some bs => k bs (firstWord bs)

/-- Each instruction with its offset and the offset after it. The input is
    at 0, the output at 128, and no other byte of memory changes. `d` is where
    status one goes on, `z` bytes after the REVERT. `recover` takes no such byte,
    or the three zeros that a facet has there (`EVM.marks`). Nothing runs them. -/
def recoverCode (d z : Nat) : List (Nat × Instr × Nat) :=
  [(0,.push 0,1),(1,.push 128,3),(3,.mstore,4),(4,.push 32,6),(6,.push 128,8),(8,.push 128,10),
   (10,.push 0,11),(11,.push 1,13),(13,.push 0,14),(14,.not,15),(15,.staticcall,16),
   (16,.push d,19),(19,.jumpi,20),(20,.push 0,21),(21,.push 0,22),(22,.revert,23),
   (23+z,.jumpdest,24+z),(24+z,.push 128,26+z),(26+z,.mload,27+z)]

/-- The `z` bytes from `pc` on are zeros. -/
def isRoom (code : List Nat) (pc z : Nat) : Bool :=
  (List.range z).all fun i => decide (opcode code (pc+i) = some (.stop,pc+i+1))

def recover (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (xs : List Nat) (j : Nat) :
    Option CState :=
  let r := w.atN j
  let z := cond (isDest code (s.pc+23)) 0 3
  if ((recoverCode (s.pc+(23+z)) z).all fun (k,i,n) => decide (opcode code (s.pc+k) = some (ofStock i,s.pc+n))) = true ∧
      isRoom code (s.pc+23) z = true ∧ isDest code (s.pc+(23+z)) = true ∧ xs.length = 4 ∧ allBelowB g.length xs = true ∧
      checkOuts P (bare w.low) s.mem 0 (xs.map w.atN) = true ∧
      (bare w.low).node r = some (.wvar j) ∧ fresh w.low j r s.tags = true then
    some ⟨s.pc+(27+z),.is r :: s.tags,Seg.word 128 (.is r) :: remember (live r) s.mem⟩
  else none

theorem recover_ok {z g w code cd} {ex : Extra} {s xs j t} {k : List Nat → Tail} (v : Valid g w)
    (h : recover g w code s xs j = some t) (next : ∀ d, Resume w.low code cd {ex with ret := d} t (Reach [j] z) (k d)) :
    Resume w.low code cd ex s z fun e own =>
      recovered cd (xs.map (value g cd e)) fun d a => k d (bindWord e j a) own := by
  intro e own m hz he hm
  simp only [recover,opcode_eq] at h
  generalize cond (isDest code (s.pc+23)) 0 3 = room at h
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨steps,_,dest,len,lt,outs,node,fr⟩ := ok
  simp only [recoverCode,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at steps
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
  rw [List.length_map,refs v cd e he xs lt,len] at mem
  obtain ⟨pc,st,μ⟩ := m
  have hpc : pc = s.pc := hm.1
  subst hpc
  let μ' := storeWord μ 128 0
  have read : bytesAt μ' 0 128 = wordsBytes (xs.map (value g cd e)) := by
    rw [← mem,← bytesAt_words μ 4 0]
    exact bytesAt_congr _ _ _ fun i _ => by
      rw [show μ' (0+i) = μ (0+i) from storeWord_out _ _ _ (by omega)]
  have norm : (wordsBytes (xs.map (value g cd e))).map (· % 256) = wordsBytes (xs.map (value g cd e)) := by
    rw [← read]
    simpa using List.map_congr_left (l := bytesAt μ' 0 128) (f := (· % 256)) (g := id)
      (fun b hb => Nat.mod_eq_of_lt (bytesAt_lt _ _ _ b hb))
  have call : cd.chain.precompile .ecRecover (bytesAt μ' 0 128) =
      precompileBytes cd.toCall .ecRecover (wordsBytes (xs.map (value g cd e))) := by
    rw [read,precompileBytes,norm]
  have low : ∀ bs : List Nat, firstWord bs < W := fun bs => by
    rw [show firstWord bs = _ from (PureCall.padded μ 128 bs).symm]
    exact loadWord_lt _ _
  unfold recovered
  let d := s.pc+(23+room)
  refine onward (m' := frame ⟨s.pc+1,0::st,μ⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+3,128::0::st,μ⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+4,st,μ'⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+6,32::st,μ'⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+8,128::32::st,μ'⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+10,128::128::32::st,μ'⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+11,0::128::128::32::st,μ'⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+13,1::0::128::128::32::st,μ'⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+14,0::1::0::128::128::32::st,μ'⟩ own ex.ret) ?_ <|
    onward (m' := frame ⟨s.pc+15,(W-1)::1::0::128::128::32::st,μ'⟩ own ex.ret) ?_ ?_
  case refine_11 =>
    dsimp only
    cases out : precompileBytes cd.toCall .ecRecover (wordsBytes (xs.map (value g cd e))) with
    | none =>
      rw [out] at call
      refine onward (m' := frame ⟨s.pc+16,0::st,μ'⟩ own []) ?_ <|
        onward (m' := frame ⟨s.pc+19,d::0::st,μ'⟩ own []) ?_ <|
        onward (m' := frame ⟨s.pc+20,st,μ'⟩ own []) ?_ <|
        onward (m' := frame ⟨s.pc+21,0::st,μ'⟩ own []) ?_ <|
        onward (m' := frame ⟨s.pc+22,0::0::st,μ'⟩ own []) ?_ ⟨1,?_⟩
      · exact (step_precompile p15 (by decide) rfl).trans (by rw [call])
      · exact step_next p16 rfl
      · exact step_next p19 (by simp only [execI,ite_true])
      · exact step_next p20 rfl
      · exact step_next p21 rfl
      · exact step_done (out := .reverts []) p22 rfl
    | some bs =>
      rw [out] at call
      let ν := copyBytes bs 128 (min 32 bs.length) μ'
      have word : loadWord ν 128 = firstWord bs := PureCall.padded μ 128 bs
      refine onward (m' := frame ⟨s.pc+16,1::st,ν⟩ own bs) ?_ <|
        onward (m' := frame ⟨s.pc+19,d::1::st,ν⟩ own bs) ?_ <|
        onward (m' := frame ⟨d,st,ν⟩ own bs) ?_ <|
        onward (m' := frame ⟨s.pc+(24+room),st,ν⟩ own bs) ?_ <|
        onward (m' := frame ⟨s.pc+(26+room),128::st,ν⟩ own bs) ?_ <|
        onward (m' := frame ⟨s.pc+(27+room),firstWord bs::st,ν⟩ own bs) ?_ ?_
      case refine_7 =>
        have top : TagOk P cd.toCall Kernel.noLoops (bindWord e j (firstWord bs)) w.low (.is (w.atN j)) (firstWord bs) := by
          refine ⟨?_,low bs⟩
          rw [Kernel.den_wvar _ _ _ _ _ (ctx_node v.low node)]
          simp [bindWord_eq,put]
        refine next bs _ _ ⟨s.pc+(27+room),firstWord bs::st,ν⟩ (reach_bind hz j _) ?_
          ⟨rfl,⟨top,rebind fr (firstWord bs) (st := st) hm.2.1⟩,fun asm given => holds_here (w := Seg.word 128 _) (a := 128) rfl top (fun k h1 h2 => ?_)
            (fun k hk => ?_) (fun _ _ => low bs) (rebind_mem fr _ hm.2.2 asm given)⟩
        · intro i
          simp only [bindWord_eq,put]
          split <;> first | exact low bs | exact he i
        · have h2' : k < 128 + 32 := h2
          rw [Nat.zero_add,← word,getD_loadWord _ 128 (by omega : k - 128 < 32),Nat.add_sub_cancel' h1]
        · have hk' : k < 128 ∨ 128 + 32 ≤ k := hk
          have least : min 32 bs.length ≤ 32 := Nat.min_le_left _ _
          simp only [ν,μ',copyBytes]
          rw [ite_eq_right (by omega)]
          exact storeWord_out _ _ _ hk'
      · exact (step_precompile p15 (by decide) rfl).trans (by rw [call])
      · exact step_next p16 rfl
      · exact step_next p19 (by simp only [execI,d,dest]; rfl)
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
