/- The two places where checked code copies its own bytes. Each rule fixes
   the whole instruction sequence, so no span ever holds a CODECOPY and no
   tag claims anything of the bytes copied. Offsets count from the end of
   the checked instructions, past the image where there is one. -/
import Tarn.Tx.Boundary

namespace Tarn.Tx.DAG
open Kernel

private local instance : Modulus P := ⟨by decide, by decide⟩

/-- CODECOPY of word `i` after an image of `len` bytes, then PUSH0 MLOAD.
    The word becomes word `j`. -/
def arg (w : Witness) (code : List Nat) (s : CState) (len i j : Nat) : Option CState :=
  match s.tags with
  | .lit dst :: .lit off :: .lit n :: ts =>
    let r := w.atN j
    if (opcode code s.pc = some (.base .codecopy,s.pc+1) ∧
        opcode code (s.pc+1) = some (.base (.push 0),s.pc+2) ∧
        opcode code (s.pc+2) = some (.base .mload,s.pc+3)) ∧
        (dst = 0 ∧ off = code.length + len + 32*i ∧ n = 32) ∧
        (bare w.low).node r = some (.wvar j) ∧ fresh w.low j r ts = true then
      some ⟨s.pc+3,.is r :: ts,[]⟩
    else none
  | _ => none

theorem arg_ok {z g w code cd} {ex : Extra} {s len i j t k} (v : Valid g w) (size : ex.image.length = len)
    (h : arg w code s len i j = some t) (next : Resume w.low code cd ex t (Reach [j] z) k) :
    Resume w.low code cd ex s z fun e own => k (bindWord e j (wordAt ex.args i)) own := by
  intro e own m hz he hm
  simp only [arg,opcode_eq] at h
  split at h <;> try contradiction
  rename_i dst off n ts tags
  split at h <;> try contradiction
  rename_i ok
  cases h
  obtain ⟨⟨d0,d1,d2⟩,⟨rfl,rfl,rfl⟩,node,fr⟩ := ok
  replace d0 := ex.fetch d0
  replace d1 := ex.fetch d1
  replace d2 := ex.fetch d2
  subst size
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨_,_,eq,ha,h1⟩ := rel_cons stack
  obtain ⟨_,_,rfl,hb,h2⟩ := rel_cons h1
  obtain ⟨_,r,rfl,hc,h3⟩ := rel_cons h2
  cases ha; cases hb; cases hc
  have lt : wordAt ex.args i < W := loadWord_lt _ _
  have bound : Bounded (bindWord e j (wordAt ex.args i)) := by
    intro q
    simp only [bindWord,put]
    split <;> first | exact lt | exact he q
  refine onward (m' := ⟨⟨s.pc+1,r,copyCode (ex.full code) (code.length + ex.image.length + 32*i) 0 32 m.mem⟩,own,ex.ret⟩)
    (by simp only [step,hm.1,d0,execute,baseStep,baseRet,execI,eq]; rfl) ?_
  refine onward (m' := ⟨⟨s.pc+2,0::r,copyCode (ex.full code) (code.length + ex.image.length + 32*i) 0 32 m.mem⟩,own,ex.ret⟩)
    (by simp only [step,d1,execute,baseStep,baseRet,execI]; rfl) ?_
  refine onward (m' := ⟨⟨s.pc+3,wordAt ex.args i::r,copyCode (ex.full code) (code.length + ex.image.length + 32*i) 0 32 m.mem⟩,own,ex.ret⟩)
    (by simp only [step,d2,execute,baseStep,baseRet,execI,arg_word]; rfl) ?_
  refine next _ _ _ (reach_bind hz j _) bound ⟨rfl,⟨⟨?_,lt⟩,rebind fr _ h3⟩,memOk_nil' _⟩
  rw [Kernel.den_wvar _ _ _ _ _ (ctx_node v.low node)]
  simp [bindWord,put]

/-- The end of a constructor. Words `xs` lie past the first `len` bytes of
    memory. CODECOPY puts the image below them and RETURN takes both. -/
def installs (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (len : Nat) (xs : List Nat) : Bool :=
  match s.tags, opcode code (s.pc+1) with
  | .lit dst :: .lit off :: .lit n :: _, some (.base (.push total),pc) =>
    decide ((opcode code s.pc = some (.base .codecopy,s.pc+1) ∧
      opcode code pc = some (.base (.push 0),pc+1) ∧ opcode code (pc+1) = some (.base .ret,pc+2)) ∧
      dst = 0 ∧ off = code.length ∧ n = len ∧ total = len + 32 * xs.length) &&
    allBelowB g.length xs && checkOuts P (bare w.low) s.mem len (xs.map w.atN)
  | _, _ => false

theorem installs_ok {z g w code cd} {ex : Extra} {s len xs} (v : Valid g w) (size : ex.image.length = len)
    (h : installs g w code s len xs = true) :
    Resume w.low code cd ex s z fun e own =>
      Tx.deploy ex.image (xs.map (value g cd e)) cd own := by
  intro e own m _ he hm
  simp only [installs,opcode_eq] at h
  split at h <;> try contradiction
  rename_i dst off n ts total pc tags d1
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨d0,d2,d3⟩,rfl,rfl,rfl,rfl⟩,lt⟩,outs⟩ := h
  replace d0 := ex.fetch d0
  replace d1 := ex.fetch d1
  replace d2 := ex.fetch d2
  replace d3 := ex.fetch d3
  subst size
  have read := checkOuts_sound v.low hm.2.2 _ _ outs
  rw [List.length_map,refs v cd e he xs lt] at read
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨_,_,eq,ha,h1⟩ := rel_cons stack
  obtain ⟨_,_,rfl,hb,h2⟩ := rel_cons h1
  obtain ⟨_,r,rfl,hc,_⟩ := rel_cons h2
  cases ha; cases hb; cases hc
  have bytes := image_bytes ex code xs.length m.mem
  rw [read] at bytes
  unfold Tx.deploy
  dsimp only
  rw [← bytes,output_mem]
  generalize total : ex.image.length + 32 * xs.length = n at *
  refine onward (m' := ⟨⟨s.pc+1,r,copyCode (ex.full code) code.length 0 ex.image.length m.mem⟩,own,ex.ret⟩)
    (by simp only [step,hm.1,d0,execute,baseStep,baseRet,execI,eq]; rfl) ?_
  refine onward (m' := ⟨⟨pc,n::r,copyCode (ex.full code) code.length 0 ex.image.length m.mem⟩,own,ex.ret⟩)
    (by simp only [step,d1,execute,baseStep,baseRet,execI]; rfl) ?_
  refine onward (m' := ⟨⟨pc+1,0::n::r,copyCode (ex.full code) code.length 0 ex.image.length m.mem⟩,own,ex.ret⟩)
    (by simp only [step,d2,execute,baseStep,baseRet,execI]; rfl) ?_
  split
  · rename_i whole
    exact ⟨1,by simp only [segment,step,d3,execute,baseStep,baseRet,execI,whole,ite_true]; rfl⟩
  · rename_i part
    exact ⟨1,by simp only [segment,step,d3,execute,baseStep,baseRet,execI,part,ite_false]; rfl⟩

end Tarn.Tx.DAG
