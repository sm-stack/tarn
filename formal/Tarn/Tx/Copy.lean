/- The two places where checked code copies its own bytes. Each rule fixes
   the whole instruction sequence, so no span ever holds a CODECOPY and no
   tag claims anything of the bytes copied. Offsets count from the end of
   the checked instructions, past the image where there is one. -/
import Tarn.Tx.Boundary

namespace Tarn.Tx.DAG
open Kernel
open EVM (ofStock From frame segment)

private local instance : Modulus P := ⟨by decide, by decide⟩

/-- CODECOPY of word `i` after an image of `len` bytes, then PUSH0 MLOAD.
    The word becomes word `j`, at 0 over what was known there. -/
def arg (w : Witness) (code : List Nat) (s : CState) (len i j : Nat) : Option CState :=
  match s.tags with
  | .lit dst :: .lit off :: .lit n :: ts =>
    let r := w.atN j
    if (opcode code s.pc = some (ofStock .codecopy,s.pc+1) ∧
        opcode code (s.pc+1) = some (ofStock (.push 0),s.pc+2) ∧
        opcode code (s.pc+2) = some (ofStock .mload,s.pc+3)) ∧
        (dst = 0 ∧ off = code.length + len + 32*i ∧ n = 32) ∧
        (bare w.low).node r = some (.wvar j) ∧ fresh w.low j r ts = true then
      some ⟨s.pc+3,.is r :: ts,Seg.word 0 (.is r) :: remember (live r) s.mem⟩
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
    simp only [bindWord_eq,put]
    split <;> first | exact lt | exact he q
  refine onward (m' := frame ⟨s.pc+1,r,copyCode (ex.full code) (code.length + ex.image.length + 32*i) 0 32 m.mem⟩ own ex.ret)
    (step_next (hm.1.symm ▸ d0) (by simp only [execI,eq,hm.1])) ?_
  refine onward (m' := frame ⟨s.pc+2,0::r,copyCode (ex.full code) (code.length + ex.image.length + 32*i) 0 32 m.mem⟩ own ex.ret)
    (step_next d1 rfl) ?_
  refine onward (m' := frame ⟨s.pc+3,wordAt ex.args i::r,copyCode (ex.full code) (code.length + ex.image.length + 32*i) 0 32 m.mem⟩ own ex.ret)
    (step_next d2 (by simp only [execI,arg_word])) ?_
  have top : TagOk P cd.toCall Kernel.noLoops (bindWord e j (wordAt ex.args i)) w.low (.is (w.atN j)) (wordAt ex.args i) := by
    refine ⟨?_,lt⟩
    rw [Kernel.den_wvar _ _ _ _ _ (ctx_node v.low node)]
    simp [bindWord_eq,put]
  refine next _ _ _ (reach_bind hz j _) bound ⟨rfl,⟨top,rebind fr _ h3⟩,fun asm given =>
    holds_here (w := Seg.word 0 _) (a := 0) rfl top (fun k _ h2 => ?_) (fun k hk => ?_) (fun _ _ => lt)
      (rebind_mem fr _ hm.2.2 asm given)⟩
  · have h2' : k < 32 := by simpa using h2
    rw [← arg_word ex code i m.mem,Nat.zero_add,Nat.sub_zero,getD_loadWord _ 0 h2',Nat.zero_add]
  · have hk' : k < 0 ∨ 0 + 32 ≤ k := hk
    simp only [copyCode]
    rw [ite_eq_right (by omega)]

/-- The end of a constructor. Words `xs` lie past the first `len` bytes of
    memory. CODECOPY puts the image below them and RETURN takes both. -/
def installs (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (len : Nat) (xs : List Nat) : Bool :=
  match s.tags, opcode code (s.pc+1) with
  | .lit dst :: .lit off :: .lit n :: _, some (.push total,pc) =>
    decide ((opcode code s.pc = some (ofStock .codecopy,s.pc+1) ∧
      opcode code pc = some (ofStock (.push 0),pc+1) ∧ opcode code (pc+1) = some (ofStock .ret,pc+2)) ∧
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
  refine onward (m' := frame ⟨s.pc+1,r,copyCode (ex.full code) code.length 0 ex.image.length m.mem⟩ own ex.ret)
    (step_next (hm.1.symm ▸ d0) (by simp only [execI,eq,hm.1])) ?_
  refine onward (m' := frame ⟨pc,n::r,copyCode (ex.full code) code.length 0 ex.image.length m.mem⟩ own ex.ret)
    (step_next (i := .push n) d1 rfl) ?_
  refine onward (m' := frame ⟨pc+1,0::n::r,copyCode (ex.full code) code.length 0 ex.image.length m.mem⟩ own ex.ret)
    (step_next d2 rfl) ?_
  split
  · rename_i whole
    exact ⟨1,step_done (i := .ret) (out := .returns _) d3 (by simp only [execI,whole,ite_true])⟩
  · rename_i part
    exact ⟨1,step_done (i := .ret) (out := .raw _) d3 (by simp only [execI,part,ite_false])⟩

end Tarn.Tx.DAG
