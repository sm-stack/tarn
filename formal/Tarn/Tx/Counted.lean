import Tarn.Tx.Boundary
import Tarn.Surface.DynamicReturn

namespace Tarn.Tx.DAG
open Kernel CountedReturn
private local instance : Modulus P := ⟨by decide, by decide⟩

-- A stock straight-line block can be verified at any offset. Its proof
-- is parameterized by the original code, so no PC-invariance assumption
-- about its opcodes is necessary.
theorem block_back {cd code base c g ops s m t p pc last out}
    (hc : CtxOk g c) (suffix : c.code = drop base code)
    (b : Rom.Block cd code ops s m t p) (h : Rom.trace c ops pc = some last)
    (endOk : Reaches cd code ⟨base+last,t,p⟩ out) :
    Reaches cd code ⟨base+pc,s,m⟩ out := by
  induction b generalizing pc with
  | nil => cases h; exact endOk
  | @cons i is s m t n u p step _ ih =>
    rw [Rom.trace] at h
    split at h
    · rename_i j d hi
      split at h
      · subst j
        have dec := instr_decode hc hi
        rw [suffix, drop_drop] at dec
        apply reaches_next _ (ih h endOk)
        simp only [Tarn.step, dec, ← Nat.add_assoc]
        exact step _ _
      · contradiction
    · contradiction

def response (dyn : Bool) (cd : Call) (xs : List Nat) :=
  if dyn then DynamicReturn.encode cd xs else
    match xs with
    | n::ws => ws.take (count (ws.length+1) n)
    | [] => []

def header (dyn : Bool) := if dyn then 3 else 1

def epilogue (dyn : Bool) (slots : Nat) :=
  program (slots+1) ++ (if dyn then DynamicReturn.suffix else [])

def counted (g : Nodes) (w : Witness) (code : List Nat) (s : CState)
    (dyn : Bool) (xs : List Nat) :=
  let bs := drop s.pc code
  let slots := xs.length - header dyn
  let ops := epilogue dyn slots
  let len := width ops.length bs
  let c := context w.graph bs len
  allBelowB g.length xs && checkOuts P (bare w.low) s.mem 0 (xs.map w.atN) &&
    piece w.graph bs len && decide (header dyn ≤ xs.length ∧ 32*(slots+1) < DynamicReturn.limit) &&
    (Rom.trace c ops 0).any fun pc => decide (decode (drop pc bs) = some (.ret,1))

theorem counted_ok {g w code s dyn xs z} (v : Valid g w)
    (h : counted g w code s dyn xs = true) (cd ret) :
    Resume w.low code cd ret s z fun e own => .pure (response dyn cd.toCall (xs.map (value g cd e))) own := by
  intro e own m _ he hm
  simp only [counted,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at h
  obtain ⟨⟨⟨⟨lt,outs⟩,table⟩,sz,fit⟩,last,ht,dec⟩ := h
  have hc := context_ok (x := w.graph) (g := w.low) v.low.graph table
  have read := checkOuts_sound v.low hm.2.2 _ _ outs
  rw [List.length_map,refs v cd e he xs lt] at read
  let slots := xs.length - header dyn
  let h := count (slots+1) (loadWord m.mem 0)
  have le : h ≤ slots := by unfold h count; split <;> omega
  change 32*(slots+1) < DynamicReturn.limit at fit
  have big : DynamicReturn.limit < W := by decide
  have init := setup cd.toCall code m.stack m.mem _ (Nat.lt_trans fit big)
  rw [drop_drop] at dec
  have run : Reaches cd.toCall code m (.returns (response dyn cd.toCall (xs.map (value g cd e)))) := by
    rw [← read]
    have len : xs.length = slots + header dyn := by unfold slots; omega
    rw [len]
    have eq : m = ⟨s.pc+0,m.stack,m.mem⟩ := by rw [← hm.1, Nat.add_zero]
    rw [eq]
    cases dyn
    · change Reaches _ _ _ (.returns ((readWords m.mem 32 slots).take (count ((readWords m.mem 32 slots).length+1) (loadWord m.mem 0))))
      rw [DynamicReturn.length_words,takeWords _ _ _ _ le]
      simp only [epilogue,Bool.false_eq_true,ite_false,List.append_nil] at ht
      apply block_back hc (base := s.pc) rfl init ht
      apply reaches_done
      simp [Tarn.step,dec,execI,h]
    · change Reaches _ _ _ (.returns (DynamicReturn.encode cd.toCall (loadWord m.mem 0 ::
        loadWord m.mem 32 :: loadWord m.mem 64 :: readWords m.mem 96 slots)))
      rw [DynamicReturn.encode,DynamicReturn.length_words,takeWords _ _ _ _ le]
      apply block_back hc (base := s.pc) rfl
        (init.append (DynamicReturn.blockFor 96 64 32 (by decide) cd.toCall _ _ _ h (by omega))) ht
      apply reaches_done
      simp only [Tarn.step,dec,execI,Nat.mul_mod_right,ite_true,
        Nat.mul_div_cancel_left _ (by decide : 0 < 32),DynamicReturn.contentsFor]
  obtain ⟨fuel,hr⟩ := run
  exact ⟨fuel,lift_exec cd code own fuel m ret _ hr⟩

end Tarn.Tx.DAG
