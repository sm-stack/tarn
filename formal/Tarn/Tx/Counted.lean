import Tarn.Tx.Boundary
import Tarn.Surface.DynamicReturn

namespace Tarn.Tx.DAG
open Kernel CountedReturn
open EVM (From frame segment)
private local instance : Modulus P := ⟨by decide, by decide⟩

-- A stock straight-line block can be verified at any offset. Its proof
-- is parameterized by the original code, so no PC-invariance assumption
-- about its opcodes is necessary. Tx cuts the stock rule of EXTCODECOPY.
theorem block_back {cd : TxCall} {code tail base c g ops s m t p pc last own out}
    (hc : CtxOk g c) (suffix : c.code = drop base code) (no : .extcodecopy ∉ ops)
    (b : Rom.Block cd.toCall (code ++ tail) ops s m t p) (h : Rom.trace c ops pc = some last)
    (endOk : ∀ ret, From cd (code ++ tail) (frame ⟨base+last,t,p⟩ own ret) out) :
    ∀ ret, From cd (code ++ tail) (frame ⟨base+pc,s,m⟩ own ret) out := by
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
        replace dec := decode_drop dec tail
        have next : Tarn.step cd.toCall (code ++ tail) ⟨base+pc,s,m⟩ = .next ⟨base+(pc+d),t,n⟩ := by
          simp only [Tarn.step, dec, ← Nat.add_assoc]
          exact step _ _
        intro ret
        have eq := (EVM.step_lift cd (code ++ tail) _ own ret (by rw [next]; nofun) fun _ copy =>
          absurd (dec.symm.trans copy) (by rintro ⟨⟩; exact no (.head _))).1
        rw [next] at eq
        obtain ⟨_,_,eq⟩ := eq
        exact onward eq (ih (fun mem => no (.tail _ mem)) h endOk _)
      · contradiction
    · contradiction

private theorem returned_at {cd : TxCall} {code m own ws}
    (h : Tarn.step cd.toCall code m = .done (.returns ws)) (ret : List Nat) :
    From cd code (frame m own ret) (.pure ws own) := by
  have eq := (EVM.step_lift cd code m own ret (by rw [h]; nofun) fun n copy _ _ => by
    simp only [Tarn.step,copy,execI] at h
    split at h <;> cases h).1
  rw [h] at eq
  exact ⟨1,by rw [segment,show EVM.step cd code (frame m own ret) = _ from eq]; rfl⟩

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
    (h : counted g w code s dyn xs = true) (cd) (ex : Extra) :
    Resume w.low code cd ex s z fun e own => .pure (response dyn cd.toCall (xs.map (value g cd e))) own := by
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
  have init := setup cd.toCall (ex.full code) m.stack m.mem _ (Nat.lt_trans fit big)
  rw [drop_drop] at dec
  replace dec : decode (drop (s.pc+last) (code ++ (ex.image ++ ex.args))) = some (.ret,1) := decode_drop dec _
  suffices run : ∀ ret, From cd (ex.full code) (frame m own ret)
      (.pure (response dyn cd.toCall (xs.map (value g cd e))) own) from run ex.ret
  rw [← read]
  have len : xs.length = slots + header dyn := by unfold slots; omega
  rw [len]
  have eq : m = ⟨s.pc+0,m.stack,m.mem⟩ := by rw [← hm.1, Nat.add_zero]
  rw [eq]
  cases dyn
  · change ∀ ret, From _ _ _ (.pure ((readWords m.mem 32 slots).take (count ((readWords m.mem 32 slots).length+1) (loadWord m.mem 0))) own)
    rw [DynamicReturn.length_words,takeWords _ _ _ _ le]
    simp only [epilogue,Bool.false_eq_true,ite_false,List.append_nil] at ht
    apply block_back hc (tail := ex.image ++ ex.args) (base := s.pc) rfl (by simp [program]) init ht
    apply returned_at
    simp [Tarn.step,dec,execI,h]
  · change ∀ ret, From _ _ _ (.pure (DynamicReturn.encode cd.toCall (loadWord m.mem 0 ::
      loadWord m.mem 32 :: loadWord m.mem 64 :: readWords m.mem 96 slots)) own)
    rw [DynamicReturn.encode,DynamicReturn.length_words,takeWords _ _ _ _ le]
    apply block_back hc (tail := ex.image ++ ex.args) (base := s.pc) rfl
      (by simp [program,DynamicReturn.suffixFor])
      (init.append (DynamicReturn.blockFor 96 64 32 (by decide) cd.toCall _ _ _ h (by omega))) ht
    apply returned_at
    simp only [Tarn.step,dec,execI,Nat.mul_mod_right,ite_true,
      Nat.mul_div_cancel_left _ (by decide : 0 < 32),DynamicReturn.contentsFor]

end Tarn.Tx.DAG
