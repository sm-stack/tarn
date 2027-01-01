/- Checked instruction boundaries in a packed pure frame. The original
   run supplies the operands and each rule consumes at least one step. -/
import Tarn.Tx.PageRun

namespace Tarn.Tx.PackedCall
open EVM (From frame)

theorem readTable {a : Image} {points : Point → Prop} {x : Point}
    {next dest base start upper : Nat} {addr : Option Nat} {data : List Nat}
    (invalid : EVM.isDest a.code 0 = false)
    (pin : tableSource a.original a.page addr = data) (fits : 32 ≤ a.base)
    (ok : packedRead a.code a.page data x.pc x.pos next dest base start upper addr = true)
    (go : points (x.after next dest (· - 2))) : Valid a points x := by
  intro n ih cd owner own st mem out input same depth words within run
  cases n with
  | zero => contradiction
  | succ n =>
    have source : tableSource cd a.page addr = data := by
      cases addr <;> simp only [tableSource,input.chain] at pin ⊢ <;> exact pin
    apply packedRead_ok invalid source ok run within fits
    intro st' mem' eq bounded run
    subst st'
    refine ih _ go _ (by omega) input same ?_ (fun _ h => words _ (List.mem_of_mem_drop h)) bounded run
    rw [List.length_drop]
    exact Point.after_depth depth

private theorem pushed {v : Nat} {st : List Nat} (small : v < W)
    (words : ∀ w ∈ st, w < W) : ∀ w ∈ v::st, w < W := by
  intro w h
  rcases List.mem_cons.mp h with rfl | h
  · exact small
  · exact words w h

theorem literal {a : Image} {points : Point → Prop} {x : Point}
    {next dest stop v : Nat} {form : Literal}
    (small : v < W) (src : path a.code x.pc [.push v] = some next)
    (dst : literalAt a.page x.pos v form = some stop)
    (edge' : edge a.page stop dest = true)
    (go : points (x.after next dest (· + 1))) : Valid a points x := by
  intro n ih cd owner own st mem out input same depth words within run
  obtain ⟨_,h,src⟩ := cons src
  cases src
  cases n with
  | zero => contradiction
  | succ n =>
    have r := advance (m' := frame ⟨next,v::st,mem⟩ owner []) (step_next (i := .push v) h rfl) run
    exact literalAt_ok dst (edge_ok edge' (ih _ go _ (by omega) input same
      (Point.after_depth depth) (pushed small words) within r))

theorem inputSize {a : Image} {points : Point → Prop} {x : Point}
    {next dest stop : Nat}
    (src : path a.code x.pc [.cdsize] = some next)
    (dst : path a.page x.pos (visibleSize a.header) = some stop)
    (edge' : edge a.page stop dest = true)
    (go : points (x.after next dest (· + 1))) : Valid a points x := by
  intro n ih cd owner own st mem out input same depth words within run
  obtain ⟨_,h,src⟩ := cons src
  cases src
  cases n with
  | zero => contradiction
  | succ n =>
    have r := advance (m' := frame ⟨next,a.original.size::st,mem⟩ owner [])
      (step_next (i := .cdsize) h (by simp only [execI,Nat.mod_eq_of_lt input.real.1])) run
    exact visibleSize_ok input.size input.room dst (edge_ok edge' (ih _ go _ (by omega) input same
      (Point.after_depth depth) (pushed input.real.1 words) within r))

theorem inputWord {a : Image} {points : Point → Prop} {x : Point}
    {next dest stop : Nat}
    (src : path a.code x.pc [.cdload] = some next)
    (dst : path a.page x.pos (inputLoad a.header) = some stop)
    (edge' : edge a.page stop dest = true)
    (go : points (x.after next dest id)) : Valid a points x := by
  intro n ih cd owner own st mem out input same depth words within run
  obtain ⟨_,h,src⟩ := cons src
  cases src
  cases n with
  | zero => contradiction
  | succ n =>
    cases st with
    | nil => simp [EVM.segment,EVM.step,frame,h,EVM.execute,EVM.ofStock] at run
    | cons off rest =>
      have r := advance (m' := frame ⟨next,a.original.word off::rest,mem⟩ owner [])
        (step_next (i := .cdload) h rfl) run
      exact loadOps_ok input (words off (by simp)) dst (edge_ok edge' (ih _ go _ (by omega) input same
        (Point.after_depth depth) (pushed (a.original.toCall.word_lt off)
          (fun _ m => words _ (List.mem_cons_of_mem off m))) within r))

theorem value {a : Image} {points : Point → Prop} {x : Point}
    {next dest stop : Nat} (rootPage : a.header = 0)
    (src : path a.code x.pc [.callvalue] = some next)
    (dst : path a.page x.pos [.callvalue] = some stop)
    (edge' : edge a.page stop dest = true)
    (go : points (x.after next dest (· + 1))) : Valid a points x := by
  intro n ih cd owner own st mem out input same depth words within run
  obtain ⟨_,h,src⟩ := cons src
  obtain ⟨_,k,dst⟩ := cons dst
  cases src
  cases dst
  cases n with
  | zero => contradiction
  | succ n =>
    have r := advance (m' := frame ⟨next,a.original.value % W::st,mem⟩ owner [])
      (step_next (i := .callvalue) h rfl) run
    refine onward (m' := frame ⟨stop,a.original.value % W::st,mem⟩ own [])
      (step_next (i := .callvalue) k ?_) (edge_ok edge' (ih _ go _ (by omega) input same
        (Point.after_depth depth) (pushed (Nat.mod_lt _ (Nat.two_pow_pos 256)) words) within r))
    rw [same rootPage]
    rfl

end Tarn.Tx.PackedCall
