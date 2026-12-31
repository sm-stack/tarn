/- Control transfers and literal writes for packed accounts. -/
import Tarn.Tx.PageSteps

namespace Tarn.Tx.PackedCall
open EVM (From frame)

/-- A store whose destination is supplied by the preceding PUSH needs no
    guard. Its bound is checked directly against the transmitted prefix. -/
theorem fixedStore {a : Image} {points : Point → Prop} {x : Point}
    {off next dest stop : Nat} (room : off+32 ≤ a.base)
    (src : path a.code x.pc [.push off,.mstore] = some next)
    (dst : path a.page x.pos [.push off,.mstore] = some stop)
    (edge' : edge a.page stop dest = true)
    (go : points (x.after next dest (· - 1))) : Valid a points x := by
  intro n ih cd owner own st mem out input same depth words within run
  obtain ⟨u,p,src⟩ := cons src
  obtain ⟨_,w,src⟩ := cons src
  obtain ⟨v,q,dst⟩ := cons dst
  obtain ⟨_,s,dst⟩ := cons dst
  cases src
  cases dst
  cases n with
  | zero => contradiction
  | succ n =>
    have r := advance (m' := frame ⟨u,off::st,mem⟩ owner []) (step_next (i := .push off) p rfl) run
    cases st with
    | nil =>
      cases n <;> simp [EVM.segment,EVM.step,frame,w,EVM.execute,EVM.ofStock] at r
    | cons y rest =>
      have r := advance (m' := frame ⟨next,rest,storeWord mem off y⟩ owner [])
        (step_next (i := .mstore) w rfl) r
      refine onward (m' := frame ⟨v,off::y::rest,mem⟩ own []) (step_next (i := .push off) q rfl)
        (onward (step_next (i := .mstore) s rfl) (edge_ok edge' (ih _ go _ (by omega) input same
          ?_ (fun _ h => words _ (List.mem_cons_of_mem y h)) (within.store room y) r)))
      exact Point.after_depth depth

theorem fillZero {a : Image} {points : Point → Prop} {x : Point}
    {off next dest stop : Nat} (past : a.code.length ≤ off)
    (src : path a.code x.pc [.push off,.swap 1,.codecopy] = some next)
    (dst : zeroFill a.code a.page x.pos off = some stop)
    (edge' : edge a.page stop dest = true)
    (go : points (x.after next dest (· - 2))) : Valid a points x := by
  intro n ih cd owner own st mem out input same depth words within run
  obtain ⟨u,p,src⟩ := cons src
  obtain ⟨v,q,src⟩ := cons src
  obtain ⟨_,w,src⟩ := cons src
  cases src
  cases n with
  | zero => contradiction
  | succ n =>
    have r := advance (m' := frame ⟨u,off::st,mem⟩ owner []) (step_next (i := .push off) p rfl) run
    match st with
    | [] =>
      cases n <;> simp [EVM.segment,EVM.step,frame,q,EVM.execute,EVM.ofStock] at r
    | [d] =>
      have r := advance (m' := frame ⟨v,[d,off],mem⟩ owner []) (step_next (i := .swap 1) q rfl) r
      cases h : n-1 <;> simp [h,EVM.segment,EVM.step,frame,w,EVM.execute,EVM.ofStock] at r
    | d::len::rest =>
      have r := advance (m' := frame ⟨v,d::off::len::rest,mem⟩ owner []) (step_next (i := .swap 1) q rfl) r
      have r := advance (m' := frame ⟨next,rest,copyCode a.code off d len mem⟩ owner [])
        (step_next (i := .codecopy) w rfl) r
      refine zeroFill_ok dst (edge_ok edge' (ih _ go _ (by omega) input same
        ?_ (fun _ h => words _ (by simp [h])) (within.fill past d len) r))
      exact Point.after_depth depth

/-- The terminating input determines the output, independently of the
    executing account. Revert keeps its raw bytes. -/
theorem finish {a : Image} {points : Point → Prop} {x : Point}
    {next stop : Nat} {op : Instr} (endOp : op = .ret ∨ op = .revert)
    (src : path a.code x.pc [op] = some next)
    (dst : path a.page x.pos [op] = some stop) : Valid a points x := by
  intro n _ cd owner own st mem out _ _ _ _ _ run
  obtain ⟨_,h,src⟩ := cons src
  obtain ⟨_,k,dst⟩ := cons dst
  cases n with
  | zero => contradiction
  | succ n =>
    match st with
    | [] | [_] =>
      rcases endOp with rfl | rfl <;> simp [EVM.segment,EVM.step,frame,h,EVM.execute,EVM.ofStock] at run
    | off::len::_ =>
      cases out <;> rcases endOp with rfl | rfl <;> by_cases aligned : len % 32 = 0 <;>
        simp [EVM.segment,EVM.step,frame,h,EVM.execute,EVM.ofStock,EVM.ended,aligned] at run
      all_goals
        subst_vars
        exact ⟨1,by simp [EVM.segment,EVM.step,frame,k,EVM.execute,EVM.ofStock,aligned]⟩

/-- Branches use a mapping between instruction offsets. A terminating
    execution in the original account has already ruled out an invalid
    destination, but the relocated destination needs its own check. -/
theorem branch {a : Image} {points : Point → Prop} {x : Point}
    {loc : Nat → Option Nat} {target fall : Nat} {conditional : Bool}
    (src : path a.code x.pc [.push target, if conditional then .jumpi else .jump] = some fall)
    (dst : mappedJump a.page loc x.pc target fall conditional = true)
    (start : loc x.pc = some x.pos)
    (go : ∀ pc, pc = target ∨ (conditional = true ∧ pc = fall) →
      ∀ p, loc pc = some p → points (x.after pc p (fun n => if conditional then n-1 else n))) :
    Valid a points x := by
  intro n ih cd owner own st mem out input same depth words within run
  obtain ⟨u,p,src⟩ := cons src
  obtain ⟨_,j,src⟩ := cons src
  cases src
  cases n with
  | zero => contradiction
  | succ n =>
    have r := advance (m' := frame ⟨u,target::st,mem⟩ owner []) (step_next (i := .push target) p rfl) run
    cases n with
    | zero => contradiction
    | succ n =>
      cases conditional with
      | false =>
        refine mappedJump_ok dst 0 start ?_
        simp only [Nat.succ_sub_one,EVM.segment,EVM.step,frame,j,EVM.execute,EVM.ofStock,
          Bool.false_eq_true,ite_false] at r
        cases valid : EVM.isDest a.code target <;> simp only [valid,Bool.false_eq_true,ite_false,ite_true] at r <;> try contradiction
        intro pos h
        exact ih _ (go target (.inl rfl) pos h) n (by omega) input same (Point.after_depth depth) words within r
      | true =>
        cases st with
        | nil => simp [EVM.segment,EVM.step,frame,j,EVM.execute,EVM.ofStock] at r
        | cons test rest =>
          refine mappedJump_ok dst test start ?_
          have small : ∀ w ∈ rest, w < W := fun w h => words w (List.mem_cons_of_mem _ h)
          simp only [Nat.succ_sub_one,EVM.segment,EVM.step,frame,j,EVM.execute,EVM.ofStock,ite_true] at r
          intro pos h
          cases test with
          | zero =>
            simp only [ite_true] at r
            exact ih _ (go fall (.inr ⟨rfl,rfl⟩) pos h) n (by omega) input same (Point.after_depth depth) small within r
          | succ test =>
            simp only [Nat.succ_ne_zero,ite_false] at r
            cases valid : EVM.isDest a.code target <;> simp only [valid,Bool.false_eq_true,ite_false,ite_true] at r <;> try contradiction
            exact ih _ (go target (.inl rfl) pos h) n (by omega) input same (Point.after_depth depth) small within r

end Tarn.Tx.PackedCall
