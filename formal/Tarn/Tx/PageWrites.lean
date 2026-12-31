/- Recover memory bounds at the instruction that writes the buffer. The
   assertions are part of the checked flat program only. -/
import Tarn.Tx.Page

namespace Tarn.Tx.PackedCall
open EVM (From frame)

def storeAt (code page : List Nat) (pc p next dest base upper : Nat) : Bool :=
  decide (upper+32 ≤ base) &&
    (path code pc (Test.ceiling.ops 1 upper)).any fun a =>
      decide (path code a [.mstore] = some next) &&
        (path page p [.mstore]).any fun b => edge page b dest

theorem storeAt_ok {original cd : TxCall} {code page own ret out owner buffer result}
    {pc p next dest base upper st mem fuel}
    (invalid : EVM.isDest code 0 = false)
    (ok : storeAt code page pc p next dest base upper = true)
    (run : EVM.segment original code fuel (frame ⟨pc,st,mem⟩ owner buffer) = some (.done result))
    (within : Within base mem)
    (k : ∀ mem', Within base mem' →
      EVM.segment original code (fuel-6)
        (frame ⟨next,st.drop 2,mem'⟩ owner buffer) = some (.done result) →
      From cd page (frame ⟨dest,st.drop 2,mem'⟩ own ret) out) :
    From cd page (frame ⟨p,st,mem⟩ own ret) out := by
  simp only [storeAt,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨room,a,range,src,b,dst,go⟩ := ok
  obtain ⟨⟨offset,loc,limit⟩,r⟩ := Test.extract invalid range run
  change offset ≤ upper at limit
  obtain ⟨_,write,src⟩ := cons src
  obtain ⟨_,put,dst⟩ := cons dst
  cases src
  cases dst
  match st with
  | [] => contradiction
  | [x] =>
    cases h : fuel-5 with
    | zero => rw [h] at r; contradiction
    | succ n =>
      simp only [h,EVM.segment,EVM.step,frame,write,EVM.ofStock,EVM.execute] at r
      contradiction
  | x::y::rest =>
    cases loc
    have r := advance (m' := frame ⟨next,rest,storeWord mem offset y⟩ owner buffer)
      (step_next (i := .mstore) write rfl) r
    rw [show fuel-5-1 = fuel-6 by omega] at r
    exact onward (step_next (i := .mstore) put rfl)
      (edge_ok go (k _ (within.store (by omega) y) r))

def copyAt (code page : List Nat) (pc p next dest header base upper amount : Nat) : Bool :=
  decide (upper+amount ≤ base) &&
    (path code pc (Test.ceiling.ops 1 upper)).any fun a =>
      (path code a (Test.ceiling.ops 3 amount)).any fun b =>
        decide (path code b [.cdcopy] = some next) &&
          (path page p (inputCopy header)).any fun q => edge page q dest

theorem copyAt_ok {original cd : TxCall} {code page own ret out owner buffer result}
    {pc p next dest header base upper amount st mem fuel}
    (invalid : EVM.isDest code 0 = false)
    (ok : copyAt code page pc p next dest header base upper amount = true)
    (run : EVM.segment original code fuel (frame ⟨pc,st,mem⟩ owner buffer) = some (.done result))
    (v : Input original cd header) (words : ∀ x ∈ st, x < W) (within : Within base mem)
    (k : ∀ mem', Within base mem' →
      EVM.segment original code (fuel-11)
        (frame ⟨next,st.drop 3,mem'⟩ owner buffer) = some (.done result) →
      From cd page (frame ⟨dest,st.drop 3,mem'⟩ own ret) out) :
    From cd page (frame ⟨p,st,mem⟩ own ret) out := by
  simp only [copyAt,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨room,a,range,b,size,src,q,dst,go⟩ := ok
  obtain ⟨⟨pos,loc,limit⟩,r⟩ := Test.extract invalid range run
  obtain ⟨⟨len,slot,cap⟩,r⟩ := Test.extract invalid size r
  change pos ≤ upper at limit
  change len ≤ amount at cap
  match st with
  | [] | [_] | [_,_] => contradiction
  | x::offset::y::rest =>
    cases loc
    cases slot
    obtain ⟨_,copy,src⟩ := cons src
    cases src
    have r := advance (m' := frame ⟨next,rest,copyData original.data offset pos len mem⟩ owner buffer)
      (step_next (i := .cdcopy) copy rfl) r
    rw [show fuel-5-5-1 = fuel-11 by omega] at r
    exact copyOps_ok v (words offset (by simp)) dst
      (edge_ok go (k _ (within.input (by omega) _ _) r))

end Tarn.Tx.PackedCall
