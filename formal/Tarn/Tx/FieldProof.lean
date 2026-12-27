/- What a write to a `Field` leaves: the field reads the value that was put
   in it, and every other slot, the transient words and the logs stay. The
   hypotheses about a declared field (its codec, its size) are `rfl`. For
   proofs about a source, and no statement reads this file. -/
import Tarn.Tx.Field
import Tarn.Tx.PackedProof

namespace Tarn.Tx
open Surface

/-- A check reverts with its data, or changes nothing. -/
theorem check_apply (b : Bool) (e : List Nat) (cd : TxCall) (s : Own) :
    (Core.req b e : Tx Unit) cd s = if b then .pure () s else .reverts e := by
  cases b <;> unfold Core.req <;> rfl

namespace Cell

/-- The state after a write of `v` in a frame that may write. -/
def written (c : Cell) (s : Own) (v : Nat) : Own :=
  s.sstore c.slot (if c.shared then withField c.shift c.keep (s.slot c.slot % W) v else v)

theorem write_apply (c : Cell) (v : Nat) (cd : TxCall) (s : Own) :
    c.write v cd s = if cd.static then .halts else .pure () (c.written s v) := by
  obtain ⟨slot,_,_,shared,_,_,_,_⟩ := c
  cases shared <;> rfl

theorem written_slot (c : Cell) (s : Own) (v : Nat) {q : Nat} (h : q ≠ c.slot) :
    (c.written s v).slot q = s.slot q := ite_eq_right h
theorem written_temp (c : Cell) (s : Own) (v : Nat) : (c.written s v).temp = s.temp := rfl
theorem written_logs (c : Cell) (s : Own) (v : Nat) : (c.written s v).logs = s.logs := rfl

/-- The bits of the cell read what was written, if that fits. -/
theorem written_bits (c : Cell) (s : Own) (v : Nat) (pos : 0 < c.size) (lt : v < 2^(8*c.size)) :
    fieldOf c.shift c.mask ((c.written s v).slot c.slot % W) = v := by
  obtain ⟨slot,offset,size,shared,shift,mask,keep,fits,alone,hs,hm,hk⟩ := c
  simp only at pos lt ⊢
  have word : 2^(8*size) ≤ 2^256 := Nat.pow_le_pow_right (by decide) (by omega)
  have small : keep < 2^256 := by subst hk; unfold W; omega
  unfold written
  simp only [Own.sstore,Own.slot,put,ite_true]
  cases shared with
  | true =>
    simp only [ite_true]
    rw [show withField shift keep (s.store.slot slot % W) v % W = _ from Nat.mod_eq_of_lt (withField_lt small)]
    exact field_same (8*size) ⟨by omega,by omega,hm,by subst hk hm; rfl⟩ lt
  | false =>
    obtain rfl : offset = 0 := by simpa using alone
    subst hs hm
    have h : v < W := Nat.lt_of_lt_of_le lt word
    simp only [Bool.false_eq_true,ite_false]
    rw [Nat.mod_eq_of_lt h]
    have e : withField (8*0) keep 0 v = v := by
      show (0 &&& keep) ||| (v * 2^0 % 2^256) = v
      rw [Nat.zero_and,Nat.zero_or,Nat.pow_zero,Nat.mul_one]
      exact Nat.mod_eq_of_lt h
    have same := field_same (s := 8*0) (w := 0) (8*size) ⟨by omega,by omega,rfl,hk⟩ lt
    rwa [e] at same

/-- A write to a cell leaves the bits of one beside it in the same word. The
    hypotheses about two declared fields close by `by decide +kernel`. -/
theorem beside_bits (a c : Cell) (s : Own) (v : Nat) (lt : v < 2^(8*c.size))
    (at_ : a.slot = c.slot ∧ c.shared = true ∧ 0 < c.size ∧ (a.offset + a.size ≤ c.offset ∨ c.offset + c.size ≤ a.offset)) :
    fieldOf a.shift a.mask ((c.written s v).slot a.slot % W) = fieldOf a.shift a.mask (s.slot a.slot % W) := by
  obtain ⟨slot,offset,size,shared,shift,mask,keep,fits,alone,hs,hm,hk⟩ := c
  obtain ⟨_,offset',size',_,shift',mask',_,fits',_,hs',hm',_⟩ := a
  obtain ⟨rfl,rfl,pos,apart⟩ := at_
  simp only at lt pos apart ⊢
  have small : keep < 2^256 := by subst hk; unfold W; omega
  unfold written
  simp only [Own.sstore,Own.slot,put,ite_true]
  rw [show withField shift keep (s.store.slot _ % W) v % W = _ from Nat.mod_eq_of_lt (withField_lt small)]
  exact field_other (8*size) (8*size') ⟨by omega,by omega,hm',by subst hk hm; rfl,by omega,by omega⟩ lt

end Cell

namespace Field
variable {α : Type}

theorem get_apply (f : Field α) (cd : TxCall) (s : Own) : f.get.toTx cd s = .pure (f.value s) s := rfl

/-- A write to another slot leaves the value. -/
theorem value_kept (f : Field α) (c : Cell) (s : Own) (v : Nat) (h : f.cell.slot ≠ c.slot) :
    f.value (c.written s v) = f.value s := by
  unfold value
  simp only [Cell.written_slot c s v h]

theorem set_address (f : Field Address) (h : f.codec = Codec.address) (x : Address) (cd : TxCall) (s : Own) :
    f.set x cd s = if cd.static then .halts else .pure () (f.cell.written s x.val) := by
  unfold set
  rw [h]
  exact Cell.write_apply ..

theorem set_uint256 (f : Field U256) (h : f.codec = Codec.uint256) (x : U256) (cd : TxCall) (s : Own) :
    f.set x cd s = if cd.static then .halts else .pure () (f.cell.written s x.val) := by
  unfold set
  rw [h]
  exact Cell.write_apply ..

theorem set_bool (f : Field Bool) (h : f.codec = Codec.bool) (x : Bool) (cd : TxCall) (s : Own) :
    f.set x cd s = if cd.static then .halts else .pure () (f.cell.written s (boolWord x)) := by
  unfold set
  rw [h]
  exact Cell.write_apply ..

/-- An address reads the bits of its cell. -/
theorem address_bits (c : Cell) (size : c.size = 20) (w : U256) : (c.address w).val = fieldOf c.shift c.mask w.val := by
  obtain ⟨slot,offset,_,shared,shift,mask,keep,fits,alone,hs,hm,hk⟩ := c
  subst size hm
  cases shared with
  | true => rfl
  | false =>
    obtain rfl : offset = 0 := by simpa using alone
    subst hs
    exact congrArg (wand · (2^160-1)) (Nat.div_one w.val).symm

theorem value_address (f : Field Address) (h : f.codec = Codec.address) (size : f.cell.size = 20) (x : Address) (s : Own) :
    f.value (f.cell.written s x.val) = x := by
  have e : (f.value (f.cell.written s x.val)).val = x.val := by
    unfold value
    rw [h]
    exact (address_bits _ size _).trans (Cell.written_bits _ s _ (by omega) (by rw [size]; exact x.bound))
  cases x
  generalize f.value _ = y at e
  cases y
  cases e
  rfl

/-- An address reads the same after a write to a cell beside it, or a flag. -/
theorem address_beside (f : Field Address) (h : f.codec = Codec.address) (size : f.cell.size = 20) (c : Cell) (s : Own)
    (v : Nat) (lt : v < 2^(8*c.size)) (at_ : f.cell.slot = c.slot ∧ c.shared = true ∧ 0 < c.size ∧
      (f.cell.offset + f.cell.size ≤ c.offset ∨ c.offset + c.size ≤ f.cell.offset)) :
    f.value (c.written s v) = f.value s := by
  have e : (f.value (c.written s v)).val = (f.value s).val := by
    unfold value
    rw [h]
    exact (address_bits _ size _).trans ((Cell.beside_bits _ c s v lt at_).trans
      (address_bits _ size ⟨s.slot f.cell.slot % W,Nat.mod_lt _ (by decide)⟩).symm)
  generalize f.value (c.written s v) = x at e ⊢
  generalize f.value s = y at e ⊢
  cases x; cases y; cases e; rfl

theorem bool_beside (f : Field Bool) (h : f.codec = Codec.bool) (own : f.cell.shared = true) (c : Cell) (s : Own)
    (v : Nat) (lt : v < 2^(8*c.size)) (at_ : f.cell.slot = c.slot ∧ c.shared = true ∧ 0 < c.size ∧
      (f.cell.offset + f.cell.size ≤ c.offset ∨ c.offset + c.size ≤ f.cell.offset)) :
    f.value (c.written s v) = f.value s := by
  have bits (w : U256) : f.cell.flag w = decide (fieldOf f.cell.shift f.cell.mask w.val = 1) := by
    obtain ⟨⟨_,_,_,_,_,_,_,_⟩,_⟩ := f
    cases own; rfl
  unfold value
  rw [h]
  refine (bits _).trans (Eq.trans ?_ (bits _).symm)
  exact congrArg (fun x => decide (x = 1)) (Cell.beside_bits _ c s v lt at_)

end Field

namespace StorageVector
variable (v : StorageVector)

/-- Every slot of an element is a slot of the vector, counted without a wrap. -/
theorem within {i k : Nat} (h : i < v.len) (hk : k < v.stride) :
    v.base + i*v.stride + k < v.base + v.len*v.stride := by
  have : (i+1)*v.stride ≤ v.len*v.stride := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at this
  omega

/-- The words of `slot` are the numbers they look like. -/
theorem start_eq {i : Nat} (h : i < v.len) : wadd v.base (wmul i v.stride) = v.base + i*v.stride := by
  have lt := v.within h v.fits.1
  have le := v.fits.2
  unfold W at le
  unfold wadd wmul
  rw [Nat.mod_eq_of_lt (a := i*v.stride) (by omega),Nat.mod_eq_of_lt (by omega)]

/-- And so is the slot of a member, `k` slots behind the start of a struct. -/
theorem member_eq {i k : Nat} (h : i < v.len) (hk : k < v.stride) :
    wadd (v.base + i*v.stride) k = v.base + i*v.stride + k := by
  have lt := v.within h hk
  have le := v.fits.2
  unfold W at le
  exact Nat.mod_eq_of_lt (by omega)

/-- Two elements share no slot. -/
theorem apart {i j k l : Nat} (ne : i ≠ j) (hk : k < v.stride) (hl : l < v.stride) :
    v.base + i*v.stride + k ≠ v.base + j*v.stride + l := by
  rcases Nat.lt_or_gt_of_ne ne with h | h
  all_goals
    have := Nat.mul_le_mul_right v.stride (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    omega

/-- The data of a revert for an index past the end is Panic(0x32). -/
theorem outside_eq : callData 0x4e487b71 [0x32] = panicPayload 0x32 := by decide +kernel

end StorageVector
end Tarn.Tx
