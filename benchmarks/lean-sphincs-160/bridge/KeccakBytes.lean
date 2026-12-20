import KeccakEquiv

namespace Bridge.KeccakEquiv
open leanSphincs.Keccak
open EthLib.Base
open EthLib.Cryptography.Hash.Keccak.Internal
set_option maxHeartbeats 1500000

-- The j-th byte occupies exactly bits 8*j through 8*j+7.
private theorem shifted (x : UInt8) (k j t : Nat) (hk : k < 8) (hj : j < 8) (ht : t < 8) :
    (x.toUInt64 <<< (8*k).toUInt64).toBitVec.getLsbD (8*j+t) =
      if k = j then x.toBitVec.getLsbD t else false := by
  rw [UInt64.toBitVec_shiftLeft,BitVec.shiftLeft_eq',BitVec.toNat_umod]
  have eq : (8*k).toUInt64.toBitVec.toNat % (64 : BitVec 64).toNat = 8*k := by
    change (8*k % 2^64) % 64 = _
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [eq,BitVec.getLsbD_shiftLeft,UInt8.toBitVec_toUInt64,BitVec.getLsbD_setWidth]
  rcases Nat.lt_trichotomy k j with h | h | h
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), ite_eq_right (by omega)]
    simp
  · subst k
    simp [show 8*j+t < 64 by omega,show ¬8*j+t < 8*j by omega,show t < 64 by omega]
  · simp [show 8*j+t < 8*k by omega,show k ≠ j by omega]

private theorem lane_bit (xs : List UInt8) (i j t : Nat) (hj : j < 8) (ht : t < 8) :
    (littleEndianLane xs i).toBitVec.getLsbD (8*j+t) =
      (xs.getD (8*i+j) 0).toBitVec.getLsbD t := by
  let pack (n : Nat) := (List.range n).foldl (fun (acc : UInt64) k =>
    acc ||| ((xs.getD (8*i+k) 0).toUInt64 <<< (8*k).toUInt64)) 0
  have aux (n : Nat) (hn : n ≤ 8) : (pack n).toBitVec.getLsbD (8*j+t) =
      if j < n then (xs.getD (8*i+j) 0).toBitVec.getLsbD t else false := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      unfold pack
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
        UInt64.toBitVec_or,BitVec.getLsbD_or,shifted _ _ _ _ (by omega) hj ht, ih (by omega)]
      by_cases eq : n = j
      · subst n; simp
      · simp [eq,show j < n+1 ↔ j < n by omega]
  exact (aux 8 (by decide)).trans (ite_eq_left hj)

theorem lane_modify (xs : List UInt8) (p i : Nat) (b : UInt8) (hp : p < xs.length) :
    littleEndianLane (xs.modify p (· ^^^ b)) i =
      if p / 8 = i then littleEndianLane xs i ^^^ (b.toUInt64 <<< (8*(p%8)).toUInt64)
      else littleEndianLane xs i := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  obtain ⟨j,t,hj,ht,rfl⟩ : ∃ j t : Nat, j < 8 ∧ t < 8 ∧ n = 8*j+t :=
    ⟨n/8,n%8,by omega,by omega,by omega⟩
  rw [lane_bit _ _ _ _ hj ht]
  by_cases eq : p = 8*i+j
  · rw [ite_eq_left (by omega),UInt64.toBitVec_xor,BitVec.getLsbD_xor,lane_bit _ _ _ _ hj ht,
        shifted _ _ _ _ (by omega) hj ht,ite_eq_left (by omega),← eq]
    simp [List.getD_eq_getElem?_getD,hp,UInt8.toBitVec_xor]
  · have same : (xs.modify p (· ^^^ b)).getD (8*i+j) 0 = xs.getD (8*i+j) 0 := by
      simp [List.getD_eq_getElem?_getD,eq]
    rw [same]
    split
    · rw [UInt64.toBitVec_xor,BitVec.getLsbD_xor,lane_bit _ _ _ _ hj ht,
        shifted _ _ _ _ (by omega) hj ht,ite_eq_right (by omega),Bool.xor_false]
    · exact (lane_bit _ _ _ _ hj ht).symm

-- A whole block, or the final suffix extended with zeros.
def block (b : ByteArray) (start : Nat) :=
  ((b.data.toList.drop start).take 136 ++ List.replicate (136 - (b.size-start)) (0 : UInt8))

theorem block_length (b : ByteArray) (start : Nat) : (block b start).length = 136 := by
  simp [block]; omega

private theorem block_byte (b : ByteArray) (start n : Nat) (h : n < 136) :
    (block b start).getD n 0 = byteAtOrZero b (start+n) := by
  unfold block byteAtOrZero
  rw [List.getD_eq_getElem?_getD]
  split
  · rename_i lt
    rw [List.getElem?_append_left (by simp only [List.length_take,List.length_drop,Array.length_toList,ByteArray.size_data] ; omega),
      List.getElem?_take,ite_eq_left h,List.getElem?_drop]
    simp [ByteArray.getElem_eq_getElem_data] at *
    simp [lt]
  · rename_i ge
    rw [List.getElem?_append_right (by simp only [List.length_take,List.length_drop,Array.length_toList,ByteArray.size_data] ; omega),List.getElem?_replicate]
    split <;> rfl

theorem read_lane (b : ByteArray) (start i : Nat) (hi : i < 17) :
    littleEndianLane (block b start) i = laneAt b (start + 8*i) := by
  unfold littleEndianLane
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by rfl]
  simp (disch := omega) only [List.foldl_cons,List.foldl_nil,block_byte,
    Nat.add_zero,← Nat.add_assoc,UInt64.zero_or,laneAt]
  rw [show (8*0 : Nat).toUInt64 = 0 by rfl,UInt64.shiftLeft_zero]
  rfl

end Bridge.KeccakEquiv
