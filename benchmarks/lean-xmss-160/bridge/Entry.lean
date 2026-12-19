/- Interpret the upstream oracle program with concrete forward Keccak.
   All slicing is relative to the canonical three-tail ABI. -/
import Paths
import Proof.Correctness.Fixed

open leanXMSS leanXMSS.Spec Tarn Tarn.Surface
namespace Bridge
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

theorem digit_eq (bs : Bytes) (h : bs.length = 32) (i : Nat) (hi : i < 80) :
    (bs.getD (i/4) 0).toNat / 4^(3-i%4) % 4 = digit (toNat bs) i := by
  have byte : toNat ((bs.drop (i/4)).take 1) = (bs.getD (i/4) 0).toNat := by
    have hi' : i/4 < bs.length := by omega
    rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem hi',
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    simp [toNat]
  rw [← byte, number_take, number_drop, List.length_drop, h,
    show 32-i/4-1 = 31-i/4 by omega]
  have split : (256:Nat)^(32-i/4) = 256^(31-i/4)*256 := by
    rw [← pow_succ, show 31-i/4+1 = 32-i/4 by omega]
  rw [split, Nat.mod_mul_right_div_self, digit,
    show (256:Nat)^(31-i/4) = 2^(8*(31-i/4)) by rw [pow_mul]; rfl,
    show 256-2*(i+1) = 8*(31-i/4)+2*(3-i%4) by omega,
    pow_add, ← Nat.div_div_eq_div_mul, pow_mul]
  generalize toNat bs / 2^(8*(31-i/4)) = x
  have small : 3-i%4 ≤ 3 := by omega
  generalize 3-i%4 = k at *
  interval_cases k <;> norm_num <;> omega

theorem word_lt (cd : Call) (i : Nat) : cd.word i < 2^256 := by
  rw [read_word]
  have h := bound (slice (dataOf cd) i 32)
  rw [slice_length] at h
  exact h

def index (cd : Call) := wshr 224 (cd.word 324)
def publicKey (cd : Call) := slice (dataOf cd) 132 40
def payload (cd : Call) := slice (dataOf cd) 228 40
def signature (cd : Call) := slice (dataOf cd) 324 2264

theorem index_eq (cd : Call) : toNat (slice (dataOf cd) 324 4) = index cd := by
  rw [← read_high _ _ (by decide), high_number, Nat.mod_eq_of_lt (word_lt cd _)]
  rfl

theorem index_lt (cd : Call) : index cd < 2^32 := by
  rw [← index_eq]
  have h := bound (slice (dataOf cd) 324 4)
  rw [slice_length] at h
  exact h

theorem run_digits (cd : Call) (hc : Matches cd) :
    run concrete (Spec.digits (high 20 (cd 132)) (high 20 (cd 152)) (index cd)
      (payload cd) (slice (dataOf cd) 328 20)) = (List.range 80).map (digit (messageDigest cd)) := by
  have frame_eq : input frame = FRAME := by decide +kernel
  have endBytes : be 4 (index cd) = slice (dataOf cd) 324 4 := by
    rw [← index_eq]
    simpa only [slice_length] using roundtrip (slice (dataOf cd) 324 4)
  have msg : payload cd = be 32 (cd 228) ++ high 8 (cd 260) := by
    have all := read_high cd 228 (by decide : 32 ≤ 32)
    rw [high, List.take_of_length_le (by simp [Bridge.be_length])] at all
    rw [all, read_high _ _ (by decide)]
    exact slice_add _ 228 32 8
  rw [Spec.digits, run_bind, run_hash concrete concrete_forward, run_pure, messageDigest,
    hash_input cd hc, msg, endBytes]
  simp only [input_pair, input_nat, input_node, frame_eq, high4, input_high,
    read_high _ 328 (by decide : 20 ≤ 32), read_high _ 324 (by decide : 4 ≤ 32),
    List.append_assoc, Spec.V]
  apply List.map_congr_left
  exact fun i hi => digit_eq _ (hash_length _) i (List.mem_range.mp hi)

theorem chunks_ok : ChunkLaw := by
  intro n hn l hl
  exact Spec.Gen.chunks_flatten hn l hl

theorem run_leaf (cd : Call) (hc : Matches cd) :
    run concrete (wotsPkFromSig (high 20 (cd 132)) (high 20 (cd 152)) (index cd)
      (payload cd) (slice (dataOf cd) 328 20) (slice (dataOf cd) 348 1600)) =
    if digitSum (messageDigest cd) = 160 then
      some (high 20 (leaf cd (cd 132) (wshl 144 (index cd)) (wnot (messageDigest cd)) 348)) else none := by
  have he := index_lt cd
  have hd : messageDigest cd < 2^256 := Nat.mod_lt _ (by decide)
  rw [wotsPkFromSig, run_bind, run_digits cd hc, digitSum_eq]
  by_cases ht : total (messageDigest cd) = 160 <;>
    simp only [T, total, ne_eq] at ht ⊢ <;> simp only [ht, not_true_eq_false, not_false_eq_true, ite_false, ite_true]
  · rw [run_bind, run_mapM, run_map, run_th, N, chunks_slice chunks_ok _ 348 20 80 (by decide),
      zip_indices, List.map_map, leaf_eq cd hc _ _ he _ hd]
    simp only [Function.comp_def, Spec.W, Nat.reduceSub]
    congr 5
  · exact run_pure _ _

theorem root_eq (x r : Nat) (hx : x < 2^256) (hr : r < 2^256) :
    (wshr 96 x == wshr 96 r) = (high 20 x == high 20 r) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, show high 20 x = high 20 r ↔
    toNat (high 20 x) = toNat (high 20 r) from
    ⟨congrArg _, Bridge.be_inj (by rw [high_len _ (by decide), high_len _ (by decide)])⟩,
    high_number, high_number, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hr]
  rfl

theorem climb_lt (cd : Call) (seed e v : Nat) : _root_.climb cd seed e 1948 v < 2^256 := by
  rw [_root_.climb, fold_eq, show List.range' 0 (32-0) = List.range 31 ++ [31] by decide,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact Nat.mod_lt _ (by decide)

theorem accepts_equiv_upstream (cd : Call) (hc : Matches cd) :
    accepts cd = (run concrete (Spec.verify (publicKey cd) (payload cd) (signature cd))).toNat := by
  have key : publicKey cd = high 20 (cd 132) ++ high 20 (cd 152) := by
    rw [read_high _ _ (by decide), read_high _ _ (by decide)]
    exact slice_add _ 132 20 20
  have he := index_lt cd
  have hm : (payload cd).length = 40 := slice_length _ _ _
  rw [Spec.verify, key, signature]
  simp only [List.length_append, high_len _ (by decide : 20 ≤ 32), hm, slice_length,
    show SIG = 2264 by decide, N, MSG_LEN, Spec.V, Nat.reduceAdd, Nat.reduceMul, ne_eq,
    not_true_eq_false, or_self, ite_false, run_bind,
    List.take_left' (high_len _ (by decide : 20 ≤ 32)),
    List.drop_left' (high_len _ (by decide : 20 ≤ 32))]
  rw [take_slice _ _ (by decide), index_eq, drop_slice _ _ (by decide),
    take_slice _ _ (by decide), drop_slice _ _ (by decide), take_slice _ _ (by decide),
    run_leaf cd hc, accepts]
  split
  · simp only [run_bind, run_pure, opShr, opShl]
    rw [drop_slice _ _ (by decide), chunks_slice chunks_ok _ 1948 20 32 (by decide),
      ← climb_eq cd hc _ _ he, root_eq _ _ (climb_lt ..) (word_lt cd _)]
    rfl
  · rw [run_pure]; rfl

end Bridge
