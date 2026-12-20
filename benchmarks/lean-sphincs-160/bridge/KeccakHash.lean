import KeccakBytes
import Mathlib.Tactic.IntervalCases

namespace Bridge.KeccakEquiv
open EthLib.Cryptography.Hash.Keccak
open EthLib.Cryptography.Hash.Keccak.Internal
open leanSphincs
open leanSphincs.Model (KeccakState)
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

def mix (s : KeccakState) (xs : List UInt8) : KeccakState :=
  Vector.ofFn fun i => if i.val < 17 then Keccak.lane s i ^^^ Keccak.littleEndianLane xs i
    else Keccak.lane s i

private theorem read_block (s : State) (b : ByteArray) (start : Nat) :
    vector (absorbBlock 136 s (laneAt b) start) = mix (vector s) (block b start) := by
  have aux (read : Nat → UInt64) :
      vector (absorbBlock 136 s read start) =
        Vector.ofFn (n := 25) (fun i => Keccak.lane (vector s) i ^^^
          blockLane 136 read start i) := by
    rw [expand25]
    simp only [blockLane,absorbBlock,vector]
    rfl
  rw [aux,mix]
  congr 1
  funext i
  unfold blockLane
  split
  · rename_i h
    rw [ite_eq_left (by omega),read_lane b start i (by omega)]
  · rw [ite_eq_right (by omega),UInt64.xor_zero]

private theorem xor_lane (s : State) (i : Nat) (b : UInt64) (hi : i < 17) :
    vector (s.xorLane i b) =
      (vector s).setIfInBounds i (Keccak.lane (vector s) i ^^^ b) := by
  apply Vector.toList_inj.mp
  rw [Vector.toList_setIfInBounds]
  interval_cases i <;> rfl

private theorem mix_modify (s : KeccakState) (xs : List UInt8) (p : Nat) (b : UInt8)
    (hp : p < 136) (len : xs.length = 136) :
    mix s (xs.modify p (· ^^^ b)) =
      (mix s xs).setIfInBounds (p/8) (Keccak.lane (mix s xs) (p/8) ^^^
        (b.toUInt64 <<< (8*(p%8)).toUInt64)) := by
  have h : p/8 < 17 := by omega
  have lane (v : KeccakState) : Keccak.lane v (p/8) = v[p/8]'(by omega) := by
    unfold Keccak.lane Array.getD
    rw [dite_eq_left (by simp; omega)]
    rfl
  rw [lane]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_setIfInBounds]
  simp only [mix,Vector.getElem_ofFn,lane_modify _ _ _ _ (by omega : p < xs.length)]
  by_cases eq : p/8 = i
  · subst i; simp [h,UInt64.xor_assoc]
  · simp [eq]

private theorem modify_byte {s : State} {v : KeccakState} {xs : List UInt8}
    (eq : vector s = mix v xs) (p : Nat) (b : UInt8) (hp : p < 136)
    (len : xs.length = 136) :
    vector (xorBlockByte 136 s p b) = mix v (xs.modify p (· ^^^ b)) := by
  rw [xorBlockByte,ite_eq_left (by omega),xor_lane _ _ _ (by omega),eq,mix_modify _ _ _ _ hp len]

private def lastState (b : ByteArray) (start : Nat) (s : State) :=
  xorBlockByte 136 (xorBlockByte 136 (absorbBlock 136 s (laneAt b) start)
    (b.size - start) 1) 135 128

private theorem last_block (b : ByteArray) (start : Nat) (s : State)
    (h : b.size - start < 136) :
    vector (lastState b start s) =
      mix (vector s) (Keccak.padBlock Keccak.padFirst (b.data.toList.drop start)) := by
  have len := block_length b start
  have step := modify_byte (read_block s b start) (b.size-start) 1 h len
  have eq := modify_byte step 135 128 (by decide) (by simp [len])
  unfold lastState
  rw [eq]
  have ht : (b.data.toList.drop start).length ≤ 136 := by simpa using Nat.le_of_lt h
  simp only [block,List.take_of_length_le ht,Keccak.padBlock,Keccak.rate,
    Keccak.padFirst,Keccak.padLast,List.length_drop,Array.length_toList,ByteArray.size_data]

private theorem absorb (b : ByteArray) (n start : Nat) (s : State)
    (count : (b.size-start) / 136 = n) :
    Keccak.absorbWith (m := Id) Keccak.keccakF1600 Keccak.padFirst n
      (vector s) (b.data.toList.drop start) =
    vector (keccakF (lastState b (start+136*n)
      (absorbBlocks (m := Id) keccakF 136 (laneAt b) n start s))) := by
  induction n generalizing start s with
  | zero =>
    rw [Keccak.absorbWith,absorbBlocks,Nat.mul_zero,Nat.add_zero,show (pure s : Id State) = s by rfl,permutation,
      last_block b start s (by omega)]
    rfl
  | succ n ih =>
    have whole : (b.data.toList.drop start).take 136 = block b start := by
      simp [block,show 136 - (b.size - start) = 0 by omega]
    rw [Keccak.absorbWith,absorbBlocks]
    change Keccak.absorbWith (m := Id) Keccak.keccakF1600 Keccak.padFirst n
      (Keccak.keccakF1600 (mix (vector s) ((b.data.toList.drop start).take 136)))
      ((b.data.toList.drop start).drop 136) = _
    rw [whole,← read_block,← permutation,List.drop_drop,ih _ _ (by omega),
        show start+136*(n+1) = start+136+136*n by omega]
    rfl

private theorem squeeze (s : State) :
    (squeeze256 s).toList =
    Keccak.digestBytes #v[Keccak.lane (vector s) 0, Keccak.lane (vector s) 1,
      Keccak.lane (vector s) 2, Keccak.lane (vector s) 3] := by rfl

theorem digest (b : ByteArray) :
    (keccak256 b).toList = Keccak.digestBytes (Keccak.keccak256 b.data.toList) := by
  have eq := absorb b (b.size/136) 0 State.zero (by simp)
  rw [List.drop_zero,Nat.zero_add] at eq
  unfold Keccak.keccak256 Keccak.keccak256With
  simp only [Array.length_toList,ByteArray.size_data]
  let output := fun v : KeccakState =>
    Keccak.digestBytes #v[Keccak.lane v 0,Keccak.lane v 1,Keccak.lane v 2,Keccak.lane v 3]
  change _ = output (Keccak.absorbWith (m := Id) Keccak.keccakF1600
    Keccak.padFirst (b.size/136) (vector State.zero) b.data.toList)
  rw [eq]
  unfold lastState
  rw [← Nat.mod_eq_sub_mul_div]
  exact squeeze (keccakF (xorBlockByte 136 (xorBlockByte 136
    (absorbBlock 136 (absorbBlocks (m := Id) keccakF 136 (laneAt b) (b.size/136) 0 State.zero) (laneAt b) (136*(b.size/136))) (b.size%136) 1) 135 128))
end Bridge.KeccakEquiv
