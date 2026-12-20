/- Big-endian reads and aligned pointers into canonical calldata. -/
import Tarn.Surface.Dispatch
import Tarn.Proof.Sound
import Tarn.Proof.SolidityWords

namespace Tarn.ABI
open SolidityABI Prelude Kernel

def callOf (chain : Chain) (b : ByteArray) : Call :=
  ⟨fun i => (b.data.toList.map UInt8.toNat).getD i 0, b.size, 0, chain⟩

def At (cd : Call) (i : Nat) (bs : Bytes) : Prop :=
  bytesAt cd.data i bs.length = bs.map UInt8.toNat

theorem At.split {cd i a b} (h : At cd i (a ++ b)) :
    At cd i a ∧ At cd (i + a.length) b := by
  unfold At at *
  rw [List.length_append, bytesAt_add, List.map_append] at h
  exact List.append_inj h (by simp [bytesAt_length])

theorem atCall (chain b) : At (callOf chain b) 0 b.data.toList := by
  let l := b.data.toList.map UInt8.toNat
  have h : bytesAt (callOf chain b).data 0 l.length = l.map (· % 256) :=
    bytesAt_list _ _ _ fun i _ => by simp [callOf,l]
  simpa [At,l,List.map_map,Function.comp_def] using h

theorem number_eq (xs : Bytes) :
    beNat (xs.map UInt8.toNat) 0 = number xs := by
  unfold number
  generalize 0 = n
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp [beNat,ih,Nat.mul_comm]

theorem At.word {cd i x} (h : At cd i (be 32 x)) (lt : x < W) :
    cd.word i = x := by
  unfold At at h
  rw [len] at h
  rw [Call.word,loadWord,h,number_eq,number_be _ _ lt]

theorem At.selector {cd} {x : BitVec 32} (h : At cd 0 (be 4 x.toNat)) :
    Prelude.selector cd = x.toNat := by
  have shift (xs ys : List Nat) (bound : ∀ b ∈ ys, b < 256) :
      beNat (xs ++ ys) 0 / 256^ys.length = beNat xs 0 := by
    have app (xs : List Nat) (a : Nat) : beNat (xs ++ ys) a = beNat ys (beNat xs a) := by
      induction xs generalizing a <;> simp [beNat, *]
    rw [app]
    generalize beNat xs 0 = a
    clear app
    induction ys generalizing a with
    | nil => simp [beNat]
    | cons b ys ih =>
      have lt := bound b (by simp)
      rw [List.length_cons, Nat.pow_succ, ← Nat.div_div_eq_div_mul, beNat,
        ih (fun x hx => bound x (by simp [hx]))]
      omega
  unfold At at h
  rw [len] at h
  change beNat (bytesAt cd.data 0 (4+28)) 0 / 256^28 = _
  rw [bytesAt_add, h]
  have e := shift ((be 4 x.toNat).map UInt8.toNat) (bytesAt cd.data (0+4) 28)
    (fun b hb => bytesAt_lt _ _ _ b hb)
  rw [bytesAt_length] at e
  rw [e,number_eq,number_be _ _ x.isLt]

theorem offset_eq {cd : Call} {i w : Nat} (hi : i < w)
    (size : 4 + 32*w ≤ dataSize cd) :
    wadd 4 (wmul i 32) = 4 + 32*i ∧ wadd 4 (wmul 32 i) = 4 + 32*i := by
  have lt : dataSize cd < 2^256 := Nat.mod_lt _ (by decide)
  unfold wadd wmul
  rw [Nat.mul_comm i, Nat.mod_eq_of_lt (show 32*i < 2^256 by omega),
    Nat.mod_eq_of_lt (show 4 + 32*i < 2^256 by omega)]
  exact ⟨rfl,rfl⟩

private theorem sub {a b : Nat} (lt : a < 2^256) (le : b ≤ a) : wsub a b = a - b := by
  rw [wsub, Nat.add_sub_assoc le,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

theorem pointer_ok {cd : Call} {w i off : Nat}
    (hi : i < w) (head : 32*w ≤ off) (align : off % 32 = 0)
    (size : 4 + off ≤ dataSize cd) (read : cd (4 + 32*i) = off) :
    abiPointer cd 4 i w = .ok (4 + off) := by
  have lt : dataSize cd < 2^256 := Nat.mod_lt _ (by decide)
  have atSlot := (offset_eq hi (by omega : 4 + 32*w ≤ dataSize cd)).1
  unfold abiPointer withAbiPointer
  simp only [atSlot,read,sub lt (by omega : 4 ≤ dataSize cd),
    show wadd 4 off = 4 + off from Nat.mod_eq_of_lt (by omega),
    show wmod off 32 = 0 from align,show wdiv off 32 = off/32 from rfl,
    wlt,ite_eq_left hi,ite_eq_right (by omega : ¬ dataSize cd < 4),
    ite_eq_right (by omega : ¬ off/32 < w),ite_eq_right (by omega : ¬ dataSize cd - 4 < off)]
  rfl

theorem tail_ok {cd : Call} {w i off n : Nat} (bytes legacy : Bool)
    (hi : i < w) (head : 32*w ≤ off) (align : off % 32 = 0)
    (size : 36 + off ≤ dataSize cd) (read : cd (4 + 32*i) = off)
    (length : cd (4 + off) = n)
    (room : n ≤ (dataSize cd - (36 + off)) / 32 * (if bytes then 32 else 1)) :
    readTail cd w i bytes legacy = .ok (36 + off,n) := by
  have lt : dataSize cd < 2^256 := Nat.mod_lt _ (by decide)
  obtain ⟨a,b⟩ := offset_eq hi (by omega : 4 + 32*w ≤ dataSize cd)
  have ptr : wadd 4 off = 4 + off := Nat.mod_eq_of_lt (by omega)
  have add : wadd (4 + off) 32 = 36 + off := by
    rw [wadd,Nat.mod_eq_of_lt (by omega)]; omega
  have mul : wmul n 1 = n := by
    rw [wmul,Nat.mul_one,Nat.mod_eq_of_lt (by split at room <;> omega)]
  have cap : wmul ((dataSize cd - (36 + off)) / 32) 32 =
      (dataSize cd - (36 + off)) / 32 * 32 := Nat.mod_eq_of_lt (by omega)
  cases legacy <;> cases bytes <;> simp only [readTail,ite_true,ite_false,Bool.false_eq_true] at *
  all_goals
    simp only [abiBytes,abiUintArray,abiTail,abiTailAt,withAbiPointer,a,b,argWord,read,sub lt (by omega : 4 ≤ dataSize cd),
      show wmod off 32 = 0 from align,show wdiv off 32 = off/32 from rfl,
      sub lt (by omega : 36 ≤ dataSize cd), wlt,ite_eq_left hi,
      ite_eq_right (by omega : ¬ dataSize cd < 4),ite_eq_right (by omega : ¬ off/32 < w),
      ite_eq_right (by omega : ¬ dataSize cd - 4 < off),ptr,
      ite_eq_left (by omega : i < off/32),ite_eq_right (by omega : ¬ dataSize cd < 36),
      ite_eq_right (by omega : ¬ dataSize cd - 36 < off),
      show wdiv (dataSize cd - 4) 32 = (dataSize cd - 4)/32 from rfl,
      ite_eq_left (by omega : i < (dataSize cd - 4)/32)]
    simp only [show wiszero 0 = 1 from rfl,show wand 1 1 = 1 from rfl,
      show ∀ a b, choose 1 a b = a from fun _ _ => rfl,
      show wadd off 4 = 4 + off by rw [wadd,Nat.add_comm]; exact ptr,
      show wadd off 36 = 36 + off by rw [wadd,Nat.add_comm,Nat.mod_eq_of_lt (by omega)],
      length,add,sub lt (by omega : 4 + off ≤ dataSize cd),
      sub lt (by omega : 36 + off ≤ dataSize cd),
      ite_eq_right (by omega : ¬ dataSize cd - (4+off) < 32),
      show wdiv (dataSize cd - (36 + off)) 32 = (dataSize cd - (36 + off))/32 from rfl,
      cap,id_eq,ite_eq_right (by omega : ¬ (dataSize cd - (36 + off))/32 * 32 < n),mul]
    first | rfl | simp only [ite_eq_right (by omega : ¬ (dataSize cd - (36 + off))/32 < n),
      show wiszero 0 = 1 from rfl,show wand 1 1 = 1 from rfl,mul]; rfl
end Tarn.ABI
