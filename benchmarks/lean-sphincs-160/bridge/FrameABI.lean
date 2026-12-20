import Functional
import Bridge.ABI

namespace Bridge.Fusaka
open leanSphincs.Spec Tarn
open Osaka (inputOf)
open SolidityABI (pack pad encodeCall encodeTuple decodeCall)

set_option maxHeartbeats 2000000

private theorem whole (msg : Osaka.Msg) :
    slice (dataOf (inputOf msg)) 0 msg.data.size = msg.data.data.toList := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [slice,List.getElem_map,List.getElem_range,Nat.zero_add,dataOf,inputOf,
    Osaka.mem,Osaka.bytes,List.getD_eq_getElem?_getD,List.getElem?_map]
  rw [List.getElem?_eq_getElem hj]
  simp [Nat.toUInt8]

theorem window (msg : Osaka.Msg) (pos len : Nat) (h : pos + len ≤ msg.data.size) :
    slice (dataOf (inputOf msg)) pos len = (msg.data.data.toList.drop pos).take len := by
  rw [← whole,drop_slice _ _ (by omega : pos ≤ msg.data.size),Nat.zero_add,
    take_slice _ _ (by omega)]

private theorem fields (a b c d sig : ByteArray)
    (ha : a.size = 32) (hb : b.size = 32) (hc : c.size = 32) (hd : d.size = 32)
    (hs : sig.size = 6772) :
    SolidityABI.encode? [.bytes32,.bytes32,.bytes32,.bytes32,.bytes]
      [.bytes a,.bytes b,.bytes c,.bytes d,.bytes sig] =
      some (a.data.toList ++ b.data.toList ++ c.data.toList ++ d.data.toList ++
        be 32 160 ++ be 32 6772 ++ sig.data.toList ++ pad 6772) := by
  change SolidityABI.putFields [SolidityABI.blob (some 32),SolidityABI.blob (some 32),
    SolidityABI.blob (some 32),SolidityABI.blob (some 32),SolidityABI.blob none] _ = _
  simp [SolidityABI.putFields,SolidityABI.headSize,SolidityABI.write,SolidityABI.blob,
    ha,hb,hc,hd,hs,_root_.guard,SolidityABI.pad,List.append_assoc]
  rfl

private theorem peel {data : Data} {pos n k : Nat} {x xs : Bytes}
    (h : slice data pos (n+k) = x ++ xs) (hx : x.length = n) :
    slice data pos n = x ∧ slice data (pos+n) k = xs := by
  rw [slice_add] at h
  exact List.append_inj h (by rw [slice_length,hx])

private theorem padded (xs : Bytes) (n : Nat) :
    toNat (xs ++ List.replicate n 0) = toNat xs * 256^n := by
  rw [number_append,List.length_replicate]
  have zero : toNat (List.replicate n 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; exact ih
  rw [zero,Nat.add_zero]

theorem canonical (msg : Osaka.Msg) (value : msg.value.toNat = 0)
    (seed root m₀ m₁ : Bytes) (sig : ByteArray)
    (hs : seed.length = 20) (hr : root.length = 20) (hm : m₀.length = 32)
    (ht : m₁.length = 8) (hl : sig.size = 6772)
    (enc : msg.data = encodeCall 0xf2fd7e98 [.bytes32,.bytes32,.bytes32,.bytes32,.bytes]
      [.bytes (pack (seed ++ pad 20)),.bytes (pack (root ++ pad 20)),
       .bytes (pack m₀),.bytes (pack (m₁ ++ pad 8)),.bytes sig]) :
    Canonical (inputOf msg) ∧ publicKey (inputOf msg) = seed ++ root ∧
      payload (inputOf msg) = m₀ ++ m₁ ∧ signature (inputOf msg) = sig.data.toList := by
  have f := fields (pack (seed ++ pad 20)) (pack (root ++ pad 20)) (pack m₀)
    (pack (m₁ ++ pad 8)) sig (by simp [pack,ByteArray.size,pad,hs])
    (by simp [pack,ByteArray.size,pad,hr]) (by simp [pack,ByteArray.size,hm])
    (by simp [pack,ByteArray.size,pad,ht]) hl
  rw [encodeCall,encodeTuple,f,Option.getD_some] at enc
  have h := whole msg
  conv at h => rhs; rw [enc]
  simp only [SolidityABI.unpack,List.append_assoc] at h
  have size := congrArg List.length h
  simp only [slice_length,List.length_append,SolidityABI.be,be_length,List.length_map,
    List.length_reverse,List.length_range,pad,List.length_replicate,hs,hr,hm,ht,
    Array.length_toList,show sig.data.size = 6772 from hl] at size
  have sz : msg.data.size = 6980 := by omega
  rw [sz] at h
  obtain ⟨sel,h⟩ := peel (n := 4) (k := 6976) h rfl
  rw [← List.append_assoc seed,← List.append_assoc root,← List.append_assoc m₁] at h
  obtain ⟨a,h⟩ := peel (n := 32) (k := 6944) h (by simp [hs,pad])
  obtain ⟨b,h⟩ := peel (n := 32) (k := 6912) h (by simp [hr,pad])
  obtain ⟨c,h⟩ := peel (n := 32) (k := 6880) h hm
  obtain ⟨d,h⟩ := peel (n := 32) (k := 6848) h (by simp [ht,pad])
  obtain ⟨off,h⟩ := peel (n := 32) (k := 6816) h (be_length ..)
  obtain ⟨len,h⟩ := peel (n := 32) (k := 6784) h (be_length ..)
  obtain ⟨body,_⟩ := peel (n := 6772) (k := 12) h (by simpa using hl)
  have o : (inputOf msg).word 132 = 160 := by rw [read_word,off,number_be]; rfl
  refine ⟨⟨value,sz,?_,o,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · have t := number_take (slice (dataOf (inputOf msg)) 0 32) 4
    rw [take_slice _ _ (by decide),slice_length,sel] at t
    rw [read_word]
    exact t.symm.trans (by decide)
  · rw [read_word,len,number_be]; rfl
  · rw [read_word,a,pad,padded]
    simp only [Nat.reduceMod,Nat.reduceSub]
    simp only [wshl,ite_eq_left (by decide : 160 < 256)]
    omega
  · have lt := bound root
    rw [hr] at lt
    rw [read_word,b,pad,padded]
    simp only [Nat.reduceMod,Nat.reduceSub]
    simp only [wshl,wshr,ite_eq_left (by decide : 96 < 256)]
    omega
  · rw [read_word,d,pad,padded]
    simp only [Nat.reduceMod,Nat.reduceSub]
    simp only [wshl,ite_eq_left (by decide : 64 < 256)]
    omega
  · rw [publicKey,read_high _ _ (by decide),read_high _ _ (by decide),
      ← take_slice _ 4 (by decide : 20 ≤ 32),← take_slice _ 36 (by decide : 20 ≤ 32),a,b]
    simp [hs,hr]
  · rw [payload,message,read_high _ _ (by decide),← take_slice _ 100 (by decide : 8 ≤ 32),
      d,read_word,c,← hm,roundtrip]
    simp [ht]
  · rw [signature,sigStart,o]; exact body

end Bridge.Fusaka
