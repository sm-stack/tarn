import ABI
import Bridge.ABI

namespace Bridge.Fusaka
open leanXMSS
open Osaka (inputOf)

/-- Byte offsets and sizes follow the same ABI guards as the verified entry. -/
def data (msg : Osaka.Msg) : Data := EthLib.Base.byteAtOrZero msg.data
def word (msg : Osaka.Msg) (i : Nat) := Spec.toNat (slice (data msg) i 32)

def ValidABI (msg : Osaka.Msg) : Prop :=
  msg.value.toNat = 0 ∧ msg.data.size % 2^256 = 2596 ∧ word msg 0 / 2^224 = 0xde8f50a1 ∧
  (word msg 4 = 96 ∧ word msg 36 = 192) ∧ word msg 68 = 288 ∧
  (word msg 100 = 40 ∧ word msg 196 = 40) ∧ word msg 292 = 2264 ∧
  (word msg 172 / 2^64 = 0 ∧ word msg 268 / 2^64 = 0) ∧ word msg 2588 / 2^192 = 0

def publicKey (msg : Osaka.Msg) := slice (data msg) 132 40
def payload (msg : Osaka.Msg) := slice (data msg) 228 40
def signature (msg : Osaka.Msg) := slice (data msg) 324 2264

theorem data_eq (msg : Osaka.Msg) : dataOf (inputOf msg) = data msg := by
  funext i
  simp only [dataOf,inputOf,Osaka.mem,Osaka.bytes,List.getD_eq_getElem?_getD,
    List.getElem?_map,data,EthLib.Base.byteAtOrZero]
  split
  · rename_i h
    rw [List.getElem?_eq_getElem (by simpa)]
    simp [ByteArray.getElem_eq_getElem_data,Nat.toUInt8]
  · rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem valid_eq (msg : Osaka.Msg) : Bridge.ValidABI (inputOf msg) ↔ ValidABI msg := by
  simp only [Bridge.ValidABI,read_word,data_eq,ValidABI,word]
  simp only [Tarn.callValue,Tarn.dataSize,inputOf,
    Nat.mod_eq_of_lt msg.value.isLt]
  rfl

open SolidityABI (pack be pad encodeCall decodeCall)

private theorem whole (msg : Osaka.Msg) :
    slice (data msg) 0 msg.data.size = msg.data.data.toList := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have h : i < msg.data.size := by simpa using hi
    simp [slice,data,EthLib.Base.byteAtOrZero,h,ByteArray.getElem_eq_getElem_data]

private theorem word_prefix (msg : Osaka.Msg) (pos n x : Nat) (hn : n ≤ 32)
    (h : word msg pos / 256^(32-n) = x) :
    slice (data msg) pos n = be n x := by
  have ht := number_take (slice (data msg) pos 32) n
  rw [take_slice _ _ hn,slice_length] at ht
  have eq : Spec.toNat (slice (data msg) pos n) = x := ht.trans h
  have rt := roundtrip (slice (data msg) pos n)
  rw [slice_length,eq] at rt
  exact rt.symm

private theorem fields_three (a b c : ByteArray)
    (ha : a.size = 40) (hb : b.size = 40) (hc : c.size = 2264) :
    SolidityABI.encode? [.bytes,.bytes,.bytes] [.bytes a,.bytes b,.bytes c] =
      some (be 32 96 ++ be 32 192 ++ be 32 288 ++
        be 32 40 ++ a.data.toList ++ pad 40 ++
        be 32 40 ++ b.data.toList ++ pad 40 ++
        be 32 2264 ++ c.data.toList ++ pad 2264) := by
  change SolidityABI.putFields [SolidityABI.blob none,SolidityABI.blob none,
    SolidityABI.blob none] _ = _
  simp [SolidityABI.putFields,SolidityABI.headSize,SolidityABI.write,SolidityABI.blob,
    ha,hb,hc,guard,SolidityABI.pad,List.append_assoc]

private theorem word_full (msg : Osaka.Msg) (pos x : Nat) (h : word msg pos = x) :
    slice (data msg) pos 32 = be 32 x :=
  word_prefix msg pos 32 x (by decide) (by simpa using h)

theorem decoded (msg : Osaka.Msg) (sizeBound : msg.data.size < 2^256) (abi : ValidABI msg) :
    decodeCall 0xde8f50a1 [.bytes,.bytes,.bytes] msg.data =
      some [.bytes (pack (publicKey msg)), .bytes (pack (payload msg)), .bytes (pack (signature msg))] := by
  obtain ⟨_,size,sel,⟨o1,o2⟩,o3,⟨l1,l2⟩,l3,⟨p1,p2⟩,p3⟩ := abi
  rw [Nat.mod_eq_of_lt sizeBound] at size
  have enc := fields_three (pack (publicKey msg)) (pack (payload msg)) (pack (signature msg))
    (by simp [publicKey,pack,ByteArray.size]) (by simp [payload,pack,ByteArray.size]) (by simp [signature,pack,ByteArray.size])
  apply SolidityABI.decodeCall_eq_some_iff.mpr
  refine ⟨by rw [SolidityABI.WellFormed,enc]; rfl, ?_⟩
  rw [encodeCall,SolidityABI.encodeTuple,enc,Option.getD_some,SolidityABI.unpack,
    SolidityABI.unpack,SolidityABI.unpack,SolidityABI.unpack]
  conv => lhs; rw [← SolidityABI.repack msg.data,← whole,size]
  apply congrArg pack
  rw [slice_add _ 0 2588 8,slice_add _ 0 324 2264,slice_add _ 0 292 32,
    slice_add _ 0 268 24,slice_add _ 0 228 40,slice_add _ 0 196 32,
    slice_add _ 0 172 24,slice_add _ 0 132 40,slice_add _ 0 100 32,
    slice_add _ 0 68 32,slice_add _ 0 36 32,slice_add _ 0 4 32]
  simp only [Nat.zero_add,word_prefix msg 0 4 0xde8f50a1 (by decide) sel,
    word_full msg _ _ o1,word_full msg _ _ o2,word_full msg _ _ o3,
    word_full msg _ _ l1,word_full msg _ _ l2,word_full msg _ _ l3,
    word_prefix msg 172 24 0 (by decide) p1,word_prefix msg 268 24 0 (by decide) p2,
    word_prefix msg 2588 8 0 (by decide) p3,List.append_assoc]
  rfl

end Bridge.Fusaka
