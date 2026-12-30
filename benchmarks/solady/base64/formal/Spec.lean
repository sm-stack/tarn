-- SPDX-License-Identifier: MIT
/- The exact ABI answers of all four methods. The decoder accepts both
   alphabets, also mixed, and the comma of RFC 3501. The original makes
   no promise about malformed text. -/
import Statements
import Given
import Decoding

namespace Base64
open Tarn hiding dispatch decode
open Tarn.Tx SolidityABI

private def chars (s : String) : List Nat := s.toList.map Char.toNat

/-! Vectors of RFC 4648, section 10, and one for each digit that the alphabets
    do not share. -/

example : text (chars "f") false false = chars "Zg==" := by decide
example : text (chars "foobar") false false = chars "Zm9vYmFy" := by decide
example : text [0xfb,0xff] false false = chars "+/8=" ∧ text [0xfb,0xff] true true = chars "-_8" := by decide
example : plain (chars "Zm9vYg==") = chars "foob" ∧ plain (chars "Zm9vYmE") = chars "fooba" := by decide

/-- In the order of the table, as given by `cast sig`. -/
theorem selectors : dispatch.methods.map (·.selector) =
    [0x12496a1b,0x9979e52e,0xfc4c4555,0x49145c91] := rfl

/-- The three forms of the call, with the omitted flags filled in. -/
def Form (m : External.Method) (vs : List AbiValue) (safe bare : Bool) : Prop :=
  (m = dispatch.methods[0] ∧ vs = [] ∧ safe = false ∧ bare = false) ∨
  (m = dispatch.methods[1] ∧ vs = [.flag safe] ∧ bare = false) ∨
  (m = dispatch.methods[2] ∧ vs = [.flag safe,.flag bare])

private theorem invoked (m : External.Method) (vs : List AbiValue) (safe bare : Bool)
    (form : Form m vs safe bare) (b : ByteArray) (short : b.size < 2^64)
    (canonical : ABI.Canonical m (.bytes b :: vs)) (cd : TxCall) (s : Own) :
    External.invoked m (.bytes b :: vs) cd (External.input m (.bytes b :: vs) cd) s =
      output (encoded [.ofBytes (text (Given.bytes b) safe bare)]) s := by
  let off := 36 + 32 * ABI.width m.params
  let call := External.input m (.bytes b :: vs) cd
  have lies : bytesAt call.data off b.size = Given.bytes b := by
    have here := (canonical.layout cd.chain cd.value).2.2.2.1
    have valid := canonical.valid
    unfold call off
    rcases form with ⟨rfl,rfl,_,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl⟩
    · exact Given.bytes_at (off := 32) valid.1.range.2.1 here.1
    · exact Given.bytes_at (off := 64) valid.1.range.2.1 here.1
    · exact Given.bytes_at (off := 96) valid.1.range.2.1 here.1
  have room : off < 2^128 := by
    unfold off
    rcases form with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have run : External.invoked m (.bytes b :: vs) cd call s =
      encodeWith ⟨off,b.size⟩ safe bare call s := by
    unfold off
    rcases form with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Given.taken (68,b.size) (fun data => encodeWith data false false) short _ s
    · cases safe <;> exact Given.taken (100,b.size) (fun data => encodeWith data _ false) short _ s
    · cases safe <;> cases bare <;> exact Given.taken (132,b.size) (fun data => encodeWith data _ _) short _ s
  refine run.trans ?_
  rw [← Given.bytes_length] at short lies ⊢
  exact encode_exact off _ safe bare call s lies short room

/-- RFC 4648, with either alphabet and with or without padding. The bytes
    of `text` are the characters of `four`, up to `text_length`. -/
theorem runtime_encode (m : External.Method) (vs : List AbiValue) (safe bare : Bool)
    (form : Form m vs safe bare) (b : ByteArray) (short : b.size < 2^64)
    (canonical : ABI.Canonical m (.bytes b :: vs)) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input m (.bytes b :: vs) cd) s Verified.code
      (output (encoded [.ofBytes (text (Given.bytes b) safe bare)]) s) := by
  have mem : m ∈ dispatch.methods := by
    rcases form with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact List.getElem_mem _
  have run := Verified.encodedCall mem canonical cd s (.inr free)
  exact Eq.mp (congrArg (EVM.Runs _ s Verified.code) (invoked m vs safe bare form b short canonical cd s)) run

private theorem read_string (cd : TxCall) (s : Own) (off n : Nat)
    (offset : cd.toCall.word 4 = off) (length : cd.toCall.word (4+off) = n)
    (small : off < 2^64) (short : n < 2^64) (room : 36+off+n ≤ dataSize cd.toCall) :
    decode cd s = unpack ⟨36+off,n⟩ cd s := by
  subst off n
  unfold decode Core.callSize
  have arg (i : Nat) : argument i cd s = .pure ⟨_,cd.toCall.word_lt i⟩ s := rfl
  have size : (MonadTarn.readCall dataSize : Tx Nat) cd s = .pure (dataSize cd.toCall) s := rfl
  refine (bind_ok size).trans ((bind_ok (arg 4)).trans ?_)
  dsimp only
  rw [add_eq (a := 36) (by omega), req_ok ⟨by omega,small,by omega⟩, add_eq (by omega)]
  refine (bind_ok (arg (4+cd.toCall.word 4))).trans ?_
  dsimp only
  rw [add_eq (by omega), req_ok ⟨short,room⟩]

/-- `decode(string)` on the actual calldata. This includes the usual
    offset 32, and any other offset accepted by the string reader. -/
theorem runtime_decode (cd : TxCall) (s : Own) (free : cd.value = 0)
    (sel : Prelude.selector cd.toCall = 0x49145c91)
    (off n : Nat) (offset : cd.toCall.word 4 = off) (length : cd.toCall.word (4+off) = n)
    (small : off < 2^64) (short : n < 2^64) (room : 36+off+n ≤ dataSize cd.toCall) :
    EVM.Runs cd s Verified.code (output (encoded [.ofBytes (plain (bytesAt cd.data (36+off) n))]) s) := by
  have hit := ABI.paid_hit (m := dispatch.methods[3]) (cd := cd.toCall) (.error []) dispatch.distinct
    (List.getElem_mem _) sel (.inr (by change cd.value % W = 0; rw [free]; rfl))
    (by change 4 + 32*0 ≤ _; omega) (by change ∀ b ∈ ([] : List Nat), b = 0; simp)
  have eq : dispatch cd s = decode cd s := by
    unfold dispatch External.dispatch
    rw [hit]
    rfl
  refine Eq.mp (congrArg (EVM.Runs cd s Verified.code) ?_) (Verified.bytecode cd s)
  rw [eq, read_string cd s off n offset length small short room]
  let bs := bytesAt cd.data (36+off) n
  have len : bs.length = n := Kernel.bytesAt_length ..
  have done := unpack_exact (36+off) bs cd s (by rw [len]) (by omega) (by omega) (by omega)
    (fun z => by rw [show 36+off-32 = 4+off by omega, length, ← len, z])
  rw [len] at done
  exact done

/-- Call either alphabet with or without padding, then pass the returned
    string to the decoder. Both calls preserve the state. -/
theorem runtime_round_trip (m : External.Method) (vs : List AbiValue) (safe bare : Bool)
    (form : Form m vs safe bare) (b : ByteArray) (short : b.size < 2^64)
    (canonical : ABI.Canonical m (.bytes b :: vs)) (cd : TxCall) (s : Own) (free : cd.value = 0)
    (next : TxCall) (zero : next.value = 0) (sel : Prelude.selector next.toCall = 0x49145c91)
    (off n : Nat) (offset : next.toCall.word 4 = off) (length : next.toCall.word (4+off) = n)
    (small : off < 2^64) (fits : n < 2^64) (room : 36+off+n ≤ dataSize next.toCall)
    (input : bytesAt next.data (36+off) n = text (Given.bytes b) safe bare) :
    EVM.Runs (External.input m (.bytes b :: vs) cd) s Verified.code
      (output (encoded [.ofBytes (text (Given.bytes b) safe bare)]) s) ∧
    EVM.Runs next s Verified.code (output (encoded [.ofBytes (Given.bytes b)]) s) := by
  refine ⟨runtime_encode m vs safe bare form b short canonical cd s free, ?_⟩
  have bytes : ∀ x ∈ Given.bytes b, x < 256 := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.toNat_lt
  have run := runtime_decode next s zero sel off n offset length small fits room
  rw [input, round_trip _ safe bare bytes] at run
  exact run

/-- info: 'Base64.runtime_round_trip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_round_trip

/-- info: 'Base64.runtime_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_encode

/-- info: 'Base64.runtime_decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_decode

end Base64
