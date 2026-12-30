import Tarn
-- SPDX-License-Identifier: MIT
/- That each method of src/Main.lean returns the SHA2-256 hash of exactly the
   bytes that its name says, for the deployed code and for arguments that a
   caller encodes as Solidity does. The hash is what the chain of the model
   answers at address 2, so nothing is said here of SHA2-256 itself. -/
import Statements
import Given

namespace Sha
open Tarn hiding dispatch
open Tarn.Tx SolidityABI
open Tarn.Surface hiding CallBytes

/-- The bytes from `first` up to `last`, or up to their end if that comes
    first. There are none where `last` is no higher than `first`. -/
def cut (bs : List Nat) (first last : Nat) : List Nat := (bs.drop first).take (last - first)

/-- The call ends with the word that the precompile answers for `bytes`, and the
    account is as it was. Where the precompile fails the call reverts with no
    data. -/
def hashed (cd : TxCall) (own : Own) (bytes : List Nat) : Run :=
  match precompileWord cd.toCall .sha256 bytes with
  | some digest => .returns [digest % W] own
  | none => .reverts []

abbrev methods := contract.entry.methods

/-- `cast sig` prints the same. -/
theorem selectors : methods.map (·.selector) = [0x07283091,0xa9ebe2d3,0xcfe72f32,0xaba0456d] := rfl

/-! ### The source -/

/-- What an entry with one word of result ends in. -/
private def ends (cd : Call) (own : Own) (x : May Bytes32) : Run :=
  EVM.ended own (Outcome.of (x.bind fun w => .ok [w.val]))

private theorem slice_ends (cd : TxCall) (own : Own) (b : CallBytes) :
    ends cd.toCall own (@sha256 ⟨cd.toCall⟩ b) = hashed cd own (bytesAt cd.data b.off b.len) := by
  show ends cd.toCall own ((Precompiles.slice cd.toCall .sha256 b.off b.len).bind _) = _
  unfold Precompiles.slice hashed dataBytes
  show _ = match precompileWord cd.toCall .sha256 (bytesAt cd.toCall.data b.off b.len) with
    | some digest => _ | none => _
  cases precompileWord cd.toCall .sha256 (bytesAt cd.toCall.data b.off b.len) <;> rfl

private theorem word_ends (cd : TxCall) (own : Own) (b : Bytes32) :
    ends cd.toCall own (@sha2Word ⟨cd.toCall⟩ b) = hashed cd own (bytesOf 32 b.val) := by
  have bytes : arrBytes #[b.val] 0 1 32 = bytesOf 32 b.val := by
    show lowBytes 32 b.val ++ [] = _
    rw [List.append_nil]
    exact (List.drop_zero).trans (Kernel.wordBytes_eq _)
  have each (o : Option Nat) : ends cd.toCall own ((match o with | none => throw [] | some w => pure w : May Nat) >>=
      fun w => pure ⟨wadd w 0,Nat.mod_lt _ (by decide)⟩) =
        match o with | some digest => Run.returns [digest % W] own | none => .reverts [] := by cases o <;> rfl
  have one : (#[⟨b.val,b.bound⟩] : Array U256).map Word256.val = #[b.val] := by simp
  unfold sha2Word sha256Words Precompiles.array
  rw [one]
  refine (each (precompileWord cd.toCall .sha256 (arrBytes #[b.val] 0 1 32))).trans ?_
  rw [bytes]
  rfl

private theorem cut_at (f : Nat → Nat) (o n first last : Nat) (le : first ≤ last) (hi : last ≤ n) :
    bytesAt f (o + first) (last - first) = cut (bytesAt f o n) first last := by
  unfold cut
  obtain ⟨d,rfl⟩ : ∃ d, n = first + d := ⟨n - first,by omega⟩
  rw [Kernel.bytesAt_add, List.drop_left' (Kernel.bytesAt_length ..), Kernel.bytesAt_take _ _ (by omega)]

/-- `last` is not past the end. -/
private theorem between_ends (cd : TxCall) (own : Own) (b : CallBytes) (first last : Nat)
    (room : b.off + b.len < W) (hi : last ≤ b.len) :
    ends cd.toCall own (@between ⟨cd.toCall⟩ b first last) = hashed cd own (cut (bytesAt cd.data b.off b.len) first last) := by
  unfold between
  rw [slice_ends]
  by_cases h : first < last
  · have a : wadd b.off first = b.off + first := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) room)
    have c : wsub last first = last - first := by unfold wsub W at *; omega
    simp only [h, ite_true, a, c]
    rw [cut_at _ _ b.len _ _ (Nat.le_of_lt h) hi]
  · simp only [h, ite_false]
    rw [show cut _ first last = [] by simp [cut, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h)]]
    rfl

private theorem part_ends (cd : TxCall) (own : Own) (b : CallBytes) (first last : U256) (room : b.off + b.len < W) :
    ends cd.toCall own (@part ⟨cd.toCall⟩ b first last) =
      hashed cd own (cut (bytesAt cd.data b.off b.len) first.val last.val) := by
  unfold part
  by_cases h : b.len < last.val
  · simp only [h, ite_true]
    rw [between_ends cd own b _ _ room (Nat.le_refl _)]
    congr 1
    unfold cut
    rw [List.take_of_length_le (i := b.len - _) (by simp [Kernel.bytesAt_length]),
      List.take_of_length_le (i := last.val - _) (by simp [Kernel.bytesAt_length]; omega)]
  · simp only [h, ite_false]
    exact between_ends cd own b _ _ room (Nat.le_of_not_lt h)

private theorem rest_ends (cd : TxCall) (own : Own) (b : CallBytes) (first : U256) (room : b.off + b.len < W) :
    ends cd.toCall own (@rest ⟨cd.toCall⟩ b first) = hashed cd own ((bytesAt cd.data b.off b.len).drop first.val) := by
  unfold rest
  rw [between_ends cd own b _ _ room (Nat.le_refl _)]
  congr 1
  unfold cut
  rw [List.take_of_length_le (by simp [Kernel.bytesAt_length])]

/-! ### The runtime

The arguments are of any length that a transaction can carry. `sent` says that the calldata is the encoding of the arguments, with nothing
behind it and no ether. `ABI.Canonical` holds of all arguments whose encoding is
shorter than 2^256 bytes. -/

/-- The bytes `b` lie where the decoder of a method finds its first argument. -/
private theorem first_bytes {m : ABI.Method} {ps : List ABI.AbiParam} {b : ByteArray} {vs : List AbiValue}
    (params : m.params = .tail none false :: ps) (canonical : ABI.Canonical m (.bytes b :: vs)) (chain : Chain) :
    bytesAt (m.input chain (.bytes b :: vs)).data (36 + 32 * ABI.width m.params) b.size = Given.bytes b := by
  obtain ⟨sel,qs,handler,pay⟩ := m
  cases params
  exact Given.bytes_at canonical.valid.1.range.2.1 (canonical.layout chain).2.2.2.1.1

private theorem data_sent {cd : TxCall} {c : Call} (sent : cd.toCall = c) : cd.data = c.data :=
  congrArg Call.data sent

/-- `sha2(bytes32)`: the 32 bytes of the word. -/
theorem sha2_word (b : Bytes32) (canonical : ABI.Canonical methods[0] [Given.digest b.val]) (cd : TxCall) (own : Own)
    (sent : cd.toCall = methods[0].input cd.chain [Given.digest b.val]) :
    EVM.Runs cd own Verified.code (hashed cd own (bytesOf 32 b.val)) := by
  have run := Verified.encodedCall _ (List.getElem_mem _) _ canonical cd own sent
  refine Eq.mp (congrArg (EVM.Runs cd own Verified.code) ?_) run
  have value := Given.digest_value 0 32 b
  exact (congrArg (fun x => ends cd.toCall own (@sha2Word ⟨cd.toCall⟩ x)) value).trans (word_ends cd own b)

/-- `sha2(bytes)`: all of them. -/
theorem sha2_all (b : ByteArray) (canonical : ABI.Canonical methods[3] [.bytes b]) (cd : TxCall) (own : Own)
    (sent : cd.toCall = methods[3].input cd.chain [.bytes b]) :
    EVM.Runs cd own Verified.code (hashed cd own (Given.bytes b)) := by
  have run := Verified.encodedCall _ (List.getElem_mem _) _ canonical cd own sent
  refine Eq.mp (congrArg (EVM.Runs cd own Verified.code) ?_) run
  have lies : bytesAt cd.data (36 + 32) b.size = Given.bytes b := by
    rw [data_sent sent]; exact first_bytes rfl canonical cd.chain
  exact (slice_ends cd own ⟨36 + 32,b.size⟩).trans (congrArg (hashed cd own) lies)

/-- `sha2(bytes,uint256,uint256)`: those from `first` up to `last`. -/
theorem sha2_part (b : ByteArray) (first last : U256) (small : b.size < 2^64)
    (canonical : ABI.Canonical methods[1] [.bytes b,.num first.val,.num last.val]) (cd : TxCall) (own : Own)
    (sent : cd.toCall = methods[1].input cd.chain [.bytes b,.num first.val,.num last.val]) :
    EVM.Runs cd own Verified.code (hashed cd own (cut (Given.bytes b) first.val last.val)) := by
  have run := Verified.encodedCall _ (List.getElem_mem _) _ canonical cd own sent
  refine Eq.mp (congrArg (EVM.Runs cd own Verified.code) ?_) run
  have lies : bytesAt cd.data (36 + 96) b.size = Given.bytes b := by
    rw [data_sent sent]; exact first_bytes rfl canonical cd.chain
  have room : 36 + 96 + b.size < W := by unfold W; omega
  have a := Given.word_value 1 (96 + ABI.AbiParam.tailSize (.tail none false) (.bytes b)) first
  have c := Given.word_value 2 (96 + ABI.AbiParam.tailSize (.tail none false) (.bytes b) + 0) last
  refine (congr (congrArg (fun x y => ends cd.toCall own (@part ⟨cd.toCall⟩ ⟨36 + 96,b.size⟩ x y)) a) c).trans ?_
  exact (part_ends cd own ⟨36 + 96,b.size⟩ first last room).trans
    (congrArg (fun bs => hashed cd own (cut bs first.val last.val)) lies)

/-- `sha2(bytes,uint256)`: those from `first` on. -/
theorem sha2_from (b : ByteArray) (first : U256) (small : b.size < 2^64)
    (canonical : ABI.Canonical methods[2] [.bytes b,.num first.val]) (cd : TxCall) (own : Own)
    (sent : cd.toCall = methods[2].input cd.chain [.bytes b,.num first.val]) :
    EVM.Runs cd own Verified.code (hashed cd own ((Given.bytes b).drop first.val)) := by
  have run := Verified.encodedCall _ (List.getElem_mem _) _ canonical cd own sent
  refine Eq.mp (congrArg (EVM.Runs cd own Verified.code) ?_) run
  have lies : bytesAt cd.data (36 + 64) b.size = Given.bytes b := by
    rw [data_sent sent]; exact first_bytes rfl canonical cd.chain
  have room : 36 + 64 + b.size < W := by unfold W; omega
  have a := Given.word_value 1 (64 + ABI.AbiParam.tailSize (.tail none false) (.bytes b)) first
  refine (congrArg (fun x => ends cd.toCall own (@rest ⟨cd.toCall⟩ ⟨36 + 64,b.size⟩ x)) a).trans ?_
  exact (rest_ends cd own ⟨36 + 64,b.size⟩ first room).trans
    (congrArg (fun bs => hashed cd own (bs.drop first.val)) lies)

/-- info: 'Sha.sha2_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sha2_word

/-- info: 'Sha.sha2_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sha2_all

/-- info: 'Sha.sha2_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sha2_part

/-- info: 'Sha.sha2_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sha2_from

end Sha
