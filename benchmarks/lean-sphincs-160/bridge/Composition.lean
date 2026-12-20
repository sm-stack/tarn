import Runtime
import FrameABI
import KeccakHash

namespace Bridge
open leanSphincs Tarn
open EthLib.Execution.Evm (Substate)
open EthLib.Execution.State (TransactionState)

variable {msg : Osaka.Msg} {s : TransactionState} {u : Substate} {g : Nat} {z : Osaka.Frame}

namespace Fusaka
open Osaka (inputOf)
open SolidityABI (pack encodeTuple encodeCall decodeCall)

theorem keccak_word (b : ByteArray) :
    (EthLib.Execution.Evm.keccak b).toNat = Spec.toNat (hash b.data.toList) := by
  open EthLib.Base EthLib.Cryptography.Hash.Keccak in
    have lt := ByteOrder.ofBE_lt (keccak256 b).toList
    have bound : ByteOrder.ofBE (keccak256 b).toList < 2^256 := by
      rw [Vector.length_toList] at lt
      exact lt
    change (BitVec.ofNat 256 (ByteOrder.ofBE (keccak256 b).toList)).toNat = _
    rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bound,ByteOrder.ofBE_eq_foldl,KeccakEquiv.digest]
    rfl

theorem hash_matches (msg : Osaka.Msg) : Matches (inputOf msg) := by
  intro bs
  change (EthLib.Execution.Evm.keccak ⟨(bs.map Nat.toUInt8).toArray⟩).toNat = _
  rw [keccak_word,List.toList_toArray]

open SolidityABI (pad)

/-- For a successful canonical frame the returned word is exactly the
    upstream decision. The four static words carry 20, 20, 32 and 8 bytes. -/
theorem frame_canonical_equiv
    (eth : Osaka.Executes msg s u g z) (code : runtime = Osaka.bytes msg.code)
    (value : msg.value.toNat = 0) (success : z.error = none)
    (seed root m₀ m₁ : List UInt8) (sig : ByteArray)
    (hs : seed.length = 20) (hr : root.length = 20) (hm : m₀.length = 32)
    (ht : m₁.length = 8) (hl : sig.size = 6772)
    (enc : msg.data = encodeCall 0xf2fd7e98 [.bytes32,.bytes32,.bytes32,.bytes32,.bytes]
      [.bytes (pack (seed ++ pad 20)),.bytes (pack (root ++ pad 20)),
       .bytes (pack m₀),.bytes (pack (m₁ ++ pad 8)),.bytes sig]) :
    z.output = encodeTuple [.uint 256]
      [.num (run concrete (Spec.verify (seed ++ root) (m₀ ++ m₁) sig.data.toList)).toNat] := by
  obtain ⟨abi,key,messageBytes,signatureBytes⟩ := canonical msg value seed root m₀ m₁ sig hs hr hm ht hl enc
  have model := bytecode_equiv_upstream _ abi (hash_matches msg)
  rw [key,messageBytes,signatureBytes] at model
  generalize run concrete (Spec.verify (seed ++ root) (m₀ ++ m₁) sig.data.toList) = result at model ⊢
  exact (Osaka.callFree_abi_agrees (ts := [.uint 256]) (vs := [.num result.toNat])
    runtime_local.2 model eth (runtime_eq.trans code) success
    (by cases result <;> rfl) (by cases result <;> rfl)).1

/-- A strict decode with correctly padded fields gives an iff for returning one. -/
theorem frame_acceptance_canonical
    (eth : Osaka.Executes msg s u g z) (code : runtime = Osaka.bytes msg.code)
    (value : msg.value.toNat = 0) (success : z.error = none)
    (seed root m₀ m₁ : List UInt8) (sig : ByteArray)
    (hs : seed.length = 20) (hr : root.length = 20) (hm : m₀.length = 32)
    (ht : m₁.length = 8) (hl : sig.size = 6772)
    (dec : decodeCall 0xf2fd7e98 [.bytes32,.bytes32,.bytes32,.bytes32,.bytes] msg.data =
      some [.bytes (pack (seed ++ pad 20)),.bytes (pack (root ++ pad 20)),
        .bytes (pack m₀),.bytes (pack (m₁ ++ pad 8)),.bytes sig]) :
    z.output = encodeTuple [.uint 256] [.num 1] ↔
      run concrete (Spec.verify (seed ++ root) (m₀ ++ m₁) sig.data.toList) = true := by
  rw [frame_canonical_equiv eth code value success seed root m₀ m₁ sig hs hr hm ht hl
    (SolidityABI.decodeCall_eq_some_iff.mp dec).2]
  cases run concrete (Spec.verify (seed ++ root) (m₀ ++ m₁) sig.data.toList) <;> decide

/-- General acceptance uses the actual dynamic offset, even for an unaligned
    or relocated signature. The bound rules out truncated signature slices. -/
theorem frame_acceptance
    (eth : Osaka.Executes msg s u g z) (code : runtime = Osaka.bytes msg.code)
    (success : z.error = none) (one : z.output = encodeTuple [.uint 256] [.num 1]) :
    let bs := msg.data.data.toList
    let pos := SolidityABI.number ((bs.drop 132).take 32) + 36
    msg.value.toNat = 0 ∧ pos + 6772 ≤ msg.data.size ∧
      run concrete (Spec.verify (((bs.drop 4).take 20) ++ ((bs.drop 36).take 20))
        (((bs.drop 68).take 32) ++ ((bs.drop 100).take 8)) ((bs.drop pos).take 6772)) = true := by
  have hr := (Osaka.callFree_returns_abi (ts := [.uint 256]) (vs := [.num 1])
    runtime_local.2 (Verified.bytecode (inputOf msg))
    eth (runtime_eq.trans code) success rfl one).1
  change Runs _ _ (Outcome.of (.ok [1])) at hr
  obtain ⟨abi,ok⟩ := bytecode_returns_one_implies_spec_true _ (hash_matches msg) hr
  have value := abi.value
  simp only [callValue,inputOf,Nat.mod_eq_of_lt msg.value.isLt] at value
  have size : dataSize (inputOf msg) ≤ msg.data.size := Nat.mod_le _ _
  have head := abi.head.trans size
  have bounds := abi.bounds.trans size
  rw [show S160.sigBytes = 6772 by decide] at bounds
  have pos : sigStart (inputOf msg) =
      SolidityABI.number ((msg.data.data.toList.drop 132).take 32) + 36 := by
    rw [sigStart,read_word,window msg 132 32 (by omega)]
    rfl
  dsimp only
  rw [← pos]
  refine ⟨value,bounds,?_⟩
  rw [publicKey,payload,message,signature,show S160.sigBytes = 6772 by decide,
    read_high _ _ (by decide),read_high _ _ (by decide),read_high _ _ (by decide),
    read_word] at ok
  have rt := roundtrip (slice (dataOf (inputOf msg)) 68 32)
  rw [slice_length] at rt
  rw [rt,window msg 4 20 (by omega),window msg 36 20 (by omega),
    window msg 68 32 (by omega),window msg 100 8 (by omega),window msg _ _ bounds] at ok
  exact ok

/-- info: 'Bridge.KeccakEquiv.digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KeccakEquiv.digest

/-- info: 'Osaka.input_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Osaka.input_ok

/-- info: 'Bridge.Fusaka.keccak_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak_word

/-- info: 'Bridge.Fusaka.hash_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hash_matches

/-- info: 'Bridge.Fusaka.frame_canonical_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frame_canonical_equiv

/-- info: 'Bridge.Fusaka.frame_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frame_acceptance

/-- info: 'Bridge.Fusaka.frame_acceptance_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frame_acceptance_canonical

end Fusaka
end Bridge

-- Build-time audit only. Start at the statement, never the proof. Follow
-- definitions across package boundaries, including opaque bodies and the
-- declarations generated for inductive families.
open Lean in
set_option maxHeartbeats 12000000 in
run_meta do
  for target in [``Bridge.Fusaka.frame_canonical_equiv, ``Bridge.Fusaka.frame_acceptance,
      ``Bridge.Fusaka.frame_acceptance_canonical] do
    let mut pending := (← getConstInfo target).type.getUsedConstants
    let mut seen : NameSet := {}
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      let root := (privateToUserName n).getRoot
      let allowed : List Name := [`Bridge.Fusaka.runtime, `Bridge.Fusaka.runtimeNumber,
        `Bridge.run, `Bridge.concrete, `Bridge.concrete.match_1, `Bridge.concrete._proof_1]
      if root == `Tarn || root == `Verified ||
          (root == `Bridge && !allowed.contains (privateToUserName n)) then
        throwError "{target} statement depends on forbidden constant {n}"
      let info ← getConstInfo n
      pending := pending ++ info.type.getUsedConstants
      match info with
      | .thmInfo _ => pure ()
      | .inductInfo i =>
        pending := pending ++ i.all.toArray ++ i.ctors.toArray
        pending := pending.push (mkRecName i.name)
      | .ctorInfo c => pending := pending.push c.induct
      | .recInfo r =>
        pending := pending ++ r.all.toArray
        for rule in r.rules do
          pending := (pending.push rule.ctor) ++ rule.rhs.getUsedConstants
      | _ =>
        if let some value := info.value? (allowOpaque := true) then
          pending := pending ++ value.getUsedConstants

-- Cross-check the EXTCODEHASH of the generated runtime, excluding init code.
/-- info: true -/
#guard_msgs in
#eval (EthLib.Execution.Evm.keccak
  ⟨(Bridge.Fusaka.runtime.map Nat.toUInt8).toArray⟩).toNat ==
  0x3bb9abcd61620f4989e9ec7f60ce6c40412b0eb01c631c7bd2dad713b533927f

/-- info: true -/
#guard_msgs in
#eval 0xf2fd7e98 == ((EthLib.Execution.Evm.keccak "verify(bytes32,bytes32,bytes32,bytes32,bytes)".toUTF8).toNat >>> 224)
