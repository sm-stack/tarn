import Bridge
import FrameABI
import KeccakHash

namespace Bridge
open leanXMSS Tarn
open EthLib.Execution.Evm (Substate)
open EthLib.Execution.State (TransactionState)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem runtime_local :
    Verified.code.length = 8653 ∧ Osaka.callFree true Verified.code 0 = true := by
  decide +kernel

private theorem returned_one {b : ByteArray} (h : Osaka.bytes b = wordsBytes [1]) :
    b.size % 32 = 0 ∧ Osaka.words b = [1] := by
  have size : b.size = 32 := by rw [← Osaka.length_bytes,h]; rfl
  unfold Osaka.words Osaka.mem
  rw [size,h]
  exact ⟨rfl,rfl⟩

variable {msg : Osaka.Msg} {s : TransactionState} {u : Substate} {g : Nat} {z : Osaka.Frame}

namespace Fusaka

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

/-- A successful return of one implies canonical ABI and upstream acceptance. -/
theorem ethlib_returns_one_implies_spec_true
    (eth : Osaka.Executes msg s u g z) (code : Verified.code = Osaka.bytes msg.code)
    (success : z.error = none) (one : Osaka.bytes z.output = wordsBytes [1]) :
    ValidABI msg ∧ run concrete (Spec.verify (publicKey msg) (payload msg) (signature msg)) = true := by
  have localCode : Osaka.callFree true (Osaka.bytes msg.code) 0 = true := by
    rw [← code]; exact runtime_local.2
  have hr := Verified.bytecode (inputOf msg)
  have same := Osaka.successful_run_agrees g code (input_ok msg s u g) hr eth
    (Osaka.matching_of_callFree localCode) (Osaka.discipline_of_callFree localCode) success
  obtain ⟨aligned,wordEq⟩ := returned_one one
  have eq := same.aligned success aligned
  rw [wordEq] at eq
  rw [eq] at hr
  have accepted := bytecode_returns_one_implies_spec_true (inputOf msg) (hash_matches msg) hr
  rw [valid_eq,Bridge.publicKey,Bridge.payload,Bridge.signature,data_eq] at accepted
  exact accepted

-- Extract just the numeric literal. The equality below checks all bytes
-- independently of this elaborator and the generated serializer.
open Lean Meta Elab Tactic in
def runtimeNumber : Nat := by
  run_tac
    let info ← getConstInfo ``Verified.code
    let some body := info.value? | throwError "missing runtime definition"
    let some n ← getNatValue? body.getAppArgs.back! | throwError "expected a runtime literal"
    closeMainGoalUsing `runtimeNumber fun _ _ => pure (mkRawNatLit n)

@[irreducible] def runtime : List Nat :=
  (List.range 8653).reverse.map fun i => (runtimeNumber >>> (8*i)) % 256

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem runtime_eq : Verified.code = runtime := by
  decide +kernel

/-- The statement also eliminates Tarn's byte serialization functions. -/
theorem frame_acceptance
    (eth : Osaka.Executes msg s u g z) (code : runtime = Osaka.bytes msg.code)
    (success : z.error = none) (one : Osaka.bytes z.output = List.replicate 31 0 ++ [1]) :
    ValidABI msg ∧ run concrete (Spec.verify (publicKey msg) (payload msg) (signature msg)) = true :=
  ethlib_returns_one_implies_spec_true eth (runtime_eq.trans code) success one

/-- info: 'Bridge.runtime_local' does not depend on any axioms -/
#guard_msgs in
#print axioms runtime_local

/-- info: 'Bridge.Fusaka.runtime_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms runtime_eq

/-- info: 'Bridge.KeccakEquiv.digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KeccakEquiv.digest

/-- info: 'Bridge.Fusaka.input_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms input_ok

/-- info: 'Bridge.Fusaka.valid_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms valid_eq

/-- info: 'Bridge.Fusaka.keccak_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak_word

/-- info: 'Bridge.Fusaka.hash_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hash_matches

/-- info: 'Bridge.Fusaka.ethlib_returns_one_implies_spec_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ethlib_returns_one_implies_spec_true

/-- info: 'Bridge.Fusaka.frame_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frame_acceptance

end Fusaka
end Bridge

-- Build-time audit only. Start at the statement, never the proof. Follow
-- definitions across package boundaries, including opaque bodies and the
-- declarations generated for inductive families.
open Lean in
set_option maxHeartbeats 4000000 in
run_meta do
  let target := ``Bridge.Fusaka.frame_acceptance
  let mut pending := (← getConstInfo target).type.getUsedConstants
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let root := (privateToUserName n).getRoot
    if root == `Tarn || root == `Verified then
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
  0x8d9411f823e5d0470107e3d2280b11fb0775e8d8304a6dad81a506a50154c4d9
