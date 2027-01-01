-- SPDX-License-Identifier: MIT
/- That each method of Main.lean returns the hash of exactly the bytes that its
   name says, on the arguments that a caller encodes as Solidity does. The hash
   is a parameter of Tarn's model, so nothing is said here of KECCAK256. -/
import Spec.Proofs

namespace Hash
open Tarn hiding dispatch
open Tarn.Tx SolidityABI

theorem hash_words (xs : List Bytes32) (i : Nat) (len : xs.length = i + 1) (few : i < 14)
    (canonical : ABI.Canonical (dispatch.methods[i]'(Nat.lt_trans few (by decide))) (xs.map fun x => Given.digest x.val))
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input (dispatch.methods[i]'(Nat.lt_trans few (by decide))) (xs.map fun x => Given.digest x.val) cd) s
      Verified.code (.returns [cd.chain.hash (wordsBytes (xs.map (·.val))) % W] s) :=
  @Proof.hash_words xs i len few canonical cd s free

theorem hash_bytes (m : External.Method) (h : m = dispatch.methods[19] ∨ m = dispatch.methods[22]) (b : ByteArray)
    (small : b.size < 2^64) (canonical : ABI.Canonical m [.bytes b]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input m [.bytes b] cd) s Verified.code (.returns [cd.chain.hash (Given.bytes b) % W] s) :=
  @Proof.hash_bytes m h b small canonical cd s free

theorem hash_part (m : External.Method) (h : m = dispatch.methods[17] ∨ m = dispatch.methods[20]) (b : ByteArray)
    (first last : U256) (small : b.size < 2^64) (canonical : ABI.Canonical m [.bytes b,.num first.val,.num last.val])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input m [.bytes b,.num first.val,.num last.val] cd) s Verified.code
      (.returns [cd.chain.hash (cut (Given.bytes b) first.val last.val) % W] s) :=
  @Proof.hash_part m h b first last small canonical cd s free

theorem hash_from (m : External.Method) (h : m = dispatch.methods[18] ∨ m = dispatch.methods[21]) (b : ByteArray)
    (first : U256) (small : b.size < 2^64) (canonical : ABI.Canonical m [.bytes b,.num first.val])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input m [.bytes b,.num first.val] cd) s Verified.code
      (.returns [cd.chain.hash ((Given.bytes b).drop first.val) % W] s) :=
  @Proof.hash_from m h b first small canonical cd s free

theorem hash_array (xs : List Bytes32) (small : xs.length < 2^59)
    (canonical : ABI.Canonical dispatch.methods[14] [Given.words xs]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[14] [Given.words xs] cd) s Verified.code
      (.returns [cd.chain.hash (wordsBytes (xs.map (·.val))) % W] s) :=
  @Proof.hash_array xs small canonical cd s free

theorem eq_iff (m : External.Method) (vs : List AbiValue) (a : Bytes32) (b : ByteArray)
    (h : (m = dispatch.methods[15] ∧ vs = [Given.digest a.val,.bytes b]) ∨ (m = dispatch.methods[16] ∧ vs = [.bytes b,Given.digest a.val]))
    (small : b.size < 2^64) (canonical : ABI.Canonical m vs) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input m vs cd) s Verified.code
      (.returns [if Given.bytes b = bytesOf 32 a.val then 1 else 0] s) :=
  @Proof.eq_iff m vs a b h small canonical cd s free

theorem sha2_word (b : Bytes32) (canonical : ABI.Canonical dispatch.methods[23] [Given.digest b.val])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[23] [Given.digest b.val] cd) s Verified.code
      (hashed cd s (bytesOf 32 b.val)) :=
  @Proof.sha2_word b canonical cd s free

theorem sha2_all (b : ByteArray) (small : b.size < 2^64)
    (canonical : ABI.Canonical dispatch.methods[26] [.bytes b])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[26] [.bytes b] cd) s Verified.code
      (hashed cd s (Given.bytes b)) :=
  @Proof.sha2_all b small canonical cd s free

theorem sha2_part (b : ByteArray) (first last : U256) (small : b.size < 2^64)
    (canonical : ABI.Canonical dispatch.methods[24] [.bytes b,.num first.val,.num last.val])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[24] [.bytes b,.num first.val,.num last.val] cd) s Verified.code
      (hashed cd s (cut (Given.bytes b) first.val last.val)) :=
  @Proof.sha2_part b first last small canonical cd s free

theorem sha2_from (b : ByteArray) (first : U256) (small : b.size < 2^64)
    (canonical : ABI.Canonical dispatch.methods[25] [.bytes b,.num first.val])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[25] [.bytes b,.num first.val] cd) s Verified.code
      (hashed cd s ((Given.bytes b).drop first.val)) :=
  @Proof.sha2_from b first small canonical cd s free

end Hash

axioms_within [propext, Quot.sound] for
  Hash.hash_words Hash.hash_bytes Hash.hash_part
  Hash.hash_from Hash.hash_array Hash.eq_iff
  Hash.sha2_word Hash.sha2_all Hash.sha2_part
  Hash.sha2_from
