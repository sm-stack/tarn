-- SPDX-License-Identifier: MIT
/- That the methods of Main.lean ask ecrecover about exactly the signature that
   the caller gave, in each of its forms, and hash the bytes that EIP-191 names.
   The hash and the answer of ecrecover are parameters of Tarn's model, so
   nothing is said here of KECCAK256 or of the curve. -/
import Spec.Proofs

namespace Ecdsa
open Tarn hiding dispatch
open Tarn.Tx SolidityABI

theorem recover_bytes (m : External.Method) (h : m = dispatch.methods[0] ∨ m = dispatch.methods[1]) (hash : Bytes32) (sig : ByteArray)
    (small : sig.size < 2^64) (canonical : ABI.Canonical m [Given.digest hash.val,.bytes sig]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input m [Given.digest hash.val,.bytes sig] cd) s Verified.code
      (signed cd s hash.val (signature (Given.bytes sig))) :=
  @Proof.recover_bytes m h hash sig small canonical cd s free

theorem recover_short (hash r vs : Bytes32)
    (canonical : ABI.Canonical dispatch.methods[2] [Given.digest hash.val,Given.digest r.val,Given.digest vs.val])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[2] [Given.digest hash.val,Given.digest r.val,Given.digest vs.val] cd) s Verified.code
      (signed cd s hash.val (signature (bytesOf 32 r.val ++ bytesOf 32 vs.val))) :=
  @Proof.recover_short hash r vs canonical cd s free

theorem recover_parts (hash r s : Bytes32) (v : U256) (hv : v.val < 256)
    (canonical : ABI.Canonical dispatch.methods[3] [Given.digest hash.val,.num v.val,Given.digest r.val,Given.digest s.val])
    (cd : TxCall) (own : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[3] [Given.digest hash.val,.num v.val,Given.digest r.val,Given.digest s.val] cd) own
      Verified.code (signed cd own hash.val (signature (bytesOf 32 r.val ++ bytesOf 32 s.val ++ bytesOf 1 v.val))) :=
  @Proof.recover_parts hash r s v hv canonical cd own free

theorem tryRecover_bytes (m : External.Method) (h : m = dispatch.methods[4] ∨ m = dispatch.methods[5]) (hash : Bytes32) (sig : ByteArray)
    (small : sig.size < 2^64) (canonical : ABI.Canonical m [Given.digest hash.val,.bytes sig]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input m [Given.digest hash.val,.bytes sig] cd) s Verified.code
      (trySigned cd s hash.val (signature (Given.bytes sig))) :=
  @Proof.tryRecover_bytes m h hash sig small canonical cd s free

theorem tryRecover_short (hash r vs : Bytes32)
    (canonical : ABI.Canonical dispatch.methods[6] [Given.digest hash.val,Given.digest r.val,Given.digest vs.val])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[6] [Given.digest hash.val,Given.digest r.val,Given.digest vs.val] cd) s Verified.code
      (trySigned cd s hash.val (signature (bytesOf 32 r.val ++ bytesOf 32 vs.val))) :=
  @Proof.tryRecover_short hash r vs canonical cd s free

theorem tryRecover_parts (hash r s : Bytes32) (v : U256) (hv : v.val < 256)
    (canonical : ABI.Canonical dispatch.methods[7] [Given.digest hash.val,.num v.val,Given.digest r.val,Given.digest s.val])
    (cd : TxCall) (own : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[7] [Given.digest hash.val,.num v.val,Given.digest r.val,Given.digest s.val] cd) own
      Verified.code (trySigned cd own hash.val (signature (bytesOf 32 r.val ++ bytesOf 32 s.val ++ bytesOf 1 v.val))) :=
  @Proof.tryRecover_parts hash r s v hv canonical cd own free

theorem message (b : ByteArray) (canonical : ABI.Canonical dispatch.methods[9] [.bytes b])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[9] [.bytes b] cd) s Verified.code
      (if b.size < 1000000 then .returns [cd.chain.hash (magic ++ decimal b.size ++ Given.bytes b) % W] s else .reverts []) :=
  @Proof.message b canonical cd s free

theorem message_hash (hash : Bytes32) (canonical : ABI.Canonical dispatch.methods[8] [Given.digest hash.val])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[8] [Given.digest hash.val] cd) s Verified.code
      (.returns [cd.chain.hash (magic ++ decimal 32 ++ bytesOf 32 hash.val) % W] s) :=
  @Proof.message_hash hash canonical cd s free

theorem canonical_bytes (m : External.Method) (h : m = dispatch.methods[10] ∨ m = dispatch.methods[11]) (sig : ByteArray)
    (small : sig.size < 2^64) (canonical : ABI.Canonical m [.bytes sig]) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input m [.bytes sig] cd) s Verified.code (.returns [canonicalWord cd (Given.bytes sig)] s) :=
  @Proof.canonical_bytes m h sig small canonical cd s free

theorem canonical_short (r vs : Bytes32) (canonical : ABI.Canonical dispatch.methods[12] [Given.digest r.val,Given.digest vs.val])
    (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[12] [Given.digest r.val,Given.digest vs.val] cd) s Verified.code
      (.returns [cd.chain.hash (bytesOf 32 r.val ++ bytesOf 32 (vs.val % 2^255) ++ bytesOf 1 (vs.val / 2^255 + 27)) % W] s) :=
  @Proof.canonical_short r vs canonical cd s free

theorem canonical_parts (r s : Bytes32) (v : U256) (hv : v.val < 256)
    (canonical : ABI.Canonical dispatch.methods[13] [.num v.val,Given.digest r.val,Given.digest s.val])
    (cd : TxCall) (own : Own) (free : cd.value = 0) :
    EVM.Runs (External.input dispatch.methods[13] [.num v.val,Given.digest r.val,Given.digest s.val] cd) own Verified.code
      (.returns [canonicalWord cd (bytesOf 32 r.val ++ bytesOf 32 s.val ++ bytesOf 1 v.val)] own) :=
  @Proof.canonical_parts r s v hv canonical cd own free

theorem short_is_long (r s v : Nat) (hr : r < 2^256) (hs : s < 2^255) (hv : v = 27 ∨ v = 28) :
    signature (bytesOf 32 r ++ bytesOf 32 ((v - 27) * 2^255 + s)) = signature (bytesOf 32 r ++ bytesOf 32 s ++ bytesOf 1 v) :=
  @Proof.short_is_long r s v hr hs hv

theorem canonical_same (v r s : Nat) (hv : v = 27 ∨ v = 28) (pos : 0 < s) (hs : s < N) :
    canonicalBytes (55 - v,r,N - s) = canonicalBytes (v,r,s) :=
  @Proof.canonical_same v r s hv pos hs

theorem lower_low {v s : Nat} (hs : s < N) : (lower v s).2 < HALF_N_PLUS_1 :=
  @Proof.lower_low v s hs

end Ecdsa

axioms_within [propext, Quot.sound] for
  Ecdsa.recover_bytes Ecdsa.recover_short Ecdsa.recover_parts
  Ecdsa.tryRecover_bytes Ecdsa.tryRecover_short Ecdsa.tryRecover_parts
  Ecdsa.message Ecdsa.message_hash Ecdsa.canonical_bytes
  Ecdsa.canonical_short Ecdsa.canonical_parts Ecdsa.short_is_long
  Ecdsa.canonical_same Ecdsa.lower_low
